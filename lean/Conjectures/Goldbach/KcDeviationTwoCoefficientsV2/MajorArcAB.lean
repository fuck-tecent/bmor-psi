import Mathlib
import Conjectures.Goldbach.KcDeviationTwoCoefficientsV2.MajorArcShiftedA

namespace KcTwoCoeff

open scoped BigOperators Classical
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Part 1: Measure-preserving scaling `x ↦ A • x` on `AddCircle (1 : ℝ)` -/

lemma measurePreserving_nsmul_haarAddCircle {A : ℕ} (hA : 0 < A) :
    MeasurePreserving (fun x : AddCircle (1 : ℝ) => A • x) haarAddCircle haarAddCircle := by
  let f : AddCircle (1 : ℝ) →+ AddCircle (1 : ℝ) := nsmulAddMonoidHom A
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨((r / (A : ℝ) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    change A • ((r / (A : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
    have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
    have hmul : A • ((r / (A : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        (((A : ℝ) * (r / (A : ℝ)) : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    rw [hmul, mul_div_cancel₀ r hA']
  have hcont_all : ∀ m : ℕ, Continuous (fun x : AddCircle (1 : ℝ) => m • x) := fun m => by
    induction m with
    | zero => simpa using continuous_const
    | succ k ih =>
      have h1 : Continuous (fun x : AddCircle (1 : ℝ) => k • x + x) := ih.add continuous_id
      simpa only [succ_nsmul] using h1
  exact f.measurePreserving (hcont_all A) hsurj rfl

/-! ### Part 2: Core, annulus, skirt, mid, and remainder major-arc models -/

def arcTermCore (N : ℝ) (w : ℕ → ℝ) (i : ℕ × ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  if |arcCoordinate i x| ≤ w i.1 then majorProfile N i.1 (arcCoordinate i x) else 0

def arcTermAnn (N : ℝ) (w1 w2 : ℕ → ℝ) (i : ℕ × ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  if w1 i.1 < |arcCoordinate i x| ∧ |arcCoordinate i x| ≤ w2 i.1 then
    majorProfile N i.1 (arcCoordinate i x)
  else 0

def arcCore (N : ℝ) (Q0 : ℕ) (w : ℕ → ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ majorArcIndices Q0, arcTermCore N w i x

def arcSkirt (N : ℝ) (Q0 Q : ℕ) (w : ℕ → ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ majorArcIndices Q0, arcTermAnn N w (arcWidth N (Q : ℝ)) i x

def arcRem (N : ℝ) (Q0 Q : ℕ) (w : ℕ → ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  arcSkirt N Q0 Q w x + arcModelHigh N Q0 Q x

def arcIn (N : ℝ) (Qlo : ℕ) (w1 : ℕ → ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ majorArcIndices Qlo, arcTermCore N w1 i x

def arcMid (N : ℝ) (Qlo Q0 : ℕ) (w1 w2 : ℕ → ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  (∑ i ∈ majorArcIndices Qlo, arcTermAnn N w1 w2 i x) +
    (∑ i ∈ (majorArcIndices Q0).filter (fun i => Qlo < i.1), arcTermCore N w2 i x)

lemma arcTerm_eq_core_add_ann {N P : ℝ} {w : ℕ → ℝ} {i : ℕ × ℕ}
    (hw : w i.1 ≤ arcWidth N P i.1) (x : AddCircle (1 : ℝ)) :
    arcTerm N P (majorProfile N) i x =
      arcTermCore N w i x + arcTermAnn N w (arcWidth N P) i x := by
  unfold arcTerm arcTermCore arcTermAnn
  by_cases h1 : |arcCoordinate i x| ≤ w i.1
  · have h2 : |arcCoordinate i x| ≤ arcWidth N P i.1 := h1.trans hw
    have h3 : ¬ (w i.1 < |arcCoordinate i x| ∧ |arcCoordinate i x| ≤ arcWidth N P i.1) := fun h => by linarith [h.1]
    rw [ite_eq_left h2, ite_eq_left h1, ite_eq_right h3, add_zero]
  · by_cases h2 : |arcCoordinate i x| ≤ arcWidth N P i.1
    · have h3 : w i.1 < |arcCoordinate i x| ∧ |arcCoordinate i x| ≤ arcWidth N P i.1 := ⟨by linarith, h2⟩
      rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h3, zero_add]
    · have h3 : ¬ (w i.1 < |arcCoordinate i x| ∧ |arcCoordinate i x| ≤ arcWidth N P i.1) := fun h => h2 h.2
      rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h3, add_zero]

lemma arcTermCore_eq_core_add_ann {N : ℝ} {w1 w2 : ℕ → ℝ} {i : ℕ × ℕ}
    (hw : w1 i.1 ≤ w2 i.1) (x : AddCircle (1 : ℝ)) :
    arcTermCore N w2 i x = arcTermCore N w1 i x + arcTermAnn N w1 w2 i x := by
  unfold arcTermCore arcTermAnn
  by_cases h1 : |arcCoordinate i x| ≤ w1 i.1
  · have h2 : |arcCoordinate i x| ≤ w2 i.1 := h1.trans hw
    have h3 : ¬ (w1 i.1 < |arcCoordinate i x| ∧ |arcCoordinate i x| ≤ w2 i.1) := fun h => by linarith [h.1]
    rw [ite_eq_left h2, ite_eq_left h1, ite_eq_right h3, add_zero]
  · by_cases h2 : |arcCoordinate i x| ≤ w2 i.1
    · have h3 : w1 i.1 < |arcCoordinate i x| ∧ |arcCoordinate i x| ≤ w2 i.1 := ⟨by linarith, h2⟩
      rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h3, zero_add]
    · have h3 : ¬ (w1 i.1 < |arcCoordinate i x| ∧ |arcCoordinate i x| ≤ w2 i.1) := fun h => h2 h.2
      rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h3, add_zero]

lemma arcModel_eq_core_add_rem {N : ℝ} {Q0 Q : ℕ} {w : ℕ → ℝ}
    (hQ0Q : Q0 ≤ Q) (hw : ∀ q, 1 ≤ q → q ≤ Q0 → w q ≤ arcWidth N (Q : ℝ) q) (x : AddCircle (1 : ℝ)) :
    arcModel N (Q : ℝ) Q (majorProfile N) x = arcCore N Q0 w x + arcRem N Q0 Q w x := by
  rw [arcModel_split hQ0Q x]
  unfold arcRem arcModelLow arcModel arcCore arcSkirt
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hq1, hq2, _, _⟩ := mem_majorArcIndices.mp hi
  exact arcTerm_eq_core_add_ann (hw i.1 hq1 hq2) x

lemma arcCore_eq_in_add_mid {N : ℝ} {Qlo Q0 : ℕ} {w1 w2 : ℕ → ℝ}
    (hQlo : Qlo ≤ Q0) (hw : ∀ q, 1 ≤ q → q ≤ Qlo → w1 q ≤ w2 q) (x : AddCircle (1 : ℝ)) :
    arcCore N Q0 w2 x = arcIn N Qlo w1 x + arcMid N Qlo Q0 w1 w2 x := by
  unfold arcCore arcIn arcMid
  have hsub : majorArcIndices Qlo = (majorArcIndices Q0).filter (fun i => ¬ Qlo < i.1) := by
    ext i; simp only [mem_majorArcIndices, Finset.mem_filter]; omega
  rw [← Finset.sum_filter_add_sum_filter_not (majorArcIndices Q0) (fun i => Qlo < i.1), ← hsub, add_comm]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hq1, hq2, _, _⟩ := mem_majorArcIndices.mp hi
  exact arcTermCore_eq_core_add_ann (hw i.1 hq1 hq2) x

/-! ### Part 3: `MemLp` for core, annulus, skirt, mid, remainder -/

lemma arcTermCore_memLp {N : ℝ} (hN : 0 < N) (w : ℕ → ℝ) (i : ℕ × ℕ) (p : ENNReal) :
    MemLp (arcTermCore N w i) p haarAddCircle := by
  have hcont := majorProfile_continuous hN i.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-(max (w i.1) 0)) (max (w i.1) 0)) hcont.continuousOn
  have hc := measurable_arcCoordinate i
  apply MemLp.of_bound (C := max C 0)
  · exact (Measurable.ite (measurableSet_le hc.abs measurable_const)
      (hcont.measurable.comp hc) measurable_const).aestronglyMeasurable
  · filter_upwards with x
    unfold arcTermCore
    by_cases h : |arcCoordinate i x| ≤ w i.1
    · simp only [h, ↓reduceIte]
      have hmem : arcCoordinate i x ∈ Set.Icc (-(max (w i.1) 0)) (max (w i.1) 0) :=
        abs_le.mp (h.trans (le_max_left _ _))
      exact (hC _ hmem).trans (le_max_left _ _)
    · simp only [h, ↓reduceIte, norm_zero]; exact le_max_right _ _

lemma arcTermAnn_memLp {N : ℝ} (hN : 0 < N) (w1 w2 : ℕ → ℝ) (i : ℕ × ℕ) (p : ENNReal) :
    MemLp (arcTermAnn N w1 w2 i) p haarAddCircle := by
  have hcont := majorProfile_continuous hN i.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-(max (w2 i.1) 0)) (max (w2 i.1) 0)) hcont.continuousOn
  have hc := measurable_arcCoordinate i
  apply MemLp.of_bound (C := max C 0)
  · exact (Measurable.ite
      ((measurableSet_lt measurable_const hc.abs).inter (measurableSet_le hc.abs measurable_const))
      (hcont.measurable.comp hc) measurable_const).aestronglyMeasurable
  · filter_upwards with x
    unfold arcTermAnn
    by_cases h : w1 i.1 < |arcCoordinate i x| ∧ |arcCoordinate i x| ≤ w2 i.1
    · simp only [h, and_self, ↓reduceIte]
      have hmem : arcCoordinate i x ∈ Set.Icc (-(max (w2 i.1) 0)) (max (w2 i.1) 0) :=
        abs_le.mp (h.2.trans (le_max_left _ _))
      exact (hC _ hmem).trans (le_max_left _ _)
    · simp only [h, ↓reduceIte, norm_zero]; exact le_max_right _ _

lemma arcCore_memLp {N : ℝ} (hN : 0 < N) (Q0 : ℕ) (w : ℕ → ℝ) (p : ENNReal) :
    MemLp (arcCore N Q0 w) p haarAddCircle :=
  memLp_finsetSum _ fun i _ => arcTermCore_memLp hN w i p

lemma arcSkirt_memLp {N : ℝ} (hN : 0 < N) (Q0 Q : ℕ) (w : ℕ → ℝ) (p : ENNReal) :
    MemLp (arcSkirt N Q0 Q w) p haarAddCircle :=
  memLp_finsetSum _ fun i _ => arcTermAnn_memLp hN w (arcWidth N (Q : ℝ)) i p

lemma arcRem_memLp {N : ℝ} (hN : 0 < N) (Q0 Q : ℕ) (w : ℕ → ℝ) (p : ENNReal) :
    MemLp (arcRem N Q0 Q w) p haarAddCircle :=
  (arcSkirt_memLp hN Q0 Q w p).add (arcModelHigh_memLp hN Q0 Q p)

lemma arcIn_memLp {N : ℝ} (hN : 0 < N) (Qlo : ℕ) (w1 : ℕ → ℝ) (p : ENNReal) :
    MemLp (arcIn N Qlo w1) p haarAddCircle :=
  memLp_finsetSum _ fun i _ => arcTermCore_memLp hN w1 i p

lemma arcMid_memLp {N : ℝ} (hN : 0 < N) (Qlo Q0 : ℕ) (w1 w2 : ℕ → ℝ) (p : ENNReal) :
    MemLp (arcMid N Qlo Q0 w1 w2) p haarAddCircle :=
  (memLp_finsetSum _ fun i _ => arcTermAnn_memLp hN w1 w2 i p).add
    (memLp_finsetSum _ fun i _ => arcTermCore_memLp hN w2 i p)

/-! ### Part 4: Pointwise norm dominance and `L²` / `L⁴` bounds -/

private lemma disjoint_arc_unique {N : ℝ} {Q : ℕ} (hN : 0 < N) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    {i j : ℕ × ℕ} (hi : i ∈ majorArcIndices Q) (hj : j ∈ majorArcIndices Q) (x : AddCircle (1 : ℝ))
    (hxi : |arcCoordinate i x| ≤ arcWidth N (Q : ℝ) i.1)
    (hxj : |arcCoordinate j x| ≤ arcWidth N (Q : ℝ) j.1) : i = j := by
  have hsmall : 2 * (Q : ℝ) * (Q : ℝ) < N := by nlinarith
  exact unique_arc_of_equal_lifts hN (Nat.cast_nonneg Q) hsmall hi hj hxi hxj
    ((lift_arcCoordinate i x).trans (lift_arcCoordinate j x).symm)

lemma norm_arcRem_le_arcModel {N : ℝ} {Q0 Q : ℕ} {w : ℕ → ℝ}
    (hN : 0 < N) (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (_hw : ∀ q, 1 ≤ q → q ≤ Q0 → w q ≤ arcWidth N (Q : ℝ) q) (x : AddCircle (1 : ℝ)) :
    ‖arcRem N Q0 Q w x‖ ≤ ‖arcModel N (Q : ℝ) Q (majorProfile N) x‖ := by
  have hsub : majorArcIndices Q0 ⊆ majorArcIndices Q := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hi
    exact mem_majorArcIndices.mpr ⟨h1, h2.trans hQ0Q, h3, h4⟩
  by_cases hex : ∃ i ∈ majorArcIndices Q, |arcCoordinate i x| ≤ arcWidth N (Q : ℝ) i.1
  · obtain ⟨i₀, hi₀, hxi₀⟩ := hex
    have huniq : ∀ j ∈ majorArcIndices Q, j ≠ i₀ → ¬ |arcCoordinate j x| ≤ arcWidth N (Q : ℝ) j.1 :=
      fun j hj hne hxj => hne (disjoint_arc_unique hN h3Q2 hj hi₀ x hxj hxi₀)
    have hmod : arcModel N (Q : ℝ) Q (majorProfile N) x = majorProfile N i₀.1 (arcCoordinate i₀ x) := by
      unfold arcModel
      rw [Finset.sum_eq_single i₀]
      · simp [arcTerm, hxi₀]
      · intro j hj hne; simp [arcTerm, huniq j hj hne]
      · intro h; exact absurd hi₀ h
    rw [hmod]
    unfold arcRem arcSkirt arcModelHigh
    by_cases hle : i₀.1 ≤ Q0
    · have hi₀_lo : i₀ ∈ majorArcIndices Q0 := by
        obtain ⟨h1, _, h3, h4⟩ := mem_majorArcIndices.mp hi₀
        exact mem_majorArcIndices.mpr ⟨h1, hle, h3, h4⟩
      have hhi0 : (∑ j ∈ (majorArcIndices Q).filter (fun j => Q0 < j.1),
          arcTerm N (Q : ℝ) (majorProfile N) j x) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          obtain ⟨hjQ, hjgt⟩ := Finset.mem_filter.mp hj
          have hne : j ≠ i₀ := fun he => by subst he; omega
          simp [arcTerm, huniq j hjQ hne]
      have hsk : (∑ j ∈ majorArcIndices Q0, arcTermAnn N w (arcWidth N (Q : ℝ)) j x) =
          arcTermAnn N w (arcWidth N (Q : ℝ)) i₀ x := by
        rw [Finset.sum_eq_single i₀]
        · intro j hj hne
          unfold arcTermAnn; rw [ite_eq_right]; intro h; exact huniq j (hsub hj) hne h.2
        · intro h; exact absurd hi₀_lo h
      rw [hhi0, add_zero, hsk]
      unfold arcTermAnn; split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    · have hsk0 : (∑ j ∈ majorArcIndices Q0, arcTermAnn N w (arcWidth N (Q : ℝ)) j x) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          obtain ⟨_, hjle, _, _⟩ := mem_majorArcIndices.mp hj
          have hne : j ≠ i₀ := fun he => by subst he; exact hle hjle
          unfold arcTermAnn; rw [ite_eq_right]; intro h; exact huniq j (hsub hj) hne h.2
      have hhi : (∑ j ∈ (majorArcIndices Q).filter (fun j => Q0 < j.1),
          arcTerm N (Q : ℝ) (majorProfile N) j x) = majorProfile N i₀.1 (arcCoordinate i₀ x) := by
        rw [Finset.sum_eq_single i₀]
        · simp [arcTerm, hxi₀]
        · intro j hj hne; simp [arcTerm, huniq j (Finset.mem_filter.mp hj).1 hne]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hi₀, by omega⟩) h
      rw [hsk0, zero_add, hhi]
  · push Not at hex
    have hrem0 : arcRem N Q0 Q w x = 0 := by
      unfold arcRem arcSkirt arcModelHigh
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro j hj; simp [arcTerm, hex j (Finset.mem_filter.mp hj).1]
      · intro j hj; unfold arcTermAnn; rw [ite_eq_right]; intro h; exact (not_le_of_gt (hex j (hsub hj))) h.2
    rw [hrem0, norm_zero]; exact norm_nonneg _

lemma norm_arcMid_le_arcModel {N : ℝ} {Qlo Q0 Q : ℕ} {w1 w2 : ℕ → ℝ}
    (hN : 0 < N) (hQlo : Qlo ≤ Q0) (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hw2 : ∀ q, 1 ≤ q → q ≤ Q0 → w2 q ≤ arcWidth N (Q : ℝ) q) (x : AddCircle (1 : ℝ)) :
    ‖arcMid N Qlo Q0 w1 w2 x‖ ≤ ‖arcModel N (Q : ℝ) Q (majorProfile N) x‖ := by
  have hsub0 : majorArcIndices Q0 ⊆ majorArcIndices Q := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hi
    exact mem_majorArcIndices.mpr ⟨h1, h2.trans hQ0Q, h3, h4⟩
  have hsublo : majorArcIndices Qlo ⊆ majorArcIndices Q := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hi
    exact mem_majorArcIndices.mpr ⟨h1, h2.trans (hQlo.trans hQ0Q), h3, h4⟩
  by_cases hex : ∃ i ∈ majorArcIndices Q, |arcCoordinate i x| ≤ arcWidth N (Q : ℝ) i.1
  · obtain ⟨i₀, hi₀, hxi₀⟩ := hex
    have huniq : ∀ j ∈ majorArcIndices Q, j ≠ i₀ → ¬ |arcCoordinate j x| ≤ arcWidth N (Q : ℝ) j.1 :=
      fun j hj hne hxj => hne (disjoint_arc_unique hN h3Q2 hj hi₀ x hxj hxi₀)
    have hmod : arcModel N (Q : ℝ) Q (majorProfile N) x = majorProfile N i₀.1 (arcCoordinate i₀ x) := by
      unfold arcModel
      rw [Finset.sum_eq_single i₀]
      · simp [arcTerm, hxi₀]
      · intro j hj hne; simp [arcTerm, huniq j hj hne]
      · intro h; exact absurd hi₀ h
    rw [hmod]
    unfold arcMid
    by_cases h1 : i₀.1 ≤ Qlo
    · have hi₀_lo : i₀ ∈ majorArcIndices Qlo := by
        obtain ⟨ha, _, hc, hd⟩ := mem_majorArcIndices.mp hi₀
        exact mem_majorArcIndices.mpr ⟨ha, h1, hc, hd⟩
      have hs2 : (∑ j ∈ (majorArcIndices Q0).filter (fun j => Qlo < j.1), arcTermCore N w2 j x) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          obtain ⟨hj0, hjgt⟩ := Finset.mem_filter.mp hj
          obtain ⟨hja, hjb, _, _⟩ := mem_majorArcIndices.mp hj0
          have hne : j ≠ i₀ := fun he => by subst he; omega
          unfold arcTermCore; rw [ite_eq_right]
          intro h; exact huniq j (hsub0 hj0) hne (h.trans (hw2 j.1 hja hjb))
      have hs1 : (∑ j ∈ majorArcIndices Qlo, arcTermAnn N w1 w2 j x) = arcTermAnn N w1 w2 i₀ x := by
        rw [Finset.sum_eq_single i₀]
        · intro j hj hne
          obtain ⟨hja, hjb, _, _⟩ := mem_majorArcIndices.mp hj
          unfold arcTermAnn; rw [ite_eq_right]
          intro h; exact huniq j (hsublo hj) hne (h.2.trans (hw2 j.1 hja (hjb.trans hQlo)))
        · intro h; exact absurd hi₀_lo h
      rw [hs2, add_zero, hs1]
      unfold arcTermAnn; split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    · have hs1 : (∑ j ∈ majorArcIndices Qlo, arcTermAnn N w1 w2 j x) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          obtain ⟨hja, hjb, _, _⟩ := mem_majorArcIndices.mp hj
          have hne : j ≠ i₀ := fun he => by subst he; exact h1 hjb
          unfold arcTermAnn; rw [ite_eq_right]
          intro h; exact huniq j (hsublo hj) hne (h.2.trans (hw2 j.1 hja (hjb.trans hQlo)))
      by_cases h2 : i₀.1 ≤ Q0
      · have hi₀_0 : i₀ ∈ (majorArcIndices Q0).filter (fun j => Qlo < j.1) := by
          obtain ⟨ha, _, hc, hd⟩ := mem_majorArcIndices.mp hi₀
          exact Finset.mem_filter.mpr ⟨mem_majorArcIndices.mpr ⟨ha, h2, hc, hd⟩, by omega⟩
        have hs2 : (∑ j ∈ (majorArcIndices Q0).filter (fun j => Qlo < j.1), arcTermCore N w2 j x) =
            arcTermCore N w2 i₀ x := by
          rw [Finset.sum_eq_single i₀]
          · intro j hj hne
            obtain ⟨hj0, _⟩ := Finset.mem_filter.mp hj
            obtain ⟨hja, hjb, _, _⟩ := mem_majorArcIndices.mp hj0
            unfold arcTermCore; rw [ite_eq_right]
            intro h; exact huniq j (hsub0 hj0) hne (h.trans (hw2 j.1 hja hjb))
          · intro h; exact absurd hi₀_0 h
        rw [hs1, zero_add, hs2]
        unfold arcTermCore; split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
      · have hs2 : (∑ j ∈ (majorArcIndices Q0).filter (fun j => Qlo < j.1), arcTermCore N w2 j x) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            obtain ⟨hj0, _⟩ := Finset.mem_filter.mp hj
            obtain ⟨hja, hjb, _, _⟩ := mem_majorArcIndices.mp hj0
            have hne : j ≠ i₀ := fun he => by subst he; exact h2 hjb
            unfold arcTermCore; rw [ite_eq_right]
            intro h; exact huniq j (hsub0 hj0) hne (h.trans (hw2 j.1 hja hjb))
        rw [hs1, hs2, add_zero, norm_zero]; exact norm_nonneg _
  · push Not at hex
    have hmid0 : arcMid N Qlo Q0 w1 w2 x = 0 := by
      unfold arcMid
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro j hj
        obtain ⟨hj0, _⟩ := Finset.mem_filter.mp hj
        obtain ⟨hja, hjb, _, _⟩ := mem_majorArcIndices.mp hj0
        unfold arcTermCore; rw [ite_eq_right]
        intro h; exact (not_le_of_gt (hex j (hsub0 hj0))) (h.trans (hw2 j.1 hja hjb))
      · intro j hj
        obtain ⟨hja, hjb, _, _⟩ := mem_majorArcIndices.mp hj
        unfold arcTermAnn; rw [ite_eq_right]
        intro h; exact (not_le_of_gt (hex j (hsublo hj))) (h.2.trans (hw2 j.1 hja (hjb.trans hQlo)))
    rw [hmid0, norm_zero]; exact norm_nonneg _

lemma arcRem_L2_le {N : ℝ} {Q0 Q : ℕ} {w : ℕ → ℝ}
    (hN : 0 < N) (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hw : ∀ q, 1 ≤ q → q ≤ Q0 → w q ≤ arcWidth N (Q : ℝ) q) :
    ∫ x, ‖arcRem N Q0 Q w x‖ ^ 2 ∂haarAddCircle ≤
      ∫ x, ‖arcModel N (Q : ℝ) Q (majorProfile N) x‖ ^ 2 ∂haarAddCircle := by
  have h1 := (arcRem_memLp hN Q0 Q w 2).integrable_norm_pow (by norm_num)
  have h2 := (arcModel_memLp N (Q : ℝ) Q (majorProfile N) (majorProfile_continuous hN) 2).integrable_norm_pow (by norm_num)
  exact MeasureTheory.integral_mono h1 h2 fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_arcRem_le_arcModel hN hQ0Q h3Q2 hw x) 2

lemma arcMid_L2_le {N : ℝ} {Qlo Q0 Q : ℕ} {w1 w2 : ℕ → ℝ}
    (hN : 0 < N) (hQlo : Qlo ≤ Q0) (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hw2 : ∀ q, 1 ≤ q → q ≤ Q0 → w2 q ≤ arcWidth N (Q : ℝ) q) :
    ∫ x, ‖arcMid N Qlo Q0 w1 w2 x‖ ^ 2 ∂haarAddCircle ≤
      ∫ x, ‖arcModel N (Q : ℝ) Q (majorProfile N) x‖ ^ 2 ∂haarAddCircle := by
  have h1 := (arcMid_memLp hN Qlo Q0 w1 w2 2).integrable_norm_pow (by norm_num)
  have h2 := (arcModel_memLp N (Q : ℝ) Q (majorProfile N) (majorProfile_continuous hN) 2).integrable_norm_pow (by norm_num)
  exact MeasureTheory.integral_mono h1 h2 fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_arcMid_le_arcModel hN hQlo hQ0Q h3Q2 hw2 x) 2

private lemma integral_inv_pow4_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t⁻¹ ^ 4 ≤ a⁻¹ ^ 3 / 3 := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun u : ℝ => -(u⁻¹ ^ 3) / 3) (t⁻¹ ^ 4) t := by
    intro t ht
    have hta : 0 < t := lt_of_lt_of_le ha (by rw [Set.uIcc_of_le hab] at ht; exact ht.1)
    have h1 : HasDerivAt (fun u : ℝ => u ^ (-3 : ℤ)) ((-3 : ℤ) * t ^ (-3 - 1 : ℤ)) t :=
      hasDerivAt_zpow (-3 : ℤ) t (Or.inl hta.ne')
    have h2 : HasDerivAt (fun u : ℝ => -(u ^ (-3 : ℤ)) / 3) (-((-3 : ℤ) * t ^ (-3 - 1 : ℤ)) / 3) t :=
      (h1.neg).div_const 3
    have hfun : (fun u : ℝ => -(u ^ (-3 : ℤ)) / 3) = (fun u : ℝ => -(u⁻¹ ^ 3) / 3) := by
      ext u; simp [zpow_neg, inv_pow]
    have hval : -((-3 : ℤ) * t ^ (-3 - 1 : ℤ)) / 3 = t⁻¹ ^ 4 := by
      rw [show (-3 - 1 : ℤ) = -(4 : ℕ) by norm_num, zpow_neg, zpow_natCast, inv_pow]; push_cast; ring
    rwa [hfun, hval] at h2
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹ ^ 4) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact ContinuousOn.pow (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc a b) =>
      (lt_of_lt_of_le ha ht.1).ne') 4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hb3 : 0 ≤ b⁻¹ ^ 3 / 3 := by positivity
  linarith

private lemma norm_majorProfile_le_inv_abs {N : ℝ} {q : ℕ} (_hN : 0 < N) (hq : 0 < q) {t : ℝ} (ht : t ≠ 0) :
    ‖majorProfile N q t‖ ≤ 1 / ((q.totient : ℝ) * (2 * Real.pi * |t|)) := by
  unfold majorProfile
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [norm_div, norm_div, Complex.norm_natCast]
  have hden : 2 * Real.pi * |t| ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I‖ := by
    have hsq : (2 * Real.pi * |t|) ^ 2 ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I‖ ^ 2 := by
      rw [norm_archDen_sq]
      have : (2 * Real.pi * |t|) ^ 2 = (2 * Real.pi * t) ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [this]; linarith [sq_nonneg N⁻¹]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hμ : ‖((moebius q : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_le q
  have hpos : 0 < 2 * Real.pi * |t| := mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr ht)
  calc ‖((moebius q : ℤ) : ℂ)‖ / (q.totient : ℝ) /
        ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I‖
      ≤ (1 / (q.totient : ℝ)) / (2 * Real.pi * |t|) := by
        calc _ ≤ (1 / (q.totient : ℝ)) / ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I‖ :=
              div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hμ hφ.le) (norm_nonneg _)
          _ ≤ (1 / (q.totient : ℝ)) / (2 * Real.pi * |t|) :=
              div_le_div_of_nonneg_left (by positivity) hpos hden
    _ = 1 / ((q.totient : ℝ) * (2 * Real.pi * |t|)) := by rw [div_div]

lemma annulus_sum_L4_le {N Cw : ℝ} {Q0 Q : ℕ} {hi : ℕ → ℝ}
    (hN : 3 ≤ N) (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hCw : 0 < Cw)
    (hhi : ∀ q, 1 ≤ q → q ≤ Q0 → 1 / (Cw * (q : ℝ)) ≤ hi q ∧ hi q ≤ arcWidth N (Q : ℝ) q) :
    ∫ x, ‖∑ i ∈ majorArcIndices Q0, arcTermAnn N (fun q => 1 / (Cw * (q : ℝ))) hi i x‖ ^ 4
        ∂haarAddCircle ≤
      8 * Cw ^ 3 * (Q0 : ℝ) * (Real.log (3 * N)) ^ 3 := by
  have hN0 : 0 < N := by linarith
  have hQN : (Q : ℝ) ≤ N := by
    have h1 : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (hQ0.trans hQ0Q)
      nlinarith
    nlinarith
  have hsub : majorArcIndices Q0 ⊆ majorArcIndices Q := fun i hi_m => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hi_m
    exact mem_majorArcIndices.mpr ⟨h1, h2.trans hQ0Q, h3, h4⟩
  -- Pointwise disjointness turns `‖∑‖^4` into `∑ ‖·‖^4`
  have hpt_sum : ∀ x : AddCircle (1 : ℝ),
      ‖∑ i ∈ majorArcIndices Q0, arcTermAnn N (fun q => 1 / (Cw * (q : ℝ))) hi i x‖ ^ 4 =
        ∑ i ∈ majorArcIndices Q0, ‖arcTermAnn N (fun q => 1 / (Cw * (q : ℝ))) hi i x‖ ^ 4 := by
    intro x
    by_cases hex : ∃ i ∈ majorArcIndices Q0,
        1 / (Cw * (i.1 : ℝ)) < |arcCoordinate i x| ∧ |arcCoordinate i x| ≤ hi i.1
    · obtain ⟨i₀, hi₀, hxi₀⟩ := hex
      obtain ⟨hq1, hq2, _, _⟩ := mem_majorArcIndices.mp hi₀
      have huniq : ∀ j ∈ majorArcIndices Q0, j ≠ i₀ →
          arcTermAnn N (fun q => 1 / (Cw * (q : ℝ))) hi j x = 0 := fun j hj hne => by
        obtain ⟨hj1, hj2, _, _⟩ := mem_majorArcIndices.mp hj
        unfold arcTermAnn; rw [ite_eq_right]
        intro hxj
        exact hne (disjoint_arc_unique hN0 h3Q2 (hsub hj) (hsub hi₀) x
          (hxj.2.trans (hhi j.1 hj1 hj2).2) (hxi₀.2.trans (hhi i₀.1 hq1 hq2).2))
      rw [Finset.sum_eq_single i₀ (fun j hj hne => huniq j hj hne) (fun h => absurd hi₀ h)]
      rw [Finset.sum_eq_single i₀ (fun j hj hne => by rw [huniq j hj hne, norm_zero, zero_pow (by norm_num)])
        (fun h => absurd hi₀ h)]
    · push Not at hex
      have h0 : ∀ i ∈ majorArcIndices Q0, arcTermAnn N (fun q => 1 / (Cw * (q : ℝ))) hi i x = 0 :=
        fun i hmi => by
          unfold arcTermAnn; rw [ite_eq_right]; intro h; exact (not_le_of_gt (hex i hmi h.1)) h.2
      rw [Finset.sum_eq_zero h0, norm_zero, zero_pow (by norm_num),
        Finset.sum_eq_zero fun i hmi => by rw [h0 i hmi, norm_zero, zero_pow (by norm_num)]]
  simp_rw [hpt_sum]
  rw [MeasureTheory.integral_finsetSum _ fun i _ =>
    (arcTermAnn_memLp hN0 (fun q => 1 / (Cw * (q : ℝ))) hi i 4).integrable_norm_pow (by norm_num)]
  -- Bound each individual arc integral
  have hterm : ∀ i ∈ majorArcIndices Q0,
      ∫ x, ‖arcTermAnn N (fun q => 1 / (Cw * (q : ℝ))) hi i x‖ ^ 4 ∂haarAddCircle ≤
        Cw ^ 3 * (i.1 : ℝ) ^ 3 / (i.1.totient : ℝ) ^ 4 := by
    intro i hmi
    obtain ⟨hq1, hq2, _, _⟩ := mem_majorArcIndices.mp hmi
    have hq_pos : (0 : ℝ) < (i.1 : ℝ) := by exact_mod_cast hq1
    have hφ_pos : (0 : ℝ) < (i.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    let a0 : ℝ := 1 / (Cw * (i.1 : ℝ))
    let b0 : ℝ := hi i.1
    have ha0_pos : 0 < a0 := by dsimp [a0]; positivity
    have hab : a0 ≤ b0 := (hhi i.1 hq1 hq2).1
    have hb0_half : b0 ≤ 1 / 2 := by
      have hw_le := (hhi i.1 hq1 hq2).2
      have h1 : arcWidth N (Q : ℝ) i.1 ≤ 1 / 2 := by
        unfold arcWidth
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hq1
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (hQ0.trans hQ0Q)
        nlinarith
      exact hw_le.trans h1
    -- Express circle integral as interval integral over `(-1/2, 1/2]` via `AddCircle.integral_preimage`
    have hshift : ∫ x : AddCircle (1 : ℝ), ‖arcTermAnn N (fun q => 1 / (Cw * (q : ℝ))) hi i x‖ ^ 4 ∂haarAddCircle =
        ∫ x : AddCircle (1 : ℝ),
          (if a0 < |arcCoordinate i (x + (arcCenter i : AddCircle (1 : ℝ)))| ∧
              |arcCoordinate i (x + (arcCenter i : AddCircle (1 : ℝ)))| ≤ b0
           then ‖majorProfile N i.1 (arcCoordinate i (x + (arcCenter i : AddCircle (1 : ℝ))))‖ ^ 4
           else 0) ∂haarAddCircle := by
      rw [← MeasureTheory.integral_add_right_eq_self (μ := haarAddCircle) _ (arcCenter i : AddCircle (1 : ℝ))]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [arcTermAnn]
      split_ifs <;> simp
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [hshift, ← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (-1 / 2 : ℝ))]
    have hrew_Ioc : ∫ t in Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1),
          (if a0 < |arcCoordinate i (((t : ℝ) : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ)))| ∧
              |arcCoordinate i (((t : ℝ) : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ)))| ≤ b0
           then ‖majorProfile N i.1 (arcCoordinate i (((t : ℝ) : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ))))‖ ^ 4
           else 0) =
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (if a0 < |t| ∧ |t| ≤ b0 then ‖majorProfile N i.1 t‖ ^ 4 else 0) := by
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, intervalIntegral.integral_of_le (by norm_num)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hcoord : arcCoordinate i (((t : ℝ) : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ))) = t := by
        unfold arcCoordinate
        rw [add_sub_cancel_right]
        have hmem : t ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := by
          rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
        exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem)
      rw [hcoord]
    rw [hrew_Ioc]
    -- Split `[-1/2, 1/2]` into `[-b0, -a0]` and `[a0, b0]` using `‖majorProfile‖^4 ≤ ... * t⁻¹^4`
    let g : ℝ → ℝ := fun t => if a0 < |t| ∧ |t| ≤ b0 then ‖majorProfile N i.1 t‖ ^ 4 else 0
    let U : ℝ → ℝ := fun t => if a0 < |t| ∧ |t| ≤ b0 then
        (1 / ((i.1.totient : ℝ) ^ 4 * (2 * Real.pi) ^ 4)) * |t|⁻¹ ^ 4 else 0
    have hg_le : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), g t ≤ U t := fun t _ => by
      dsimp only [g, U]
      split_ifs with h
      · have ht0 : t ≠ 0 := fun h0 => by rw [h0, abs_zero] at h; linarith [h.1]
        have hmp := norm_majorProfile_le_inv_abs hN0 hq1 ht0
        have h4 := pow_le_pow_left₀ (norm_nonneg _) hmp 4
        calc ‖majorProfile N i.1 t‖ ^ 4
            ≤ (1 / ((i.1.totient : ℝ) * (2 * Real.pi * |t|))) ^ 4 := h4
          _ = (1 / ((i.1.totient : ℝ) ^ 4 * (2 * Real.pi) ^ 4)) * |t|⁻¹ ^ 4 := by
              rw [div_pow, one_pow, mul_pow, mul_pow, inv_pow]; ring
      · exact le_rfl
    have hg_ii : IntervalIntegrable g volume (-1 / 2) (1 / 2) := by
      have hcont := (majorProfile_continuous hN0 i.1).norm.pow 4
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) hcont.continuousOn
      have hmeas : Measurable g :=
        Measurable.ite ((measurableSet_lt measurable_const measurable_id.abs).inter
          (measurableSet_le measurable_id.abs measurable_const)) hcont.measurable measurable_const
      refine (intervalIntegrable_const (c := max M 0)).mono_fun' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le (by norm_num)] at ht
      dsimp only [g]; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        have hMt := hM t ⟨ht.1.le, ht.2⟩
        simp only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hMt
        exact hMt.trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _
    have hU_ii : IntervalIntegrable U volume (-1 / 2) (1 / 2) := by
      let B : ℝ := (1 / ((i.1.totient : ℝ) ^ 4 * (2 * Real.pi) ^ 4)) * a0⁻¹ ^ 4
      have hmeas : Measurable U :=
        Measurable.ite ((measurableSet_lt measurable_const measurable_id.abs).inter
          (measurableSet_le measurable_id.abs measurable_const))
          (measurable_const.mul (measurable_id.abs.inv.pow_const 4)) measurable_const
      refine (intervalIntegrable_const (c := B)).mono_fun' hmeas.aestronglyMeasurable ?_
      filter_upwards with t
      dsimp only [U, B]; split_ifs with h
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (inv_anti₀ ha0_pos h.1.le) 4) (by positivity)
      · rw [norm_zero]; positivity
    have hU_even : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), U t = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), U t := by
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
        rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hU_ii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h0_mem))
        (hU_ii.mono_set (Set.uIcc_subset_uIcc h0_mem Set.right_mem_uIcc))]
      have hneg : ∫ t in (-1 / 2 : ℝ)..(0 : ℝ), U t = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), U t := by
        have heven : ∀ t, U t = U (-t) := fun t => by dsimp only [U]; rw [abs_neg]
        calc ∫ t in (-1 / 2 : ℝ)..(0 : ℝ), U t
            = ∫ t in (-1 / 2 : ℝ)..(0 : ℝ), U (-t) := intervalIntegral.integral_congr fun t _ => heven t
          _ = ∫ t in -(0 : ℝ)..-(-1 / 2 : ℝ), U t := intervalIntegral.integral_comp_neg U
          _ = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), U t := by norm_num
      linarith
    have hU_pos_eq : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), U t =
        (1 / ((i.1.totient : ℝ) ^ 4 * (2 * Real.pi) ^ 4)) * ∫ t in a0..b0, t⁻¹ ^ 4 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        intervalIntegral.integral_of_le hab, ← integral_const_mul]
      have hsub_Ioc : Set.Ioc a0 b0 ⊆ Set.Ioc (0 : ℝ) (1 / 2 : ℝ) := fun t ht =>
        ⟨lt_trans ha0_pos ht.1, ht.2.trans hb0_half⟩
      have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2 : ℝ),
          U t = (Set.Ioc a0 b0).indicator
            (fun u => (1 / ((i.1.totient : ℝ) ^ 4 * (2 * Real.pi) ^ 4)) * u⁻¹ ^ 4) t := fun t ht => by
        dsimp only [U]
        rw [abs_of_pos ht.1]
        by_cases hm : t ∈ Set.Ioc a0 b0
        · simp only [Set.mem_Ioc] at hm
          rw [Set.indicator_of_mem hm, ite_eq_left hm]
        · rw [Set.indicator_of_notMem hm, ite_eq_right]
          intro h; exact hm h
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
        MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub_Ioc]
    have hstep := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hg_ii hU_ii hg_le
    have hpi4 : (2 : ℝ) / (3 * (2 * Real.pi) ^ 4) ≤ 1 := by
      have : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have h1 : (1296 : ℝ) ≤ (2 * Real.pi) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) this 4]
      rw [div_le_one (by positivity)]; linarith
    have ha0_inv : a0⁻¹ ^ 3 = Cw ^ 3 * (i.1 : ℝ) ^ 3 := by
      dsimp only [a0]; rw [one_div, inv_inv, mul_pow]
    calc ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g t
        ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), U t := hstep
      _ = 2 * ((1 / ((i.1.totient : ℝ) ^ 4 * (2 * Real.pi) ^ 4)) * ∫ t in a0..b0, t⁻¹ ^ 4) := by
          rw [hU_even, hU_pos_eq]
      _ ≤ 2 * ((1 / ((i.1.totient : ℝ) ^ 4 * (2 * Real.pi) ^ 4)) * (a0⁻¹ ^ 3 / 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (integral_inv_pow4_le ha0_pos hab) (by positivity)) (by norm_num)
      _ = (2 / (3 * (2 * Real.pi) ^ 4)) * (Cw ^ 3 * (i.1 : ℝ) ^ 3 / (i.1.totient : ℝ) ^ 4) := by
          rw [ha0_inv]; ring
      _ ≤ 1 * (Cw ^ 3 * (i.1 : ℝ) ^ 3 / (i.1.totient : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hpi4 (by positivity)
      _ = Cw ^ 3 * (i.1 : ℝ) ^ 3 / (i.1.totient : ℝ) ^ 4 := one_mul _
  -- Sum over `(q, a) ∈ majorArcIndices Q0`
  have hsum1 := Finset.sum_le_sum hterm
  have hgroup : ∑ i ∈ majorArcIndices Q0, Cw ^ 3 * (i.1 : ℝ) ^ 3 / (i.1.totient : ℝ) ^ 4 =
      Cw ^ 3 * ∑ q ∈ Finset.Icc 1 Q0, ((q : ℝ) / (q.totient : ℝ)) ^ 3 := by
    rw [sum_arcIndices Q0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range q).filter (fun a => a.Coprime q)).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      exact congrArg Finset.card (Finset.filter_congr fun a _ => Nat.coprime_comm)
    rw [hcard]
    have hφ_ne : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1).ne'
    field_simp [hφ_ne]
  have hrat_sum : ∑ q ∈ Finset.Icc 1 Q0, ((q : ℝ) / (q.totient : ℝ)) ^ 3 ≤
      8 * (Q0 : ℝ) * (Real.log (3 * N)) ^ 3 := by
    calc ∑ q ∈ Finset.Icc 1 Q0, ((q : ℝ) / (q.totient : ℝ)) ^ 3
        ≤ ∑ _q ∈ Finset.Icc 1 Q0, (2 * Real.log (3 * N)) ^ 3 := Finset.sum_le_sum fun q hq => by
          obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
          have hqN : (q : ℝ) ≤ N := (by exact_mod_cast (hq2.trans hQ0Q) : (q : ℝ) ≤ (Q : ℝ)).trans hQN
          exact pow_le_pow_left₀ (by positivity) (totient_ratio_le_two_log hq1 hN hqN) 3
      _ = (Q0 : ℝ) * (2 * Real.log (3 * N)) ^ 3 := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ = 8 * (Q0 : ℝ) * (Real.log (3 * N)) ^ 3 := by ring
  calc ∑ i ∈ majorArcIndices Q0, ∫ x, ‖arcTermAnn N (fun q => 1 / (Cw * (q : ℝ))) hi i x‖ ^ 4 ∂haarAddCircle
      ≤ Cw ^ 3 * ∑ q ∈ Finset.Icc 1 Q0, ((q : ℝ) / (q.totient : ℝ)) ^ 3 := hsum1.trans_eq hgroup
    _ ≤ Cw ^ 3 * (8 * (Q0 : ℝ) * (Real.log (3 * N)) ^ 3) := mul_le_mul_of_nonneg_left hrat_sum (by positivity)
    _ = 8 * Cw ^ 3 * (Q0 : ℝ) * (Real.log (3 * N)) ^ 3 := by ring

lemma arcRem_L4_le {N Cw : ℝ} {Q0 Q : ℕ}
    (hN : 3 ≤ N) (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hCw : 0 < Cw) (hw : ∀ q, 1 ≤ q → q ≤ Q0 → 1 / (Cw * (q : ℝ)) ≤ arcWidth N (Q : ℝ) q) :
    ∫ x, ‖arcRem N Q0 Q (fun q => 1 / (Cw * (q : ℝ))) x‖ ^ 4 ∂haarAddCircle ≤
      8 * Cw ^ 3 * (Q0 : ℝ) * (Real.log (3 * N)) ^ 3 + 32 * N ^ 3 * (Real.log (3 * N)) ^ 3 / (Q0 : ℝ) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hsub : majorArcIndices Q0 ⊆ majorArcIndices Q := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hi
    exact mem_majorArcIndices.mpr ⟨h1, h2.trans hQ0Q, h3, h4⟩
  have hdisj : ∀ x : AddCircle (1 : ℝ),
      arcSkirt N Q0 Q (fun q => 1 / (Cw * (q : ℝ))) x = 0 ∨ arcModelHigh N Q0 Q x = 0 := by
    intro x
    by_cases h1 : ∃ i ∈ majorArcIndices Q0, |arcCoordinate i x| ≤ arcWidth N (Q : ℝ) i.1
    · right
      obtain ⟨i₀, hi₀, hxi₀⟩ := h1
      obtain ⟨_, hi₀le, _, _⟩ := mem_majorArcIndices.mp hi₀
      unfold arcModelHigh
      refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨hjQ, hjgt⟩ := Finset.mem_filter.mp hj
      have hne : j ≠ i₀ := fun he => by subst he; omega
      unfold arcTerm; rw [ite_eq_right]
      intro hxj; exact hne (disjoint_arc_unique hN0 h3Q2 hjQ (hsub hi₀) x hxj hxi₀)
    · left
      push Not at h1
      unfold arcSkirt
      refine Finset.sum_eq_zero fun i hi => ?_
      unfold arcTermAnn; rw [ite_eq_right]
      intro h; exact (not_le_of_gt (h1 i hi)) h.2
  have hpt : ∀ x, ‖arcRem N Q0 Q (fun q => 1 / (Cw * (q : ℝ))) x‖ ^ 4 =
      ‖arcSkirt N Q0 Q (fun q => 1 / (Cw * (q : ℝ))) x‖ ^ 4 + ‖arcModelHigh N Q0 Q x‖ ^ 4 := fun x => by
    unfold arcRem
    rcases hdisj x with h | h
    · rw [h, zero_add, norm_zero, zero_pow (by norm_num), zero_add]
    · rw [h, add_zero, norm_zero, zero_pow (by norm_num), add_zero]
  simp_rw [hpt]
  rw [MeasureTheory.integral_add
    ((arcSkirt_memLp hN0 Q0 Q _ 4).integrable_norm_pow (by norm_num))
    ((arcModelHigh_memLp hN0 Q0 Q 4).integrable_norm_pow (by norm_num))]
  have hQN : (Q : ℝ) ≤ N := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (hQ0.trans hQ0Q)
    nlinarith
  exact add_le_add
    (annulus_sum_L4_le hN hQ0 hQ0Q h3Q2 hCw (fun q h1 h2 => ⟨hw q h1 h2, le_rfl⟩))
    (arcModelHigh_L4_le hN hQ0 hQ0Q h3Q2 hQN)

lemma arcMid_L4_le {N Cw1 : ℝ} {Qlo Q0 Q : ℕ} {w2 : ℕ → ℝ}
    (hN : 3 ≤ N) (hQlo : 1 ≤ Qlo) (hQlo0 : Qlo ≤ Q0) (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hCw1 : 0 < Cw1)
    (hw12 : ∀ q, 1 ≤ q → q ≤ Q0 → 1 / (Cw1 * (q : ℝ)) ≤ w2 q ∧ w2 q ≤ arcWidth N (Q : ℝ) q) :
    ∫ x, ‖arcMid N Qlo Q0 (fun q => 1 / (Cw1 * (q : ℝ))) w2 x‖ ^ 4 ∂haarAddCircle ≤
      8 * Cw1 ^ 3 * (Qlo : ℝ) * (Real.log (3 * N)) ^ 3 + 32 * N ^ 3 * (Real.log (3 * N)) ^ 3 / (Qlo : ℝ) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hsub0 : majorArcIndices Q0 ⊆ majorArcIndices Q := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hi
    exact mem_majorArcIndices.mpr ⟨h1, h2.trans hQ0Q, h3, h4⟩
  have hsublo : majorArcIndices Qlo ⊆ majorArcIndices Q := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hi
    exact mem_majorArcIndices.mpr ⟨h1, h2.trans (hQlo0.trans hQ0Q), h3, h4⟩
  let A1 : AddCircle (1 : ℝ) → ℂ := fun x => ∑ i ∈ majorArcIndices Qlo, arcTermAnn N (fun q => 1 / (Cw1 * (q : ℝ))) w2 i x
  let A2 : AddCircle (1 : ℝ) → ℂ := fun x => ∑ i ∈ (majorArcIndices Q0).filter (fun i => Qlo < i.1), arcTermCore N w2 i x
  have hA1_mem : MemLp A1 4 haarAddCircle := memLp_finsetSum _ fun i _ => arcTermAnn_memLp hN0 _ w2 i 4
  have hA2_mem : MemLp A2 4 haarAddCircle := memLp_finsetSum _ fun i _ => arcTermCore_memLp hN0 w2 i 4
  have hdisj : ∀ x, A1 x = 0 ∨ A2 x = 0 := fun x => by
    by_cases h1 : ∃ i ∈ majorArcIndices Qlo, |arcCoordinate i x| ≤ arcWidth N (Q : ℝ) i.1
    · right
      obtain ⟨i₀, hi₀, hxi₀⟩ := h1
      obtain ⟨_, hi₀le, _, _⟩ := mem_majorArcIndices.mp hi₀
      refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨hj0, hjgt⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj1, hj2, _, _⟩ := mem_majorArcIndices.mp hj0
      have hne : j ≠ i₀ := fun he => by subst he; omega
      unfold arcTermCore; rw [ite_eq_right]
      intro h; exact hne (disjoint_arc_unique hN0 h3Q2 (hsub0 hj0) (hsublo hi₀) x
        (h.trans (hw12 j.1 hj1 hj2).2) hxi₀)
    · left; push Not at h1
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨hi1, hi2, _, _⟩ := mem_majorArcIndices.mp hi
      unfold arcTermAnn; rw [ite_eq_right]
      intro h; exact (not_le_of_gt (h1 i hi)) (h.2.trans (hw12 i.1 hi1 (hi2.trans hQlo0)).2)
  have hA2_le : ∀ x, ‖A2 x‖ ≤ ‖arcModelHigh N Qlo Q x‖ := fun x => by
    by_cases hex : ∃ i ∈ (majorArcIndices Q0).filter (fun i => Qlo < i.1), |arcCoordinate i x| ≤ w2 i.1
    · obtain ⟨i₀, hi₀, hxi₀⟩ := hex
      obtain ⟨hi₀0, hi₀gt⟩ := Finset.mem_filter.mp hi₀
      obtain ⟨h1, h2, _, _⟩ := mem_majorArcIndices.mp hi₀0
      have hxi₀' : |arcCoordinate i₀ x| ≤ arcWidth N (Q : ℝ) i₀.1 := hxi₀.trans (hw12 i₀.1 h1 h2).2
      have hA2_eq : A2 x = majorProfile N i₀.1 (arcCoordinate i₀ x) := by
        dsimp only [A2]
        rw [Finset.sum_eq_single i₀]
        · simp [arcTermCore, hxi₀]
        · intro j hj hne
          obtain ⟨hj0, _⟩ := Finset.mem_filter.mp hj
          obtain ⟨hj1, hj2, _, _⟩ := mem_majorArcIndices.mp hj0
          unfold arcTermCore; rw [ite_eq_right]
          intro h; exact hne (disjoint_arc_unique hN0 h3Q2 (hsub0 hj0) (hsub0 hi₀0) x
            (h.trans (hw12 j.1 hj1 hj2).2) hxi₀')
        · intro h; exact absurd hi₀ h
      have hHi_eq : arcModelHigh N Qlo Q x = majorProfile N i₀.1 (arcCoordinate i₀ x) := by
        unfold arcModelHigh
        rw [Finset.sum_eq_single i₀]
        · simp [arcTerm, hxi₀']
        · intro j hj hne
          unfold arcTerm; rw [ite_eq_right]
          intro h; exact hne (disjoint_arc_unique hN0 h3Q2 (Finset.mem_filter.mp hj).1 (hsub0 hi₀0) x h hxi₀')
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hsub0 hi₀0, hi₀gt⟩) h
      rw [hA2_eq, hHi_eq]
    · push Not at hex
      have h0 : A2 x = 0 := Finset.sum_eq_zero fun i hi => by
        unfold arcTermCore; rw [ite_eq_right]; exact not_le_of_gt (hex i hi)
      rw [h0, norm_zero]; exact norm_nonneg _
  have hpt : ∀ x, ‖arcMid N Qlo Q0 (fun q => 1 / (Cw1 * (q : ℝ))) w2 x‖ ^ 4 = ‖A1 x‖ ^ 4 + ‖A2 x‖ ^ 4 := fun x => by
    change ‖A1 x + A2 x‖ ^ 4 = _
    rcases hdisj x with h | h <;> simp [h]
  simp_rw [hpt]
  rw [MeasureTheory.integral_add
    (hA1_mem.integrable_norm_pow (by norm_num)) (hA2_mem.integrable_norm_pow (by norm_num))]
  have h2_le : ∫ x, ‖A2 x‖ ^ 4 ∂haarAddCircle ≤ ∫ x, ‖arcModelHigh N Qlo Q x‖ ^ 4 ∂haarAddCircle :=
    MeasureTheory.integral_mono (hA2_mem.integrable_norm_pow (by norm_num))
      ((arcModelHigh_memLp hN0 Qlo Q 4).integrable_norm_pow (by norm_num))
      (fun x => pow_le_pow_left₀ (norm_nonneg _) (hA2_le x) 4)
  have hQN : (Q : ℝ) ≤ N := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast ((hQlo.trans hQlo0).trans hQ0Q)
    nlinarith
  exact add_le_add
    (annulus_sum_L4_le hN hQlo (hQlo0.trans hQ0Q) h3Q2 hCw1 (fun q h1 h2 => hw12 q h1 (h2.trans hQlo0)))
    (h2_le.trans (arcModelHigh_L4_le hN hQlo (hQlo0.trans hQ0Q) h3Q2 hQN))

/-! ### Part 5: Two-coefficient shifted arc uniqueness and `arcIn * arcRem = 0` -/

private lemma unique_arc_shifted_AB_sep {N y s t : ℝ} {A B Q0 Q_A Q_B q1 q2 : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hN : 0 < N) (hQ0 : 1 ≤ Q0) (hQ0B : Q0 ≤ Q_B)
    (hq1 : 0 < q1) (hq1Q0 : q1 ≤ Q0) (hq2 : 0 < q2) (hq2QB : q2 ≤ Q_B)
    (h3B : 3 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ N)
    (h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ))
    (hy : |y| ≤ 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * ((max Q_A Q_B : ℕ) : ℝ)))
    (hs : |s| ≤ 1 / (16 * (B : ℝ) * (q1 : ℝ) * ((max Q_A Q_B : ℕ) : ℝ)))
    (ht : |t| ≤ arcWidth (N / (B : ℝ)) (Q_B : ℝ) q2) :
    ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * |t / (B : ℝ) - s / (A : ℝ) + y| < 1 := by
  let Qmax : ℕ := max Q_A Q_B
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hq1' : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1
  have hq2' : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq2
  have hQ0' : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hQB' : (0 : ℝ) < (Q_B : ℝ) := by exact_mod_cast (lt_of_lt_of_le hq1 (hq1Q0.trans hQ0B))
  have hQmax' : (0 : ℝ) < (Qmax : ℝ) := by exact_mod_cast (lt_of_lt_of_le hq2 (hq2QB.trans (le_max_right Q_A Q_B)))
  have hq2_Qmax : (q2 : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast (hq2QB.trans (le_max_right Q_A Q_B))
  have htri : |t / (B : ℝ) - s / (A : ℝ) + y| ≤ |t| / (B : ℝ) + |s| / (A : ℝ) + |y| := by
    have h1 := abs_add_le (t / (B : ℝ) - s / (A : ℝ)) y
    have h2 := abs_sub (t / (B : ℝ)) (s / (A : ℝ))
    rw [abs_div, abs_div, abs_of_pos hB', abs_of_pos hA'] at h2
    linarith only [h1, h2]
  have hT1 : ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * (|t| / (B : ℝ)) ≤ 1 / 12 := by
    have ht' : |t| ≤ (B : ℝ) * (Q_B : ℝ) / ((q2 : ℝ) * N) := by
      unfold arcWidth at ht
      have heq : (Q_B : ℝ) / ((q2 : ℝ) * (N / (B : ℝ))) = (B : ℝ) * (Q_B : ℝ) / ((q2 : ℝ) * N) := by
        field_simp [hB'.ne', hq2'.ne', hN.ne']
      rwa [heq] at ht
    have hmul := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ (A : ℝ) * (q1 : ℝ) * (q2 : ℝ))
    have hsimp1 : ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * (|t| / (B : ℝ)) =
        (A : ℝ) * (q1 : ℝ) * (q2 : ℝ) * |t| := by field_simp [hB'.ne']
    have hsimp2 : (A : ℝ) * (q1 : ℝ) * (q2 : ℝ) * ((B : ℝ) * (Q_B : ℝ) / ((q2 : ℝ) * N)) =
        (A : ℝ) * (q1 : ℝ) * ((B : ℝ) * (Q_B : ℝ) / N) := by field_simp [hq2'.ne', hN.ne']
    have hBQB : (B : ℝ) * (Q_B : ℝ) / N ≤ 1 / (3 * (Q_B : ℝ)) := by
      rw [div_le_div_iff₀ hN (by positivity)]; nlinarith only [h3B]
    have hq1_le : (q1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hq1Q0
    calc ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * (|t| / (B : ℝ))
        ≤ (A : ℝ) * (q1 : ℝ) * ((B : ℝ) * (Q_B : ℝ) / N) := by rw [hsimp1, ← hsimp2]; exact hmul
      _ ≤ (A : ℝ) * (Q0 : ℝ) * (1 / (3 * (Q_B : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq1_le hA'.le) hBQB (by positivity) (by positivity)
      _ ≤ 1 / 12 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith only [h4A]
  have hT2 : ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * (|s| / (A : ℝ)) ≤ 1 / 16 := by
    have hsimp : ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * (|s| / (A : ℝ)) =
        (B : ℝ) * (q1 : ℝ) * (q2 : ℝ) * |s| := by field_simp [hA'.ne']
    rw [hsimp]
    calc (B : ℝ) * (q1 : ℝ) * (q2 : ℝ) * |s|
        ≤ (B : ℝ) * (q1 : ℝ) * (q2 : ℝ) * (1 / (16 * (B : ℝ) * (q1 : ℝ) * (Qmax : ℝ))) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (q2 : ℝ) / (16 * (Qmax : ℝ)) := by field_simp [hB'.ne', hq1'.ne', hQmax'.ne']
      _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq2_Qmax]
  have hT3 : ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * |y| ≤ 1 / 128 := by
    have hq1_le : (q1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hq1Q0
    have hAB1 : (1 : ℝ) ≤ (A : ℝ) * (B : ℝ) := by
      have h1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have h2 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      nlinarith only [h1, h2]
    calc ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * |y|
        ≤ ((A : ℝ) * (B : ℝ) * (Q0 : ℝ) * (Qmax : ℝ)) *
            (1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))) :=
          mul_le_mul (by gcongr) hy (abs_nonneg _) (by positivity)
      _ = 1 / (128 * ((A : ℝ) * (B : ℝ))) := by field_simp [hA'.ne', hB'.ne', hQ0'.ne', hQmax'.ne']
      _ ≤ 1 / 128 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hAB1]
  calc ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * |t / (B : ℝ) - s / (A : ℝ) + y|
      ≤ ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * (|t| / (B : ℝ) + |s| / (A : ℝ) + |y|) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * (|t| / (B : ℝ)) +
        ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * (|s| / (A : ℝ)) +
        ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * |y| := by ring
    _ < 1 := by linarith only [hT1, hT2, hT3]

/-- If `x` lies in a `core` arc `(q1, a1)` of `A • (x + y)` (`q1 ≤ Q0`) and ANY arc `(q2, a2)` of
`B • x` (`q2 ≤ Q_B`), then their rational centers coincide on `AddCircle (1 : ℝ)` at a unique
reduced `(q, c)` with `q1 = q / gcd(q, A)` and `q2 = q / gcd(q, B)`, and `s / A = t / B + y`. -/
lemma unique_arc_shifted_AB {N y : ℝ} {A B Q0 Q_A Q_B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hN : 0 < N) (hQ0 : 1 ≤ Q0) (_hQ0A : Q0 ≤ Q_A) (hQ0B : Q0 ≤ Q_B)
    (_h3A : 3 * (A : ℝ) * (Q_A : ℝ) ^ 2 ≤ N) (h3B : 3 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ N)
    (h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ))
    (hy : |y| ≤ 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * ((max Q_A Q_B : ℕ) : ℝ)))
    {i j : ℕ × ℕ} (hi : i ∈ majorArcIndices Q0) (hj : j ∈ majorArcIndices Q_B)
    (x : AddCircle (1 : ℝ))
    (hs : |arcCoordinate i (A • (x + (y : AddCircle (1 : ℝ))))| ≤
      1 / (16 * (B : ℝ) * (i.1 : ℝ) * ((max Q_A Q_B : ℕ) : ℝ)))
    (ht : |arcCoordinate j (B • x)| ≤ arcWidth (N / (B : ℝ)) (Q_B : ℝ) j.1) :
    ∃ (q c : ℕ), 0 < q ∧ c < q ∧ c.Coprime q ∧
      i.1 = q / Nat.gcd q A ∧ j.1 = q / Nat.gcd q B ∧
      A • (arcCenter (q, c) : AddCircle (1 : ℝ)) = (arcCenter i : AddCircle (1 : ℝ)) ∧
      B • (arcCenter (q, c) : AddCircle (1 : ℝ)) = (arcCenter j : AddCircle (1 : ℝ)) ∧
      arcCoordinate i (A • (x + (y : AddCircle (1 : ℝ)))) / (A : ℝ) =
        arcCoordinate j (B • x) / (B : ℝ) + y ∧
      x = (((arcCoordinate j (B • x) / (B : ℝ) + arcCenter (q, c) : ℝ)) : AddCircle (1 : ℝ)) := by
  rcases i with ⟨q1, a1⟩
  rcases j with ⟨q2, a2⟩
  obtain ⟨hq1, hq1Q0, ha1, hcop1⟩ := mem_majorArcIndices.mp hi
  obtain ⟨hq2, hq2QB, ha2, hcop2⟩ := mem_majorArcIndices.mp hj
  dsimp only at hq1 hq1Q0 ha1 hcop1 hq2 hq2QB ha2 hcop2 hs ht
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hq1' : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1
  have hq2' : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq2
  set s := arcCoordinate (q1, a1) (A • (x + (y : AddCircle (1 : ℝ))))
  set t := arcCoordinate (q2, a2) (B • x)
  obtain ⟨rx, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hl1 := lift_arcCoordinate (q1, a1) (A • ((rx : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ))))
  have hl2 := lift_arcCoordinate (q2, a2) (B • (rx : AddCircle (1 : ℝ)))
  have hmkA : A • ((rx : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ))) =
      (((A : ℝ) * (rx + y) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  have hmkB : B • (rx : AddCircle (1 : ℝ)) = (((B : ℝ) * rx : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  have hcoe_int : ∀ m : ℤ, ((m : ℝ) : AddCircle (1 : ℝ)) = 0 := fun m => by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨m, by simp [zsmul_eq_mul]⟩
  have hk1_ex : ∃ k1 : ℤ, (k1 : ℝ) = (A : ℝ) * (rx + y) - (s + arcCenter (q1, a1)) := by
    have heq : ((((A : ℝ) * (rx + y) - (s + arcCenter (q1, a1)) : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, ← hmkA, sub_eq_zero]; exact hl1.symm
    rw [AddCircle.coe_eq_zero_iff] at heq
    obtain ⟨k1, hk1⟩ := heq
    exact ⟨k1, by simpa [zsmul_eq_mul] using hk1⟩
  have hk2_ex : ∃ k2 : ℤ, (k2 : ℝ) = (B : ℝ) * rx - (t + arcCenter (q2, a2)) := by
    have heq : ((((B : ℝ) * rx - (t + arcCenter (q2, a2)) : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, ← hmkB, sub_eq_zero]; exact hl2.symm
    rw [AddCircle.coe_eq_zero_iff] at heq
    obtain ⟨k2, hk2⟩ := heq
    exact ⟨k2, by simpa [zsmul_eq_mul] using hk2⟩
  obtain ⟨k1, hk1⟩ := hk1_ex
  obtain ⟨k2, hk2⟩ := hk2_ex
  let num1 : ℤ := (a1 : ℤ) + k1 * (q1 : ℤ)
  let num2 : ℤ := (a2 : ℤ) + k2 * (q2 : ℤ)
  have hrx1 : rx + y = s / (A : ℝ) + (num1 : ℝ) / ((A : ℝ) * (q1 : ℝ)) := by
    have h1 : (A : ℝ) * (rx + y) = s + (a1 : ℝ) / (q1 : ℝ) + (k1 : ℝ) := by
      dsimp only [arcCenter] at hk1; linarith only [hk1]
    have h2 : (num1 : ℝ) / ((A : ℝ) * (q1 : ℝ)) = ((a1 : ℝ) / (q1 : ℝ) + (k1 : ℝ)) / (A : ℝ) := by
      dsimp only [num1]; push_cast; field_simp [hA'.ne', hq1'.ne']
    rw [h2, ← add_div, ← add_assoc, ← h1, mul_div_cancel_left₀ _ hA'.ne']
  have hrx2 : rx = t / (B : ℝ) + (num2 : ℝ) / ((B : ℝ) * (q2 : ℝ)) := by
    have h1 : (B : ℝ) * rx = t + (a2 : ℝ) / (q2 : ℝ) + (k2 : ℝ) := by
      dsimp only [arcCenter] at hk2; linarith only [hk2]
    have h2 : (num2 : ℝ) / ((B : ℝ) * (q2 : ℝ)) = ((a2 : ℝ) / (q2 : ℝ) + (k2 : ℝ)) / (B : ℝ) := by
      dsimp only [num2]; push_cast; field_simp [hB'.ne', hq2'.ne']
    rw [h2, ← add_div, ← add_assoc, ← h1, mul_div_cancel_left₀ _ hB'.ne']
  let D : ℤ := num1 * ((B : ℤ) * (q2 : ℤ)) - num2 * ((A : ℤ) * (q1 : ℤ))
  have hD_eq : (D : ℝ) = ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * (t / (B : ℝ) - s / (A : ℝ) + y) := by
    have hdiff : (num1 : ℝ) / ((A : ℝ) * (q1 : ℝ)) - (num2 : ℝ) / ((B : ℝ) * (q2 : ℝ)) =
        t / (B : ℝ) - s / (A : ℝ) + y := by linarith only [hrx1, hrx2]
    rw [← hdiff]
    dsimp only [D]; push_cast; field_simp [hA'.ne', hB'.ne', hq1'.ne', hq2'.ne']
  have hD_lt1 : |(D : ℝ)| < 1 := by
    rw [hD_eq, abs_mul, abs_of_pos (by positivity)]
    exact unique_arc_shifted_AB_sep hA hB hN hQ0 hQ0B hq1 hq1Q0 hq2 hq2QB h3B h4A hy hs ht
  have hD0 : D = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hD_lt1)
  have hst_eq : s / (A : ℝ) = t / (B : ℝ) + y := by
    have h0 : ((A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ)) * (t / (B : ℝ) - s / (A : ℝ) + y) = 0 := by
      rw [← hD_eq, hD0, Int.cast_zero]
    have hpos : (A : ℝ) * (B : ℝ) * (q1 : ℝ) * (q2 : ℝ) ≠ 0 := by positivity
    have hsub := (mul_eq_zero.mp h0).resolve_left hpos
    linarith
  have hrat_eq : ((num1 : ℚ) / ((A * q1 : ℕ) : ℚ)) = ((num2 : ℚ) / ((B * q2 : ℕ) : ℚ)) := by
    have hD_q : (num1 : ℚ) * ((B * q2 : ℕ) : ℚ) = (num2 : ℚ) * ((A * q1 : ℕ) : ℚ) := by
      have : num1 * ((B : ℤ) * (q2 : ℤ)) = num2 * ((A : ℤ) * (q1 : ℤ)) := sub_eq_zero.mp hD0
      exact_mod_cast this
    rw [div_eq_div_iff (by exact_mod_cast (mul_pos hA hq1).ne') (by exact_mod_cast (mul_pos hB hq2).ne')]
    exact hD_q
  -- Reduce the common rational `r := (num1 / (A * q1)) mod 1` to `c / q`
  let rQ : ℚ := (num1 : ℚ) / ((A * q1 : ℕ) : ℚ)
  let q : ℕ := rQ.den
  let c : ℕ := (rQ.num % (q : ℤ)).toNat
  have hq_pos : 0 < q := rQ.den_pos
  have hc_lt : c < q := by
    have hm_nn : 0 ≤ rQ.num % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne')
    have hm_lt : rQ.num % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq_pos)
    omega
  have hc_cop : c.Coprime q := by
    have hm_nn : 0 ≤ rQ.num % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne')
    have h1 : Int.gcd (rQ.num % (q : ℤ)) q = Int.gcd rQ.num q := Int.gcd_emod rQ.num q
    have h2 : Int.gcd rQ.num q = 1 := rQ.reduced
    have h3 : (c : ℤ) = rQ.num % (q : ℤ) := Int.toNat_of_nonneg hm_nn
    rw [Nat.Coprime, ← Int.gcd_natCast_natCast, h3, h1, h2]
  have hmod1 : (((num1 : ℝ) / ((A : ℝ) * (q1 : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
      (arcCenter (q, c) : AddCircle (1 : ℝ)) := by
    have hm_nn : 0 ≤ rQ.num % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne')
    have hdiv : rQ.num = (q : ℤ) * (rQ.num / (q : ℤ)) + (c : ℤ) := by
      have := Int.mul_ediv_add_emod rQ.num (q : ℤ)
      rw [Int.toNat_of_nonneg hm_nn]; linarith
    have hreq : (rQ : ℝ) = (num1 : ℝ) / ((A : ℝ) * (q1 : ℝ)) := by
      dsimp only [rQ]; push_cast; rfl
    have hrc : (rQ : ℝ) = ((rQ.num / (q : ℤ) : ℤ) : ℝ) + arcCenter (q, c) := by
      have hnum_den : (rQ : ℝ) = (rQ.num : ℝ) / (q : ℝ) := by exact_mod_cast rQ.num_div_den.symm
      conv_lhs => rw [hnum_den, hdiv]
      unfold arcCenter; push_cast
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      field_simp [hq']
    rw [← hreq, hrc, QuotientAddGroup.mk_add, hcoe_int, zero_add]
  have hA_center : A • (arcCenter (q, c) : AddCircle (1 : ℝ)) = (arcCenter (q1, a1) : AddCircle (1 : ℝ)) := by
    rw [← hmod1, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have heq : (A : ℝ) * ((num1 : ℝ) / ((A : ℝ) * (q1 : ℝ))) = (k1 : ℝ) + arcCenter (q1, a1) := by
      dsimp only [num1, arcCenter]; push_cast; field_simp [hA'.ne', hq1'.ne']; ring
    rw [heq, QuotientAddGroup.mk_add, hcoe_int, zero_add]
  have hB_center : B • (arcCenter (q, c) : AddCircle (1 : ℝ)) = (arcCenter (q2, a2) : AddCircle (1 : ℝ)) := by
    have hmod2 : (((num2 : ℝ) / ((B : ℝ) * (q2 : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
        (arcCenter (q, c) : AddCircle (1 : ℝ)) := by
      rw [← hmod1]
      have : (num1 : ℝ) / ((A : ℝ) * (q1 : ℝ)) = (num2 : ℝ) / ((B : ℝ) * (q2 : ℝ)) := by
        have := congrArg (fun z : ℚ => (z : ℝ)) hrat_eq
        simpa [Nat.cast_mul] using this
      rw [this]
    rw [← hmod2, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have heq : (B : ℝ) * ((num2 : ℝ) / ((B : ℝ) * (q2 : ℝ))) = (k2 : ℝ) + arcCenter (q2, a2) := by
      dsimp only [num2, arcCenter]; push_cast; field_simp [hB'.ne', hq2'.ne']; ring
    rw [heq, QuotientAddGroup.mk_add, hcoe_int, zero_add]
  -- Deduce `q1 = q / gcd(q, A)` and `q2 = q / gcd(q, B)` directly by divisibility!
  have hden_div_gcd : ∀ (M q0 : ℕ) (num0 : ℤ), 0 < M → 0 < q0 → Nat.Coprime num0.natAbs q0 →
      rQ = (num0 : ℚ) / ((M : ℚ) * (q0 : ℚ)) → q0 = q / Nat.gcd q M := by
    intro M q0 num0 hM0 hq0 hcop0 hr_eq
    have hMne : (M : ℚ) ≠ 0 := by exact_mod_cast hM0.ne'
    have hq0ne : (q0 : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
    have hqne : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hcrossQ : (rQ.num : ℚ) * ((M : ℚ) * (q0 : ℚ)) = (num0 : ℚ) * (q : ℚ) := by
      have h1 : (rQ.num : ℚ) / (q : ℚ) = (num0 : ℚ) / ((M : ℚ) * (q0 : ℚ)) := by
        rw [← hr_eq]; exact rQ.num_div_den
      exact (div_eq_div_iff hqne (mul_ne_zero hMne hq0ne)).mp h1
    have hcrossZ : rQ.num * ((M : ℤ) * (q0 : ℤ)) = num0 * (q : ℤ) := by exact_mod_cast hcrossQ
    have hcrossN : rQ.num.natAbs * (M * q0) = num0.natAbs * q := by
      have h := congrArg Int.natAbs hcrossZ
      simpa [Int.natAbs_mul] using h
    let d := Nat.gcd q M
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right q hM0
    have hqd : q = d * (q / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q M)).symm
    have hMd : M = d * (M / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q M)).symm
    have hred : rQ.num.natAbs * ((M / d) * q0) = num0.natAbs * (q / d) := by
      have h1 : d * (rQ.num.natAbs * ((M / d) * q0)) = d * (num0.natAbs * (q / d)) := by
        calc d * (rQ.num.natAbs * ((M / d) * q0))
            = rQ.num.natAbs * ((d * (M / d)) * q0) := by ring
          _ = rQ.num.natAbs * (M * q0) := by rw [← hMd]
          _ = num0.natAbs * q := hcrossN
          _ = num0.natAbs * (d * (q / d)) := by rw [← hqd]
          _ = d * (num0.natAbs * (q / d)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hd_pos h1
    have hdvd1 : q / d ∣ q0 := by
      have hcop_num : Nat.Coprime (q / d) rQ.num.natAbs :=
        rQ.reduced.symm.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q M))
      have hcop_M : Nat.Coprime (q / d) (M / d) := Nat.coprime_div_gcd_div_gcd hd_pos
      have hdvd_prod : q / d ∣ (rQ.num.natAbs * (M / d)) * q0 := by
        refine ⟨num0.natAbs, ?_⟩
        linarith [hred]
      exact (hcop_num.mul_right hcop_M).dvd_of_dvd_mul_left hdvd_prod
    have hdvd2 : q0 ∣ q / d := by
      have hdvd_prod : q0 ∣ num0.natAbs * (q / d) := by
        refine ⟨rQ.num.natAbs * (M / d), ?_⟩
        linarith [hred]
      exact hcop0.symm.dvd_of_dvd_mul_left hdvd_prod
    exact Nat.dvd_antisymm hdvd2 hdvd1
  have hcop_shift : ∀ (a0 q0 : ℕ) (k0 : ℤ), Nat.Coprime a0 q0 →
      Nat.Coprime ((a0 : ℤ) + k0 * (q0 : ℤ)).natAbs q0 := by
    intro a0 q0 k0 hcop0
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp_n : (p : ℤ) ∣ (a0 : ℤ) + k0 * (q0 : ℤ) :=
      Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))
    have hp_q : p ∣ q0 := hpd.trans (Nat.gcd_dvd_right _ _)
    have hp_a : p ∣ a0 := Int.natCast_dvd_natCast.mp (by
      have : (a0 : ℤ) = ((a0 : ℤ) + k0 * (q0 : ℤ)) - k0 * (q0 : ℤ) := by ring
      rw [this]
      exact dvd_sub hp_n (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_q) k0))
    exact hp.not_dvd_one (hcop0.gcd_eq_one ▸ Nat.dvd_gcd hp_a hp_q)
  have hq1_eq : q1 = q / Nat.gcd q A :=
    hden_div_gcd A q1 num1 hA hq1 (hcop_shift a1 q1 k1 hcop1) (by dsimp only [rQ]; rw [Nat.cast_mul])
  have hq2_eq : q2 = q / Nat.gcd q B :=
    hden_div_gcd B q2 num2 hB hq2 (hcop_shift a2 q2 k2 hcop2) (by dsimp only [rQ]; rw [hrat_eq, Nat.cast_mul])
  have hx_eq : (rx : AddCircle (1 : ℝ)) = (((t / (B : ℝ) + arcCenter (q, c) : ℝ)) : AddCircle (1 : ℝ)) := by
    have hmod2 : (((num2 : ℝ) / ((B : ℝ) * (q2 : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
        (arcCenter (q, c) : AddCircle (1 : ℝ)) := by
      rw [← hmod1]
      have : (num1 : ℝ) / ((A : ℝ) * (q1 : ℝ)) = (num2 : ℝ) / ((B : ℝ) * (q2 : ℝ)) := by
        have := congrArg (fun z : ℚ => (z : ℝ)) hrat_eq
        simpa [Nat.cast_mul] using this
      rw [this]
    conv_lhs => rw [hrx2]
    rw [QuotientAddGroup.mk_add, hmod2, QuotientAddGroup.mk_add]
  exact ⟨q, c, hq_pos, hc_lt, hc_cop, hq1_eq, hq2_eq, hA_center, hB_center, hst_eq, hx_eq⟩

/-- Exact vanishing `arcIn_A(A • (x + y)) * arcRem_B(B • x) = 0` on `|y| ≤ η1`! -/
lemma arcIn_mul_arcRem_shifted_AB {N y : ℝ} {A B Q0 Q_A Q_B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hN : 0 < N) (hQ0 : 1 ≤ Q0) (hQ0A : Q0 ≤ Q_A) (hQ0B : Q0 ≤ Q_B)
    (h3A : 3 * (A : ℝ) * (Q_A : ℝ) ^ 2 ≤ N) (h3B : 3 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ N)
    (h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ))
    (hy : |y| ≤ 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * ((max Q_A Q_B : ℕ) : ℝ)))
    (x : AddCircle (1 : ℝ)) :
    arcIn (N / (A : ℝ)) (Q0 / A) (fun q => 1 / (64 * (A : ℝ) * (B : ℝ) * (q : ℝ) * ((max Q_A Q_B : ℕ) : ℝ)))
        (A • (x + (y : AddCircle (1 : ℝ)))) *
      arcRem (N / (B : ℝ)) Q0 Q_B (fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * ((max Q_A Q_B : ℕ) : ℝ)))
        (B • x) = 0 := by
  let Qmax : ℕ := max Q_A Q_B
  let wInA : ℕ → ℝ := fun q => 1 / (64 * (A : ℝ) * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
  let wCoreB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hQ0' : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hQmax' : (0 : ℝ) < (Qmax : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < Q0) (hQ0B.trans (le_max_right Q_A Q_B)))
  -- If `arcIn ≠ 0` and `arcRem ≠ 0`, pick a nonzero term `(q1, a1)` in `arcIn` and `(q2, a2)` in `arcRem`
  by_contra hne
  have hIn_ne : arcIn (N / (A : ℝ)) (Q0 / A) wInA (A • (x + (y : AddCircle (1 : ℝ)))) ≠ 0 := left_ne_zero_of_mul hne
  have hRem_ne : arcRem (N / (B : ℝ)) Q0 Q_B wCoreB (B • x) ≠ 0 := right_ne_zero_of_mul hne
  obtain ⟨i, hi_in, hi_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hIn_ne
  have hs_in : |arcCoordinate i (A • (x + (y : AddCircle (1 : ℝ))))| ≤ wInA i.1 := by
    by_contra h; exact hi_nz (by unfold arcTermCore; rw [ite_eq_right h])
  obtain ⟨hq1_pos, hq1_le, ha1, hcop1⟩ := mem_majorArcIndices.mp hi_in
  have hi_Q0 : i ∈ majorArcIndices Q0 :=
    mem_majorArcIndices.mpr ⟨hq1_pos, hq1_le.trans (Nat.div_le_self Q0 A), ha1, hcop1⟩
  have hs_core : |arcCoordinate i (A • (x + (y : AddCircle (1 : ℝ))))| ≤
      1 / (16 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ)) := by
    refine hs_in.trans ?_
    dsimp only [wInA]
    have hq1' : (0 : ℝ) < (i.1 : ℝ) := by exact_mod_cast hq1_pos
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos hB' hq1') hQmax']
  -- Either `arcSkirt ≠ 0` or `arcModelHigh ≠ 0`
  have hcases : arcSkirt (N / (B : ℝ)) Q0 Q_B wCoreB (B • x) ≠ 0 ∨
      arcModelHigh (N / (B : ℝ)) Q0 Q_B (B • x) ≠ 0 := by
    by_contra h; push Not at h; exact hRem_ne (by unfold arcRem; rw [h.1, h.2, add_zero])
  rcases hcases with hSk_ne | hHi_ne
  · obtain ⟨j, hj_Q0, hj_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSk_ne
    have ht_ann : wCoreB j.1 < |arcCoordinate j (B • x)| ∧
        |arcCoordinate j (B • x)| ≤ arcWidth (N / (B : ℝ)) (Q_B : ℝ) j.1 := by
      by_contra h; exact hj_nz (by unfold arcTermAnn; rw [ite_eq_right h])
    obtain ⟨hq2_pos, hq2_le, ha2, hcop2⟩ := mem_majorArcIndices.mp hj_Q0
    have hj_QB : j ∈ majorArcIndices Q_B :=
      mem_majorArcIndices.mpr ⟨hq2_pos, hq2_le.trans hQ0B, ha2, hcop2⟩
    obtain ⟨q, c, hq_pos, _, _, hq1_eq, hq2_eq, _, _, hst_eq, _⟩ :=
      unique_arc_shifted_AB hA hB hN hQ0 hQ0A hQ0B h3A h3B h4A hy hi_Q0 hj_QB x hs_core ht_ann.2
    -- Since `q2 = q / gcd(q, B) ≤ q = gcd(q, A) * q1 ≤ A * q1`
    have hq2_le_Aq1 : j.1 ≤ A * i.1 := by
      have hdvd : Nat.gcd q A ∣ q := Nat.gcd_dvd_left q A
      have hq_eq : Nat.gcd q A * i.1 = q := by rw [hq1_eq, Nat.mul_div_cancel' hdvd]
      have hgcd_le : Nat.gcd q A ≤ A := Nat.le_of_dvd hA (Nat.gcd_dvd_right q A)
      calc j.1 = q / Nat.gcd q B := hq2_eq
        _ ≤ q := Nat.div_le_self _ _
        _ = Nat.gcd q A * i.1 := hq_eq.symm
        _ ≤ A * i.1 := Nat.mul_le_mul_right i.1 hgcd_le
    -- Contradict `|t / B| > wCoreB j.1 / B` vs `|t / B| = |s / A - y| ≤ wInA i.1 / A + |y|`!
    have htB_gt : 1 / (16 * (A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ)) < |arcCoordinate j (B • x)| / (B : ℝ) := by
      have h1 : wCoreB j.1 / (B : ℝ) < |arcCoordinate j (B • x)| / (B : ℝ) := div_lt_div_of_pos_right ht_ann.1 hB'
      have hq1' : (0 : ℝ) < (i.1 : ℝ) := by exact_mod_cast hq1_pos
      have hq2' : (0 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hq2_pos
      have hle : 1 / (16 * (A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ)) ≤ wCoreB j.1 / (B : ℝ) := by
        dsimp only [wCoreB]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
        have hq2R : (j.1 : ℝ) ≤ (A : ℝ) * (i.1 : ℝ) := by exact_mod_cast hq2_le_Aq1
        nlinarith only [hq2R, mul_pos (mul_pos hA' hB') hQmax']
      exact lt_of_le_of_lt hle h1
    have htB_le : |arcCoordinate j (B • x)| / (B : ℝ) ≤
        1 / (64 * (A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ)) +
        1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ)) := by
      have htri : |arcCoordinate j (B • x) / (B : ℝ)| ≤
          |arcCoordinate i (A • (x + (y : AddCircle (1 : ℝ)))) / (A : ℝ)| + |y| := by
        have : arcCoordinate j (B • x) / (B : ℝ) =
            arcCoordinate i (A • (x + (y : AddCircle (1 : ℝ)))) / (A : ℝ) - y := by linarith only [hst_eq]
        rw [this]; exact abs_sub _ _
      rw [abs_div, abs_of_pos hB', abs_div, abs_of_pos hA'] at htri
      have hsA : |arcCoordinate i (A • (x + (y : AddCircle (1 : ℝ))))| / (A : ℝ) ≤
          1 / (64 * (A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ)) := by
        calc _ ≤ wInA i.1 / (A : ℝ) := div_le_div_of_nonneg_right hs_in hA'.le
          _ = _ := by dsimp only [wInA]; ring
      linarith only [htri, hsA, hy]
    have hq1' : (0 : ℝ) < (i.1 : ℝ) := by exact_mod_cast hq1_pos
    have h2 : 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ)) ≤
        1 / (64 * (A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hq1Q : (i.1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast (hq1_le.trans (Nat.div_le_self Q0 A))
      have hpos : 0 < (A : ℝ) ^ 2 * (B : ℝ) * (Qmax : ℝ) := by positivity
      have h1 : (i.1 : ℝ) ≤ (B : ℝ) * (Q0 : ℝ) := by nlinarith only [hB1, hq1Q, hq1']
      nlinarith only [h1, hpos]
    have h3 : (1 / (64 * (A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ))) * 2 <
        1 / (16 * (A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ)) := by
      have hpos : 0 < 1 / ((A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ)) := by positivity
      have he1 : 1 / (64 * (A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ)) =
          (1 / 64 : ℝ) * (1 / ((A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ))) := by ring
      have he2 : 1 / (16 * (A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ)) =
          (1 / 16 : ℝ) * (1 / ((A : ℝ) ^ 2 * (B : ℝ) * (i.1 : ℝ) * (Qmax : ℝ))) := by ring
      rw [he1, he2]; linarith only [hpos]
    linarith only [htB_gt, htB_le, h2, h3]
  · obtain ⟨j, hj_f, hj_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hHi_ne
    obtain ⟨hj_QB, hj_gt⟩ := Finset.mem_filter.mp hj_f
    have ht_hi : |arcCoordinate j (B • x)| ≤ arcWidth (N / (B : ℝ)) (Q_B : ℝ) j.1 := by
      by_contra h; exact hj_nz (by unfold arcTerm; rw [ite_eq_right h])
    obtain ⟨q, c, hq_pos, _, _, hq1_eq, hq2_eq, _, _, _, _⟩ :=
      unique_arc_shifted_AB hA hB hN hQ0 hQ0A hQ0B h3A h3B h4A hy hi_Q0 hj_QB x hs_core ht_hi
    -- Contradiction: `j.1 = q / gcd(q, B) ≤ q = gcd(q, A) * i.1 ≤ A * (Q0 / A) ≤ Q0`, contradicting `Q0 < j.1`!
    have hdvd : Nat.gcd q A ∣ q := Nat.gcd_dvd_left q A
    have hq_eq : Nat.gcd q A * i.1 = q := by rw [hq1_eq, Nat.mul_div_cancel' hdvd]
    have hgcd_le : Nat.gcd q A ≤ A := Nat.le_of_dvd hA (Nat.gcd_dvd_right q A)
    have hle : j.1 ≤ Q0 := calc
      j.1 = q / Nat.gcd q B := hq2_eq
      _ ≤ q := Nat.div_le_self _ _
      _ = Nat.gcd q A * i.1 := hq_eq.symm
      _ ≤ A * i.1 := Nat.mul_le_mul_right i.1 hgcd_le
      _ ≤ A * (Q0 / A) := Nat.mul_le_mul_left A hq1_le
      _ ≤ Q0 := Nat.mul_div_le Q0 A
    omega

end

end KcTwoCoeff
