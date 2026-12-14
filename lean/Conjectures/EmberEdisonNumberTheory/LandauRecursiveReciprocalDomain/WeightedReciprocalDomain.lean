import Conjectures.EmberEdisonNumberTheory.LandauRecursiveWeightedEnvelope.WeightedEnvelope
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate

/-
SPDX-License-Identifier: Apache-2.0
Integral comparison for the archived Landau reciprocal evaluator.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Port

theorem mem_insertNat (x y : Nat) (ys : List Nat) :
    y ∈ Landau.insertNat x ys ↔ y = x ∨ y ∈ ys := by
  induction ys with
  | nil =>
    simp [Landau.insertNat]
  | cons z zs ih =>
    by_cases hxz : x ≤ z
    · simp [Landau.insertNat, hxz]
    · simp only [Landau.insertNat, hxz, ↓reduceIte, List.mem_cons]
      constructor
      · intro hy
        rcases hy with rfl | htail
        · exact Or.inr (Or.inl rfl)
        · rcases ih.mp htail with rfl | hzs
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hzs)
      · intro hy
        rcases hy with rfl | hcons
        · exact Or.inr (ih.mpr (Or.inl rfl))
        · rcases hcons with rfl | hzs
          · exact Or.inl rfl
          · exact Or.inr (ih.mpr (Or.inr hzs))

theorem insertNat_pairwise (x : Nat) {ys : List Nat}
    (hys : List.Pairwise (fun left right : Nat => left ≤ right) ys) :
    List.Pairwise (fun left right : Nat => left ≤ right)
      (Landau.insertNat x ys) := by
  revert hys
  induction ys with
  | nil =>
    intro hys
    simp [Landau.insertNat]
  | cons y ys ih =>
    intro hys
    have hcons := List.pairwise_cons.mp hys
    by_cases hxy : x ≤ y
    · simp only [Landau.insertNat, hxy, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨?_, hys⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact hxy.trans (hcons.1 z hz)
    · simp only [Landau.insertNat, hxy, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨?_, ih hcons.2⟩
      intro z hz
      rcases (mem_insertNat x z ys).mp hz with rfl | hz
      · exact Nat.le_of_not_le hxy
      · exact hcons.1 z hz

theorem sortNats_pairwise (xs : List Nat) :
    List.Pairwise (fun left right : Nat => left ≤ right)
      (Landau.sortNats xs) := by
  unfold Landau.sortNats
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact insertNat_pairwise x ih

theorem mem_sortNats (point : Nat) (xs : List Nat) :
    point ∈ Landau.sortNats xs ↔ point ∈ xs := by
  unfold Landau.sortNats
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rw [mem_insertNat, ih]

theorem reciprocalEndpoints_pairwise (xs : List Landau.WeightedInterval) :
    List.Pairwise (fun left right : Nat => left ≤ right)
      (Landau.sortNats
        (xs.flatMap fun weighted => [weighted.lo, weighted.hi])) :=
  sortNats_pairwise _

theorem reciprocalEndpoint_bounds
    {xs : List Landau.WeightedInterval} {domainLo domainHi point : Nat}
    (hinterval : ∀ weighted ∈ xs,
      domainLo ≤ weighted.lo ∧ weighted.lo ≤ weighted.hi ∧
        weighted.hi ≤ domainHi)
    (hpoint : point ∈ xs.flatMap fun weighted => [weighted.lo, weighted.hi]) :
    domainLo ≤ point ∧ point ≤ domainHi := by
  rcases List.mem_flatMap.mp hpoint with ⟨weighted, hweighted, hendpoint⟩
  have hbounds := hinterval weighted hweighted
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hendpoint
  rcases hendpoint with rfl | rfl
  · exact ⟨hbounds.1, hbounds.2.1.trans hbounds.2.2⟩
  · exact ⟨hbounds.1.trans hbounds.2.1, hbounds.2.2⟩

theorem lastEndpoint_mem (current : Nat) (ends : List Nat) :
    lastEndpoint current ends ∈ current :: ends := by
  induction ends generalizing current with
  | nil =>
    simp [lastEndpoint]
  | cons next rest ih =>
    simp only [lastEndpoint]
    exact List.mem_cons_of_mem current (ih next)

theorem weightedReciprocalLower_le_integral
    (xs : List Landau.WeightedInterval) (envelope : ℝ → ℝ)
    (den domainLo domainHi : Nat)
    (hden : 0 < den) (hdomainLo : 0 < domainLo)
    (hdomain : domainLo ≤ domainHi)
    (hinterval : ∀ weighted ∈ xs,
      domainLo ≤ weighted.lo ∧ weighted.lo ≤ weighted.hi ∧
        weighted.hi ≤ domainHi)
    (hint : IntervalIntegrable envelope MeasureTheory.volume
      ((domainLo : ℝ) / den) ((domainHi : ℝ) / den))
    (hnonneg : ∀ point ∈
      Set.Icc ((domainLo : ℝ) / den) ((domainHi : ℝ) / den),
      0 ≤ envelope point)
    (hdensity : ∀ weighted ∈ xs, ∀ point ∈
      Set.Icc ((weighted.lo : ℝ) / den) ((weighted.hi : ℝ) / den),
      weightedIntervalDensity weighted point ≤ envelope point) :
    (((Landau.weightedReciprocalLower xs den : Nat) : ℝ) / Landau.scale) ≤
      ∫ point in ((domainLo : ℝ) / den)..((domainHi : ℝ) / den),
        envelope point := by
  let rawEndpoints : List Nat :=
    xs.flatMap fun weighted => [weighted.lo, weighted.hi]
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have hdomain' : (domainLo : ℝ) ≤ domainHi := by exact_mod_cast hdomain
  have hdomainScaled : (domainLo : ℝ) / den ≤ (domainHi : ℝ) / den :=
    div_le_div_of_nonneg_right hdomain' hden'.le
  change (((match Landau.sortNats rawEndpoints with
      | [] => 0
      | first :: rest => Landau.weightedSegmentsLower xs den first rest : Nat) :
        ℝ) / Landau.scale) ≤
    ∫ point in ((domainLo : ℝ) / den)..((domainHi : ℝ) / den), envelope point
  cases hsort : Landau.sortNats rawEndpoints with
  | nil =>
    simp only [Nat.cast_zero, zero_div]
    exact intervalIntegral.integral_nonneg hdomainScaled hnonneg
  | cons first rest =>
    have hpair : List.Pairwise
        (fun left right : Nat => left ≤ right) (first :: rest) := by
      rw [← hsort]
      exact reciprocalEndpoints_pairwise xs
    have hfirstRaw : first ∈ rawEndpoints := by
      apply (mem_sortNats first rawEndpoints).mp
      rw [hsort]
      exact List.mem_cons_self
    have hfirstBounds := reciprocalEndpoint_bounds hinterval hfirstRaw
    have hfirstPos : 0 < first := hdomainLo.trans_le hfirstBounds.1
    have hlastRaw : lastEndpoint first rest ∈ rawEndpoints := by
      apply (mem_sortNats (lastEndpoint first rest) rawEndpoints).mp
      rw [hsort]
      exact lastEndpoint_mem first rest
    have hlastBounds := reciprocalEndpoint_bounds hinterval hlastRaw
    have hfirstLastNat : first ≤ lastEndpoint first rest :=
      le_lastEndpoint hpair
    have hfirstLower : (domainLo : ℝ) / den ≤ (first : ℝ) / den :=
      div_le_div_of_nonneg_right (by exact_mod_cast hfirstBounds.1) hden'.le
    have hfirstLast : (first : ℝ) / den ≤
        ((lastEndpoint first rest : Nat) : ℝ) / den :=
      div_le_div_of_nonneg_right (by exact_mod_cast hfirstLastNat) hden'.le
    have hlastUpper :
        ((lastEndpoint first rest : Nat) : ℝ) / den ≤ (domainHi : ℝ) / den :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlastBounds.2) hden'.le
    have hintSpan : IntervalIntegrable envelope MeasureTheory.volume
        ((first : ℝ) / den)
        (((lastEndpoint first rest : Nat) : ℝ) / den) := by
      apply hint.mono_set
      rw [Set.uIcc_of_le hfirstLast, Set.uIcc_of_le hdomainScaled]
      exact Set.Icc_subset_Icc hfirstLower hlastUpper
    have hnonnegSpan : ∀ point ∈
        Set.Icc ((first : ℝ) / den)
          (((lastEndpoint first rest : Nat) : ℝ) / den),
        0 ≤ envelope point := by
      intro point hpoint
      exact hnonneg point
        ⟨hfirstLower.trans hpoint.1, hpoint.2.trans hlastUpper⟩
    have hsegments :
        ((Landau.weightedSegmentsLower xs den first rest : Nat) : ℝ) /
            Landau.scale ≤
          ∫ point in ((first : ℝ) / den)..
            (((lastEndpoint first rest : Nat) : ℝ) / den), envelope point :=
      weightedSegmentsLower_le_integral xs envelope den first rest
        hden hfirstPos hpair hintSpan hnonnegSpan hdensity
    have hspanIntegral :
        (∫ point in ((first : ℝ) / den)..
            (((lastEndpoint first rest : Nat) : ℝ) / den), envelope point) ≤
          ∫ point in ((domainLo : ℝ) / den)..((domainHi : ℝ) / den),
            envelope point := by
      apply intervalIntegral.integral_mono_interval
        hfirstLower hfirstLast hlastUpper
      · have hnonnegAe :
            0 ≤ᵐ[MeasureTheory.volume.restrict
              (Set.Ioc ((domainLo : ℝ) / den) ((domainHi : ℝ) / den))] envelope := by
          exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
            (Filter.Eventually.of_forall fun point hpoint =>
              hnonneg point ⟨hpoint.1.le, hpoint.2⟩)
        exact hnonnegAe
      · exact hint
    exact hsegments.trans hspanIntegral

end Landau.Port
