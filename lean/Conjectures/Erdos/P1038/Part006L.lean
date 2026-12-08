import Conjectures.Erdos.P1038.Part005

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section
open scoped BigOperators ENNReal Real
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
def IsComponentAtomized (f : Polynomial ℝ) : Prop :=
  ∀ ⦃r s : ℝ⦄, r ∈ f.roots → s ∈ f.roots →
    sublevelComponent f r = sublevelComponent f s → r = s
lemma image_sublevelSet_subRight (f : Polynomial ℝ) (c : ℝ) :
    (Homeomorph.subRight c) '' sublevelSet f =
      sublevelSet (translatePolynomial f c) := by
  ext x
  simp [sublevelSet_translatePolynomial, sub_eq_iff_eq_add]
lemma sublevelComponent_translatePolynomial {f : Polynomial ℝ}
    {x c : ℝ} (hx : x ∈ sublevelSet f) :
    sublevelComponent (translatePolynomial f c) (x - c) =
      (Homeomorph.subRight c) '' sublevelComponent f x := by
  have hcomponent :=
    (Homeomorph.subRight c).image_connectedComponentIn hx
  rw [image_sublevelSet_subRight] at hcomponent
  simpa [sublevelComponent] using! hcomponent.symm
lemma IsComponentAtomized.translatePolynomial {f : Polynomial ℝ}
    (ha : IsComponentAtomized f) (hf : IsAdmissible f) (c : ℝ) :
    IsComponentAtomized (translatePolynomial f c) := by
  intro x y hx hy hxy
  rw [hf.roots_translatePolynomial c] at hx hy
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hy
  have hrC := sublevelComponent_translatePolynomial
    (c := c) (root_mem_sublevelSet hr)
  have hsC := sublevelComponent_translatePolynomial
    (c := c) (root_mem_sublevelSet hs)
  have himage :
      (Homeomorph.subRight c) '' sublevelComponent f r =
        (Homeomorph.subRight c) '' sublevelComponent f s := by
    rw [← hrC, ← hsC]
    exact hxy
  have hold : sublevelComponent f r = sublevelComponent f s :=
    (Homeomorph.subRight c).injective.image_injective himage
  rw [ha hr hs hold]
private lemma sum_map_sub_const (s : Multiset ℝ) (c : ℝ) :
    (s.map fun r ↦ r - c).sum = s.sum - (s.card : ℝ) * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one, ih]
      ring
private lemma multiset_eq_replicate_one_of_mem_Icc_of_prod_eq_one
    {s : Multiset ℝ} (hmem : ∀ x ∈ s, x ∈ Icc (0 : ℝ) 1)
    (hprod : s.prod = 1) :
    s = Multiset.replicate s.card (1 : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      have ha : a ∈ Icc (0 : ℝ) 1 := hmem a (by simp)
      have hs : ∀ x ∈ s, x ∈ Icc (0 : ℝ) 1 := by
        intro x hx
        exact hmem x (by simp [hx])
      have hs_nonneg : 0 ≤ s.prod :=
        Multiset.prod_nonneg (fun x hx ↦ (hs x hx).1)
      have hs_le : s.prod ≤ 1 := by
        have hmaps := Multiset.prod_map_le_prod_map₀
          (s := s) (fun x : ℝ ↦ x) (fun _ ↦ (1 : ℝ))
          (fun x hx ↦ (hs x hx).1) (fun x hx ↦ (hs x hx).2)
        simpa using! hmaps
      have haprod : a * s.prod = 1 := by simpa using! hprod
      have hone_le_a : 1 ≤ a := by
        rw [← haprod]
        exact mul_le_of_le_one_right ha.1 hs_le
      have haone : a = 1 := le_antisymm ha.2 hone_le_a
      have hsprod : s.prod = 1 := by
        rw [haone] at haprod
        simpa using! haprod
      have ih' := ih hs hsprod
      rw [haone, ih']
      simp [Multiset.replicate_succ]
lemma IsAdmissible.empiricalRootMean_translatePolynomial
    {f : Polynomial ℝ} (hf : IsAdmissible f) (c : ℝ) :
    empiricalRootMean (translatePolynomial f c) =
      empiricalRootMean f - c := by
  rw [empiricalRootMean, empiricalRootMean, hf.roots_translatePolynomial,
    natDegree_translatePolynomial, sum_map_sub_const,
    hf.card_roots_eq_natDegree]
  have hdegree : (f.natDegree : ℝ) ≠ 0 := by
    exact_mod_cast (hf.monic.natDegree_pos.mpr hf.ne_one).ne'
  field_simp [hdegree]
structure EndpointNormalizationHypotheses (f : Polynomial ℝ) where
  admissible : IsAdmissible f
  componentAtomized : IsComponentAtomized f
  mean_nonpos : empiricalRootMean f ≤ 0
def EndpointNormalizationHypotheses.ofAtomized {f : Polynomial ℝ}
    (hf : IsAdmissible f)
    (hclusters : IsComponentAtomized (atomizedPolynomial f))
    (hmean : empiricalRootMean (atomizedPolynomial f) ≤ 0) :
    EndpointNormalizationHypotheses (atomizedPolynomial f) where
  admissible := isAdmissible_atomizedPolynomial hf
  componentAtomized := hclusters
  mean_nonpos := hmean
def endpointMultiplicity (f : Polynomial ℝ) : ℕ := by
  classical
  exact f.roots.count (-1)
def endpointResidualRoots (f : Polynomial ℝ) : Multiset ℝ := by
  classical
  exact f.roots.filter fun r ↦ r ≠ -1
def endpointMultiplicityFraction (f : Polynomial ℝ) : ℝ :=
  (endpointMultiplicity f : ℝ) / (f.natDegree : ℝ)
@[simp]
lemma mem_endpointResidualRoots {f : Polynomial ℝ} {r : ℝ} :
    r ∈ endpointResidualRoots f ↔ r ∈ f.roots ∧ r ≠ -1 := by
  classical
  simp [endpointResidualRoots]
lemma replicate_endpoint_add_residual (f : Polynomial ℝ) :
    Multiset.replicate (endpointMultiplicity f) (-1 : ℝ) +
      endpointResidualRoots f = f.roots := by
  classical
  rw [endpointMultiplicity, endpointResidualRoots,
    ← Multiset.filter_eq' f.roots (-1)]
  exact Multiset.filter_add_not (fun r : ℝ ↦ r = -1) f.roots
def leftOrientationPoint : ℝ := -(1 / 2 : ℝ)
@[simp]
lemma leftOrientationPoint_mem_Ioo :
    leftOrientationPoint ∈ Ioo (-1 : ℝ) 0 := by
  norm_num [leftOrientationPoint]
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
include h
lemma Ioo_neg_one_zero_subset_sublevelSet :
    Ioo (-1 : ℝ) 0 ⊆ sublevelSet f :=
  Ioo_neg_one_zero_subset_sublevelSet_of_empiricalRootMean_nonpos
    h.admissible h.mean_nonpos
lemma leftOrientationPoint_mem_sublevelSet :
    leftOrientationPoint ∈ sublevelSet f :=
  h.Ioo_neg_one_zero_subset_sublevelSet leftOrientationPoint_mem_Ioo
lemma Ioo_neg_one_zero_subset_component :
    Ioo (-1 : ℝ) 0 ⊆ sublevelComponent f leftOrientationPoint := by
  exact isPreconnected_Ioo.subset_connectedComponentIn
    leftOrientationPoint_mem_Ioo h.Ioo_neg_one_zero_subset_sublevelSet
lemma exists_distinguishedCluster :
    ∃ r ∈ f.roots, r ∈ sublevelComponent f leftOrientationPoint :=
  sublevelComponent_contains_root h.admissible
    h.leftOrientationPoint_mem_sublevelSet
def distinguishedCluster : ℝ :=
  Classical.choose h.exists_distinguishedCluster
lemma distinguishedCluster_mem_roots :
    h.distinguishedCluster ∈ f.roots :=
  (Classical.choose_spec h.exists_distinguishedCluster).1
lemma distinguishedCluster_mem_component :
    h.distinguishedCluster ∈
      sublevelComponent f leftOrientationPoint :=
  (Classical.choose_spec h.exists_distinguishedCluster).2
lemma root_eq_distinguishedCluster_of_mem_component {r : ℝ}
    (hr : r ∈ f.roots)
    (hrC : r ∈ sublevelComponent f leftOrientationPoint) :
    r = h.distinguishedCluster := by
  apply h.componentAtomized hr h.distinguishedCluster_mem_roots
  have hrEq : sublevelComponent f leftOrientationPoint =
      sublevelComponent f r := connectedComponentIn_eq hrC
  have hcEq : sublevelComponent f leftOrientationPoint =
      sublevelComponent f h.distinguishedCluster :=
    connectedComponentIn_eq h.distinguishedCluster_mem_component
  exact hrEq.symm.trans hcEq
lemma root_mem_distinguishedComponent_of_nonpos {r : ℝ}
    (hr : r ∈ f.roots) (hr0 : r ≤ 0) :
    r ∈ sublevelComponent f leftOrientationPoint := by
  have hrIcc := h.admissible.root_mem_Icc hr
  have hsegment : Set.uIcc r leftOrientationPoint ⊆ sublevelSet f := by
    intro y hy
    by_cases hyr : y = r
    · rw [hyr]
      exact root_mem_sublevelSet hr
    · apply h.Ioo_neg_one_zero_subset_sublevelSet
      rw [mem_uIcc] at hy
      rcases hy with hy | hy
      · have hry : r < y := lt_of_le_of_ne hy.1 (Ne.symm hyr)
        constructor
        · linarith [hrIcc.1, hry]
        · norm_num [leftOrientationPoint] at hy
          linarith [hy.2]
      · have hyr' : y < r := lt_of_le_of_ne hy.2 hyr
        norm_num [leftOrientationPoint] at hy
        constructor <;> linarith [hy.1, hyr', hr0]
  have hconnected := isPreconnected_uIcc.subset_connectedComponentIn
    (show leftOrientationPoint ∈ Set.uIcc r leftOrientationPoint by
      exact right_mem_uIcc) hsegment
  exact hconnected left_mem_uIcc
lemma exists_nonpositive_root : ∃ r ∈ f.roots, r ≤ 0 := by
  have hdegree_nat : 0 < f.natDegree :=
    h.admissible.monic.natDegree_pos.mpr h.admissible.ne_one
  have hdegree : 0 < (f.natDegree : ℝ) := by exact_mod_cast hdegree_nat
  have hsum : f.roots.sum ≤ 0 := by
    have hm := h.mean_nonpos
    rw [empiricalRootMean, div_le_iff₀ hdegree] at hm
    simpa using! hm
  by_contra hexists
  push_neg at hexists
  have hroots : f.roots ≠ 0 := by
    apply Multiset.card_pos.mp
    rw [h.admissible.card_roots_eq_natDegree]
    exact hdegree_nat
  have hsumpos := Multiset.sum_lt_sum_of_nonempty hroots
    (fun r hr ↦ hexists r hr)
  have : 0 < f.roots.sum := by simpa using! hsumpos
  exact (not_lt_of_ge hsum) this
lemma distinguishedCluster_nonpos : h.distinguishedCluster ≤ 0 := by
  obtain ⟨r, hr, hr0⟩ := h.exists_nonpositive_root
  rw [← h.root_eq_distinguishedCluster_of_mem_component hr
    (h.root_mem_distinguishedComponent_of_nonpos hr hr0)]
  exact hr0
lemma distinguishedCluster_le_root {r : ℝ} (hr : r ∈ f.roots) :
    h.distinguishedCluster ≤ r := by
  rcases le_total r 0 with hr0 | h0r
  · rw [h.root_eq_distinguishedCluster_of_mem_component hr
      (h.root_mem_distinguishedComponent_of_nonpos hr hr0)]
  · exact h.distinguishedCluster_nonpos.trans h0r
def endpointTranslation : ℝ := h.distinguishedCluster + 1
def normalizedPolynomial : Polynomial ℝ :=
  translatePolynomial f h.endpointTranslation
lemma endpointTranslation_nonneg : 0 ≤ h.endpointTranslation := by
  have hc := h.admissible.root_mem_Icc h.distinguishedCluster_mem_roots
  dsimp [endpointTranslation]
  linarith [hc.1]
lemma translated_root_mem_Icc {r : ℝ} (hr : r ∈ f.roots) :
    r - h.endpointTranslation ∈ Icc (-1 : ℝ) 1 := by
  have hrIcc := h.admissible.root_mem_Icc hr
  constructor
  · dsimp [endpointTranslation]
    linarith [h.distinguishedCluster_le_root hr]
  · linarith [hrIcc.2, h.endpointTranslation_nonneg]
lemma normalized_admissible : IsAdmissible h.normalizedPolynomial := by
  exact h.admissible.translated h.endpointTranslation
    (fun r hr ↦ h.translated_root_mem_Icc hr)
lemma normalized_componentAtomized :
    IsComponentAtomized h.normalizedPolynomial :=
  h.componentAtomized.translatePolynomial h.admissible h.endpointTranslation
lemma normalized_sublevelVolume :
    sublevelVolume h.normalizedPolynomial = sublevelVolume f :=
  sublevelVolume_translatePolynomial f h.endpointTranslation
lemma normalized_mean :
    empiricalRootMean h.normalizedPolynomial =
      empiricalRootMean f - h.endpointTranslation :=
  h.admissible.empiricalRootMean_translatePolynomial h.endpointTranslation
lemma normalized_mean_nonpos :
    empiricalRootMean h.normalizedPolynomial ≤ 0 := by
  rw [h.normalized_mean]
  linarith [h.mean_nonpos, h.endpointTranslation_nonneg]
lemma neg_one_mem_normalized_roots :
    (-1 : ℝ) ∈ h.normalizedPolynomial.roots := by
  rw [normalizedPolynomial,
    h.admissible.roots_translatePolynomial h.endpointTranslation]
  apply Multiset.mem_map.mpr
  refine ⟨h.distinguishedCluster, h.distinguishedCluster_mem_roots, ?_⟩
  simp [endpointTranslation]
def normalizedRightBoundary : ℝ :=
  sSup (sublevelComponent h.normalizedPolynomial (-1))
lemma normalized_Ioo_neg_one_zero_subset_sublevelSet :
    Ioo (-1 : ℝ) 0 ⊆ sublevelSet h.normalizedPolynomial :=
  Ioo_neg_one_zero_subset_sublevelSet_of_empiricalRootMean_nonpos
    h.normalized_admissible h.normalized_mean_nonpos
lemma normalized_Ioo_neg_one_zero_subset_component :
    Ioo (-1 : ℝ) 0 ⊆
      sublevelComponent h.normalizedPolynomial (-1) := by
  intro x hx
  have hsegment : Icc (-1 : ℝ) x ⊆
      sublevelSet h.normalizedPolynomial := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hyneg
    · exact root_mem_sublevelSet h.neg_one_mem_normalized_roots
    · apply h.normalized_Ioo_neg_one_zero_subset_sublevelSet
      exact ⟨hyneg, hy.2.trans_lt hx.2⟩
  have hconnected := isPreconnected_Icc.subset_connectedComponentIn
    (show (-1 : ℝ) ∈ Icc (-1 : ℝ) x by exact ⟨le_rfl, hx.1.le⟩)
    hsegment
  exact hconnected ⟨hx.1.le, le_rfl⟩
lemma normalized_endpoint_component_eq_Ioo :
    sublevelComponent h.normalizedPolynomial (-1) =
      Ioo (sInf (sublevelComponent h.normalizedPolynomial (-1)))
        h.normalizedRightBoundary := by
  simpa [normalizedRightBoundary] using!
    sublevelComponent_eq_Ioo h.normalized_admissible
      (root_mem_sublevelSet h.neg_one_mem_normalized_roots)
lemma normalizedRightBoundary_nonneg : 0 ≤ h.normalizedRightBoundary := by
  have hhalf : leftOrientationPoint ∈
      sublevelComponent h.normalizedPolynomial (-1) :=
    h.normalized_Ioo_neg_one_zero_subset_component
      leftOrientationPoint_mem_Ioo
  rw [h.normalized_endpoint_component_eq_Ioo] at hhalf
  by_contra hbeta
  have hbeta_neg : h.normalizedRightBoundary < 0 := lt_of_not_ge hbeta
  let x := h.normalizedRightBoundary / 2
  have hx : x ∈ Ioo (-1 : ℝ) 0 := by
    dsimp [x]
    norm_num [leftOrientationPoint] at hhalf
    constructor <;> linarith [hhalf.2, hbeta_neg]
  have hxC := h.normalized_Ioo_neg_one_zero_subset_component hx
  rw [h.normalized_endpoint_component_eq_Ioo] at hxC
  dsimp [x] at hxC
  linarith [hxC.2, hbeta_neg]
lemma normalized_residual_root_mem_Icc {r : ℝ}
    (hr : r ∈ endpointResidualRoots h.normalizedPolynomial) :
    r ∈ Icc h.normalizedRightBoundary 1 := by
  have hr' := mem_endpointResidualRoots.mp hr
  have hrIcc := h.normalized_admissible.root_mem_Icc hr'.1
  let a := sInf (sublevelComponent h.normalizedPolynomial (-1))
  have hcomponent : sublevelComponent h.normalizedPolynomial (-1) =
      Ioo a h.normalizedRightBoundary := by
    simpa only [a] using! h.normalized_endpoint_component_eq_Ioo
  have hnegoneC : (-1 : ℝ) ∈
      sublevelComponent h.normalizedPolynomial (-1) :=
    mem_connectedComponentIn
      (root_mem_sublevelSet h.neg_one_mem_normalized_roots)
  have ha : a < -1 := by
    rw [hcomponent] at hnegoneC
    exact hnegoneC.1
  have hrnotC : r ∉ sublevelComponent h.normalizedPolynomial (-1) := by
    intro hrC
    have hcomponents :
        sublevelComponent h.normalizedPolynomial r =
          sublevelComponent h.normalizedPolynomial (-1) :=
      (connectedComponentIn_eq hrC).symm
    exact hr'.2 (h.normalized_componentAtomized hr'.1
      h.neg_one_mem_normalized_roots hcomponents)
  have hrnotI : r ∉ Ioo a h.normalizedRightBoundary := by
    rwa [← hcomponent]
  change ¬(a < r ∧ r < h.normalizedRightBoundary) at hrnotI
  rcases not_and_or.mp hrnotI with hleft | hright
  · exact False.elim (hleft (ha.trans_le hrIcc.1))
  · exact ⟨le_of_not_gt hright, hrIcc.2⟩
lemma normalizedRightBoundary_abs_eval_eq_one :
    |h.normalizedPolynomial.eval h.normalizedRightBoundary| = 1 := by
  have hend := sublevelComponent_endpoints_frontier
    h.normalized_admissible
    (root_mem_sublevelSet h.neg_one_mem_normalized_roots)
  exact frontier_sublevelSet_abs_eval_eq_one h.normalizedPolynomial hend.2
lemma endpointMultiplicity_add_residual_card :
    endpointMultiplicity h.normalizedPolynomial +
        (endpointResidualRoots h.normalizedPolynomial).card =
      h.normalizedPolynomial.natDegree := by
  have hcard := congrArg Multiset.card
    (replicate_endpoint_add_residual h.normalizedPolynomial)
  rw [Multiset.card_add, Multiset.card_replicate,
    h.normalized_admissible.card_roots_eq_natDegree] at hcard
  exact hcard
lemma endpointMultiplicity_pos :
    0 < endpointMultiplicity h.normalizedPolynomial := by
  classical
  rw [endpointMultiplicity]
  exact Multiset.count_pos.mpr h.neg_one_mem_normalized_roots
lemma normalized_roots_sum_eq_endpoint_add_residual :
    h.normalizedPolynomial.roots.sum =
      -(endpointMultiplicity h.normalizedPolynomial : ℝ) +
        (endpointResidualRoots h.normalizedPolynomial).sum := by
  rw [← replicate_endpoint_add_residual h.normalizedPolynomial]
  simp
lemma normalized_roots_sum_nonpos :
    h.normalizedPolynomial.roots.sum ≤ 0 := by
  have hdegree : 0 < (h.normalizedPolynomial.natDegree : ℝ) := by
    exact_mod_cast (h.normalized_admissible.monic.natDegree_pos.mpr
      h.normalized_admissible.ne_one)
  have hm := h.normalized_mean_nonpos
  rw [empiricalRootMean, div_le_iff₀ hdegree] at hm
  simpa using! hm
lemma normalized_abs_eval_eq_endpoint_mul_residual (x : ℝ) :
    |h.normalizedPolynomial.eval x| =
      |x + 1| ^ endpointMultiplicity h.normalizedPolynomial *
        ((endpointResidualRoots h.normalizedPolynomial).map
          fun r ↦ |x - r|).prod := by
  rw [h.normalized_admissible.abs_eval_eq_prod_abs_roots,
    ← replicate_endpoint_add_residual h.normalizedPolynomial]
  simp [sub_neg_eq_add]
lemma normalized_boundary_product_identity :
    1 = (1 + h.normalizedRightBoundary) ^
          endpointMultiplicity h.normalizedPolynomial *
        ((endpointResidualRoots h.normalizedPolynomial).map
          fun r ↦ |h.normalizedRightBoundary - r|).prod := by
  calc
    1 = |h.normalizedPolynomial.eval h.normalizedRightBoundary| :=
      h.normalizedRightBoundary_abs_eval_eq_one.symm
    _ = |h.normalizedRightBoundary + 1| ^
          endpointMultiplicity h.normalizedPolynomial *
        ((endpointResidualRoots h.normalizedPolynomial).map
          fun r ↦ |h.normalizedRightBoundary - r|).prod :=
      h.normalized_abs_eval_eq_endpoint_mul_residual _
    _ = (1 + h.normalizedRightBoundary) ^
          endpointMultiplicity h.normalizedPolynomial *
        ((endpointResidualRoots h.normalizedPolynomial).map
          fun r ↦ |h.normalizedRightBoundary - r|).prod := by
      rw [abs_of_nonneg]
      · ring
      · linarith [h.normalizedRightBoundary_nonneg]
lemma one_le_endpoint_pow_mul_one_sub_boundary_pow :
    1 ≤ (1 + h.normalizedRightBoundary) ^
          endpointMultiplicity h.normalizedPolynomial *
        (1 - h.normalizedRightBoundary) ^
          (endpointResidualRoots h.normalizedPolynomial).card := by
  have hprod :
      ((endpointResidualRoots h.normalizedPolynomial).map
        fun r ↦ |h.normalizedRightBoundary - r|).prod ≤
        (1 - h.normalizedRightBoundary) ^
          (endpointResidualRoots h.normalizedPolynomial).card := by
    have hmap := Multiset.prod_map_le_prod_map₀
      (s := endpointResidualRoots h.normalizedPolynomial)
      (fun r ↦ |h.normalizedRightBoundary - r|)
      (fun _ ↦ 1 - h.normalizedRightBoundary)
      (fun r hr ↦ abs_nonneg _)
      (fun r hr ↦ by
        change |h.normalizedRightBoundary - r| ≤
          1 - h.normalizedRightBoundary
        have hrIcc := h.normalized_residual_root_mem_Icc hr
        rw [abs_of_nonpos (sub_nonpos.mpr hrIcc.1)]
        linarith [hrIcc.2])
    simpa using! hmap
  calc
    1 = (1 + h.normalizedRightBoundary) ^
          endpointMultiplicity h.normalizedPolynomial *
        ((endpointResidualRoots h.normalizedPolynomial).map
          fun r ↦ |h.normalizedRightBoundary - r|).prod :=
      h.normalized_boundary_product_identity
    _ ≤ (1 + h.normalizedRightBoundary) ^
          endpointMultiplicity h.normalizedPolynomial *
        (1 - h.normalizedRightBoundary) ^
          (endpointResidualRoots h.normalizedPolynomial).card :=
      mul_le_mul_of_nonneg_left hprod
        (pow_nonneg (by linarith [h.normalizedRightBoundary_nonneg]) _)
lemma normalizedRightBoundary_le_one_of_residual_ne_zero
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    h.normalizedRightBoundary ≤ 1 := by
  have hcard : 0 < (endpointResidualRoots h.normalizedPolynomial).card :=
    Multiset.card_pos.mpr hres
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  have hrIcc := h.normalized_residual_root_mem_Icc hr
  exact hrIcc.1.trans hrIcc.2
lemma natDegree_le_twice_endpointMultiplicity_of_boundary_eq_zero
    (hbeta : h.normalizedRightBoundary = 0) :
    h.normalizedPolynomial.natDegree ≤
      2 * endpointMultiplicity h.normalizedPolynomial := by
  let s := endpointResidualRoots h.normalizedPolynomial
  have hprod_abs : (s.map fun r ↦ |r|).prod = 1 := by
    simpa [s, hbeta, abs_neg] using!
      h.normalized_boundary_product_identity.symm
  have hmap : (s.map fun r ↦ |r|) = s := by
    calc
      (s.map fun r ↦ |r|) = s.map id := by
        apply Multiset.map_congr rfl
        intro r hr
        change |r| = id r
        have hrIcc := h.normalized_residual_root_mem_Icc
          (by simpa [s] using! hr)
        have hr0 : 0 ≤ r := by
          rw [← hbeta]
          exact hrIcc.1
        simp [id, abs_of_nonneg hr0]
      _ = s := Multiset.map_id s
  rw [hmap] at hprod_abs
  have hs : s = Multiset.replicate s.card (1 : ℝ) :=
    multiset_eq_replicate_one_of_mem_Icc_of_prod_eq_one
      (fun r hr ↦ by
        have hrIcc := h.normalized_residual_root_mem_Icc
          (by simpa [s] using! hr)
        exact ⟨by linarith [hrIcc.1, hbeta], hrIcc.2⟩)
      hprod_abs
  have hs_sum : s.sum = (s.card : ℝ) := by
    rw [hs]
    simp
  have hcard_real : (s.card : ℝ) ≤
      (endpointMultiplicity h.normalizedPolynomial : ℝ) := by
    have hsum := h.normalized_roots_sum_nonpos
    rw [h.normalized_roots_sum_eq_endpoint_add_residual] at hsum
    change -(endpointMultiplicity h.normalizedPolynomial : ℝ) + s.sum ≤ 0 at hsum
    linarith [hs_sum]
  have hcard_nat : s.card ≤ endpointMultiplicity h.normalizedPolynomial := by
    exact_mod_cast hcard_real
  have htotal := h.endpointMultiplicity_add_residual_card
  change endpointMultiplicity h.normalizedPolynomial + s.card =
    h.normalizedPolynomial.natDegree at htotal
  omega
lemma natDegree_le_twice_endpointMultiplicity_of_boundary_pos
    (hbeta : 0 < h.normalizedRightBoundary) :
    h.normalizedPolynomial.natDegree ≤
      2 * endpointMultiplicity h.normalizedPolynomial := by
  by_cases hres : endpointResidualRoots h.normalizedPolynomial = 0
  · have htotal := h.endpointMultiplicity_add_residual_card
    rw [hres, Multiset.card_zero, add_zero] at htotal
    omega
  · have hbeta_le := h.normalizedRightBoundary_le_one_of_residual_ne_zero hres
    by_contra hdegree
    have htotal := h.endpointMultiplicity_add_residual_card
    have hklt : endpointMultiplicity h.normalizedPolynomial <
        (endpointResidualRoots h.normalizedPolynomial).card := by
      omega
    have hdiff : 0 <
        (endpointResidualRoots h.normalizedPolynomial).card -
          endpointMultiplicity h.normalizedPolynomial :=
      Nat.sub_pos_iff_lt.mpr hklt
    have hq0 : 0 ≤ 1 - h.normalizedRightBoundary := by linarith
    have hq1 : 1 - h.normalizedRightBoundary < 1 := by linarith
    have hqpow :
        (1 - h.normalizedRightBoundary) ^
            ((endpointResidualRoots h.normalizedPolynomial).card -
              endpointMultiplicity h.normalizedPolynomial) < 1 :=
      pow_lt_one₀ hq0 hq1 hdiff.ne'
    have hp0 : 0 ≤
        (1 + h.normalizedRightBoundary) *
          (1 - h.normalizedRightBoundary) :=
      mul_nonneg (by linarith) hq0
    have hp1 :
        (1 + h.normalizedRightBoundary) *
            (1 - h.normalizedRightBoundary) ≤ 1 := by
      nlinarith [sq_nonneg h.normalizedRightBoundary]
    have hppow :
        ((1 + h.normalizedRightBoundary) *
          (1 - h.normalizedRightBoundary)) ^
            endpointMultiplicity h.normalizedPolynomial ≤ 1 :=
      pow_le_one₀ hp0 hp1
    have hrearrange :
        (1 + h.normalizedRightBoundary) ^
              endpointMultiplicity h.normalizedPolynomial *
            (1 - h.normalizedRightBoundary) ^
              (endpointResidualRoots h.normalizedPolynomial).card =
          ((1 + h.normalizedRightBoundary) *
              (1 - h.normalizedRightBoundary)) ^
                endpointMultiplicity h.normalizedPolynomial *
            (1 - h.normalizedRightBoundary) ^
              ((endpointResidualRoots h.normalizedPolynomial).card -
                endpointMultiplicity h.normalizedPolynomial) := by
      have hm : (endpointResidualRoots h.normalizedPolynomial).card =
          endpointMultiplicity h.normalizedPolynomial +
            ((endpointResidualRoots h.normalizedPolynomial).card -
              endpointMultiplicity h.normalizedPolynomial) := by omega
      conv_lhs =>
        rw [hm, pow_add]
      conv_rhs =>
        rw [mul_pow]
      ring
    have hrhs_lt :
        (1 + h.normalizedRightBoundary) ^
              endpointMultiplicity h.normalizedPolynomial *
            (1 - h.normalizedRightBoundary) ^
              (endpointResidualRoots h.normalizedPolynomial).card < 1 := by
      rw [hrearrange]
      calc
        ((1 + h.normalizedRightBoundary) *
              (1 - h.normalizedRightBoundary)) ^
                endpointMultiplicity h.normalizedPolynomial *
            (1 - h.normalizedRightBoundary) ^
              ((endpointResidualRoots h.normalizedPolynomial).card -
                endpointMultiplicity h.normalizedPolynomial) ≤
            1 * (1 - h.normalizedRightBoundary) ^
              ((endpointResidualRoots h.normalizedPolynomial).card -
                endpointMultiplicity h.normalizedPolynomial) :=
          mul_le_mul_of_nonneg_right hppow (pow_nonneg hq0 _)
        _ < 1 := by simpa using! hqpow
    exact (not_lt_of_ge
      h.one_le_endpoint_pow_mul_one_sub_boundary_pow) hrhs_lt
theorem natDegree_le_twice_endpointMultiplicity :
    h.normalizedPolynomial.natDegree ≤
      2 * endpointMultiplicity h.normalizedPolynomial := by
  rcases h.normalizedRightBoundary_nonneg.eq_or_lt with hbeta | hbeta
  · exact h.natDegree_le_twice_endpointMultiplicity_of_boundary_eq_zero
      hbeta.symm
  · exact h.natDegree_le_twice_endpointMultiplicity_of_boundary_pos hbeta
theorem endpointMultiplicityFraction_ge_half :
    (1 / 2 : ℝ) ≤ endpointMultiplicityFraction h.normalizedPolynomial := by
  have hdegree : 0 < (h.normalizedPolynomial.natDegree : ℝ) := by
    exact_mod_cast (h.normalized_admissible.monic.natDegree_pos.mpr
      h.normalized_admissible.ne_one)
  rw [endpointMultiplicityFraction, le_div_iff₀ hdegree]
  have hcast : (h.normalizedPolynomial.natDegree : ℝ) ≤
      2 * (endpointMultiplicity h.normalizedPolynomial : ℝ) := by
    exact_mod_cast h.natDegree_le_twice_endpointMultiplicity
  norm_num
  linarith
end EndpointNormalizationHypotheses
end
end Erdos1038
end
section
open scoped BigOperators Real
open Finset MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
abbrev NormalizedResidualIndex {f : Polynomial ℝ}
    (h : EndpointNormalizationHypotheses f) :=
  ↑(endpointResidualRoots h.normalizedPolynomial).toFinset
def normalizedResidualWeight {f : Polynomial ℝ}
    (h : EndpointNormalizationHypotheses f)
    (i : NormalizedResidualIndex h) : ℝ :=
  ((endpointResidualRoots h.normalizedPolynomial).count (i : ℝ) : ℝ) /
    ((endpointResidualRoots h.normalizedPolynomial).card : ℝ)
def normalizedResidualLocation {f : Polynomial ℝ}
    (h : EndpointNormalizationHypotheses f)
    (i : NormalizedResidualIndex h) : ℝ :=
  (i : ℝ) + 1
def normalizedEndpointResidualRatio {f : Polynomial ℝ}
    (h : EndpointNormalizationHypotheses f) : ℝ :=
  (endpointMultiplicity h.normalizedPolynomial : ℝ) /
    ((endpointResidualRoots h.normalizedPolynomial).card : ℝ)
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
lemma normalized_residual_card_pos
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    0 < (endpointResidualRoots h.normalizedPolynomial).card :=
  Multiset.card_pos.mpr hres
lemma normalizedResidualIndex_nonempty
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    Nonempty (NormalizedResidualIndex h) := by
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp
    (h.normalized_residual_card_pos hres)
  exact ⟨⟨r, Multiset.mem_toFinset.mpr hr⟩⟩
def normalizedResidualConfiguration
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    ResidualConfiguration (NormalizedResidualIndex h) where
  weight := normalizedResidualWeight h
  weight_pos := by
    intro i
    apply div_pos
    · exact_mod_cast Multiset.count_pos.mpr
        (Multiset.mem_toFinset.mp i.property)
    · exact_mod_cast h.normalized_residual_card_pos hres
  sum_weight := by
    let s := endpointResidualRoots h.normalizedPolynomial
    change ∑ i : ↑s.toFinset, ((s.count (i : ℝ) : ℝ) / (s.card : ℝ)) = 1
    rw [Finset.sum_coe_sort s.toFinset
      (fun r : ℝ ↦ (s.count r : ℝ) / (s.card : ℝ)),
      ← Finset.sum_div, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq]
    exact div_self (by exact_mod_cast (h.normalized_residual_card_pos hres).ne')
  location := normalizedResidualLocation h
  location_mem := by
    intro i
    have hi : (i : ℝ) ∈ endpointResidualRoots h.normalizedPolynomial :=
      Multiset.mem_toFinset.mp i.property
    have hiIcc := h.normalized_residual_root_mem_Icc hi
    have hb0 := h.normalizedRightBoundary_nonneg
    constructor
    · dsimp [normalizedResidualLocation]
      linarith [hiIcc.1, hb0]
    · dsimp [normalizedResidualLocation]
      linarith [hiIcc.2]
@[simp]
lemma normalizedResidualConfiguration_weight
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    (i : NormalizedResidualIndex h) :
    (h.normalizedResidualConfiguration hres).weight i =
      ((endpointResidualRoots h.normalizedPolynomial).count (i : ℝ) : ℝ) /
        ((endpointResidualRoots h.normalizedPolynomial).card : ℝ) := rfl
@[simp]
lemma normalizedResidualConfiguration_location
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    (i : NormalizedResidualIndex h) :
    (h.normalizedResidualConfiguration hres).location i = (i : ℝ) + 1 := rfl
lemma normalizedResidualLocation_injective :
    Function.Injective (normalizedResidualLocation h) := by
  intro i j hij
  apply Subtype.ext
  dsimp [normalizedResidualLocation] at hij
  linarith
lemma normalizedResidualConfiguration_location_injective
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    Function.Injective (h.normalizedResidualConfiguration hres).location :=
  h.normalizedResidualLocation_injective
lemma normalizedResidualConfiguration_location_strictMono
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    StrictMono (h.normalizedResidualConfiguration hres).location := by
  intro i j hij
  simp only [normalizedResidualConfiguration_location]
  change (i : ℝ) < (j : ℝ) at hij
  linarith
lemma normalizedRightBoundary_lt_residual_root {r : ℝ}
    (hr : r ∈ endpointResidualRoots h.normalizedPolynomial) :
    h.normalizedRightBoundary < r := by
  have hrIcc := h.normalized_residual_root_mem_Icc hr
  apply lt_of_le_of_ne hrIcc.1
  intro hbr
  have hbnot : h.normalizedRightBoundary ∉
      sublevelSet h.normalizedPolynomial := by
    simpa [normalizedRightBoundary] using!
      sublevelComponent_sSup_not_mem h.normalized_admissible
        (root_mem_sublevelSet h.neg_one_mem_normalized_roots)
  apply hbnot
  rw [hbr]
  exact root_mem_sublevelSet (mem_endpointResidualRoots.mp hr).1
theorem one_le_normalizedEndpointResidualRatio
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    1 ≤ normalizedEndpointResidualRatio h := by
  have hcard : (endpointResidualRoots h.normalizedPolynomial).card ≤
      endpointMultiplicity h.normalizedPolynomial := by
    have htotal := h.endpointMultiplicity_add_residual_card
    have hhalf := h.natDegree_le_twice_endpointMultiplicity
    omega
  rw [normalizedEndpointResidualRatio]
  apply (le_div_iff₀ (by
    exact_mod_cast h.normalized_residual_card_pos hres)).2
  simpa using! (show
    ((endpointResidualRoots h.normalizedPolynomial).card : ℝ) ≤
      (endpointMultiplicity h.normalizedPolynomial : ℝ) by
        exact_mod_cast hcard)
lemma normalizedResidualConfiguration_weighted_log_sum
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) (x : ℝ) :
    ∑ i, (h.normalizedResidualConfiguration hres).weight i *
        Real.log |x - (h.normalizedResidualConfiguration hres).location i| =
      ((endpointResidualRoots h.normalizedPolynomial).card : ℝ)⁻¹ *
        ((endpointResidualRoots h.normalizedPolynomial).map fun r ↦
          Real.log |(x - 1) - r|).sum := by
  let s := endpointResidualRoots h.normalizedPolynomial
  have haggr :
      (s.map fun r ↦ Real.log |(x - 1) - r|).sum =
        ∑ r ∈ s.toFinset,
          (s.count r : ℝ) * Real.log |(x - 1) - r| := by
    simpa [nsmul_eq_mul] using!
      (Finset.sum_multiset_map_count s
        (fun r ↦ Real.log |(x - 1) - r|))
  change ∑ i : ↑s.toFinset,
      ((s.count (i : ℝ) : ℝ) / (s.card : ℝ)) *
        Real.log |x - ((i : ℝ) + 1)| =
    (s.card : ℝ)⁻¹ * (s.map fun r ↦ Real.log |(x - 1) - r|).sum
  rw [Finset.sum_coe_sort s.toFinset
    (fun r : ℝ ↦ ((s.count r : ℝ) / (s.card : ℝ)) *
      Real.log |x - (r + 1)|)]
  calc
    ∑ r ∈ s.toFinset,
        ((s.count r : ℝ) / (s.card : ℝ)) *
          Real.log |x - (r + 1)| =
        ∑ r ∈ s.toFinset,
          ((s.count r : ℝ) * Real.log |(x - 1) - r|) /
            (s.card : ℝ) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [show x - (r + 1) = (x - 1) - r by ring]
      ring
    _ = (∑ r ∈ s.toFinset,
          (s.count r : ℝ) * Real.log |(x - 1) - r|) /
            (s.card : ℝ) := by
      rw [Finset.sum_div]
    _ = (s.card : ℝ)⁻¹ *
          (s.map fun r ↦ Real.log |(x - 1) - r|).sum := by
      rw [← haggr]
      exact (inv_mul_eq_div _ _).symm
theorem normalized_residualPotential_eq_root_log_sum
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) (x : ℝ) :
    residualPotential (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) x =
      ((endpointResidualRoots h.normalizedPolynomial).card : ℝ)⁻¹ *
        (h.normalizedPolynomial.roots.map fun r ↦
          Real.log |(x - 1) - r|).sum := by
  let p := h.normalizedPolynomial
  let s := endpointResidualRoots p
  let m := endpointMultiplicity p
  have hsplit :
      (p.roots.map fun r ↦ Real.log |(x - 1) - r|).sum =
        (m : ℝ) * Real.log |x| +
          (s.map fun r ↦ Real.log |(x - 1) - r|).sum := by
    rw [← replicate_endpoint_add_residual p]
    simp [p, s, m]
  rw [residualPotential,
    h.normalizedResidualConfiguration_weighted_log_sum hres]
  change ((m : ℝ) / (s.card : ℝ)) * Real.log |x| +
      (s.card : ℝ)⁻¹ *
        (s.map fun r ↦ Real.log |(x - 1) - r|).sum =
    (s.card : ℝ)⁻¹ *
      (p.roots.map fun r ↦ Real.log |(x - 1) - r|).sum
  rw [hsplit]
  rw [div_eq_mul_inv]
  ring
theorem empiricalPotential_eq_normalized_residualPotential
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) (x : ℝ) :
    empiricalPotential h.normalizedPolynomial (x - 1) =
      ((endpointResidualRoots h.normalizedPolynomial).card : ℝ) /
          (h.normalizedPolynomial.natDegree : ℝ) *
        residualPotential (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) x := by
  have hn : ((endpointResidualRoots h.normalizedPolynomial).card : ℝ) ≠ 0 := by
    exact_mod_cast (h.normalized_residual_card_pos hres).ne'
  have hd : (h.normalizedPolynomial.natDegree : ℝ) ≠ 0 := by
    exact_mod_cast (h.normalized_admissible.monic.natDegree_pos.mpr
      h.normalized_admissible.ne_one).ne'
  rw [empiricalPotential,
    h.normalized_residualPotential_eq_root_log_sum hres]
  field_simp
theorem normalized_residualPotential_neg_iff_empiricalPotential_neg
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) (x : ℝ) :
    residualPotential (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) x < 0 ↔
      empiricalPotential h.normalizedPolynomial (x - 1) < 0 := by
  rw [h.empiricalPotential_eq_normalized_residualPotential hres]
  have hc : 0 <
      ((endpointResidualRoots h.normalizedPolynomial).card : ℝ) /
        (h.normalizedPolynomial.natDegree : ℝ) := by
    exact div_pos
      (by exact_mod_cast h.normalized_residual_card_pos hres)
      (by
        exact_mod_cast (h.normalized_admissible.monic.natDegree_pos.mpr
          h.normalized_admissible.ne_one))
  constructor
  · intro hx
    exact mul_neg_of_pos_of_neg hc hx
  · intro hx
    apply lt_of_not_ge
    intro hnonneg
    exact (not_lt_of_ge (mul_nonneg hc.le hnonneg)) hx
theorem normalized_residualPotential_eq_log_abs_eval
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {x : ℝ} (hx : x ∉ rootSet h.normalizedPolynomial) :
    residualPotential (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) (x + 1) =
      ((endpointResidualRoots h.normalizedPolynomial).card : ℝ)⁻¹ *
        Real.log |h.normalizedPolynomial.eval x| := by
  rw [h.normalized_residualPotential_eq_root_log_sum hres]
  rw [show x + 1 - 1 = x by ring,
    ← log_abs_eval_eq_sum_log_abs_roots h.normalized_admissible hx]
lemma shifted_mem_normalized_roots_iff
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) (x : ℝ) :
    x - 1 ∈ h.normalizedPolynomial.roots ↔
      x = 0 ∨
        ∃ i : NormalizedResidualIndex h,
          x = (h.normalizedResidualConfiguration hres).location i := by
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hxne : x - 1 ≠ (-1 : ℝ) := by
        intro heq
        apply hx0
        linarith
      have hxs : x - 1 ∈ endpointResidualRoots h.normalizedPolynomial :=
        mem_endpointResidualRoots.mpr ⟨hx, hxne⟩
      let i : NormalizedResidualIndex h :=
        ⟨x - 1, Multiset.mem_toFinset.mpr hxs⟩
      refine ⟨i, ?_⟩
      change x = (x - 1) + 1
      ring
  · rintro (rfl | ⟨i, rfl⟩)
    · simpa using! h.neg_one_mem_normalized_roots
    · have hi : (i : ℝ) ∈ endpointResidualRoots h.normalizedPolynomial :=
        Multiset.mem_toFinset.mp i.property
      simpa using! (mem_endpointResidualRoots.mp hi).1
theorem normalized_boundary_isResidualSeparationPoint
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    IsResidualSeparationPoint (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h)
      (h.normalizedRightBoundary + 1) := by
  have hbnot : h.normalizedRightBoundary ∉
      sublevelSet h.normalizedPolynomial := by
    simpa [normalizedRightBoundary] using!
      sublevelComponent_sSup_not_mem h.normalized_admissible
        (root_mem_sublevelSet h.neg_one_mem_normalized_roots)
  have hbnotroot : h.normalizedRightBoundary ∉
      rootSet h.normalizedPolynomial := by
    intro hb
    exact hbnot (rootSet_subset_sublevelSet h.normalizedPolynomial hb)
  refine ⟨by linarith [h.normalizedRightBoundary_nonneg], ?_, ?_⟩
  · intro i
    have hi : (i : ℝ) ∈ endpointResidualRoots h.normalizedPolynomial :=
      Multiset.mem_toFinset.mp i.property
    change h.normalizedRightBoundary + 1 < (i : ℝ) + 1
    linarith [h.normalizedRightBoundary_lt_residual_root hi]
  · have hpotential :=
      h.normalized_residualPotential_eq_log_abs_eval hres hbnotroot
    rw [h.normalizedRightBoundary_abs_eval_eq_one, Real.log_one,
      mul_zero] at hpotential
    rw [hpotential]
theorem exists_normalized_isResidualSeparationPoint
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    ∃ b, IsResidualSeparationPoint (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) b :=
  ⟨h.normalizedRightBoundary + 1,
    h.normalized_boundary_isResidualSeparationPoint hres⟩
theorem shifted_sublevelSet_eq_residualNegativeWithPoles
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    {x : ℝ | x - 1 ∈ sublevelSet h.normalizedPolynomial} =
      residualNegativeWithPoles (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) := by
  ext x
  change (x - 1 ∈ sublevelSet h.normalizedPolynomial) ↔
    x = 0 ∨
      (∃ i : NormalizedResidualIndex h,
        x = (h.normalizedResidualConfiguration hres).location i) ∨
      residualPotential (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) x < 0
  by_cases hxroot : x - 1 ∈ h.normalizedPolynomial.roots
  · constructor
    · intro hx
      exact Or.imp_right (fun hi ↦ Or.inl hi)
        ((h.shifted_mem_normalized_roots_iff hres x).mp hxroot)
    · intro hx
      exact root_mem_sublevelSet hxroot
  · have hpoles : ¬ (x = 0 ∨
        ∃ i : NormalizedResidualIndex h,
          x = (h.normalizedResidualConfiguration hres).location i) := by
      intro hpoles
      exact hxroot ((h.shifted_mem_normalized_roots_iff hres x).mpr hpoles)
    have hxrootSet : x - 1 ∉ rootSet h.normalizedPolynomial := by
      simpa only [mem_rootSet_iff] using! hxroot
    constructor
    · intro hxsub
      right
      right
      apply (h.normalized_residualPotential_neg_iff_empiricalPotential_neg
        hres x).mpr
      exact (empiricalPotential_neg_iff_sublevel h.normalized_admissible
        hxrootSet).mpr hxsub
    · rintro (hx0 | hi | hpotential)
      · exact False.elim (hpoles (Or.inl hx0))
      · exact False.elim (hpoles (Or.inr hi))
      · apply (empiricalPotential_neg_iff_sublevel
          h.normalized_admissible hxrootSet).mp
        exact (h.normalized_residualPotential_neg_iff_empiricalPotential_neg
          hres x).mp hpotential
theorem volume_residualNegativeWithPoles_eq_normalized_sublevelVolume
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    volume (residualNegativeWithPoles (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h)) =
      sublevelVolume h.normalizedPolynomial := by
  rw [← h.shifted_sublevelSet_eq_residualNegativeWithPoles hres]
  rw [sublevelVolume]
  change volume ((fun x : ℝ ↦ x + (-1)) ⁻¹'
      sublevelSet h.normalizedPolynomial) =
    volume (sublevelSet h.normalizedPolynomial)
  exact measure_preimage_add_right (volume : MeasureTheory.Measure ℝ) (-1)
    (sublevelSet h.normalizedPolynomial)
theorem volume_residualNegativeWithPoles_eq_sublevelVolume
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    volume (residualNegativeWithPoles (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h)) = sublevelVolume f :=
  (h.volume_residualNegativeWithPoles_eq_normalized_sublevelVolume hres).trans
    h.normalized_sublevelVolume
end EndpointNormalizationHypotheses
def residualBackgroundAway {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (i : ι) (x : ℝ) : ℝ := by
  classical
  exact k * Real.log |x| +
    ∑ j ∈ Finset.univ.erase i,
      C.weight j * Real.log |x - C.location j|
lemma residualPotential_eq_backgroundAway_add {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (i : ι) (x : ℝ) :
    residualPotential C k x = residualBackgroundAway C k i x +
      C.weight i * Real.log |x - C.location i| := by
  classical
  rw [residualPotential, residualBackgroundAway,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  ring
lemma residualBackgroundAway_location {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (i : ι) :
    residualBackgroundAway C k i (C.location i) =
      residualBackgroundAt C k i := by
  rw [residualBackgroundAway, residualBackgroundAt,
    abs_of_pos (lt_of_lt_of_le zero_lt_one (C.location_mem i).1)]
lemma weighted_log_abs_sub_le_log_abs_sub
    {a d b y : ℝ} (had : a < d) (hdb : d < b)
    (hy : y < a ∨ b < y) :
    (b - d) / (b - a) * Real.log |a - y| +
        (d - a) / (b - a) * Real.log |b - y| ≤
      Real.log |d - y| := by
  have hab : 0 < b - a := by linarith
  have hlam : 0 ≤ (b - d) / (b - a) :=
    div_nonneg (sub_nonneg.mpr hdb.le) hab.le
  have hmu : 0 ≤ (d - a) / (b - a) :=
    div_nonneg (sub_nonneg.mpr had.le) hab.le
  have hsum : (b - d) / (b - a) + (d - a) / (b - a) = 1 := by
    field_simp [hab.ne']
    ring
  have hay : 0 < |a - y| := by
    rw [abs_pos]
    rcases hy with hy | hy <;> linarith
  have hby : 0 < |b - y| := by
    rw [abs_pos]
    rcases hy with hy | hy <;> linarith
  have hmean :
      (b - d) / (b - a) * |a - y| +
          (d - a) / (b - a) * |b - y| = |d - y| := by
    rcases hy with hy | hy
    · rw [abs_of_pos (by linarith : 0 < a - y),
          abs_of_pos (by linarith : 0 < b - y),
          abs_of_pos (by linarith : 0 < d - y)]
      field_simp [hab.ne']
      ring
    · rw [abs_of_neg (by linarith : a - y < 0),
          abs_of_neg (by linarith : b - y < 0),
          abs_of_neg (by linarith : d - y < 0)]
      field_simp [hab.ne']
      ring
  have hconcave := strictConcaveOn_log_Ioi.concaveOn.2
    (show |a - y| ∈ Ioi (0 : ℝ) from hay)
    (show |b - y| ∈ Ioi (0 : ℝ) from hby)
    hlam hmu hsum
  simpa only [smul_eq_mul, hmean] using! hconcave
theorem two_mul_residualRadius_le_of_local_endpoints
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k a b : ℝ} (i : ι) (hk : 0 ≤ k) (ha0 : 0 < a)
    (hai : a < C.location i) (hib : C.location i < b)
    (hout : ∀ j, j ≠ i → C.location j < a ∨ b < C.location j)
    (hWa : residualPotential C k a = 0)
    (hWb : residualPotential C k b = 0) :
    2 * residualRadius C k i ≤ b - a := by
  classical
  let d := C.location i
  have hadi : a < d := by simpa [d] using! hai
  have hdib : d < b := by simpa [d] using! hib
  let lam := (b - d) / (b - a)
  let mu := (d - a) / (b - a)
  have hab : 0 < b - a := by linarith
  have hlam0 : 0 < lam := by
    exact div_pos (sub_pos.mpr hdib) hab
  have hmu0 : 0 < mu := by
    exact div_pos (sub_pos.mpr hadi) hab
  have hlammu : lam + mu = 1 := by
    dsimp [lam, mu]
    field_simp [hab.ne']
    ring
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hlogzero :
      lam * Real.log a + mu * Real.log b ≤ Real.log d := by
    have hlog := weighted_log_abs_sub_le_log_abs_sub
      (a := a) (d := d) (b := b) (y := 0)
      (by simpa [d] using! hai) (by simpa [d] using! hib) (Or.inl ha0)
    simpa [abs_of_pos ha0, abs_of_pos (by linarith : 0 < b),
      abs_of_pos hd0] using! hlog
  have hklog :
      lam * (k * Real.log a) + mu * (k * Real.log b) ≤
        k * Real.log d := by
    have := mul_le_mul_of_nonneg_left hlogzero hk
    nlinarith
  have hsumlog :
      lam * (∑ j ∈ Finset.univ.erase i,
          C.weight j * Real.log |a - C.location j|) +
        mu * (∑ j ∈ Finset.univ.erase i,
          C.weight j * Real.log |b - C.location j|) ≤
      ∑ j ∈ Finset.univ.erase i,
        C.weight j * Real.log |d - C.location j| := by
    calc
      lam * (∑ j ∈ Finset.univ.erase i,
          C.weight j * Real.log |a - C.location j|) +
          mu * (∑ j ∈ Finset.univ.erase i,
          C.weight j * Real.log |b - C.location j|) =
        ∑ j ∈ Finset.univ.erase i, C.weight j *
          (lam * Real.log |a - C.location j| +
            mu * Real.log |b - C.location j|) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ ≤ ∑ j ∈ Finset.univ.erase i,
          C.weight j * Real.log |d - C.location j| := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (C.weight_pos j).le
        apply weighted_log_abs_sub_le_log_abs_sub
        · simpa [d] using! hai
        · simpa [d] using! hib
        · exact hout j (Finset.mem_erase.mp hj).1
  have hbackground :
      lam * residualBackgroundAway C k i a +
          mu * residualBackgroundAway C k i b ≤
        residualBackgroundAt C k i := by
    change lam * (k * Real.log |a| +
        ∑ j ∈ Finset.univ.erase i,
          C.weight j * Real.log |a - C.location j|) +
      mu * (k * Real.log |b| +
        ∑ j ∈ Finset.univ.erase i,
          C.weight j * Real.log |b - C.location j|) ≤
      k * Real.log d + ∑ j ∈ Finset.univ.erase i,
        C.weight j * Real.log |d - C.location j|
    rw [abs_of_pos ha0, abs_of_pos (by linarith : 0 < b)]
    nlinarith [hklog, hsumlog]
  have hbacka : residualBackgroundAway C k i a =
      -C.weight i * Real.log (d - a) := by
    have hdecomp := residualPotential_eq_backgroundAway_add C k i a
    rw [hWa, abs_of_neg (by linarith [hai])] at hdecomp
    have harg : -(a - C.location i) = d - a := by simp [d]
    rw [harg] at hdecomp
    linarith
  have hbackb : residualBackgroundAway C k i b =
      -C.weight i * Real.log (b - d) := by
    have hdecomp := residualPotential_eq_backgroundAway_add C k i b
    rw [hWb, abs_of_pos (by linarith [hib])] at hdecomp
    have harg : b - C.location i = b - d := by rfl
    rw [harg] at hdecomp
    linarith
  have hlogradius :
      Real.log (residualRadius C k i) ≤
        lam * Real.log (d - a) + mu * Real.log (b - d) := by
    rw [log_residualRadius]
    rw [hbacka, hbackb] at hbackground
    have hwi := C.weight_pos i
    field_simp [hwi.ne']
    nlinarith
  have hlogmean :
      lam * Real.log (d - a) + mu * Real.log (b - d) ≤
        Real.log (lam * (d - a) + mu * (b - d)) := by
    have hconcave := strictConcaveOn_log_Ioi.concaveOn.2
      (show d - a ∈ Ioi (0 : ℝ) from sub_pos.mpr hadi)
      (show b - d ∈ Ioi (0 : ℝ) from sub_pos.mpr hdib)
      hlam0.le hmu0.le hlammu
    simpa only [smul_eq_mul] using! hconcave
  let q := lam * (d - a) + mu * (b - d)
  have hqpos : 0 < q := by
    exact add_pos (mul_pos hlam0 (sub_pos.mpr hadi))
      (mul_pos hmu0 (sub_pos.mpr hdib))
  have hradius_le_q : residualRadius C k i ≤ q := by
    have hlog : Real.log (residualRadius C k i) ≤ Real.log q :=
      hlogradius.trans hlogmean
    calc
      residualRadius C k i = Real.exp (Real.log (residualRadius C k i)) := by
        rw [Real.exp_log (residualRadius_pos C k i)]
      _ ≤ Real.exp (Real.log q) := Real.exp_le_exp.mpr hlog
      _ = q := Real.exp_log hqpos
  have hqle : q ≤ (b - a) / 2 := by
    have hsquare : 0 ≤ ((d - a) - (b - d)) ^ 2 := sq_nonneg _
    dsimp [q, lam, mu]
    field_simp [hab.ne']
    nlinarith
  nlinarith
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
theorem two_mul_residualRadius_le_normalized_component_width
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    (i : NormalizedResidualIndex h) :
    2 * residualRadius (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) i ≤
      sSup (sublevelComponent h.normalizedPolynomial (i : ℝ)) -
        sInf (sublevelComponent h.normalizedPolynomial (i : ℝ)) := by
  let p := h.normalizedPolynomial
  let r : ℝ := i
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hirres : r ∈ endpointResidualRoots p := by
    exact Multiset.mem_toFinset.mp i.property
  have hirroot : r ∈ p.roots := (mem_endpointResidualRoots.mp hirres).1
  have hirne : r ≠ (-1 : ℝ) := (mem_endpointResidualRoots.mp hirres).2
  have hirsub : r ∈ sublevelSet p := root_mem_sublevelSet hirroot
  let a := sInf (sublevelComponent p r)
  let b := sSup (sublevelComponent p r)
  have hcomponent : sublevelComponent p r = Ioo a b := by
    simpa [p, r, a, b] using!
      sublevelComponent_eq_Ioo h.normalized_admissible hirsub
  have hrI : r ∈ Ioo a b := by
    rw [← hcomponent]
    exact mem_connectedComponentIn hirsub
  have ha_not_sub : a ∉ sublevelSet p := by
    simpa [p, r, a] using!
      sublevelComponent_sInf_not_mem h.normalized_admissible hirsub
  have hb_not_sub : b ∉ sublevelSet p := by
    simpa [p, r, b] using!
      sublevelComponent_sSup_not_mem h.normalized_admissible hirsub
  have ha_not_root : a ∉ rootSet p := by
    intro ha
    exact ha_not_sub (rootSet_subset_sublevelSet p ha)
  have hb_not_root : b ∉ rootSet p := by
    intro hb
    exact hb_not_sub (rootSet_subset_sublevelSet p hb)
  have hend := sublevelComponent_endpoints_frontier
    h.normalized_admissible hirsub
  have haeval : |p.eval a| = 1 := by
    simpa [p, r, a] using! frontier_sublevelSet_abs_eval_eq_one p hend.1
  have hbeval : |p.eval b| = 1 := by
    simpa [p, r, b] using! frontier_sublevelSet_abs_eval_eq_one p hend.2
  have hr0 : 0 ≤ r := by
    have hrIcc := h.normalized_residual_root_mem_Icc hirres
    linarith [hrIcc.1, h.normalizedRightBoundary_nonneg]
  have hneg_not_component : (-1 : ℝ) ∉ sublevelComponent p r := by
    intro hnegC
    have hcomponents : sublevelComponent p r = sublevelComponent p (-1) :=
      connectedComponentIn_eq hnegC
    have hrequal := h.normalized_componentAtomized hirroot
      h.neg_one_mem_normalized_roots hcomponents
    exact hirne hrequal
  have hneg_b : (-1 : ℝ) < b := by linarith [hrI.2, hr0]
  have hneg_le_a : (-1 : ℝ) ≤ a := by
    apply le_of_not_gt
    intro hnega
    apply hneg_not_component
    rw [hcomponent]
    exact ⟨hnega, hneg_b⟩
  have hneg_ne_a : (-1 : ℝ) ≠ a := by
    intro hnega
    apply ha_not_sub
    rw [← hnega]
    exact root_mem_sublevelSet h.neg_one_mem_normalized_roots
  have hneg_a : (-1 : ℝ) < a := lt_of_le_of_ne hneg_le_a hneg_ne_a
  have hout : ∀ j, j ≠ i →
      C.location j < a + 1 ∨ b + 1 < C.location j := by
    intro j hji
    let q : ℝ := j
    have hjres : q ∈ endpointResidualRoots p := by
      exact Multiset.mem_toFinset.mp j.property
    have hjroot : q ∈ p.roots := (mem_endpointResidualRoots.mp hjres).1
    have hqoutside : q < a ∨ b < q := by
      rcases lt_trichotomy q a with hqa | hqa | haq
      · exact Or.inl hqa
      · exfalso
        apply ha_not_sub
        rw [← hqa]
        exact root_mem_sublevelSet hjroot
      · rcases lt_trichotomy b q with hbq | hbq | hqb
        · exact Or.inr hbq
        · exfalso
          apply hb_not_sub
          rw [hbq]
          exact root_mem_sublevelSet hjroot
        · exfalso
          have hqC : q ∈ sublevelComponent p r := by
            rw [hcomponent]
            exact ⟨haq, hqb⟩
          have hcomponents : sublevelComponent p r =
              sublevelComponent p q := connectedComponentIn_eq hqC
          have hrq := h.normalized_componentAtomized hirroot hjroot hcomponents
          apply hji
          apply Subtype.ext
          exact hrq.symm
    change (j : ℝ) + 1 < a + 1 ∨ b + 1 < (j : ℝ) + 1
    rcases hqoutside with hqoutside | hqoutside
    · exact Or.inl (by simpa [q] using! add_lt_add_right hqoutside 1)
    · exact Or.inr (by simpa [q] using! add_lt_add_right hqoutside 1)
  have hWa : residualPotential C k (a + 1) = 0 := by
    have hpotential := h.normalized_residualPotential_eq_log_abs_eval
      hres ha_not_root
    change residualPotential C k (a + 1) =
      ((endpointResidualRoots p).card : ℝ)⁻¹ * Real.log |p.eval a|
      at hpotential
    rw [haeval, Real.log_one, mul_zero] at hpotential
    exact hpotential
  have hWb : residualPotential C k (b + 1) = 0 := by
    have hpotential := h.normalized_residualPotential_eq_log_abs_eval
      hres hb_not_root
    change residualPotential C k (b + 1) =
      ((endpointResidualRoots p).card : ℝ)⁻¹ * Real.log |p.eval b|
      at hpotential
    rw [hbeval, Real.log_one, mul_zero] at hpotential
    exact hpotential
  have hk : 0 ≤ k := by
    linarith [h.one_le_normalizedEndpointResidualRatio hres]
  have hlocal := two_mul_residualRadius_le_of_local_endpoints C i hk
    (by linarith [hneg_a])
    (by change a + 1 < (i : ℝ) + 1; linarith [hrI.1])
    (by change (i : ℝ) + 1 < b + 1; linarith [hrI.2])
    hout hWa hWb
  change 2 * residualRadius C k i ≤ b - a
  linarith
theorem ofReal_two_mul_residualRadius_le_normalized_component_volume
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    (i : NormalizedResidualIndex h) :
    ENNReal.ofReal
        (2 * residualRadius (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) i) ≤
      volume (sublevelComponent h.normalizedPolynomial (i : ℝ)) := by
  have hi : (i : ℝ) ∈ h.normalizedPolynomial.roots :=
    (mem_endpointResidualRoots.mp
      (Multiset.mem_toFinset.mp i.property)).1
  rw [sublevelComponent_eq_Ioo h.normalized_admissible
    (root_mem_sublevelSet hi), Real.volume_Ioo]
  exact ENNReal.ofReal_le_ofReal
    (h.two_mul_residualRadius_le_normalized_component_width hres i)
theorem normalizedResidualRadiusSum_gt_one_third
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    (hk : normalizedEndpointResidualRatio h ≤ 29 / 20) :
    1 / 3 < residualRadiusSum (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) := by
  exact residualRadiusSum_gt_one_third_of_separation
    (h.normalizedResidualConfiguration hres)
    (h.one_le_normalizedEndpointResidualRatio hres) hk
    (h.normalizedResidualConfiguration_location_injective hres)
    (h.normalized_boundary_isResidualSeparationPoint hres)
theorem two_lt_sqrt_two_add_twice_normalizedResidualRadiusSum
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    (hk : normalizedEndpointResidualRatio h ≤ 29 / 20) :
    2 < Real.sqrt 2 +
      2 * residualRadiusSum (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) := by
  exact two_lt_sqrt_two_add_twice_residualRadiusSum_of_separation
    (h.normalizedResidualConfiguration hres)
    (h.one_le_normalizedEndpointResidualRatio hres) hk
    (h.normalizedResidualConfiguration_location_injective hres)
    (h.normalized_boundary_isResidualSeparationPoint hres)
end EndpointNormalizationHypotheses
end
end Erdos1038
end
section
open scoped BigOperators ENNReal Real
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
def normalizedSelectedRoot {f : Polynomial ℝ}
    (h : EndpointNormalizationHypotheses f) :
    Option (NormalizedResidualIndex h) → ℝ
  | none => -1
  | some i => i
def normalizedSelectedComponent {f : Polynomial ℝ}
    (h : EndpointNormalizationHypotheses f)
    (o : Option (NormalizedResidualIndex h)) : Set ℝ :=
  sublevelComponent h.normalizedPolynomial (normalizedSelectedRoot h o)
def normalizedMainComponentWidth {f : Polynomial ℝ}
    (h : EndpointNormalizationHypotheses f) : ℝ :=
  h.normalizedRightBoundary -
    sInf (sublevelComponent h.normalizedPolynomial (-1))
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
lemma normalizedSelectedRoot_mem_roots
    (o : Option (NormalizedResidualIndex h)) :
    normalizedSelectedRoot h o ∈ h.normalizedPolynomial.roots := by
  cases o with
  | none =>
      simpa [normalizedSelectedRoot] using! h.neg_one_mem_normalized_roots
  | some i =>
      exact (mem_endpointResidualRoots.mp
        (Multiset.mem_toFinset.mp i.property)).1
lemma normalizedSelectedRoot_injective :
    Function.Injective (normalizedSelectedRoot h) := by
  intro i j hij
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some j =>
          have hjne : (j : ℝ) ≠ -1 :=
            (mem_endpointResidualRoots.mp
              (Multiset.mem_toFinset.mp j.property)).2
          exact False.elim (hjne (by simpa [normalizedSelectedRoot] using! hij.symm))
  | some i =>
      cases j with
      | none =>
          have hine : (i : ℝ) ≠ -1 :=
            (mem_endpointResidualRoots.mp
              (Multiset.mem_toFinset.mp i.property)).2
          exact False.elim (hine (by simpa [normalizedSelectedRoot] using! hij))
      | some j =>
          congr 1
          apply Subtype.ext
          simpa [normalizedSelectedRoot] using! hij
lemma normalizedSelectedComponents_pairwiseDisjoint :
    Pairwise (fun i j ↦ Disjoint (normalizedSelectedComponent h i)
      (normalizedSelectedComponent h j)) := by
  intro i j hij
  apply Set.disjoint_left.2
  intro x hxi hxj
  apply hij
  apply h.normalizedSelectedRoot_injective
  apply h.normalized_componentAtomized
    (h.normalizedSelectedRoot_mem_roots i)
    (h.normalizedSelectedRoot_mem_roots j)
  exact (connectedComponentIn_eq hxi).trans
    (connectedComponentIn_eq hxj).symm
lemma normalized_mainWindow_subset_component
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    Ioo (-Real.sqrt 2) 0 ⊆ normalizedSelectedComponent h none := by
  have hk := h.one_le_normalizedEndpointResidualRatio hres
  have hwindow := endpointWindow_subset_residualNegativeWithPoles
    (h.normalizedResidualConfiguration hres) hk
  have hinterval : Ioo (-Real.sqrt 2) 0 ⊆
      sublevelSet h.normalizedPolynomial := by
    intro y hy
    have hyshift : y + 1 ∈ Ioo (1 - Real.sqrt 2) 1 := by
      constructor <;> linarith [hy.1, hy.2]
    have hyres := hwindow hyshift
    rw [← h.shifted_sublevelSet_eq_residualNegativeWithPoles hres] at hyres
    simpa using! hyres
  have hsqrt : 1 < Real.sqrt 2 := by
    have hsquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrtnonneg := Real.sqrt_nonneg 2
    nlinarith
  have hminus : (-1 : ℝ) ∈ Ioo (-Real.sqrt 2) 0 := by
    constructor <;> linarith
  change Ioo (-Real.sqrt 2) 0 ⊆
    connectedComponentIn (sublevelSet h.normalizedPolynomial) (-1)
  exact isPreconnected_Ioo.subset_connectedComponentIn hminus hinterval
lemma ofReal_sqrt_two_le_normalized_main_component_volume
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    ENNReal.ofReal (Real.sqrt 2) ≤
      volume (normalizedSelectedComponent h none) := by
  have hmono : volume (Ioo (-Real.sqrt 2) 0) ≤
      volume (normalizedSelectedComponent h none) :=
    measure_mono (h.normalized_mainWindow_subset_component hres)
  rw [Real.volume_Ioo] at hmono
  simpa using! hmono
lemma normalizedMainComponentWidth_pos :
    0 < normalizedMainComponentWidth h := by
  have hmem : (-1 : ℝ) ∈
      sublevelComponent h.normalizedPolynomial (-1) :=
    mem_connectedComponentIn
      (root_mem_sublevelSet h.neg_one_mem_normalized_roots)
  rw [h.normalized_endpoint_component_eq_Ioo] at hmem
  unfold normalizedMainComponentWidth
  linarith [hmem.1, hmem.2]
lemma volume_normalized_main_component_eq_ofReal_width :
    volume (normalizedSelectedComponent h none) =
      ENNReal.ofReal (normalizedMainComponentWidth h) := by
  unfold normalizedSelectedComponent normalizedSelectedRoot
  rw [h.normalized_endpoint_component_eq_Ioo, Real.volume_Ioo]
  rfl
lemma sum_normalizedSelectedComponent_volume_le :
    ∑ o : Option (NormalizedResidualIndex h),
        volume (normalizedSelectedComponent h o) ≤
      sublevelVolume h.normalizedPolynomial := by
  have hmeas : ∀ o : Option (NormalizedResidualIndex h),
      NullMeasurableSet (normalizedSelectedComponent h o) volume := by
    intro o
    exact ((isOpen_sublevelSet h.normalizedPolynomial).connectedComponentIn
      |>.measurableSet).nullMeasurableSet
  have hdisj : Pairwise (fun i j ↦ AEDisjoint volume
      (normalizedSelectedComponent h i) (normalizedSelectedComponent h j)) := by
    intro i j hij
    exact (h.normalizedSelectedComponents_pairwiseDisjoint hij).aedisjoint
  have hsum := tsum_meas_le_meas_iUnion_of_disjoint₀
    volume hmeas hdisj
  rw [tsum_fintype] at hsum
  have hunion : (⋃ o, normalizedSelectedComponent h o) ⊆
      sublevelSet h.normalizedPolynomial := by
    apply iUnion_subset
    intro o
    exact connectedComponentIn_subset _ _
  exact hsum.trans (measure_mono hunion)
theorem ofReal_sqrt_two_add_twice_radiusSum_le_sublevelVolume
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    ENNReal.ofReal (Real.sqrt 2 +
        2 * residualRadiusSum (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h)) ≤
      sublevelVolume f := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hmain := h.ofReal_sqrt_two_le_normalized_main_component_volume hres
  have hresidual : ∀ i : NormalizedResidualIndex h,
      ENNReal.ofReal (2 * residualRadius C k i) ≤
        volume (normalizedSelectedComponent h (some i)) := by
    intro i
    simpa [C, k, normalizedSelectedComponent, normalizedSelectedRoot] using!
      h.ofReal_two_mul_residualRadius_le_normalized_component_volume hres i
  have hsumcomponents := h.sum_normalizedSelectedComponent_volume_le
  rw [Fintype.sum_option] at hsumcomponents
  have hpieces : ENNReal.ofReal (Real.sqrt 2) +
      ∑ i : NormalizedResidualIndex h,
        ENNReal.ofReal (2 * residualRadius C k i) ≤
      sublevelVolume h.normalizedPolynomial := by
    exact (add_le_add hmain (Finset.sum_le_sum fun i _ ↦ hresidual i)).trans
      hsumcomponents
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hradius : ∀ i : NormalizedResidualIndex h,
      0 ≤ 2 * residualRadius C k i :=
    fun i ↦ (mul_pos (by norm_num) (residualRadius_pos C k i)).le
  have hrewrite :
      ENNReal.ofReal (Real.sqrt 2 + 2 * residualRadiusSum C k) =
        ENNReal.ofReal (Real.sqrt 2) +
          ∑ i : NormalizedResidualIndex h,
            ENNReal.ofReal (2 * residualRadius C k i) := by
    have hrsum : 0 ≤ 2 * residualRadiusSum C k := by
      unfold residualRadiusSum
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
        (residualRadius_pos C k i).le)
    rw [ENNReal.ofReal_add hsqrt hrsum]
    congr 1
    rw [residualRadiusSum, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg]
    exact fun i _ ↦ hradius i
  rw [hrewrite]
  exact hpieces.trans_eq h.normalized_sublevelVolume
theorem ofReal_mainWidth_add_twice_radiusSum_le_sublevelVolume
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    ENNReal.ofReal (normalizedMainComponentWidth h +
        2 * residualRadiusSum (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h)) ≤
      sublevelVolume f := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hmain : ENNReal.ofReal (normalizedMainComponentWidth h) =
      volume (normalizedSelectedComponent h none) :=
    h.volume_normalized_main_component_eq_ofReal_width.symm
  have hresidual : ∀ i : NormalizedResidualIndex h,
      ENNReal.ofReal (2 * residualRadius C k i) ≤
        volume (normalizedSelectedComponent h (some i)) := by
    intro i
    simpa [C, k, normalizedSelectedComponent, normalizedSelectedRoot] using!
      h.ofReal_two_mul_residualRadius_le_normalized_component_volume hres i
  have hsumcomponents := h.sum_normalizedSelectedComponent_volume_le
  rw [Fintype.sum_option] at hsumcomponents
  have hpieces : ENNReal.ofReal (normalizedMainComponentWidth h) +
      ∑ i : NormalizedResidualIndex h,
        ENNReal.ofReal (2 * residualRadius C k i) ≤
      sublevelVolume h.normalizedPolynomial := by
    rw [hmain]
    exact (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hresidual i)).trans
      hsumcomponents
  have hwidth : 0 ≤ normalizedMainComponentWidth h :=
    h.normalizedMainComponentWidth_pos.le
  have hradius : ∀ i : NormalizedResidualIndex h,
      0 ≤ 2 * residualRadius C k i :=
    fun i ↦ (mul_pos (by norm_num) (residualRadius_pos C k i)).le
  have hrewrite :
      ENNReal.ofReal (normalizedMainComponentWidth h +
          2 * residualRadiusSum C k) =
        ENNReal.ofReal (normalizedMainComponentWidth h) +
          ∑ i : NormalizedResidualIndex h,
            ENNReal.ofReal (2 * residualRadius C k i) := by
    have hrsum : 0 ≤ 2 * residualRadiusSum C k := by
      unfold residualRadiusSum
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
        (residualRadius_pos C k i).le)
    rw [ENNReal.ofReal_add hwidth hrsum]
    congr 1
    rw [residualRadiusSum, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg]
    exact fun i _ ↦ hradius i
  rw [hrewrite]
  exact hpieces.trans_eq h.normalized_sublevelVolume
theorem ofReal_lt_sublevelVolume_of_lt_mainWidth_add_twice_radiusSum
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {ell : ℝ} (hell0 : 0 ≤ ell)
    (hstrict : ell < normalizedMainComponentWidth h +
      2 * residualRadiusSum (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h)) :
    ENNReal.ofReal ell < sublevelVolume f := by
  have hofReal : ENNReal.ofReal ell <
      ENNReal.ofReal (normalizedMainComponentWidth h +
        2 * residualRadiusSum (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h)) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hell0).2 hstrict
  exact hofReal.trans_le
    (h.ofReal_mainWidth_add_twice_radiusSum_le_sublevelVolume hres)
theorem ofReal_two_lt_sublevelVolume_of_lowK
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    (hk : normalizedEndpointResidualRatio h ≤ 29 / 20) :
    ENNReal.ofReal 2 < sublevelVolume f := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hreal := h.two_lt_sqrt_two_add_twice_normalizedResidualRadiusSum
    hres hk
  have hofReal : ENNReal.ofReal 2 <
      ENNReal.ofReal (Real.sqrt 2 + 2 * residualRadiusSum C k) := by
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2)).2 hreal
  exact hofReal.trans_le
    (h.ofReal_sqrt_two_add_twice_radiusSum_le_sublevelVolume hres)
end EndpointNormalizationHypotheses
end
end Erdos1038
end
section
open scoped BigOperators Real
open Finset Set Polynomial Filter
namespace Erdos1038
noncomputable section
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
lemma normalizedRightBoundary_add_one_residualPotential_eq_zero
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    residualPotential (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h)
        (h.normalizedRightBoundary + 1) = 0 := by
  have hbnot : h.normalizedRightBoundary ∉
      sublevelSet h.normalizedPolynomial := by
    simpa [normalizedRightBoundary] using!
      sublevelComponent_sSup_not_mem h.normalized_admissible
        (root_mem_sublevelSet h.neg_one_mem_normalized_roots)
  have hbnotroot : h.normalizedRightBoundary ∉
      rootSet h.normalizedPolynomial := by
    intro hb
    exact hbnot (rootSet_subset_sublevelSet h.normalizedPolynomial hb)
  have hpotential :=
    h.normalized_residualPotential_eq_log_abs_eval hres hbnotroot
  rw [h.normalizedRightBoundary_abs_eval_eq_one, Real.log_one,
    mul_zero] at hpotential
  exact hpotential
lemma normalized_residualPotential_neg_before_rightBoundary
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {x : ℝ} (hx : x ∈ Ioo 0 (h.normalizedRightBoundary + 1)) :
    residualPotential (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) x < 0 := by
  have hnegOne : (-1 : ℝ) ∈
      sublevelComponent h.normalizedPolynomial (-1) :=
    mem_connectedComponentIn
      (root_mem_sublevelSet h.neg_one_mem_normalized_roots)
  rw [h.normalized_endpoint_component_eq_Ioo] at hnegOne
  have hxComponent : x - 1 ∈
      sublevelComponent h.normalizedPolynomial (-1) := by
    rw [h.normalized_endpoint_component_eq_Ioo]
    constructor <;> linarith [hnegOne.1, hx.1, hx.2]
  have hxSublevel : x - 1 ∈ sublevelSet h.normalizedPolynomial :=
    connectedComponentIn_subset _ _ hxComponent
  have hxRoot : x - 1 ∉ rootSet h.normalizedPolynomial := by
    rw [mem_rootSet_iff]
    intro hroot
    rcases (h.shifted_mem_normalized_roots_iff hres x).mp hroot with
        rfl | ⟨i, hi⟩
    · exact (lt_irrefl 0) hx.1
    · have hibound :=
        (h.normalized_boundary_isResidualSeparationPoint hres).2.1 i
      rw [hi] at hx
      exact (not_lt_of_ge hx.2.le) hibound
  apply (h.normalized_residualPotential_neg_iff_empiricalPotential_neg
    hres x).mpr
  exact (empiricalPotential_neg_iff_sublevel
    h.normalized_admissible hxRoot).mpr hxSublevel
lemma normalizedRightBoundary_add_one_le_residualCriticalPoint
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    (hk : 0 < normalizedEndpointResidualRatio h) :
    h.normalizedRightBoundary + 1 ≤
      residualCriticalPoint (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) hk := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  let yc := residualCriticalPoint C k hk
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  have hsep := h.normalized_boundary_isResidualSeparationPoint hres
  have hscale : residualScale C k ≤ residualPsi C k yc :=
    residualScale_le_psi_critical_of_separation C hk hsep
  have hnonneg : 0 ≤ residualPotential C k yc :=
    (residualPotential_nonneg_iff_scale_le_psi_of_pos
      C hk hyc.1 hyc.2).2 hscale
  have hycbound : h.normalizedRightBoundary + 1 ≤ yc := by
    by_contra hnot
    have hneg := h.normalized_residualPotential_neg_before_rightBoundary
      hres ⟨hyc.1, lt_of_not_ge hnot⟩
    exact (not_lt_of_ge hnonneg) hneg
  simpa only [C, k, yc] using! hycbound
theorem lagrangeInverseValue_residualScale_eq_normalizedRightBoundary_add_one
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    lagrangeInverseValue
        (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h))
        (h.normalizedResidualConfiguration hres).location
        (residualScale (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h)) =
      h.normalizedRightBoundary + 1 := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  let b := h.normalizedRightBoundary + 1
  let W := lagrangeInverseValue (residualLagrangeAlpha C k) C.location
    (residualScale C k)
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one
    (h.one_le_normalizedEndpointResidualRatio hres)
  let yc := residualCriticalPoint C k hk
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  have hsep : IsResidualSeparationPoint C k b :=
    h.normalized_boundary_isResidualSeparationPoint hres
  have hbmin : b < residualMinLocation C := by
    rw [← location_residualMinIndex C]
    exact hsep.2.1 (residualMinIndex C)
  have hbpsi : residualPsi C k b = residualScale C k :=
    (residualPotential_eq_zero_iff_psi_eq_scale_of_pos
      C hk.ne' hsep.1 hbmin).mp
      (h.normalizedRightBoundary_add_one_residualPotential_eq_zero hres)
  have hWpsi : residualPsi C k W = residualScale C k :=
    residualPsi_lagrangeInverseValue_eq_scale_of_separation C hk hsep
  have hWle : W ≤ yc :=
    residual_lagrangeInverseValue_le_critical_of_separation C hk hsep
  have hble : b ≤ yc := by
    simpa only [C, k, b, yc] using!
      h.normalizedRightBoundary_add_one_le_residualCriticalPoint hres hk
  have hW0 : 0 ≤ W := by
    unfold W lagrangeInverseValue
    exact tsum_nonneg fun n ↦ mul_nonneg
      (coeff_lagrangeInversePowerSeries_nonneg _ _
        (residualLagrangeAlpha_pos C hk)
        (residual_locations_mem_positiveCoordinates C) n)
      (pow_nonneg (residualScale_pos C k).le n)
  apply (residualPsi_strictMonoOn_left C k hk).injOn
    ⟨hW0, hWle⟩ ⟨hsep.1.le, hble⟩
  rw [hWpsi, hbpsi]
lemma normalizedLeftBoundary_add_one_residualPotential_eq_zero
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    residualPotential (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h)
        (sInf (sublevelComponent h.normalizedPolynomial (-1)) + 1) = 0 := by
  let a := sInf (sublevelComponent h.normalizedPolynomial (-1))
  have hanot : a ∉ sublevelSet h.normalizedPolynomial := by
    simpa only [a] using!
      sublevelComponent_sInf_not_mem h.normalized_admissible
        (root_mem_sublevelSet h.neg_one_mem_normalized_roots)
  have hanotroot : a ∉ rootSet h.normalizedPolynomial := by
    intro ha
    exact hanot (rootSet_subset_sublevelSet h.normalizedPolynomial ha)
  have haeval : |h.normalizedPolynomial.eval a| = 1 := by
    have hend := sublevelComponent_endpoints_frontier
      h.normalized_admissible
      (root_mem_sublevelSet h.neg_one_mem_normalized_roots)
    exact frontier_sublevelSet_abs_eval_eq_one h.normalizedPolynomial hend.1
  have hpotential :=
    h.normalized_residualPotential_eq_log_abs_eval hres hanotroot
  rw [haeval, Real.log_one, mul_zero] at hpotential
  simpa only [a] using! hpotential
lemma normalizedLeftBoundary_add_one_lt_zero :
    sInf (sublevelComponent h.normalizedPolynomial (-1)) + 1 < 0 := by
  have hmem : (-1 : ℝ) ∈
      sublevelComponent h.normalizedPolynomial (-1) :=
    mem_connectedComponentIn
      (root_mem_sublevelSet h.neg_one_mem_normalized_roots)
  rw [h.normalized_endpoint_component_eq_Ioo] at hmem
  linarith [hmem.1]
lemma residualPsi_normalizedLeftBoundary_add_one_eq_neg_scale
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    residualPsi (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h)
        (sInf (sublevelComponent h.normalizedPolynomial (-1)) + 1) =
      -residualScale (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  let a := sInf (sublevelComponent h.normalizedPolynomial (-1)) + 1
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one
    (h.one_le_normalizedEndpointResidualRatio hres)
  have ha0 : a < 0 := by
    simpa only [a] using! h.normalizedLeftBoundary_add_one_lt_zero
  have hamin : a < residualMinLocation C :=
    ha0.trans (residualMinLocation_pos C)
  have habs : |residualPsi C k a| = residualScale C k :=
    (residualPotential_eq_zero_iff_abs_psi_eq_scale C hk.ne'
      ha0.ne hamin).mp (by
        simpa only [C, k, a] using!
          h.normalizedLeftBoundary_add_one_residualPotential_eq_zero hres)
  have hpsiNeg : residualPsi C k a < 0 := by
    rw [residualPsi]
    exact mul_neg_of_neg_of_pos ha0 (Real.exp_pos _)
  rw [abs_of_neg hpsiNeg] at habs
  have hpsi : residualPsi C k a = -residualScale C k := by
    linarith [habs]
  simpa only [C, k, a] using! hpsi
theorem lagrangeInverseValue_neg_residualScale_eq_normalizedLeftBoundary_add_one
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    lagrangeInverseValue
        (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h))
        (h.normalizedResidualConfiguration hres).location
        (-residualScale (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h)) =
      sInf (sublevelComponent h.normalizedPolynomial (-1)) + 1 := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  let a := sInf (sublevelComponent h.normalizedPolynomial (-1)) + 1
  let W := lagrangeInverseValue (residualLagrangeAlpha C k) C.location
    (-residualScale C k)
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one
    (h.one_le_normalizedEndpointResidualRatio hres)
  have hsep : IsResidualSeparationPoint C k
      (h.normalizedRightBoundary + 1) :=
    h.normalized_boundary_isResidualSeparationPoint hres
  have hW0 : W < 0 :=
    residual_lagrangeInverseValue_neg_lt_zero_of_separation C hk hsep
  have ha0 : a < 0 := by
    simpa only [a] using! h.normalizedLeftBoundary_add_one_lt_zero
  have hWpsi : residualPsi C k W = -residualScale C k :=
    residualPsi_lagrangeInverseValue_neg_eq_neg_scale_of_separation
      C hk hsep
  have hapsi : residualPsi C k a = -residualScale C k := by
    simpa only [C, k, a] using!
      h.residualPsi_normalizedLeftBoundary_add_one_eq_neg_scale hres
  apply (residualPsi_strictMonoOn_nonpos C hk).injOn hW0.le ha0.le
  rw [hWpsi, hapsi]
theorem normalizedMainComponentWidth_eq_inverseWidthSeries
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    normalizedMainComponentWidth h =
      inverseWidthSeries
        (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h))
        (h.normalizedResidualConfiguration hres).location := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one
    (h.one_le_normalizedEndpointResidualRatio hres)
  have hsep : IsResidualSeparationPoint C k
      (h.normalizedRightBoundary + 1) :=
    h.normalized_boundary_isResidualSeparationPoint hres
  rw [inverseWidthSeries_residual_eq_inverseValue_sub_neg C hk hsep]
  rw [show lagrangeInverseValue (residualLagrangeAlpha C k) C.location
      (residualScale C k) = h.normalizedRightBoundary + 1 by
        simpa only [C, k] using!
          h.lagrangeInverseValue_residualScale_eq_normalizedRightBoundary_add_one
            hres]
  rw [show lagrangeInverseValue (residualLagrangeAlpha C k) C.location
      (-residualScale C k) =
        sInf (sublevelComponent h.normalizedPolynomial (-1)) + 1 by
        simpa only [C, k] using!
          h.lagrangeInverseValue_neg_residualScale_eq_normalizedLeftBoundary_add_one
            hres]
  unfold normalizedMainComponentWidth
  ring
theorem summable_normalized_scaledLagrangeCoefficient
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0) :
    Summable (fun n ↦ scaledLagrangeCoefficient
      (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h)) n
      (h.normalizedResidualConfiguration hres).location) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one
    (h.one_le_normalizedEndpointResidualRatio hres)
  exact summable_residual_scaledLagrangeCoefficient_of_separation C hk
    (h.normalized_boundary_isResidualSeparationPoint hres)
theorem inverseWidthSeries_add_directional_le_normalizedMainComponentWidth
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {reference : NormalizedResidualIndex h → ℝ}
    (href : reference ∈ positiveCoordinates (NormalizedResidualIndex h))
    (hsumReference : Summable (fun n ↦ scaledLagrangeCoefficient
      (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h)) n reference))
    (hsumDirectional : Summable (fun j ↦
      scaledLagrangeCoefficientDirectional
        (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h)) (2 * j + 1) reference
        (h.normalizedResidualConfiguration hres).location)) :
    inverseWidthSeries
        (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h)) reference +
      inverseWidthSeriesDirectional
        (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h)) reference
        (h.normalizedResidualConfiguration hres).location ≤
      normalizedMainComponentWidth h := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one
    (h.one_le_normalizedEndpointResidualRatio hres)
  have hsep : IsResidualSeparationPoint C k
      (h.normalizedRightBoundary + 1) :=
    h.normalized_boundary_isResidualSeparationPoint hres
  rw [h.normalizedMainComponentWidth_eq_inverseWidthSeries hres]
  exact inverseWidthSeries_supporting_of_summable
    (residualLagrangeAlpha C k) (residualLagrangeAlpha_pos C hk)
    href (residual_locations_mem_positiveCoordinates C)
    hsumReference
    (summable_residual_scaledLagrangeCoefficient_of_separation C hk hsep)
    hsumDirectional
end EndpointNormalizationHypotheses
end
end Erdos1038
end
section
open scoped BigOperators Real
open Finset Set Polynomial
namespace Erdos1038
noncomputable section
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
theorem normalized_platformResidualSupportingBound_of_inverseSeries
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus M0 : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    {reference : NormalizedResidualIndex h → ℝ}
    (href : reference ∈ positiveCoordinates (NormalizedResidualIndex h))
    (hsumReference : Summable (fun n ↦ scaledLagrangeCoefficient
      (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h)) n reference))
    (hsumDirectional : Summable (fun j ↦
      scaledLagrangeCoefficientDirectional
        (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h)) (2 * j + 1) reference
        (h.normalizedResidualConfiguration hres).location))
    (hM0 : M0 = inverseWidthSeries
      (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h)) reference)
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i =
        inverseWidthSeriesDirectional
          (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h)) reference
          (h.normalizedResidualConfiguration hres).location) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 (normalizedMainComponentWidth h) := by
  unfold PlatformResidualSupportingBound
  rw [hM0, hblocks]
  exact h.inverseWidthSeries_add_directional_le_normalizedMainComponentWidth
    hres href hsumReference hsumDirectional
theorem normalized_platformResidualSupportingBound_iff_inverseWidthSeries
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus M0 : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA) :
    PlatformResidualSupportingBound
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
        M0 (normalizedMainComponentWidth h) ↔
      M0 + ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        inverseWidthSeries
          (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h))
          (h.normalizedResidualConfiguration hres).location := by
  unfold PlatformResidualSupportingBound
  rw [h.normalizedMainComponentWidth_eq_inverseWidthSeries hres]
end EndpointNormalizationHypotheses
end
end Erdos1038
end
section
open scoped BigOperators Real
open Finset Set Polynomial Filter Topology
namespace Erdos1038
noncomputable section
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
theorem normalized_platformResidualSupportingBound_of_inverseSeries_le
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus M0 : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    {reference : NormalizedResidualIndex h → ℝ}
    (href : reference ∈ positiveCoordinates (NormalizedResidualIndex h))
    (hsumReference : Summable (fun n ↦ scaledLagrangeCoefficient
      (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h)) n reference))
    (hsumDirectional : Summable (fun j ↦
      scaledLagrangeCoefficientDirectional
        (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h)) (2 * j + 1) reference
        (h.normalizedResidualConfiguration hres).location))
    (hM0 : M0 ≤ inverseWidthSeries
      (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h)) reference)
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        inverseWidthSeriesDirectional
          (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h)) reference
          (h.normalizedResidualConfiguration hres).location) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 (normalizedMainComponentWidth h) := by
  unfold PlatformResidualSupportingBound
  have hinverse :=
    h.inverseWidthSeries_add_directional_le_normalizedMainComponentWidth
      hres href hsumReference hsumDirectional
  linarith
theorem platformResidualSupportingBound_of_refinement_tendsto
    {iota : Type*} [Fintype iota] [LinearOrder iota]
    (C : ResidualConfiguration iota)
    {k platformA xMinus xPlus sigmaMinus sigmaPlus M0 targetWidth D : ℝ}
    (hk : 1 ≤ k) (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold k ≤ platformA)
    {base directional : ℕ → ℝ}
    (hbase : Tendsto base atTop (𝓝 M0))
    (hdirectional : Tendsto directional atTop (𝓝 D))
    (hfinite : ∀ n, base n + directional n ≤ targetWidth)
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm C k platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound C k platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 targetWidth := by
  have hlimit : M0 + D ≤ targetWidth :=
    le_of_tendsto' (hbase.add hdirectional) hfinite
  unfold PlatformResidualSupportingBound
  linarith
theorem platformResidualSupportingBound_of_inverseSeries_refinements
    {iota : Type*} [Fintype iota] [LinearOrder iota]
    (C : ResidualConfiguration iota)
    {k platformA xMinus xPlus sigmaMinus sigmaPlus M0 targetWidth D : ℝ}
    (hk : 1 ≤ k) (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold k ≤ platformA)
    (index : ℕ → Type*) [∀ n, Fintype (index n)]
    (alpha reference target : ∀ n, index n → ℝ)
    (halpha : ∀ n i, 0 < alpha n i)
    (href : ∀ n, reference n ∈ positiveCoordinates (index n))
    (htarget : ∀ n, target n ∈ positiveCoordinates (index n))
    (hsumReference : ∀ n, Summable (fun degree ↦
      scaledLagrangeCoefficient (alpha n) degree (reference n)))
    (hsumTarget : ∀ n, Summable (fun degree ↦
      scaledLagrangeCoefficient (alpha n) degree (target n)))
    (hsumDirectional : ∀ n, Summable (fun j ↦
      scaledLagrangeCoefficientDirectional (alpha n) (2 * j + 1)
        (reference n) (target n)))
    (hTargetWidth : ∀ n,
      inverseWidthSeries (alpha n) (target n) = targetWidth)
    (hbase : Tendsto
      (fun n ↦ inverseWidthSeries (alpha n) (reference n))
      atTop (𝓝 M0))
    (hdirectional : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (alpha n) (reference n) (target n))
      atTop (𝓝 D))
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm C k platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound C k platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 targetWidth := by
  apply platformResidualSupportingBound_of_refinement_tendsto C
    hk ha ha2 hthreshold hbase hdirectional
  · intro n
    rw [← hTargetWidth n]
    exact inverseWidthSeries_supporting_of_summable
      (alpha n) (halpha n) (href n) (htarget n)
      (hsumReference n) (hsumTarget n) (hsumDirectional n)
  · exact hblocks
theorem platformResidualSupportingBound_of_product_refinements
    {iota : Type*} [Fintype iota] [LinearOrder iota]
    (C : ResidualConfiguration iota)
    {k platformA xMinus xPlus sigmaMinus sigmaPlus M0 D : ℝ}
    (hk : 1 ≤ k) (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold k ≤ platformA)
    (reference : ∀ n, iota × Fin (n + 1) → ℝ)
    (href : ∀ n,
      reference n ∈ positiveCoordinates (iota × Fin (n + 1)))
    (hsumReference : ∀ n, Summable (fun degree ↦
      scaledLagrangeCoefficient
        (refinedLagrangeWeight (n + 1) (residualLagrangeAlpha C k))
        degree (reference n)))
    (hsumTarget : Summable (fun degree ↦ scaledLagrangeCoefficient
      (residualLagrangeAlpha C k) degree C.location))
    (hsumDirectional : ∀ n, Summable (fun j ↦
      scaledLagrangeCoefficientDirectional
        (refinedLagrangeWeight (n + 1) (residualLagrangeAlpha C k))
        (2 * j + 1) (reference n)
        (refinedCoordinates (n + 1) C.location)))
    (hbase : Tendsto
      (fun n ↦ inverseWidthSeries
        (refinedLagrangeWeight (n + 1) (residualLagrangeAlpha C k))
        (reference n)) atTop (𝓝 M0))
    (hdirectional : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (refinedLagrangeWeight (n + 1) (residualLagrangeAlpha C k))
        (reference n) (refinedCoordinates (n + 1) C.location))
      atTop (𝓝 D))
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm C k platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound C k platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold M0
      (inverseWidthSeries (residualLagrangeAlpha C k) C.location) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  apply platformResidualSupportingBound_of_inverseSeries_refinements C
    hk ha ha2 hthreshold
    (fun n ↦ iota × Fin (n + 1))
    (fun n ↦ refinedLagrangeWeight (n + 1)
      (residualLagrangeAlpha C k))
    reference
    (fun n ↦ refinedCoordinates (n + 1) C.location)
    (fun n p ↦ refinedLagrangeWeight_pos (Nat.succ_pos n)
      (residualLagrangeAlpha_pos C hk0) p)
    href
    (fun n ↦ refinedCoordinates_mem_positiveCoordinates
      (residual_locations_mem_positiveCoordinates C))
    hsumReference
    (fun n ↦
      (summable_scaledLagrangeCoefficient_refined_iff
        (Nat.succ_pos n) (residualLagrangeAlpha C k) C.location
        (residual_locations_mem_positiveCoordinates C)).2 hsumTarget)
    hsumDirectional
  · intro n
    exact inverseWidthSeries_refined (Nat.succ_pos n)
      (residualLagrangeAlpha C k) C.location
      (residual_locations_mem_positiveCoordinates C)
  · exact hbase
  · exact hdirectional
  · exact hblocks
theorem normalized_platformResidualSupportingBound_of_productRefinements
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus M0 D : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (reference : ∀ n,
      NormalizedResidualIndex h × Fin (n + 1) → ℝ)
    (href : ∀ n, reference n ∈ positiveCoordinates
      (NormalizedResidualIndex h × Fin (n + 1)))
    (hsumReference : ∀ n, Summable (fun degree ↦
      scaledLagrangeCoefficient
        (refinedLagrangeWeight (n + 1)
          (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h))) degree (reference n)))
    (hsumDirectional : ∀ n, Summable (fun j ↦
      scaledLagrangeCoefficientDirectional
        (refinedLagrangeWeight (n + 1)
          (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h))) (2 * j + 1)
        (reference n)
        (refinedCoordinates (n + 1)
          (h.normalizedResidualConfiguration hres).location)))
    (hbase : Tendsto
      (fun n ↦ inverseWidthSeries
        (refinedLagrangeWeight (n + 1)
          (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h))) (reference n))
      atTop (𝓝 M0))
    (hdirectional : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (refinedLagrangeWeight (n + 1)
          (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h)))
        (reference n)
        (refinedCoordinates (n + 1)
          (h.normalizedResidualConfiguration hres).location))
      atTop (𝓝 D))
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 (normalizedMainComponentWidth h) := by
  rw [h.normalizedMainComponentWidth_eq_inverseWidthSeries hres]
  exact platformResidualSupportingBound_of_product_refinements
    (h.normalizedResidualConfiguration hres) hk ha ha2 hthreshold
    reference href hsumReference
    (h.summable_normalized_scaledLagrangeCoefficient hres)
    hsumDirectional hbase hdirectional hblocks
end EndpointNormalizationHypotheses
end
end Erdos1038
end
section
open scoped BigOperators Real
open Finset Set Polynomial Filter Topology
namespace Erdos1038
noncomputable section
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
theorem normalized_platformResidualSupportingBound_of_canonicalRefinement
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus M0 D : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hsumReference : ∀ n, Summable (fun degree ↦
      scaledLagrangeCoefficient
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        degree
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)))
    (hsumDirectional : ∀ n, Summable (fun j ↦
      scaledLagrangeCoefficientDirectional
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (2 * j + 1)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget
          (h.normalizedResidualConfiguration hres) n)))
    (hbase : Tendsto
      (fun n ↦ inverseWidthSeries
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n))
      atTop (𝓝 M0))
    (hdirectional : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget
          (h.normalizedResidualConfiguration hres) n))
      atTop (𝓝 D))
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 (normalizedMainComponentWidth h) := by
  apply h.normalized_platformResidualSupportingBound_of_productRefinements
    hres hk ha ha2 hthreshold
    (platformResidualRefinementReference
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      hk ha ha2 hthreshold)
  · exact fun n ↦
      platformResidualRefinementReference_mem_positiveCoordinates
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold n
  · simpa only [platformResidualRefinementAlpha] using! hsumReference
  · simpa only [platformResidualRefinementAlpha,
      platformResidualRefinementTarget] using! hsumDirectional
  · simpa only [platformResidualRefinementAlpha] using! hbase
  · simpa only [platformResidualRefinementAlpha,
      platformResidualRefinementTarget] using! hdirectional
  · exact hblocks
theorem normalized_platformResidualSupportingBound_of_canonicalCrossingRefinement
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus D : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hsumReference : ∀ n, Summable (fun degree ↦
      scaledLagrangeCoefficient
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        degree
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)))
    (hsumDirectional : ∀ n, Summable (fun j ↦
      scaledLagrangeCoefficientDirectional
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (2 * j + 1)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget
          (h.normalizedResidualConfiguration hres) n)))
    (hbase : Tendsto
      (fun n ↦ inverseWidthSeries
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n))
      atTop (𝓝 (xPlus - xMinus)))
    (hdirectional : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget
          (h.normalizedResidualConfiguration hres) n))
      atTop (𝓝 D))
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) (normalizedMainComponentWidth h) := by
  exact h.normalized_platformResidualSupportingBound_of_canonicalRefinement
    hres hk ha ha2 hthreshold hsumReference hsumDirectional
    hbase hdirectional hblocks
end EndpointNormalizationHypotheses
end
end Erdos1038
end
