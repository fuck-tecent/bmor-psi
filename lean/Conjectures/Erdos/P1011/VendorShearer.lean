import Mathlib

namespace ProofMesh.Node_p1011_pm_high_rich_walk_slack_20261209_v1
section ProofMeshHelpers
/-
P1011 theorem proof submission.
Source adaptations: Anders Martinsson and Raphael Steiner; Google DeepMind contributors;
Juan Pablo Traverso Gianini. Copyright 2026 respective authors. Apache License 2.0 and CC BY 4.0.
Full source provenance, notices and complete license texts accompany P1011-proof.lean.
-/

section PM1011VendorShearer

open scoped BigOperators

namespace ProbabilityTheory
section
variable {X : Type*}

def IsProbDist [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

lemma isProbDist_def [Fintype X] (p : X → ℝ) :
    IsProbDist p = ((∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) :=
  rfl

@[local simp]
lemma isProbDist_iff [Fintype X] {p : X → ℝ} :
    IsProbDist p ↔ (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 :=
  Iff.rfl

lemma IsProbDist.nonneg [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (x : X) :
    0 ≤ p x :=
  hp.1 x

lemma IsProbDist.sum_eq_one [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    ∑ x, p x = 1 :=
  hp.2

lemma IsProbDist.le_one [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (x : X) :
    p x ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.single_le_sum (fun y _ ↦ hp.nonneg y) (Finset.mem_univ x)

lemma isProbDist_pi_single [Fintype X] [DecidableEq X] (x₀ : X) :
    IsProbDist (Pi.single x₀ (1 : ℝ)) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ ?_, by simp⟩
  rcases eq_or_ne x x₀ with rfl | hne
  · simp
  · simp [hne]
end
end ProbabilityTheory

namespace PM1011ShearerGraph
section
variable {V : Type*}
variable [Fintype V]

noncomputable def indepSets (G : SimpleGraph V) : Finset (Finset V) :=
  (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V)}).toFinset

theorem indepSets_def (G : SimpleGraph V) :
    (PM1011ShearerGraph.indepSets G) = (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V)}).toFinset :=
  rfl

@[local simp]
theorem mem_indepSets_iff {G : SimpleGraph V} {S : Finset V} :
    S ∈ (PM1011ShearerGraph.indepSets G) ↔ G.IsIndepSet (S : Set V) := by
  simp [indepSets]

theorem empty_mem_indepSets (G : SimpleGraph V) : ∅ ∈ (PM1011ShearerGraph.indepSets G) := by
  simp [SimpleGraph.IsIndepSet]

theorem singleton_mem_indepSets (G : SimpleGraph V) (v : V) : {v} ∈ (PM1011ShearerGraph.indepSets G) := by
  simp [SimpleGraph.IsIndepSet]
end
end PM1011ShearerGraph

namespace PM1011ShearerGraph
section
variable {V W : Type*}

def closedNeighborSet (G : SimpleGraph V) (v : V) : Set V := insert v (G.neighborSet v)

lemma closedNeighborSet_def (G : SimpleGraph V) (v : V) :
    (PM1011ShearerGraph.closedNeighborSet G v) = insert v (G.neighborSet v) := rfl

@[local simp]
lemma mem_closedNeighborSet (G : SimpleGraph V) (v w : V) :
    w ∈ (PM1011ShearerGraph.closedNeighborSet G v) ↔ w = v ∨ G.Adj v w := Iff.rfl

lemma self_mem_closedNeighborSet (G : SimpleGraph V) (v : V) : v ∈ (PM1011ShearerGraph.closedNeighborSet G v) := by simp
end
end PM1011ShearerGraph

namespace PM1011ShearerGraph
section
variable {V : Type*}

def deleteClosedNeighborhood (G : SimpleGraph V) (u : V) :
    SimpleGraph {v : V // v ∉ (PM1011ShearerGraph.closedNeighborSet G u)} :=
  G.induce ((PM1011ShearerGraph.closedNeighborSet G u))ᶜ

lemma deleteClosedNeighborhood_def (G : SimpleGraph V) (u : V) :
    (PM1011ShearerGraph.deleteClosedNeighborhood G u) = G.induce ((PM1011ShearerGraph.closedNeighborSet G u))ᶜ := rfl

@[local simp]
lemma deleteClosedNeighborhood_adj (G : SimpleGraph V) (u : V)
    (x y : {v : V // v ∉ (PM1011ShearerGraph.closedNeighborSet G u)}) :
    ((PM1011ShearerGraph.deleteClosedNeighborhood G u)).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

def instDecidableRelDeleteClosedNeighborhoodAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : DecidableRel ((PM1011ShearerGraph.deleteClosedNeighborhood G u)).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.1 y.1))
end
end PM1011ShearerGraph
local instance {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    DecidableRel ((PM1011ShearerGraph.deleteClosedNeighborhood G u)).Adj :=
  PM1011ShearerGraph.instDecidableRelDeleteClosedNeighborhoodAdj G u

namespace PM1011ShearerGraph
section
variable {V : Type*}

noncomputable def indepVertexProb [Fintype V] (G : SimpleGraph V) (p : (PM1011ShearerGraph.indepSets G) → ℝ)
    (v : V) : ℝ := by
  classical
  exact ∑ I : (PM1011ShearerGraph.indepSets G), if v ∈ I.1 then p I else 0

theorem indepVertexProb_def [Fintype V] (G : SimpleGraph V) (p : (PM1011ShearerGraph.indepSets G) → ℝ) (v : V)
    [∀ I : (PM1011ShearerGraph.indepSets G), Decidable (v ∈ I.1)] :
    (PM1011ShearerGraph.indepVertexProb G) p v = ∑ I : (PM1011ShearerGraph.indepSets G), if v ∈ I.1 then p I else 0 := by
  dsimp [indepVertexProb]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

@[local simp]
theorem indepVertexProb_zero [Fintype V] (G : SimpleGraph V) (v : V) :
    (PM1011ShearerGraph.indepVertexProb G) 0 v = 0 := by
  classical simp [indepVertexProb_def]

theorem indepVertexProb_nonneg [Fintype V] {G : SimpleGraph V} {p : (PM1011ShearerGraph.indepSets G) → ℝ}
    (hp : ∀ I : (PM1011ShearerGraph.indepSets G), 0 ≤ p I) (v : V) : 0 ≤ (PM1011ShearerGraph.indepVertexProb G) p v := by
  classical
  rw [indepVertexProb_def]
  exact Finset.sum_nonneg fun I _ ↦ by split_ifs; exacts [hp I, le_rfl]

end
end PM1011ShearerGraph

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2501_00567

noncomputable def shearerFunc (x : ℝ) : ℝ :=
  if x ≤ 0 then 1
  else if x = 1 then 1 / 2
  else ((1 - x) + x * Real.log x) / (x - 1) ^ 2

theorem shearerFunc_def (x : ℝ) :
    shearerFunc x =
      if x ≤ 0 then 1
      else if x = 1 then 1 / 2
      else ((1 - x) + x * Real.log x) / (x - 1) ^ 2 :=
  rfl

@[local simp]
theorem shearerFunc_zero : shearerFunc 0 = 1 := by
  simp [shearerFunc_def]

theorem shearerFunc_of_nonpos {x : ℝ} (hx : x ≤ 0) : shearerFunc x = 1 := by
  simp [shearerFunc_def, hx]

@[local simp]
theorem shearerFunc_one : shearerFunc 1 = 1 / 2 := by
  simp [shearerFunc_def]

theorem shearerFunc_of_pos_of_ne_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    shearerFunc x = ((1 - x) + x * Real.log x) / (x - 1) ^ 2 := by
  have hnotle : ¬ x ≤ 0 := not_le.mpr hx
  simp [shearerFunc_def, hnotle, hx1]

lemma shearerDenom_pos_of_pos {x s : ℝ} (hx : 0 < x) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < s + (1 - s) * x := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simpa using hx
  · have h1s : 0 ≤ (1 - s) * x := mul_nonneg (sub_nonneg.mpr hs.2) hx.le
    linarith

lemma shearerDenom_pos_of_nonneg {x s : ℝ} (hx : 0 ≤ x) (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 < s + (1 - s) * x := by
  have h1s : 0 ≤ (1 - s) * x := mul_nonneg (sub_nonneg.mpr hs.2) hx
  linarith [hs.1]

lemma continuousOn_shearerIntegrand {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun s : ℝ ↦ s / (s + (1 - s) * x)) (Icc 0 1) := by
  refine continuousOn_id.div ?_ (fun s hs ↦ (shearerDenom_pos_of_pos hx hs).ne')
  have hden : Continuous (fun s : ℝ ↦ s + (1 - s) * x) :=
    continuous_id.add ((continuous_const.sub continuous_id).mul continuous_const)
  exact hden.continuousOn

lemma intervalIntegrable_shearerIntegrand {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun s : ℝ ↦ s / (s + (1 - s) * x)) volume 0 1 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · refine (intervalIntegrable_const (c := (1 : ℝ))).congr ?_
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    simp [hs.1.ne']
  · exact (continuousOn_shearerIntegrand hx_pos).intervalIntegrable_of_Icc zero_le_one

theorem shearerFunc_eq_integral {x : ℝ} (hx : 0 ≤ x) :
    shearerFunc x = ∫ s in (0 : ℝ)..1, s / (s + (1 - s) * x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [shearerFunc_zero]
    have hcongr : ∫ s in (0 : ℝ)..1, s / (s + (1 - s) * 0) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
      rw [uIoc_of_le zero_le_one] at hs
      simp [hs.1.ne']
    rw [hcongr]
    simp
  · by_cases hx1 : x = 1
    · subst hx1
      rw [shearerFunc_one]
      have hcongr : ∫ s in (0 : ℝ)..1, s / (s + (1 - s) * 1) = ∫ s in (0 : ℝ)..1, s := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring
      rw [hcongr]
      have hderiv_id : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
        intro s _
        exact ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_id
        continuousOn_id.intervalIntegrable]
      norm_num
    · rw [shearerFunc_of_pos_of_ne_one hx_pos hx1]
      let F : ℝ → ℝ := fun s ↦
        ((s + (1 - s) * x) - x * Real.log (s + (1 - s) * x)) / (1 - x) ^ 2
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt F (s / (s + (1 - s) * x)) s := by
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        have hu_pos : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx_pos hs
        have hu_deriv : HasDerivAt (fun t : ℝ ↦ t + (1 - t) * x) (1 - x) s :=
          ((hasDerivAt_id s).add
            (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const x)).congr_deriv
            (by ring)
        have hlog_deriv :
            HasDerivAt (fun t : ℝ ↦ Real.log (t + (1 - t) * x))
              ((1 - x) / (s + (1 - s) * x)) s :=
          hu_deriv.log hu_pos.ne'
        have hnum_deriv :
            HasDerivAt (fun t : ℝ ↦ (t + (1 - t) * x) - x * Real.log (t + (1 - t) * x))
              ((1 - x) - x * ((1 - x) / (s + (1 - s) * x))) s :=
          hu_deriv.sub (hlog_deriv.const_mul x)
        have hF_deriv := hnum_deriv.div_const ((1 - x) ^ 2)
        refine hF_deriv.congr_deriv ?_
        have hu_ne : s + (1 - s) * x ≠ 0 := hu_pos.ne'
        rw [div_eq_div_iff (pow_ne_zero 2 h1x) hu_ne]
        calc
          ((1 - x) - x * ((1 - x) / (s + (1 - s) * x))) * (s + (1 - s) * x)
            = (1 - x) * (s + (1 - s) * x) -
                x * (((1 - x) / (s + (1 - s) * x)) * (s + (1 - s) * x)) := by ring
          _ = (1 - x) * (s + (1 - s) * x) - x * (1 - x) := by rw [div_mul_cancel₀ _ hu_ne]
          _ = s * (1 - x) ^ 2 := by ring
      have hint := intervalIntegrable_shearerIntegrand hx
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [F, sub_zero, one_mul, zero_add, sub_self, zero_mul, add_zero, Real.log_one,
        mul_zero]
      ring

theorem shearerFunc_pos (x : ℝ) : 0 < shearerFunc x := by
  by_cases hx : x ≤ 0
  · rw [shearerFunc_of_nonpos hx]
    exact zero_lt_one
  · push Not at hx
    rw [shearerFunc_eq_integral hx.le]
    refine intervalIntegral.integral_pos zero_lt_one (continuousOn_shearerIntegrand hx) ?_ ?_
    · intro s hs
      exact div_nonneg hs.1.le (shearerDenom_pos_of_pos hx ⟨hs.1.le, hs.2⟩).le
    · refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
      norm_num

theorem shearerFunc_nonneg (x : ℝ) : 0 ≤ shearerFunc x :=
  (shearerFunc_pos x).le

theorem shearerFunc_le_one (x : ℝ) : shearerFunc x ≤ 1 := by
  by_cases hx : x ≤ 0
  · rw [shearerFunc_of_nonpos hx]
  · push Not at hx
    calc
      shearerFunc x = ∫ s in (0 : ℝ)..1, s / (s + (1 - s) * x) :=
        shearerFunc_eq_integral hx.le
      _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_shearerIntegrand hx.le) intervalIntegrable_const fun s hs ↦ ?_
        have hden : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx hs
        rw [div_le_one hden]
        have h1s : 0 ≤ (1 - s) * x := mul_nonneg (sub_nonneg.mpr hs.2) hx.le
        linarith
      _ = 1 := by simp

theorem shearerFunc_mem_Ioc (x : ℝ) : shearerFunc x ∈ Set.Ioc 0 1 :=
  ⟨shearerFunc_pos x, shearerFunc_le_one x⟩

theorem continuousOn_shearerFunc : ContinuousOn shearerFunc (Set.Ici 0) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hdom : ContinuousOn (fun x : ℝ ↦ ∫ s, s / (s + (1 - s) * x) ∂μ) (Ici 0) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro x hx
      have hint := intervalIntegrable_shearerIntegrand hx
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
      exact hint.aestronglyMeasurable
    · intro x hx
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
      have hden : 0 < s + (1 - s) * x := shearerDenom_pos_of_nonneg hx hs
      have hnonneg : 0 ≤ s / (s + (1 - s) * x) := div_nonneg hs.1.le hden.le
      rw [Real.norm_of_nonneg hnonneg, div_le_one hden]
      have h1s : 0 ≤ (1 - s) * x := mul_nonneg (sub_nonneg.mpr hs.2) hx
      linarith
    · exact integrableOn_const (hs := by simp)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
      refine continuousOn_const.div ?_ (fun x hx ↦ (shearerDenom_pos_of_nonneg hx hs).ne')
      have hden : Continuous (fun x : ℝ ↦ s + (1 - s) * x) :=
        continuous_const.add (continuous_const.mul continuous_id)
      exact hden.continuousOn
  refine hdom.congr fun x hx ↦ ?_
  rw [shearerFunc_eq_integral hx, intervalIntegral.integral_of_le zero_le_one]

theorem continuous_shearerFunc : Continuous shearerFunc := by
  have heq : shearerFunc = fun x : ℝ ↦ shearerFunc (max x 0) := by
    ext x
    by_cases hx : x ≤ 0
    · rw [max_eq_right hx, shearerFunc_of_nonpos hx, shearerFunc_zero]
    · push Not at hx
      rw [max_eq_left hx.le]
  rw [heq]
  exact continuousOn_shearerFunc.comp_continuous (continuous_id.max continuous_const)
    fun x ↦ le_max_right x 0

theorem eq_shearerFunc_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    (hval : ∀ x ∈ Set.Ici (0 : ℝ) \ ({0, 1} : Set ℝ),
      g x = ((1 - x) + x * Real.log x) / (x - 1) ^ 2)
    {x : ℝ} (hx : 0 ≤ x) : g x = shearerFunc x := by
  have heq_on : ∀ y ∈ Set.Ici (0 : ℝ) \ ({0, 1} : Set ℝ), g y = shearerFunc y := by
    intro y hy
    have hy0 : y ≠ 0 := fun h ↦ hy.2 (by simp [h])
    have hy1 : y ≠ 1 := fun h ↦ hy.2 (by simp [h])
    have hy_pos : 0 < y := lt_of_le_of_ne hy.1 hy0.symm
    rw [hval y hy, shearerFunc_of_pos_of_ne_one hy_pos hy1]
  by_cases hx0 : x = 0
  · subst hx0
    let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have hu_mem : ∀ n, u n ∈ Set.Ici (0 : ℝ) \ ({0, 1} : Set ℝ) := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hu_pos : 0 < u n := div_pos zero_lt_one hn
      have hu_lt_one : u n < 1 := (div_lt_one hn).mpr hn1
      refine ⟨hu_pos.le, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hu_pos.ne', hu_lt_one.ne⟩
    have hu_tendsto : Tendsto u atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        |>.congr fun n ↦ by simp [u]; ring_nf
    have hu_nhds : Tendsto u atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Eventually.of_forall fun n ↦ (hu_mem n).1)
    have hg_lim := (hg 0 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))).tendsto.comp hu_nhds
    have hf_lim := (continuousOn_shearerFunc 0 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))).tendsto.comp hu_nhds
    have hg_eq_f : g ∘ u = shearerFunc ∘ u := funext fun n ↦ heq_on (u n) (hu_mem n)
    rw [hg_eq_f] at hg_lim
    exact tendsto_nhds_unique hg_lim hf_lim
  · by_cases hx1 : x = 1
    · subst hx1
      let u : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
      have hu_mem : ∀ n, u n ∈ Set.Ici (0 : ℝ) \ ({0, 1} : Set ℝ) := by
        intro n
        have hn_den : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn_den
        have hu_gt_one : 1 < u n := by dsimp [u]; linarith
        have hu_pos : 0 < u n := zero_lt_one.trans hu_gt_one
        refine ⟨hu_pos.le, ?_⟩
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hu_pos.ne', hu_gt_one.ne'⟩
      have hu_tendsto : Tendsto u atTop (𝓝 1) := by
        rw [← add_zero (1 : ℝ)]
        exact tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      have hu_nhds : Tendsto u atTop (𝓝[Ici 0] 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
          (Eventually.of_forall fun n ↦ (hu_mem n).1)
      have hg_lim := (hg 1 (Set.mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1))).tendsto.comp hu_nhds
      have hf_lim := (continuousOn_shearerFunc 1 (Set.mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1))).tendsto.comp hu_nhds
      have hg_eq_f : g ∘ u = shearerFunc ∘ u := funext fun n ↦ heq_on (u n) (hu_mem n)
      rw [hg_eq_f] at hg_lim
      exact tendsto_nhds_unique hg_lim hf_lim
    · exact heq_on x ⟨hx, by simp [hx0, hx1]⟩

lemma strictAntiOn_shearerFunc_Ioi : StrictAntiOn shearerFunc (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rw [shearerFunc_eq_integral hx'.le, shearerFunc_eq_integral hy'.le]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_shearerIntegrand hy') (continuousOn_shearerIntegrand hx') ?_ ?_
  · intro s hs
    have hux : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx' ⟨hs.1.le, hs.2⟩
    have huy : 0 < s + (1 - s) * y := shearerDenom_pos_of_pos hy' ⟨hs.1.le, hs.2⟩
    have hle : s + (1 - s) * x ≤ s + (1 - s) * y := by
      nlinarith [hs.2]
    exact div_le_div_of_nonneg_left hs.1.le hux hle
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have hux : 0 < (1 / 2 : ℝ) + (1 - 1 / 2) * x := by linarith
    have huy : 0 < (1 / 2 : ℝ) + (1 - 1 / 2) * y := by linarith
    exact div_lt_div_of_pos_left (by norm_num) hux (by linarith)

theorem strictAntiOn_shearerFunc : StrictAntiOn shearerFunc (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · have hy_pos : 0 < y := hxy
    have hmid_pos : 0 < y / 2 := half_pos hy_pos
    have hlt : shearerFunc y < shearerFunc (y / 2) :=
      strictAntiOn_shearerFunc_Ioi hmid_pos hy_pos (half_lt_self hy_pos)
    exact hlt.trans_le ((shearerFunc_le_one (y / 2)).trans_eq shearerFunc_zero.symm)
  · exact strictAntiOn_shearerFunc_Ioi hx_pos (hx_pos.trans hxy) hxy

theorem antitoneOn_shearerFunc : AntitoneOn shearerFunc (Set.Ici 0) :=
  strictAntiOn_shearerFunc.antitoneOn

theorem convexOn_shearerFunc : ConvexOn ℝ (Set.Ici 0) shearerFunc := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  change shearerFunc (a * x + b * y) ≤ a * shearerFunc x + b * shearerFunc y
  rw [shearerFunc_eq_integral hcomb, shearerFunc_eq_integral hx, shearerFunc_eq_integral hy,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((intervalIntegrable_shearerIntegrand hx).const_mul a)
      ((intervalIntegrable_shearerIntegrand hy).const_mul b)]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_shearerIntegrand hcomb))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (((intervalIntegrable_shearerIntegrand hx).const_mul a).add
        ((intervalIntegrable_shearerIntegrand hy).const_mul b)))
    measurableSet_Ioc fun s hs ↦ ?_
  have hux : 0 < s + (1 - s) * x := shearerDenom_pos_of_nonneg hx hs
  have huy : 0 < s + (1 - s) * y := shearerDenom_pos_of_nonneg hy hs
  have hucomb : 0 < s + (1 - s) * (a * x + b * y) := shearerDenom_pos_of_nonneg hcomb hs
  have hcomb_eq : s + (1 - s) * (a * x + b * y) =
      a * (s + (1 - s) * x) + b * (s + (1 - s) * y) := by
    calc
      s + (1 - s) * (a * x + b * y) = (a + b) * s + (1 - s) * (a * x + b * y) := by
        rw [hab, one_mul]
      _ = a * (s + (1 - s) * x) + b * (s + (1 - s) * y) := by ring
  suffices hdiff : 0 ≤ a * (s / (s + (1 - s) * x)) + b * (s / (s + (1 - s) * y)) -
      s / (s + (1 - s) * (a * x + b * y)) by linarith
  have hident : a * (s / (s + (1 - s) * x)) + b * (s / (s + (1 - s) * y)) -
      s / (s + (1 - s) * (a * x + b * y)) =
      s * a * b * ((s + (1 - s) * x) - (s + (1 - s) * y)) ^ 2 /
        ((s + (1 - s) * x) * (s + (1 - s) * y) * (s + (1 - s) * (a * x + b * y))) := by
    have hux_ne := hux.ne'
    have huy_ne := huy.ne'
    have hucomb_ne := hucomb.ne'
    field_simp [hux_ne, huy_ne, hucomb_ne]
    rw [hcomb_eq, eq_sub_of_add_eq' hab]
    ring
  rw [hident]
  have hs_pos : 0 ≤ s := hs.1.le
  positivity

lemma continuousOn_shearerDerivIntegrand {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun s : ℝ ↦ s * (1 - s) / (s + (1 - s) * x) ^ 2) (Icc 0 1) := by
  refine (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div ?_ ?_
  · exact ((continuousOn_id.add
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).pow 2)
  · intro s hs
    exact pow_ne_zero 2 (shearerDenom_pos_of_pos hx hs).ne'

lemma intervalIntegrable_shearerDerivIntegrand {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun s : ℝ ↦ s * (1 - s) / (s + (1 - s) * x) ^ 2) volume 0 1 :=
  (continuousOn_shearerDerivIntegrand hx).intervalIntegrable_of_Icc zero_le_one

theorem hasDerivAt_shearerFunc_integral {x : ℝ} (hx : 0 < x) :
    HasDerivAt shearerFunc (-∫ s in (0 : ℝ)..1, s * (1 - s) / (s + (1 - s) * x) ^ 2) x := by
  let F : ℝ → ℝ → ℝ := fun y s ↦ s / (s + (1 - s) * y)
  let F' : ℝ → ℝ → ℝ := fun y s ↦ -(s * (1 - s) / (s + (1 - s) * y) ^ 2)
  let c : ℝ := min 1 (x / 2)
  have hc : 0 < c := lt_min zero_lt_one (half_pos hx)
  let U : Set ℝ := Metric.ball x (x / 2)
  have hU_nhds : U ∈ 𝓝 x := Metric.ball_mem_nhds x (half_pos hx)
  have hy_ge : ∀ y ∈ U, x / 2 ≤ y := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    linarith
  have hden_ge : ∀ y ∈ U, ∀ s ∈ Ioc (0 : ℝ) 1, c ≤ s + (1 - s) * y := by
    intro y hy s hs
    have hy' : x / 2 ≤ y := hy_ge y hy
    have hc1 : c ≤ 1 := min_le_left 1 (x / 2)
    have hc2 : c ≤ x / 2 := min_le_right 1 (x / 2)
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    nlinarith [hs.1]
  have hparam :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ ↦ 1 / c ^ 2) (s := U) (x₀ := x) (μ := volume) (a := 0) (b := 1)
      hU_nhds ?_ ?_ ?_ ?_ ?_ ?_
  · have hneg : ∫ s in (0 : ℝ)..1, F' x s =
        -∫ s in (0 : ℝ)..1, s * (1 - s) / (s + (1 - s) * x) ^ 2 := by
      simp only [F', intervalIntegral.integral_neg]
    rw [hneg] at hparam
    refine hparam.2.congr_of_eventuallyEq ?_
    filter_upwards [hU_nhds] with y hy
    exact shearerFunc_eq_integral (by linarith [hy_ge y hy, hx])
  · filter_upwards [hU_nhds] with y hy
    have hint := intervalIntegrable_shearerIntegrand (x := y) (by linarith [hy_ge y hy, hx])
    rw [intervalIntegrable_iff] at hint
    exact hint.aestronglyMeasurable
  · exact intervalIntegrable_shearerIntegrand hx.le
  · have hint := (intervalIntegrable_shearerDerivIntegrand hx).neg
    rw [intervalIntegrable_iff] at hint
    exact hint.aestronglyMeasurable
  · refine ae_of_all _ fun s hs y hy ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hden_c : c ≤ s + (1 - s) * y := hden_ge y hy s hs
    have hden_pos : 0 < s + (1 - s) * y := lt_of_lt_of_le hc hden_c
    have hs1 : s * (1 - s) ≤ 1 := by nlinarith [hs.1, hs.2]
    have hs0 : 0 ≤ s * (1 - s) := mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)
    simp only [F', norm_neg, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs0 (sq_nonneg _))]
    calc
      s * (1 - s) / (s + (1 - s) * y) ^ 2 ≤ 1 / (s + (1 - s) * y) ^ 2 :=
        div_le_div_of_nonneg_right hs1 (sq_nonneg _)
      _ ≤ 1 / c ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hden_c 2)
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun s hs y hy ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hden_pos : 0 < s + (1 - s) * y := lt_of_lt_of_le hc (hden_ge y hy s hs)
    have hlin : HasDerivAt (fun z : ℝ ↦ s + (1 - s) * z) (1 - s) y :=
      ((hasDerivAt_const y s).add ((hasDerivAt_id y).const_mul (1 - s))).congr_deriv (by ring)
    have hquot := (hasDerivAt_const y s).div hlin hden_pos.ne'
    refine hquot.congr_deriv ?_
    simp only [F']
    ring

theorem differentiableAt_shearerFunc {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ shearerFunc x :=
  (hasDerivAt_shearerFunc_integral hx).differentiableAt

theorem contDiffOn_shearerFunc : ContDiffOn ℝ 1 shearerFunc (Set.Ioi 0) := by
  let f : ℝ → ℝ → ℝ := fun x s ↦ s / (s + (1 - s) * x)
  have hf : ContDiffOn ℝ 1 f.uncurry (Set.Ioi (0 : ℝ) ×ˢ [[(0 : ℝ), 1]]) := by
    rw [uIcc_of_le zero_le_one]
    refine contDiffOn_snd.div ?_ ?_
    · exact contDiffOn_snd.add ((contDiffOn_const.sub contDiffOn_snd).mul contDiffOn_fst)
    · rintro ⟨x, s⟩ ⟨hx, hs⟩
      exact (shearerDenom_pos_of_pos hx hs).ne'
  have hint : ContDiffOn ℝ 1 (fun x ↦ ∫ s in (0 : ℝ)..1, f x s) (Set.Ioi 0) :=
    hf.parametric_intervalIntegral isOpen_Ioi
  exact hint.congr fun x hx ↦ shearerFunc_eq_integral (le_of_lt hx)

theorem deriv_shearerFunc_neg {x : ℝ} (hx : 0 < x) : deriv shearerFunc x < 0 := by
  rw [(hasDerivAt_shearerFunc_integral hx).deriv, neg_lt_zero]
  refine intervalIntegral.integral_pos zero_lt_one (continuousOn_shearerDerivIntegrand hx) ?_ ?_
  · intro s hs
    exact div_nonneg (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)) (sq_nonneg _)
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have hden : 0 < (1 / 2 : ℝ) + (1 - 1 / 2) * x := by linarith
    positivity

theorem shearerFunc_ode {x : ℝ} (hx : 0 < x) :
    x * (x - 1) * deriv shearerFunc x + (x + 1) * shearerFunc x = 1 := by
  rw [(hasDerivAt_shearerFunc_integral hx).deriv, shearerFunc_eq_integral hx.le]
  have hmul1 : x * (x - 1) * (-∫ s in (0 : ℝ)..1, s * (1 - s) / (s + (1 - s) * x) ^ 2) =
      ∫ s in (0 : ℝ)..1, -(x * (x - 1)) * (s * (1 - s) / (s + (1 - s) * x) ^ 2) := by
    rw [mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
  have hmul2 : (x + 1) * (∫ s in (0 : ℝ)..1, s / (s + (1 - s) * x)) =
      ∫ s in (0 : ℝ)..1, (x + 1) * (s / (s + (1 - s) * x)) :=
    (intervalIntegral.integral_const_mul (x + 1) _).symm
  rw [hmul1, hmul2, ← intervalIntegral.integral_add
    ((intervalIntegrable_shearerDerivIntegrand hx).const_mul (-(x * (x - 1))))
    ((intervalIntegrable_shearerIntegrand hx.le).const_mul (x + 1))]
  let G : ℝ → ℝ := fun s ↦ s ^ 2 / (s + (1 - s) * x)
  have hG_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G
        (-(x * (x - 1)) * (s * (1 - s) / (s + (1 - s) * x) ^ 2) +
          (x + 1) * (s / (s + (1 - s) * x))) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hu_pos : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx hs
    have hs2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s :=
      (hasDerivAt_pow 2 s).congr_deriv (by ring)
    have hu : HasDerivAt (fun t : ℝ ↦ t + (1 - t) * x) (1 - x) s :=
      ((hasDerivAt_id s).add
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const x)).congr_deriv (by ring)
    refine (hs2.div hu hu_pos.ne').congr_deriv ?_
    have hu_ne := hu_pos.ne'
    field_simp [hu_ne]
    ring
  have hint := ((intervalIntegrable_shearerDerivIntegrand hx).const_mul (-(x * (x - 1)))).add
    ((intervalIntegrable_shearerIntegrand hx.le).const_mul (x + 1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint]
  simp [G]

theorem abs_mul_deriv_shearerFunc_le_quarter {x : ℝ} (hx : 0 < x) :
    |x * deriv shearerFunc x| ≤ 1 / 4 := by
  rw [(hasDerivAt_shearerFunc_integral hx).deriv, mul_neg, abs_neg,
    ← intervalIntegral.integral_const_mul]
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1, x * (s * (1 - s) / (s + (1 - s) * x) ^ 2) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
    exact mul_nonneg hx.le
      (div_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg _))
  rw [abs_of_nonneg hnonneg]
  have hq : (1 / 4 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ) := by simp
  rw [hq]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_shearerDerivIntegrand hx).const_mul x) intervalIntegrable_const
    fun s hs ↦ ?_
  have hu_pos : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx hs
  rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hu_pos)]
  have hsq : 0 ≤ (s - (1 - s) * x) ^ 2 := sq_nonneg _
  linarith

theorem abs_mul_deriv_shearerFunc_lt_one {x : ℝ} (hx : 0 < x) :
    |x * deriv shearerFunc x| < 1 := by
  linarith [abs_mul_deriv_shearerFunc_le_quarter hx]

theorem shearerFunc_ge_add_deriv_mul {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    shearerFunc x + deriv shearerFunc x * (y - x) ≤ shearerFunc y := by
  rw [shearerFunc_eq_integral hx.le, (hasDerivAt_shearerFunc_integral hx).deriv,
    shearerFunc_eq_integral hy]
  have hmul : (-∫ s in (0 : ℝ)..1, s * (1 - s) / (s + (1 - s) * x) ^ 2) * (y - x) =
      ∫ s in (0 : ℝ)..1, -(y - x) * (s * (1 - s) / (s + (1 - s) * x) ^ 2) := by
    rw [mul_comm, mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
  rw [hmul, ← intervalIntegral.integral_add (intervalIntegrable_shearerIntegrand hx.le)
    ((intervalIntegrable_shearerDerivIntegrand hx).const_mul (-(y - x)))]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegrable_shearerIntegrand hx.le).add
        ((intervalIntegrable_shearerDerivIntegrand hx).const_mul (-(y - x)))))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_shearerIntegrand hy))
    measurableSet_Ioc fun s hs ↦ ?_
  have hux : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx ⟨hs.1.le, hs.2⟩
  have huy : 0 < s + (1 - s) * y := shearerDenom_pos_of_nonneg hy hs
  suffices hdiff : 0 ≤ s / (s + (1 - s) * y) -
      (s / (s + (1 - s) * x) + -(y - x) * (s * (1 - s) / (s + (1 - s) * x) ^ 2)) by linarith
  have hident : s / (s + (1 - s) * y) -
      (s / (s + (1 - s) * x) + -(y - x) * (s * (1 - s) / (s + (1 - s) * x) ^ 2)) =
      s * (1 - s) ^ 2 * (y - x) ^ 2 / ((s + (1 - s) * y) * (s + (1 - s) * x) ^ 2) := by
    have hux_ne := hux.ne'
    have huy_ne := huy.ne'
    field_simp [hux_ne, huy_ne]
    ring
  rw [hident]
  have hs0 : 0 ≤ s := hs.1.le
  positivity

theorem tendsto_shearerFunc_div_log_div :
    Filter.Tendsto (fun x : ℝ ↦ shearerFunc x / (Real.log x / x)) Filter.atTop (nhds 1) := by
  let g : ℝ → ℝ := fun x ↦ (1 / (1 - x⁻¹)) ^ 2 - (1 / (1 - x⁻¹)) * (Real.log x)⁻¹
  have hg_lim : Tendsto g atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1sub : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at h1sub
    have hquot : Tendsto (fun x : ℝ ↦ 1 / (1 - x⁻¹)) atTop (𝓝 (1 / 1)) :=
      tendsto_const_nhds.div h1sub one_ne_zero
    rw [div_one] at hquot
    have hlog_inv : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hlim := (hquot.pow 2).sub (hquot.mul hlog_inv)
    simpa [g] using hlim
  refine hg_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hx_gt_one : 1 < x := by linarith
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx1_ne : x - 1 ≠ 0 := (sub_pos.mpr hx_gt_one).ne'
  have h1xinv_ne : 1 - x⁻¹ ≠ 0 := by
    intro h
    have : x⁻¹ = 1 := by linarith
    have : x = 1 := inv_eq_one.mp this
    linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt_one
  have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
  rw [shearerFunc_of_pos_of_ne_one hx_pos hx_gt_one.ne']
  simp only [g]
  field_simp [hx_ne, hx1_ne, h1xinv_ne, hlog_ne]
  ring

theorem tendsto_inv_shearerFunc_div_div_log :
    Filter.Tendsto (fun x : ℝ ↦ (1 / shearerFunc x) / (x / Real.log x)) Filter.atTop (nhds 1) := by
  have hinv := tendsto_shearerFunc_div_log_div.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hx_gt_one : 1 < x := by linarith
  have hf_ne : shearerFunc x ≠ 0 := (shearerFunc_pos x).ne'
  have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx_gt_one).ne'
  have hx_ne : x ≠ 0 := hx_pos.ne'
  field_simp [hf_ne, hlog_ne, hx_ne]

theorem exp_le_one_add_add_two_sq {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp z ≤ 1 + z + 2 * z ^ 2 := by
  have habs : |z| ≤ 1 := abs_le.mpr hz
  have hbound := Real.exp_bound habs (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, sq_abs]
    at hbound
  norm_num at hbound
  have hle : Real.exp z - (1 + z) ≤ z ^ 2 * (3 / 4) := (abs_le.mp hbound).2
  nlinarith [sq_nonneg z]

theorem shearerFunc_mul_exp_ge {x z ε : ℝ} (hx : 0 < x) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hz : |z| ≤ ε) :
    shearerFunc x + x * z * deriv shearerFunc x - 2 * ε ^ 2 ≤
      shearerFunc (x * Real.exp z) := by
  have hy_nonneg : 0 ≤ x * Real.exp z := mul_nonneg hx.le (Real.exp_pos z).le
  have hconv := shearerFunc_ge_add_deriv_mul hx hy_nonneg
  have hz1 : z ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hz.trans hε1.le)
  have hexp : Real.exp z - 1 ≤ z + 2 * z ^ 2 := by
    linarith [exp_le_one_add_add_two_sq hz1]
  have hyx : x * Real.exp z - x ≤ x * (z + 2 * z ^ 2) := by
    calc
      x * Real.exp z - x = x * (Real.exp z - 1) := by ring
      _ ≤ x * (z + 2 * z ^ 2) := mul_le_mul_of_nonneg_left hexp hx.le
  have hdf_nonpos : deriv shearerFunc x ≤ 0 := (deriv_shearerFunc_neg hx).le
  have hslope : deriv shearerFunc x * (x * (z + 2 * z ^ 2)) ≤
      deriv shearerFunc x * (x * Real.exp z - x) :=
    mul_le_mul_of_nonpos_left hyx hdf_nonpos
  have hxf' : -1 ≤ x * deriv shearerFunc x :=
    (abs_lt.mp (abs_mul_deriv_shearerFunc_lt_one hx)).1.le
  have hz2 : z ^ 2 ≤ ε ^ 2 := by
    have habs_eps : |z| ≤ |ε| := by rwa [abs_of_nonneg hε0]
    exact sq_le_sq.mpr habs_eps
  have hquad : -2 * ε ^ 2 ≤ 2 * z ^ 2 * (x * deriv shearerFunc x) := by
    nlinarith [sq_nonneg z]
  linarith

theorem shearerFunc_step_lower_bound {w_v w_N ε : ℝ} (hw_v : 0 < w_v) (hw_N : 0 ≤ w_N)
    (hsum : w_v + w_N ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    shearerFunc (w_N / w_v) - 3 * ε ^ 2 ≤
      ε * w_v + (1 - ε * (w_v + w_N)) *
        shearerFunc ((w_N / w_v) * Real.exp (ε * (w_v - w_N))) := by
  rcases eq_or_lt_of_le hw_N with rfl | hw_N_pos
  · simp only [zero_div, zero_mul, shearerFunc_zero, add_zero, mul_one]
    nlinarith [sq_nonneg ε]
  · set x : ℝ := w_N / w_v
    set z : ℝ := ε * (w_v - w_N)
    set A : ℝ := ε * (w_v + w_N)
    have hx : 0 < x := div_pos hw_N_pos hw_v
    have hdiff_abs : |w_v - w_N| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hz : |z| ≤ ε := by
      simp only [z, abs_mul, abs_of_nonneg hε0]
      exact mul_le_of_le_one_right hε0 hdiff_abs
    have hstep := shearerFunc_mul_exp_ge hx hε0 hε1 hz
    have hA_nonneg : 0 ≤ A := mul_nonneg hε0 (by linarith)
    have hA_le_eps : A ≤ ε := mul_le_of_le_one_right hε0 hsum
    have h1A_nonneg : 0 ≤ 1 - A := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep h1A_nonneg
    have hode := shearerFunc_ode hx
    have hw_N_eq : w_v * x = w_N := mul_div_cancel₀ w_N hw_v.ne'
    have hcancel : ε * w_v + x * z * deriv shearerFunc x - A * shearerFunc x = 0 := by
      have hz_eq : z = ε * w_v * (1 - x) := by
        simp only [z]
        linear_combination ε * hw_N_eq
      have hA_eq : A = ε * w_v * (1 + x) := by
        simp only [A]
        linear_combination -ε * hw_N_eq
      rw [hz_eq, hA_eq]
      calc
        ε * w_v + x * (ε * w_v * (1 - x)) * deriv shearerFunc x -
            ε * w_v * (1 + x) * shearerFunc x
          = ε * w_v * (1 - (x * (x - 1) * deriv shearerFunc x + (x + 1) * shearerFunc x)) := by
          ring
        _ = 0 := by rw [hode, sub_self, mul_zero]
    have hxf'_abs : |x * deriv shearerFunc x| ≤ 1 :=
      (abs_mul_deriv_shearerFunc_lt_one hx).le
    have hxzf'_le : x * z * deriv shearerFunc x ≤ ε := by
      have habs : |x * z * deriv shearerFunc x| ≤ ε := by
        calc
          |x * z * deriv shearerFunc x| = |z| * |x * deriv shearerFunc x| := by
            rw [show x * z * deriv shearerFunc x = z * (x * deriv shearerFunc x) by ring, abs_mul]
          _ ≤ ε * 1 := mul_le_mul hz hxf'_abs (abs_nonneg _) hε0
          _ = ε := mul_one ε
      exact (abs_le.mp habs).2
    have hcross : A * (x * z * deriv shearerFunc x) ≤ ε ^ 2 := by
      calc
        A * (x * z * deriv shearerFunc x) ≤ A * ε :=
          mul_le_mul_of_nonneg_left hxzf'_le hA_nonneg
        _ ≤ ε * ε := mul_le_mul_of_nonneg_right hA_le_eps hε0
        _ = ε ^ 2 := (sq ε).symm
    have h2A : 0 ≤ 2 * A * ε ^ 2 := by positivity
    nlinarith

end Papers.arxiv_2501_00567

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2501_00567

section NeighborhoodRatio

theorem map_val_neighborFinset_deleteClosedNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    [Fintype {u : V // u ∉ (PM1011ShearerGraph.closedNeighborSet G x)}] {v : V} (hv : v ∉ (PM1011ShearerGraph.closedNeighborSet G x)) :
    (((PM1011ShearerGraph.deleteClosedNeighborhood G x)).neighborFinset ⟨v, hv⟩).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      {y ∈ G.neighborFinset v | y ≠ x ∧ ¬ G.Adj x y} := by
  ext y
  simp only [Finset.mem_map, mem_neighborFinset, PM1011ShearerGraph.deleteClosedNeighborhood_adj,
    Function.Embedding.coeFn_mk, Subtype.exists, PM1011ShearerGraph.mem_closedNeighborSet, not_or, Finset.mem_filter]
  exact ⟨fun ⟨u, hu, hadj, huy⟩ ↦ huy ▸ ⟨hadj, hu⟩, fun ⟨hadj, hy⟩ ↦ ⟨y, hy, hadj, rfl⟩⟩

theorem sum_neighborFinset_deleteClosedNeighborhood {V M : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid M] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    [Fintype {u : V // u ∉ (PM1011ShearerGraph.closedNeighborSet G x)}] {v : V} (hv : v ∉ (PM1011ShearerGraph.closedNeighborSet G x))
    (f : V → M) :
    (∑ u ∈ ((PM1011ShearerGraph.deleteClosedNeighborhood G x)).neighborFinset ⟨v, hv⟩, f u.1) =
      ∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, f y := by
  rw [← map_val_neighborFinset_deleteClosedNeighborhood G x hv, Finset.sum_map]
  rfl

lemma closed_neighbor_weight_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ u : V, 0 < w u)
    (hsum : ∑ u : V, w u = 1) (v : V) :
    w v + ∑ y ∈ G.neighborFinset v, w y ≤ 1 := by
  classical
  have hv_notMem : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  rw [← Finset.sum_insert hv_notMem, ← hsum]
  exact Finset.sum_le_univ_sum_of_nonneg fun u ↦ (hw u).le

lemma sum_outside_closedNeighbor_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hsum : ∑ u : V, w u = 1) (v : V) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ v ∧ ¬ G.Adj v x), w x =
      1 - (w v + ∑ y ∈ G.neighborFinset v, w y) := by
  have hv_notMem : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  have hcompl : Finset.univ.filter (fun x ↦ x ≠ v ∧ ¬ G.Adj v x) =
      Finset.univ \ insert v (G.neighborFinset v) := by
    ext x
    simp [mem_neighborFinset, not_or]
  rw [hcompl, ← Finset.sum_insert hv_notMem]
  have hadd := Finset.sum_sdiff (s₁ := insert v (G.neighborFinset v)) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := w)
  linarith

theorem weighted_neighborhood_ratio_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ u : V, 0 < w u) (hsum : ∑ u : V, w u = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (v : V) :
    let w' : V → ℝ := fun u ↦ w u * Real.exp (ε * ∑ y ∈ G.neighborFinset u, w y)
    ((1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) +
        ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ v ∧ ¬ G.Adj v x),
          ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) /
      (w' v * (1 - ε * (w v + ∑ y ∈ G.neighborFinset v, w y))) ≤
      ((∑ y ∈ G.neighborFinset v, w y) / w v) *
        Real.exp (ε * (w v - ∑ y ∈ G.neighborFinset v, w y)) := by
  intro w'
  set W : V → ℝ := fun u ↦ ∑ y ∈ G.neighborFinset u, w y
  set sv : ℝ := w v + W v
  have hw'_pos (u : V) : 0 < w' u := mul_pos (hw u) (Real.exp_pos _)
  have hsv_le : sv ≤ 1 := closed_neighbor_weight_le_one G hw hsum v
  have hsv_pos : 0 < sv := by
    have hW : 0 ≤ W v := Finset.sum_nonneg (fun u _ ↦ (hw u).le)
    change 0 < w v + W v
    linarith only [hw v, hW]
  have hden_factor_pos : 0 < 1 - ε * sv := by
    have hmul : ε * sv ≤ ε := mul_le_of_le_one_right hε0 hsv_le
    linarith
  have hden_factor_le_one : 1 - ε * sv ≤ 1 := by
    have hmul : 0 ≤ ε * sv := mul_nonneg hε0 hsv_pos.le
    linarith
  let Fv : Finset V := Finset.univ.filter fun x ↦ x ≠ v ∧ ¬ G.Adj v x
  have hdouble :
      (∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) =
        ∑ y ∈ G.neighborFinset v,
          (∑ x ∈ Fv with y ≠ x ∧ ¬ G.Adj x y, ε * w x) * w' y := by
    calc
      (∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y))
          = ∑ x ∈ Fv, ∑ y ∈ G.neighborFinset v,
              if y ≠ x ∧ ¬ G.Adj x y then ε * w x * w' y else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_filter (s := G.neighborFinset v)]
      _ = ∑ y ∈ G.neighborFinset v, ∑ x ∈ Fv,
            if y ≠ x ∧ ¬ G.Adj x y then ε * w x * w' y else 0 := Finset.sum_comm
      _ = ∑ y ∈ G.neighborFinset v,
            (∑ x ∈ Fv with y ≠ x ∧ ¬ G.Adj x y, ε * w x) * w' y := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_filter (s := Fv)]
  have hnum_eq :
      (1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) +
          ∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) =
        ∑ y ∈ G.neighborFinset v, (1 - ε * W v - ε * W y) * w' y := by
    rw [hdouble, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
    have hfilter_eq :
        Fv.filter (fun x ↦ y ≠ x ∧ ¬ G.Adj x y) =
          Finset.univ \ (G.neighborFinset v ∪ G.neighborFinset y) := by
      ext x
      simp only [Fv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_union, mem_neighborFinset, not_or]
      refine ⟨fun ⟨⟨_, hnvx⟩, _, hnxy⟩ ↦ ⟨hnvx, fun hyx ↦ hnxy hyx.symm⟩, fun ⟨hnvx, hnyx⟩ ↦ ?_⟩
      refine ⟨⟨fun hxv ↦ hnyx (hxv ▸ hvy.symm), hnvx⟩,
        ⟨fun hyx ↦ hnvx (hyx ▸ hvy), fun hxy ↦ hnyx hxy.symm⟩⟩
    have hdisj : Disjoint (G.neighborFinset v) (G.neighborFinset y) := by
      rw [Finset.disjoint_left]
      intro z hzv hzy
      have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hzv
      have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hzy
      exact (G.is3Clique_triple_iff.mpr ⟨hvy, hvz, hyz⟩).not_cliqueFree hG
    have hsdiff_sum :
        ∑ x ∈ Finset.univ \ (G.neighborFinset v ∪ G.neighborFinset y), w x = 1 - W v - W y := by
      have hadd := Finset.sum_sdiff (s₁ := G.neighborFinset v ∪ G.neighborFinset y)
        (s₂ := Finset.univ) (Finset.subset_univ _) (f := w)
      rw [Finset.sum_union hdisj, hsum] at hadd
      linarith
    rw [hfilter_eq, ← Finset.mul_sum, hsdiff_sum]
    ring
  have hterm_le (y : V) (hy : y ∈ G.neighborFinset v) :
      ((1 - ε * W v - ε * W y) / (1 - ε * sv)) * w' y ≤ w y * Real.exp (ε * w v) := by
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
    have hv_mem_Ny : v ∈ G.neighborFinset y := (G.mem_neighborFinset y v).mpr hvy.symm
    have hwv_le_Wy : w v ≤ W y :=
      Finset.single_le_sum (fun z _ ↦ (hw z).le) hv_mem_Ny
    have hdiff_nonneg : 0 ≤ ε * (W y - w v) := mul_nonneg hε0 (sub_nonneg.mpr hwv_le_Wy)
    have hquot_eq :
        (1 - ε * W v - ε * W y) / (1 - ε * sv) =
          1 - ε * (W y - w v) / (1 - ε * sv) := by
      have hne : 1 - ε * sv ≠ 0 := hden_factor_pos.ne'
      field_simp [hne]
      simp only [sv]
      ring
    have hdiv_ge : ε * (W y - w v) ≤ ε * (W y - w v) / (1 - ε * sv) := by
      rw [le_div_iff₀ hden_factor_pos]
      nlinarith
    have hlin_le : (1 - ε * W v - ε * W y) / (1 - ε * sv) ≤ 1 - ε * (W y - w v) := by
      rw [hquot_eq]
      linarith [hdiv_ge]
    have hexp_le : 1 - ε * (W y - w v) ≤ Real.exp (-(ε * (W y - w v))) := by
      linarith [Real.add_one_le_exp (-(ε * (W y - w v)))]
    calc
      ((1 - ε * W v - ε * W y) / (1 - ε * sv)) * w' y
          ≤ Real.exp (-(ε * (W y - w v))) * w' y :=
            mul_le_mul_of_nonneg_right (hlin_le.trans hexp_le) (hw'_pos y).le
      _ = w y * (Real.exp (-(ε * (W y - w v))) * Real.exp (ε * W y)) := by
            dsimp only [w', W]
            ring
      _ = w y * Real.exp (ε * w v) := by
            rw [← Real.exp_add]
            congr 2
            ring
  rw [hnum_eq, div_le_iff₀ (mul_pos (hw'_pos v) hden_factor_pos)]
  calc
    ∑ y ∈ G.neighborFinset v, (1 - ε * W v - ε * W y) * w' y
        = ∑ y ∈ G.neighborFinset v,
            (((1 - ε * W v - ε * W y) / (1 - ε * sv)) * w' y) * (1 - ε * sv) :=
          Finset.sum_congr rfl fun y _ ↦ by
            have hne : 1 - ε * sv ≠ 0 := hden_factor_pos.ne'
            field_simp [hne]
    _ ≤ ∑ y ∈ G.neighborFinset v, (w y * Real.exp (ε * w v)) * (1 - ε * sv) :=
          Finset.sum_le_sum fun y hy ↦
            mul_le_mul_of_nonneg_right (hterm_le y hy) hden_factor_pos.le
    _ = (W v / w v) * Real.exp (ε * (w v - W v)) * (w' v * (1 - ε * sv)) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          dsimp only [w', W]
          have hwv_ne : w v ≠ 0 := (hw v).ne'
          have hexp_ne : Real.exp (ε * ∑ y ∈ G.neighborFinset v, w y) ≠ 0 := (Real.exp_pos _).ne'
          rw [show ε * (w v - ∑ y ∈ G.neighborFinset v, w y) =
            ε * w v - ε * ∑ y ∈ G.neighborFinset v, w y by ring, Real.exp_sub]
          field_simp [hwv_ne, hexp_ne]

end NeighborhoodRatio

section WeightedShearerProof

noncomputable def pushDist {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β)
    (q : α → ℝ) (b : β) : ℝ :=
  ∑ a : α, if φ a = b then q a else 0

lemma pushDist_nonneg {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β) {q : α → ℝ}
    (hq : ∀ a, 0 ≤ q a) (b : β) : 0 ≤ pushDist φ q b :=
  Finset.sum_nonneg fun a _ ↦ by split_ifs; exacts [hq a, le_rfl]

lemma sum_pushDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (φ : α → β)
    (q : α → ℝ) : ∑ b : β, pushDist φ q b = ∑ a : α, q a := by
  dsimp only [pushDist]
  rw [Finset.sum_comm]
  simp

noncomputable def liftClosedNeighborIndep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) [Fintype {x : V // x ∉ (PM1011ShearerGraph.closedNeighborSet G u)}]
    (J : (PM1011ShearerGraph.indepSets (PM1011ShearerGraph.deleteClosedNeighborhood G u))) : (PM1011ShearerGraph.indepSets G) :=
  ⟨insert u (J.1.map ⟨Subtype.val, Subtype.val_injective⟩), by
    rw [PM1011ShearerGraph.mem_indepSets_iff]
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe, Subtype.exists] at ha hb
    rcases ha with rfl | ⟨x, hx_notMem, hxJ, rfl⟩
    · rcases hb with rfl | ⟨y, hy_notMem, _, rfl⟩
      · exact hab rfl
      · exact hy_notMem (((PM1011ShearerGraph.mem_closedNeighborSet G) a y).mpr (Or.inr hadj))
    · rcases hb with rfl | ⟨y, hy_notMem, hyJ, rfl⟩
      · exact hx_notMem (((PM1011ShearerGraph.mem_closedNeighborSet G) b x).mpr (Or.inr hadj.symm))
      · have hxy : (⟨x, hx_notMem⟩ : {z : V // z ∉ (PM1011ShearerGraph.closedNeighborSet G u)}) ≠ ⟨y, hy_notMem⟩ :=
          Subtype.coe_ne_coe.mp hab
        exact (PM1011ShearerGraph.mem_indepSets_iff.mp J.2) hxJ hyJ hxy hadj⟩

lemma indepVertexProb_pushDist_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V)
    [Fintype {x : V // x ∉ (PM1011ShearerGraph.closedNeighborSet G u)}]
    {q : (PM1011ShearerGraph.indepSets (PM1011ShearerGraph.deleteClosedNeighborhood G u)) → ℝ} (hq : ProbabilityTheory.IsProbDist q)
    (v : V) [Decidable (v ∉ (PM1011ShearerGraph.closedNeighborSet G u))] :
    (PM1011ShearerGraph.indepVertexProb G) (pushDist (liftClosedNeighborIndep G u) q) v =
      if v = u then 1
      else if hv : v ∉ (PM1011ShearerGraph.closedNeighborSet G u) then
        (PM1011ShearerGraph.indepVertexProb (PM1011ShearerGraph.deleteClosedNeighborhood G u)) q ⟨v, hv⟩
      else 0 := by
  classical
  have hprob :
      (PM1011ShearerGraph.indepVertexProb G) (pushDist (liftClosedNeighborIndep G u) q) v =
        ∑ J : (PM1011ShearerGraph.indepSets (PM1011ShearerGraph.deleteClosedNeighborhood G u)),
          if v ∈ (liftClosedNeighborIndep G u J).1 then q J else 0 := by
    rw [(PM1011ShearerGraph.indepVertexProb_def G)]
    dsimp only [pushDist]
    calc
      (∑ I : (PM1011ShearerGraph.indepSets G),
          if v ∈ I.1 then ∑ J : (PM1011ShearerGraph.indepSets (PM1011ShearerGraph.deleteClosedNeighborhood G u)),
            if liftClosedNeighborIndep G u J = I then q J else 0 else 0)
          = ∑ I : (PM1011ShearerGraph.indepSets G), ∑ J : (PM1011ShearerGraph.indepSets (PM1011ShearerGraph.deleteClosedNeighborhood G u)),
              if liftClosedNeighborIndep G u J = I then
                (if v ∈ I.1 then q J else 0) else 0 := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            split_ifs with hvI
            · rfl
            · symm; exact Finset.sum_eq_zero fun _ _ ↦ by simp
      _ = ∑ J : (PM1011ShearerGraph.indepSets (PM1011ShearerGraph.deleteClosedNeighborhood G u)), ∑ I : (PM1011ShearerGraph.indepSets G),
            if liftClosedNeighborIndep G u J = I then
              (if v ∈ I.1 then q J else 0) else 0 := Finset.sum_comm
      _ = ∑ J : (PM1011ShearerGraph.indepSets (PM1011ShearerGraph.deleteClosedNeighborhood G u)),
            if v ∈ (liftClosedNeighborIndep G u J).1 then q J else 0 := by
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            simp
  rw [hprob]
  rcases eq_or_ne v u with rfl | hvu
  · simp only [↓reduceIte]
    have hall (J : (PM1011ShearerGraph.indepSets (PM1011ShearerGraph.deleteClosedNeighborhood G v))) :
        v ∈ (liftClosedNeighborIndep G v J).1 := Finset.mem_insert_self v _
    simp only [hall, ↓reduceIte, hq.sum_eq_one]
  · simp only [hvu, ↓reduceIte]
    by_cases hv : v ∈ (PM1011ShearerGraph.closedNeighborSet G u)
    · have hdite :
          (if h : v ∉ (PM1011ShearerGraph.closedNeighborSet G u) then
            (PM1011ShearerGraph.indepVertexProb (PM1011ShearerGraph.deleteClosedNeighborhood G u)) q ⟨v, h⟩ else 0) = 0 :=
        dite_eq_right_of_eq_false (eq_false (not_not.mpr hv))
      rw [hdite]
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      have hnotMem : v ∉ (liftClosedNeighborIndep G u J).1 := by
        simp only [liftClosedNeighborIndep, Finset.mem_insert, hvu, false_or, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists]
        rintro ⟨x, hx, _, rfl⟩
        exact hx hv
      simp [hnotMem]
    · have hdite :
          (if h : v ∉ (PM1011ShearerGraph.closedNeighborSet G u) then
            (PM1011ShearerGraph.indepVertexProb (PM1011ShearerGraph.deleteClosedNeighborhood G u)) q ⟨v, h⟩ else 0) =
            (PM1011ShearerGraph.indepVertexProb (PM1011ShearerGraph.deleteClosedNeighborhood G u)) q ⟨v, hv⟩ :=
        dite_eq_left_of_eq_true (eq_true hv)
      rw [hdite, (PM1011ShearerGraph.indepVertexProb_def (PM1011ShearerGraph.deleteClosedNeighborhood G u))]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hmem : v ∈ (liftClosedNeighborIndep G u J).1 ↔ ⟨v, hv⟩ ∈ J.1 := by
        simp only [liftClosedNeighborIndep, Finset.mem_insert, hvu, false_or, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨x, hx, hxJ, hxv⟩ ↦
            (Subtype.ext hxv : (⟨x, hx⟩ : {z : V // z ∉ (PM1011ShearerGraph.closedNeighborSet G u)}) = ⟨v, hv⟩) ▸ hxJ,
          fun hvJ ↦ ⟨v, hv, hvJ, rfl⟩⟩
      simp only [hmem]

noncomputable def slackSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Set ℝ :=
  {δ ∈ Set.Icc (0 : ℝ) 1 |
    ∀ w : V → ℝ, (∀ v : V, 0 < w v) →
      ∃ p : (PM1011ShearerGraph.indepSets G) → ℝ, ProbabilityTheory.IsProbDist p ∧
        ∀ v : V, shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) - δ ≤
          (PM1011ShearerGraph.indepVertexProb G) p v}

lemma one_mem_slackSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 : ℝ) ∈ slackSet G := by
  classical
  refine ⟨⟨zero_le_one, le_rfl⟩, fun w _ ↦ ?_⟩
  let I₀ : (PM1011ShearerGraph.indepSets G) := ⟨∅, (PM1011ShearerGraph.empty_mem_indepSets G)⟩
  refine ⟨Pi.single I₀ 1, ProbabilityTheory.isProbDist_pi_single I₀, fun v ↦ ?_⟩
  have hf : shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) - 1 ≤ 0 := by
    linarith [shearerFunc_le_one ((∑ u ∈ G.neighborFinset v, w u) / w v)]
  exact hf.trans ((PM1011ShearerGraph.indepVertexProb_nonneg (G := G))
    (ProbabilityTheory.isProbDist_pi_single I₀).nonneg v)

lemma isCompact_probDistSet {X : Type*} [Fintype X] :
    IsCompact {p : X → ℝ | ProbabilityTheory.IsProbDist p} := by
  have heq : {p : X → ℝ | ProbabilityTheory.IsProbDist p} =
      Set.Icc (0 : X → ℝ) 1 ∩ {p : X → ℝ | ∑ x : X, p x = 1} := by
    ext p
    simp only [Set.mem_ofPred_eq, ProbabilityTheory.isProbDist_iff, Set.mem_inter_iff,
      Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨⟨h0, fun x ↦ ?_⟩, h1⟩, fun ⟨⟨h0, _⟩, h1⟩ ↦ ⟨h0, h1⟩⟩
    exact (ProbabilityTheory.isProbDist_iff.mpr ⟨h0, h1⟩).le_one x
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

lemma isCompact_slackSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsCompact (slackSet G) := by
  classical
  let Kw (w : V → ℝ) : Set ℝ :=
    {δ ∈ Set.Icc (0 : ℝ) 1 |
      ∃ p : (PM1011ShearerGraph.indepSets G) → ℝ, ProbabilityTheory.IsProbDist p ∧
        ∀ v : V, shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) - δ ≤
          (PM1011ShearerGraph.indepVertexProb G) p v}
  have hKw_closed (w : V → ℝ) : IsClosed (Kw w) := by
    let Sw : Set (((PM1011ShearerGraph.indepSets G) → ℝ) × ℝ) :=
      ({p : (PM1011ShearerGraph.indepSets G) → ℝ | ProbabilityTheory.IsProbDist p} ×ˢ Set.Icc (0 : ℝ) 1) ∩
        ⋂ v : V, {q : ((PM1011ShearerGraph.indepSets G) → ℝ) × ℝ |
          shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) - q.2 ≤
            (PM1011ShearerGraph.indepVertexProb G) q.1 v}
    have hcont_prob (v : V) : Continuous (fun q : ((PM1011ShearerGraph.indepSets G) → ℝ) × ℝ ↦
        (PM1011ShearerGraph.indepVertexProb G) q.1 v) := by
      have hfn : (fun q : ((PM1011ShearerGraph.indepSets G) → ℝ) × ℝ ↦ (PM1011ShearerGraph.indepVertexProb G) q.1 v) =
          fun q ↦ ∑ I ∈ Finset.univ.filter (fun I : (PM1011ShearerGraph.indepSets G) ↦ v ∈ I.1), q.1 I := by
        ext q
        rw [(PM1011ShearerGraph.indepVertexProb_def G) q.1 v, Finset.sum_filter]
      rw [hfn]
      fun_prop
    have hSw_compact : IsCompact Sw :=
      (isCompact_probDistSet.prod isCompact_Icc).inter_right <|
        isClosed_iInter fun v ↦ isClosed_le (continuous_const.sub continuous_snd) (hcont_prob v)
    have himg : Prod.snd '' Sw = Kw w := by
      ext δ
      simp only [Sw, Kw, Set.mem_image, Prod.exists, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_ofPred_eq, Set.mem_iInter, exists_eq_right]
      tauto
    rw [← himg]
    exact (hSw_compact.image continuous_snd).isClosed
  have heq : slackSet G =
      Set.Icc (0 : ℝ) 1 ∩ ⋂ w : {w : V → ℝ // ∀ v : V, 0 < w v}, Kw w.1 := by
    ext δ
    simp only [slackSet, Kw, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    refine ⟨fun ⟨hIcc, hall⟩ ↦ ⟨hIcc, fun w hw ↦ ⟨hIcc, hall w hw⟩⟩,
      fun ⟨hIcc, hall⟩ ↦ ⟨hIcc, fun w hw ↦ (hall w hw).2⟩⟩
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_iInter fun w ↦ hKw_closed w.1)

lemma jensen_shearer_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w w' : V → ℝ}
    (hw : ∀ u : V, 0 < w u) (hsum : ∑ u : V, w u = 1) (hw' : ∀ u : V, 0 < w' u)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (v : V) :
    let sv : ℝ := w v + ∑ y ∈ G.neighborFinset v, w y
    let Fv : Finset V := Finset.univ.filter fun x ↦ x ≠ v ∧ ¬ G.Adj v x
    (1 - ε * sv) *
        shearerFunc
          (((1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) +
              ∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) /
            (w' v * (1 - ε * sv))) ≤
      (1 - ε) * shearerFunc ((∑ y ∈ G.neighborFinset v, w' y) / w' v) +
        ∑ x ∈ Fv, ε * w x *
          shearerFunc
            ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v) := by
  intro sv Fv
  have hsv_le : sv ≤ 1 := closed_neighbor_weight_le_one G hw hsum v
  have hS_pos : 0 < 1 - ε * sv := by
    have hmul : ε * sv ≤ ε := mul_le_of_le_one_right hε0 hsv_le
    linarith
  set S : ℝ := 1 - ε * sv
  have hFv_sum : ∑ x ∈ Fv, w x = 1 - sv := sum_outside_closedNeighbor_eq G hsum v
  let T : Finset (Option V) := insert none (Fv.map ⟨Option.some, Option.some_injective V⟩)
  have hnone_notMem : (none : Option V) ∉ Fv.map ⟨Option.some, Option.some_injective V⟩ := by simp
  let wt : Option V → ℝ
    | none => (1 - ε) / S
    | some x => (ε * w x) / S
  let pt : Option V → ℝ
    | none => (∑ y ∈ G.neighborFinset v, w' y) / w' v
    | some x => (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v
  have hwt_nonneg : ∀ o ∈ T, 0 ≤ wt o := by
    rintro (_ | x) _
    · exact div_nonneg (sub_nonneg.mpr hε1.le) hS_pos.le
    · exact div_nonneg (mul_nonneg hε0 (hw x).le) hS_pos.le
  have hwt_sum : ∑ o ∈ T, wt o = 1 := by
    rw [Finset.sum_insert hnone_notMem, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk, wt]
    rw [← Finset.sum_div, ← add_div, ← Finset.mul_sum, hFv_sum]
    have hnum : (1 - ε) + ε * (1 - sv) = S := by simp only [S]; ring
    rw [hnum, div_self hS_pos.ne']
  have hpt_mem : ∀ o ∈ T, pt o ∈ Set.Ici (0 : ℝ) := by
    rintro (_ | x) _
    · exact div_nonneg (Finset.sum_nonneg fun y _ ↦ (hw' y).le) (hw' v).le
    · exact div_nonneg (Finset.sum_nonneg fun y _ ↦ (hw' y).le) (hw' v).le
  have hjensen := convexOn_shearerFunc.map_sum_le hwt_nonneg hwt_sum hpt_mem
  rw [Finset.sum_insert hnone_notMem, Finset.sum_map,
    Finset.sum_insert hnone_notMem, Finset.sum_map] at hjensen
  dsimp only [Function.Embedding.coeFn_mk, wt, pt, smul_eq_mul] at hjensen
  have harg :
      (1 - ε) / S * ((∑ y ∈ G.neighborFinset v, w' y) / w' v) +
          ∑ x ∈ Fv, ε * w x / S *
            ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v) =
        ((1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) +
            ∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) /
          (w' v * S) := by
    have h1 :
        (1 - ε) / S * ((∑ y ∈ G.neighborFinset v, w' y) / w' v) =
          (1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) / (w' v * S) := by
      rw [div_mul_div_comm, mul_comm S (w' v)]
    have h2 :
        (∑ x ∈ Fv, ε * w x / S *
            ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v)) =
          (∑ x ∈ Fv, ε * w x *
            (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) / (w' v * S) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [div_mul_div_comm, mul_comm S (w' v)]
    rw [h1, h2, add_div]
  rw [harg] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hS_pos.le
  have hrhs :
      S * ((1 - ε) / S * shearerFunc ((∑ y ∈ G.neighborFinset v, w' y) / w' v) +
          ∑ x ∈ Fv, ε * w x / S *
            shearerFunc
              ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v)) =
        (1 - ε) * shearerFunc ((∑ y ∈ G.neighborFinset v, w' y) / w' v) +
          ∑ x ∈ Fv, ε * w x *
            shearerFunc
              ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v) := by
    have hS_ne : S ≠ 0 := hS_pos.ne'
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hS_ne, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hS_ne]
  rwa [hrhs] at hmul

lemma card_deleteClosedNeighborhood_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) [Fintype {x : V // x ∉ (PM1011ShearerGraph.closedNeighborSet G u)}] :
    Fintype.card {x : V // x ∉ (PM1011ShearerGraph.closedNeighborSet G u)} < Fintype.card V := by
  classical
  rw [← Finset.card_univ, ← Finset.card_univ (α := V),
    ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
  intro hEq
  have hu_mem : u ∈ (Finset.univ : Finset {x : V // x ∉ (PM1011ShearerGraph.closedNeighborSet G u)}).map
      ⟨Subtype.val, Subtype.val_injective⟩ := hEq ▸ Finset.mem_univ u
  obtain ⟨x, _, hxu⟩ := Finset.mem_map.mp hu_mem
  have hx_eq : x.1 = u := hxu
  exact x.2 (hx_eq.symm ▸ (PM1011ShearerGraph.self_mem_closedNeighborSet G) u)

lemma exists_mixed_indepProb_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    {w : V → ℝ} (hw : ∀ u : V, 0 < w u) (hsum : ∑ u : V, w u = 1)
    {ε δ₀ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (h_base : ∃ p : (PM1011ShearerGraph.indepSets G) → ℝ, ProbabilityTheory.IsProbDist p ∧
      ∀ v : V,
        shearerFunc
            ((∑ y ∈ G.neighborFinset v,
                w y * Real.exp (ε * ∑ z ∈ G.neighborFinset y, w z)) /
              (w v * Real.exp (ε * ∑ z ∈ G.neighborFinset v, w z))) - δ₀ ≤
          (PM1011ShearerGraph.indepVertexProb G) p v)
    (h_ind : ∀ (u : V) [Fintype {x : V // x ∉ (PM1011ShearerGraph.closedNeighborSet G u)}],
      ∃ q : (PM1011ShearerGraph.indepSets (PM1011ShearerGraph.deleteClosedNeighborhood G u)) → ℝ,
        ProbabilityTheory.IsProbDist q ∧
          ∀ v : {x : V // x ∉ (PM1011ShearerGraph.closedNeighborSet G u)},
            shearerFunc
                ((∑ y ∈ ((PM1011ShearerGraph.deleteClosedNeighborhood G u)).neighborFinset v,
                    w y.1 * Real.exp (ε * ∑ z ∈ G.neighborFinset y.1, w z)) /
                  (w v.1 * Real.exp (ε * ∑ z ∈ G.neighborFinset v.1, w z))) ≤
              (PM1011ShearerGraph.indepVertexProb (PM1011ShearerGraph.deleteClosedNeighborhood G u)) q v) :
    ∃ p' : (PM1011ShearerGraph.indepSets G) → ℝ, ProbabilityTheory.IsProbDist p' ∧
      ∀ v : V,
        shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) -
            ((1 - ε) * δ₀ + 3 * ε ^ 2) ≤
          (PM1011ShearerGraph.indepVertexProb G) p' v := by
  classical
  let w' : V → ℝ := fun u ↦ w u * Real.exp (ε * ∑ z ∈ G.neighborFinset u, w z)
  have hw' (u : V) : 0 < w' u := mul_pos (hw u) (Real.exp_pos _)
  obtain ⟨p, hp, hp_cov⟩ := h_base
  choose pu hpu hpu_cov using fun u ↦ h_ind u
  let p' : (PM1011ShearerGraph.indepSets G) → ℝ := fun I ↦
    (1 - ε) * p I + ε * ∑ u : V, w u * pushDist (liftClosedNeighborIndep G u) (pu u) I
  have hp'_dist : ProbabilityTheory.IsProbDist p' := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun I ↦ ?_, ?_⟩
    · refine add_nonneg (mul_nonneg (sub_nonneg.mpr hε1.le) (hp.nonneg I))
        (mul_nonneg hε0 (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw u).le ?_))
      exact pushDist_nonneg _ (hpu u).nonneg I
    · dsimp only [p']
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq_one, ← Finset.mul_sum,
        Finset.sum_comm]
      have hinner :
          (∑ x : V, ∑ I : (PM1011ShearerGraph.indepSets G),
              w x * pushDist (liftClosedNeighborIndep G x) (pu x) I) = 1 := by
        calc
          (∑ x : V, ∑ I : (PM1011ShearerGraph.indepSets G),
              w x * pushDist (liftClosedNeighborIndep G x) (pu x) I)
              = ∑ x : V, w x * ∑ I : (PM1011ShearerGraph.indepSets G),
                  pushDist (liftClosedNeighborIndep G x) (pu x) I :=
                Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
          _ = ∑ x : V, w x * 1 :=
                Finset.sum_congr rfl fun x _ ↦ by rw [sum_pushDist, (hpu x).sum_eq_one]
          _ = 1 := by simpa using hsum
      rw [hinner]
      ring
  refine ⟨p', hp'_dist, fun v ↦ ?_⟩
  let indProb : V → ℝ := fun x ↦
    if hv : v ∉ (PM1011ShearerGraph.closedNeighborSet G x) then
      (PM1011ShearerGraph.indepVertexProb (PM1011ShearerGraph.deleteClosedNeighborhood G x)) (pu x) ⟨v, hv⟩
    else 0
  let Fv : Finset V := Finset.univ.filter fun x ↦ x ≠ v ∧ ¬ G.Adj v x
  have hexpand :
      (PM1011ShearerGraph.indepVertexProb G) p' v =
        (1 - ε) * (PM1011ShearerGraph.indepVertexProb G) p v + ε * w v + ∑ x ∈ Fv, ε * w x * indProb x := by
    have hlin :
        (PM1011ShearerGraph.indepVertexProb G) p' v =
          (1 - ε) * (PM1011ShearerGraph.indepVertexProb G) p v +
            ε * ∑ x : V, w x *
              (PM1011ShearerGraph.indepVertexProb G) (pushDist (liftClosedNeighborIndep G x) (pu x)) v := by
      rw [(PM1011ShearerGraph.indepVertexProb_def G), (PM1011ShearerGraph.indepVertexProb_def G)]
      dsimp only [p']
      have hite (I : (PM1011ShearerGraph.indepSets G)) :
          (if v ∈ I.1 then
            (1 - ε) * p I +
              ε * ∑ x : V, w x * pushDist (liftClosedNeighborIndep G x) (pu x) I
          else 0) =
            (1 - ε) * (if v ∈ I.1 then p I else 0) +
              ε * ∑ x : V, w x *
                (if v ∈ I.1 then pushDist (liftClosedNeighborIndep G x) (pu x) I else 0) := by
        split_ifs with hvI
        · rfl
        · simp
      simp_rw [hite]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      congr 2
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum, (PM1011ShearerGraph.indepVertexProb_def G)]
    have hsplit :
        ∑ x : V, w x * (PM1011ShearerGraph.indepVertexProb G) (pushDist (liftClosedNeighborIndep G x) (pu x)) v =
          w v + ∑ x ∈ Fv, w x * indProb x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      congr 1
      · rw [indepVertexProb_pushDist_lift G v (hpu v) v]
        simp
      · rw [← Finset.sum_subset (s₁ := Fv) (s₂ := Finset.univ.erase v)]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxv : v ≠ x := (Finset.mem_filter.mp hx).2.1.symm
          rw [indepVertexProb_pushDist_lift G x (hpu x) v]
          simp only [hxv, ↓reduceIte, indProb]
        · intro x hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩
        · intro x hx hnotFv
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hadj_vx : G.Adj v x := by
            by_contra hnvx
            exact hnotFv (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, hnvx⟩)
          have hv_in : ¬ (v ∉ (PM1011ShearerGraph.closedNeighborSet G x)) :=
            not_not.mpr (((PM1011ShearerGraph.mem_closedNeighborSet G) x v).mpr (Or.inr hadj_vx.symm))
          rw [indepVertexProb_pushDist_lift G x (hpu x) v]
          simp only [hxv.symm, ↓reduceIte, hv_in, ↓reduceDIte, mul_zero]
    rw [hlin, hsplit, mul_add, Finset.mul_sum]
    rw [← add_assoc]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hind_sum_ge :
      ∑ x ∈ Fv, ε * w x *
          shearerFunc
            ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v) ≤
        ∑ x ∈ Fv, ε * w x * indProb x := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    obtain ⟨hxv, hnvx⟩ := (Finset.mem_filter.mp hx).2
    have hvx : v ∉ (PM1011ShearerGraph.closedNeighborSet G x) := by
      rw [PM1011ShearerGraph.mem_closedNeighborSet, not_or]
      exact ⟨hxv.symm, fun h ↦ hnvx h.symm⟩
    have hcov_x := hpu_cov x ⟨v, hvx⟩
    rw [sum_neighborFinset_deleteClosedNeighborhood G x hvx w'] at hcov_x
    simp only [indProb, hvx]
    exact mul_le_mul_of_nonneg_left hcov_x (mul_nonneg hε0 (hw x).le)
  have hp_mul := mul_le_mul_of_nonneg_left (hp_cov v) (sub_nonneg.mpr hε1.le)
  have hjensen := jensen_shearer_step G hw hsum hw' hε0 hε1 v
  have hratio := weighted_neighborhood_ratio_le hG hw hsum hε0 hε1 v
  set sv : ℝ := w v + ∑ y ∈ G.neighborFinset v, w y
  have hsv_le : sv ≤ 1 := closed_neighbor_weight_le_one G hw hsum v
  have hS_pos : 0 < 1 - ε * sv := by
    have hmul : ε * sv ≤ ε := mul_le_of_le_one_right hε0 hsv_le
    linarith
  have harg_nonneg :
      0 ≤ ((1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) +
          ∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) /
        (w' v * (1 - ε * sv)) := by
    refine div_nonneg (add_nonneg ?_ ?_) (mul_nonneg (hw' v).le hS_pos.le)
    · exact mul_nonneg (sub_nonneg.mpr hε1.le) (Finset.sum_nonneg fun y _ ↦ (hw' y).le)
    · exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (mul_nonneg hε0 (hw x).le)
        (Finset.sum_nonneg fun y _ ↦ (hw' y).le)
  have hanti := mul_le_mul_of_nonneg_left
    (antitoneOn_shearerFunc harg_nonneg
      (mul_nonneg
        (div_nonneg (Finset.sum_nonneg fun y _ ↦ (hw y).le) (hw v).le)
        (Real.exp_pos _).le) hratio)
    hS_pos.le
  have hstep := shearerFunc_step_lower_bound (hw v)
    (Finset.sum_nonneg fun y _ ↦ (hw y).le) hsv_le hε0 hε1
  linarith

universe u

theorem exists_indepProb_ge_shearerFunc_weighted
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v : V, 0 < w v) :
    ∃ p : (PM1011ShearerGraph.indepSets G) → ℝ, ProbabilityTheory.IsProbDist p ∧
      ∀ v : V, shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) ≤
        (PM1011ShearerGraph.indepVertexProb G) p v := by
  suffices hind : ∀ (n : ℕ) {W : Type u} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj],
      Fintype.card W = n → H.CliqueFree 3 → ∀ {w : W → ℝ}, (∀ v : W, 0 < w v) →
        ∃ p : (PM1011ShearerGraph.indepSets H) → ℝ, ProbabilityTheory.IsProbDist p ∧
          ∀ v : W, shearerFunc ((∑ u ∈ H.neighborFinset v, w u) / w v) ≤
            (PM1011ShearerGraph.indepVertexProb H) p v from
    hind (Fintype.card V) rfl hG hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hn hH w hw
    classical
    rcases eq_or_ne n 0 with rfl | hn0
    · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
      let I₀ : (PM1011ShearerGraph.indepSets H) := ⟨∅, (PM1011ShearerGraph.empty_mem_indepSets H)⟩
      exact ⟨Pi.single I₀ 1, ProbabilityTheory.isProbDist_pi_single I₀, fun v ↦ isEmptyElim v⟩
    rcases eq_or_ne n 1 with rfl | hn1
    · obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hn
      let I₀ : (PM1011ShearerGraph.indepSets H) := ⟨{v₀}, (PM1011ShearerGraph.singleton_mem_indepSets H) v₀⟩
      refine ⟨Pi.single I₀ 1, ProbabilityTheory.isProbDist_pi_single I₀, fun v ↦ ?_⟩
      obtain rfl : v = v₀ := hv₀ v
      have hempty : H.neighborFinset v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        exact ((H.mem_neighborFinset v u).mp hu).ne (hv₀ u).symm
      rw [hempty, Finset.sum_empty, zero_div, shearerFunc_zero, (PM1011ShearerGraph.indepVertexProb_def H),
        Finset.sum_eq_single I₀]
      · simp [I₀]
      · intro I _ hne
        simp [Pi.single_eq_of_ne hne]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ I₀))
    have hn2 : 2 ≤ n := by omega
    have : Nonempty W := Fintype.card_pos_iff.mp (by linarith)
    obtain ⟨δ₀, hδ₀_mem, hδ₀_min⟩ :=
      (isCompact_slackSet H).exists_isLeast ⟨1, one_mem_slackSet H⟩
    have hδ₀_zero : δ₀ = 0 := by
      by_contra hne0
      have hδ₀_pos : 0 < δ₀ := lt_of_le_of_ne hδ₀_mem.1.1 (Ne.symm hne0)
      have hδ₀_le_one : δ₀ ≤ 1 := hδ₀_mem.1.2
      let ε : ℝ := δ₀ / 6
      let δ : ℝ := δ₀ - δ₀ ^ 2 / 12
      have hε_pos : 0 < ε := by dsimp [ε]; linarith
      have hε_lt_one : ε < 1 := by dsimp [ε]; linarith
      have hδ_lt_δ₀ : δ < δ₀ := by dsimp [δ]; nlinarith
      have hδ_Icc : δ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩ <;> dsimp [δ] <;> nlinarith
      have hδ_notMem : δ ∉ slackSet H := fun hmem ↦ (hδ₀_min hmem).not_gt hδ_lt_δ₀
      simp only [slackSet, Set.mem_ofPred_eq, hδ_Icc, true_and] at hδ_notMem
      push Not at hδ_notMem
      obtain ⟨w₀, hw₀, hno_dist⟩ := hδ_notMem
      let S₀ : ℝ := ∑ u : W, w₀ u
      have hS₀_pos : 0 < S₀ := Finset.sum_pos (fun u _ ↦ hw₀ u) Finset.univ_nonempty
      let wn : W → ℝ := fun u ↦ w₀ u / S₀
      have hwn_pos (u : W) : 0 < wn u := div_pos (hw₀ u) hS₀_pos
      have hwn_sum : ∑ u : W, wn u = 1 := by
        dsimp only [wn]
        rw [← Finset.sum_div, div_self hS₀_pos.ne']
      have hwn_ratio (v : W) :
          (∑ u ∈ H.neighborFinset v, wn u) / wn v =
            (∑ u ∈ H.neighborFinset v, w₀ u) / w₀ v := by
        dsimp only [wn]
        rw [← Finset.sum_div, div_div_div_cancel_right₀ hS₀_pos.ne']
      obtain ⟨p', hp'_dist, hp'_cov⟩ :=
        exists_mixed_indepProb_ge hH hwn_pos hwn_sum (δ₀ := δ₀) hε_pos.le hε_lt_one
          (hδ₀_mem.2 (fun u ↦ wn u * Real.exp (ε * ∑ z ∈ H.neighborFinset u, wn z))
            fun u ↦ mul_pos (hwn_pos u) (Real.exp_pos _))
          (fun u _ ↦ by
            have hlt : Fintype.card {x : W // x ∉ (PM1011ShearerGraph.closedNeighborSet H u)} < n := by
              rw [← hn]
              exact card_deleteClosedNeighborhood_lt H u
            have hH_u : ((PM1011ShearerGraph.deleteClosedNeighborhood H u)).CliqueFree 3 :=
              hH.comap (Embedding.induce _).isContained
            exact ih _ hlt rfl hH_u (fun v ↦ mul_pos (hwn_pos v.1) (Real.exp_pos _)))
      obtain ⟨v, hv_viol⟩ := hno_dist p' hp'_dist
      rw [← hwn_ratio v] at hv_viol
      have hδ_eq : (1 - ε) * δ₀ + 3 * ε ^ 2 = δ := by
        dsimp [ε, δ]
        ring
      linarith [hv_viol, hp'_cov v, hδ_eq]
    rw [hδ₀_zero] at hδ₀_mem
    obtain ⟨p, hp, hcov⟩ := hδ₀_mem.2 w hw
    exact ⟨p, hp, fun v ↦ by simpa using hcov v⟩

end WeightedShearerProof
end Papers.arxiv_2501_00567

open Filter SimpleGraph
open scoped BigOperators Topology

namespace Papers.arxiv_2501_00567

section LocalShearerBound

theorem exists_indepProb_ge_shearerFunc_degree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) :
    ∃ p : (PM1011ShearerGraph.indepSets G) → ℝ, ProbabilityTheory.IsProbDist p ∧
      ∀ v : V, shearerFunc (G.degree v) ≤ (PM1011ShearerGraph.indepVertexProb G) p v := by
  obtain ⟨p, hp, hcov⟩ :=
    exists_indepProb_ge_shearerFunc_weighted hcf (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  refine ⟨p, hp, fun v ↦ ?_⟩
  have hratio : (∑ _u ∈ G.neighborFinset v, (1 : ℝ)) / 1 = (G.degree v : ℝ) := by
    simp [G.card_neighborFinset_eq_degree v]
  simpa [hratio] using hcov v

theorem exists_indepProb_local_shearer_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 → ∃ p : (PM1011ShearerGraph.indepSets G) → ℝ, ProbabilityTheory.IsProbDist p ∧
        ∀ v : V, D ≤ G.degree v →
          (1 - ε) * (Real.log (G.degree v) / (G.degree v : ℝ)) ≤ (PM1011ShearerGraph.indepVertexProb G) p v := by
  have hlt : 1 - ε < 1 := by linarith
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp tendsto_shearerFunc_div_log_div).1 (1 - ε) hlt)
  refine ⟨max 2 (Nat.ceil X₀), le_max_left 2 _, fun {V} _ G _ hcf ↦ ?_⟩
  obtain ⟨p, hp, hcov⟩ := exists_indepProb_ge_shearerFunc_degree hcf
  refine ⟨p, hp, fun v hv ↦ ?_⟩
  have hv2 : (2 : ℝ) ≤ (G.degree v : ℝ) := by
    exact_mod_cast (le_max_left 2 (Nat.ceil X₀)).trans hv
  have hvX₀ : X₀ ≤ (G.degree v : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_right 2 (Nat.ceil X₀)).trans hv)
  have hlog_pos : 0 < Real.log (G.degree v : ℝ) := Real.log_pos (by linarith)
  have hdeg_pos : (0 : ℝ) < (G.degree v : ℝ) := by linarith
  have hq_pos : 0 < Real.log (G.degree v : ℝ) / (G.degree v : ℝ) := div_pos hlog_pos hdeg_pos
  have hratio : 1 - ε ≤ shearerFunc (G.degree v : ℝ) /
      (Real.log (G.degree v : ℝ) / (G.degree v : ℝ)) := (hX₀ (G.degree v : ℝ) hvX₀).le
  have hmul : (1 - ε) * (Real.log (G.degree v : ℝ) / (G.degree v : ℝ)) ≤
      shearerFunc (G.degree v : ℝ) := by
    calc
      (1 - ε) * (Real.log (G.degree v : ℝ) / (G.degree v : ℝ))
          ≤ (shearerFunc (G.degree v : ℝ) /
              (Real.log (G.degree v : ℝ) / (G.degree v : ℝ))) *
            (Real.log (G.degree v : ℝ) / (G.degree v : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio hq_pos.le
      _ = shearerFunc (G.degree v : ℝ) := div_mul_cancel₀ _ hq_pos.ne'
  exact hmul.trans (hcov v)
end LocalShearerBound
end Papers.arxiv_2501_00567
end PM1011VendorShearer

end ProofMeshHelpers
end ProofMesh.Node_p1011_pm_high_rich_walk_slack_20261209_v1
