import Conjectures.Erdos.P1017.Part002
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- TupleSampling
section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Erdos1017.FiniteArity
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
theorem measurePreserving_subtuple {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ↪ κ) :
    MeasurePreserving (fun v : κ → Ω => fun i => v (e i))
      (Measure.pi (fun _ : κ => μ)) (Measure.pi (fun _ : ι => μ)) := by
  have hind : iIndepFun (fun i (v : κ → Ω) => v i) (Measure.pi (fun _ : κ => μ)) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hind' := hind.precomp e.injective
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (e i)), ?_⟩
  rw [iIndepFun.map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable) hind']
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : κ => μ) (e i)).map_eq
theorem ae_all_subtuples (N n : ℕ) (P : ∀ r : ℕ, (Fin r → Ω) → Prop)
    (hP : ∀ r, r ≤ N → ∀ᵐ v ∂Measure.pi (fun _ : Fin r => μ), P r v) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      ∀ r, r ≤ N → ∀ e : Fin r ↪ Fin n, P r (fun i => v (e i)) := by
  apply ae_all_iff.mpr
  intro r
  apply ae_all_iff.mpr
  intro hr
  apply ae_all_iff.mpr
  intro e
  exact (measurePreserving_subtuple μ e).quasiMeasurePreserving.ae (hP r hr)
def TupleClique {n : ℕ} (A : Ω → Ω → Bool) (v : Fin n → Ω) : Prop :=
  ∀ i j, i ≠ j → A (v i) (v j) = true
def tupleCharge {n : ℕ} (Y : Ω → Ω → ℝ) (v : Fin n → Ω) : ℝ :=
  pairCharge Finset.univ (fun i j => if i = j then 0 else Y (v i) (v j))
def FeasibleOrder (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (n : ℕ) : Prop :=
  ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), TupleClique A v → tupleCharge Y v ≤ 1
omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem tupleCharge_small {n : ℕ} (hn : n ≤ 1) (Y : Ω → Ω → ℝ) (v : Fin n → Ω) :
    tupleCharge Y v = 0 := by
  unfold tupleCharge
  rw [pairCharge_eq_sum_pairs _ _ (by intro i; simp)]
  have he : (Finset.univ : Finset (Fin n)).powersetCard 2 = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using (show n < 2 by omega))
  rw [he, Finset.sum_empty]
omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem TupleClique.subtuple {n r : ℕ} {A : Ω → Ω → Bool} {v : Fin n → Ω}
    (hv : TupleClique A v) (e : Fin r ↪ Fin n) : TupleClique A (fun i => v (e i)) := by
  intro i j hij
  exact hv (e i) (e j) (fun heq => hij (e.injective heq))
omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem tupleCharge_subtuple {n r : ℕ} (Y : Ω → Ω → ℝ) (v : Fin n → Ω) (e : Fin r ↪ Fin n) :
    tupleCharge Y (fun i => v (e i)) =
      pairCharge (Finset.univ.map e) (fun i j => if i = j then 0 else Y (v i) (v j)) := by
  rw [pairCharge_map]
  unfold tupleCharge
  congr 1
  funext i j
  simp only [e.injective.eq_iff]
theorem ae_small_subsets (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (N n : ℕ)
    (hcap : ∀ r, 2 ≤ r → r ≤ N → FeasibleOrder μ A Y r) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), TupleClique A v →
      ∀ S : Finset (Fin n), S.card ≤ N →
        pairCharge S (fun i j => if i = j then 0 else Y (v i) (v j)) ≤ 1 := by
  have htests : ∀ r, r ≤ N → ∀ᵐ v ∂Measure.pi (fun _ : Fin r => μ),
      TupleClique A v → tupleCharge Y v ≤ 1 := by
    intro r hr
    by_cases h2 : 2 ≤ r
    · exact hcap r h2 hr
    · exact Filter.Eventually.of_forall (fun v _ => by
        rw [tupleCharge_small (by omega) Y v]
        norm_num)
  have hsub := ae_all_subtuples μ N n (fun r v => TupleClique A v → tupleCharge Y v ≤ 1) htests
  filter_upwards [hsub] with v hv hclique S hS
  let e := (S.orderEmbOfFin rfl).toEmbedding
  have ht := hv S.card hS e (hclique.subtuple e)
  rw [tupleCharge_subtuple, Finset.map_orderEmbOfFin_univ S rfl] at ht
  exact ht
theorem ae_root_sections (k : ℕ) (P : (Fin (k + 1) → Ω) → Prop)
    (hP : ∀ᵐ v ∂Measure.pi (fun _ : Fin (k + 1) => μ), P v) :
    ∀ᵐ x ∂μ, ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ), P (Fin.cons x v) := by
  have hmp := MeasurePreserving.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Ω) 0)
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0)
  have hp := hmp.quasiMeasurePreserving.ae hP
  have hcons : ∀ᵐ p ∂μ.prod (Measure.pi (fun _ : Fin k => μ)), P (Fin.cons p.1 p.2) := by
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using hp
  exact Measure.ae_ae_of_ae_prod hcons
theorem measurePreserving_pair {ι : Type*} [Fintype ι] (i j : ι) (hij : i ≠ j) :
    MeasurePreserving (fun v : ι → Ω => (v i, v j))
      (Measure.pi (fun _ : ι => μ)) (μ.prod μ) := by
  have hind : iIndepFun (fun i (v : ι → Ω) => v i) (Measure.pi (fun _ : ι => μ)) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  rw [(hind.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval (fun _ : ι => μ) i).map_eq,
    (measurePreserving_eval (fun _ : ι => μ) j).map_eq]
theorem ae_all_pairs (n : ℕ) (P : Ω × Ω → Prop) (hP : ∀ᵐ z ∂μ.prod μ, P z) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), ∀ i j, i ≠ j → P (v i, v j) := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro hij
  exact (measurePreserving_pair μ i j hij).quasiMeasurePreserving.ae hP
omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem TupleClique.cons {n : ℕ} {A : Ω → Ω → Bool} {v : Fin n → Ω} (x : Ω)
    (hv : TupleClique A v) (hl : ∀ i, A x (v i) = true) (hr : ∀ i, A (v i) x = true) :
    TupleClique A (Fin.cons x v) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => simpa using hl j
  | succ i =>
    cases j using Fin.cases with
    | zero => simpa using hr i
    | succ j =>
      exact hv i j (fun h => hij (congrArg Fin.succ h))
omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem tupleCharge_cons {n : ℕ} (Y : Ω → Ω → ℝ) (x : Ω) (v : Fin n → Ω)
    (hsym : ∀ i, Y (v i) x = Y x (v i)) :
    tupleCharge Y (Fin.cons x v) = (∑ i, Y x (v i)) + tupleCharge Y v := by
  have hzero (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  unfold tupleCharge pairCharge crossSum
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hzero,
    Fin.succ_ne_zero, Fin.succ_inj, ite_true, ite_false, zero_add]
  simp only [hsym, Finset.sum_add_distrib]
  ring
end Erdos1017.FiniteArity
end
end
-- CappedSubcliqueTests
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.CappedModel
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem measurePreserving_select {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : κ → Measure C) [∀ i, IsProbabilityMeasure (ρ i)] (e : ι ↪ κ) :
    MeasurePreserving (fun c : κ → C => fun i => c (e i))
      (Measure.pi ρ) (Measure.pi (fun i => ρ (e i))) := by
  have hind : iIndepFun (fun i (c : κ → C) => c i) (Measure.pi ρ) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have he := hind.precomp e.injective
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (e i)), ?_⟩
  rw [iIndepFun.map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable) he]
  congr 1
  funext i
  exact (measurePreserving_eval ρ (e i)).map_eq
def pairEmbedding {k n : ℕ} (e : Fin k ↪o Fin n) : CliquePair k ↪ CliquePair n where
  toFun p := ⟨(e p.val.1, e p.val.2), e.strictMono p.property⟩
  inj' := by
    intro p q hpq
    apply Subtype.ext
    exact Prod.ext (e.injective (congrArg (fun p : CliquePair n => p.val.1) hpq))
      (e.injective (congrArg (fun p : CliquePair n => p.val.2) hpq))
omit [IsProbabilityMeasure μ] in
theorem measurePreserving_cliqueRestriction (W : Model Ω μ) {n k : ℕ}
    (x : Fin n → Ω) (e : Fin k ↪o Fin n) :
    MeasurePreserving (fun c : CliquePair n → CappedColor =>
      fun p => c (pairEmbedding e p)) (cliqueLaw W x) (cliqueLaw W (fun i => x (e i))) :=
  measurePreserving_select (fun p : CliquePair n => W.kernel (x p.val.1, x p.val.2))
    (pairEmbedding e)
theorem ae_all_subclique_tests (W : Model Ω μ) {r : ℕ} (hW : Feasible r W) (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ᵐ c ∂cliqueLaw W x,
      ∀ k, 2 ≤ k → k ≤ r → ∀ e : Fin k ↪o Fin n,
        violation (fun p => c (pairEmbedding e p)) = 0 := by
  simp only [ae_all_iff]
  intro k hk hkr e
  have hv := (FiniteArity.measurePreserving_subtuple μ e.toEmbedding).quasiMeasurePreserving.ae
    (hW k hk hkr)
  filter_upwards [hv] with x hx
  exact (measurePreserving_cliqueRestriction W x e).quasiMeasurePreserving.ae hx
end Erdos1017.CappedModel
end
end
-- FinitePrimal
section
open Set
open scoped BigOperators Topology
namespace Erdos1017.FinitePrimal
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
def moment (a : ι → E) (w : ι → ℝ) : E := ∑ i, w i • a i
def cost (w : ι → ℝ) : ℝ := ∑ i, w i
def Feasible (a : ι → E) (b : E) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ moment a w = b
theorem coordinate_le_cost {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) :
    w i ≤ cost w := by
  exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
theorem exists_optimal (a : ι → E) (b : E) (w₀ : ι → ℝ)
    (hw₀ : Feasible a b w₀) :
    ∃ w, Feasible a b w ∧ cost w ≤ cost w₀ ∧
      ∀ v, Feasible a b v → cost w ≤ cost v := by
  let K : Set (ι → ℝ) := Icc 0 (fun _ => cost w₀) ∩ {w | moment a w = b}
  have hcontinuous : Continuous (moment a) := by unfold moment; fun_prop
  have hcompact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_eq hcontinuous continuous_const)
  have hmem {w : ι → ℝ} (hw : Feasible a b w) (hc : cost w ≤ cost w₀) : w ∈ K := by
    exact ⟨⟨hw.1, fun i => (coordinate_le_cost hw.1 i).trans hc⟩, hw.2⟩
  have hcost : Continuous (cost : (ι → ℝ) → ℝ) := by unfold cost; fun_prop
  obtain ⟨w, hw, hmin⟩ := hcompact.exists_isMinOn ⟨w₀, hmem hw₀ le_rfl⟩ hcost.continuousOn
  have hw' : Feasible a b w := ⟨hw.1.1, hw.2⟩
  have hc : cost w ≤ cost w₀ := hmin (hmem hw₀ le_rfl)
  refine ⟨w, hw', hc, fun v hv => ?_⟩
  by_cases hv' : cost v ≤ cost w₀
  · exact hmin (hmem hv hv')
  · exact hc.trans (le_of_not_ge hv')
def augmentedCone (a : ι → E) : Set (E × ℝ) :=
  {z | ∃ w, (∀ i, 0 ≤ w i) ∧ moment a w = z.1 ∧ cost w ≤ z.2}
theorem augmentedCone_convex (a : ι → E) : Convex ℝ (augmentedCone a) := by
  rintro x ⟨u, hu, hux, huc⟩ y ⟨v, hv, hvy, hvc⟩ s t hs ht _
  refine ⟨fun i => s * u i + t * v i, fun i => add_nonneg
    (mul_nonneg hs (hu i)) (mul_nonneg ht (hv i)), ?_, ?_⟩
  · simp only [moment, add_smul, mul_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum] at *
    exact congrArg₂ (fun x y => s • x + t • y) hux hvy
  · change ∑ i, (s * u i + t * v i) ≤ s * x.2 + t * y.2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left huc hs) (mul_le_mul_of_nonneg_left hvc ht)
theorem zero_mem_augmentedCone (a : ι → E) : (0 : E × ℝ) ∈ augmentedCone a := by
  refine ⟨0, by simp, ?_, ?_⟩ <;> simp [moment, cost]
theorem column_mem_augmentedCone (a : ι → E) (i : ι) : (a i, 1) ∈ augmentedCone a := by
  classical
  refine ⟨Pi.single i 1, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j = i <;> simp [h]
  · simp [moment, Pi.single_apply, ite_smul]
  · simp [cost, Pi.single_apply]
theorem costUnit_mem_augmentedCone (a : ι → E) : (0, (1 : ℝ)) ∈ augmentedCone a := by
  refine ⟨0, by simp, ?_, ?_⟩ <;> simp [moment, cost]
theorem augmentedCone_interior_nonempty [FiniteDimensional ℝ E] (a : ι → E)
    (hspan : Submodule.span ℝ (range a) = ⊤) : (interior (augmentedCone a)).Nonempty := by
  rw [(augmentedCone_convex a).interior_nonempty_iff_affineSpan_eq_top,
    affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ (zero_mem_augmentedCone a))]
  have hfull : Submodule.span ℝ (augmentedCone a) = ⊤ := by
    apply top_unique
    intro z _
    have hcost : (0, (1 : ℝ)) ∈ Submodule.span ℝ (augmentedCone a) :=
      Submodule.subset_span (costUnit_mem_augmentedCone a)
    have hcolumn (i : ι) : (a i, (0 : ℝ)) ∈ Submodule.span ℝ (augmentedCone a) := by
      have h := (Submodule.span ℝ (augmentedCone a)).sub_mem
        (Submodule.subset_span (column_mem_augmentedCone a i)) hcost
      simpa using h
    have hfirst (x : E) (hx : x ∈ Submodule.span ℝ (range a)) :
        (x, (0 : ℝ)) ∈ Submodule.span ℝ (augmentedCone a) := by
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hcolumn i
      | zero => exact (Submodule.span ℝ (augmentedCone a)).zero_mem
      | add x y _ _ hx hy => simpa using (Submodule.span ℝ (augmentedCone a)).add_mem hx hy
      | smul c x _ hx => simpa using (Submodule.span ℝ (augmentedCone a)).smul_mem c hx
    have hsecond := (Submodule.span ℝ (augmentedCone a)).smul_mem z.2 hcost
    simpa using (Submodule.span ℝ (augmentedCone a)).add_mem
      (hfirst z.1 (by rw [hspan]; trivial)) hsecond
  rw [hfull]
  rfl
theorem optimal_not_mem_interior (a : ι → E) (b : E) (w : ι → ℝ)
    (hoptimal : ∀ v, Feasible a b v → cost w ≤ cost v) :
    (b, cost w) ∉ interior (augmentedCone a) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hnear : (b, cost w - ε / 2) ∈ Metric.ball (b, cost w) ε := by
    simp only [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    have habs : |cost w - ε / 2 - cost w| = ε / 2 := by
      rw [show cost w - ε / 2 - cost w = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    rw [habs, max_eq_right (by linarith)]
    linarith
  obtain ⟨v, hv, hmoment, hcost⟩ := hball hnear
  have hmin := hoptimal v ⟨hv, hmoment⟩
  linarith
end Erdos1017.FinitePrimal
end
-- FractionalGraph
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators
variable {n : ℕ}
def Clique (G : SimpleGraph (Fin n)) :=
  {s : Finset (Fin n) // 2 ≤ s.card ∧ G.IsClique (s : Set (Fin n))}
instance (G : SimpleGraph (Fin n)) : Fintype (Clique G) := by
  unfold Clique
  exact Fintype.ofFinite _
instance (G : SimpleGraph (Fin n)) : DecidableEq (Clique G) := inferInstanceAs (DecidableEq (Subtype _))
def Edge (G : SimpleGraph (Fin n)) := {e : Sym2 (Fin n) // e ∈ G.edgeSet}
instance (G : SimpleGraph (Fin n)) : Fintype (Edge G) := by
  unfold Edge
  exact Fintype.ofFinite _
instance (G : SimpleGraph (Fin n)) : DecidableEq (Edge G) := inferInstanceAs (DecidableEq (Subtype _))
def column (G : SimpleGraph (Fin n)) (K : Clique G) : Edge G → ℝ :=
  fun e => if e.val.toFinset ⊆ K.val then 1 else 0
def Feasible (G : SimpleGraph (Fin n)) (w : Clique G → ℝ) : Prop :=
  FinitePrimal.Feasible (column G) (fun _ => 1) w
def value (G : SimpleGraph (Fin n)) : ℝ :=
  sInf {c | ∃ w, Feasible G w ∧ FinitePrimal.cost w = c}
def partitionWeight (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n)))
    (K : Clique G) : ℝ := if K.val ∈ P then 1 else 0
theorem partition_feasible (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n)))
    (hP : G.IsCliqueEdgePartition P) : Feasible G (partitionWeight G P) := by
  classical
  refine ⟨fun K => by unfold partitionWeight; split_ifs <;> norm_num, ?_⟩
  funext e
  simp only [FinitePrimal.moment, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ K : Clique G, partitionWeight G P K * column G K e) = 1
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h u v =>
    have huv : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp he
    obtain ⟨s, ⟨hs, hu, hv⟩, hunique⟩ := hP.2 u v huv
    let K : Clique G := ⟨s, hP.1 s hs⟩
    rw [Finset.sum_eq_single K]
    · have hsubset : s(u, v).toFinset ⊆ s := by
        rw [Sym2.toFinset_mk_eq]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hv
      simp [partitionWeight, column, K, hs, hsubset]
    · intro L _ hLK
      by_cases hL : L.val ∈ P
      · have hnot : ¬s(u, v).toFinset ⊆ L.val := by
          intro hsubset
          have hlu : u ∈ L.val := hsubset (by simp)
          have hlv : v ∈ L.val := hsubset (by simp)
          have heq : L.val = s := hunique L.val ⟨hL, hlu, hlv⟩
          exact hLK (Subtype.ext heq)
        simp [column, hnot]
      · simp [partitionWeight, hL]
    · simp
theorem partition_cost (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n)))
    (hP : G.IsCliqueEdgePartition P) : FinitePrimal.cost (partitionWeight G P) = P.card := by
  classical
  let e : {K : Clique G // K.val ∈ P} ≃ {s : Finset (Fin n) // s ∈ P} :=
    { toFun := fun K => ⟨K.val.val, K.property⟩
      invFun := fun s => ⟨⟨s.val, hP.1 s.val s.property⟩, s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_subtype] at hcard
  simpa [FinitePrimal.cost, partitionWeight] using congrArg (fun k : ℕ => (k : ℝ)) hcard
theorem exists_feasible (G : SimpleGraph (Fin n)) : ∃ w, Feasible G w := by
  classical
  obtain ⟨P, hP, _⟩ := G.exists_isCliqueEdgePartition_card_eq
  exact ⟨partitionWeight G P, partition_feasible G P hP⟩
theorem exists_optimal (G : SimpleGraph (Fin n)) :
    ∃ w, Feasible G w ∧ ∀ v, Feasible G v → FinitePrimal.cost w ≤ FinitePrimal.cost v := by
  obtain ⟨w₀, hw₀⟩ := exists_feasible G
  obtain ⟨w, hw, _, hmin⟩ := FinitePrimal.exists_optimal (column G) (fun _ => 1) w₀ hw₀
  exact ⟨w, hw, hmin⟩
theorem value_eq_optimal (G : SimpleGraph (Fin n)) (w : Clique G → ℝ)
    (hw : Feasible G w) (hmin : ∀ v, Feasible G v → FinitePrimal.cost w ≤ FinitePrimal.cost v) :
    value G = FinitePrimal.cost w := by
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro c ⟨v, hv, rfl⟩
      exact Finset.sum_nonneg (fun K _ => hv.1 K)
    · exact ⟨w, hw, rfl⟩
  · refine le_csInf (s := {c | ∃ v, Feasible G v ∧ FinitePrimal.cost v = c})
      ⟨FinitePrimal.cost w, w, hw, rfl⟩ ?_
    rintro c ⟨v, hv, rfl⟩
    exact hmin v hv
theorem value_nonneg (G : SimpleGraph (Fin n)) : 0 ≤ value G := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal G
  rw [value_eq_optimal G w hw hmin]
  exact Finset.sum_nonneg (fun K _ => hw.1 K)
theorem value_le_cliquePartitionNumber (G : SimpleGraph (Fin n)) :
    value G ≤ cliquePartitionNumber G := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal G
  obtain ⟨P, hP, hcard⟩ := partition_card_le_cliquePartitionNumber G
  rw [value_eq_optimal G w hw hmin]
  calc
    FinitePrimal.cost w ≤ FinitePrimal.cost (partitionWeight G P) :=
      hmin _ (partition_feasible G P hP)
    _ = (P.card : ℝ) := partition_cost G P hP
    _ ≤ cliquePartitionNumber G := by exact_mod_cast hcard
end Erdos1017.FractionalGraph
end
end
-- FractionalGraphEdit
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators
variable {n : ℕ}
theorem moment_apply (G : SimpleGraph (Fin n)) (w : Clique G → ℝ) (e : Edge G) :
    FinitePrimal.moment (column G) w e = ∑ K, w K * column G K e := by
  let ev : (Edge G → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e
  change ev (∑ K, w K • column G K) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro K _
  exact map_smul ev (w K) (column G K)
def pairLoad (w : Finset (Fin n) → ℝ) (u v : Fin n) : ℝ :=
  ∑ S, if u ∈ S ∧ v ∈ S then w S else 0
def SubsetFeasible (G : SimpleGraph (Fin n)) (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ S, 0 ≤ w S) ∧
    (∀ S, w S ≠ 0 → 2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))) ∧
    ∀ u v, G.Adj u v → pairLoad w u v = 1
theorem sum_clique_subsets (G : SimpleGraph (Fin n)) (f : Finset (Fin n) → ℝ)
    (hf : ∀ S : Finset (Fin n), ¬(2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))) → f S = 0) :
    (∑ K : Clique G, f K.val) = ∑ S, f S := by
  classical
  let e : Clique G ≃ {S : Finset (Fin n) // 2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))} :=
    { toFun K := ⟨K.val, K.property⟩
      invFun K := ⟨K.val, K.property⟩
      left_inv K := by cases K; rfl
      right_inv K := by cases K; rfl }
  rw [Fintype.sum_equiv e (fun K => f K.val) (fun K => f K.val) (fun _ => rfl)]
  rw [← Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin n) =>
    2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))) (by simp) f, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : 2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))
  · simp [hS]
  · simp [hS, hf S hS]
def extendWeights (G : SimpleGraph (Fin n)) (w : Clique G → ℝ)
    (S : Finset (Fin n)) : ℝ := by
  classical
  exact if hS : 2 ≤ S.card ∧ G.IsClique (S : Set (Fin n)) then w ⟨S, hS⟩ else 0
theorem extendWeights_sum (G : SimpleGraph (Fin n)) (w : Clique G → ℝ)
    (f : Finset (Fin n) → ℝ) :
    (∑ S, extendWeights G w S * f S) = ∑ K : Clique G, w K * f K.val := by
  rw [← sum_clique_subsets G (fun S => extendWeights G w S * f S)
    (by intro S hS; simp [extendWeights, hS])]
  apply Finset.sum_congr rfl
  intro K _
  have hK : (⟨K.val, K.property⟩ : Clique G) = K := by cases K; rfl
  simp only [extendWeights, dite_eq_left K.property, hK]
theorem extendWeights_feasible (G : SimpleGraph (Fin n)) (w : Clique G → ℝ)
    (hw : Feasible G w) : SubsetFeasible G (extendWeights G w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S
    unfold extendWeights
    split_ifs
    · exact hw.1 _
    · exact le_rfl
  · intro S hS
    by_contra hnot
    exact hS (by simp [extendWeights, hnot])
  · intro u v huv
    have h := congrFun hw.2 (⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr huv⟩ : Edge G)
    have h' := (moment_apply G w ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr huv⟩).symm.trans h
    unfold pairLoad
    have heq : (∑ S : Finset (Fin n), if u ∈ S ∧ v ∈ S then extendWeights G w S else 0) =
        ∑ S : Finset (Fin n), extendWeights G w S * (if u ∈ S ∧ v ∈ S then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> simp
    rw [heq, extendWeights_sum]
    simpa [column, Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] using h'
theorem subset_feasible_restrict (G : SimpleGraph (Fin n)) (w : Finset (Fin n) → ℝ)
    (hw : SubsetFeasible G w) : Feasible G (fun K => w K.val) := by
  refine ⟨fun K => hw.1 K.val, ?_⟩
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h u v =>
    have huv := (SimpleGraph.mem_edgeSet G).mp he
    apply (moment_apply G (fun K => w K.val) ⟨s(u, v), he⟩).trans
    simp only [column,
      Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [sum_clique_subsets G (fun S => w S * (if u ∈ S ∧ v ∈ S then 1 else 0))]
    · simpa [pairLoad, mul_ite] using hw.2.2 u v huv
    · intro S hS
      have hz : w S = 0 := by by_contra h; exact hS (hw.2.1 S h)
      simp [hz]
theorem subset_feasible_cost (G : SimpleGraph (Fin n)) (w : Finset (Fin n) → ℝ)
    (hw : SubsetFeasible G w) : FinitePrimal.cost (fun K : Clique G => w K.val) = ∑ S, w S := by
  apply sum_clique_subsets
  intro S hS
  by_contra h
  exact hS (hw.2.1 S h)
theorem value_le_subset_cost (G : SimpleGraph (Fin n)) (w : Finset (Fin n) → ℝ)
    (hw : SubsetFeasible G w) : value G ≤ ∑ S, w S := by
  obtain ⟨v, hv, hmin⟩ := exists_optimal G
  rw [value_eq_optimal G v hv hmin, ← subset_feasible_cost G w hw]
  exact hmin _ (subset_feasible_restrict G w hw)
theorem pairLoad_of_nonadjacent (G : SimpleGraph (Fin n)) (w : Finset (Fin n) → ℝ)
    (hw : SubsetFeasible G w) (u v : Fin n) (hne : u ≠ v) (hno : ¬G.Adj u v) :
    pairLoad w u v = 0 := by
  apply Finset.sum_eq_zero
  intro S _
  split_ifs with hS
  · by_contra h
    exact hno ((hw.2.1 S h).2 hS.1 hS.2 hne)
  · rfl
theorem pairLoad_add (w z : Finset (Fin n) → ℝ) (u v : Fin n) :
    pairLoad (fun S => w S + z S) u v = pairLoad w u v + pairLoad z u v := by
  unfold pairLoad
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp
theorem pairLoad_single (S : Finset (Fin n)) (a : ℝ) (u v : Fin n) :
    pairLoad (fun T => if T = S then a else 0) u v = if u ∈ S ∧ v ∈ S then a else 0 := by
  unfold pairLoad
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT
    simp [hT]
  · simp
def addEdgeWeights (w : Finset (Fin n) → ℝ) (u v : Fin n) (S : Finset (Fin n)) : ℝ :=
  w S + if S = {u, v} then 1 else 0
theorem addEdgeWeights_cost (w : Finset (Fin n) → ℝ) (u v : Fin n) :
    (∑ S, addEdgeWeights w u v S) = (∑ S, w S) + 1 := by
  simp [addEdgeWeights, Finset.sum_add_distrib]
theorem addEdgeWeights_feasible (G : SimpleGraph (Fin n)) (w : Finset (Fin n) → ℝ)
    (hw : SubsetFeasible G w) (u v : Fin n) (hne : u ≠ v) (hno : ¬G.Adj u v) :
    SubsetFeasible (G ⊔ SimpleGraph.edge u v) (addEdgeWeights w u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S
    unfold addEdgeWeights
    apply add_nonneg (hw.1 S)
    split_ifs <;> norm_num
  · intro S hS
    by_cases hpair : S = {u, v}
    · subst S
      refine ⟨by simp [Finset.card_pair hne], ?_⟩
      rw [Finset.coe_pair]
      apply SimpleGraph.isClique_pair.mpr
      intro _
      exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
    · have hweight : w S ≠ 0 := by simpa [addEdgeWeights, hpair] using hS
      exact ⟨(hw.2.1 S hweight).1, SimpleGraph.IsClique.mono le_sup_left (hw.2.1 S hweight).2⟩
  · intro a b hab
    change pairLoad (fun S => w S + if S = {u, v} then 1 else 0) a b = 1
    rw [pairLoad_add, pairLoad_single]
    rcases hab with hab | hab
    · have hpair : ¬(a ∈ ({u, v} : Finset (Fin n)) ∧ b ∈ ({u, v} : Finset (Fin n))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro ⟨ha | ha, hb | hb⟩
        · subst a; subst b; exact G.irrefl hab
        · subst a; subst b; exact hno hab
        · subst a; subst b; exact hno hab.symm
        · subst a; subst b; exact G.irrefl hab
      rw [hw.2.2 a b hab, ite_eq_right hpair]
      ring
    · obtain ⟨hab | hab, _⟩ := (SimpleGraph.edge_adj _ _ _ _).mp hab
      · rcases hab with ⟨rfl, rfl⟩
        rw [pairLoad_of_nonadjacent G w hw _ _ hne hno]
        simp
      · rcases hab with ⟨rfl, rfl⟩
        rw [pairLoad_of_nonadjacent G w hw _ _ hne.symm (fun h => hno h.symm)]
        simp
theorem value_add_edge_le (G : SimpleGraph (Fin n)) (u v : Fin n)
    (hne : u ≠ v) (hno : ¬G.Adj u v) :
    value (G ⊔ SimpleGraph.edge u v) ≤ value G + 1 := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal G
  have hnew := addEdgeWeights_feasible G (extendWeights G w)
    (extendWeights_feasible G w hw) u v hne hno
  have hbound := value_le_subset_cost _ _ hnew
  rw [addEdgeWeights_cost] at hbound
  have hcost : (∑ S, extendWeights G w S) = FinitePrimal.cost w := by
    simpa [FinitePrimal.cost] using extendWeights_sum G w (fun _ => 1)
  rw [hcost, ← value_eq_optimal G w hw hmin] at hbound
  exact hbound
end Erdos1017.FractionalGraph
end
end
-- FractionalGraphDelete
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators
variable {n : ℕ} {Ω : Type*} [Fintype Ω]
def sampleWeights (μ : Ω → ℝ) (F : Ω → Finset (Fin n)) (S : Finset (Fin n)) : ℝ :=
  if 2 ≤ S.card then ∑ ω, if F ω = S then μ ω else 0 else 0
theorem sampleWeights_expectation (μ : Ω → ℝ) (F : Ω → Finset (Fin n))
    (h : Finset (Fin n) → ℝ) (hsmall : ∀ S, S.card < 2 → h S = 0) :
    (∑ S, sampleWeights μ F S * h S) = ∑ ω, μ ω * h (F ω) := by
  have hterm (S : Finset (Fin n)) : sampleWeights μ F S * h S =
      (∑ ω, if F ω = S then μ ω else 0) * h S := by
    by_cases hS : 2 ≤ S.card
    · simp [sampleWeights, hS]
    · simp [sampleWeights, hS, hsmall S (by omega)]
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp [ite_mul, Finset.sum_ite_eq]
theorem sampleWeights_nonneg (μ : Ω → ℝ) (F : Ω → Finset (Fin n))
    (hμ : ∀ ω, 0 ≤ μ ω) (S : Finset (Fin n)) : 0 ≤ sampleWeights μ F S := by
  unfold sampleWeights
  split_ifs
  · exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp_all)
  · exact le_rfl
theorem sampleWeights_cost_le (μ : Ω → ℝ) (F : Ω → Finset (Fin n))
    (hμ : ∀ ω, 0 ≤ μ ω) : (∑ S, sampleWeights μ F S) ≤ ∑ ω, μ ω := by
  have hterm (S : Finset (Fin n)) : sampleWeights μ F S ≤
      ∑ ω, if F ω = S then μ ω else 0 := by
    unfold sampleWeights
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp_all)
  calc
    (∑ S, sampleWeights μ F S) ≤ ∑ S, ∑ ω, if F ω = S then μ ω else 0 :=
      Finset.sum_le_sum (fun S _ => hterm S)
    _ = ∑ ω, μ ω := by rw [Finset.sum_comm]; simp
theorem sampleWeights_pairLoad (μ : Ω → ℝ) (F : Ω → Finset (Fin n))
    (a b : Fin n) (hab : a ≠ b) : pairLoad (sampleWeights μ F) a b =
      ∑ ω, μ ω * (if a ∈ F ω ∧ b ∈ F ω then 1 else 0) := by
  have h := sampleWeights_expectation μ F
    (fun S => if a ∈ S ∧ b ∈ S then 1 else 0) (by
      intro S hS
      have hnot : ¬(a ∈ S ∧ b ∈ S) := by
        intro h
        have hsub : ({a, b} : Finset (Fin n)) ⊆ S := by
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact h
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hab] at hcard
        omega
      simp [hnot])
  simpa [pairLoad, mul_ite] using h
def selectedSet (X : Selector.Selection n) : Finset (Fin n) :=
  Finset.univ.filter fun i => X i = true
theorem selectedSet_pair (X : Selector.Selection n) (a b : Fin n) :
    (if a ∈ selectedSet X ∧ b ∈ selectedSet X then (1 : ℝ) else 0) =
      Selector.bit (X a) * Selector.bit (X b) := by
  simp only [selectedSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases X a <;> cases X b <;> norm_num [Selector.bit]
def repairSelection (S : Finset (Fin n)) (u v : Fin n) (b : Bool)
    (X : Selector.Selection n) : Selector.Selection n :=
  fun k => if k = u then b else if k = v then !b else X k && decide (k ∈ S)
def repairMass (ω : Bool × Selector.Selection n) : ℝ :=
  2 * Selector.bernoulliWeight (fun _ => 1 / 2) ω.2
def repairKernel (S : Finset (Fin n)) (u v : Fin n) : Finset (Fin n) → ℝ :=
  sampleWeights repairMass (fun ω => selectedSet (repairSelection S u v ω.1 ω.2))
theorem repairMass_nonneg (ω : Bool × Selector.Selection n) : 0 ≤ repairMass ω := by
  apply mul_nonneg (by norm_num)
  exact Selector.bernoulliWeight_nonneg _ (by intro i; norm_num) _
theorem repairMass_total : (∑ ω : Bool × Selector.Selection n, repairMass ω) = 4 := by
  simp only [repairMass, Fintype.sum_prod_type, ← Finset.mul_sum,
    Selector.bernoulli_total]
  norm_num
theorem repairKernel_cost (S : Finset (Fin n)) (u v : Fin n) :
    (∑ T, repairKernel S u v T) ≤ 4 := by
  have h := sampleWeights_cost_le repairMass
    (fun ω => selectedSet (repairSelection S u v ω.1 ω.2)) repairMass_nonneg
  exact h.trans_eq repairMass_total
theorem repairSelection_subset (S : Finset (Fin n)) (u v : Fin n)
    (hu : u ∈ S) (hv : v ∈ S) (b : Bool) (X : Selector.Selection n) :
    selectedSet (repairSelection S u v b X) ⊆ S := by
  intro k hk
  simp only [selectedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  unfold repairSelection at hk
  split_ifs at hk with hku hkv
  · simpa [hku] using hu
  · simpa [hkv] using hv
  · simp at hk
    exact hk.2
theorem repairSelection_not_both (S : Finset (Fin n)) (u v : Fin n)
    (huv : u ≠ v) (b : Bool) (X : Selector.Selection n) :
    ¬(u ∈ selectedSet (repairSelection S u v b X) ∧
      v ∈ selectedSet (repairSelection S u v b X)) := by
  cases b <;> simp [selectedSet, repairSelection, Ne.symm huv]
theorem repair_pair_expectation (S : Finset (Fin n)) (u v a b : Fin n)
    (huv : u ≠ v) (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hnot : ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    (∑ ω : Bool × Selector.Selection n, repairMass ω *
      (Selector.bit (repairSelection S u v ω.1 ω.2 a) *
        Selector.bit (repairSelection S u v ω.1 ω.2 b))) = 1 := by
  have hfirst (k : Fin n) :
      (∑ X : Selector.Selection n, Selector.bernoulliWeight (fun _ => 1 / 2) X * Selector.bit (X k)) = 1 / 2 :=
    Selector.bernoulli_first_moment _ k
  have hpair := Selector.bernoulli_pair_moment (fun _ : Fin n => (1 : ℝ) / 2) a b hab
  have htrue : Selector.bit true = 1 := rfl
  have hfalse : Selector.bit false = 0 := rfl
  simp only [repairMass, Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hau : a = u <;> by_cases hav : a = v <;>
    by_cases hbu : b = u <;> by_cases hbv : b = v <;>
    simp_all only [ne_self_iff_false, not_true_eq_false, and_self, or_self, not_false_eq_true, false_and,
      and_false, false_or, or_false, repairSelection, ite_true, ite_false,
      decide_true, Bool.and_true, Bool.not_true, Bool.not_false,
      mul_one, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  all_goals
    simp only [mul_assoc, ← Finset.mul_sum, hfirst, hpair]
    norm_num
theorem repairKernel_pairLoad (S : Finset (Fin n)) (u v a b : Fin n)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hab : a ≠ b)
    (hnot : ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    pairLoad (repairKernel S u v) a b = if a ∈ S ∧ b ∈ S then 1 else 0 := by
  unfold repairKernel
  rw [sampleWeights_pairLoad _ _ a b hab]
  by_cases hmem : a ∈ S ∧ b ∈ S
  · rw [ite_eq_left hmem]
    simp_rw [selectedSet_pair]
    exact repair_pair_expectation S u v a b huv hab hmem.1 hmem.2 hnot
  · rw [ite_eq_right hmem]
    apply Finset.sum_eq_zero
    intro ω _
    have hsubset := repairSelection_subset S u v hu hv ω.1 ω.2
    have hpair : ¬(a ∈ selectedSet (repairSelection S u v ω.1 ω.2) ∧
        b ∈ selectedSet (repairSelection S u v ω.1 ω.2)) :=
      fun h => hmem ⟨hsubset h.1, hsubset h.2⟩
    simp [hpair]
theorem clique_delete_edge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u v : Fin n)
    (hS : G.IsClique (S : Set (Fin n))) (hnot : ¬(u ∈ S ∧ v ∈ S)) :
    (G.deleteEdges {s(u, v)}).IsClique (S : Set (Fin n)) := by
  intro a ha b hb hab
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨hS ha hb hab, ?_⟩
  intro heq
  have heq' := Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq)
  rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnot ⟨ha, hb⟩
  · exact hnot ⟨hb, ha⟩
theorem sampleWeights_supported (G : SimpleGraph (Fin n)) (μ : Ω → ℝ)
    (F : Ω → Finset (Fin n)) (hF : ∀ ω, G.IsClique (F ω : Set (Fin n)))
    (T : Finset (Fin n)) (hT : sampleWeights μ F T ≠ 0) :
    2 ≤ T.card ∧ G.IsClique (T : Set (Fin n)) := by
  by_cases hcard : 2 ≤ T.card
  · refine ⟨hcard, ?_⟩
    by_contra hclique
    apply hT
    rw [sampleWeights, ite_eq_left hcard]
    apply Finset.sum_eq_zero
    intro ω _
    split_ifs with heq
    · exact (hclique (heq ▸ hF ω)).elim
    · rfl
  · exact (hT (by simp [sampleWeights, hcard])).elim
theorem repairKernel_supported (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u v : Fin n)
    (hS : G.IsClique (S : Set (Fin n))) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (T : Finset (Fin n)) (hT : repairKernel S u v T ≠ 0) :
    2 ≤ T.card ∧ (G.deleteEdges {s(u, v)}).IsClique (T : Set (Fin n)) := by
  apply sampleWeights_supported _ repairMass _ _ T hT
  intro ω
  apply clique_delete_edge G _ u v
  · apply SimpleGraph.IsClique.subset _ hS
    exact repairSelection_subset S u v hu hv ω.1 ω.2
  · exact repairSelection_not_both S u v huv ω.1 ω.2
def deletionKernel (S : Finset (Fin n)) (u v : Fin n) (T : Finset (Fin n)) : ℝ :=
  if u ∈ S ∧ v ∈ S then repairKernel S u v T else if T = S then 1 else 0
theorem deletionKernel_nonneg (S : Finset (Fin n)) (u v : Fin n) (T : Finset (Fin n)) :
    0 ≤ deletionKernel S u v T := by
  unfold deletionKernel
  split_ifs
  · exact sampleWeights_nonneg _ _ repairMass_nonneg T
  · norm_num
  · exact le_rfl
theorem deletionKernel_supported (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u v : Fin n)
    (hS : 2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))) (huv : u ≠ v)
    (T : Finset (Fin n)) (hT : deletionKernel S u v T ≠ 0) :
    2 ≤ T.card ∧ (G.deleteEdges {s(u, v)}).IsClique (T : Set (Fin n)) := by
  by_cases hcontains : u ∈ S ∧ v ∈ S
  · apply repairKernel_supported G S u v hS.2 hcontains.1 hcontains.2 huv T
    simpa [deletionKernel, hcontains] using hT
  · have hTS : T = S := by
      by_contra h
      exact hT (by simp [deletionKernel, hcontains, h])
    subst T
    exact ⟨hS.1, clique_delete_edge G S u v hS.2 hcontains⟩
theorem deletionKernel_pairLoad (S : Finset (Fin n)) (u v a b : Fin n)
    (huv : u ≠ v) (hab : a ≠ b)
    (hnot : ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    pairLoad (deletionKernel S u v) a b = if a ∈ S ∧ b ∈ S then 1 else 0 := by
  unfold deletionKernel
  by_cases hcontains : u ∈ S ∧ v ∈ S
  · simpa only [deletionKernel, ite_eq_left hcontains] using
      repairKernel_pairLoad S u v a b hcontains.1 hcontains.2 huv hab hnot
  · simpa only [deletionKernel, ite_eq_right hcontains] using pairLoad_single S 1 a b
theorem deletionKernel_cost (S : Finset (Fin n)) (u v : Fin n) :
    (∑ T, deletionKernel S u v T) ≤ 1 + 3 * (if u ∈ S ∧ v ∈ S then 1 else 0) := by
  by_cases hcontains : u ∈ S ∧ v ∈ S
  · simpa only [deletionKernel, ite_eq_left hcontains, mul_one,
      show (1 : ℝ) + 3 = 4 by norm_num] using repairKernel_cost S u v
  · simp [deletionKernel, hcontains]
def deleteEdgeWeights (w : Finset (Fin n) → ℝ) (u v : Fin n) (T : Finset (Fin n)) : ℝ :=
  ∑ S, w S * deletionKernel S u v T
theorem pairLoad_sum_mul (w : Finset (Fin n) → ℝ)
    (K : Finset (Fin n) → Finset (Fin n) → ℝ) (a b : Fin n) :
    pairLoad (fun T => ∑ S, w S * K S T) a b = ∑ S, w S * pairLoad (K S) a b := by
  have hterm (T : Finset (Fin n)) :
      (if a ∈ T ∧ b ∈ T then ∑ S, w S * K S T else 0) =
        ∑ S, w S * (if a ∈ T ∧ b ∈ T then K S T else 0) := by
    split_ifs <;> simp
  unfold pairLoad
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
theorem deleteEdgeWeights_feasible (G : SimpleGraph (Fin n)) (w : Finset (Fin n) → ℝ)
    (hw : SubsetFeasible G w) (u v : Fin n) (huv : u ≠ v) :
    SubsetFeasible (G.deleteEdges {s(u, v)}) (deleteEdgeWeights w u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T
    exact Finset.sum_nonneg (fun S _ => mul_nonneg (hw.1 S) (deletionKernel_nonneg S u v T))
  · intro T hT
    obtain ⟨S, _, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
    have hparts := mul_ne_zero_iff.mp hS
    exact deletionKernel_supported G S u v (hw.2.1 S hparts.1) huv T hparts.2
  · intro a b hab
    have hbase := (SimpleGraph.deleteEdges_adj.mp hab).1
    have hnot : ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
      intro h
      apply (SimpleGraph.deleteEdges_adj.mp hab).2
      exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr h)
    unfold deleteEdgeWeights
    rw [pairLoad_sum_mul]
    simp_rw [deletionKernel_pairLoad _ u v a b huv hbase.ne hnot]
    simpa [pairLoad, mul_ite] using hw.2.2 a b hbase
theorem deleteEdgeWeights_cost (w : Finset (Fin n) → ℝ) (hw : ∀ S, 0 ≤ w S)
    (u v : Fin n) :
    (∑ T, deleteEdgeWeights w u v T) ≤ (∑ S, w S) + 3 * pairLoad w u v := by
  unfold deleteEdgeWeights
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  calc
    (∑ S, w S * ∑ T, deletionKernel S u v T) ≤
        ∑ S, w S * (1 + 3 * (if u ∈ S ∧ v ∈ S then 1 else 0)) :=
      Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (deletionKernel_cost S u v) (hw S))
    _ = _ := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
      congr 1
      unfold pairLoad
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> ring
theorem value_delete_edge_le (G : SimpleGraph (Fin n)) (u v : Fin n) (huv : G.Adj u v) :
    value (G.deleteEdges {s(u, v)}) ≤ value G + 3 := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal G
  have hext := extendWeights_feasible G w hw
  have hnew := deleteEdgeWeights_feasible G (extendWeights G w) hext u v huv.ne
  have hbound := (value_le_subset_cost _ _ hnew).trans
    (deleteEdgeWeights_cost (extendWeights G w) hext.1 u v)
  rw [hext.2.2 u v huv] at hbound
  have hcost : (∑ S, extendWeights G w S) = FinitePrimal.cost w := by
    simpa [FinitePrimal.cost] using extendWeights_sum G w (fun _ => 1)
  rw [hcost, ← value_eq_optimal G w hw hmin] at hbound
  simpa using hbound
end Erdos1017.FractionalGraph
end
end
-- FractionalGraphBlowup
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators
variable {n t : ℕ}
def blowup (G : SimpleGraph (Fin n)) (t : ℕ) : SimpleGraph (Fin (n * t)) :=
  G.comap (fun z => (finProdFinEquiv.symm z).1)
def uniformAssignments (_X : Fin n → Fin t) : ℝ := ∏ _i : Fin n, (t : ℝ)⁻¹
theorem uniformAssignments_nonneg (X : Fin n → Fin t) : 0 ≤ uniformAssignments X := by
  exact Finset.prod_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
theorem uniformAssignments_product (h : Fin n → Fin t → ℝ) :
    (∑ X : Fin n → Fin t, uniformAssignments X * ∏ i, h i (X i)) =
      ∏ i, ∑ a : Fin t, (t : ℝ)⁻¹ * h i a := by
  simp only [uniformAssignments, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin n) (a : Fin t) => (t : ℝ)⁻¹ * h i a)).symm
theorem uniformAssignments_moment (ht : 0 < t) (S : Finset (Fin n))
    (a : Fin n → Fin t) :
    (∑ X : Fin n → Fin t, uniformAssignments X *
      ∏ i ∈ S, (if X i = a i then (1 : ℝ) else 0)) = ∏ _i ∈ S, (t : ℝ)⁻¹ := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
  have h := uniformAssignments_product (fun i b => if i ∈ S then
    (if b = a i then (1 : ℝ) else 0) else 1)
  have hfactor (i : Fin n) :
      (∑ b : Fin t, (t : ℝ)⁻¹ *
        (if i ∈ S then (if b = a i then (1 : ℝ) else 0) else 1)) =
        if i ∈ S then (t : ℝ)⁻¹ else 1 := by
    by_cases hi : i ∈ S <;> simp [hi, mul_ite, ht']
  simp only [hfactor] at h
  simpa only [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const_one, mul_one] using h
theorem uniformAssignments_total (ht : 0 < t) :
    (∑ X : Fin n → Fin t, uniformAssignments X) = 1 := by
  let a : Fin n → Fin t := fun _ => ⟨0, ht⟩
  simpa using uniformAssignments_moment ht ∅ a
theorem uniformAssignments_pair (ht : 0 < t) (i j : Fin n) (hij : i ≠ j)
    (a b : Fin t) :
    (∑ X : Fin n → Fin t, uniformAssignments X *
      (if X i = a ∧ X j = b then (1 : ℝ) else 0)) = (t : ℝ)⁻¹ * (t : ℝ)⁻¹ := by
  let f : Fin n → Fin t := fun k => if k = i then a else b
  have h := uniformAssignments_moment ht {i, j} f
  simp only [Finset.prod_pair hij, f, ite_eq_right (Ne.symm hij)] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro X _
  split_ifs <;> simp_all
def cloneSet (S : Finset (Fin n)) (X : Fin n → Fin t) : Finset (Fin (n * t)) :=
  S.image (fun i => finProdFinEquiv (i, X i))
@[simp] theorem mem_cloneSet (S : Finset (Fin n)) (X : Fin n → Fin t)
    (i : Fin n) (a : Fin t) :
    finProdFinEquiv (i, a) ∈ cloneSet S X ↔ i ∈ S ∧ X i = a := by
  simp [cloneSet, Prod.mk.injEq]
theorem cloneSet_clique (G : SimpleGraph (Fin n)) (K : Clique G)
    (X : Fin n → Fin t) : (blowup G t).IsClique (cloneSet K.val X : Set _) := by
  intro u hu v hv huv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  have hij : i ≠ j := by intro h; subst j; exact huv rfl
  change G.Adj (finProdFinEquiv.symm (finProdFinEquiv (i, X i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j, X j))).1
  simpa only [Equiv.symm_apply_apply] using K.property.2 hi hj hij
def blowupMass (G : SimpleGraph (Fin n)) (w : Clique G → ℝ)
    (ω : Clique G × (Fin n → Fin t)) : ℝ :=
  (t : ℝ) ^ 2 * w ω.1 * uniformAssignments ω.2
def blowupWeights (G : SimpleGraph (Fin n)) (w : Clique G → ℝ) (t : ℕ) :
    Finset (Fin (n * t)) → ℝ :=
  sampleWeights (blowupMass G w) (fun ω => cloneSet ω.1.val ω.2)
theorem blowupMass_nonneg (G : SimpleGraph (Fin n)) (w : Clique G → ℝ)
    (hw : ∀ K, 0 ≤ w K) (ω : Clique G × (Fin n → Fin t)) :
    0 ≤ blowupMass G w ω :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (hw _)) (uniformAssignments_nonneg _)
theorem blowupWeights_cost_le (G : SimpleGraph (Fin n)) (w : Clique G → ℝ)
    (hw : ∀ K, 0 ≤ w K) (ht : 0 < t) :
    (∑ S, blowupWeights G w t S) ≤ (t : ℝ) ^ 2 * FinitePrimal.cost w := by
  apply (sampleWeights_cost_le _ _ (blowupMass_nonneg G w hw)).trans_eq
  simp only [blowupMass, Fintype.sum_prod_type, ← Finset.mul_sum,
    uniformAssignments_total ht, mul_one, FinitePrimal.cost]
theorem blowupWeights_feasible (G : SimpleGraph (Fin n)) (w : Clique G → ℝ)
    (hw : Feasible G w) (ht : 0 < t) : SubsetFeasible (blowup G t) (blowupWeights G w t) := by
  refine ⟨sampleWeights_nonneg _ _ (blowupMass_nonneg G w hw.1), ?_, ?_⟩
  · exact sampleWeights_supported _ _ _ (fun ω => cloneSet_clique G ω.1 ω.2)
  · intro u v huv
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective v
    have hij : G.Adj i j := by
      change G.Adj (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j, b))).1 at huv
      simpa only [Equiv.symm_apply_apply] using huv
    rw [blowupWeights, sampleWeights_pairLoad _ _ _ _ huv.ne, Fintype.sum_prod_type]
    have hinner (K : Clique G) :
        (∑ X : Fin n → Fin t, blowupMass G w (K, X) *
          (if finProdFinEquiv (i, a) ∈ cloneSet K.val X ∧
            finProdFinEquiv (j, b) ∈ cloneSet K.val X then (1 : ℝ) else 0)) =
          w K * (if i ∈ K.val ∧ j ∈ K.val then 1 else 0) := by
      by_cases hK : i ∈ K.val ∧ j ∈ K.val
      · simp only [blowupMass, mem_cloneSet, hK.1, hK.2, true_and]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum,
          uniformAssignments_pair ht i j hij.ne a b]
        have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
        field_simp
        simp
      · have hzero (X : Fin n → Fin t) :
            ¬(finProdFinEquiv (i, a) ∈ cloneSet K.val X ∧
              finProdFinEquiv (j, b) ∈ cloneSet K.val X) := by
          simp only [mem_cloneSet]
          exact fun h => hK ⟨h.1.1, h.2.1⟩
        simp only [ite_eq_right (hzero _), mul_zero, Finset.sum_const_zero,
          ite_eq_right hK]
    simp_rw [hinner]
    have hm := (moment_apply G w ⟨s(i, j), (SimpleGraph.mem_edgeSet G).mpr hij⟩).symm.trans
      (congrFun hw.2 ⟨s(i, j), (SimpleGraph.mem_edgeSet G).mpr hij⟩)
    simpa [column, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using hm
theorem value_blowup_le (G : SimpleGraph (Fin n)) (ht : 0 < t) :
    value (blowup G t) ≤ (t : ℝ) ^ 2 * value G := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal G
  rw [value_eq_optimal G w hw hmin]
  exact (value_le_subset_cost _ _ (blowupWeights_feasible G w hw ht)).trans
    (blowupWeights_cost_le G w hw.1 ht)
end Erdos1017.FractionalGraph
end
end
-- FractionalGraphProjection
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators
variable {n t : ℕ}
def projectSet (S : Finset (Fin (n * t))) : Finset (Fin n) :=
  S.image (fun z => (finProdFinEquiv.symm z).1)
theorem projectSet_clique (G : SimpleGraph (Fin n)) (K : Clique (blowup G t)) :
    G.IsClique (projectSet K.val : Set _) := by
  intro i hi j hj hij
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
  exact K.property.2 hu hv (fun h => hij (congrArg (fun z => (finProdFinEquiv.symm z).1) h))
theorem clone_in_clique_unique (G : SimpleGraph (Fin n)) (K : Clique (blowup G t))
    (i : Fin n) (a b : Fin t)
    (ha : finProdFinEquiv (i, a) ∈ K.val) (hb : finProdFinEquiv (i, b) ∈ K.val) : a = b := by
  by_contra hab
  have hne : finProdFinEquiv (i, a) ≠ finProdFinEquiv (i, b) := by
    intro heq
    exact hab (congrArg Prod.snd (finProdFinEquiv.injective heq))
  have h := K.property.2 ha hb hne
  change G.Adj (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, b))).1 at h
  simp only [Equiv.symm_apply_apply] at h
  exact G.irrefl h
theorem projectSet_mem_iff (S : Finset (Fin (n * t))) (i : Fin n) :
    i ∈ projectSet S ↔ ∃ a : Fin t, finProdFinEquiv (i, a) ∈ S := by
  constructor
  · intro hi
    obtain ⟨u, hu, hi⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective u
    simp only [Equiv.symm_apply_apply] at hi
    subst j
    exact ⟨a, hu⟩
  · rintro ⟨a, ha⟩
    exact Finset.mem_image.mpr ⟨finProdFinEquiv (i, a), ha, by simp only [Equiv.symm_apply_apply]⟩
theorem clone_indicator_sum (G : SimpleGraph (Fin n)) (K : Clique (blowup G t))
    (i : Fin n) :
    (∑ a : Fin t, if finProdFinEquiv (i, a) ∈ K.val then (1 : ℝ) else 0) =
      if i ∈ projectSet K.val then 1 else 0 := by
  by_cases hi : i ∈ projectSet K.val
  · obtain ⟨a, ha⟩ := (projectSet_mem_iff K.val i).mp hi
    rw [Finset.sum_eq_single a]
    · simp [ha, hi]
    · intro b _ hba
      have hb : finProdFinEquiv (i, b) ∉ K.val := by
        intro hb
        exact hba (clone_in_clique_unique G K i b a hb ha)
      simp [hb]
    · simp
  · have hnone (a : Fin t) : finProdFinEquiv (i, a) ∉ K.val := by
      intro ha
      exact hi ((projectSet_mem_iff K.val i).mpr ⟨a, ha⟩)
    simp [hnone, hi]
theorem clone_pair_indicator_sum (G : SimpleGraph (Fin n)) (K : Clique (blowup G t))
    (i j : Fin n) :
    (∑ a : Fin t, ∑ b : Fin t,
      if finProdFinEquiv (i, a) ∈ K.val ∧ finProdFinEquiv (j, b) ∈ K.val
        then (1 : ℝ) else 0) =
      if i ∈ projectSet K.val ∧ j ∈ projectSet K.val then 1 else 0 := by
  have hterm (a b : Fin t) :
      (if finProdFinEquiv (i, a) ∈ K.val ∧ finProdFinEquiv (j, b) ∈ K.val
        then (1 : ℝ) else 0) =
      (if finProdFinEquiv (i, a) ∈ K.val then (1 : ℝ) else 0) *
        (if finProdFinEquiv (j, b) ∈ K.val then (1 : ℝ) else 0) := by
    split_ifs <;> simp_all
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, clone_indicator_sum]
  split_ifs <;> simp_all
def projectionWeights (G : SimpleGraph (Fin n)) (w : Clique (blowup G t) → ℝ) :
    Finset (Fin n) → ℝ :=
  sampleWeights (fun K => w K / (t : ℝ) ^ 2) (fun K => projectSet K.val)
theorem projectionWeights_cost_le (G : SimpleGraph (Fin n))
    (w : Clique (blowup G t) → ℝ) (hw : ∀ K, 0 ≤ w K) :
    (∑ S, projectionWeights G w S) ≤ FinitePrimal.cost w / (t : ℝ) ^ 2 := by
  apply (sampleWeights_cost_le _ _ (fun K => div_nonneg (hw K) (sq_nonneg _))).trans_eq
  simp only [FinitePrimal.cost, Finset.sum_div]
theorem projectionWeights_feasible (G : SimpleGraph (Fin n))
    (w : Clique (blowup G t) → ℝ) (hw : Feasible (blowup G t) w) (ht : 0 < t) :
    SubsetFeasible G (projectionWeights G w) := by
  refine ⟨sampleWeights_nonneg _ _ (fun K => div_nonneg (hw.1 K) (sq_nonneg _)), ?_, ?_⟩
  · exact sampleWeights_supported _ _ _ (projectSet_clique G)
  · intro i j hij
    rw [projectionWeights, sampleWeights_pairLoad _ _ _ _ hij.ne]
    have hpair (a b : Fin t) :
        (∑ K : Clique (blowup G t), w K *
          (if finProdFinEquiv (i, a) ∈ K.val ∧ finProdFinEquiv (j, b) ∈ K.val
            then (1 : ℝ) else 0)) = 1 := by
      have hab : (blowup G t).Adj (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) := by
        change G.Adj (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1
          (finProdFinEquiv.symm (finProdFinEquiv (j, b))).1
        simpa only [Equiv.symm_apply_apply] using hij
      let e : Edge (blowup G t) := ⟨s(finProdFinEquiv (i, a), finProdFinEquiv (j, b)),
        (SimpleGraph.mem_edgeSet _).mpr hab⟩
      have h := (moment_apply _ w e).symm.trans (congrFun hw.2 e)
      simpa [column, e, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
        Finset.singleton_subset_iff] using h
    simp_rw [← clone_pair_indicator_sum G, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Eq.trans ?_ (show (∑ _a : Fin t, ∑ _b : Fin t, (1 : ℝ) / (t : ℝ) ^ 2) = 1 by
      have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
      simp
      field_simp)
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hpair]
theorem value_le_blowup_div (G : SimpleGraph (Fin n)) (ht : 0 < t) :
    value G ≤ value (blowup G t) / (t : ℝ) ^ 2 := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal (blowup G t)
  rw [value_eq_optimal _ w hw hmin]
  exact (value_le_subset_cost _ _ (projectionWeights_feasible G w hw ht)).trans
    (projectionWeights_cost_le G w hw.1)
theorem value_blowup (G : SimpleGraph (Fin n)) (ht : 0 < t) :
    value (blowup G t) = (t : ℝ) ^ 2 * value G := by
  apply le_antisymm (value_blowup_le G ht)
  have ht' : 0 < (t : ℝ) ^ 2 := pow_pos (by exact_mod_cast ht) _
  have h := (le_div_iff₀ ht').mp (value_le_blowup_div G ht)
  simpa [mul_comm] using h
end Erdos1017.FractionalGraph
end
end
-- FractionalGraphChanges
section
noncomputable section
namespace Erdos1017.FractionalGraph
variable {n : ℕ}
theorem value_add_edge_le_any (G : SimpleGraph (Fin n)) (u v : Fin n) :
    value (G ⊔ SimpleGraph.edge u v) ≤ value G + 1 := by
  by_cases huv : u = v
  · subst v
    simp
  · by_cases hadj : G.Adj u v
    · have hle : SimpleGraph.edge u v ≤ G := by
        intro a b hab
        obtain ⟨h | h, _⟩ := (SimpleGraph.edge_adj u v a b).mp hab
        · rcases h with ⟨rfl, rfl⟩
          exact hadj
        · rcases h with ⟨rfl, rfl⟩
          exact hadj.symm
      rw [sup_eq_left.mpr hle]
      linarith
    · exact value_add_edge_le G u v huv hadj
theorem delete_edge_eq_self_of_nonadjacent (G : SimpleGraph (Fin n)) (u v : Fin n)
    (hno : ¬G.Adj u v) : G.deleteEdges {s(u, v)} = G := by
  apply SimpleGraph.edgeSet_injective
  rw [SimpleGraph.edgeSet_deleteEdges]
  ext e
  constructor
  · intro he
    exact he.1
  · intro he
    refine ⟨he, ?_⟩
    intro heq
    have heq' : e = s(u, v) := Set.mem_singleton_iff.mp heq
    subst e
    exact hno ((SimpleGraph.mem_edgeSet G).mp he)
theorem value_delete_edge_le_any (G : SimpleGraph (Fin n)) (u v : Fin n) :
    value (G.deleteEdges {s(u, v)}) ≤ value G + 3 := by
  by_cases hadj : G.Adj u v
  · exact value_delete_edge_le G u v hadj
  · rw [delete_edge_eq_self_of_nonadjacent G u v hadj]
    linarith
theorem value_delete_edges_le (G : SimpleGraph (Fin n)) (s : Finset (Sym2 (Fin n))) :
    value (G.deleteEdges s) ≤ value G + 3 * (s.card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have heq : G.deleteEdges (↑(insert e s) : Set (Sym2 (Fin n))) =
        (G.deleteEdges s).deleteEdges {e} := by
      rw [SimpleGraph.deleteEdges_deleteEdges]
      congr 1
      ext z
      simp
    rw [heq, Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
    induction e using Sym2.ind with
    | h u v =>
      have hstep := value_delete_edge_le_any (G.deleteEdges s) u v
      linarith
theorem value_add_edges_le (G : SimpleGraph (Fin n)) (s : Finset (Sym2 (Fin n))) :
    value (G ⊔ SimpleGraph.fromEdgeSet s) ≤ value G + (s.card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have heq : G ⊔ SimpleGraph.fromEdgeSet (↑(insert e s) : Set (Sym2 (Fin n))) =
        (G ⊔ SimpleGraph.fromEdgeSet s) ⊔ SimpleGraph.fromEdgeSet {e} := by
      rw [Finset.coe_insert, Set.insert_eq, SimpleGraph.fromEdgeSet_union]
      ac_rfl
    rw [heq, Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
    induction e using Sym2.ind with
    | h u v =>
      have hstep := value_add_edge_le_any (G ⊔ SimpleGraph.fromEdgeSet s) u v
      change value ((G ⊔ SimpleGraph.fromEdgeSet s) ⊔ SimpleGraph.edge u v) ≤ _
      linarith
def finiteEdges (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical
  exact G.edgeFinset
@[simp] theorem mem_finiteEdges (G : SimpleGraph (Fin n)) (u v : Fin n) :
    s(u, v) ∈ finiteEdges G ↔ G.Adj u v := by
  classical
  exact SimpleGraph.mem_edgeFinset
theorem value_le_edit_cost (G H : SimpleGraph (Fin n)) :
    value H ≤ value G + 3 * ((finiteEdges G \ finiteEdges H).card : ℝ) +
      ((finiteEdges H \ finiteEdges G).card : ℝ) := by
  classical
  let removed := finiteEdges G \ finiteEdges H
  let added := finiteEdges H \ finiteEdges G
  have hgraph : G.deleteEdges removed ⊔ SimpleGraph.fromEdgeSet added = H := by
    ext u v
    simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
      SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_sdiff,
      mem_finiteEdges, removed, added]
    constructor
    · rintro (⟨huv, hnot⟩ | ⟨⟨huv, _⟩, _⟩)
      · by_contra hno
        exact hnot ⟨huv, hno⟩
      · exact huv
    · intro huv
      by_cases hG : G.Adj u v
      · exact Or.inl ⟨hG, fun h => h.2 huv⟩
      · exact Or.inr ⟨⟨huv, hG⟩, huv.ne⟩
  have hdel := value_delete_edges_le G removed
  have hadd := value_add_edges_le (G.deleteEdges removed) added
  rw [hgraph] at hadd
  linarith
theorem abs_value_sub_le_edit_distance (G H : SimpleGraph (Fin n)) :
    |value G - value H| ≤ 3 *
      (((finiteEdges G \ finiteEdges H).card : ℝ) +
        ((finiteEdges H \ finiteEdges G).card : ℝ)) := by
  have hGH := value_le_edit_cost G H
  have hHG := value_le_edit_cost H G
  have h₁ : 0 ≤ ((finiteEdges G \ finiteEdges H).card : ℝ) := Nat.cast_nonneg _
  have h₂ : 0 ≤ ((finiteEdges H \ finiteEdges G).card : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith
end Erdos1017.FractionalGraph
end
end
-- FractionalGraphCounts
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators
variable {n t : ℕ}
open scoped Classical
theorem ordered_edge_count (G : SimpleGraph (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (1 : ℕ) else 0) = 2 * G.edgeSet.ncard := by
  classical
  have hdegree (i : Fin n) : (∑ j : Fin n, if G.Adj i j then (1 : ℕ) else 0) = G.degree i := by
    rw [← G.card_neighborFinset_eq_degree]
    have hset : (Finset.univ.filter fun j => G.Adj i j) = G.neighborFinset i := by
      ext j
      simp
    simpa using congrArg Finset.card hset
  simp_rw [hdegree]
  rw [G.sum_degrees_eq_twice_card_edges]
  congr 1
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
theorem edge_count_blowup (G : SimpleGraph (Fin n)) (t : ℕ) :
    (blowup G t).edgeSet.ncard = t ^ 2 * G.edgeSet.ncard := by
  classical
  have hsum : (∑ u : Fin (n * t), ∑ v : Fin (n * t),
      if (blowup G t).Adj u v then (1 : ℕ) else 0) =
      t ^ 2 * (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (1 : ℕ) else 0) := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp_rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Fintype.sum_prod_type]
    have hadj (i j : Fin n) (a b : Fin t) :
        (blowup G t).Adj (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) ↔ G.Adj i j := by
      change G.Adj (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j, b))).1 ↔ _
      simp only [Equiv.symm_apply_apply]
    simp only [hadj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp_rw [← Finset.mul_sum]
    ring
  rw [ordered_edge_count, ordered_edge_count] at hsum
  nlinarith [hsum]
end Erdos1017.FractionalGraph
end
end
-- FractionalGraphEmbedding
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators
variable {n m : ℕ}
def embeddedWeights (G : SimpleGraph (Fin n)) (f : Fin n ↪ Fin m) (w : Clique G → ℝ) :
    Finset (Fin m) → ℝ := sampleWeights w (fun K => K.val.map f)
theorem embedded_clique (G : SimpleGraph (Fin n)) (f : Fin n ↪ Fin m) (K : Clique G) :
    (G.map f).IsClique (K.val.map f : Set (Fin m)) := by
  intro u hu v hv huv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
  exact SimpleGraph.map_adj_apply.mpr (K.property.2 hi hj (fun h => huv (congrArg f h)))
theorem embeddedWeights_feasible (G : SimpleGraph (Fin n)) (f : Fin n ↪ Fin m)
    (w : Clique G → ℝ) (hw : Feasible G w) : SubsetFeasible (G.map f) (embeddedWeights G f w) := by
  refine ⟨sampleWeights_nonneg _ _ hw.1,
    sampleWeights_supported _ _ _ (embedded_clique G f), ?_⟩
  intro u v huv
  obtain ⟨i, j, hij, rfl, rfl⟩ := (SimpleGraph.map_adj f G u v).mp huv
  rw [embeddedWeights, sampleWeights_pairLoad _ _ _ _ huv.ne]
  simp only [Finset.mem_map']
  have hm := (moment_apply G w ⟨s(i, j), (SimpleGraph.mem_edgeSet G).mpr hij⟩).symm.trans
    (congrFun hw.2 ⟨s(i, j), (SimpleGraph.mem_edgeSet G).mpr hij⟩)
  simpa [column, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
    Finset.singleton_subset_iff] using hm
theorem value_map_le (G : SimpleGraph (Fin n)) (f : Fin n ↪ Fin m) :
    value (G.map f) ≤ value G := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal G
  rw [value_eq_optimal G w hw hmin]
  exact (value_le_subset_cost _ _ (embeddedWeights_feasible G f w hw)).trans
    (sampleWeights_cost_le _ _ hw.1)
def restrictedSet (f : Fin n ↪ Fin m) (S : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun i => f i ∈ S
@[simp] theorem mem_restrictedSet (f : Fin n ↪ Fin m) (S : Finset (Fin m)) (i : Fin n) :
    i ∈ restrictedSet f S ↔ f i ∈ S := by simp [restrictedSet]
def restrictedWeights (G : SimpleGraph (Fin n)) (f : Fin n ↪ Fin m)
    (w : Clique (G.map f) → ℝ) : Finset (Fin n) → ℝ :=
  sampleWeights w (fun K => restrictedSet f K.val)
theorem restricted_clique (G : SimpleGraph (Fin n)) (f : Fin n ↪ Fin m)
    (K : Clique (G.map f)) : G.IsClique (restrictedSet f K.val : Set (Fin n)) := by
  intro i hi j hj hij
  exact SimpleGraph.map_adj_apply.mp (K.property.2
    ((mem_restrictedSet f K.val i).mp hi) ((mem_restrictedSet f K.val j).mp hj)
    (fun h => hij (f.injective h)))
theorem restrictedWeights_feasible (G : SimpleGraph (Fin n)) (f : Fin n ↪ Fin m)
    (w : Clique (G.map f) → ℝ) (hw : Feasible (G.map f) w) :
    SubsetFeasible G (restrictedWeights G f w) := by
  refine ⟨sampleWeights_nonneg _ _ hw.1,
    sampleWeights_supported _ _ _ (restricted_clique G f), ?_⟩
  intro i j hij
  rw [restrictedWeights, sampleWeights_pairLoad _ _ _ _ hij.ne]
  simp only [mem_restrictedSet]
  have hab : (G.map f).Adj (f i) (f j) := SimpleGraph.map_adj_apply.mpr hij
  let e : Edge (G.map f) := ⟨s(f i, f j), (SimpleGraph.mem_edgeSet _).mpr hab⟩
  have hm := (moment_apply _ w e).symm.trans (congrFun hw.2 e)
  simpa [column, e, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
    Finset.singleton_subset_iff] using hm
theorem value_map (G : SimpleGraph (Fin n)) (f : Fin n ↪ Fin m) : value (G.map f) = value G := by
  apply le_antisymm (value_map_le G f)
  obtain ⟨w, hw, hmin⟩ := exists_optimal (G.map f)
  rw [value_eq_optimal _ w hw hmin]
  exact (value_le_subset_cost _ _ (restrictedWeights_feasible G f w hw)).trans
    (sampleWeights_cost_le _ _ hw.1)
theorem edge_count_map (G : SimpleGraph (Fin n)) (f : Fin n ↪ Fin m) :
    (G.map f).edgeSet.ncard = G.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ f.sym2Map.injective
end Erdos1017.FractionalGraph
end
end
-- FractionalExtremal
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators
variable {n : ℕ}
def extremal (n k : ℕ) : ℝ :=
  sSup (insert 0 {c | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ value G = c})
theorem extremal_set_finite (n k : ℕ) :
    (insert (0 : ℝ) {c | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ value G = c}).Finite := by
  apply Set.Finite.insert
  apply (Set.finite_range (fun G : SimpleGraph (Fin n) => value G)).subset
  rintro c ⟨G, _, rfl⟩
  exact Set.mem_range_self G
theorem extremal_nonneg (n k : ℕ) : 0 ≤ extremal n k :=
  le_csSup (extremal_set_finite n k).bddAbove (Set.mem_insert 0 _)
theorem value_le_extremal (G : SimpleGraph (Fin n)) : value G ≤ extremal n G.edgeSet.ncard :=
  le_csSup (extremal_set_finite n _).bddAbove (Set.mem_insert_of_mem _ ⟨G, rfl, rfl⟩)
theorem value_le_edge_count (G : SimpleGraph (Fin n)) : value G ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨P, hP, hc⟩ := G.exists_isCliqueEdgePartition_card_eq
  have hmin := value_le_cliquePartitionNumber G
  have hcp : Erdos1017.cliquePartitionNumber G ≤ G.edgeFinset.card :=
    (Erdos1017.cliquePartitionNumber_le_iff G).mpr ⟨P, hP, hc.le⟩
  have he : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [he]
  exact hmin.trans (by exact_mod_cast hcp)
theorem extremal_le (n k : ℕ) : extremal n k ≤ k := by
  apply csSup_le (Set.insert_nonempty 0 _)
  rintro c (rfl | ⟨G, hG, rfl⟩)
  · exact Nat.cast_nonneg _
  · simpa [hG] using value_le_edge_count G
theorem extremal_attained_of_exists (k : ℕ)
    (hex : ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ value G = extremal n k := by
  have hmem := (Set.insert_nonempty (0 : ℝ)
    {c | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ value G = c}).csSup_mem
    (extremal_set_finite n k)
  rcases hmem with hzero | hG
  · obtain ⟨G, hG⟩ := hex
    refine ⟨G, hG, le_antisymm ?_ ?_⟩
    · simpa [hG] using value_le_extremal G
    · change sSup _ ≤ value G
      rw [hzero]
      exact value_nonneg G
  · exact hG
theorem edgeSet_from_subset (G : SimpleGraph (Fin n)) (S : Finset (Sym2 (Fin n)))
    (hS : (S : Set (Sym2 (Fin n))) ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).edgeSet = (S : Set (Sym2 (Fin n))) := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h => h.1
  · intro he
    exact ⟨he, G.edgeSet_subset_compl_diagSet (hS he)⟩
theorem exists_subgraph_edge_count (G : SimpleGraph (Fin n)) (k : ℕ)
    (hk : k ≤ G.edgeSet.ncard) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ H.edgeSet.ncard = k := by
  classical
  have hcard : (finiteEdges G).card = G.edgeSet.ncard := by
    unfold finiteEdges
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  obtain ⟨S, hS, hSk⟩ := Finset.exists_subset_card_eq (hcard ▸ hk)
  have hsub : (S : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
    intro e he
    have := hS he
    simpa [finiteEdges] using this
  refine ⟨SimpleGraph.fromEdgeSet S, ?_, ?_⟩
  · rw [← SimpleGraph.fromEdgeSet_edgeSet G]
    exact SimpleGraph.fromEdgeSet_mono hsub
  · rw [edgeSet_from_subset G S hsub, Set.ncard_coe_finset, hSk]
theorem exists_graph_edge_count (n k : ℕ) (hk : k ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k := by
  classical
  have htop : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  obtain ⟨G, _, hG⟩ := exists_subgraph_edge_count ⊤ k (htop ▸ hk)
  exact ⟨G, hG⟩
theorem extremal_attained (n k : ℕ) (hk : k ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ value G = extremal n k :=
  extremal_attained_of_exists k (exists_graph_edge_count n k hk)
theorem finiteEdges_card (G : SimpleGraph (Fin n)) : (finiteEdges G).card = G.edgeSet.ncard := by
  classical
  unfold finiteEdges
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
theorem finiteEdges_mono {G H : SimpleGraph (Fin n)} (h : G ≤ H) :
    finiteEdges G ⊆ finiteEdges H := by
  classical
  exact SimpleGraph.edgeFinset_mono h
theorem exists_supergraph_edge_count (G : SimpleGraph (Fin n)) (k : ℕ)
    (hG : G.edgeSet.ncard ≤ k) (hk : k ≤ n.choose 2) :
    ∃ H : SimpleGraph (Fin n), G ≤ H ∧ H.edgeSet.ncard = k := by
  classical
  have htop : (finiteEdges (⊤ : SimpleGraph (Fin n))).card = n.choose 2 := by
    have h := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    simp only [Fintype.card_fin] at h
    convert h using 1
    congr 1
    ext e
    simp [finiteEdges]
  obtain ⟨S, hGS, hStop, hSk⟩ := Finset.exists_subsuperset_card_eq
    (finiteEdges_mono (show G ≤ ⊤ from le_top)) ((finiteEdges_card G).symm ▸ hG) (htop ▸ hk)
  have hsub : (S : Set (Sym2 (Fin n))) ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet := by
    intro e he
    have := hStop he
    simpa [finiteEdges] using this
  refine ⟨SimpleGraph.fromEdgeSet S, ?_, ?_⟩
  · rw [← SimpleGraph.fromEdgeSet_edgeSet G]
    apply SimpleGraph.fromEdgeSet_mono
    intro e he
    apply hGS
    simpa [finiteEdges] using he
  · rw [edgeSet_from_subset ⊤ S hsub, Set.ncard_coe_finset, hSk]
theorem value_bounds_of_subgraph (G H : SimpleGraph (Fin n)) (hGH : G ≤ H) :
    value H ≤ value G + (H.edgeSet.ncard : ℝ) - G.edgeSet.ncard ∧
      value G ≤ value H + 3 * ((H.edgeSet.ncard : ℝ) - G.edgeSet.ncard) := by
  have hsub := finiteEdges_mono hGH
  have hcard := Finset.card_le_card hsub
  have hdiff : (finiteEdges G \ finiteEdges H) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
  have hcount : ((finiteEdges H \ finiteEdges G).card : ℝ) =
      (H.edgeSet.ncard : ℝ) - G.edgeSet.ncard := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub hcard, finiteEdges_card, finiteEdges_card]
  have h₁ := value_le_edit_cost G H
  have h₂ := value_le_edit_cost H G
  rw [hdiff, Finset.card_empty, Nat.cast_zero, hcount] at h₁ h₂
  constructor <;> linarith
theorem extremal_edit_bounds (n k₁ k₂ : ℕ) (h₁₂ : k₁ ≤ k₂) (h₂ : k₂ ≤ n.choose 2) :
    extremal n k₂ ≤ extremal n k₁ + (k₂ : ℝ) - k₁ ∧
      extremal n k₁ ≤ extremal n k₂ + 3 * ((k₂ : ℝ) - k₁) := by
  constructor
  · obtain ⟨H, hH, hvH⟩ := extremal_attained n k₂ h₂
    obtain ⟨G, hGH, hG⟩ := exists_subgraph_edge_count H k₁ (hH ▸ h₁₂)
    have hbound := (value_bounds_of_subgraph G H hGH).1
    have hmax := value_le_extremal G
    rw [hG] at hmax hbound
    rw [hH, hvH] at hbound
    linarith
  · obtain ⟨G, hG, hvG⟩ := extremal_attained n k₁ (h₁₂.trans h₂)
    obtain ⟨H, hGH, hH⟩ := exists_supergraph_edge_count G k₂ (hG ▸ h₁₂) h₂
    have hbound := (value_bounds_of_subgraph G H hGH).2
    have hmax := value_le_extremal H
    rw [hH] at hmax hbound
    rw [hG, hvG] at hbound
    linarith
theorem extremal_abs_sub_le (n k l : ℕ) (hk : k ≤ n.choose 2) (hl : l ≤ n.choose 2) :
    |extremal n k - extremal n l| ≤ 3 * |(k : ℝ) - l| := by
  rcases le_total k l with hkl | hlk
  · have h := extremal_edit_bounds n k l hkl hl
    have hcast : (k : ℝ) ≤ l := by exact_mod_cast hkl
    rw [abs_of_nonpos (sub_nonpos.mpr hcast), abs_le]
    constructor <;> linarith [h.1, h.2]
  · have h := extremal_edit_bounds n l k hlk hk
    have hcast : (l : ℝ) ≤ k := by exact_mod_cast hlk
    rw [abs_of_nonneg (sub_nonneg.mpr hcast), abs_le]
    constructor <;> linarith [h.1, h.2]
theorem edge_count_le_choose (G : SimpleGraph (Fin n)) : G.edgeSet.ncard ≤ n.choose 2 := by
  classical
  rw [← finiteEdges_card]
  simpa only [finiteEdges, Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two
theorem value_le_extremal_edit (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k ≤ n.choose 2) :
    value G ≤ extremal n k + 3 * |(G.edgeSet.ncard : ℝ) - k| := by
  have h := extremal_abs_sub_le n G.edgeSet.ncard k (edge_count_le_choose G) hk
  have hmax := value_le_extremal G
  have hle := (abs_le.mp h).2
  linarith
end Erdos1017.FractionalGraph
end
end
-- FractionalLimitFoundation
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators Topology
open Filter
variable {N : ℕ}
def paddedBlowup (G : SimpleGraph (Fin N)) (n : ℕ) : SimpleGraph (Fin n) :=
  (blowup G (n / N)).map (Fin.castLEEmb (Nat.mul_div_le n N))
theorem paddedBlowup_edge_count (G : SimpleGraph (Fin N)) (n : ℕ) :
    (paddedBlowup G n).edgeSet.ncard = (n / N) ^ 2 * G.edgeSet.ncard := by
  rw [paddedBlowup, edge_count_map, edge_count_blowup]
theorem paddedBlowup_value (G : SimpleGraph (Fin N)) (n : ℕ) (hN : 0 < N) (hn : N ≤ n) :
    value (paddedBlowup G n) = (n / N : ℕ) ^ 2 * value G := by
  rw [paddedBlowup, value_map, value_blowup G (Nat.div_pos hn hN)]
theorem tendsto_clone_ratio (hN : 0 < N) :
    Tendsto (fun n : ℕ => ((n / N : ℕ) : ℝ) / n) atTop (𝓝 ((N : ℝ)⁻¹)) := by
  have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
    (tendsto_mod_div_atTop_nhds_zero_nat hN)).div_const (N : ℝ)
  have heq : (fun n : ℕ => ((n / N : ℕ) : ℝ) / n) =ᶠ[atTop]
      (fun n : ℕ => (1 - ((n % N : ℕ) : ℝ) / n) / N) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    have hdiv : ((n % N : ℕ) : ℝ) + N * (n / N : ℕ) = n := by
      exact_mod_cast Nat.mod_add_div n N
    field_simp
    nlinarith [hdiv]
  apply Tendsto.congr' heq.symm
  simpa using h
theorem tendsto_paddedBlowup_value (G : SimpleGraph (Fin N)) (hN : 0 < N) :
    Tendsto (fun n : ℕ => value (paddedBlowup G n) / (n : ℝ) ^ 2) atTop
      (𝓝 (value G / (N : ℝ) ^ 2)) := by
  have h := (tendsto_clone_ratio hN).pow 2 |>.mul_const (value G)
  apply Tendsto.congr' (show _ =ᶠ[atTop] _ from ?_) (by simpa [div_eq_mul_inv, mul_comm] using h)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [paddedBlowup_value G n hN hn]
  ring
theorem tendsto_paddedBlowup_density (G : SimpleGraph (Fin N)) (hN : 0 < N) :
    Tendsto (fun n : ℕ => ((paddedBlowup G n).edgeSet.ncard : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 ((G.edgeSet.ncard : ℝ) / (N : ℝ) ^ 2)) := by
  have h := (tendsto_clone_ratio hN).pow 2 |>.mul_const (G.edgeSet.ncard : ℝ)
  convert h using 1
  · funext n
    rw [paddedBlowup_edge_count, Nat.cast_mul, Nat.cast_pow]
    ring
  · simp [div_eq_mul_inv, mul_comm]
theorem finite_graph_eventual_lower_along (G : SimpleGraph (Fin N)) (hN : 0 < N)
    (v k : ℕ → ℕ) (hv : Tendsto v atTop atTop)
    (hk : ∀ n, k n ≤ (v n).choose 2) (d a : ℝ)
    (hd : Tendsto (fun n : ℕ => (k n : ℝ) / (v n : ℝ) ^ 2) atTop (𝓝 d))
    (ha : a < value G / (N : ℝ) ^ 2 - 3 * |(G.edgeSet.ncard : ℝ) / (N : ℝ) ^ 2 - d|) :
    ∀ᶠ n : ℕ in atTop, a < extremal (v n) (k n) / (v n : ℝ) ^ 2 := by
  have hlim := ((tendsto_paddedBlowup_value G hN).comp hv).sub
    ((((tendsto_paddedBlowup_density G hN).comp hv).sub hd).abs.const_mul 3)
  filter_upwards [hlim.eventually (lt_mem_nhds ha), hv.eventually (eventually_gt_atTop 0)] with n hn hnpos
  have h := value_le_extremal_edit (paddedBlowup G (v n)) (k n) (hk n)
  have hden : 0 < (v n : ℝ) ^ 2 := pow_pos (by exact_mod_cast hnpos) _
  have hdiv := (div_le_div_iff_of_pos_right hden).mpr h
  rw [add_div, mul_div_assoc, ← abs_of_pos hden, ← abs_div, sub_div] at hdiv
  simp only [abs_of_pos hden] at hdiv
  simp only [Function.comp_apply] at hn
  linarith
theorem finite_graph_eventual_lower (G : SimpleGraph (Fin N)) (hN : 0 < N)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n.choose 2) (d a : ℝ)
    (hd : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 d))
    (ha : a < value G / (N : ℝ) ^ 2 - 3 * |(G.edgeSet.ncard : ℝ) / (N : ℝ) ^ 2 - d|) :
    ∀ᶠ n : ℕ in atTop, a < extremal n (k n) / (n : ℝ) ^ 2 :=
  finite_graph_eventual_lower_along G hN id k tendsto_id hk d a hd ha
end Erdos1017.FractionalGraph
end
end
-- FractionalDensityLimit
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped Topology
open Filter
def densityCandidates (d : ℝ) : Set ℝ :=
  {c | c = 0 ∨ ∃ N : ℕ, ∃ G : SimpleGraph (Fin (N + 1)),
    c = value G / ((N + 1 : ℕ) : ℝ) ^ 2 -
      3 * |(G.edgeSet.ncard : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 - d|}
def densityLimit (d : ℝ) : ℝ := sSup (densityCandidates d)
theorem normalized_value_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    value G / (n : ℝ) ^ 2 ≤ 1 := by
  have hcard := (edge_count_le_choose G).trans (Nat.choose_le_pow n 2)
  have hreal : (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hcard
  have hden : 0 < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast hn) _
  rw [div_le_one hden]
  exact (value_le_edge_count G).trans hreal
theorem densityCandidates_bddAbove (d : ℝ) : BddAbove (densityCandidates d) := by
  refine ⟨1, ?_⟩
  rintro c (rfl | ⟨N, G, rfl⟩)
  · norm_num
  · have h := normalized_value_le_one G (Nat.succ_pos N)
    linarith [abs_nonneg ((G.edgeSet.ncard : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 - d)]
theorem densityCandidates_nonempty (d : ℝ) : (densityCandidates d).Nonempty := ⟨0, Or.inl rfl⟩
theorem densityLimit_nonneg (d : ℝ) : 0 ≤ densityLimit d :=
  le_csSup (densityCandidates_bddAbove d) (Or.inl rfl)
theorem finite_graph_le_densityLimit {N : ℕ} (G : SimpleGraph (Fin N)) (hN : 0 < N) (d : ℝ) :
    value G / (N : ℝ) ^ 2 - 3 * |(G.edgeSet.ncard : ℝ) / (N : ℝ) ^ 2 - d| ≤ densityLimit d := by
  cases N with
  | zero => omega
  | succ N => exact le_csSup (densityCandidates_bddAbove d) (Or.inr ⟨N, G, rfl⟩)
theorem normalized_extremal_le_densityLimit (n k : ℕ) (hn : 0 < n) (hk : k ≤ n.choose 2)
    (d : ℝ) : extremal n k / (n : ℝ) ^ 2 ≤ densityLimit d + 3 * |(k : ℝ) / (n : ℝ) ^ 2 - d| := by
  obtain ⟨G, hG, hvG⟩ := extremal_attained n k hk
  have h := finite_graph_le_densityLimit G hn d
  rw [hG, hvG] at h
  linarith
theorem densityLimit_le_add (d e : ℝ) : densityLimit d ≤ densityLimit e + 3 * |d - e| := by
  apply csSup_le (densityCandidates_nonempty d)
  rintro c (rfl | ⟨N, G, rfl⟩)
  · linarith [densityLimit_nonneg e, abs_nonneg (d - e)]
  · have h := finite_graph_le_densityLimit G (Nat.succ_pos N) e
    have htri := abs_sub_le ((G.edgeSet.ncard : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2) d e
    linarith
theorem densityLimit_abs_sub_le (d e : ℝ) : |densityLimit d - densityLimit e| ≤ 3 * |d - e| := by
  have h₁ := densityLimit_le_add d e
  have h₂ := densityLimit_le_add e d
  rw [abs_sub_comm e d] at h₂
  rw [abs_le]
  constructor <;> linarith
theorem densityLimit_lipschitz : LipschitzWith 3 densityLimit := by
  apply LipschitzWith.of_dist_le_mul
  intro d e
  simpa only [Real.dist_eq, NNReal.coe_ofNat] using densityLimit_abs_sub_le d e
theorem densityLimit_continuous : Continuous densityLimit := densityLimit_lipschitz.continuous
theorem tendsto_extremal_of_density_along (v k : ℕ → ℕ) (hv : Tendsto v atTop atTop)
    (hk : ∀ n, k n ≤ (v n).choose 2) (d : ℝ)
    (hd : Tendsto (fun n : ℕ => (k n : ℝ) / (v n : ℝ) ^ 2) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => extremal (v n) (k n) / (v n : ℝ) ^ 2) atTop (𝓝 (densityLimit d)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨c, hc, hac⟩ := exists_lt_of_lt_csSup (densityCandidates_nonempty d) ha
    rcases hc with rfl | ⟨N, G, rfl⟩
    · exact Eventually.of_forall (fun n => hac.trans_le
        (div_nonneg (extremal_nonneg (v n) (k n)) (sq_nonneg _)))
    · exact finite_graph_eventual_lower_along G (Nat.succ_pos N) v k hv hk d a hd hac
  · intro b hb
    have hlim : Tendsto (fun n : ℕ => densityLimit d +
        3 * |(k n : ℝ) / (v n : ℝ) ^ 2 - d|) atTop (𝓝 (densityLimit d)) := by
      have hsub := hd.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => d) atTop (𝓝 d))
      have hc : Tendsto (fun _ : ℕ => densityLimit d) atTop (𝓝 (densityLimit d)) := tendsto_const_nhds
      simpa using hc.add (hsub.abs.const_mul 3)
    filter_upwards [hlim.eventually (gt_mem_nhds hb), hv.eventually (eventually_gt_atTop 0)] with n hn hnpos
    exact (normalized_extremal_le_densityLimit (v n) (k n) hnpos (hk n) d).trans_lt hn
theorem tendsto_extremal_of_density (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n.choose 2) (d : ℝ)
    (hd : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => extremal n (k n) / (n : ℝ) ^ 2) atTop (𝓝 (densityLimit d)) :=
  tendsto_extremal_of_density_along id k tendsto_id hk d hd
end Erdos1017.FractionalGraph
end
end
-- FractionalUniformLimit
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped Topology
open Filter
theorem normalized_edge_count_mem_Icc (n k : ℕ) (hk : k ≤ n.choose 2) :
    (k : ℝ) / (n : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (sq_nonneg _), ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · have hnpos : 0 < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast (Nat.pos_of_ne_zero hn)) _
    rw [div_le_one hnpos]
    exact_mod_cast hk.trans (Nat.choose_le_pow n 2)
theorem extremal_uniform_convergence (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, k ≤ n.choose 2 →
      |extremal n k / (n : ℝ) ^ 2 - densityLimit ((k : ℝ) / (n : ℝ) ^ 2)| < ε := by
  by_contra h
  push Not at h
  choose v hv k hk hbad using h
  have hvlim : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_id
  obtain ⟨d, _, φ, hφ, hd⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).tendsto_subseq
    (fun i => normalized_edge_count_mem_Icc (v i) (k i) (hk i))
  have hcost := tendsto_extremal_of_density_along (v ∘ φ) (k ∘ φ)
    (hvlim.comp hφ.tendsto_atTop) (fun i => hk (φ i)) d hd
  have hvalue := densityLimit_continuous.continuousAt.tendsto.comp hd
  have hzero : Tendsto (fun i : ℕ =>
      |extremal (v (φ i)) (k (φ i)) / (v (φ i) : ℝ) ^ 2 -
        densityLimit ((k (φ i) : ℝ) / (v (φ i) : ℝ) ^ 2)|) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, abs_zero] using (hcost.sub hvalue).abs
  obtain ⟨i, hi⟩ := (hzero.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hbad (φ i))) hi
def uniformError (n : ℕ) : ℝ :=
  (Finset.range (n.choose 2 + 1)).sup' ⟨0, by simp⟩
    (fun k => |extremal n k / (n : ℝ) ^ 2 - densityLimit ((k : ℝ) / (n : ℝ) ^ 2)|)
theorem uniformError_nonneg (n : ℕ) : 0 ≤ uniformError n := by
  unfold uniformError
  have h := Finset.le_sup'
    (fun k => |extremal n k / (n : ℝ) ^ 2 - densityLimit ((k : ℝ) / (n : ℝ) ^ 2)|)
    (show 0 ∈ Finset.range (n.choose 2 + 1) by simp)
  exact (abs_nonneg _).trans h
theorem tendsto_uniformError : Tendsto uniformError atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (uniformError_nonneg n))
  · intro b hb
    obtain ⟨N, hN⟩ := extremal_uniform_convergence (b / 2) (by linarith)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hmax : uniformError n ≤ b / 2 := by
      apply Finset.sup'_le
      intro k hk
      exact (hN n hn k (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk)).le
    linarith
end Erdos1017.FractionalGraph
end
end
-- FractionalCanonicalLimit
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped Topology
open Filter
def canonicalCount (n : ℕ) (d : ℝ) : ℕ := min ⌊d * (n : ℝ) ^ 2⌋₊ (n.choose 2)
theorem canonicalCount_le (n : ℕ) (d : ℝ) : canonicalCount n d ≤ n.choose 2 := min_le_right _ _
theorem tendsto_inverse_square :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  simpa only [div_pow, one_pow, zero_pow (by decide : 2 ≠ 0)] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
theorem tendsto_floor_density (d : ℝ) (hd : 0 ≤ d) :
    Tendsto (fun n : ℕ => (⌊d * (n : ℝ) ^ 2⌋₊ : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 d) := by
  have hconst : Tendsto (fun _ : ℕ => d) atTop (𝓝 d) := tendsto_const_nhds
  have hlower : Tendsto (fun n : ℕ => d - 1 / (n : ℝ) ^ 2) atTop (𝓝 d) := by
    simpa only [sub_zero] using hconst.sub tendsto_inverse_square
  apply hlower.squeeze' hconst
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hden : 0 < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast hn) _
    rw [le_div_iff₀ hden]
    have hfloor := Nat.lt_floor_add_one (d * (n : ℝ) ^ 2)
    have hcancel : (d - 1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = d * (n : ℝ) ^ 2 - 1 := by
      field_simp
    rw [hcancel]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hden : 0 < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast hn) _
    rw [div_le_iff₀ hden]
    exact Nat.floor_le (mul_nonneg hd (sq_nonneg _))
theorem tendsto_complete_density :
    Tendsto (fun n : ℕ => (n.choose 2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hc.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).div_const 2
  apply Tendsto.congr' (show _ =ᶠ[atTop] _ from ?_) (by simpa using h)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [Nat.cast_choose_two]
  field_simp
theorem tendsto_canonical_density (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Tendsto (fun n : ℕ => (canonicalCount n d : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 d) := by
  have h := (tendsto_floor_density d hd.1).min tendsto_complete_density
  rw [min_eq_left hd.2] at h
  convert h using 1
  funext n
  simp only [canonicalCount, Nat.cast_min, min_div_div_right (sq_nonneg (n : ℝ))]
theorem tendsto_canonical_extremal (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Tendsto (fun n : ℕ => extremal n (canonicalCount n d) / (n : ℝ) ^ 2)
      atTop (𝓝 (densityLimit d)) :=
  tendsto_extremal_of_density (fun n => canonicalCount n d) (fun n => canonicalCount_le n d)
    d (tendsto_canonical_density d hd)
theorem canonicalCount_mono (n : ℕ) {d e : ℝ} (hde : d ≤ e) :
    canonicalCount n d ≤ canonicalCount n e :=
  min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right hde (sq_nonneg _))) le_rfl
theorem densityLimit_edit_bounds (d e : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) (1 / 2))
    (he : e ∈ Set.Icc (0 : ℝ) (1 / 2)) (hde : d ≤ e) :
    densityLimit e ≤ densityLimit d + (e - d) ∧
      densityLimit d ≤ densityLimit e + 3 * (e - d) := by
  have hdlim := tendsto_canonical_extremal d hd
  have helim := tendsto_canonical_extremal e he
  have hdiff := (tendsto_canonical_density e he).sub (tendsto_canonical_density d hd)
  constructor
  · apply le_of_tendsto_of_tendsto helim (hdlim.add hdiff)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := (extremal_edit_bounds n (canonicalCount n d) (canonicalCount n e)
      (canonicalCount_mono n hde) (canonicalCount_le n e)).1
    have hden : 0 < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast hn) _
    have hdiv := (div_le_div_iff_of_pos_right hden).mpr h
    simpa only [sub_div, add_div, add_sub_assoc] using hdiv
  · apply le_of_tendsto_of_tendsto hdlim (helim.add (hdiff.const_mul 3))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := (extremal_edit_bounds n (canonicalCount n d) (canonicalCount n e)
      (canonicalCount_mono n hde) (canonicalCount_le n e)).2
    have hden : 0 < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast hn) _
    have hdiv := (div_le_div_iff_of_pos_right hden).mpr h
    simpa only [add_div, mul_div_assoc, sub_div] using hdiv
end Erdos1017.FractionalGraph
end
end
-- FractionalLimitEndpoints
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators Topology
open Filter
theorem extremal_zero (n : ℕ) : extremal n 0 = 0 :=
  le_antisymm (by simpa using extremal_le n 0) (extremal_nonneg n 0)
theorem densityLimit_zero : densityLimit 0 = 0 := by
  have h := tendsto_extremal_of_density (fun _ => 0) (fun _ => Nat.zero_le _) 0
    (by simp)
  simp only [extremal_zero, zero_div] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
theorem finiteEdges_top_card (n : ℕ) : (finiteEdges (⊤ : SimpleGraph (Fin n))).card = n.choose 2 := by
  classical
  have h := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  simp only [Fintype.card_fin] at h
  convert h using 1
  congr 1
  ext e
  simp [finiteEdges]
theorem graph_eq_top_of_edge_count {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.edgeSet.ncard = n.choose 2) : G = ⊤ := by
  have hsub := finiteEdges_mono (show G ≤ ⊤ from le_top)
  have heq : finiteEdges G = finiteEdges ⊤ := Finset.eq_of_subset_of_card_le hsub (by
    rw [finiteEdges_top_card, finiteEdges_card, hG])
  apply SimpleGraph.edgeSet_injective
  ext e
  have hmem := congrArg (fun S => e ∈ S) heq
  simpa [finiteEdges] using hmem
theorem value_top_le_one (n : ℕ) (hn : 2 ≤ n) : value (⊤ : SimpleGraph (Fin n)) ≤ 1 := by
  let w : Finset (Fin n) → ℝ := fun S => if S = Finset.univ then 1 else 0
  have hw : SubsetFeasible (⊤ : SimpleGraph (Fin n)) w := by
    refine ⟨?_, ?_, ?_⟩
    · intro S
      simp only [w]
      split_ifs <;> norm_num
    · intro S hS
      have heq : S = Finset.univ := by
        by_contra hne
        exact hS (by simp [w, hne])
      subst S
      refine ⟨by simpa using hn, ?_⟩
      intro i _ j _ hij
      exact hij
    · intro i j _
      simpa [w] using pairLoad_single (Finset.univ : Finset (Fin n)) 1 i j
  have h := value_le_subset_cost _ w hw
  simpa [w] using h
theorem extremal_complete_le_one (n : ℕ) (hn : 2 ≤ n) : extremal n (n.choose 2) ≤ 1 := by
  obtain ⟨G, hG, hvG⟩ := extremal_attained n (n.choose 2) le_rfl
  rw [graph_eq_top_of_edge_count G hG] at hvG
  rw [← hvG]
  exact value_top_le_one n hn
theorem densityLimit_half : densityLimit (1 / 2) = 0 := by
  have h := tendsto_extremal_of_density (fun n => n.choose 2) (fun _ => le_rfl)
    (1 / 2) tendsto_complete_density
  have hzero : Tendsto (fun n : ℕ => extremal n (n.choose 2) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).squeeze'
      tendsto_inverse_square
    · exact Eventually.of_forall (fun n => div_nonneg (extremal_nonneg _ _) (sq_nonneg _))
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact div_le_div_of_nonneg_right (extremal_complete_le_one n hn) (sq_nonneg _)
  exact tendsto_nhds_unique h hzero
end Erdos1017.FractionalGraph
end
end
-- FractionalBipartite
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators Topology
open Filter
variable {n : ℕ}
theorem clique_card_two_of_coloring (G : SimpleGraph (Fin n)) (f : Fin n → Fin 2)
    (hf : ∀ i j, G.Adj i j → f i ≠ f j) (K : Clique G) : K.val.card = 2 := by
  have hinj : Set.InjOn f (K.val : Set (Fin n)) := by
    intro i hi j hj heq
    by_contra hij
    exact hf i j (K.property.2 hi hj hij) heq
  have hcard := Finset.card_le_card (Finset.subset_univ (K.val.image f))
  rw [Finset.card_image_of_injOn hinj] at hcard
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact le_antisymm hcard K.property.1
theorem column_sum_of_card_two (G : SimpleGraph (Fin n)) (K : Clique G)
    (hK : K.val.card = 2) : (∑ e : Edge G, column G K e) = 1 := by
  classical
  obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hK
  have hu : u ∈ K.val := by simp [hpair]
  have hv : v ∈ K.val := by simp [hpair]
  let e : Edge G := ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr (K.property.2 hu hv huv)⟩
  rw [Finset.sum_eq_single e]
  · simp [column, e, hpair, Sym2.toFinset_mk_eq]
  · intro z _ hze
    have hnot : ¬ z.val.toFinset ⊆ K.val := by
      intro hz
      apply hze
      apply Subtype.ext
      obtain ⟨z, hzG⟩ := z
      induction z using Sym2.ind with
      | h a b =>
        have hab := (SimpleGraph.mem_edgeSet G).mp hzG
        simp only [hpair, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
          Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ⟨ha | ha, hb | hb⟩
        · subst a; subst b; exact (hab.ne rfl).elim
        · subst a; subst b; rfl
        · subst a; subst b; exact Sym2.eq_swap
        · subst a; subst b; exact (hab.ne rfl).elim
    simp [column, hnot]
  · simp
theorem value_eq_edge_count_of_coloring (G : SimpleGraph (Fin n)) (f : Fin n → Fin 2)
    (hf : ∀ i j, G.Adj i j → f i ≠ f j) : value G = G.edgeSet.ncard := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal G
  rw [value_eq_optimal G w hw hmin]
  have hload (e : Edge G) : (∑ K, w K * column G K e) = 1 :=
    (moment_apply G w e).symm.trans (congrFun hw.2 e)
  have hsum := congrArg (fun f : Edge G → ℝ => ∑ e, f e) (funext hload)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.mul_sum, column_sum_of_card_two G _ (clique_card_two_of_coloring G f hf _),
    mul_one] at hsum
  have hcard : Fintype.card (Edge G) = G.edgeSet.ncard := by
    let : Fintype G.edgeSet := Fintype.ofFinite _
    let e : Edge G ≃ G.edgeSet :=
      { toFun e := ⟨e.val, e.property⟩
        invFun e := ⟨e.val, e.property⟩
        left_inv e := by cases e; rfl
        right_inv e := by cases e; rfl }
    exact (Fintype.card_congr e).trans (Set.fintypeCard_eq_ncard G.edgeSet)
  simpa only [FinitePrimal.cost, hcard] using hsum
theorem balanced_bipartite_edge_count (t : ℕ) :
    (blowup (⊤ : SimpleGraph (Fin 2)) t).edgeSet.ncard = t ^ 2 := by
  rw [edge_count_blowup]
  have htop : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [← finiteEdges_card, finiteEdges_top_card]
    norm_num
  simp only [htop, mul_one]
theorem extremal_even_sparse (t k : ℕ) (hk : k ≤ t ^ 2) : extremal (2 * t) k = k := by
  apply le_antisymm (extremal_le _ _)
  obtain ⟨G, hG, hcount⟩ := exists_subgraph_edge_count
    (blowup (⊤ : SimpleGraph (Fin 2)) t) k ((balanced_bipartite_edge_count t).symm ▸ hk)
  have hf : ∀ i j, G.Adj i j → (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 := by
    intro i j hij
    exact hG hij
  have hvalue := value_eq_edge_count_of_coloring G (fun i => (finProdFinEquiv.symm i).1) hf
  have hmax := value_le_extremal G
  simpa only [hvalue, hcount] using hmax
theorem densityLimit_eq_self (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) (1 / 4)) : densityLimit d = d := by
  let k : ℕ → ℕ := fun t => ⌊d * (2 * t : ℕ) ^ 2⌋₊
  have hk (t : ℕ) : k t ≤ t ^ 2 := by
    apply Nat.floor_le_of_le
    have h := mul_le_mul_of_nonneg_right hd.2 (sq_nonneg (2 * (t : ℝ)))
    push_cast
    nlinarith [h]
  have hadmissible (t : ℕ) : k t ≤ (2 * t).choose 2 := by
    have h := edge_count_le_choose (blowup (⊤ : SimpleGraph (Fin 2)) t)
    rw [balanced_bipartite_edge_count] at h
    exact (hk t).trans h
  have hv : Tendsto (fun t : ℕ => 2 * t) atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ 2 * t by omega) tendsto_id
  have hdensity : Tendsto (fun t : ℕ => (k t : ℝ) / (2 * t : ℕ) ^ 2) atTop (𝓝 d) :=
    (tendsto_floor_density d hd.1).comp hv
  have hcost := tendsto_extremal_of_density_along (fun t => 2 * t) k hv hadmissible d hdensity
  simp only [extremal_even_sparse _ _ (hk _)] at hcost
  exact tendsto_nhds_unique hcost hdensity
end Erdos1017.FractionalGraph
end
end
-- WeightedGraphDual
section
noncomputable section
namespace Erdos1017.WeightedGraph
open scoped BigOperators
open FractionalGraph
variable {n m : ℕ}
def charge (y : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ i, ∑ j, if i ∈ S ∧ j ∈ S then y i j else 0) / 2
def objective (w : Fin n → ℝ) (y : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, y i j * (w i * w j)) / 2
def DualFeasible (G : SimpleGraph (Fin n)) (y : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, y i j = y j i) ∧ (∀ i j, ¬G.Adj i j → y i j = 0) ∧
    ∀ S : Finset (Fin n), G.IsClique (S : Set (Fin n)) → charge y S ≤ 1
theorem charge_eq_sum (y : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    charge y S = (∑ i ∈ S, ∑ j ∈ S, y i j) / 2 := by
  have hterm (i j : Fin n) : (if i ∈ S ∧ j ∈ S then y i j else 0) =
      if i ∈ S then (if j ∈ S then y i j else 0) else 0 := by
    split_ifs <;> simp_all
  simp only [charge, hterm, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
theorem weighted_charge_identity (y : Fin n → Fin n → ℝ) (w : Finset (Fin n) → ℝ) :
    (∑ S, w S * charge y S) = (∑ i, ∑ j, y i j * pairLoad w i j) / 2 := by
  simp only [charge, mul_div, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pairLoad, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> ring
theorem dual_objective_le_subset_cost (G : SimpleGraph (Fin n)) (y : Fin n → Fin n → ℝ)
    (hy : DualFeasible G y) (w : Finset (Fin n) → ℝ) (hw : SubsetFeasible G w) :
    objective (fun _ => 1) y ≤ ∑ S, w S := by
  have hcharge : objective (fun _ => 1) y = ∑ S, w S * charge y S := by
    rw [weighted_charge_identity]
    unfold objective
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : G.Adj i j
    · simp [hw.2.2 i j hij]
    · simp [hy.2.1 i j hij]
  rw [hcharge]
  apply Finset.sum_le_sum
  intro S _
  by_cases hz : w S = 0
  · simp [hz]
  · have hS := hw.2.1 S hz
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hy.2.2 S hS.2) (hw.1 S)
theorem dual_objective_le_value (G : SimpleGraph (Fin n)) (y : Fin n → Fin n → ℝ)
    (hy : DualFeasible G y) : objective (fun _ => 1) y ≤ value G := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal G
  rw [value_eq_optimal G w hw hmin]
  have h := dual_objective_le_subset_cost G y hy (extendWeights G w) (extendWeights_feasible G w hw)
  have hcost := extendWeights_sum G w (fun _ => 1)
  simp only [mul_one] at hcost
  simpa only [hcost, FinitePrimal.cost] using h
theorem image_clique_of_comap (G : SimpleGraph (Fin n)) (π : Fin m → Fin n)
    (S : Finset (Fin m)) (hS : (G.comap π).IsClique (S : Set (Fin m))) :
    G.IsClique (S.image π : Set (Fin n)) := by
  intro i hi j hj hij
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
  exact hS hu hv (fun h => hij (congrArg π h))
theorem injective_on_comap_clique (G : SimpleGraph (Fin n)) (π : Fin m → Fin n)
    (S : Finset (Fin m)) (hS : (G.comap π).IsClique (S : Set (Fin m))) :
    Set.InjOn π (S : Set (Fin m)) := by
  intro i hi j hj heq
  by_contra hij
  have h := hS hi hj hij
  change G.Adj (π i) (π j) at h
  rw [heq] at h
  exact G.irrefl h
theorem charge_comap (G : SimpleGraph (Fin n)) (π : Fin m → Fin n)
    (y : Fin n → Fin n → ℝ) (S : Finset (Fin m))
    (hS : (G.comap π).IsClique (S : Set (Fin m))) :
    charge (fun i j => y (π i) (π j)) S = charge y (S.image π) := by
  rw [charge_eq_sum, charge_eq_sum]
  rw [Finset.sum_image (injective_on_comap_clique G π S hS)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact (Finset.sum_image (injective_on_comap_clique G π S hS)).symm
theorem dualFeasible_comap (G : SimpleGraph (Fin n)) (π : Fin m → Fin n)
    (y : Fin n → Fin n → ℝ) (hy : DualFeasible G y) :
    DualFeasible (G.comap π) (fun i j => y (π i) (π j)) := by
  refine ⟨fun i j => hy.1 _ _, fun i j hij => hy.2.1 _ _ hij, ?_⟩
  intro S hS
  rw [charge_comap G π y S hS]
  exact hy.2.2 _ (image_clique_of_comap G π S hS)
end Erdos1017.WeightedGraph
end
end
-- CappedFiniteRepair
section
noncomputable section
namespace Erdos1017.WeightedGraph
variable {n : ℕ}
theorem dual_charge_le_one_add_three_missing (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (y : Fin n → Fin n → ℝ) (hy : DualFeasible G y) :
    objective (fun _ => 1) y ≤ 1 + 3 *
      ((FractionalGraph.finiteEdges (⊤ : SimpleGraph (Fin n)) \
        FractionalGraph.finiteEdges G).card : ℝ) := by
  have hsub := FractionalGraph.finiteEdges_mono (show G ≤ ⊤ from le_top)
  have h := FractionalGraph.value_le_edit_cost (⊤ : SimpleGraph (Fin n)) G
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub] at h
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at h
  linarith [dual_objective_le_value G y hy, FractionalGraph.value_top_le_one n hn]
theorem dual_charge_minus_three_missing_le_one (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (y : Fin n → Fin n → ℝ) (hy : DualFeasible G y) :
    objective (fun _ => 1) y - 3 *
      ((FractionalGraph.finiteEdges (⊤ : SimpleGraph (Fin n)) \
        FractionalGraph.finiteEdges G).card : ℝ) ≤ 1 := by
  linarith [dual_charge_le_one_add_three_missing G hn y hy]
end Erdos1017.WeightedGraph
end
end
-- CappedColorConfiguration
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {n : ℕ}
def pairColor (c : CliquePair n → CappedColor) (i j : Fin n) : CappedColor :=
  if h : i < j then c ⟨(i, j), h⟩
  else if h : j < i then c ⟨(j, i), h⟩ else CappedColor.absent
@[simp] theorem pairColor_self (c : CliquePair n → CappedColor) (i : Fin n) :
    pairColor c i i = CappedColor.absent := by simp [pairColor]
theorem pairColor_symm (c : CliquePair n → CappedColor) (i j : Fin n) :
    pairColor c i j = pairColor c j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [pairColor, h, not_lt.mpr h.le]
  · rfl
  · simp [pairColor, h, not_lt.mpr h.le]
theorem pairColor_lt (c : CliquePair n → CappedColor) (i j : Fin n) (h : i < j) :
    pairColor c i j = c ⟨(i, j), h⟩ := by simp [pairColor, h]
theorem color_eq_absent_of_not_present (c : CappedColor) (hc : CappedColor.adjacency c ≠ 1) :
    c = CappedColor.absent := by
  rcases c.property with h | h
  · apply Subtype.ext
    exact Prod.ext h.1 h.2
  · exact False.elim (hc h.1)
def configurationGraph (c : CliquePair n → CappedColor) : SimpleGraph (Fin n) where
  Adj i j := CappedColor.adjacency (pairColor c i j) = 1
  symm := ⟨by intro i j hij; rwa [pairColor_symm] at hij⟩
  loopless := ⟨by intro i; simp⟩
def chargeMatrix (c : CliquePair n → CappedColor) (i j : Fin n) : ℝ :=
  CappedColor.charge (pairColor c i j)
@[simp] theorem chargeMatrix_self (c : CliquePair n → CappedColor) (i : Fin n) :
    chargeMatrix c i i = 0 := by simp [chargeMatrix]
theorem chargeMatrix_symm (c : CliquePair n → CappedColor) (i j : Fin n) :
    chargeMatrix c i j = chargeMatrix c j i :=
  congrArg CappedColor.charge (pairColor_symm c i j)
theorem chargeMatrix_nonedge (c : CliquePair n → CappedColor) (i j : Fin n)
    (hij : ¬(configurationGraph c).Adj i j) : chargeMatrix c i j = 0 := by
  change CappedColor.adjacency (pairColor c i j) ≠ 1 at hij
  rw [chargeMatrix, color_eq_absent_of_not_present _ hij, CappedColor.charge_absent]
theorem ordered_sum_eq_twice_upper (y : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, y i j = y j i) (hdiag : ∀ i, y i i = 0) :
    (∑ i, ∑ j, y i j) = 2 * ∑ i, ∑ j, if i < j then y i j else 0 := by
  have hpoint (i j : Fin n) : y i j =
      (if i < j then y i j else 0) + (if j < i then y i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [hdiag]
    · simp [h, not_lt.mpr h.le]
  have hswap : (∑ i, ∑ j, if j < i then y i j else 0) =
      ∑ i, ∑ j, if i < j then y i j else 0 := by
    rw [Finset.sum_comm]
    simp_rw [hsym]
  calc
    _ = (∑ i, ∑ j, if i < j then y i j else 0) +
        ∑ i, ∑ j, if j < i then y i j else 0 := by
      conv_lhs => arg 2; ext i; arg 2; ext j; rw [hpoint]
      simp only [Finset.sum_add_distrib]
    _ = _ := by rw [hswap]; ring
theorem sum_cliquePair_eq_upper (f : CliquePair n → ℝ) :
    (∑ e, f e) = ∑ i, ∑ j, if h : i < j then f ⟨(i, j), h⟩ else 0 := by
  let g (p : Fin n × Fin n) : ℝ := if h : p.1 < p.2 then f ⟨p, h⟩ else 0
  have h := Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2)
    (F := inferInstance)
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
    (by simp) g
  rw [Finset.sum_filter] at h
  calc
    _ = ∑ e : CliquePair n, g e.val := by
      apply Finset.sum_congr rfl
      intro e _
      simp [g, e.property]
    _ = ∑ p : Fin n × Fin n, if p.1 < p.2 then g p else 0 := h.symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j <;> simp [g, hij]
theorem chargeMatrix_objective (c : CliquePair n → CappedColor) :
    WeightedGraph.objective (fun _ => 1) (chargeMatrix c) = ∑ e, CappedColor.charge (c e) := by
  rw [WeightedGraph.objective]
  simp only [mul_one]
  rw [ordered_sum_eq_twice_upper _ (chargeMatrix_symm c) (chargeMatrix_self c),
    sum_cliquePair_eq_upper]
  have hupper : (∑ i, ∑ j, if i < j then chargeMatrix c i j else 0) =
      ∑ i, ∑ j, if h : i < j then CappedColor.charge (c ⟨(i, j), h⟩) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> simp [hij, chargeMatrix, pairColor]
  rw [hupper]
  ring
theorem pairColor_subclique (c : CliquePair n → CappedColor) {k : ℕ}
    (e : Fin k ↪o Fin n) (i j : Fin k) :
    pairColor (fun p => c (pairEmbedding e p)) i j = pairColor c (e i) (e j) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [pairColor, hij, e.strictMono hij, pairEmbedding]
    rfl
  · simp
  · simp [pairColor, hij, not_lt.mpr hij.le, e.strictMono hij,
      not_lt.mpr (e.strictMono hij).le, pairEmbedding]
    rfl
theorem charge_eq_pairCharge (y : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    WeightedGraph.charge y S = FiniteArity.pairCharge S y := by
  rw [WeightedGraph.charge_eq_sum]
  rfl
theorem chargeMatrix_subset (c : CliquePair n → CappedColor) (S : Finset (Fin n)) :
    WeightedGraph.charge (chargeMatrix c) S =
      ∑ p, CappedColor.charge (c (pairEmbedding (S.orderEmbOfFin rfl) p)) := by
  let e := S.orderEmbOfFin rfl
  have h := FiniteArity.pairCharge_map (Finset.univ : Finset (Fin S.card)) e.toEmbedding
    (chargeMatrix c)
  rw [Finset.map_orderEmbOfFin_univ S rfl] at h
  rw [charge_eq_pairCharge, h]
  change FiniteArity.pairCharge Finset.univ (fun i j => chargeMatrix c (e i) (e j)) = _
  have heq : (fun i j => chargeMatrix c (e i) (e j)) =
      chargeMatrix (fun p => c (pairEmbedding e p)) := by
    funext i j
    exact (congrArg CappedColor.charge (pairColor_subclique c e i j)).symm
  rw [heq]
  rw [← charge_eq_pairCharge]
  have hobj : WeightedGraph.charge
      (chargeMatrix (fun p => c (pairEmbedding e p))) Finset.univ =
      WeightedGraph.objective (fun _ => 1) (chargeMatrix (fun p => c (pairEmbedding e p))) := by
    simp [WeightedGraph.charge_eq_sum, WeightedGraph.objective]
  rw [hobj, chargeMatrix_objective]
theorem configuration_dualFeasible (c : CliquePair n → CappedColor)
    (htests : ∀ k, 2 ≤ k → k ≤ n → ∀ e : Fin k ↪o Fin n,
      violation (fun p => c (pairEmbedding e p)) = 0) :
    WeightedGraph.DualFeasible (configurationGraph c) (chargeMatrix c) := by
  refine ⟨chargeMatrix_symm c, chargeMatrix_nonedge c, ?_⟩
  intro S hS
  by_cases hcard : 2 ≤ S.card
  · let e := S.orderEmbOfFin rfl
    have ht := htests S.card hcard (by simpa using Finset.card_le_univ S) e
    have hp (p : CliquePair S.card) : CappedColor.adjacency (c (pairEmbedding e p)) = 1 := by
      have h := hS (S.orderEmbOfFin_mem rfl p.val.1) (S.orderEmbOfFin_mem rfl p.val.2)
        (e.strictMono p.property).ne
      change CappedColor.adjacency (pairColor c (e p.val.1) (e p.val.2)) = 1 at h
      rwa [pairColor_lt _ _ _ (e.strictMono p.property)] at h
    simp only [violation, hp, Finset.prod_const_one, mul_one] at ht
    rw [chargeMatrix_subset]
    have hle := le_max_left ((∑ p, CappedColor.charge (c (pairEmbedding e p))) - 1) 0
    rw [ht] at hle
    linarith
  · have hsmall : S.card ≤ 1 := by omega
    rw [charge_eq_pairCharge, FiniteArity.pairCharge_eq_sum_pairs _ _ (chargeMatrix_self c),
      Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty]
    norm_num
end Erdos1017.CappedModel
end
end
-- CliqueTruncation
section
namespace Erdos1017.CliqueTruncation
open scoped BigOperators
variable {V : Type*} [DecidableEq V]
theorem pair_subset_count (s e : Finset V) (he : e.card = 2) (hes : e ⊆ s)
    (r : ℕ) (hr : 2 ≤ r) :
    ((s.powersetCard r).filter (e ⊆ ·)).card = (s.card - 2).choose (r - 2) := by
  simpa only [he] using Finset.card_filter_powersetCard_subset e s r hes (by omega)
omit [DecidableEq V] in
theorem pair_subset_count_pos (s : Finset V) (r : ℕ) (hr : r ≤ s.card) :
    0 < (s.card - 2).choose (r - 2) := Nat.choose_pos (Nat.sub_le_sub_right hr 2)
theorem uniform_pair_load (s e : Finset V) (he : e.card = 2) (hes : e ⊆ s)
    (r : ℕ) (hr : 2 ≤ r) (hrs : r ≤ s.card) :
    (∑ u ∈ s.powersetCard r,
      if e ⊆ u then ((s.card - 2).choose (r - 2) : ℝ)⁻¹ else 0) = 1 := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, pair_subset_count s e he hes r hr]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (pair_subset_count_pos s r hrs).ne')
omit [DecidableEq V] in
theorem uniform_cost (s : Finset V) (r : ℕ) (hr : 2 ≤ r) (hrs : r ≤ s.card) :
    (∑ _u ∈ s.powersetCard r, ((s.card - 2).choose (r - 2) : ℝ)⁻¹) =
      (s.card.choose 2 : ℝ) / (r.choose 2 : ℝ) := by
  have hden : ((s.card - 2).choose (r - 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pair_subset_count_pos s r hrs).ne'
  have hrden : (r.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  have hid : (s.card.choose r : ℝ) * (r.choose 2 : ℝ) =
      (s.card.choose 2 : ℝ) * ((s.card - 2).choose (r - 2) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := s.card) hr
  simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  apply (eq_div_iff hrden).mpr
  calc
    (s.card.choose r : ℝ) * ((s.card - 2).choose (r - 2) : ℝ)⁻¹ * (r.choose 2 : ℝ) =
        ((s.card.choose r : ℝ) * (r.choose 2 : ℝ)) /
          ((s.card - 2).choose (r - 2) : ℝ) := by ring
    _ = (s.card.choose 2 : ℝ) := by rw [hid]; exact mul_div_cancel_right₀ _ hden
end Erdos1017.CliqueTruncation
end
-- WeightedGraphRealization
section
noncomputable section
namespace Erdos1017.WeightedGraph
open scoped BigOperators
open FractionalGraph
variable {r : ℕ}
def cloneEquiv (m : Fin r → ℕ) : (Σ i : Fin r, Fin (m i)) ≃ Fin (∑ i, m i) :=
  (Fintype.equivFin _).trans (finCongr (by simp))
def cloneProjection (m : Fin r → ℕ) (v : Fin (∑ i, m i)) : Fin r := ((cloneEquiv m).symm v).1
def realization (G : SimpleGraph (Fin r)) (m : Fin r → ℕ) : SimpleGraph (Fin (∑ i, m i)) :=
  G.comap (cloneProjection m)
theorem sum_cloneProjection {R : Type*} [AddCommMonoid R] (m : Fin r → ℕ) (f : Fin r → R) :
    (∑ v : Fin (∑ i, m i), f (cloneProjection m v)) = ∑ i, m i • f i := by
  rw [← Equiv.sum_comp (cloneEquiv m)]
  simp only [cloneProjection, Equiv.symm_apply_apply, Fintype.sum_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
theorem objective_realization (m : Fin r → ℕ) (y : Fin r → Fin r → ℝ) :
    objective (fun _ => 1) (fun u v => y (cloneProjection m u) (cloneProjection m v)) =
      objective (fun i => (m i : ℝ)) y := by
  simp only [objective, mul_one]
  rw [sum_cloneProjection m (fun i => ∑ v, y i (cloneProjection m v))]
  simp_rw [sum_cloneProjection, nsmul_eq_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
def adjacencyMatrix (G : SimpleGraph (Fin r)) (i j : Fin r) : ℝ := by
  classical
  exact if G.Adj i j then 1 else 0
def density (G : SimpleGraph (Fin r)) (w : Fin r → ℝ) : ℝ := objective w (adjacencyMatrix G)
theorem adjacency_objective (G : SimpleGraph (Fin r)) :
    objective (fun _ => 1) (adjacencyMatrix G) = G.edgeSet.ncard := by
  classical
  have h := ordered_edge_count G
  have hreal : (∑ i : Fin r, ∑ j : Fin r, if G.Adj i j then (1 : ℝ) else 0) =
      2 * (G.edgeSet.ncard : ℝ) := by exact_mod_cast h
  simp only [objective, adjacencyMatrix, mul_one, hreal]
  ring
theorem realization_edge_count (G : SimpleGraph (Fin r)) (m : Fin r → ℕ) :
    ((realization G m).edgeSet.ncard : ℝ) = density G (fun i => (m i : ℝ)) := by
  rw [← adjacency_objective, density, ← objective_realization]
  rfl
theorem objective_div (w : Fin r → ℝ) (y : Fin r → Fin r → ℝ) (c : ℝ) :
    objective (fun i => w i / c) y = objective w y / c ^ 2 := by
  have hterm (i j : Fin r) : y i j * ((w i / c) * (w j / c)) =
      (y i j * (w i * w j)) / c ^ 2 := by ring
  unfold objective
  simp_rw [hterm, ← Finset.sum_div]
  ring
theorem realization_density (G : SimpleGraph (Fin r)) (m : Fin r → ℕ) :
    ((realization G m).edgeSet.ncard : ℝ) / ((∑ i, m i : ℕ) : ℝ) ^ 2 =
      density G (fun i => (m i : ℝ) / ((∑ i, m i : ℕ) : ℝ)) := by
  rw [realization_edge_count]
  exact (objective_div _ _ _).symm
theorem realization_objective_le_value (G : SimpleGraph (Fin r)) (m : Fin r → ℕ)
    (y : Fin r → Fin r → ℝ) (hy : DualFeasible G y) :
    objective (fun i => (m i : ℝ)) y ≤ value (realization G m) := by
  rw [← objective_realization]
  exact dual_objective_le_value _ _ (dualFeasible_comap G (cloneProjection m) y hy)
theorem realization_objective_le_densityLimit (G : SimpleGraph (Fin r)) (m : Fin r → ℕ)
    (hm : 0 < ∑ i, m i) (y : Fin r → Fin r → ℝ) (hy : DualFeasible G y) :
    objective (fun i => (m i : ℝ) / ((∑ j, m j : ℕ) : ℝ)) y ≤
      densityLimit (density G (fun i => (m i : ℝ) / ((∑ j, m j : ℕ) : ℝ))) := by
  have h := finite_graph_le_densityLimit (realization G m) hm
    (((realization G m).edgeSet.ncard : ℝ) / ((∑ i, m i : ℕ) : ℝ) ^ 2)
  simp only [sub_self, abs_zero, mul_zero, sub_zero] at h
  rw [realization_density] at h
  rw [objective_div]
  exact (div_le_div_of_nonneg_right (realization_objective_le_value G m y hy) (sq_nonneg _)).trans h
theorem density_mem_Icc (G : SimpleGraph (Fin r)) (w : Fin r → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) : density G w ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hterm (i j : Fin r) : 0 ≤ adjacencyMatrix G i j * (w i * w j) ∧
      adjacencyMatrix G i j * (w i * w j) ≤ w i * w j := by
    unfold adjacencyMatrix
    split_ifs <;> simp [mul_nonneg (hw i) (hw j)]
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => (hterm i j).1))) (by norm_num)
  · have hbound : (∑ i, ∑ j, adjacencyMatrix G i j * (w i * w j)) ≤ 1 := by
      calc
        _ ≤ ∑ i, ∑ j, w i * w j := Finset.sum_le_sum (fun i _ =>
          Finset.sum_le_sum (fun j _ => (hterm i j).2))
        _ = 1 := by simp only [← Finset.mul_sum, hsum, mul_one]
    exact div_le_div_of_nonneg_right hbound (by norm_num)
end Erdos1017.WeightedGraph
end
end
-- FractionalCliqueTruncation
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators
variable {n : ℕ}
theorem clique_adjacency_charge (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : G.IsClique (S : Set (Fin n))) :
    WeightedGraph.charge (WeightedGraph.adjacencyMatrix G) S = (S.card.choose 2 : ℝ) := by
  classical
  rw [WeightedGraph.charge_eq_sum]
  have hinner (i : Fin n) (hi : i ∈ S) :
      (∑ j ∈ S, WeightedGraph.adjacencyMatrix G i j) = (S.card : ℝ) - 1 := by
    calc
      _ = ∑ j ∈ S, (1 - if j = i then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hij : j = i
        · subst j
          simp [WeightedGraph.adjacencyMatrix]
        · simp [WeightedGraph.adjacencyMatrix, hS hi hj (Ne.symm hij), hij]
      _ = (S.card : ℝ) - 1 := by simp [Finset.sum_sub_distrib, hi]
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_choose_two]
theorem subset_pair_mass (G : SimpleGraph (Fin n)) (w : Finset (Fin n) → ℝ)
    (hw : SubsetFeasible G w) :
    (∑ S, w S * (S.card.choose 2 : ℝ)) = G.edgeSet.ncard := by
  have hleft : (∑ S, w S * (S.card.choose 2 : ℝ)) =
      ∑ S, w S * WeightedGraph.charge (WeightedGraph.adjacencyMatrix G) S := by
    apply Finset.sum_congr rfl
    intro S _
    by_cases hz : w S = 0
    · simp [hz]
    · rw [clique_adjacency_charge G S (hw.2.1 S hz).2]
  rw [hleft, WeightedGraph.weighted_charge_identity]
  have hterm (i j : Fin n) : WeightedGraph.adjacencyMatrix G i j * pairLoad w i j =
      WeightedGraph.adjacencyMatrix G i j := by
    by_cases hij : G.Adj i j
    · rw [hw.2.2 i j hij, mul_one]
    · simp [WeightedGraph.adjacencyMatrix, hij]
  simp_rw [hterm]
  have h := WeightedGraph.adjacency_objective G
  simpa only [WeightedGraph.objective, mul_one] using h
def truncationKernel (r : ℕ) (S T : Finset (Fin n)) : ℝ :=
  if S.card ≤ r then (if T = S then 1 else 0)
  else if T ∈ S.powersetCard r then ((S.card - 2).choose (r - 2) : ℝ)⁻¹ else 0
theorem truncationKernel_nonneg (r : ℕ) (S T : Finset (Fin n)) : 0 ≤ truncationKernel r S T := by
  unfold truncationKernel
  split_ifs <;> positivity
theorem truncationKernel_supported (G : SimpleGraph (Fin n)) (r : ℕ) (hr : 2 ≤ r)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card ∧ G.IsClique (S : Set (Fin n)))
    (T : Finset (Fin n)) (hT : truncationKernel r S T ≠ 0) :
    2 ≤ T.card ∧ G.IsClique (T : Set (Fin n)) ∧ T.card ≤ r := by
  by_cases hs : S.card ≤ r
  · have heq : T = S := by
      by_contra hne
      exact hT (by simp [truncationKernel, hs, hne])
    subst T
    exact ⟨hS.1, hS.2, hs⟩
  · have hmem : T ∈ S.powersetCard r := by
      by_contra hnot
      exact hT (by simp [truncationKernel, hs, hnot])
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hmem
    exact ⟨hcard ▸ hr, hS.2.subset hsub, hcard.le⟩
theorem truncationKernel_pairLoad (r : ℕ) (hr : 2 ≤ r) (S : Finset (Fin n))
    (u v : Fin n) (huv : u ≠ v) :
    pairLoad (truncationKernel r S) u v = if u ∈ S ∧ v ∈ S then 1 else 0 := by
  classical
  by_cases hs : S.card ≤ r
  · have heq : truncationKernel r S = (fun T => if T = S then 1 else 0) := by
      funext T
      simp only [truncationKernel, ite_eq_left hs]
    rw [heq, pairLoad_single]
  · have hrs : r ≤ S.card := (Nat.le_of_lt (Nat.lt_of_not_ge hs))
    unfold pairLoad
    simp only [truncationKernel, ite_eq_right hs]
    have hsum : (∑ T : Finset (Fin n), if u ∈ T ∧ v ∈ T then
          (if T ∈ S.powersetCard r then ((S.card - 2).choose (r - 2) : ℝ)⁻¹ else 0) else 0) =
        ∑ T ∈ S.powersetCard r,
          if ({u, v} : Finset (Fin n)) ⊆ T then ((S.card - 2).choose (r - 2) : ℝ)⁻¹ else 0 := by
      have hterm (T : Finset (Fin n)) :
          (if u ∈ T ∧ v ∈ T then
            (if T ∈ S.powersetCard r then ((S.card - 2).choose (r - 2) : ℝ)⁻¹ else 0) else 0) =
          if T ∈ S.powersetCard r then
            (if u ∈ T ∧ v ∈ T then ((S.card - 2).choose (r - 2) : ℝ)⁻¹ else 0) else 0 := by
        split_ifs <;> simp_all
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [hsum]
    by_cases hpair : u ∈ S ∧ v ∈ S
    · rw [ite_eq_left hpair]
      exact CliqueTruncation.uniform_pair_load S {u, v} (Finset.card_pair huv)
        (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using hpair) r hr hrs
    · rw [ite_eq_right hpair]
      apply Finset.sum_eq_zero
      intro T hT
      have hsub := (Finset.mem_powersetCard.mp hT).1
      have hnot : ¬({u, v} : Finset (Fin n)) ⊆ T := by
        intro h
        exact hpair ⟨hsub (h (by simp)), hsub (h (by simp))⟩
      simp [hnot]
theorem truncationKernel_cost (r : ℕ) (hr : 2 ≤ r) (S : Finset (Fin n)) :
    (∑ T, truncationKernel r S T) ≤ 1 + (S.card.choose 2 : ℝ) / (r.choose 2 : ℝ) := by
  classical
  by_cases hs : S.card ≤ r
  · simp only [truncationKernel, ite_eq_left hs, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · have hrs : r ≤ S.card := Nat.le_of_lt (Nat.lt_of_not_ge hs)
    have heq : (∑ T, truncationKernel r S T) =
        ∑ _T ∈ S.powersetCard r, ((S.card - 2).choose (r - 2) : ℝ)⁻¹ := by
      simp only [truncationKernel, ite_eq_right hs, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [heq, CliqueTruncation.uniform_cost S r hr hrs]
    linarith
def truncatedWeights (r : ℕ) (w : Finset (Fin n) → ℝ) (T : Finset (Fin n)) : ℝ :=
  ∑ S, w S * truncationKernel r S T
theorem truncatedWeights_supported (G : SimpleGraph (Fin n)) (r : ℕ) (hr : 2 ≤ r)
    (w : Finset (Fin n) → ℝ) (hw : SubsetFeasible G w)
    (T : Finset (Fin n)) (hT : truncatedWeights r w T ≠ 0) :
    2 ≤ T.card ∧ G.IsClique (T : Set (Fin n)) ∧ T.card ≤ r := by
  obtain ⟨S, _, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  have hparts := mul_ne_zero_iff.mp hS
  exact truncationKernel_supported G r hr S (hw.2.1 S hparts.1) T hparts.2
theorem truncatedWeights_feasible (G : SimpleGraph (Fin n)) (r : ℕ) (hr : 2 ≤ r)
    (w : Finset (Fin n) → ℝ) (hw : SubsetFeasible G w) : SubsetFeasible G (truncatedWeights r w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T
    exact Finset.sum_nonneg (fun S _ => mul_nonneg (hw.1 S) (truncationKernel_nonneg r S T))
  · intro T hT
    have h := truncatedWeights_supported G r hr w hw T hT
    exact ⟨h.1, h.2.1⟩
  · intro a b hab
    unfold truncatedWeights
    rw [pairLoad_sum_mul]
    simp_rw [truncationKernel_pairLoad r hr _ a b hab.ne]
    simpa [pairLoad, mul_ite] using hw.2.2 a b hab
theorem truncatedWeights_cost (G : SimpleGraph (Fin n)) (r : ℕ) (hr : 2 ≤ r)
    (w : Finset (Fin n) → ℝ) (hw : SubsetFeasible G w) :
    (∑ T, truncatedWeights r w T) ≤ (∑ S, w S) + (G.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ) := by
  unfold truncatedWeights
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  calc
    (∑ S, w S * ∑ T, truncationKernel r S T) ≤
        ∑ S, w S * (1 + (S.card.choose 2 : ℝ) / (r.choose 2 : ℝ)) :=
      Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (truncationKernel_cost r hr S) (hw.1 S))
    _ = _ := by
      simp only [mul_add, mul_one, mul_div, Finset.sum_add_distrib, ← Finset.sum_div,
        subset_pair_mass G w hw]
theorem exists_bounded_clique_partition (G : SimpleGraph (Fin n)) (r : ℕ) (hr : 2 ≤ r) :
    ∃ w : Finset (Fin n) → ℝ, SubsetFeasible G w ∧
      (∀ S, w S ≠ 0 → S.card ≤ r) ∧
      (∑ S, w S) ≤ value G + (G.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ) := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal G
  let v := extendWeights G w
  have hv := extendWeights_feasible G w hw
  refine ⟨truncatedWeights r v, truncatedWeights_feasible G r hr v hv, ?_, ?_⟩
  · intro S hS
    exact (truncatedWeights_supported G r hr v hv S hS).2.2
  · have h := truncatedWeights_cost G r hr v hv
    have hcost : (∑ S, v S) = value G := by
      rw [value_eq_optimal G w hw hmin]
      simpa [v, FinitePrimal.cost] using extendWeights_sum G w (fun _ => 1)
    rwa [hcost] at h
theorem exists_uniform_bounded_clique_partition (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      ∃ w : Finset (Fin n) → ℝ, SubsetFeasible G w ∧
        (∀ S, w S ≠ 0 → S.card ≤ r) ∧ (∑ S, w S) ≤ value G + ε * (n : ℝ) ^ 2 := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε + 2)
  have hinv : 0 < 1 / ε := one_div_pos.mpr hε
  have hrreal : (2 : ℝ) ≤ r := by linarith
  have hrnat : 2 ≤ r := by exact_mod_cast hrreal
  have hchoose : 1 / ε < (r.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    have hmul := mul_nonneg (sub_nonneg.mpr hrreal) (show 0 ≤ (r : ℝ) - 1 by linarith)
    nlinarith
  have hden : 0 < (r.choose 2 : ℝ) := hinv.trans hchoose
  have hinvbound : (r.choose 2 : ℝ)⁻¹ ≤ ε := by
    have hprod := (div_lt_iff₀ hε).mp hchoose
    rw [← one_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  refine ⟨r, hrnat, ?_⟩
  intro n G
  obtain ⟨w, hw, hsupport, hcost⟩ := exists_bounded_clique_partition G r hrnat
  refine ⟨w, hw, hsupport, hcost.trans ?_⟩
  have hcard : (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (edge_count_le_choose G).trans (Nat.choose_le_pow n 2)
  have hbound : (G.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (n : ℝ) ^ 2 * (r.choose 2 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hden.le)
      _ ≤ (n : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_left hinvbound (sq_nonneg _)
      _ = _ := mul_comm _ _
  linarith
end Erdos1017.FractionalGraph
end
end
