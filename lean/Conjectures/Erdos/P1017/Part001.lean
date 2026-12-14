import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneContinuity

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- Statement
section
namespace SimpleGraph
variable {V : Type*}
def IsCliqueEdgePartition (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ s ∈ P, 2 ≤ s.card ∧ G.IsClique (s : Set V)) ∧
  ∀ u v : V, G.Adj u v → ∃! s, s ∈ P ∧ u ∈ s ∧ v ∈ s
theorem exists_isCliqueEdgePartition_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P : Finset (Finset V), G.IsCliqueEdgePartition P ∧ P.card = G.edgeFinset.card := by
  refine ⟨G.edgeFinset.image Sym2.toFinset, ⟨?_, ?_⟩, ?_⟩
  · simp only [Finset.mem_image, mem_edgeFinset]
    rintro s ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet] at he
      rw [Sym2.toFinset_mk_eq, Finset.card_pair he.ne, Finset.coe_pair]
      exact ⟨le_rfl, isClique_pair.mpr (fun _ => he)⟩
  · intro u v huv
    refine ⟨s(u, v).toFinset,
      ⟨Finset.mem_image.mpr ⟨s(u, v), by simpa using huv, rfl⟩, by simp, by simp⟩, ?_⟩
    rintro s ⟨hs, hu, hv⟩
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hs
    rw [Sym2.mem_toFinset] at hu hv
    rw [(Sym2.mem_and_mem_iff huv.ne).mp ⟨hu, hv⟩]
  · apply Finset.card_image_of_injOn
    intro e he e' _ h
    simp only [mem_edgeFinset, Finset.mem_coe] at he
    induction e using Sym2.ind with
    | h a b =>
      have hab := (mem_edgeSet G).mp he
      have ha : a ∈ e'.toFinset := by rw [← h]; simp
      have hb : b ∈ e'.toFinset := by rw [← h]; simp
      rw [Sym2.mem_toFinset] at ha hb
      exact ((Sym2.mem_and_mem_iff hab.ne).mp ⟨ha, hb⟩).symm
end SimpleGraph
namespace Erdos1017
open SimpleGraph
noncomputable def f (n k : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = k →
    ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧ P.card ≤ m}
theorem f_le (n k : ℕ) : f n k ≤ k := by
  classical
  apply Nat.sInf_le
  intro G hG
  obtain ⟨P, hP, hcard⟩ := G.exists_isCliqueEdgePartition_card_eq
  refine ⟨P, hP, ?_⟩
  simpa [hcard, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using hG.le
theorem partition_card_le_f (n k : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.edgeSet.ncard = k) :
    ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧ P.card ≤ f n k := by
  classical
  have hne : {m : ℕ | ∀ H : SimpleGraph (Fin n), H.edgeSet.ncard = k →
      ∃ P : Finset (Finset (Fin n)), H.IsCliqueEdgePartition P ∧ P.card ≤ m}.Nonempty := by
    refine ⟨k, ?_⟩
    intro H hH
    obtain ⟨P, hP, hcard⟩ := H.exists_isCliqueEdgePartition_card_eq
    refine ⟨P, hP, ?_⟩
    simpa [hcard, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using hH.le
  exact Nat.sInf_mem hne G hG
theorem f_zero (n : ℕ) : f n 0 = 0 := Nat.eq_zero_of_le_zero (f_le n 0)
theorem f_le_iff (n k m : ℕ) : f n k ≤ m ↔
    ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = k →
      ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧ P.card ≤ m := by
  constructor
  · intro h G hG
    obtain ⟨P, hP, hcard⟩ := partition_card_le_f n k G hG
    exact ⟨P, hP, hcard.trans h⟩
  · intro h
    apply Nat.sInf_le
    exact h
theorem f_eq_zero_of_infeasible (n k : ℕ) (hk : n.choose 2 < k) : f n k = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [f_le_iff]
  intro G hG
  have hcard := G.card_edgeFinset_le_card_choose_two
  have : G.edgeFinset.card = k := by
    simpa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using hG
  simp only [Fintype.card_fin, this] at hcard
  omega
noncomputable def cliquePartitionNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧ P.card ≤ m}
theorem partition_card_le_cliquePartitionNumber {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ P : Finset (Finset (Fin n)),
      G.IsCliqueEdgePartition P ∧ P.card ≤ cliquePartitionNumber G := by
  classical
  have hne : {m : ℕ | ∃ P : Finset (Finset (Fin n)),
      G.IsCliqueEdgePartition P ∧ P.card ≤ m}.Nonempty := by
    obtain ⟨P, hP, hcard⟩ := G.exists_isCliqueEdgePartition_card_eq
    exact ⟨G.edgeFinset.card, P, hP, hcard.le⟩
  exact Nat.sInf_mem hne
theorem cliquePartitionNumber_le_iff {n m : ℕ} (G : SimpleGraph (Fin n)) :
    cliquePartitionNumber G ≤ m ↔
      ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧ P.card ≤ m := by
  constructor
  · intro h
    obtain ⟨P, hP, hcard⟩ := partition_card_le_cliquePartitionNumber G
    exact ⟨P, hP, hcard.trans h⟩
  · intro h
    exact Nat.sInf_le h
theorem f_le_iff_cliquePartitionNumber (n k m : ℕ) :
    f n k ≤ m ↔ ∀ G : SimpleGraph (Fin n),
      G.edgeSet.ncard = k → cliquePartitionNumber G ≤ m := by
  simp only [f_le_iff, cliquePartitionNumber_le_iff]
end Erdos1017
end
-- Benchmark
section
namespace Erdos1017
namespace Benchmark
noncomputable def splitIndex (r : ℝ) : ℕ := max 1 ⌈(1 - r) / r⌉₊
noncomputable def splitValue (r : ℝ) : ℝ :=
  if r = 0 then 0 else
    let j : ℝ := splitIndex r
    (-(2 * j + 1) * r ^ 2 + 2 * (j + 1) * r - 1) / (j * (j + 1))
noncomputable def sigmaZero : ℝ := (3 + Real.sqrt 21) / 6
noncomputable def epsilonStar : ℝ := (51 - 9 * Real.sqrt 21) / 100
def mixedDenominator (s : ℝ) : ℝ := s ^ 2 + 8 * s + 2
noncomputable def mixedDensity (s : ℝ) : ℝ :=
  (2 + 16 * s + 33 * s ^ 2 - 15 * s ^ 4) / (2 * mixedDenominator s ^ 2)
noncomputable def mixedValue (s : ℝ) : ℝ :=
  (6 + 46 * s + 85 * s ^ 2 - 16 * s ^ 3 - 16 * s ^ 4) /
    (6 * mixedDenominator s ^ 2)
def mixedRootPolynomial (s : ℝ) : ℝ := 29 * s ^ 3 - 16 * s ^ 2 - 14 * s - 2
noncomputable def sigmaD : ℝ :=
  sInf {s : ℝ | s ∈ Set.Icc 1 (11 / 10) ∧ mixedRootPolynomial s = 0}
noncomputable def epsilonD : ℝ := mixedDensity sigmaD
noncomputable def mixedInverse (e : ℝ) : ℝ :=
  sInf {s : ℝ | s ∈ Set.Icc sigmaD sigmaZero ∧ mixedDensity s = e}
noncomputable def mixedCurve (e : ℝ) : ℝ :=
  if e ≤ epsilonStar then splitValue (Real.sqrt (2 * e))
  else if e ≤ epsilonD then mixedValue (mixedInverse e)
  else e
def twoHeadDenominator (z : ℝ) : ℝ := z ^ 2 + z - 1
noncomputable def twoHeadDensity (z : ℝ) : ℝ :=
  z ^ 2 * (13 * z ^ 2 - 16 * z + 5) / (16 * twoHeadDenominator z ^ 2)
noncomputable def twoHeadValue (z : ℝ) : ℝ :=
  twoHeadDensity z + (3 * z - 2) ^ 2 * (1 - z) * (3 * z - 1) /
    (24 * twoHeadDenominator z ^ 2)
def twoHeadRootPolynomial (z : ℝ) : ℝ :=
  -95 * z ^ 4 + 18 * z ^ 3 + 193 * z ^ 2 - 168 * z + 40
noncomputable def zC : ℝ :=
  sInf {z : ℝ | z ∈ Set.Icc (3 / 4) (4 / 5) ∧ twoHeadRootPolynomial z = 0}
noncomputable def epsilonC : ℝ := twoHeadDensity zC
noncomputable def twoHeadInverse (e : ℝ) : ℝ :=
  sInf {z : ℝ | z ∈ Set.Icc (2 / 3) zC ∧ twoHeadDensity z = e}
noncomputable def twoHeadCurve (e : ℝ) : ℝ :=
  if e = 0 then 0
  else if e ≤ epsilonC then splitValue (Real.sqrt (2 * e))
  else twoHeadValue (twoHeadInverse e)
theorem mixedRoot_exists :
    ∃ s ∈ Set.Icc (1 : ℝ) (11 / 10), mixedRootPolynomial s = 0 := by
  have hc : Continuous mixedRootPolynomial := by unfold mixedRootPolynomial; fun_prop
  exact intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 11 / 10) hc.continuousOn
    (by norm_num [mixedRootPolynomial] : (0 : ℝ) ∈
      Set.Icc (mixedRootPolynomial 1) (mixedRootPolynomial (11 / 10)))
theorem twoHeadRoot_exists :
    ∃ z ∈ Set.Icc (3 / 4 : ℝ) (4 / 5), twoHeadRootPolynomial z = 0 := by
  have hc : Continuous twoHeadRootPolynomial := by unfold twoHeadRootPolynomial; fun_prop
  exact intermediate_value_Icc' (by norm_num : (3 / 4 : ℝ) ≤ 4 / 5) hc.continuousOn
    (by norm_num [twoHeadRootPolynomial] : (0 : ℝ) ∈
      Set.Icc (twoHeadRootPolynomial (4 / 5)) (twoHeadRootPolynomial (3 / 4)))
theorem mixedRootPolynomial_strictMonoOn :
    StrictMonoOn mixedRootPolynomial (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x - 1 := sub_nonneg.mpr hx
  have h2 : (x - 1) ^ 2 ≤ (y - 1) ^ 2 := by gcongr
  have h3 : (x - 1) ^ 3 ≤ (y - 1) ^ 3 := by gcongr
  have heq (s : ℝ) : mixedRootPolynomial s =
      29 * (s - 1) ^ 3 + 71 * (s - 1) ^ 2 + 41 * (s - 1) - 3 := by
    unfold mixedRootPolynomial
    ring
  rw [heq x, heq y]
  linarith
theorem twoHeadRootPolynomial_strictAntiOn :
    StrictAntiOn twoHeadRootPolynomial (Set.Ici (3 / 4)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x - 3 / 4 := sub_nonneg.mpr hx
  have h2 : (x - 3 / 4) ^ 2 ≤ (y - 3 / 4) ^ 2 := by gcongr
  have h3 : (x - 3 / 4) ^ 3 ≤ (y - 3 / 4) ^ 3 := by gcongr
  have h4 : (x - 3 / 4) ^ 4 ≤ (y - 3 / 4) ^ 4 := by gcongr
  have heq (z : ℝ) : twoHeadRootPolynomial z =
      25 / 256 - 135 / 16 * (z - 3 / 4) - 697 / 8 * (z - 3 / 4) ^ 2 -
        267 * (z - 3 / 4) ^ 3 - 95 * (z - 3 / 4) ^ 4 := by
    unfold twoHeadRootPolynomial
    ring
  rw [heq x, heq y]
  linarith
theorem sigmaD_spec : sigmaD ∈ Set.Icc (1 : ℝ) (11 / 10) ∧ mixedRootPolynomial sigmaD = 0 := by
  have hc : Continuous mixedRootPolynomial := by unfold mixedRootPolynomial; fun_prop
  apply (isClosed_Icc.inter (isClosed_eq hc continuous_const)).csInf_mem
  · exact mixedRoot_exists
  · exact ⟨1, fun s hs => hs.1.1⟩
theorem zC_spec : zC ∈ Set.Icc (3 / 4 : ℝ) (4 / 5) ∧ twoHeadRootPolynomial zC = 0 := by
  have hc : Continuous twoHeadRootPolynomial := by unfold twoHeadRootPolynomial; fun_prop
  apply (isClosed_Icc.inter (isClosed_eq hc continuous_const)).csInf_mem
  · exact twoHeadRoot_exists
  · exact ⟨3 / 4, fun z hz => hz.1.1⟩
theorem mixedRoot_unique {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (11 / 10))
    (hroot : mixedRootPolynomial s = 0) : s = sigmaD := by
  apply mixedRootPolynomial_strictMonoOn.injOn hs.1 sigmaD_spec.1.1
  exact hroot.trans sigmaD_spec.2.symm
theorem twoHeadRoot_unique {z : ℝ} (hz : z ∈ Set.Icc (3 / 4 : ℝ) (4 / 5))
    (hroot : twoHeadRootPolynomial z = 0) : z = zC := by
  apply twoHeadRootPolynomial_strictAntiOn.injOn hz.1 zC_spec.1.1
  exact hroot.trans zC_spec.2.symm
end Benchmark
noncomputable def benchmark (d : ℝ) : ℝ :=
  if d ≤ 1 / 4 then d
  else if d < 1 / 2 then
    max (Benchmark.mixedCurve (1 / 2 - d)) (Benchmark.twoHeadCurve (1 / 2 - d))
  else 0
theorem benchmark_of_le_quarter {d : ℝ} (h : d ≤ 1 / 4) : benchmark d = d := by
  exact ite_eq_left h
@[simp] theorem benchmark_zero : benchmark 0 = 0 := by
  apply benchmark_of_le_quarter
  positivity
@[simp] theorem benchmark_half : benchmark (1 / 2) = 0 := by
  norm_num [benchmark]
end Erdos1017
end
-- BenchmarkProperties
section
namespace Erdos1017.Benchmark
theorem mixedDenominator_pos {s : ℝ} (hs : 0 ≤ s) : 0 < mixedDenominator s := by
  unfold mixedDenominator
  positivity
theorem twoHeadDenominator_pos {z : ℝ} (hz : 2 / 3 ≤ z) : 0 < twoHeadDenominator z := by
  unfold twoHeadDenominator
  nlinarith [sq_nonneg (z - 2 / 3)]
theorem sigmaZero_bounds : (11 / 10 : ℝ) < sigmaZero ∧ sigmaZero < 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  unfold sigmaZero
  constructor <;> nlinarith
theorem mixedDensity_sigmaZero : mixedDensity sigmaZero = epsilonStar := by
  have hs : (Real.sqrt 21) ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 21) ^ 3 = 21 * Real.sqrt 21 := by
    rw [pow_succ, hs]
  have h4 : (Real.sqrt 21) ^ 4 = 441 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs]
    norm_num
  have h5 : (Real.sqrt 21) ^ 5 = 441 * Real.sqrt 21 := by
    rw [pow_succ, h4]
  have hd := ne_of_gt (mixedDenominator_pos (by linarith [sigmaZero_bounds.1] : 0 ≤ sigmaZero))
  unfold mixedDensity epsilonStar
  apply (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd))).mpr
  unfold mixedDenominator sigmaZero
  ring_nf
  rw [hs, h3, h4, h5]
  ring
theorem mixedDensity_continuousOn : ContinuousOn mixedDensity (Set.Icc sigmaD sigmaZero) := by
  intro s hs
  have hd := mixedDenominator_pos (by linarith [sigmaD_spec.1.1, hs.1] : 0 ≤ s)
  unfold mixedDenominator at hd
  unfold mixedDensity mixedDenominator
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)
theorem twoHeadDensity_continuousOn : ContinuousOn twoHeadDensity (Set.Icc (2 / 3) zC) := by
  intro z hz
  have hd := twoHeadDenominator_pos hz.1
  unfold twoHeadDenominator at hd
  unfold twoHeadDensity twoHeadDenominator
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)
@[simp] theorem twoHeadDensity_two_thirds : twoHeadDensity (2 / 3) = 1 / 4 := by
  norm_num [twoHeadDensity, twoHeadDenominator]
theorem mixedInverse_exists {e : ℝ} (he : e ∈ Set.Icc epsilonStar epsilonD) :
    ∃ s ∈ Set.Icc sigmaD sigmaZero, mixedDensity s = e := by
  apply intermediate_value_Icc' (by linarith [sigmaD_spec.1.2, sigmaZero_bounds.1])
    mixedDensity_continuousOn
  simpa only [mixedDensity_sigmaZero, epsilonD] using he
theorem twoHeadInverse_exists {e : ℝ} (he : e ∈ Set.Icc epsilonC (1 / 4)) :
    ∃ z ∈ Set.Icc (2 / 3) zC, twoHeadDensity z = e := by
  apply intermediate_value_Icc' (by linarith [zC_spec.1.1]) twoHeadDensity_continuousOn
  simpa only [twoHeadDensity_two_thirds, epsilonC] using he
theorem mixedInverse_spec {e : ℝ} (he : e ∈ Set.Icc epsilonStar epsilonD) :
    mixedInverse e ∈ Set.Icc sigmaD sigmaZero ∧ mixedDensity (mixedInverse e) = e := by
  apply (mixedDensity_continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := e))).csInf_mem
  · exact mixedInverse_exists he
  · exact ⟨sigmaD, fun s hs => hs.1.1⟩
theorem twoHeadInverse_spec {e : ℝ} (he : e ∈ Set.Icc epsilonC (1 / 4)) :
    twoHeadInverse e ∈ Set.Icc (2 / 3) zC ∧ twoHeadDensity (twoHeadInverse e) = e := by
  apply (twoHeadDensity_continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := e))).csInf_mem
  · exact twoHeadInverse_exists he
  · exact ⟨2 / 3, fun z hz => hz.1.1⟩
theorem mixedDensity_hasDerivAt {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt mixedDensity
      (-s * (2 + 24 * s + 93 * s ^ 2 + 120 * s ^ 3) / mixedDenominator s ^ 3) s := by
  have hi := hasDerivAt_id s
  have hn := (((hasDerivAt_const s (2 : ℝ)).add (hi.const_mul 16)).add
    ((hi.pow 2).const_mul 33)).sub ((hi.pow 4).const_mul 15)
  have hd := (((hi.pow 2).add (hi.const_mul 8)).add_const 2).pow 2 |>.const_mul 2
  have hq := ne_of_gt (mixedDenominator_pos hs)
  convert hn.div hd (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq)) using 1
  · rfl
  · dsimp [mixedDenominator] at *
    field_simp
    ring
theorem mixedDensity_strictAntiOn : StrictAntiOn mixedDensity (Set.Icc sigmaD sigmaZero) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) mixedDensity_continuousOn
  intro s hs
  have hs1 := (interior_subset hs).1
  have hs0 : 0 < s := by linarith [sigmaD_spec.1.1]
  rw [(mixedDensity_hasDerivAt hs0.le).deriv]
  apply div_neg_of_neg_of_pos
  · have : 0 < 2 + 24 * s + 93 * s ^ 2 + 120 * s ^ 3 := by positivity
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs0) this
  · exact pow_pos (mixedDenominator_pos hs0.le) 3
theorem twoHeadDensity_hasDerivAt {z : ℝ} (hz : 2 / 3 ≤ z) :
    HasDerivAt twoHeadDensity
      (z * (21 * z ^ 3 - 39 * z ^ 2 + 24 * z - 5) / (8 * twoHeadDenominator z ^ 3)) z := by
  have hi := hasDerivAt_id z
  have hn := (hi.pow 2).mul ((((hi.pow 2).const_mul 13).sub (hi.const_mul 16)).add_const 5)
  have hd := ((((hi.pow 2).add hi).sub_const 1).pow 2).const_mul 16
  have hq := ne_of_gt (twoHeadDenominator_pos hz)
  convert hn.div hd (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq)) using 1
  · rfl
  · dsimp [twoHeadDenominator] at *
    field_simp
    ring
theorem twoHeadDensity_strictAntiOn_full : StrictAntiOn twoHeadDensity (Set.Icc (2 / 3) (4 / 5)) := by
  have hc : ContinuousOn twoHeadDensity (Set.Icc (2 / 3) (4 / 5)) := by
    intro z hz
    have hd := twoHeadDenominator_pos hz.1
    unfold twoHeadDenominator at hd
    unfold twoHeadDensity twoHeadDenominator
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
  intro z hz
  have hzlo := (interior_subset hz).1
  have hzhi : z ≤ 4 / 5 := (interior_subset hz).2
  have hz0 : 0 < z := by linarith
  have ht : 0 ≤ z - 2 / 3 := sub_nonneg.mpr hzlo
  have ht' : z - 2 / 3 ≤ 2 / 15 := by linarith
  have h2 : (z - 2 / 3) ^ 2 ≤ (2 / 15 : ℝ) ^ 2 := by gcongr
  have h3 : (z - 2 / 3) ^ 3 ≤ (2 / 15 : ℝ) ^ 3 := by gcongr
  have hp : 21 * z ^ 3 - 39 * z ^ 2 + 24 * z - 5 < 0 := by nlinarith
  rw [(twoHeadDensity_hasDerivAt hzlo).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz0 hp)
    (mul_pos (by norm_num) (pow_pos (twoHeadDenominator_pos hzlo) 3))
theorem twoHeadDensity_strictAntiOn : StrictAntiOn twoHeadDensity (Set.Icc (2 / 3) zC) :=
  twoHeadDensity_strictAntiOn_full.mono (fun _ hz => ⟨hz.1, hz.2.trans zC_spec.1.2⟩)
theorem mixedInverse_unique {e s : ℝ} (he : e ∈ Set.Icc epsilonStar epsilonD)
    (hs : s ∈ Set.Icc sigmaD sigmaZero) (hroot : mixedDensity s = e) : s = mixedInverse e := by
  apply mixedDensity_strictAntiOn.injOn hs (mixedInverse_spec he).1
  exact hroot.trans (mixedInverse_spec he).2.symm
theorem twoHeadInverse_unique {e z : ℝ} (he : e ∈ Set.Icc epsilonC (1 / 4))
    (hz : z ∈ Set.Icc (2 / 3) zC) (hroot : twoHeadDensity z = e) : z = twoHeadInverse e := by
  apply twoHeadDensity_strictAntiOn.injOn hz (twoHeadInverse_spec he).1
  exact hroot.trans (twoHeadInverse_spec he).2.symm
theorem epsilonStar_lt_epsilonD : epsilonStar < epsilonD := by
  have hlt : sigmaD < sigmaZero := by linarith [sigmaD_spec.1.2, sigmaZero_bounds.1]
  have h := mixedDensity_strictAntiOn ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  simpa only [mixedDensity_sigmaZero, epsilonD] using h
theorem epsilonC_lt_quarter : epsilonC < 1 / 4 := by
  have hlt : (2 / 3 : ℝ) < zC := by linarith [zC_spec.1.1]
  have h := twoHeadDensity_strictAntiOn ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  simpa only [twoHeadDensity_two_thirds, epsilonC] using h
theorem mixedInverse_epsilonStar : mixedInverse epsilonStar = sigmaZero := by
  symm
  exact mixedInverse_unique ⟨le_rfl, epsilonStar_lt_epsilonD.le⟩
    ⟨by linarith [sigmaD_spec.1.2, sigmaZero_bounds.1], le_rfl⟩ mixedDensity_sigmaZero
theorem mixedInverse_epsilonD : mixedInverse epsilonD = sigmaD := by
  symm
  exact mixedInverse_unique ⟨epsilonStar_lt_epsilonD.le, le_rfl⟩
    ⟨le_rfl, by linarith [sigmaD_spec.1.2, sigmaZero_bounds.1]⟩ rfl
theorem twoHeadInverse_epsilonC : twoHeadInverse epsilonC = zC := by
  symm
  exact twoHeadInverse_unique ⟨le_rfl, epsilonC_lt_quarter.le⟩
    ⟨by linarith [zC_spec.1.1], le_rfl⟩ rfl
theorem twoHeadInverse_quarter : twoHeadInverse (1 / 4) = 2 / 3 := by
  symm
  exact twoHeadInverse_unique ⟨epsilonC_lt_quarter.le, le_rfl⟩
    ⟨le_rfl, by linarith [zC_spec.1.1]⟩ twoHeadDensity_two_thirds
theorem mixedValue_sigmaD : mixedValue sigmaD = epsilonD := by
  have hq := ne_of_gt (mixedDenominator_pos (by linarith [sigmaD_spec.1.1] : 0 ≤ sigmaD))
  have hid (s : ℝ) (hq : mixedDenominator s ≠ 0) :
      mixedValue s - mixedDensity s = s * mixedRootPolynomial s / (6 * mixedDenominator s ^ 2) := by
    unfold mixedValue mixedDensity mixedRootPolynomial
    field_simp
    ring
  have h := hid sigmaD hq
  rw [sigmaD_spec.2, mul_zero, zero_div] at h
  exact sub_eq_zero.mp h
@[simp] theorem mixedCurve_epsilonD : mixedCurve epsilonD = epsilonD := by
  simp only [mixedCurve, not_le.mpr epsilonStar_lt_epsilonD, ite_false, le_refl, ite_true,
    mixedInverse_epsilonD, mixedValue_sigmaD]
@[simp] theorem twoHeadCurve_quarter : twoHeadCurve (1 / 4) = 1 / 4 := by
  norm_num only [twoHeadCurve, show (1 / 4 : ℝ) ≠ 0 by norm_num, ite_false,
    not_le.mpr epsilonC_lt_quarter, twoHeadInverse_quarter, twoHeadValue,
    twoHeadDensity_two_thirds, twoHeadDenominator]
theorem splitValue_index_two {r : ℝ} (hlo : 1 / 3 ≤ r) (hhi : r < 1 / 2) :
    splitValue r = (-5 * r ^ 2 + 6 * r - 1) / 6 := by
  have hr : 0 < r := by linarith
  have hj : splitIndex r = 2 := by
    unfold splitIndex
    have hceil : ⌈(1 - r) / r⌉₊ = 2 := by
      apply (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).mpr
      constructor
      · norm_num only [Nat.reduceSub, Nat.cast_one]
        apply (lt_div_iff₀ hr).mpr
        linarith
      · apply (div_le_iff₀ hr).mpr
        norm_num
        linarith
    rw [hceil]
    decide
  unfold splitValue
  rw [ite_eq_right hr.ne', hj]
  norm_num
theorem sqrt_two_epsilonStar : Real.sqrt (2 * epsilonStar) = (9 - Real.sqrt 21) / 10 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  apply (Real.sqrt_eq_iff_eq_sq ?_ ?_).mpr
  · unfold epsilonStar
    nlinarith
  · unfold epsilonStar
    nlinarith
  · nlinarith
theorem mixedValue_sigmaZero : mixedValue sigmaZero = splitValue (Real.sqrt (2 * epsilonStar)) := by
  have hs : (Real.sqrt 21) ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  rw [sqrt_two_epsilonStar, splitValue_index_two (by nlinarith : (1 / 3 : ℝ) ≤
    (9 - Real.sqrt 21) / 10) (by nlinarith : (9 - Real.sqrt 21) / 10 < (1 / 2 : ℝ))]
  have hd := ne_of_gt (mixedDenominator_pos (by linarith [sigmaZero_bounds.1] : 0 ≤ sigmaZero))
  unfold mixedValue
  apply (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd))).mpr
  unfold mixedDenominator sigmaZero
  have h3 : (Real.sqrt 21) ^ 3 = 21 * Real.sqrt 21 := by rw [pow_succ, hs]
  have h4 : (Real.sqrt 21) ^ 4 = 441 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs]; norm_num
  have h5 : (Real.sqrt 21) ^ 5 = 441 * Real.sqrt 21 := by rw [pow_succ, h4]
  have h6 : (Real.sqrt 21) ^ 6 = 9261 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hs]; norm_num
  ring_nf
  simp only [hs, h3, h4, h5, h6]
  ring
theorem mixed_branch_match :
    mixedValue (mixedInverse epsilonStar) = splitValue (Real.sqrt (2 * epsilonStar)) := by
  rw [mixedInverse_epsilonStar, mixedValue_sigmaZero]
theorem epsilonC_bounds : (13 / 121 : ℝ) ≤ epsilonC ∧ epsilonC ≤ 9 / 80 := by
  have hleft := twoHeadDensity_strictAntiOn_full.antitoneOn
    (show zC ∈ Set.Icc (2 / 3 : ℝ) (4 / 5) from ⟨by linarith [zC_spec.1.1], zC_spec.1.2⟩)
    (show (4 / 5 : ℝ) ∈ Set.Icc (2 / 3 : ℝ) (4 / 5) by norm_num) zC_spec.1.2
  have hright := twoHeadDensity_strictAntiOn_full.antitoneOn
    (show (3 / 4 : ℝ) ∈ Set.Icc (2 / 3 : ℝ) (4 / 5) by norm_num)
    (show zC ∈ Set.Icc (2 / 3 : ℝ) (4 / 5) from ⟨by linarith [zC_spec.1.1], zC_spec.1.2⟩)
    zC_spec.1.1
  norm_num [twoHeadDensity, twoHeadDenominator] at hleft hright
  exact ⟨hleft, hright⟩
theorem twoHeadValue_zC : twoHeadValue zC = splitValue (Real.sqrt (2 * epsilonC)) := by
  have he := epsilonC_bounds
  have he0 : 0 ≤ 2 * epsilonC := by linarith
  have hs := Real.sq_sqrt he0
  have hn := Real.sqrt_nonneg (2 * epsilonC)
  rw [splitValue_index_two (by nlinarith : (1 / 3 : ℝ) ≤ Real.sqrt (2 * epsilonC))
    (by nlinarith : Real.sqrt (2 * epsilonC) < (1 / 2 : ℝ))]
  have hz := zC_spec.1
  have hq := ne_of_gt (twoHeadDenominator_pos (by linarith [hz.1] : (2 / 3 : ℝ) ≤ zC))
  have hid (z : ℝ) (hq : twoHeadDenominator z ≠ 0) :
      (twoHeadValue z + 5 / 3 * twoHeadDensity z + 1 / 6) ^ 2 - 2 * twoHeadDensity z =
        z ^ 2 * (z - 1) ^ 2 * twoHeadRootPolynomial z / (576 * twoHeadDenominator z ^ 4) := by
    unfold twoHeadValue twoHeadDensity twoHeadRootPolynomial
    field_simp
    unfold twoHeadDenominator
    ring
  have hi := hid zC hq
  rw [zC_spec.2, mul_zero, zero_div] at hi
  change (twoHeadValue zC + 5 / 3 * epsilonC + 1 / 6) ^ 2 - 2 * epsilonC = 0 at hi
  have hv : 0 ≤ twoHeadValue zC := by
    unfold twoHeadValue
    change 0 ≤ epsilonC + (3 * zC - 2) ^ 2 * (1 - zC) * (3 * zC - 1) /
      (24 * twoHeadDenominator zC ^ 2)
    have h1 : 0 ≤ 1 - zC := by linarith [hz.2]
    have h2 : 0 ≤ 3 * zC - 1 := by linarith [hz.1]
    have he' : 0 ≤ epsilonC := by linarith
    positivity
  nlinarith
theorem twoHead_branch_match :
    twoHeadValue (twoHeadInverse epsilonC) = splitValue (Real.sqrt (2 * epsilonC)) := by
  rw [twoHeadInverse_epsilonC, twoHeadValue_zC]
end Erdos1017.Benchmark
end
-- SplitCurve
section
namespace Erdos1017.Benchmark
noncomputable def splitPolynomial (j : ℕ) (r : ℝ) : ℝ :=
  (-(2 * (j : ℝ) + 1) * r ^ 2 + 2 * ((j : ℝ) + 1) * r - 1) /
    ((j : ℝ) * ((j : ℝ) + 1))
theorem splitPolynomial_adjacent (j : ℕ) (hj : 0 < j) :
    splitPolynomial j (1 / ((j : ℝ) + 1)) =
      splitPolynomial (j + 1) (1 / ((j : ℝ) + 1)) := by
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  unfold splitPolynomial
  push_cast
  field_simp
  ring
theorem splitIndex_reciprocal (n : ℕ) : splitIndex (1 / ((n : ℝ) + 1)) = max 1 n := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have heq : (1 - 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1)) = n := by
    field_simp
    ring
  simp only [splitIndex, heq, Nat.ceil_natCast]
theorem splitValue_on_cell (n : ℕ) {r : ℝ}
    (hr : r ∈ Set.Icc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    splitValue r = splitPolynomial (n + 1) r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  by_cases heq : r = 1 / ((n : ℝ) + 1)
  · subst r
    unfold splitValue
    rw [ite_eq_right hr0.ne', splitIndex_reciprocal]
    cases n with
    | zero => norm_num [splitPolynomial]
    | succ n =>
      have hm : max 1 (n + 1) = n + 1 := max_eq_right (by omega)
      rw [hm]
      change splitPolynomial (n + 1) (1 / ((↑(n + 1) : ℝ) + 1)) = _
      exact splitPolynomial_adjacent (n + 1) (by omega)
  · have hhi : r < 1 / ((n : ℝ) + 1) := lt_of_le_of_ne hr.2 heq
    have hceil : ⌈(1 - r) / r⌉₊ = n + 1 := by
      apply (Nat.ceil_eq_iff (by omega : n + 1 ≠ 0)).mpr
      constructor
      · simp only [Nat.add_sub_cancel]
        apply (lt_div_iff₀ hr0).mpr
        have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mp hhi
        nlinarith
      · apply (div_le_iff₀ hr0).mpr
        have h := (div_le_iff₀ (by positivity : (0 : ℝ) < n + 2)).mp hr.1
        push_cast
        nlinarith
    have hj : splitIndex r = n + 1 := by
      unfold splitIndex
      rw [hceil, max_eq_right (by omega : 1 ≤ n + 1)]
    unfold splitValue
    rw [ite_eq_right hr0.ne', hj]
    rfl
theorem splitValue_continuousOn_cell (n : ℕ) :
    ContinuousOn splitValue (Set.Icc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) := by
  apply (continuousOn_congr (fun _ hr => splitValue_on_cell n hr)).mpr
  unfold splitPolynomial
  fun_prop
theorem splitValue_bounds {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ splitValue r ∧ splitValue r ≤ r ^ 2 := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp [splitValue]
  have hj : 1 ≤ splitIndex r := le_max_left _ _
  have hj' : (1 : ℝ) ≤ splitIndex r := by exact_mod_cast hj
  have hceil : (1 - r) / r ≤ (splitIndex r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(1 - r) / r⌉₊)
  have hprod : 1 - r ≤ (splitIndex r : ℝ) * r := (div_le_iff₀ hr0).mp hceil
  have hd : 0 < (splitIndex r : ℝ) * ((splitIndex r : ℝ) + 1) := by positivity
  unfold splitValue
  rw [ite_eq_right hr0.ne']
  dsimp only
  constructor
  · apply div_nonneg _ hd.le
    have hp := mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ 2 * (splitIndex r : ℝ) * r + r - 1 by nlinarith [hr.2])
    nlinarith
  · apply (div_le_iff₀ hd).mpr
    have hp := sq_nonneg ((splitIndex r : ℝ) * r - (1 - r))
    have hnonneg : 0 ≤ (splitIndex r : ℝ) * r ^ 2 := by positivity
    nlinarith
theorem splitValue_tendsto_zero :
    Filter.Tendsto splitValue (nhdsWithin 0 (Set.Icc (0 : ℝ) 1)) (nhds 0) := by
  have hpow : Filter.Tendsto (fun r : ℝ => r ^ 2) (nhdsWithin 0 (Set.Icc (0 : ℝ) 1)) (nhds 0) := by
    have hc : ContinuousAt (fun r : ℝ => r ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h := squeeze_zero' (f := splitValue) (g := fun r : ℝ => r ^ 2)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr => (splitValue_bounds hr).1)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr => (splitValue_bounds hr).2)
    hpow
  simpa using h
theorem splitValue_continuousOn_above_reciprocal (n : ℕ) :
    ContinuousOn splitValue (Set.Icc (1 / ((n : ℝ) + 2)) 1) := by
  induction n with
  | zero => simpa using splitValue_continuousOn_cell 0
  | succ n ih =>
    have hc := (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
      ⟨splitValue_continuousOn_cell (n + 1), ih⟩
    have hlow : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have hhigh : 1 / ((n : ℝ) + 2) ≤ (1 : ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    norm_num only [Nat.cast_add, Nat.cast_one] at hc ⊢
    convert hc using 1
    rw [show (n : ℝ) + 1 + 2 = n + 3 by ring,
      show (n : ℝ) + 1 + 1 = n + 2 by ring, Set.Icc_union_Icc_eq_Icc hlow hhigh]
theorem splitValue_continuousOn : ContinuousOn splitValue (Set.Icc (0 : ℝ) 1) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simpa [ContinuousWithinAt, splitValue] using splitValue_tendsto_zero
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr0
    have hlo : 1 / ((n : ℝ) + 2) < r := by
      apply lt_of_le_of_lt _ hn
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    apply ((splitValue_continuousOn_above_reciprocal n) r ⟨hlo.le, hr.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlo), self_mem_nhdsWithin] with x hx hx'
    exact ⟨hx.le, hx'.2⟩
end Erdos1017.Benchmark
end
-- BenchmarkContactGeometry
section
namespace Erdos1017.Benchmark
theorem mixedValue_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt mixedValue
      (((s + 1) / (3 * s)) *
        (-s * (2 + 24 * s + 93 * s ^ 2 + 120 * s ^ 3) / mixedDenominator s ^ 3)) s := by
  have hi := hasDerivAt_id s
  have hn := ((((hasDerivAt_const s (6 : ℝ)).add (hi.const_mul 46)).add
    ((hi.pow 2).const_mul 85)).sub ((hi.pow 3).const_mul 16)).sub
      ((hi.pow 4).const_mul 16)
  have hd := (((hi.pow 2).add (hi.const_mul 8)).add_const 2).pow 2 |>.const_mul 6
  have hq := ne_of_gt (mixedDenominator_pos hs.le)
  convert hn.div hd (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq)) using 1
  · rfl
  · dsimp [mixedDenominator] at *
    field_simp
    ring
theorem twoHeadValue_hasDerivAt {z : ℝ} (hz : 2 / 3 ≤ z) :
    HasDerivAt twoHeadValue
      (((4 - 3 * z) / (3 * z)) *
        (z * (21 * z ^ 3 - 39 * z ^ 2 + 24 * z - 5) /
          (8 * twoHeadDenominator z ^ 3))) z := by
  have hi := hasDerivAt_id z
  have hn := ((((hi.const_mul 3).sub_const 2).pow 2).mul
    ((hasDerivAt_const z (1 : ℝ)).sub hi)).mul ((hi.const_mul 3).sub_const 1)
  have hd := ((((hi.pow 2).add hi).sub_const 1).pow 2).const_mul 24
  have hq := ne_of_gt (twoHeadDenominator_pos hz)
  have hz0 : z ≠ 0 := by linarith
  convert (twoHeadDensity_hasDerivAt hz).add
    (hn.div hd (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq))) using 1
  · rfl
  · dsimp [twoHeadDenominator] at *
    field_simp
    ring
theorem splitPolynomial_density_hasDerivAt (j : ℕ) (hj : 0 < j)
    {d : ℝ} (hd : d < 1 / 2) :
    HasDerivAt (fun x : ℝ => splitPolynomial j (Real.sqrt (1 - 2 * x)))
      (2 * (2 * (j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) -
        2 / ((j : ℝ) * Real.sqrt (1 - 2 * d))) d := by
  have hj0 : (j : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hj)
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hr : 0 < 1 - 2 * d := by linarith
  have hs := ((hasDerivAt_const d (1 : ℝ)).sub ((hasDerivAt_id d).const_mul 2)).sqrt hr.ne'
  have hs0 : Real.sqrt (1 - 2 * d) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  have hn := ((((hs.pow 2).const_mul (-(2 * (j : ℝ) + 1))).add
    (hs.const_mul (2 * ((j : ℝ) + 1)))).sub_const 1).div_const
      ((j : ℝ) * ((j : ℝ) + 1))
  convert hn using 1
  · rfl
  · dsimp
    field_simp
    ring
theorem splitPolynomial_density_slope_hasDerivAt (j : ℕ) (hj : 0 < j)
    {d : ℝ} (hd : d < 1 / 2) :
    HasDerivAt (fun x : ℝ =>
      2 * (2 * (j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) -
        2 / ((j : ℝ) * Real.sqrt (1 - 2 * x)))
      (-2 / ((j : ℝ) * Real.sqrt (1 - 2 * d) ^ 3)) d := by
  have hj0 : (j : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hj)
  have hr : 0 < 1 - 2 * d := by linarith
  have hs := ((hasDerivAt_const d (1 : ℝ)).sub ((hasDerivAt_id d).const_mul 2)).sqrt hr.ne'
  have hs0 : Real.sqrt (1 - 2 * d) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  have h := (hasDerivAt_const d
    (2 * (2 * (j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)))).sub
      ((hasDerivAt_const d (2 : ℝ)).div (hs.const_mul (j : ℝ)) (mul_ne_zero hj0 hs0))
  convert h using 1
  · rfl
  · dsimp
    field_simp
    ring
theorem splitPolynomial_density_curvature_neg (j : ℕ) (hj : 0 < j)
    {d : ℝ} (hd : d < 1 / 2) :
    -2 / ((j : ℝ) * Real.sqrt (1 - 2 * d) ^ 3) < 0 := by
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hr : 0 < Real.sqrt (1 - 2 * d) := Real.sqrt_pos.mpr (by linarith)
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hj0 (pow_pos hr 3))
theorem splitValue_density_hasDerivWithinAt_cell (n : ℕ) {d : ℝ}
    (hcell : Real.sqrt (1 - 2 * d) ∈
      Set.Icc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    HasDerivWithinAt (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x)))
      (2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) /
        (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) -
          2 / (((n + 1 : ℕ) : ℝ) * Real.sqrt (1 - 2 * d)))
      {x : ℝ | Real.sqrt (1 - 2 * x) ∈
        Set.Icc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))} d := by
  have hr : 0 < Real.sqrt (1 - 2 * d) := lt_of_lt_of_le (by positivity) hcell.1
  have hd : d < 1 / 2 := by
    have := Real.sqrt_pos.mp hr
    linarith
  exact (splitPolynomial_density_hasDerivAt (n + 1) (by omega) hd).hasDerivWithinAt.congr_of_mem
    (fun x hx => splitValue_on_cell n hx) hcell
theorem splitValue_density_hasDerivAt (n : ℕ) {d : ℝ}
    (hcell : Real.sqrt (1 - 2 * d) ∈
      Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    HasDerivAt (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x)))
      (2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) /
        (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) -
          2 / (((n + 1 : ℕ) : ℝ) * Real.sqrt (1 - 2 * d))) d := by
  have hc : ContinuousAt (fun x : ℝ => Real.sqrt (1 - 2 * x)) d := by fun_prop
  have hnear : ∀ᶠ x in nhds d, Real.sqrt (1 - 2 * x) ∈
      Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) :=
    hc.eventually (isOpen_Ioo.mem_nhds hcell)
  have hr : 0 < Real.sqrt (1 - 2 * d) := lt_trans (by positivity) hcell.1
  have hd : d < 1 / 2 := by
    have := Real.sqrt_pos.mp hr
    linarith
  apply (splitPolynomial_density_hasDerivAt (n + 1) (by omega) hd).congr_of_eventuallyEq
  filter_upwards [hnear] with x hx
  exact splitValue_on_cell n ⟨hx.1.le, hx.2.le⟩
theorem splitValue_density_deriv_hasDerivAt (n : ℕ) {d : ℝ}
    (hcell : Real.sqrt (1 - 2 * d) ∈
      Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    HasDerivAt (deriv (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x))))
      (-2 / (((n + 1 : ℕ) : ℝ) * Real.sqrt (1 - 2 * d) ^ 3)) d := by
  have hc : ContinuousAt (fun x : ℝ => Real.sqrt (1 - 2 * x)) d := by fun_prop
  have hnear : ∀ᶠ x in nhds d, Real.sqrt (1 - 2 * x) ∈
      Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) :=
    hc.eventually (isOpen_Ioo.mem_nhds hcell)
  have hr : 0 < Real.sqrt (1 - 2 * d) := lt_trans (by positivity) hcell.1
  have hd : d < 1 / 2 := by
    have := Real.sqrt_pos.mp hr
    linarith
  apply (splitPolynomial_density_slope_hasDerivAt (n + 1) (by omega) hd).congr_of_eventuallyEq
  filter_upwards [hnear] with x hx
  exact (splitValue_density_hasDerivAt n hx).deriv
theorem splitValue_density_curvature_neg (n : ℕ) {d : ℝ}
    (hcell : Real.sqrt (1 - 2 * d) ∈
      Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    deriv (deriv (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x)))) d < 0 := by
  have hr : 0 < Real.sqrt (1 - 2 * d) := lt_trans (by positivity) hcell.1
  have hd : d < 1 / 2 := by
    have := Real.sqrt_pos.mp hr
    linarith
  rw [(splitValue_density_deriv_hasDerivAt n hcell).deriv]
  exact splitPolynomial_density_curvature_neg (n + 1) (by omega) hd
theorem splitPolynomial_reciprocal (m : ℕ) (hm : 0 < m) :
    splitPolynomial m (1 / (m : ℝ)) = ((m : ℝ) - 1) / (m : ℝ) ^ 3 := by
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold splitPolynomial
  field_simp
  ring
theorem splitValue_reciprocal (m : ℕ) (hm : 2 ≤ m) :
    splitValue (1 / (m : ℝ)) = ((m : ℝ) - 1) / (m : ℝ) ^ 3 := by
  have hm' : (m - 1 : ℕ) + 1 = m := by omega
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcell : 1 / (m : ℝ) ∈
      Set.Icc (1 / (((m - 1 : ℕ) : ℝ) + 2)) (1 / (((m - 1 : ℕ) : ℝ) + 1)) := by
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm'
    rw [hcast]
    refine ⟨?_, le_rfl⟩
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  rw [splitValue_on_cell (m - 1) hcell, hm']
  exact splitPolynomial_reciprocal m (by omega)
theorem split_cusp_left_own_slope (m : ℕ) (hm : 2 ≤ m) :
    -(2 * (2 * ((m - 1 : ℕ) : ℝ) + 1) /
      (((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) + 1)) -
        2 / (((m - 1 : ℕ) : ℝ) * (1 / (m : ℝ)))) = 2 - 2 / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
  have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  field_simp [hm0, hm1]
  ring
theorem split_cusp_right_own_slope (m : ℕ) (hm : 0 < m) :
    -(2 * (2 * (m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 1)) -
        2 / ((m : ℝ) * (1 / (m : ℝ)))) =
      2 - 2 / (m : ℝ) - 2 / ((m : ℝ) + 1) := by
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring
theorem split_cusp_upper_slope_lt_two (m : ℕ) (hm : 0 < m) :
    2 - 2 / (m : ℝ) < 2 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : 0 < 2 / (m : ℝ) := div_pos (by norm_num) hm0
  linarith
theorem split_cusp_lower_slope_ge_eleven_tenths (m : ℕ) (hm : 4 ≤ m) :
    11 / 10 ≤ 2 - 2 / (m : ℝ) - 2 / ((m : ℝ) + 1) := by
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 2 / (m : ℝ) ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h2 : 2 / ((m : ℝ) + 1) ≤ 2 / 5 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith
theorem split_cusp_lower_slope_three :
    2 - 2 / (3 : ℝ) - 2 / ((3 : ℝ) + 1) = 5 / 6 := by norm_num
theorem mixed_own_slope_sigmaZero :
    (sigmaZero + 1) / (3 * sigmaZero) = (Real.sqrt 21 - 1) / 6 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hs0 : sigmaZero ≠ 0 := ne_of_gt (lt_trans (by norm_num) sigmaZero_bounds.1)
  unfold sigmaZero at *
  field_simp
  nlinarith
theorem split_own_slope_epsilonStar :
    -(2 * (2 * (2 : ℝ) + 1) / ((2 : ℝ) * ((2 : ℝ) + 1)) -
        2 / ((2 : ℝ) * Real.sqrt (2 * epsilonStar))) = (Real.sqrt 21 - 1) / 6 := by
  rw [sqrt_two_epsilonStar]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  have hs0 : 9 - Real.sqrt 21 ≠ 0 := by nlinarith
  field_simp
  nlinarith
end Erdos1017.Benchmark
end
-- BenchmarkContinuity
section
namespace Erdos1017.Benchmark
theorem mixedInverse_continuousOn : ContinuousOn mixedInverse (Set.Icc epsilonStar epsilonD) := by
  have horder : sigmaD ≤ sigmaZero := by linarith [sigmaD_spec.1.2, sigmaZero_bounds.1]
  have hmap : Set.MapsTo mixedDensity (Set.Icc sigmaD sigmaZero) (Set.Icc epsilonStar epsilonD) := by
    intro s hs
    constructor
    · rw [← mixedDensity_sigmaZero]
      exact mixedDensity_strictAntiOn.antitoneOn hs ⟨horder, le_rfl⟩ hs.2
    · exact mixedDensity_strictAntiOn.antitoneOn ⟨le_rfl, horder⟩ hs hs.1
  let e : Set.Icc sigmaD sigmaZero ≃ Set.Icc epsilonStar epsilonD := {
    toFun := fun s => ⟨mixedDensity s, hmap s.property⟩
    invFun := fun x => ⟨mixedInverse x, (mixedInverse_spec x.property).1⟩
    left_inv := fun s => Subtype.ext (mixedInverse_unique (hmap s.property) s.property rfl).symm
    right_inv := fun x => Subtype.ext (mixedInverse_spec x.property).2 }
  have hc : Continuous e := mixedDensity_continuousOn.domRestrict.subtype_mk _
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_subtype_val.comp hc.continuous_symm_of_equiv_compact_to_t2
theorem twoHeadInverse_continuousOn : ContinuousOn twoHeadInverse (Set.Icc epsilonC (1 / 4)) := by
  have horder : (2 / 3 : ℝ) ≤ zC := by linarith [zC_spec.1.1]
  have hmap : Set.MapsTo twoHeadDensity (Set.Icc (2 / 3) zC) (Set.Icc epsilonC (1 / 4)) := by
    intro z hz
    constructor
    · exact twoHeadDensity_strictAntiOn.antitoneOn hz ⟨horder, le_rfl⟩ hz.2
    · rw [← twoHeadDensity_two_thirds]
      exact twoHeadDensity_strictAntiOn.antitoneOn ⟨le_rfl, horder⟩ hz hz.1
  let e : Set.Icc (2 / 3) zC ≃ Set.Icc epsilonC (1 / 4) := {
    toFun := fun z => ⟨twoHeadDensity z, hmap z.property⟩
    invFun := fun x => ⟨twoHeadInverse x, (twoHeadInverse_spec x.property).1⟩
    left_inv := fun z => Subtype.ext (twoHeadInverse_unique (hmap z.property) z.property rfl).symm
    right_inv := fun x => Subtype.ext (twoHeadInverse_spec x.property).2 }
  have hc : Continuous e := twoHeadDensity_continuousOn.domRestrict.subtype_mk _
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_subtype_val.comp hc.continuous_symm_of_equiv_compact_to_t2
theorem epsilonStar_pos : 0 < epsilonStar := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  unfold epsilonStar
  nlinarith
theorem epsilonD_lt_quarter : epsilonD < 1 / 4 := by
  have hc : ContinuousOn mixedDensity (Set.Icc 1 sigmaZero) := by
    intro s hs
    have hd := mixedDenominator_pos (by linarith [hs.1] : 0 ≤ s)
    unfold mixedDenominator at hd
    unfold mixedDensity mixedDenominator
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hm : StrictAntiOn mixedDensity (Set.Icc 1 sigmaZero) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    intro s hs
    have hs1 := (interior_subset hs).1
    have hs0 : 0 < s := by linarith
    rw [(mixedDensity_hasDerivAt hs0.le).deriv]
    apply div_neg_of_neg_of_pos
    · have : 0 < 2 + 24 * s + 93 * s ^ 2 + 120 * s ^ 3 := by positivity
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs0) this
    · exact pow_pos (mixedDenominator_pos hs0.le) 3
  have h := hm.antitoneOn (show (1 : ℝ) ∈ Set.Icc 1 sigmaZero from
    ⟨le_rfl, by linarith [sigmaZero_bounds.1]⟩)
    (show sigmaD ∈ Set.Icc 1 sigmaZero from
      ⟨sigmaD_spec.1.1, by linarith [sigmaD_spec.1.2, sigmaZero_bounds.1]⟩) sigmaD_spec.1.1
  norm_num [mixedDensity, mixedDenominator] at h
  change mixedDensity sigmaD < 1 / 4
  unfold mixedDensity mixedDenominator
  linarith
theorem splitDensity_continuousOn :
    ContinuousOn (fun e : ℝ => splitValue (Real.sqrt (2 * e))) (Set.Icc 0 (1 / 4)) := by
  apply splitValue_continuousOn.comp (by fun_prop)
  intro e he
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  apply (Real.sqrt_le_iff).mpr
  constructor <;> nlinarith [he.2]
set_option maxHeartbeats 1600000 in
theorem mixedRational_continuousOn :
    ContinuousOn (fun e => mixedValue (mixedInverse e)) (Set.Icc epsilonStar epsilonD) := by
  have hc : ContinuousOn mixedValue (Set.Icc sigmaD sigmaZero) := by
    intro s hs
    have hd := mixedDenominator_pos (by linarith [sigmaD_spec.1.1, hs.1] : 0 ≤ s)
    unfold mixedDenominator at hd
    unfold mixedValue mixedDenominator
    apply ContinuousAt.continuousWithinAt
    have hu : ContinuousAt (fun t : ℝ => 6 + 46*t + 85*t^2 - 16*t^3 - 16*t^4) s := by fun_prop
    have hv : ContinuousAt (fun t : ℝ => 6*(t^2+8*t+2)^2) s := by fun_prop
    have hd6 : (6 : ℝ)*(s^2+8*s+2)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hd.ne')
    exact hu.div hv hd6
  exact hc.comp mixedInverse_continuousOn (fun _ he => (mixedInverse_spec he).1)
theorem twoHeadRational_continuousOn :
    ContinuousOn (fun e => twoHeadValue (twoHeadInverse e)) (Set.Icc epsilonC (1 / 4)) := by
  have hc : ContinuousOn twoHeadValue (Set.Icc (2 / 3) zC) := by
    intro z hz
    have hd := twoHeadDenominator_pos hz.1
    unfold twoHeadDenominator at hd
    unfold twoHeadValue twoHeadDensity twoHeadDenominator
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  exact hc.comp twoHeadInverse_continuousOn (fun _ he => (twoHeadInverse_spec he).1)
theorem mixedCurve_continuousOn : ContinuousOn mixedCurve (Set.Icc 0 (1 / 4)) := by
  have hfirst : ContinuousOn mixedCurve (Set.Icc 0 epsilonStar) := by
    apply (continuousOn_congr (fun e he => show mixedCurve e = splitValue (Real.sqrt (2 * e)) by
      exact ite_eq_left he.2)).mpr
    exact splitDensity_continuousOn.mono (fun e he =>
      ⟨he.1, he.2.trans (epsilonStar_lt_epsilonD.trans epsilonD_lt_quarter).le⟩)
  have hmiddle : ContinuousOn mixedCurve (Set.Icc epsilonStar epsilonD) := by
    apply (continuousOn_congr (fun e he => show mixedCurve e = mixedValue (mixedInverse e) by
      by_cases heq : e = epsilonStar
      · subst e
        rw [mixed_branch_match]
        exact ite_eq_left le_rfl
      · have hlt : epsilonStar < e := lt_of_le_of_ne he.1 (Ne.symm heq)
        simp only [mixedCurve, not_le.mpr hlt, ite_false, he.2, ite_true])).mpr
    exact mixedRational_continuousOn
  have hlast : ContinuousOn mixedCurve (Set.Icc epsilonD (1 / 4)) := by
    apply (continuousOn_congr (fun e he => show mixedCurve e = e by
      by_cases heq : e = epsilonD
      · simpa only [heq] using mixedCurve_epsilonD
      · have hlt : epsilonD < e := lt_of_le_of_ne he.1 (Ne.symm heq)
        simp only [mixedCurve, not_le.mpr (epsilonStar_lt_epsilonD.trans hlt), ite_false,
          not_le.mpr hlt])).mpr
    exact continuousOn_id
  have hjoin := (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨hfirst, hmiddle⟩
  rw [Set.Icc_union_Icc_eq_Icc epsilonStar_pos.le epsilonStar_lt_epsilonD.le] at hjoin
  have hfull := (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨hjoin, hlast⟩
  rwa [Set.Icc_union_Icc_eq_Icc (epsilonStar_pos.trans epsilonStar_lt_epsilonD).le
    epsilonD_lt_quarter.le] at hfull
theorem twoHeadCurve_continuousOn : ContinuousOn twoHeadCurve (Set.Icc 0 (1 / 4)) := by
  have heC : 0 < epsilonC := by linarith [epsilonC_bounds.1]
  have hfirst : ContinuousOn twoHeadCurve (Set.Icc 0 epsilonC) := by
    apply (continuousOn_congr (fun e he => show twoHeadCurve e = splitValue (Real.sqrt (2 * e)) by
      by_cases he0 : e = 0
      · simp [he0, twoHeadCurve, splitValue]
      · simp only [twoHeadCurve, he0, ite_false, he.2, ite_true])).mpr
    exact splitDensity_continuousOn.mono (fun e he => ⟨he.1, he.2.trans epsilonC_lt_quarter.le⟩)
  have hsecond : ContinuousOn twoHeadCurve (Set.Icc epsilonC (1 / 4)) := by
    apply (continuousOn_congr (fun e he => show twoHeadCurve e = twoHeadValue (twoHeadInverse e) by
      have he0 : e ≠ 0 := ne_of_gt (heC.trans_le he.1)
      by_cases heq : e = epsilonC
      · subst e
        rw [twoHead_branch_match]
        simp only [twoHeadCurve, he0, ite_false, le_refl, ite_true]
      · have hlt : epsilonC < e := lt_of_le_of_ne he.1 (Ne.symm heq)
        simp only [twoHeadCurve, he0, ite_false, not_le.mpr hlt])).mpr
    exact twoHeadRational_continuousOn
  have hfull := (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨hfirst, hsecond⟩
  rwa [Set.Icc_union_Icc_eq_Icc heC.le epsilonC_lt_quarter.le] at hfull
@[simp] theorem mixedCurve_zero : mixedCurve 0 = 0 := by
  simp [mixedCurve, epsilonStar_pos.le, splitValue]
@[simp] theorem twoHeadCurve_zero : twoHeadCurve 0 = 0 := by
  simp [twoHeadCurve]
@[simp] theorem mixedCurve_quarter : mixedCurve (1 / 4) = 1 / 4 := by
  simp only [mixedCurve, not_le.mpr (epsilonStar_lt_epsilonD.trans epsilonD_lt_quarter),
    ite_false, not_le.mpr epsilonD_lt_quarter]
end Erdos1017.Benchmark
namespace Erdos1017
theorem benchmark_continuousOn : ContinuousOn benchmark (Set.Icc (0 : ℝ) (1 / 2)) := by
  have hfirst : ContinuousOn benchmark (Set.Icc (0 : ℝ) (1 / 4)) := by
    apply (continuousOn_congr (fun d (hd : d ∈ Set.Icc (0 : ℝ) (1 / 4)) => benchmark_of_le_quarter hd.2)).mpr
    exact continuousOn_id
  have hsecond : ContinuousOn benchmark (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    have hc := (Benchmark.mixedCurve_continuousOn.sup Benchmark.twoHeadCurve_continuousOn).comp
      (show ContinuousOn (fun d : ℝ => 1 / 2 - d) (Set.Icc (1 / 4) (1 / 2)) by fun_prop)
      (show Set.MapsTo (fun d : ℝ => 1 / 2 - d) (Set.Icc (1 / 4) (1 / 2)) (Set.Icc 0 (1 / 4)) by
        intro d hd
        constructor <;> linarith [hd.1, hd.2])
    apply (continuousOn_congr (fun d (hd : d ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) => show benchmark d =
      max (Benchmark.mixedCurve (1 / 2 - d)) (Benchmark.twoHeadCurve (1 / 2 - d)) by
      by_cases hq : d = 1 / 4
      · subst d
        rw [benchmark_of_le_quarter le_rfl]
        norm_num only [show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num,
          Benchmark.mixedCurve_quarter, Benchmark.twoHeadCurve_quarter, max_self]
      · by_cases hh : d = 1 / 2
        · subst d
          rw [benchmark_half]
          simp
        · have hq' : 1 / 4 < d := lt_of_le_of_ne hd.1 (Ne.symm hq)
          have hh' : d < 1 / 2 := lt_of_le_of_ne hd.2 hh
          simp only [benchmark, not_le.mpr hq', ite_false, hh', ite_true])).mpr
    exact hc
  have hfull := (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨hfirst, hsecond⟩
  rwa [Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at hfull
end Erdos1017
end
-- BenchmarkFamilyGuards
section
namespace Erdos1017.Benchmark
theorem epsilonStar_lt_tenth : epsilonStar < 1 / 10 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  unfold epsilonStar
  nlinarith
theorem tenth_lt_epsilonC : (1 / 10 : ℝ) < epsilonC := by
  linarith [epsilonC_bounds.1]
theorem epsilonC_lt_nine_eightieths : epsilonC < 9 / 80 := by
  have hz : (3 / 4 : ℝ) < zC := by
    have hne : zC ≠ 3 / 4 := by
      intro h
      have hr := zC_spec.2
      rw [h] at hr
      norm_num [twoHeadRootPolynomial] at hr
    exact lt_of_le_of_ne zC_spec.1.1 hne.symm
  have h := twoHeadDensity_strictAntiOn_full
    (show (3 / 4 : ℝ) ∈ Set.Icc (2 / 3) (4 / 5) by norm_num)
    (show zC ∈ Set.Icc (2 / 3 : ℝ) (4 / 5) from
      ⟨by linarith [zC_spec.1.1], zC_spec.1.2⟩) hz
  norm_num [twoHeadDensity, twoHeadDenominator] at h
  exact h
theorem eighth_lt_epsilonD : (1 / 8 : ℝ) < epsilonD := by
  have h := mixedDensity_strictAntiOn.antitoneOn
    (show sigmaD ∈ Set.Icc sigmaD sigmaZero from
      ⟨le_rfl, by linarith [sigmaD_spec.1.2, sigmaZero_bounds.1]⟩)
    (show (11 / 10 : ℝ) ∈ Set.Icc sigmaD sigmaZero from
      ⟨sigmaD_spec.1.2, sigmaZero_bounds.1.le⟩) sigmaD_spec.1.2
  norm_num [mixedDensity, mixedDenominator] at h
  change 1 / 8 < mixedDensity sigmaD
  unfold mixedDensity mixedDenominator
  linarith
theorem sigmaZero_lt_nineteen_fifteenths : sigmaZero < 19 / 15 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  unfold sigmaZero
  nlinarith
theorem stationary_slope_separation {s z : ℝ} (hs : 1 < s)
    (hz : 0 < z) (hzhi : z < 4 / 5) :
    (s + 1) / (3 * s) < 2 / 3 ∧ 2 / 3 < (4 - 3 * z) / (3 * z) := by
  constructor
  · apply (div_lt_iff₀ (by positivity : 0 < 3 * s)).mpr
    linarith
  · apply (lt_div_iff₀ (by positivity : 0 < 3 * z)).mpr
    linarith
theorem sigmaD_gt_one : (1 : ℝ) < sigmaD := by
  have hne : sigmaD ≠ 1 := by
    intro h
    have hr := sigmaD_spec.2
    rw [h] at hr
    norm_num [mixedRootPolynomial] at hr
  exact lt_of_le_of_ne sigmaD_spec.1.1 hne.symm
theorem zC_lt_four_fifths : zC < 4 / 5 := by
  have hne : zC ≠ 4 / 5 := by
    intro h
    have hr := zC_spec.2
    rw [h] at hr
    norm_num [twoHeadRootPolynomial] at hr
  exact lt_of_le_of_ne zC_spec.1.2 hne
set_option maxHeartbeats 1600000 in
theorem mixedValue_sub_two_thirds_density_strictMonoOn :
    StrictMonoOn (fun s => mixedValue s - 2 / 3 * mixedDensity s)
      (Set.Icc sigmaD sigmaZero) := by
  have hc : ContinuousOn (fun s => mixedValue s - 2 / 3 * mixedDensity s)
      (Set.Icc sigmaD sigmaZero) := by
    intro s hs
    have hd := mixedDenominator_pos (by linarith [sigmaD_spec.1.1, hs.1] : 0 ≤ s)
    unfold mixedDenominator at hd
    unfold mixedValue mixedDensity mixedDenominator
    apply ContinuousAt.continuousWithinAt
    have hu : ContinuousAt (fun t : ℝ => 6 + 46*t + 85*t^2 - 16*t^3 - 16*t^4) s := by fun_prop
    have hv : ContinuousAt (fun t : ℝ => 6*(t^2+8*t+2)^2) s := by fun_prop
    have hd6 : (6 : ℝ)*(s^2+8*s+2)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hd.ne')
    have ha : ContinuousAt (fun t : ℝ => 2 + 16*t + 33*t^2 - 15*t^4) s := by fun_prop
    have hb : ContinuousAt (fun t : ℝ => 2*(t^2+8*t+2)^2) s := by fun_prop
    have hd2 : (2 : ℝ)*(s^2+8*s+2)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hd.ne')
    exact (hu.div hv hd6).sub ((continuousAt_const (y := (2/3 : ℝ))).mul (ha.div hb hd2))
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  intro s hs
  have hs1 : 1 < s := sigmaD_gt_one.trans_le (interior_subset hs).1
  have hs0 : 0 < s := by linarith
  have hsl : (s + 1) / (3 * s) < 2 / 3 := by
    apply (div_lt_iff₀ (by positivity : 0 < 3 * s)).mpr
    linarith
  have hd : -s * (2 + 24 * s + 93 * s ^ 2 + 120 * s ^ 3) /
      mixedDenominator s ^ 3 < 0 := by
    apply div_neg_of_neg_of_pos
    · have hp : 0 < 2 + 24 * s + 93 * s ^ 2 + 120 * s ^ 3 := by positivity
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs0) hp
    · exact pow_pos (mixedDenominator_pos hs0.le) 3
  change 0 < deriv (mixedValue - fun s => 2 / 3 * mixedDensity s) s
  rw [((mixedValue_hasDerivAt hs0).sub
    ((mixedDensity_hasDerivAt hs0.le).const_mul (2 / 3))).deriv]
  nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hsl) hd]
theorem twoHeadValue_sub_two_thirds_density_strictAntiOn :
    StrictAntiOn (fun z => twoHeadValue z - 2 / 3 * twoHeadDensity z)
      (Set.Icc (2 / 3) zC) := by
  have hc : ContinuousOn (fun z => twoHeadValue z - 2 / 3 * twoHeadDensity z)
      (Set.Icc (2 / 3) zC) := by
    intro z hz
    have hd := twoHeadDenominator_pos hz.1
    unfold twoHeadDenominator at hd
    unfold twoHeadValue twoHeadDensity twoHeadDenominator
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
  intro z hz
  have hzlo := (interior_subset hz).1
  have hzhi : z < 4 / 5 := (interior_subset hz).2.trans_lt zC_lt_four_fifths
  have hz0 : 0 < z := by linarith
  have hsl : 2 / 3 < (4 - 3 * z) / (3 * z) := by
    apply (lt_div_iff₀ (by positivity : 0 < 3 * z)).mpr
    linarith
  have ht : 0 ≤ z - 2 / 3 := sub_nonneg.mpr hzlo
  have ht' : z - 2 / 3 ≤ 2 / 15 := by linarith
  have h2 : (z - 2 / 3) ^ 2 ≤ (2 / 15 : ℝ) ^ 2 := by gcongr
  have h3 : (z - 2 / 3) ^ 3 ≤ (2 / 15 : ℝ) ^ 3 := by gcongr
  have hp : 21 * z ^ 3 - 39 * z ^ 2 + 24 * z - 5 < 0 := by nlinarith
  have hd : z * (21 * z ^ 3 - 39 * z ^ 2 + 24 * z - 5) /
      (8 * twoHeadDenominator z ^ 3) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz0 hp)
      (mul_pos (by norm_num) (pow_pos (twoHeadDenominator_pos hzlo) 3))
  change deriv (twoHeadValue - fun z => 2 / 3 * twoHeadDensity z) z < 0
  rw [((twoHeadValue_hasDerivAt hzlo).sub
    ((twoHeadDensity_hasDerivAt hzlo).const_mul (2 / 3))).deriv]
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hsl) hd]
theorem stationary_family_difference_strictMonoOn :
    StrictMonoOn (fun e => twoHeadValue (twoHeadInverse e) - mixedValue (mixedInverse e))
      (Set.Icc epsilonC epsilonD) := by
  intro e he f hf hef
  have hes : e ∈ Set.Icc epsilonStar epsilonD :=
    ⟨by linarith [he.1, epsilonStar_lt_tenth, tenth_lt_epsilonC], he.2⟩
  have hfs : f ∈ Set.Icc epsilonStar epsilonD :=
    ⟨by linarith [hf.1, epsilonStar_lt_tenth, tenth_lt_epsilonC], hf.2⟩
  have hec : e ∈ Set.Icc epsilonC (1 / 4) :=
    ⟨he.1, he.2.trans epsilonD_lt_quarter.le⟩
  have hfc : f ∈ Set.Icc epsilonC (1 / 4) :=
    ⟨hf.1, hf.2.trans epsilonD_lt_quarter.le⟩
  have hse := mixedInverse_spec hes
  have hsf := mixedInverse_spec hfs
  have hze := twoHeadInverse_spec hec
  have hzf := twoHeadInverse_spec hfc
  have hs : mixedInverse f < mixedInverse e := by
    by_contra h
    have h := mixedDensity_strictAntiOn.antitoneOn hse.1 hsf.1 (le_of_not_gt h)
    rw [hse.2, hsf.2] at h
    linarith
  have hz : twoHeadInverse f < twoHeadInverse e := by
    by_contra h
    have h := twoHeadDensity_strictAntiOn.antitoneOn hze.1 hzf.1 (le_of_not_gt h)
    rw [hze.2, hzf.2] at h
    linarith
  have hw := mixedValue_sub_two_thirds_density_strictMonoOn hsf.1 hse.1 hs
  have hc := twoHeadValue_sub_two_thirds_density_strictAntiOn hzf.1 hze.1 hz
  dsimp only at hw hc ⊢
  rw [hse.2, hsf.2] at hw
  rw [hze.2, hzf.2] at hc
  linarith
noncomputable def mixedTangent (a e : ℝ) : ℝ :=
  mixedValue a + (a + 1) / (3 * a) * (e - mixedDensity a)
theorem mixedValue_sub_tangent {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    mixedValue s - mixedTangent a (mixedDensity s) =
      (s - a) ^ 2 *
        (120 * a * s ^ 2 + 62 * a * s + 8 * a + 31 * s ^ 2 + 16 * s + 2) /
        (6 * a * mixedDenominator a * mixedDenominator s ^ 2) := by
  have ha' := ha.ne'
  have hpa := (mixedDenominator_pos ha.le).ne'
  have hps := (mixedDenominator_pos hs).ne'
  unfold mixedTangent mixedValue mixedDensity
  field_simp
  unfold mixedDenominator
  ring
theorem mixedTangent_le_mixedValue {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    mixedTangent a (mixedDensity s) ≤ mixedValue s := by
  have h := mixedValue_sub_tangent ha hs
  have hn : 0 ≤ (s - a) ^ 2 *
      (120 * a * s ^ 2 + 62 * a * s + 8 * a + 31 * s ^ 2 + 16 * s + 2) /
      (6 * a * mixedDenominator a * mixedDenominator s ^ 2) := by
    have hpa := mixedDenominator_pos ha.le
    have hps := mixedDenominator_pos hs
    positivity
  linarith
theorem mixedTangent_le_mixedCurve {a e : ℝ} (ha : 0 < a)
    (he : e ∈ Set.Icc epsilonStar epsilonD) : mixedTangent a e ≤ mixedCurve e := by
  have hi := mixedInverse_spec he
  have hs : 0 ≤ mixedInverse e := by linarith [sigmaD_spec.1.1, hi.1.1]
  have ht := mixedTangent_le_mixedValue ha hs
  rw [hi.2] at ht
  have hcurve : mixedCurve e = mixedValue (mixedInverse e) := by
    by_cases heq : e = epsilonStar
    · subst e
      rw [mixed_branch_match]
      exact ite_eq_left le_rfl
    · have hlt := lt_of_le_of_ne he.1 (Ne.symm heq)
      simp only [mixedCurve, not_le.mpr hlt, ite_false, he.2, ite_true]
  rwa [hcurve]
theorem mixedTangent_anchor_lower :
    mixedTangent (117 / 100) (23243416 / (2 * 10 ^ 8)) =
      (138261458236451 : ℝ) / 1116960975000000 := by
  norm_num [mixedTangent, mixedValue, mixedDensity, mixedDenominator]
theorem mixedTangent_anchor_cutoff_gap :
    mixedTangent (117 / 100) (twoHeadDensity ((213 / 1000 + 2) / 3)) -
      twoHeadValue ((213 / 1000 + 2) / 3) =
        (151720393970785 : ℝ) / 21290658581268687754 := by
  norm_num [mixedTangent, mixedValue, mixedDensity, mixedDenominator,
    twoHeadValue, twoHeadDensity, twoHeadDenominator]
theorem mixedTangent_anchor_twoHead_gap {q : ℝ} (hq : 0 ≤ q) :
    mixedTangent (117 / 100) (twoHeadDensity ((q + 2) / 3)) -
      twoHeadValue ((q + 2) / 3) =
        (17211110 * q ^ 4 - 12094992 * q ^ 3 - 2436825 * q ^ 2 +
          4961734 * q - 863928) / (19857084 * (q ^ 2 + 7 * q + 1) ^ 2) := by
  have hz : (2 / 3 : ℝ) ≤ (q + 2) / 3 := by linarith
  have hp := (twoHeadDenominator_pos hz).ne'
  have hq' : q ^ 2 + 7 * q + 1 ≠ 0 := by positivity
  unfold mixedTangent mixedValue mixedDensity mixedDenominator twoHeadValue twoHeadDensity
  field_simp
  unfold twoHeadDenominator
  ring
theorem twoHead_cutoff_polynomial_pos {q : ℝ} (hlo : 213 / 1000 ≤ q)
    (hhi : q ≤ 2 / 9) :
    0 < 17211110 * q ^ 4 - 12094992 * q ^ 3 - 2436825 * q ^ 2 +
      4961734 * q - 863928 := by
  let t := q - 213 / 1000
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : t ≤ 1 / 100 := by dsimp [t]; linarith
  have hl : 0 < 73567959942667 / 25000000 - 274020989523 / 50000 * t := by
    linarith
  have heq : 17211110 * q ^ 4 - 12094992 * q ^ 3 - 2436825 * q ^ 2 +
      4961734 * q - 863928 =
        17211110 * t ^ 4 + 64221843 / 25 * t ^ 3 +
          t * (73567959942667 / 25000000 - 274020989523 / 50000 * t) +
          91032236382471 / 100000000000 := by
    dsimp [t]
    ring
  rw [heq]
  positivity
theorem mixedTangent_anchor_gt_twoHead {q : ℝ} (hlo : 213 / 1000 ≤ q)
    (hhi : q ≤ 2 / 9) :
    twoHeadValue ((q + 2) / 3) <
      mixedTangent (117 / 100) (twoHeadDensity ((q + 2) / 3)) := by
  have hq : 0 ≤ q := by linarith
  have hgap := mixedTangent_anchor_twoHead_gap hq
  have hp := twoHead_cutoff_polynomial_pos hlo hhi
  have hd : 0 < 19857084 * (q ^ 2 + 7 * q + 1) ^ 2 := by positivity
  have hpos := div_pos hp hd
  linarith
theorem twoHead_cutoff_density_bounds {q : ℝ} (hlo : 213 / 1000 ≤ q)
    (hhi : q ≤ 2 / 9) :
    9 / 80 < twoHeadDensity ((q + 2) / 3) ∧
      twoHeadDensity ((q + 2) / 3) < 1 / 8 := by
  have hz : (q + 2) / 3 ∈ Set.Icc (2 / 3 : ℝ) (4 / 5) := by
    constructor <;> linarith
  have hl := twoHeadDensity_strictAntiOn_full.antitoneOn hz
    (show (20 / 27 : ℝ) ∈ Set.Icc (2 / 3) (4 / 5) by norm_num)
    (by linarith : (q + 2) / 3 ≤ (20 / 27 : ℝ))
  have hu := twoHeadDensity_strictAntiOn_full.antitoneOn
    (show (2213 / 3000 : ℝ) ∈ Set.Icc (2 / 3) (4 / 5) by norm_num) hz
    (by linarith : (2213 / 3000 : ℝ) ≤ (q + 2) / 3)
  norm_num [twoHeadDensity, twoHeadDenominator] at hl hu
  unfold twoHeadDensity twoHeadDenominator
  constructor <;> linarith
theorem mixedCurve_gt_twoHeadCurve_of_cutoff {q : ℝ} (hlo : 213 / 1000 ≤ q)
    (hhi : q ≤ 2 / 9) :
    twoHeadCurve (twoHeadDensity ((q + 2) / 3)) <
      mixedCurve (twoHeadDensity ((q + 2) / 3)) := by
  have he := twoHead_cutoff_density_bounds hlo hhi
  have heC : epsilonC < twoHeadDensity ((q + 2) / 3) :=
    epsilonC_lt_nine_eightieths.trans he.1
  have he' : twoHeadDensity ((q + 2) / 3) ∈ Set.Icc epsilonStar epsilonD :=
    ⟨by linarith [epsilonStar_lt_tenth], he.2.le.trans eighth_lt_epsilonD.le⟩
  have hz : (q + 2) / 3 ∈ Set.Icc (2 / 3 : ℝ) zC := by
    constructor <;> linarith [zC_spec.1.1]
  have hi := twoHeadInverse_unique
    (show twoHeadDensity ((q + 2) / 3) ∈ Set.Icc epsilonC (1 / 4) from
      ⟨heC.le, by linarith [he.2]⟩) hz rfl
  have hcurve : twoHeadCurve (twoHeadDensity ((q + 2) / 3)) =
      twoHeadValue ((q + 2) / 3) := by
    simp only [twoHeadCurve, show twoHeadDensity ((q + 2) / 3) ≠ 0 by linarith [he.1],
      ite_false, not_le.mpr heC, ← hi]
  rw [hcurve]
  exact (mixedTangent_anchor_gt_twoHead hlo hhi).trans_le
    (mixedTangent_le_mixedCurve (by norm_num) he')
end Erdos1017.Benchmark
end
-- BenchmarkCrossingBounds
section
namespace Erdos1017.Benchmark
theorem mixedValue_strictAntiOn : StrictAntiOn mixedValue (Set.Icc sigmaD sigmaZero) := by
  have hc : ContinuousOn mixedValue (Set.Icc sigmaD sigmaZero) := by
    intro s hs
    exact (mixedValue_hasDerivAt (by linarith [sigmaD_spec.1.1, hs.1])).continuousAt.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
  intro s hs
  have hs0 : 0 < s := by linarith [sigmaD_spec.1.1, (interior_subset hs).1]
  rw [(mixedValue_hasDerivAt hs0).deriv]
  apply mul_neg_of_pos_of_neg (by positivity)
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs0) (by positivity)
  · exact pow_pos (mixedDenominator_pos hs0.le) 3
theorem twoHeadValue_strictAntiOn : StrictAntiOn twoHeadValue (Set.Icc (2 / 3) zC) := by
  have hc : ContinuousOn twoHeadValue (Set.Icc (2 / 3) zC) := by
    intro z hz
    exact (twoHeadValue_hasDerivAt hz.1).continuousAt.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
  intro z hz
  have hzlo := (interior_subset hz).1
  have hzhi : z ≤ 4 / 5 := (interior_subset hz).2.trans zC_spec.1.2
  have hz0 : 0 < z := by linarith
  have ht : 0 ≤ z - 2 / 3 := sub_nonneg.mpr hzlo
  have ht' : z - 2 / 3 ≤ 2 / 15 := by linarith
  have h2 : (z - 2 / 3) ^ 2 ≤ (2 / 15 : ℝ) ^ 2 := by gcongr
  have h3 : (z - 2 / 3) ^ 3 ≤ (2 / 15 : ℝ) ^ 3 := by gcongr
  have hp : 21 * z ^ 3 - 39 * z ^ 2 + 24 * z - 5 < 0 := by nlinarith
  rw [(twoHeadValue_hasDerivAt hzlo).deriv]
  apply mul_neg_of_pos_of_neg
  · apply div_pos (by linarith) (by positivity)
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz0 hp)
      (mul_pos (by norm_num) (pow_pos (twoHeadDenominator_pos hzlo) 3))
theorem mixedInverse_mem_Ioo_of_bracket {e l u : ℝ}
    (he : e ∈ Set.Icc epsilonStar epsilonD)
    (hl : l ∈ Set.Icc sigmaD sigmaZero) (hu : u ∈ Set.Icc sigmaD sigmaZero)
    (hlo : e < mixedDensity l) (hhi : mixedDensity u < e) :
    mixedInverse e ∈ Set.Ioo l u := by
  have hi := mixedInverse_spec he
  constructor
  · by_contra h
    have hm := mixedDensity_strictAntiOn.antitoneOn hi.1 hl (le_of_not_gt h)
    rw [hi.2] at hm
    linarith
  · by_contra h
    have hm := mixedDensity_strictAntiOn.antitoneOn hu hi.1 (le_of_not_gt h)
    rw [hi.2] at hm
    linarith
theorem twoHeadInverse_mem_Ioo_of_bracket {e l u : ℝ}
    (he : e ∈ Set.Icc epsilonC (1 / 4))
    (hl : l ∈ Set.Icc (2 / 3) zC) (hu : u ∈ Set.Icc (2 / 3) zC)
    (hlo : e < twoHeadDensity l) (hhi : twoHeadDensity u < e) :
    twoHeadInverse e ∈ Set.Ioo l u := by
  have hi := twoHeadInverse_spec he
  constructor
  · by_contra h
    have hm := twoHeadDensity_strictAntiOn.antitoneOn hi.1 hl (le_of_not_gt h)
    rw [hi.2] at hm
    linarith
  · by_contra h
    have hm := twoHeadDensity_strictAntiOn.antitoneOn hu hi.1 (le_of_not_gt h)
    rw [hi.2] at hm
    linarith
private theorem mixed_parameter_mem {s : ℝ} (hlo : 11 / 10 ≤ s) (hhi : s ≤ 5 / 4) :
    s ∈ Set.Icc sigmaD sigmaZero := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  refine ⟨sigmaD_spec.1.2.trans hlo, ?_⟩
  unfold sigmaZero
  nlinarith
private theorem twoHead_parameter_mem {z : ℝ} (hlo : 2 / 3 ≤ z) (hhi : z ≤ 3 / 4) :
    z ∈ Set.Icc (2 / 3) zC := ⟨hlo, hhi.trans zC_spec.1.1⟩
theorem crossing_box_stationary {e : ℝ}
    (he : e ∈ Set.Icc (23243416 / (2 * 10 ^ 8)) (23243417 / (2 * 10 ^ 8))) :
    e ∈ Set.Icc epsilonStar epsilonD ∧ e ∈ Set.Icc epsilonC (1 / 4) ∧
      mixedCurve e = mixedValue (mixedInverse e) ∧
      twoHeadCurve e = twoHeadValue (twoHeadInverse e) := by
  have hs : epsilonStar < e := by linarith [epsilonStar_lt_tenth, he.1]
  have hd : e < epsilonD := by linarith [eighth_lt_epsilonD, he.2]
  have hc : epsilonC < e := by linarith [epsilonC_lt_nine_eightieths, he.1]
  have hq : e < 1 / 4 := by linarith [he.2]
  refine ⟨⟨hs.le, hd.le⟩, ⟨hc.le, hq.le⟩, ?_, ?_⟩
  · simp only [mixedCurve, not_le.mpr hs, ite_false, hd.le, ite_true]
  · have he0 : e ≠ 0 := by linarith [he.1]
    simp only [twoHeadCurve, he0, ite_false, not_le.mpr hc]
theorem crossing_lower_inverse_brackets :
    mixedInverse (23243416 / (2 * 10 ^ 8)) ∈
        Set.Ioo (164937062659747 / 140737488355328) (1319496501277977 / 1125899906842624) ∧
      twoHeadInverse (23243416 / (2 * 10 ^ 8)) ∈
        Set.Ioo (830421315356311 / 1125899906842624) (1245631973034467 / 1688849860263936) := by
  have hs := crossing_box_stationary (e := 23243416 / (2 * 10 ^ 8)) (by norm_num)
  constructor
  · apply mixedInverse_mem_Ioo_of_bracket hs.1
      (mixed_parameter_mem (by norm_num) (by norm_num))
      (mixed_parameter_mem (by norm_num) (by norm_num))
    · norm_num [mixedDensity, mixedDenominator]
    · norm_num [mixedDensity, mixedDenominator]
  · apply twoHeadInverse_mem_Ioo_of_bracket hs.2.1
      (twoHead_parameter_mem (by norm_num) (by norm_num))
      (twoHead_parameter_mem (by norm_num) (by norm_num))
    · norm_num [twoHeadDensity, twoHeadDenominator]
    · norm_num [twoHeadDensity, twoHeadDenominator]
theorem crossing_upper_inverse_brackets :
    mixedInverse (23243417 / (2 * 10 ^ 8)) ∈
        Set.Ioo (1319496472920331 / 1125899906842624) (329874118230083 / 281474976710656) ∧
      twoHeadInverse (23243417 / (2 * 10 ^ 8)) ∈
        Set.Ioo (622815974973377 / 844424930131968) (830421299964503 / 1125899906842624) := by
  have hs := crossing_box_stationary (e := 23243417 / (2 * 10 ^ 8)) (by norm_num)
  constructor
  · apply mixedInverse_mem_Ioo_of_bracket hs.1
      (mixed_parameter_mem (by norm_num) (by norm_num))
      (mixed_parameter_mem (by norm_num) (by norm_num))
    · norm_num [mixedDensity, mixedDenominator]
    · norm_num [mixedDensity, mixedDenominator]
  · apply twoHeadInverse_mem_Ioo_of_bracket hs.2.1
      (twoHead_parameter_mem (by norm_num) (by norm_num))
      (twoHead_parameter_mem (by norm_num) (by norm_num))
    · norm_num [twoHeadDensity, twoHeadDenominator]
    · norm_num [twoHeadDensity, twoHeadDenominator]
theorem crossing_lower_sign :
    twoHeadCurve (23243416 / (2 * 10 ^ 8)) < mixedCurve (23243416 / (2 * 10 ^ 8)) := by
  have hs := crossing_box_stationary (e := 23243416 / (2 * 10 ^ 8)) (by norm_num)
  have hi := crossing_lower_inverse_brackets
  have hw := mixedValue_strictAntiOn (mixedInverse_spec hs.1).1
    (mixed_parameter_mem (by norm_num) (by norm_num)) hi.1.2
  have he := twoHeadValue_strictAntiOn
    (twoHead_parameter_mem (by norm_num) (by norm_num)) (twoHeadInverse_spec hs.2.1).1 hi.2.1
  have hgap : twoHeadValue (830421315356311 / 1125899906842624) <
      mixedValue (1319496501277977 / 1125899906842624) := by
    norm_num [mixedValue, mixedDenominator, twoHeadValue, twoHeadDensity, twoHeadDenominator]
  rw [hs.2.2.1, hs.2.2.2]
  exact he.trans (hgap.trans hw)
theorem crossing_upper_sign :
    mixedCurve (23243417 / (2 * 10 ^ 8)) < twoHeadCurve (23243417 / (2 * 10 ^ 8)) := by
  have hs := crossing_box_stationary (e := 23243417 / (2 * 10 ^ 8)) (by norm_num)
  have hi := crossing_upper_inverse_brackets
  have hw := mixedValue_strictAntiOn
    (mixed_parameter_mem (by norm_num) (by norm_num)) (mixedInverse_spec hs.1).1 hi.1.1
  have he := twoHeadValue_strictAntiOn (twoHeadInverse_spec hs.2.1).1
    (twoHead_parameter_mem (by norm_num) (by norm_num)) hi.2.2
  have hgap : mixedValue (1319496472920331 / 1125899906842624) <
      twoHeadValue (830421299964503 / 1125899906842624) := by
    norm_num [mixedValue, mixedDenominator, twoHeadValue, twoHeadDensity, twoHeadDenominator]
  rw [hs.2.2.1, hs.2.2.2]
  exact hw.trans (hgap.trans he)
theorem exists_crossing_in_exact_interval :
    ∃ e ∈ Set.Ioo (23243416 / (2 * 10 ^ 8)) (23243417 / (2 * 10 ^ 8)),
      twoHeadCurve e = mixedCurve e := by
  have hc : ContinuousOn (fun e => twoHeadCurve e - mixedCurve e)
      (Set.Icc (23243416 / (2 * 10 ^ 8)) (23243417 / (2 * 10 ^ 8))) :=
    (twoHeadCurve_continuousOn.sub mixedCurve_continuousOn).mono (by
      intro e he
      constructor <;> linarith [he.1, he.2])
  obtain ⟨e, he, hz⟩ := intermediate_value_Icc (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Icc
      (twoHeadCurve (23243416 / (2 * 10 ^ 8)) - mixedCurve (23243416 / (2 * 10 ^ 8)))
      (twoHeadCurve (23243417 / (2 * 10 ^ 8)) - mixedCurve (23243417 / (2 * 10 ^ 8))) from
        ⟨by linarith [crossing_lower_sign], by linarith [crossing_upper_sign]⟩)
  have heq : twoHeadCurve e = mixedCurve e := sub_eq_zero.mp hz
  refine ⟨e, ⟨?_, ?_⟩, heq⟩
  · exact lt_of_le_of_ne he.1 (by intro h; rw [← h] at heq; exact (ne_of_lt crossing_lower_sign) heq)
  · exact lt_of_le_of_ne he.2 (by intro h; rw [h] at heq; exact (ne_of_lt crossing_upper_sign) heq.symm)
theorem crossing_box_parameter_guards {e : ℝ}
    (he : e ∈ Set.Icc (23243416 / (2 * 10 ^ 8)) (23243417 / (2 * 10 ^ 8))) :
    mixedInverse e ∈ Set.Ioo (7 / 6) (589 / 500) ∧
      3 * twoHeadInverse e - 2 ∈ Set.Ioo (1 / 5) (213 / 1000) := by
  have hs := crossing_box_stationary he
  constructor
  · apply mixedInverse_mem_Ioo_of_bracket hs.1
      (mixed_parameter_mem (by norm_num) (by norm_num))
      (mixed_parameter_mem (by norm_num) (by norm_num))
    · have h : 23243417 / (2 * 10 ^ 8) < mixedDensity (7 / 6) := by
        norm_num [mixedDensity, mixedDenominator]
      exact he.2.trans_lt h
    · have h : mixedDensity (589 / 500) < 23243416 / (2 * 10 ^ 8) := by
        norm_num [mixedDensity, mixedDenominator]
      exact h.trans_le he.1
  · have hi : twoHeadInverse e ∈ Set.Ioo (11 / 15) (2213 / 3000) := by
      apply twoHeadInverse_mem_Ioo_of_bracket hs.2.1
        (twoHead_parameter_mem (by norm_num) (by norm_num))
        (twoHead_parameter_mem (by norm_num) (by norm_num))
      · have h : 23243417 / (2 * 10 ^ 8) < twoHeadDensity (11 / 15) := by
          norm_num [twoHeadDensity, twoHeadDenominator]
        exact he.2.trans_lt h
      · have h : twoHeadDensity (2213 / 3000) < 23243416 / (2 * 10 ^ 8) := by
          norm_num [twoHeadDensity, twoHeadDenominator]
        exact h.trans_le he.1
    constructor <;> linarith [hi.1, hi.2]
theorem crossing_box_slope_guards {e : ℝ}
    (he : e ∈ Set.Icc (23243416 / (2 * 10 ^ 8)) (23243417 / (2 * 10 ^ 8))) :
    363 / 589 < (mixedInverse e + 1) / (3 * mixedInverse e) ∧
      (mixedInverse e + 1) / (3 * mixedInverse e) <
        (4 - 3 * twoHeadInverse e) / (3 * twoHeadInverse e) ∧
      (4 - 3 * twoHeadInverse e) / (3 * twoHeadInverse e) < 9 / 11 := by
  have hi := crossing_box_parameter_guards he
  have hs0 : 0 < mixedInverse e := by linarith [hi.1.1]
  have hz0 : 0 < twoHeadInverse e := by linarith [hi.2.1]
  have hsep := stationary_slope_separation
    (s := mixedInverse e) (z := twoHeadInverse e)
    (by linarith [hi.1.1]) hz0 (by linarith [hi.2.2])
  refine ⟨?_, hsep.1.trans hsep.2, ?_⟩
  · apply (lt_div_iff₀ (by positivity : 0 < 3 * mixedInverse e)).mpr
    linarith [hi.1.2]
  · apply (div_lt_iff₀ (by positivity : 0 < 3 * twoHeadInverse e)).mpr
    linarith [hi.2.1]
theorem crossing_box_value_lower {e : ℝ}
    (he : e ∈ Set.Ioo (23243416 / (2 * 10 ^ 8)) (23243417 / (2 * 10 ^ 8))) :
    (138261458236451 : ℝ) / 1116960975000000 < mixedCurve e := by
  have hs := crossing_box_stationary ⟨he.1.le, he.2.le⟩
  have ht := mixedTangent_le_mixedCurve (a := 117 / 100) (by norm_num) hs.1
  have h : mixedTangent (117 / 100) (23243416 / (2 * 10 ^ 8)) <
      mixedTangent (117 / 100) e := by
    unfold mixedTangent
    norm_num
    linarith [he.1]
  rw [mixedTangent_anchor_lower] at h
  exact h.trans_le ht
theorem family_curves_eq_stationary_on_overlap {e : ℝ}
    (he : e ∈ Set.Icc epsilonC epsilonD) :
    twoHeadCurve e = twoHeadValue (twoHeadInverse e) ∧
      mixedCurve e = mixedValue (mixedInverse e) := by
  have hs : epsilonStar < e := by
    linarith [he.1, epsilonStar_lt_tenth, tenth_lt_epsilonC]
  have he0 : e ≠ 0 := by linarith [he.1, tenth_lt_epsilonC]
  constructor
  · by_cases heq : e = epsilonC
    · subst e
      simp only [twoHeadCurve, he0, ite_false, le_refl, ite_true]
      exact twoHead_branch_match.symm
    · have hlt : epsilonC < e := lt_of_le_of_ne he.1 (Ne.symm heq)
      simp only [twoHeadCurve, he0, ite_false, not_le.mpr hlt]
  · simp only [mixedCurve, not_le.mpr hs, ite_false, he.2, ite_true]
theorem family_difference_strictMonoOn :
    StrictMonoOn (fun e => twoHeadCurve e - mixedCurve e) (Set.Icc epsilonC epsilonD) := by
  intro e he f hf hef
  have h := stationary_family_difference_strictMonoOn he hf hef
  have heq := family_curves_eq_stationary_on_overlap he
  have hfq := family_curves_eq_stationary_on_overlap hf
  dsimp only at h ⊢
  rwa [heq.1, heq.2, hfq.1, hfq.2]
theorem exists_unique_crossing_on_overlap :
    ∃ e ∈ Set.Ioo (23243416 / (2 * 10 ^ 8)) (23243417 / (2 * 10 ^ 8)),
      twoHeadCurve e = mixedCurve e ∧
        ∀ f ∈ Set.Icc epsilonC epsilonD, twoHeadCurve f = mixedCurve f → f = e := by
  obtain ⟨e, he, heq⟩ := exists_crossing_in_exact_interval
  have hs := crossing_box_stationary ⟨he.1.le, he.2.le⟩
  refine ⟨e, he, heq, ?_⟩
  intro f hf hfq
  apply family_difference_strictMonoOn.injOn hf ⟨hs.2.1.1, hs.1.2⟩
  simp only [hfq, heq, sub_self]
theorem active_twoHead_parameter_lt_cutoff {e : ℝ}
    (he : e ∈ Set.Icc epsilonC (1 / 4)) (hactive : mixedCurve e ≤ twoHeadCurve e) :
    3 * twoHeadInverse e - 2 < 213 / 1000 := by
  have hl := crossing_box_stationary (e := 23243416 / (2 * 10 ^ 8)) (by norm_num)
  have hegt : 23243416 / (2 * 10 ^ 8) < e := by
    by_contra h
    have hele := le_of_not_gt h
    have hm := family_difference_strictMonoOn.monotoneOn
      (show e ∈ Set.Icc epsilonC epsilonD from ⟨he.1, hele.trans hl.1.2⟩)
      ⟨hl.2.1.1, hl.1.2⟩ hele
    linarith [crossing_lower_sign]
  have hi := twoHeadInverse_spec he
  have hparam : twoHeadInverse e < 2213 / 3000 := by
    by_contra h
    have hm := twoHeadDensity_strictAntiOn.antitoneOn
      (twoHead_parameter_mem (by norm_num) (by norm_num)) hi.1 (le_of_not_gt h)
    rw [hi.2] at hm
    have hd : twoHeadDensity (2213 / 3000) < 23243416 / (2 * 10 ^ 8) := by
      norm_num [twoHeadDensity, twoHeadDenominator]
    linarith
  linarith
theorem active_mixed_parameter_guards {e : ℝ}
    (he : e ∈ Set.Icc epsilonStar epsilonD) (hactive : twoHeadCurve e ≤ mixedCurve e) :
    7 / 6 < mixedInverse e ∧ 2 * e < 1163 / 5000 := by
  have hu := crossing_box_stationary (e := 23243417 / (2 * 10 ^ 8)) (by norm_num)
  have helt : e < 23243417 / (2 * 10 ^ 8) := by
    by_contra h
    have hele := le_of_not_gt h
    have hm := family_difference_strictMonoOn.monotoneOn
      ⟨hu.2.1.1, hu.1.2⟩
      (show e ∈ Set.Icc epsilonC epsilonD from ⟨hu.2.1.1.trans hele, he.2⟩) hele
    linarith [crossing_upper_sign]
  have hi := mixedInverse_spec he
  constructor
  · by_contra h
    have hm := mixedDensity_strictAntiOn.antitoneOn hi.1
      (mixed_parameter_mem (by norm_num) (by norm_num)) (le_of_not_gt h)
    rw [hi.2] at hm
    have hd : 23243417 / (2 * 10 ^ 8) < mixedDensity (7 / 6) := by
      norm_num [mixedDensity, mixedDenominator]
    linarith
  · linarith
end Erdos1017.Benchmark
end
-- BenchmarkPhiBounds
section
namespace Erdos1017.Benchmark
private theorem phi_lt_two_of_gap {e b L : ℝ} (he : 0 ≤ e) (hb : e < b) (hL : L < 1)
    (hgap : 0 < 4 * (2 * (b - L * e)) ^ 2 - 2 * e * (1 - L) ^ 2) :
    Real.sqrt (2 * e) * (1 - L) / (2 * (b - L * e)) < 2 := by
  have hden : 0 < 2 * (b - L * e) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL.le) he]
  apply (div_lt_iff₀ hden).mpr
  have hr := Real.sqrt_nonneg (2 * e)
  have hs := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he)
  have hn : 0 ≤ Real.sqrt (2 * e) * (1 - L) := mul_nonneg hr (sub_nonneg.mpr hL.le)
  apply (sq_lt_sq₀ hn (by positivity : 0 ≤ 2 * (2 * (b - L * e)))).mp
  rw [mul_pow, hs]
  nlinarith
theorem twoHead_phi_bounds {z : ℝ} (hz : z ∈ Set.Ioo (2 / 3 : ℝ) (4 / 5))
    (he : 0 ≤ twoHeadDensity z) :
    1 / 2 < (4 - 3 * z) / (3 * z) ∧ (4 - 3 * z) / (3 * z) < 1 ∧
      twoHeadDensity z < twoHeadValue z ∧
      Real.sqrt (2 * twoHeadDensity z) * (1 - (4 - 3 * z) / (3 * z)) /
        (2 * (twoHeadValue z - (4 - 3 * z) / (3 * z) * twoHeadDensity z)) < 2 := by
  have hz0 : 0 < z := by linarith [hz.1]
  have heta := twoHeadDenominator_pos hz.1.le
  have hLlo : 1 / 2 < (4 - 3 * z) / (3 * z) := by
    apply (lt_div_iff₀ (by positivity : 0 < 3 * z)).mpr
    linarith [hz.2]
  have hLhi : (4 - 3 * z) / (3 * z) < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 3 * z)).mpr
    linarith [hz.1]
  have hv : twoHeadDensity z < twoHeadValue z := by
    have hp : 0 < (3 * z - 2) ^ 2 * (1 - z) * (3 * z - 1) /
        (24 * twoHeadDenominator z ^ 2) := by
      have h1 : 0 < 3 * z - 2 := by linarith [hz.1]
      have h2 : 0 < 1 - z := by linarith [hz.2]
      have h3 : 0 < 3 * z - 1 := by linarith [hz.1]
      positivity
    unfold twoHeadValue
    linarith
  refine ⟨hLlo, hLhi, hv, phi_lt_two_of_gap he hv hLhi ?_⟩
  have hid :
      4 * (2 * (twoHeadValue z - (4 - 3 * z) / (3 * z) * twoHeadDensity z)) ^ 2 -
          2 * twoHeadDensity z * (1 - (4 - 3 * z) / (3 * z)) ^ 2 =
        (3 * z - 2) ^ 2 * (1 - z) * (5 * z - 3) / (18 * twoHeadDenominator z ^ 2) := by
    have hz' := hz0.ne'
    have heta' := heta.ne'
    unfold twoHeadValue twoHeadDensity
    field_simp
    unfold twoHeadDenominator
    ring
  rw [hid]
  have h1 : 0 < 3 * z - 2 := by linarith [hz.1]
  have h2 : 0 < 1 - z := by linarith [hz.2]
  have h3 : 0 < 5 * z - 3 := by linarith [hz.1]
  positivity
theorem mixed_phi_bounds {s : ℝ} (hs : sigmaD < s) (hshi : s ≤ sigmaZero)
    (he : 0 ≤ mixedDensity s) :
    1 / 2 < (s + 1) / (3 * s) ∧ (s + 1) / (3 * s) < 1 ∧
      mixedDensity s < mixedValue s ∧
      Real.sqrt (2 * mixedDensity s) * (1 - (s + 1) / (3 * s)) /
        (2 * (mixedValue s - (s + 1) / (3 * s) * mixedDensity s)) < 2 := by
  have hs1 : 1 < s := sigmaD_gt_one.trans hs
  have hs0 : 0 < s := by linarith
  have hs2 : s < 2 := hshi.trans_lt sigmaZero_bounds.2
  have hQ := mixedDenominator_pos hs0.le
  have hLlo : 1 / 2 < (s + 1) / (3 * s) := by
    apply (lt_div_iff₀ (by positivity : 0 < 3 * s)).mpr
    linarith
  have hLhi : (s + 1) / (3 * s) < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 3 * s)).mpr
    linarith
  have hpoly : 0 < mixedRootPolynomial s := by
    have hm := mixedRootPolynomial_strictMonoOn sigmaD_spec.1.1 hs1.le hs
    rwa [sigmaD_spec.2] at hm
  have hv : mixedDensity s < mixedValue s := by
    have hid : mixedValue s - mixedDensity s =
        s * mixedRootPolynomial s / (6 * mixedDenominator s ^ 2) := by
      unfold mixedValue mixedDensity mixedRootPolynomial
      ring
    rw [← sub_pos, hid]
    positivity
  refine ⟨hLlo, hLhi, hv, phi_lt_two_of_gap he hv hLhi ?_⟩
  have hid :
      4 * (2 * (mixedValue s - (s + 1) / (3 * s) * mixedDensity s)) ^ 2 -
          2 * mixedDensity s * (1 - (s + 1) / (3 * s)) ^ 2 =
        (s - 1) * (4 * s + 1) * (16 * s ^ 4 - 17 * s ^ 3 + 15 * s ^ 2 - 2 * s - 2) /
          (9 * s ^ 2 * mixedDenominator s ^ 2) := by
    have hs' := hs0.ne'
    have hQ' := hQ.ne'
    unfold mixedValue mixedDensity
    field_simp
    unfold mixedDenominator
    ring
  rw [hid]
  have hp : 0 < 16 * s ^ 4 - 17 * s ^ 3 + 15 * s ^ 2 - 2 * s - 2 := by
    have hid : 16 * s ^ 4 - 17 * s ^ 3 + 15 * s ^ 2 - 2 * s - 2 =
        16 * (s - 1) ^ 4 + 47 * (s - 1) ^ 3 + 60 * (s - 1) ^ 2 + 41 * (s - 1) + 10 := by ring
    rw [hid]
    have ht : 0 < s - 1 := sub_pos.mpr hs1
    positivity
  have ht : 0 < s - 1 := sub_pos.mpr hs1
  positivity
theorem split_phi_bounds {r : ℝ} (hr : r ∈ Set.Ioo (2 / 5 : ℝ) (9 / 20)) :
    1 / 2 < 1 / r - 5 / 3 ∧ 1 / r - 5 / 3 < 1 ∧
      r ^ 2 / 2 < splitPolynomial 2 r ∧
      r * (1 - (1 / r - 5 / 3)) /
        (2 * (splitPolynomial 2 r - (1 / r - 5 / 3) * (r ^ 2 / 2))) < 2 := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hLlo : 1 / 2 < 1 / r - 5 / 3 := by
    have h : 13 / 6 < 1 / r := (lt_div_iff₀ hr0).mpr (by linarith [hr.2])
    linarith
  have hLhi : 1 / r - 5 / 3 < 1 := by
    have h : 1 / r < 8 / 3 := (div_lt_iff₀ hr0).mpr (by linarith [hr.1])
    linarith
  have hv : r ^ 2 / 2 < splitPolynomial 2 r := by
    have hp := mul_pos (show 0 < 1 - 2 * r by linarith [hr.2])
      (show 0 < 4 * r - 1 by linarith [hr.1])
    norm_num [splitPolynomial]
    nlinarith
  refine ⟨hLlo, hLhi, hv, ?_⟩
  have hid : r * (1 - (1 / r - 5 / 3)) /
      (2 * (splitPolynomial 2 r - (1 / r - 5 / 3) * (r ^ 2 / 2))) =
        (8 * r - 3) / (3 * r - 1) := by
    have hr' := hr0.ne'
    have hd : 3 * r - 1 ≠ 0 := by linarith [hr.1]
    have hden : 2 * (splitPolynomial 2 r - (1 / r - 5 / 3) * (r ^ 2 / 2)) =
        (3 * r - 1) / 3 := by
      norm_num [splitPolynomial]
      field_simp
      ring
    rw [hden]
    field_simp
    ring
  rw [hid]
  apply (div_lt_iff₀ (by linarith [hr.1] : 0 < 3 * r - 1)).mpr
  linarith [hr.2]
end Erdos1017.Benchmark
end
-- BenchmarkHeadCountGuards
section
namespace Erdos1017.Benchmark
theorem mixedStationary_hasDerivAt {e : ℝ} (he : e ∈ Set.Ioo epsilonStar epsilonD) :
    HasDerivAt (fun x => mixedValue (mixedInverse x))
      ((mixedInverse e + 1) / (3 * mixedInverse e)) e := by
  have hi := mixedInverse_spec ⟨he.1.le, he.2.le⟩
  have hs0 : 0 < mixedInverse e := by linarith [sigmaD_spec.1.1, hi.1.1]
  have hd : -mixedInverse e *
      (2 + 24 * mixedInverse e + 93 * mixedInverse e ^ 2 + 120 * mixedInverse e ^ 3) /
      mixedDenominator (mixedInverse e) ^ 3 < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs0) (by positivity)
    · exact pow_pos (mixedDenominator_pos hs0.le) 3
  have hc : ContinuousAt mixedInverse e :=
    (mixedInverse_continuousOn e ⟨he.1.le, he.2.le⟩).continuousAt (Icc_mem_nhds he.1 he.2)
  have hinv := HasDerivAt.of_local_left_inverse hc (mixedDensity_hasDerivAt hs0.le) hd.ne
    (show ∀ᶠ x in nhds e, mixedDensity (mixedInverse x) = x from by
      filter_upwards [Ioo_mem_nhds he.1 he.2] with x hx
      exact (mixedInverse_spec ⟨hx.1.le, hx.2.le⟩).2)
  convert (mixedValue_hasDerivAt hs0).comp e hinv using 1
  · rfl
  · rw [mul_assoc, mul_inv_cancel₀ hd.ne, mul_one]
private theorem twoHeadDensity_derivative_neg {z : ℝ}
    (hz : z ∈ Set.Icc (2 / 3) zC) :
    z * (21 * z ^ 3 - 39 * z ^ 2 + 24 * z - 5) /
      (8 * twoHeadDenominator z ^ 3) < 0 := by
  have hzhi : z ≤ 4 / 5 := hz.2.trans zC_spec.1.2
  have hz0 : 0 < z := by linarith [hz.1]
  have ht : 0 ≤ z - 2 / 3 := sub_nonneg.mpr hz.1
  have ht' : z - 2 / 3 ≤ 2 / 15 := by linarith
  have h2 : (z - 2 / 3) ^ 2 ≤ (2 / 15 : ℝ) ^ 2 := by gcongr
  have h3 : (z - 2 / 3) ^ 3 ≤ (2 / 15 : ℝ) ^ 3 := by gcongr
  have hp : 21 * z ^ 3 - 39 * z ^ 2 + 24 * z - 5 < 0 := by nlinarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz0 hp)
    (mul_pos (by norm_num) (pow_pos (twoHeadDenominator_pos hz.1) 3))
theorem twoHeadStationary_hasDerivAt {e : ℝ} (he : e ∈ Set.Ioo epsilonC (1 / 4)) :
    HasDerivAt (fun x => twoHeadValue (twoHeadInverse x))
      ((4 - 3 * twoHeadInverse e) / (3 * twoHeadInverse e)) e := by
  have hi := twoHeadInverse_spec ⟨he.1.le, he.2.le⟩
  have hd := twoHeadDensity_derivative_neg hi.1
  have hc : ContinuousAt twoHeadInverse e :=
    (twoHeadInverse_continuousOn e ⟨he.1.le, he.2.le⟩).continuousAt (Icc_mem_nhds he.1 he.2)
  have hinv := HasDerivAt.of_local_left_inverse hc (twoHeadDensity_hasDerivAt hi.1.1) hd.ne
    (show ∀ᶠ x in nhds e, twoHeadDensity (twoHeadInverse x) = x from by
      filter_upwards [Ioo_mem_nhds he.1 he.2] with x hx
      exact (twoHeadInverse_spec ⟨hx.1.le, hx.2.le⟩).2)
  convert (twoHeadValue_hasDerivAt hi.1.1).comp e hinv using 1
  · rfl
  · rw [mul_assoc, mul_inv_cancel₀ hd.ne, mul_one]
theorem mixedCurve_hasDerivAt {e : ℝ} (he : e ∈ Set.Ioo epsilonStar epsilonD) :
    HasDerivAt mixedCurve ((mixedInverse e + 1) / (3 * mixedInverse e)) e := by
  apply (mixedStationary_hasDerivAt he).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds he.1 he.2] with x hx
  simp only [mixedCurve, not_le.mpr hx.1, ite_false, hx.2.le, ite_true]
theorem twoHeadCurve_hasDerivAt {e : ℝ} (he : e ∈ Set.Ioo epsilonC (1 / 4)) :
    HasDerivAt twoHeadCurve ((4 - 3 * twoHeadInverse e) / (3 * twoHeadInverse e)) e := by
  apply (twoHeadStationary_hasDerivAt he).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds he.1 he.2] with x hx
  have hx0 : x ≠ 0 := by linarith [hx.1, tenth_lt_epsilonC]
  simp only [twoHeadCurve, hx0, ite_false, not_le.mpr hx.1]
theorem mixedTangent_sigmaZero_sub_split {r : ℝ} :
    mixedTangent sigmaZero (r ^ 2 / 2) - splitPolynomial 2 r =
      (r - Real.sqrt (2 * epsilonStar)) ^ 2 / (2 * Real.sqrt (2 * epsilonStar)) := by
  have hr0 : 0 < Real.sqrt (2 * epsilonStar) := Real.sqrt_pos.mpr (by linarith [epsilonStar_pos])
  have hs0 : sigmaZero ≠ 0 := ne_of_gt (lt_trans (by norm_num) sigmaZero_bounds.1)
  have hslope := mixed_own_slope_sigmaZero
  have hsplit := split_own_slope_epsilonStar
  have hvalue := mixedValue_sigmaZero
  rw [splitValue_index_two (by
    rw [sqrt_two_epsilonStar]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
    have hn := Real.sqrt_nonneg (21 : ℝ)
    nlinarith) (by
    rw [sqrt_two_epsilonStar]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
    have hn := Real.sqrt_nonneg (21 : ℝ)
    nlinarith)] at hvalue
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * epsilonStar by linarith [epsilonStar_pos])
  unfold mixedTangent
  rw [mixedDensity_sigmaZero, hvalue, hslope, ← hsplit]
  unfold splitPolynomial
  norm_num only [Nat.cast_ofNat]
  field_simp
  nlinarith
theorem split_lt_mixedCurve {e : ℝ} (he : e ∈ Set.Ioc epsilonStar epsilonD)
    (hr : Real.sqrt (2 * e) ∈ Set.Icc (1 / 3) (1 / 2)) :
    splitValue (Real.sqrt (2 * e)) < mixedCurve e := by
  have he0 : 0 < e := epsilonStar_pos.trans he.1
  have hr0 : 0 < Real.sqrt (2 * epsilonStar) := Real.sqrt_pos.mpr (by linarith [epsilonStar_pos])
  have hne : Real.sqrt (2 * e) ≠ Real.sqrt (2 * epsilonStar) := by
    intro h
    have hsq := Real.sq_sqrt (show 0 ≤ 2 * e by positivity)
    have hsq' := Real.sq_sqrt (show 0 ≤ 2 * epsilonStar by linarith [epsilonStar_pos])
    rw [h] at hsq
    linarith [he.1]
  have hg := mixedTangent_sigmaZero_sub_split (r := Real.sqrt (2 * e))
  rw [Real.sq_sqrt (show 0 ≤ 2 * e by positivity)] at hg
  rw [show 2 * e / 2 = e by ring] at hg
  have hp : 0 < (Real.sqrt (2 * e) - Real.sqrt (2 * epsilonStar)) ^ 2 /
      (2 * Real.sqrt (2 * epsilonStar)) := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
  have ht := mixedTangent_le_mixedCurve (a := sigmaZero)
    (lt_trans (by norm_num) sigmaZero_bounds.1) ⟨he.1.le, he.2⟩
  have hcell := splitValue_on_cell 1 (r := Real.sqrt (2 * e)) (by
    norm_num only [Nat.cast_one]
    exact hr)
  norm_num only [Nat.cast_one, Nat.reduceAdd] at hcell
  rw [hcell]
  linarith
private theorem half_sub_hasDerivAt {f : ℝ → ℝ} {a d : ℝ}
    (h : HasDerivAt f a (1 / 2 - d)) :
    HasDerivAt (fun x : ℝ => f (1 / 2 - x)) (-a) d := by
  convert h.comp d ((hasDerivAt_const d (1 / 2 : ℝ)).sub (hasDerivAt_id d)) using 1
  · rfl
  · ring
private theorem benchmark_eq_max {d : ℝ} (hd : d ∈ Set.Ioo (1 / 4) (1 / 2)) :
    benchmark d = max (mixedCurve (1 / 2 - d)) (twoHeadCurve (1 / 2 - d)) := by
  simp only [benchmark, not_le.mpr hd.1, ite_false, hd.2, ite_true]
private theorem family_density_continuousAt {d : ℝ} (hd : d ∈ Set.Ioo (1 / 4) (1 / 2)) :
    ContinuousAt (fun x : ℝ => mixedCurve (1 / 2 - x)) d ∧
      ContinuousAt (fun x : ℝ => twoHeadCurve (1 / 2 - x)) d := by
  have he : 1 / 2 - d ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
    constructor <;> linarith [hd.1, hd.2]
  have hm := (mixedCurve_continuousOn (1 / 2 - d) ⟨he.1.le, he.2.le⟩).continuousAt
    (Icc_mem_nhds he.1 he.2)
  have ht := (twoHeadCurve_continuousOn (1 / 2 - d) ⟨he.1.le, he.2.le⟩).continuousAt
    (Icc_mem_nhds he.1 he.2)
  exact ⟨hm.comp (by fun_prop), ht.comp (by fun_prop)⟩
private theorem benchmark_twoHead_hasDerivAt {d : ℝ}
    (hd : d ∈ Set.Ioo (1 / 4) (1 / 2)) (he : epsilonC < 1 / 2 - d)
    (hactive : mixedCurve (1 / 2 - d) < twoHeadCurve (1 / 2 - d)) :
    HasDerivAt benchmark
      (-((4 - 3 * twoHeadInverse (1 / 2 - d)) / (3 * twoHeadInverse (1 / 2 - d)))) d := by
  have hc := family_density_continuousAt hd
  have hnear := hc.1.eventually_lt hc.2 hactive
  have hder := half_sub_hasDerivAt
    (twoHeadCurve_hasDerivAt (e := 1 / 2 - d) ⟨he, by linarith [hd.1]⟩)
  apply hder.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hd.1 hd.2, hnear] with x hx hact
  rw [benchmark_eq_max hx, max_eq_right hact.le]
private theorem benchmark_mixed_hasDerivAt_of_strict {d : ℝ}
    (hd : d ∈ Set.Ioo (1 / 4) (1 / 2))
    (he : 1 / 2 - d ∈ Set.Ioo epsilonStar epsilonD)
    (hactive : twoHeadCurve (1 / 2 - d) < mixedCurve (1 / 2 - d)) :
    HasDerivAt benchmark
      (-((mixedInverse (1 / 2 - d) + 1) / (3 * mixedInverse (1 / 2 - d)))) d := by
  have hc := family_density_continuousAt hd
  have hnear := hc.2.eventually_lt hc.1 hactive
  have hder := half_sub_hasDerivAt (mixedCurve_hasDerivAt he)
  apply hder.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hd.1 hd.2, hnear] with x hx hact
  rw [benchmark_eq_max hx, max_eq_left hact.le]
private theorem benchmark_mixed_hasDerivWithinAt_of_overlap {d : ℝ}
    (hd : d ∈ Set.Ioo (1 / 4) (1 / 2))
    (he : 1 / 2 - d ∈ Set.Ioo epsilonC epsilonD)
    (hactive : twoHeadCurve (1 / 2 - d) ≤ mixedCurve (1 / 2 - d)) :
    HasDerivWithinAt benchmark
      (-((mixedInverse (1 / 2 - d) + 1) / (3 * mixedInverse (1 / 2 - d)))) (Set.Ici d) d := by
  have hstar : epsilonStar < 1 / 2 - d := by
    linarith [he.1, epsilonStar_lt_tenth, tenth_lt_epsilonC]
  have hder := (half_sub_hasDerivAt (mixedCurve_hasDerivAt ⟨hstar, he.2⟩)).hasDerivWithinAt
    (s := Set.Ici d)
  have hnear : ∀ᶠ x in nhds d, 1 / 2 - x ∈ Set.Ioo epsilonC epsilonD :=
    (show ContinuousAt (fun x : ℝ => 1 / 2 - x) d by fun_prop).eventually
      (isOpen_Ioo.mem_nhds he)
  have hdom : ∀ᶠ x in nhds d, x ∈ Set.Ioo (1 / 4) (1 / 2) := Ioo_mem_nhds hd.1 hd.2
  apply hder.congr_of_eventuallyEq _ (by rw [benchmark_eq_max hd, max_eq_left hactive])
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
    hdom.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hxd hright
  have hdle : d ≤ x := hright
  have hm := family_difference_strictMonoOn.monotoneOn
    ⟨hx.1.le, hx.2.le⟩ ⟨he.1.le, he.2.le⟩ (by linarith)
  have hact : twoHeadCurve (1 / 2 - x) ≤ mixedCurve (1 / 2 - x) := by
    linarith
  rw [benchmark_eq_max hxd, max_eq_left hact]
theorem benchmark_head_count_guards {d : ℝ} (hd : d ∈ Set.Ioo (3 / 8 : ℝ) (21 / 50)) :
    ∃ L : ℝ, HasDerivWithinAt benchmark (-L) (Set.Ici d) d ∧
      1 / 2 < L ∧ L < 1 ∧ benchmark d > 1 / 2 - d ∧
      Real.sqrt (1 - 2 * d) * (1 - L) /
        (2 * (benchmark d - L * (1 / 2 - d))) < 2 := by
  have hdom : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) := by
    constructor <;> linarith [hd.1, hd.2]
  have he : 1 / 2 - d ∈ Set.Ioo (2 / 25 : ℝ) (1 / 8) := by
    constructor <;> linarith [hd.1, hd.2]
  have hr0 := Real.sqrt_nonneg (1 - 2 * d)
  have hrsq := Real.sq_sqrt (show 0 ≤ 1 - 2 * d by linarith [hd.2])
  have hr : Real.sqrt (1 - 2 * d) ∈ Set.Ioo (2 / 5 : ℝ) (1 / 2) := by
    constructor <;> nlinarith [hd.1, hd.2]
  have heD : 1 / 2 - d < epsilonD := he.2.trans eighth_lt_epsilonD
  have hsqrt : Real.sqrt (2 * (1 / 2 - d)) = Real.sqrt (1 - 2 * d) := by
    congr 1
    ring
  by_cases heS : 1 / 2 - d ≤ epsilonStar
  · have heC : 1 / 2 - d ≤ epsilonC :=
      heS.trans (epsilonStar_lt_tenth.trans tenth_lt_epsilonC).le
    have hphi := split_phi_bounds (r := Real.sqrt (1 - 2 * d))
      (show Real.sqrt (1 - 2 * d) ∈ Set.Ioo (2 / 5 : ℝ) (9 / 20) from by
        refine ⟨hr.1, ?_⟩
        have hstar : epsilonStar < 81 / 800 := by
          have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
          have hn := Real.sqrt_nonneg (21 : ℝ)
          unfold epsilonStar
          nlinarith
        nlinarith)
    have hcell : Real.sqrt (1 - 2 * d) ∈
        Set.Ioo (1 / (((1 : ℕ) : ℝ) + 2)) (1 / (((1 : ℕ) : ℝ) + 1)) := by
      norm_num only [Nat.cast_one]
      constructor <;> linarith [hr.1, hr.2]
    have hval : benchmark d = splitPolynomial 2 (Real.sqrt (1 - 2 * d)) := by
      rw [benchmark_eq_max hdom]
      have he0 : 1 / 2 - d ≠ 0 := by linarith [he.1]
      simp only [mixedCurve, heS, ite_true, twoHeadCurve, he0, ite_false, heC, max_self]
      rw [hsqrt]
      exact splitValue_on_cell 1 ⟨hcell.1.le, hcell.2.le⟩
    have hder : HasDerivAt (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x)))
        (-(1 / Real.sqrt (1 - 2 * d) - 5 / 3)) d := by
      convert splitValue_density_hasDerivAt 1 hcell using 1
      norm_num only [Nat.cast_ofNat]
      ring
    have hnear : ∀ᶠ x in nhds d, x ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) :=
      Ioo_mem_nhds hdom.1 hdom.2
    have heq : benchmark =ᶠ[nhdsWithin d (Set.Ici d)]
        (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x))) := by
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hright
      have hdle : d ≤ x := hright
      have hxS : 1 / 2 - x ≤ epsilonStar := by linarith
      have hxC : 1 / 2 - x ≤ epsilonC := by linarith
      have hx0 : 1 / 2 - x ≠ 0 := by linarith [hx.2]
      rw [benchmark_eq_max hx]
      simp only [mixedCurve, hxS, ite_true, twoHeadCurve, hx0, ite_false, hxC, max_self]
      congr 2
      ring
    refine ⟨1 / Real.sqrt (1 - 2 * d) - 5 / 3,
      hder.hasDerivWithinAt.congr_of_eventuallyEq heq (by
        rw [hval]
        exact (splitValue_on_cell 1 ⟨hcell.1.le, hcell.2.le⟩).symm),
      hphi.1, hphi.2.1, ?_, ?_⟩
    · rw [hval]
      nlinarith [hphi.2.2.1]
    · rw [hval, show 1 / 2 - d = Real.sqrt (1 - 2 * d) ^ 2 / 2 by nlinarith]
      exact hphi.2.2.2
  · have heS' : epsilonStar < 1 / 2 - d := lt_of_not_ge heS
    have hsplit : splitValue (Real.sqrt (2 * (1 / 2 - d))) < mixedCurve (1 / 2 - d) :=
      split_lt_mixedCurve ⟨heS', heD.le⟩ (by rw [hsqrt]; constructor <;> linarith [hr.1, hr.2])
    by_cases hactive : twoHeadCurve (1 / 2 - d) ≤ mixedCurve (1 / 2 - d)
    · have hi := mixedInverse_spec ⟨heS'.le, heD.le⟩
      have hs : sigmaD < mixedInverse (1 / 2 - d) := by
        by_contra h
        have hseq : mixedInverse (1 / 2 - d) = sigmaD := le_antisymm (le_of_not_gt h) hi.1.1
        have heq := hi.2
        rw [hseq] at heq
        change epsilonD = 1 / 2 - d at heq
        linarith
      have hval : benchmark d = mixedValue (mixedInverse (1 / 2 - d)) := by
        rw [benchmark_eq_max hdom, max_eq_left hactive]
        simp only [mixedCurve, not_le.mpr heS', ite_false, heD.le, ite_true]
      have hphi := mixed_phi_bounds hs hi.1.2 (by rw [hi.2]; linarith [he.1])
      have hder : HasDerivWithinAt benchmark
          (-((mixedInverse (1 / 2 - d) + 1) / (3 * mixedInverse (1 / 2 - d)))) (Set.Ici d) d := by
        by_cases heC : 1 / 2 - d ≤ epsilonC
        · have hE : twoHeadCurve (1 / 2 - d) = splitValue (Real.sqrt (2 * (1 / 2 - d))) := by
            have he0 : 1 / 2 - d ≠ 0 := by linarith [he.1]
            simp only [twoHeadCurve, he0, ite_false, heC, ite_true]
          exact (benchmark_mixed_hasDerivAt_of_strict hdom ⟨heS', heD⟩
            (by rw [hE]; exact hsplit)).hasDerivWithinAt
        · exact benchmark_mixed_hasDerivWithinAt_of_overlap hdom
            ⟨lt_of_not_ge heC, heD⟩ hactive
      refine ⟨(mixedInverse (1 / 2 - d) + 1) / (3 * mixedInverse (1 / 2 - d)),
        hder, hphi.1, hphi.2.1, ?_, ?_⟩
      · have hv := hphi.2.2.1
        rw [hi.2] at hv
        rw [hval]
        exact hv
      · have hp := hphi.2.2.2
        rw [hi.2, hsqrt] at hp
        rw [hval]
        exact hp
    · have hactive' := lt_of_not_ge hactive
      have heC : epsilonC < 1 / 2 - d := by
        by_contra h
        have heC := le_of_not_gt h
        have hE : twoHeadCurve (1 / 2 - d) = splitValue (Real.sqrt (2 * (1 / 2 - d))) := by
          have he0 : 1 / 2 - d ≠ 0 := by linarith [he.1]
          simp only [twoHeadCurve, he0, ite_false, heC, ite_true]
        rw [hE] at hactive'
        linarith
      have hi := twoHeadInverse_spec ⟨heC.le, by linarith [he.2]⟩
      have hz : twoHeadInverse (1 / 2 - d) ∈ Set.Ioo (2 / 3 : ℝ) (4 / 5) := by
        refine ⟨?_, hi.1.2.trans_lt zC_lt_four_fifths⟩
        by_contra h
        have hzeq : twoHeadInverse (1 / 2 - d) = 2 / 3 := le_antisymm (le_of_not_gt h) hi.1.1
        have heq := hi.2
        rw [hzeq, twoHeadDensity_two_thirds] at heq
        linarith [he.2]
      have hphi := twoHead_phi_bounds hz (by rw [hi.2]; linarith [he.1])
      have hval : benchmark d = twoHeadValue (twoHeadInverse (1 / 2 - d)) := by
        rw [benchmark_eq_max hdom, max_eq_right hactive'.le]
        have he0 : 1 / 2 - d ≠ 0 := by linarith [he.1]
        simp only [twoHeadCurve, he0, ite_false, not_le.mpr heC]
      refine ⟨(4 - 3 * twoHeadInverse (1 / 2 - d)) / (3 * twoHeadInverse (1 / 2 - d)),
        (benchmark_twoHead_hasDerivAt hdom heC hactive').hasDerivWithinAt,
        hphi.1, hphi.2.1, ?_, ?_⟩
      · have hv := hphi.2.2.1
        rw [hi.2] at hv
        rw [hval]
        exact hv
      · have hp := hphi.2.2.2
        rw [hi.2, hsqrt] at hp
        rw [hval]
        exact hp
end Erdos1017.Benchmark
end
-- BenchmarkHeadRatio
section
namespace Erdos1017.Benchmark
theorem headRatio_antitone {r e b L ell : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (hb : e < b) (hL : L ≤ ell) (hell : ell < 1) :
    r * (1 - ell) / (2 * (b - ell * e)) ≤
      r * (1 - L) / (2 * (b - L * e)) := by
  have hL1 : L < 1 := hL.trans_lt hell
  have hden : 0 < 2 * (b - ell * e) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hell.le) he]
  have hdenL : 0 < 2 * (b - L * e) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL1.le) he]
  apply (div_le_div_iff₀ hden hdenL).mpr
  have hid : r * (1 - L) * (2 * (b - ell * e)) -
      r * (1 - ell) * (2 * (b - L * e)) = 2 * r * (ell - L) * (b - e) := by ring
  have hnonneg : 0 ≤ r * (1 - L) * (2 * (b - ell * e)) -
      r * (1 - ell) * (2 * (b - L * e)) := by
    rw [hid]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) (sub_nonneg.mpr hL))
      (sub_nonneg.mpr hb.le)
  linarith
theorem headRatio_le_of_slope {r e b L ell C : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (hb : e < b) (hL : L ≤ ell) (hell : ell < 1)
    (hbound : r * (1 - L) / (2 * (b - L * e)) ≤ C) :
    r * (1 - ell) / (2 * (b - ell * e)) ≤ C :=
  (headRatio_antitone hr he hb hL hell).trans hbound
end Erdos1017.Benchmark
end
-- BenchmarkDenseHeadCountGuards
section
namespace Erdos1017.Benchmark
theorem two_twenty_fifths_lt_epsilonStar : (2 / 25 : ℝ) < epsilonStar := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  unfold epsilonStar
  nlinarith
theorem benchmark_eq_split_of_dense {d : ℝ} (hd : d ∈ Set.Icc (21 / 50 : ℝ) (1 / 2)) :
    benchmark d = splitValue (Real.sqrt (1 - 2 * d)) := by
  by_cases heq : d = 1 / 2
  · subst d
    norm_num [splitValue]
  have hhalf : d < 1 / 2 := lt_of_le_of_ne hd.2 heq
  have hquarter : 1 / 4 < d := by linarith [hd.1]
  have heS : 1 / 2 - d ≤ epsilonStar := by linarith [hd.1, two_twenty_fifths_lt_epsilonStar]
  have heC : 1 / 2 - d ≤ epsilonC := by linarith [hd.1, tenth_lt_epsilonC]
  have he0 : 1 / 2 - d ≠ 0 := by linarith
  simp only [benchmark, not_le.mpr hquarter, ite_false, hhalf, ite_true,
    mixedCurve, heS, twoHeadCurve, he0, heC, max_self]
  congr 2
  ring
theorem splitValue_density_hasDerivWithinAt_right_cell (n : ℕ) {d : ℝ}
    (hcell : Real.sqrt (1 - 2 * d) ∈
      Set.Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    HasDerivWithinAt (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x)))
      (2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) /
        (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) -
          2 / (((n + 1 : ℕ) : ℝ) * Real.sqrt (1 - 2 * d))) (Set.Ici d) d := by
  have hr : 0 < Real.sqrt (1 - 2 * d) := lt_trans (by positivity) hcell.1
  have hd : d < 1 / 2 := by
    have := Real.sqrt_pos.mp hr
    linarith
  have hder := (splitPolynomial_density_hasDerivAt (n + 1) (by omega) hd).hasDerivWithinAt
    (s := Set.Ici d)
  have hc : ContinuousAt (fun x : ℝ => Real.sqrt (1 - 2 * x)) d := by fun_prop
  have hnear : ∀ᶠ x in nhds d, 1 / ((n : ℝ) + 2) < Real.sqrt (1 - 2 * x) :=
    hc.eventually_const_lt hcell.1
  apply hder.congr_of_eventuallyEq _ (splitValue_on_cell n ⟨hcell.1.le, hcell.2⟩)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hright
  have hdle : d ≤ x := hright
  have hhi : Real.sqrt (1 - 2 * x) ≤ Real.sqrt (1 - 2 * d) :=
    Real.sqrt_le_sqrt (by linarith)
  exact splitValue_on_cell n ⟨hx.le, hhi.trans hcell.2⟩
theorem split_two_dense_phi_bounds {r : ℝ} (hr : r ∈ Set.Ioc (1 / 3 : ℝ) (2 / 5)) :
    5 / 6 ≤ 1 / r - 5 / 3 ∧ r ^ 2 / 2 < splitPolynomial 2 r ∧
      (1 / r - 5 / 3 < 1 →
        r * (1 - (1 / r - 5 / 3)) /
          (2 * (splitPolynomial 2 r - (1 / r - 5 / 3) * (r ^ 2 / 2))) ≤ 1) := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hL : 5 / 6 ≤ 1 / r - 5 / 3 := by
    have h : 5 / 2 ≤ 1 / r := (le_div_iff₀ hr0).mpr (by linarith [hr.2])
    linarith
  have hv : r ^ 2 / 2 < splitPolynomial 2 r := by
    have hp := mul_pos (show 0 < 1 - 2 * r by linarith [hr.2])
      (show 0 < 4 * r - 1 by linarith [hr.1])
    norm_num [splitPolynomial]
    nlinarith
  refine ⟨hL, hv, ?_⟩
  intro hLhi
  have hr' := hr0.ne'
  have hd : 3 * r - 1 ≠ 0 := by linarith [hr.1]
  have hden : 2 * (splitPolynomial 2 r - (1 / r - 5 / 3) * (r ^ 2 / 2)) =
      (3 * r - 1) / 3 := by
    norm_num [splitPolynomial]
    field_simp
    ring
  have hid : r * (1 - (1 / r - 5 / 3)) /
      (2 * (splitPolynomial 2 r - (1 / r - 5 / 3) * (r ^ 2 / 2))) =
        (8 * r - 3) / (3 * r - 1) := by
    rw [hden]
    field_simp
    ring
  rw [hid]
  apply (div_le_iff₀ (by linarith [hr.1] : 0 < 3 * r - 1)).mpr
  linarith [hr.2]
theorem split_three_dense_phi_bounds {r : ℝ} (hr : r ∈ Set.Icc (4 / 13 : ℝ) (1 / 3)) :
    5 / 6 ≤ 2 / (3 * r) - 7 / 6 ∧ r ^ 2 / 2 < splitPolynomial 3 r ∧
      r * (1 - (2 / (3 * r) - 7 / 6)) /
        (2 * (splitPolynomial 3 r - (2 / (3 * r) - 7 / 6) * (r ^ 2 / 2))) ≤ 1 := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hL : 5 / 6 ≤ 2 / (3 * r) - 7 / 6 := by
    have h : 2 ≤ 2 / (3 * r) := (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
      (by linarith [hr.2])
    linarith
  have hv : r ^ 2 / 2 < splitPolynomial 3 r := by
    have hp := mul_nonneg (show 0 ≤ 1 / 3 - r by linarith [hr.2]) hr0.le
    norm_num [splitPolynomial]
    nlinarith [hr.1]
  have hr' := hr0.ne'
  have hd : 4 * r - 1 ≠ 0 := by linarith [hr.1]
  have hden : 2 * (splitPolynomial 3 r - (2 / (3 * r) - 7 / 6) * (r ^ 2 / 2)) =
      (4 * r - 1) / 6 := by
    norm_num [splitPolynomial]
    field_simp
    ring
  have hid : r * (1 - (2 / (3 * r) - 7 / 6)) /
      (2 * (splitPolynomial 3 r - (2 / (3 * r) - 7 / 6) * (r ^ 2 / 2))) =
        (13 * r - 4) / (4 * r - 1) := by
    rw [hden]
    field_simp
    ring
  refine ⟨hL, hv, ?_⟩
  rw [hid]
  apply (div_le_iff₀ (by linarith [hr.1] : 0 < 4 * r - 1)).mpr
  linarith [hr.2]
theorem benchmark_dense_head_count_guards {d : ℝ}
    (hd : d ∈ Set.Icc (21 / 50 : ℝ) (153 / 338)) :
    ∃ L : ℝ, HasDerivWithinAt benchmark (-L) (Set.Ici d) d ∧
      5 / 6 ≤ L ∧ benchmark d > 1 / 2 - d ∧
      (L < 1 → Real.sqrt (1 - 2 * d) * (1 - L) /
        (2 * (benchmark d - L * (1 / 2 - d))) ≤ 1) := by
  have hdhalf : d < 1 / 2 := by linarith [hd.2]
  have hr0 := Real.sqrt_nonneg (1 - 2 * d)
  have hrsq := Real.sq_sqrt (show 0 ≤ 1 - 2 * d by linarith)
  have hr : Real.sqrt (1 - 2 * d) ∈ Set.Icc (4 / 13 : ℝ) (2 / 5) := by
    constructor <;> nlinarith [hd.1, hd.2]
  have hsplit := benchmark_eq_split_of_dense ⟨hd.1, hdhalf.le⟩
  have hnear : ∀ᶠ x in nhds d, x < 1 / 2 := Iio_mem_nhds hdhalf
  have heq : benchmark =ᶠ[nhdsWithin d (Set.Ici d)]
      (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x))) := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hright
    have hdx : d ≤ x := hright
    exact benchmark_eq_split_of_dense ⟨hd.1.trans hdx, hx.le⟩
  by_cases hcut : 1 / 3 < Real.sqrt (1 - 2 * d)
  · have hcell : Real.sqrt (1 - 2 * d) ∈
        Set.Ioo (1 / (((1 : ℕ) : ℝ) + 2)) (1 / (((1 : ℕ) : ℝ) + 1)) := by
      norm_num only [Nat.cast_one]
      constructor <;> linarith [hr.2]
    have hder : HasDerivAt (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x)))
        (-(1 / Real.sqrt (1 - 2 * d) - 5 / 3)) d := by
      convert splitValue_density_hasDerivAt 1 hcell using 1
      norm_num only [Nat.cast_ofNat]
      ring
    have hval : benchmark d = splitPolynomial 2 (Real.sqrt (1 - 2 * d)) := by
      rw [hsplit]
      exact splitValue_on_cell 1 ⟨hcell.1.le, hcell.2.le⟩
    have hphi := split_two_dense_phi_bounds ⟨hcut, hr.2⟩
    refine ⟨1 / Real.sqrt (1 - 2 * d) - 5 / 3,
      hder.hasDerivWithinAt.congr_of_eventuallyEq heq hsplit, hphi.1, ?_, ?_⟩
    · rw [hval]
      nlinarith [hphi.2.1]
    · intro hL
      rw [hval, show 1 / 2 - d = Real.sqrt (1 - 2 * d) ^ 2 / 2 by nlinarith]
      exact hphi.2.2 hL
  · have hrhi : Real.sqrt (1 - 2 * d) ≤ 1 / 3 := le_of_not_gt hcut
    have hcell : Real.sqrt (1 - 2 * d) ∈
        Set.Ioc (1 / (((2 : ℕ) : ℝ) + 2)) (1 / (((2 : ℕ) : ℝ) + 1)) := by
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith [hr.1]
    have hder : HasDerivWithinAt (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x)))
        (-(2 / (3 * Real.sqrt (1 - 2 * d)) - 7 / 6)) (Set.Ici d) d := by
      convert splitValue_density_hasDerivWithinAt_right_cell 2 hcell using 1
      norm_num only [Nat.cast_ofNat]
      ring
    have hval : benchmark d = splitPolynomial 3 (Real.sqrt (1 - 2 * d)) := by
      rw [hsplit]
      exact splitValue_on_cell 2 ⟨hcell.1.le, hcell.2⟩
    have hphi := split_three_dense_phi_bounds ⟨hr.1, hrhi⟩
    refine ⟨2 / (3 * Real.sqrt (1 - 2 * d)) - 7 / 6,
      hder.congr_of_eventuallyEq heq hsplit, hphi.1, ?_, ?_⟩
    · rw [hval]
      nlinarith [hphi.2.1]
    · intro hL
      rw [hval, show 1 / 2 - d = Real.sqrt (1 - 2 * d) ^ 2 / 2 by nlinarith]
      exact hphi.2.2
theorem benchmark_dense_head_count_own_multiplier_guards {d : ℝ}
    (hd : d ∈ Set.Icc (21 / 50 : ℝ) (153 / 338)) :
    ∃ L : ℝ, HasDerivWithinAt benchmark (-L) (Set.Ici d) d ∧
      5 / 6 ≤ L ∧ benchmark d > 1 / 2 - d ∧
      ∀ ell : ℝ, L ≤ ell → ell < 1 →
        Real.sqrt (1 - 2 * d) * (1 - ell) /
          (2 * (benchmark d - ell * (1 / 2 - d))) ≤ 1 := by
  obtain ⟨L, hder, hL, hb, hphi⟩ := benchmark_dense_head_count_guards hd
  refine ⟨L, hder, hL, hb, ?_⟩
  intro ell hle hell
  exact headRatio_le_of_slope (Real.sqrt_nonneg _)
    (by linarith [hd.2] : 0 ≤ 1 / 2 - d) hb hle hell (hphi (hle.trans_lt hell))
end Erdos1017.Benchmark
end
-- LowerE2ScalarCertificates
section
noncomputable section
open scoped BigOperators unitInterval
namespace Erdos1017.LowerE2Scalar
def denominator (q : ℝ) : ℝ := 1 + 7 * q + q ^ 2
def pairNumerator (q : ℝ) : ℝ := 4 - 16 * q - 39 * q ^ 2 + 56 * q ^ 3 - 5 * q ^ 4
def multiplier (q : ℝ) : ℝ := (2 - q) / (2 + q)
def gapFloor (q : ℝ) : ℝ := q * (1 + 2 * q) / (2 * denominator q)
def missingMass (q : ℝ) : ℝ :=
  (q + 2) ^ 2 * (1 + 4 * q + 13 * q ^ 2) / (8 * denominator q ^ 2)
def pairFloor (q : ℝ) : ℝ := pairNumerator q / (16 * denominator q ^ 2)
def lowMissingPolynomial (q : ℝ) : ℝ :=
  12 - 120 * q - 333 * q ^ 2 + 168 * q ^ 3 - 51 * q ^ 4
def lowJoinedPolynomial (q : ℝ) : ℝ :=
  24 - 236 * q - 702 * q ^ 2 + 279 * q ^ 3 - 40 * q ^ 4
def middleMissingPolynomial (q : ℝ) : ℝ :=
  3634 - 29416 * q - 139983 * q ^ 2 / 2 + 76076 * q ^ 3 - 18925 * q ^ 4 / 2
def radicalDenominator (q : ℝ) : ℝ :=
  62100 * denominator q ^ 2 * (q + 2) ^ 2
def radicalX (q : ℝ) : ℝ := 89600 * q * (1 + 2 * q) * denominator q
def radicalY (q : ℝ) : ℝ := 17388 * (14 + 10 * q) * pairNumerator q
def radicalZ (q : ℝ) : ℝ :=
  15525 * (2 * denominator q - q * (1 + 2 * q)) ^ 2 * (q + 2) ^ 2
def middleJoinedPolynomial (q : ℝ) : ℝ :=
  4 * radicalX q * radicalY q - (radicalZ q - radicalX q - radicalY q) ^ 2
private theorem bernstein_sum_pos (n : ℕ) (c : Fin (n + 1) → ℝ)
    (hc : ∀ i, (1 / 100 : ℝ) ≤ c i) (x : I) :
    0 < ∑ i, c i * bernstein n i x := by
  have hsum : (∑ i : Fin (n + 1), (1 / 100 : ℝ) * bernstein n i x) ≤
      ∑ i : Fin (n + 1), c i * bernstein n i x :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i) bernstein_nonneg)
  rw [← Finset.mul_sum, bernstein.probability, mul_one] at hsum
  exact (by norm_num : (0 : ℝ) < 1 / 100).trans_le hsum
theorem low_missing_pos {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (2 / 25)) :
    0 < lowMissingPolynomial q := by
  let x : I := ⟨25 * q / 2, by constructor <;> nlinarith [hq.1, hq.2]⟩
  have hpos := bernstein_sum_pos 4
    (fun i => ![12, 48 / 5, 4278 / 625, 58686 / 15625, 137784 / 390625] i)
    (by intro i; fin_cases i <;> norm_num) x
  convert hpos using 1
  norm_num [lowMissingPolynomial, Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
theorem low_joined_pos {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (2 / 25)) :
    0 < lowJoinedPolynomial q := by
  let x : I := ⟨25 * q / 2, by constructor <;> nlinarith [hq.1, hq.2]⟩
  have hpos := bernstein_sum_pos 4
    (fun i => ![24, 482 / 25, 8632 / 625, 119208 / 15625, 60032 / 78125] i)
    (by intro i; fin_cases i <;> norm_num) x
  convert hpos using 1
  norm_num [lowJoinedPolynomial, Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
theorem middle_missing_pos {q : ℝ} (hq : q ∈ Set.Icc (2 / 25 : ℝ) (1 / 10)) :
    0 < middleMissingPolynomial q := by
  let x : I := ⟨50 * q - 4, by constructor <;> nlinarith [hq.1, hq.2]⟩
  have hpos := bernstein_sum_pos 4
    (fun i => ![13614652 / 15625, 42216933 / 62500, 23806551 / 50000,
      2734641 / 10000, 270459 / 4000] i)
    (by intro i; fin_cases i <;> norm_num) x
  convert hpos using 1
  norm_num [middleMissingPolynomial, Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
theorem middle_joined_pos {q : ℝ} (hq : q ∈ Set.Icc (2 / 25 : ℝ) (1 / 10)) :
    0 < middleJoinedPolynomial q := by
  let x : I := ⟨50 * q - 4, by constructor <;> nlinarith [hq.1, hq.2]⟩
  have hpos := bernstein_sum_pos 10
    (fun i => ![4921296645011481030656 / 152587890625,
      5264101113754050567168 / 152587890625, 9812464178966977424384 / 274658203125,
      219088425878967510536 / 6103515625, 179277794570396000138 / 5126953125,
      9639586223920880447 / 292968750, 81105299962991533377 / 2734375000,
      15750967749366120201 / 625000000, 9741098545184620719 / 500000000,
      249225461053435251 / 20000000, 655386605200719 / 160000] i)
    (by intro i; fin_cases i <;> norm_num) x
  convert hpos using 1
  norm_num [middleJoinedPolynomial, radicalX, radicalY, radicalZ, pairNumerator, denominator,
    Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
theorem denominator_pos {q : ℝ} (hq : 0 ≤ q) : 0 < denominator q := by
  unfold denominator
  positivity
theorem missingMass_eq_twoHeadDensity {q : ℝ} (hq : 0 ≤ q) :
    missingMass q = 2 * Benchmark.twoHeadDensity ((q + 2) / 3) := by
  have hR := ne_of_gt (denominator_pos hq)
  have hz : Benchmark.twoHeadDenominator ((q + 2) / 3) = denominator q / 9 := by
    unfold Benchmark.twoHeadDenominator denominator
    ring
  unfold missingMass Benchmark.twoHeadDensity
  simp only [hz]
  field_simp
  ring
theorem gapFloor_eq_twoHeadValue {q : ℝ} (hq : 0 ≤ q) :
    gapFloor q = 2 * Benchmark.twoHeadValue ((q + 2) / 3) - multiplier q * missingMass q := by
  have hR := ne_of_gt (denominator_pos hq)
  have hz : Benchmark.twoHeadDenominator ((q + 2) / 3) = denominator q / 9 := by
    unfold Benchmark.twoHeadDenominator denominator
    ring
  have hq2 : q + 2 ≠ 0 := by linarith
  unfold gapFloor multiplier missingMass Benchmark.twoHeadValue Benchmark.twoHeadDensity
  simp only [hz]
  field_simp
  simp only [denominator]
  ring
theorem pairFloor_eq_twoHeadValue {q : ℝ} (hq : 0 ≤ q) :
    2 * pairFloor q = 3 * Benchmark.twoHeadValue ((q + 2) / 3) - (1 - missingMass q) / 2 := by
  have hR := ne_of_gt (denominator_pos hq)
  have hz : Benchmark.twoHeadDenominator ((q + 2) / 3) = denominator q / 9 := by
    unfold Benchmark.twoHeadDenominator denominator
    ring
  unfold pairFloor pairNumerator missingMass Benchmark.twoHeadValue Benchmark.twoHeadDensity
  simp only [hz]
  field_simp
  simp only [denominator]
  ring
theorem pairFloor_pos {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 10)) : 0 < pairFloor q := by
  have h2 : q ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    gcongr
    · exact hq.1
    · exact hq.2
  have h4 : q ^ 4 ≤ (1 / 10 : ℝ) ^ 4 := by
    gcongr
    · exact hq.1
    · exact hq.2
  have h3 : 0 ≤ q ^ 3 := pow_nonneg hq.1 3
  apply div_pos _ (mul_pos (by norm_num) (pow_pos (denominator_pos hq.1) 2))
  unfold pairNumerator
  nlinarith [hq.2]
theorem lowMissing_identity {q : ℝ} (hq : 0 ≤ q) :
    (5 * pairFloor q - missingMass q) * (16 * denominator q ^ 2) = lowMissingPolynomial q := by
  have hR := ne_of_gt (denominator_pos hq)
  unfold pairFloor pairNumerator missingMass lowMissingPolynomial
  field_simp
  ring
theorem lowJoined_identity {q : ℝ} (hq : 0 ≤ q) :
    (8 * (1 + multiplier q) * pairFloor q - (1 - gapFloor q) ^ 2) *
      (4 * (q + 2) * denominator q ^ 2) = lowJoinedPolynomial q := by
  have hR := ne_of_gt (denominator_pos hq)
  have hq2 : q + 2 ≠ 0 := by linarith
  unfold pairFloor pairNumerator multiplier gapFloor lowJoinedPolynomial
  field_simp
  simp only [denominator]
  ring
theorem middleMissing_identity {q : ℝ} (hq : 0 ≤ q) :
    ((21 / 23) * gapFloor q + (119 / 20) * pairFloor q - missingMass q) *
      (3680 * denominator q ^ 2) = middleMissingPolynomial q := by
  have hR := ne_of_gt (denominator_pos hq)
  unfold gapFloor pairFloor pairNumerator missingMass middleMissingPolynomial
  field_simp
  simp only [denominator]
  ring
theorem missingMass_lt_five_pairFloor {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (2 / 25)) :
    missingMass q < 5 * pairFloor q := by
  have hpos := low_missing_pos hq
  rw [← lowMissing_identity hq.1] at hpos
  have hden : 0 < 16 * denominator q ^ 2 := by
    have hR := denominator_pos hq.1
    positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hden).mp hpos)
theorem one_sub_gapFloor_sq_lt {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (2 / 25)) :
    (1 - gapFloor q) ^ 2 < 8 * (1 + multiplier q) * pairFloor q := by
  have hpos := low_joined_pos hq
  rw [← lowJoined_identity hq.1] at hpos
  have hden : 0 < 4 * (q + 2) * denominator q ^ 2 := by
    have hR := denominator_pos hq.1
    have hq2 : 0 < q + 2 := by linarith [hq.1]
    positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hden).mp hpos)
theorem missingMass_lt_middle_bound {q : ℝ} (hq : q ∈ Set.Icc (2 / 25 : ℝ) (1 / 10)) :
    missingMass q < (21 / 23) * gapFloor q + (119 / 20) * pairFloor q := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hpos := middle_missing_pos hq
  rw [← middleMissing_identity hq0] at hpos
  have hden : 0 < 3680 * denominator q ^ 2 := by
    have hR := denominator_pos hq0
    positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hden).mp hpos)
theorem ratio_lt_two_sevenths {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 9)) :
    9 * q / (2 * denominator q) < 2 / 7 := by
  apply (div_lt_iff₀ (mul_pos (by norm_num) (denominator_pos hq.1))).mpr
  unfold denominator
  nlinarith [hq.2, sq_nonneg q]
theorem radical_scalings {q : ℝ} (hq : 0 ≤ q) :
    radicalX q / radicalDenominator q =
      112 * (1 + multiplier q) ^ 2 * gapFloor q / 621 ∧
    radicalY q / radicalDenominator q =
      4 * (7 * (1 + multiplier q) / 10 + (1 - multiplier q)) *
        (7 * (1 + multiplier q) / 5) * pairFloor q ∧
    radicalZ q / radicalDenominator q = (1 - gapFloor q) ^ 2 := by
  have hR := ne_of_gt (denominator_pos hq)
  have hq2 : q + 2 ≠ 0 := by linarith
  unfold radicalX radicalY radicalZ radicalDenominator multiplier gapFloor pairFloor
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring
private theorem lt_sqrt_add_sqrt {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hgap : 0 < 4 * x * y - (t ^ 2 - x - y) ^ 2) :
    t < Real.sqrt x + Real.sqrt y := by
  have hsx := Real.sqrt_nonneg x
  have hsy := Real.sqrt_nonneg y
  have hx2 := Real.sq_sqrt hx
  have hy2 := Real.sq_sqrt hy
  have hxy : (Real.sqrt x * Real.sqrt y) ^ 2 = x * y := by
    rw [mul_pow, hx2, hy2]
  have hsxy := mul_nonneg hsx hsy
  have hmiddle : t ^ 2 - x - y < 2 * (Real.sqrt x * Real.sqrt y) := by
    by_contra h
    have hle := le_of_not_gt h
    nlinarith [sq_nonneg (t ^ 2 - x - y - 2 * (Real.sqrt x * Real.sqrt y))]
  by_contra h
  have hle := le_of_not_gt h
  nlinarith [sq_nonneg (t - Real.sqrt x - Real.sqrt y)]
theorem one_sub_gapFloor_lt_radicals {q : ℝ}
    (hq : q ∈ Set.Icc (2 / 25 : ℝ) (1 / 10)) :
    1 - gapFloor q < Real.sqrt (112 * (1 + multiplier q) ^ 2 * gapFloor q / 621) +
      Real.sqrt (4 * (7 * (1 + multiplier q) / 10 + (1 - multiplier q)) *
        (7 * (1 + multiplier q) / 5) * pairFloor q) := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have hD : 0 < radicalDenominator q := by
    unfold radicalDenominator
    have hq2 : 0 < q + 2 := by linarith
    positivity
  have hX : 0 ≤ radicalX q := by unfold radicalX; positivity
  have hY : 0 ≤ radicalY q := by
    have hp : 0 < pairNumerator q := by
      have hp := pairFloor_pos (show q ∈ Set.Icc (0 : ℝ) (1 / 10) from ⟨hq0, hq.2⟩)
      exact (div_pos_iff_of_pos_right (by positivity : 0 < 16 * denominator q ^ 2)).mp hp
    unfold radicalY
    positivity
  have hs := radical_scalings hq0
  rw [← hs.1, ← hs.2.1]
  apply lt_sqrt_add_sqrt (div_nonneg hX hD.le) (div_nonneg hY hD.le)
  have hid :
      4 * (radicalX q / radicalDenominator q) * (radicalY q / radicalDenominator q) -
          ((1 - gapFloor q) ^ 2 - radicalX q / radicalDenominator q -
            radicalY q / radicalDenominator q) ^ 2 =
        middleJoinedPolynomial q / radicalDenominator q ^ 2 := by
    rw [← hs.2.2]
    unfold middleJoinedPolynomial
    field_simp
  rw [hid]
  exact div_pos (middle_joined_pos hq) (pow_pos hD 2)
end Erdos1017.LowerE2Scalar
end
end
-- BenchmarkE2Activity
section
noncomputable section
namespace Erdos1017.Benchmark
open LowerE2Scalar
private theorem e2_density_eq {q : ℝ} (hq : 0 ≤ q) :
    missingMass q / 2 = twoHeadDensity ((q + 2) / 3) := by
  rw [missingMass_eq_twoHeadDensity hq]
  ring
private theorem e2_parameter_mem {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    (q + 2) / 3 ∈ Set.Ioo (2 / 3 : ℝ) zC := by
  constructor <;> linarith [hq.1, hq.2, zC_spec.1.1]
private theorem e2_density_mem {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    missingMass q / 2 ∈ Set.Ioo epsilonC (1 / 4) := by
  have hz := e2_parameter_mem hq
  rw [e2_density_eq hq.1.le]
  constructor
  · exact twoHeadDensity_strictAntiOn ⟨hz.1.le, hz.2.le⟩
      ⟨by linarith [zC_spec.1.1], le_rfl⟩ hz.2
  · have h := twoHeadDensity_strictAntiOn
      (show (2 / 3 : ℝ) ∈ Set.Icc (2 / 3) zC from ⟨le_rfl, by linarith [zC_spec.1.1]⟩)
      ⟨hz.1.le, hz.2.le⟩ hz.1
    simpa only [twoHeadDensity_two_thirds] using h
theorem twoHeadInverse_e2_q_of_lt_quarter {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    twoHeadInverse (missingMass q / 2) = (q + 2) / 3 := by
  have he := e2_density_mem hq
  have hz := e2_parameter_mem hq
  exact (twoHeadInverse_unique ⟨he.1.le, he.2.le⟩ ⟨hz.1.le, hz.2.le⟩
    (e2_density_eq hq.1.le).symm).symm
theorem e2_q_parameter_mem {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 5)) :
    (q + 2) / 3 ∈ Set.Ioo (2 / 3 : ℝ) zC :=
  e2_parameter_mem ⟨hq.1, by linarith [hq.2]⟩
theorem e2_q_density_mem {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 5)) :
    missingMass q / 2 ∈ Set.Ioo epsilonC (1 / 4) :=
  e2_density_mem ⟨hq.1, by linarith [hq.2]⟩
theorem twoHeadInverse_e2_q {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 5)) :
    twoHeadInverse (missingMass q / 2) = (q + 2) / 3 :=
  twoHeadInverse_e2_q_of_lt_quarter ⟨hq.1, by linarith [hq.2]⟩
private theorem e2_curve_eq {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 5)) :
    twoHeadCurve (missingMass q / 2) = twoHeadValue ((q + 2) / 3) := by
  have he := e2_q_density_mem hq
  have he0 : missingMass q / 2 ≠ 0 := by linarith [he.1, tenth_lt_epsilonC]
  simp only [twoHeadCurve, he0, ite_false, not_le.mpr he.1, twoHeadInverse_e2_q hq]
private theorem crossing_upper_lt_e2_density {q : ℝ}
    (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 5)) :
    23243417 / (2 * 10 ^ 8) < missingMass q / 2 := by
  have hz : (q + 2) / 3 ∈ Set.Icc (2 / 3 : ℝ) (4 / 5) := by
    constructor <;> linarith [hq.1, hq.2]
  have hbound := twoHeadDensity_strictAntiOn_full.antitoneOn hz
    (show (11 / 15 : ℝ) ∈ Set.Icc (2 / 3) (4 / 5) by norm_num)
    (show (q + 2) / 3 ≤ (11 / 15 : ℝ) by linarith [hq.2])
  have hgap : (23243417 / (2 * 10 ^ 8) : ℝ) < twoHeadDensity (11 / 15) := by
    norm_num [twoHeadDensity, twoHeadDenominator]
  rw [e2_density_eq hq.1.le]
  exact hgap.trans_le hbound
theorem mixedCurve_lt_twoHeadCurve_e2_q {q : ℝ}
    (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 5)) :
    mixedCurve (missingMass q / 2) < twoHeadCurve (missingMass q / 2) := by
  have he := e2_q_density_mem hq
  have hcross := crossing_upper_lt_e2_density hq
  by_cases heD : missingMass q / 2 ≤ epsilonD
  · have hu := crossing_box_stationary (e := 23243417 / (2 * 10 ^ 8)) (by norm_num)
    have hdiff := family_difference_strictMonoOn
      ⟨hu.2.1.1, hu.1.2⟩ ⟨he.1.le, heD⟩ hcross
    dsimp only at hdiff
    linarith [crossing_upper_sign]
  · have heStar : epsilonStar < missingMass q / 2 := by
      linarith [he.1, epsilonStar_lt_tenth, tenth_lt_epsilonC]
    have hm : mixedCurve (missingMass q / 2) = missingMass q / 2 := by
      simp only [mixedCurve, not_le.mpr heStar, ite_false, heD]
    rw [hm, e2_curve_eq hq, e2_density_eq hq.1.le]
    have hz := e2_q_parameter_mem hq
    have hden := twoHeadDenominator_pos hz.1.le
    have hleft : 0 < 3 * ((q + 2) / 3) - 2 := by linarith [hq.1]
    have hright : 0 < 1 - (q + 2) / 3 := by linarith [hq.2]
    have hthird : 0 < 3 * ((q + 2) / 3) - 1 := by linarith [hq.1]
    have hexcess : 0 < (3 * ((q + 2) / 3) - 2) ^ 2 *
        (1 - (q + 2) / 3) * (3 * ((q + 2) / 3) - 1) /
        (24 * twoHeadDenominator ((q + 2) / 3) ^ 2) := by positivity
    exact lt_add_of_pos_right _ hexcess
theorem benchmark_e2_q {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 5)) :
    Erdos1017.benchmark ((1 - missingMass q) / 2) = twoHeadValue ((q + 2) / 3) := by
  have he := e2_q_density_mem hq
  have hdlo : (1 / 4 : ℝ) < (1 - missingMass q) / 2 := by linarith [he.2]
  have hdhi : (1 - missingMass q) / 2 < (1 / 2 : ℝ) := by
    linarith [he.1, tenth_lt_epsilonC]
  have harg : 1 / 2 - (1 - missingMass q) / 2 = missingMass q / 2 := by ring
  simp only [Erdos1017.benchmark, not_le.mpr hdlo, ite_false, hdhi, ite_true, harg,
    max_eq_right (mixedCurve_lt_twoHeadCurve_e2_q hq).le]
  exact e2_curve_eq hq
end Erdos1017.Benchmark
end
end
