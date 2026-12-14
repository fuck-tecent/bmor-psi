import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofBirkhoffLp
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.SymmDiff
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
import Mathlib.MeasureTheory.Constructions.Projective

/-
Source: https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/PaperLib/Analysis/LectureErgodicTransformations/PointwiseErgodic.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

open Filter Function Set
open scoped ENNReal Topology

open MeasureTheory
section

section MaximalBirkhoffSum

variable {X : Type*}

/-- The nonnegative running maximal Birkhoff sum
$M_N^+ f(x) = \max_{0 \le k \le N} \sum_{j=0}^{k-1} f(T^j x)$ of a real-valued observable
$f : X \to \mathbb{R}$ along the forward orbit of $x$ under $T : X \to X$. Including $k = 0$
forces $M_N^+ f(x) \ge S_0 f(x) = 0$. -/
def MeasureTheory.maximalBirkhoffSumPos (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ birkhoffSum T f k x)

/-- Definitional equality for `MeasureTheory.maximalBirkhoffSumPos`. -/
lemma MeasureTheory.maximalBirkhoffSumPos_def (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    maximalBirkhoffSumPos T f N x =
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ birkhoffSum T f k x) := rfl

/-- At horizon $N = 0$, the running maximal Birkhoff sum vanishes identically. -/
@[simp]
lemma MeasureTheory.maximalBirkhoffSumPos_zero (T : X → X) (f : X → ℝ) (x : X) :
    maximalBirkhoffSumPos T f 0 x = 0 := by simp [maximalBirkhoffSumPos]

/-- Every Birkhoff sum up to horizon $N$ is bounded above by `maximalBirkhoffSumPos T f N x`. -/
lemma MeasureTheory.birkhoffSum_le_maximalBirkhoffSumPos (T : X → X) (f : X → ℝ) {k N : ℕ} (hk : k ≤ N)
    (x : X) : birkhoffSum T f k x ≤ maximalBirkhoffSumPos T f N x :=
  Finset.le_sup' (fun j ↦ birkhoffSum T f j x) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- The running maximal Birkhoff sum `maximalBirkhoffSumPos T f N x` is everywhere nonnegative. -/
lemma MeasureTheory.maximalBirkhoffSumPos_nonneg (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    0 ≤ maximalBirkhoffSumPos T f N x := by
  simpa [birkhoffSum_zero_apply] using birkhoffSum_le_maximalBirkhoffSumPos T f (Nat.zero_le N) x

/-- Monotonicity of `maximalBirkhoffSumPos` in the horizon parameter $N$. -/
lemma MeasureTheory.maximalBirkhoffSumPos_mono (T : X → X) (f : X → ℝ) {M N : ℕ} (hMN : M ≤ N) (x : X) :
    maximalBirkhoffSumPos T f M x ≤ maximalBirkhoffSumPos T f N x :=
  Finset.sup'_mono (fun k ↦ birkhoffSum T f k x) (Finset.range_mono (Nat.add_le_add_right hMN 1))
    Finset.nonempty_range_add_one

/-- Strict positivity of `maximalBirkhoffSumPos T f N x` holds if and only if some nonempty orbit
segment of length $1 \le k \le N$ has strictly positive Birkhoff sum. -/
lemma MeasureTheory.maximalBirkhoffSumPos_pos_iff {T : X → X} {f : X → ℝ} {N : ℕ} {x : X} :
    0 < maximalBirkhoffSumPos T f N x ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ 0 < birkhoffSum T f k x := by
  rw [maximalBirkhoffSumPos, Finset.lt_sup'_iff]
  constructor
  · rintro ⟨k, hk, hpos⟩
    have hk_ne : k ≠ 0 := by rintro rfl; simp at hpos
    exact ⟨k, Nat.one_le_iff_ne_zero.mpr hk_ne, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), hpos⟩
  · rintro ⟨k, _, hkN, hpos⟩
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkN), hpos⟩

/-- The maximal exceedance set $\{x \in X \mid \exists n \ge 1,\, S_n f(x) > 0\}$ where at least
one positive-length Birkhoff sum of $f$ under $T$ is strictly positive. -/
def MeasureTheory.maximalExceedanceSet (T : X → X) (f : X → ℝ) : Set X :=
  {x : X | ∃ n : ℕ, 1 ≤ n ∧ 0 < birkhoffSum T f n x}

/-- Definitional equality for `MeasureTheory.maximalExceedanceSet`. -/
lemma MeasureTheory.maximalExceedanceSet_def (T : X → X) (f : X → ℝ) :
    maximalExceedanceSet T f = {x : X | ∃ n : ℕ, 1 ≤ n ∧ 0 < birkhoffSum T f n x} := rfl

/-- Membership characterization for `MeasureTheory.maximalExceedanceSet`. -/
@[simp]
lemma MeasureTheory.mem_maximalExceedanceSet_iff {T : X → X} {f : X → ℝ} {x : X} :
    x ∈ maximalExceedanceSet T f ↔ ∃ n : ℕ, 1 ≤ n ∧ 0 < birkhoffSum T f n x := Iff.rfl

/-- The union over all horizons $N \in \mathbb{N}$ of the finite-horizon positivity sets
$\{x \mid M_N^+ f(x) > 0\}$ equals `maximalExceedanceSet T f`. -/
lemma MeasureTheory.iUnion_maximalBirkhoffSumPos_pos_eq_maximalExceedanceSet (T : X → X) (f : X → ℝ) :
    (⋃ N : ℕ, {x : X | 0 < maximalBirkhoffSumPos T f N x}) = maximalExceedanceSet T f := by
  ext x; simp only [mem_iUnion, Set.mem_ofPred_eq, maximalBirkhoffSumPos_pos_iff,
    mem_maximalExceedanceSet_iff]
  exact ⟨fun ⟨_, k, hk1, _, hp⟩ ↦ ⟨k, hk1, hp⟩, fun ⟨k, hk1, hp⟩ ↦ ⟨k, k, hk1, le_rfl, hp⟩⟩

/-- **Garsia's pointwise step bound**: for every $1 \le k \le N$ and $x \in X$,
$S_k f(x) \le f(x) + M_N^+ f(T x)$. -/
theorem MeasureTheory.birkhoffSum_le_add_maximalBirkhoffSumPos_comp (T : X → X) (f : X → ℝ) {k N : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (x : X) :
    birkhoffSum T f k x ≤ f x + maximalBirkhoffSumPos T f N (T x) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [birkhoffSum_succ_apply']
  gcongr; exact birkhoffSum_le_maximalBirkhoffSumPos T f (Nat.le_of_succ_le hkN) (T x)

/-- **Garsia's pointwise telescoping inequality**: at every point $x \in X$ where
$M_N^+ f(x) > 0$, one has $M_N^+ f(x) - M_N^+ f(T x) \le f(x)$. -/
theorem MeasureTheory.maximalBirkhoffSumPos_sub_comp_le_of_pos {T : X → X} {f : X → ℝ} {N : ℕ} {x : X}
    (hpos : 0 < maximalBirkhoffSumPos T f N x) :
    maximalBirkhoffSumPos T f N x - maximalBirkhoffSumPos T f N (T x) ≤ f x := by
  rw [sub_le_iff_le_add, add_comm (f x), maximalBirkhoffSumPos, Finset.sup'_le_iff]
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [birkhoffSum_zero_apply]
    obtain ⟨m, hm1, hmN, hm_pos⟩ := maximalBirkhoffSumPos_pos_iff.mp hpos
    exact hm_pos.le.trans ((birkhoffSum_le_add_maximalBirkhoffSumPos_comp T f hm1 hmN x).trans_eq
      (add_comm _ _))
  · exact (birkhoffSum_le_add_maximalBirkhoffSumPos_comp T f (Nat.one_le_iff_ne_zero.mpr hk0)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) x).trans_eq (add_comm _ _)

end MaximalBirkhoffSum

section HopfMaximalErgodic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {f : X → ℝ}

/-- Measurability of `maximalBirkhoffSumPos T f N` for measurable $T$ and $f$. -/
lemma MeasureTheory.measurable_maximalBirkhoffSumPos (hT : Measurable T) (hf : Measurable f) (N : ℕ) :
    Measurable (maximalBirkhoffSumPos T f N) := by
  have hsum : ∀ k : ℕ, Measurable (birkhoffSum T f k) := fun k ↦ by
    induction k with
    | zero => rw [birkhoffSum_zero]; exact measurable_zero
    | succ k ih => rw [birkhoffSum_succ]; exact ih.add (hf.comp (hT.iterate k))
  have hfn : maximalBirkhoffSumPos T f N = (Finset.range (N + 1)).sup'
      Finset.nonempty_range_add_one (fun k x ↦ birkhoffSum T f k x) := by
    ext x; simp [maximalBirkhoffSumPos]
  rw [hfn]
  exact Finset.measurable_sup' Finset.nonempty_range_add_one fun k _ ↦ hsum k

/-- Integrability of `maximalBirkhoffSumPos T f N` for an integrable observable $f$ under a
measure-preserving map $T$ on an arbitrary measure space. -/
lemma MeasureTheory.Integrable.maximalBirkhoffSumPos (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (N : ℕ) : Integrable (MeasureTheory.maximalBirkhoffSumPos T f N) μ := by
  have hint_sum : ∀ k : ℕ, Integrable (birkhoffSum T f k) μ := fun k ↦ by
    induction k with
    | zero => rw [birkhoffSum_zero]; exact integrable_zero X ℝ μ
    | succ k ih =>
      rw [birkhoffSum_succ]; exact ih.add ((hT.iterate k).integrable_comp_of_integrable hf)
  have hmeas : AEStronglyMeasurable (MeasureTheory.maximalBirkhoffSumPos T f N) μ := by
    let g := hf.aestronglyMeasurable.mk f
    have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hg_ae : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
    have hall_ae : ∀ᵐ x ∂μ, ∀ k : ℕ, birkhoffSum T f k x = birkhoffSum T g k x :=
      ae_all_iff.mpr fun k ↦ hT.quasiMeasurePreserving.birkhoffSum_ae_eq_of_ae_eq hg_ae k
    refine (measurable_maximalBirkhoffSumPos hT.measurable hg_meas N).aestronglyMeasurable.congr ?_
    filter_upwards [hall_ae] with x hx using by simp only [MeasureTheory.maximalBirkhoffSumPos, hx]
  refine Integrable.mono' (integrable_finsetSum (Finset.range (N + 1))
    fun k _ ↦ (hint_sum k).norm) hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (maximalBirkhoffSumPos_nonneg T f N x),
    MeasureTheory.maximalBirkhoffSumPos, Finset.sup'_le_iff]
  intro k hk
  refine ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans ?_
  exact Finset.single_le_sum (f := fun j ↦ ‖birkhoffSum T f j x‖) (fun j _ ↦ norm_nonneg _) hk

private lemma integral_comp_measurePreserving (hT : MeasurePreserving T μ μ) {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫ x, g (T x) ∂μ = ∫ x, g x ∂μ := by
  have hg_map : AEStronglyMeasurable g (μ.map T) := by rwa [hT.map_eq]
  rw [← integral_map hT.aemeasurable hg_map, hT.map_eq]

/-- **Finite-horizon Hopf maximal ergodic inequality**: for a measure-preserving map $T$ on an
arbitrary measure space and an integrable observable $f : X \to \mathbb{R}$, the integral of $f$
over $\{x \mid M_N^+ f(x) > 0\}$ is nonnegative for every $N \in \mathbb{N}$. -/
theorem MeasureTheory.MeasurePreserving.setIntegral_maximalBirkhoffSumPos_pos_nonneg
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (N : ℕ) :
    0 ≤ ∫ x in {x : X | 0 < maximalBirkhoffSumPos T f N x}, f x ∂μ := by
  set M : X → ℝ := maximalBirkhoffSumPos T f N
  set E : Set X := {x : X | 0 < M x}
  have hM_int : Integrable M μ := hf.maximalBirkhoffSumPos hT N
  have hMT_int : Integrable (fun x ↦ M (T x)) μ := hT.integrable_comp_of_integrable hM_int
  have hE_null : NullMeasurableSet E μ :=
    hM_int.aestronglyMeasurable.aemeasurable.nullMeasurable (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hind_int : Integrable (E.indicator f) μ := hf.integrableOn.integrable_indicator₀ hE_null
  rw [← integral_indicator₀ hE_null]
  have h_pt : ∀ x, M x - M (T x) ≤ E.indicator f x := fun x ↦ by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]; exact maximalBirkhoffSumPos_sub_comp_le_of_pos hx
    · rw [indicator_of_notMem hx]
      have hMx : M x = 0 := le_antisymm (not_lt.mp hx) (maximalBirkhoffSumPos_nonneg T f N x)
      rw [hMx, zero_sub, neg_nonpos]; exact maximalBirkhoffSumPos_nonneg T f N (T x)
  calc (0 : ℝ)
      = ∫ x, M x ∂μ - ∫ x, M (T x) ∂μ := by
        rw [integral_comp_measurePreserving hT hM_int.aestronglyMeasurable, sub_self]
    _ = ∫ x, (M x - M (T x)) ∂μ := (integral_sub hM_int hMT_int).symm
    _ ≤ ∫ x, E.indicator f x ∂μ := integral_mono (hM_int.sub hMT_int) hind_int h_pt

/-- **Hopf's Maximal Ergodic Theorem**: for a measure-preserving map $T$ on an arbitrary measure
space and an integrable observable $f : X \to \mathbb{R}$,
$\int_{\{x \mid \exists n \ge 1,\, S_n f(x) > 0\}} f\,d\mu \ge 0$. -/
theorem MeasureTheory.MeasurePreserving.setIntegral_maximalExceedanceSet_nonneg
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    0 ≤ ∫ x in maximalExceedanceSet T f, f x ∂μ := by
  let E : ℕ → Set X := fun N ↦ {x : X | 0 < maximalBirkhoffSumPos T f N x}
  have hE_null : ∀ N, NullMeasurableSet (E N) μ := fun N ↦
    (hf.maximalBirkhoffSumPos hT N).aestronglyMeasurable.aemeasurable.nullMeasurable
      (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hUnion_null : NullMeasurableSet (maximalExceedanceSet T f) μ :=
    iUnion_maximalBirkhoffSumPos_pos_eq_maximalExceedanceSet T f ▸ NullMeasurableSet.iUnion hE_null
  rw [← integral_indicator₀ hUnion_null]
  have h_tendsto : Tendsto (fun N ↦ ∫ x, (E N).indicator f x ∂μ) atTop
      (𝓝 (∫ x, (maximalExceedanceSet T f).indicator f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun N ↦ (hf.integrableOn.integrable_indicator₀ (hE_null N)).aestronglyMeasurable)
      hf.norm (fun N ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x)
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ maximalExceedanceSet T f
    · rw [indicator_of_mem hx]
      obtain ⟨N₀, hN₀⟩ : ∃ N₀, x ∈ E N₀ := by
        rwa [← mem_iUnion, iUnion_maximalBirkhoffSumPos_pos_eq_maximalExceedanceSet T f]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hxN : x ∈ E N :=
        lt_of_lt_of_le (show 0 < maximalBirkhoffSumPos T f N₀ x from hN₀)
          (maximalBirkhoffSumPos_mono T f hN x)
      exact (indicator_of_mem hxN f).symm
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)
      have hxN : x ∉ E N := fun h ↦ hx <|
        iUnion_maximalBirkhoffSumPos_pos_eq_maximalExceedanceSet T f ▸ mem_iUnion.mpr ⟨N, h⟩
      exact (indicator_of_notMem hxN f).symm
  refine ge_of_tendsto' h_tendsto fun N ↦ ?_
  rw [integral_indicator₀ (hE_null N)]; exact hT.setIntegral_maximalBirkhoffSumPos_pos_nonneg hf N

section WeakType

variable [IsFiniteMeasure μ]

/-- **Maximal level-set inequality for Birkhoff averages**: on a finite measure space, for every
measure-preserving map $T$, integrable observable $f : X \to \mathbb{R}$, and threshold
$c \in \mathbb{R}$,
$c \cdot \mu(\{x \mid \exists n \ge 1,\, A_n f(x) > c\}) \le
\int_{\{x \mid \exists n \ge 1,\, A_n f(x) > c\}} f\,d\mu$. -/
theorem MeasureTheory.MeasurePreserving.mul_measureReal_birkhoffAverage_gt_le_setIntegral
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (c : ℝ) :
    c * μ.real {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < birkhoffAverage ℝ T f n x} ≤
      ∫ x in {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < birkhoffAverage ℝ T f n x}, f x ∂μ := by
  set S : Set X := {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < birkhoffAverage ℝ T f n x}
  have hS_eq : S = maximalExceedanceSet T (fun y ↦ f y - c) := by
    ext x; simp only [S, Set.mem_ofPred_eq, mem_maximalExceedanceSet_iff]
    refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : birkhoffSum T (fun y ↦ f y - c) n x = birkhoffSum T f n x - n * c := by
      have hsub : (fun y : X ↦ f y - c) = f - fun _ ↦ c := rfl
      have hconst : ((fun _ : X ↦ c) ∘ T) = fun _ : X ↦ c := rfl
      rw [hsub, birkhoffSum_sub_apply, birkhoffSum_apply_of_comp_eq hconst n x, nsmul_eq_mul]
    rw [birkhoffAverage, smul_eq_mul, lt_inv_mul_iff₀ hn_pos, hsum, sub_pos, mul_comm]
  have hhopf : 0 ≤ ∫ x in maximalExceedanceSet T (fun y ↦ f y - c), (f x - c) ∂μ :=
    hT.setIntegral_maximalExceedanceSet_nonneg (hf.sub (integrable_const c))
  rw [← hS_eq, integral_sub hf.integrableOn (integrable_const c).integrableOn,
    setIntegral_const, smul_eq_mul, sub_nonneg] at hhopf
  rwa [mul_comm] at hhopf

theorem MeasureTheory.MeasurePreserving.mul_measureReal_abs_birkhoffAverage_gt_le_integral_abs
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) {c : ℝ} (hc : 0 ≤ c) :
    c * μ.real {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < |birkhoffAverage ℝ T f n x|} ≤
      ∫ x, |f x| ∂μ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_mul]; exact integral_nonneg fun x ↦ abs_nonneg (f x)
  · set S_abs : Set X := {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < |birkhoffAverage ℝ T f n x|}
    set S_mod : Set X := {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < birkhoffAverage ℝ T (fun y ↦ |f y|) n x}
    have hsub : S_abs ⊆ S_mod := by
      rintro x ⟨n, hn, hgt⟩
      refine ⟨n, hn, hgt.trans_le ?_⟩
      rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      gcongr; clear hn hgt
      induction n with
      | zero => simp [birkhoffSum_zero_apply]
      | succ k ih =>
        rw [birkhoffSum_succ_apply, birkhoffSum_succ_apply]
        exact (abs_add_le _ _).trans (add_le_add ih le_rfl)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub (h₂ := measure_ne_top μ _))
      hc_pos.le).trans ((hT.mul_measureReal_birkhoffAverage_gt_le_setIntegral hf.abs c).trans
      (setIntegral_le_integral hf.abs (Eventually.of_forall fun x ↦ abs_nonneg (f x))))

end WeakType

end HopfMaximalErgodic

section BirkhoffPointwiseErgodic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

private lemma mul_measureReal_le_integral_of_nonneg {u : X → ℝ} (hu : Integrable u μ)
    (hu0 : ∀ x, 0 ≤ u x) {ε : ℝ} (hε : 0 ≤ ε) :
    ε * μ.real {x | ε ≤ u x} ≤ ∫ x, u x ∂μ := by
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (u x)) μ :=
    hu.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal ε)
  have hset : {x | ENNReal.ofReal ε ≤ ENNReal.ofReal (u x)} = {x | ε ≤ u x} :=
    Set.ext fun x ↦ ENNReal.ofReal_le_ofReal_iff (hu0 x)
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall hu0)] at hmarkov
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, ← measureReal_def,
    ENNReal.toReal_ofReal (integral_nonneg hu0)] at htr

private lemma simpleFunc_norm_le (s : SimpleFunc X ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖s x‖ ≤ M := by
  classical
  refine ⟨↑(s.range.sup fun y ↦ ‖y‖₊), NNReal.coe_nonneg _, fun x ↦ ?_⟩
  exact_mod_cast Finset.le_sup (f := fun y ↦ ‖y‖₊) (s.mem_range_self x)

private lemma simpleFunc_isBounded_range (s : SimpleFunc X ℝ) :
    Bornology.IsBounded (Set.range (s : X → ℝ)) := by
  obtain ⟨M, _, hM⟩ := simpleFunc_norm_le s
  exact Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨M, Set.forall_mem_range.mpr fun x ↦
    by simpa only [Metric.mem_closedBall, dist_zero_right] using hM x⟩

section FiniteMeasure

variable [IsFiniteMeasure μ]

private lemma simpleFunc_memLp (s : SimpleFunc X ℝ) (p : ℝ≥0∞) :
    MemLp (s : X → ℝ) p μ := by
  obtain ⟨M, _, hM⟩ := simpleFunc_norm_le s
  exact MemLp.of_bound s.aestronglyMeasurable M (Eventually.of_forall hM)

private lemma condExp_comp_sub_ae_eq_zero (hT : MeasurePreserving T μ μ) {h : X → ℝ}
    (hh : Integrable h μ) :
    μ[(fun x ↦ h (T x) - h x) | MeasurableSpace.invariants T] =ᵐ[μ] 0 := by
  have hhT : Integrable (fun x ↦ h (T x)) μ := hT.integrable_comp_of_integrable hh
  refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le T)
    (hhT.sub hh) (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    aestronglyMeasurable_zero).symm
  rw [integral_zero]; change 0 = ∫ x in s, (h (T x) - h x) ∂μ
  rw [integral_sub hhT.integrableOn hh.integrableOn]
  obtain ⟨hs_meas, hs_inv⟩ := hs
  have hh_map : AEStronglyMeasurable h (μ.map T) := hT.map_eq.symm ▸ hh.aestronglyMeasurable
  have hcomp : ∫ x in s, h (T x) ∂μ = ∫ x in s, h x ∂μ := by
    calc ∫ x in s, h (T x) ∂μ
        = ∫ x in T ⁻¹' s, h (T x) ∂μ := by rw [hs_inv]
      _ = ∫ y in s, h y ∂(μ.map T) := (setIntegral_map hs_meas hh_map hT.aemeasurable).symm
      _ = ∫ y in s, h y ∂μ := by rw [hT.map_eq]
  rw [hcomp, sub_self]

private lemma integral_abs_le_of_memLp_two {u : X → ℝ} (hu : MemLp u 2 μ) :
    ∫ x, |u x| ∂μ ≤ ‖hu.toLp u‖ * (μ.real Set.univ) ^ (1 / (2 : ℝ)) := by
  have h1 : eLpNorm u 1 μ ≤
      eLpNorm u 2 μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos one_le_two one_pos
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / (2 : ℝ) := by norm_num
  rw [hexp] at h1
  have h_int : ∫ x, |u x| ∂μ = (eLpNorm u 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hu.aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
  rw [h_int, Lp.norm_toLp]
  have hfin : eLpNorm u 2 μ * μ Set.univ ^ (1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top hu.eLpNorm_lt_top.ne
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ))
  calc (eLpNorm u 1 μ).toReal
      ≤ (eLpNorm u 2 μ * μ Set.univ ^ (1 / (2 : ℝ))).toReal := ENNReal.toReal_mono hfin h1
    _ = (eLpNorm u 2 μ).toReal * (μ.real Set.univ) ^ (1 / (2 : ℝ)) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, measureReal_def]

private lemma exists_invariants_add_coboundary_approx (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : X → ℝ) (h : SimpleFunc X ℝ),
      Measurable[MeasurableSpace.invariants T] g ∧
      Integrable g μ ∧
      ∫ x, |f x - (g x + (h (T x) - h x))| ∂μ < δ := by
  let Uᵢ : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ T hT
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := Uᵢ.toContinuousLinearMap
  have hU_norm : ‖U‖ ≤ 1 := Uᵢ.norm_toContinuousLinearMap_le
  have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have hδ3_pos : 0 < δ / 3 := by positivity
  obtain ⟨s₀, hs₀_dist, _⟩ :=
    hf1.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top
      (ENNReal.ofReal_ne_zero_iff.mpr hδ3_pos)
  have hs₀_mem2 : MemLp (s₀ : X → ℝ) 2 μ := simpleFunc_memLp s₀ 2
  let v₀ : Lp ℝ 2 μ := hs₀_mem2.toLp s₀
  let K : Submodule ℝ (Lp ℝ 2 μ) :=
    TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT ⊔
      LinearMap.range (U.toLinearMap - 1)
  have hK_dense : Dense (K : Set (Lp ℝ 2 μ)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have hx_fixed : ∀ y ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT,
        inner ℝ y x = 0 := fun y hy ↦ hx y (Submodule.mem_sup_left hy)
    have hx_in_fixed : x ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT := by
      rw [TauCeti.Probability.fixedSpace_eq_eqLocus]
      change U x = x
      refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ)
        (by simpa using U.le_of_opNorm_le hU_norm x) ?_
      have h1 : inner ℝ (U x - x) x = 0 := hx (U x - x) (Submodule.mem_sup_right ⟨x, rfl⟩)
      rw [inner_sub_left, sub_eq_zero] at h1
      simp [h1]
    exact inner_self_eq_zero.mp (hx_fixed x hx_in_fixed)
  let M_univ : ℝ := (μ.real Set.univ) ^ (1 / (2 : ℝ))
  have hM_nonneg : 0 ≤ M_univ := by positivity
  let C : ℝ := M_univ + 1
  have hC_pos : 0 < C := by linarith
  obtain ⟨w, hw_ball, hwK⟩ := Metric.dense_iff.mp hK_dense v₀ (δ / (3 * C)) (by positivity)
  obtain ⟨g₂, hg₂, u₂, ⟨z₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hwK
  have hz₂_mem2 : MemLp (z₂ : X → ℝ) 2 μ := Lp.memLp z₂
  have hδz_pos : 0 < δ / (6 * C) := by positivity
  obtain ⟨h, hh_dist, _⟩ :=
    hz₂_mem2.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top
      (ENNReal.ofReal_ne_zero_iff.mpr hδz_pos)
  have hh_mem2 : MemLp (h : X → ℝ) 2 μ := simpleFunc_memLp h 2
  let h₂ : Lp ℝ 2 μ := hh_mem2.toLp h
  have hg₂_inv : AEStronglyMeasurable[MeasurableSpace.invariants T] (g₂ : X → ℝ) μ :=
    (TauCeti.Probability.mem_fixedSpace_iff_aestronglyMeasurable_invariants hT g₂).mp hg₂
  let g : X → ℝ := hg₂_inv.mk g₂
  have hg_meas : Measurable[MeasurableSpace.invariants T] g :=
    hg₂_inv.stronglyMeasurable_mk.measurable
  have hg_ae : (g₂ : X → ℝ) =ᵐ[μ] g := hg₂_inv.ae_eq_mk
  have hg_int : Integrable g μ := ((Lp.memLp g₂).integrable one_le_two).congr hg_ae
  refine ⟨g, h, hg_meas, hg_int, ?_⟩
  have h_z2_h2 : ‖z₂ - h₂‖ ≤ δ / (6 * C) := by
    have hae : (z₂ - h₂ : Lp ℝ 2 μ) =ᵐ[μ] (fun x ↦ (z₂ : X → ℝ) x - h x) :=
      (Lp.coeFn_sub z₂ h₂).trans (EventuallyEq.rfl.sub hh_mem2.coeFn_toLp)
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    exact ENNReal.toReal_le_of_le_ofReal hδz_pos.le hh_dist.le
  have h_U_diff : ‖(U.toLinearMap - 1) z₂ - (U h₂ - h₂)‖ ≤ 2 * ‖z₂ - h₂‖ := by
    have heq : (U.toLinearMap - 1) z₂ - (U h₂ - h₂) = U (z₂ - h₂) - (z₂ - h₂) := by
      simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, one_apply_eq_self, map_sub]
      abel
    rw [heq]
    calc ‖U (z₂ - h₂) - (z₂ - h₂)‖
        ≤ ‖U (z₂ - h₂)‖ + ‖z₂ - h₂‖ := norm_sub_le _ _
      _ ≤ 1 * ‖z₂ - h₂‖ + ‖z₂ - h₂‖ := by gcongr; exact U.le_of_opNorm_le hU_norm _
      _ = 2 * ‖z₂ - h₂‖ := by ring
  have h_v0_approx : ‖v₀ - (g₂ + (U h₂ - h₂))‖ < 2 * δ / (3 * C) := by
    have hv0_w : ‖v₀ - (g₂ + (U.toLinearMap - 1) z₂)‖ < δ / (3 * C) := by
      rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hw_ball
    calc ‖v₀ - (g₂ + (U h₂ - h₂))‖
        = ‖(v₀ - (g₂ + (U.toLinearMap - 1) z₂)) + ((U.toLinearMap - 1) z₂ - (U h₂ - h₂))‖ := by
          congr 1; abel
      _ ≤ ‖v₀ - (g₂ + (U.toLinearMap - 1) z₂)‖ + ‖(U.toLinearMap - 1) z₂ - (U h₂ - h₂)‖ :=
          norm_add_le _ _
      _ < δ / (3 * C) + 2 * (δ / (6 * C)) := by linarith
      _ = 2 * δ / (3 * C) := by have hC_ne : C ≠ 0 := hC_pos.ne'; field_simp; ring
  have h_uh2_ae : (U h₂ : X → ℝ) =ᵐ[μ] fun x ↦ h (T x) := by
    have h1 : (U h₂ : X → ℝ) =ᵐ[μ] (h₂ : X → ℝ) ∘ T := by
      exact Lp.coeFn_compMeasurePreserving h₂ hT
    exact h1.trans (hT.quasiMeasurePreserving.ae_eq_comp hh_mem2.coeFn_toLp)
  let q : X → ℝ := fun x ↦ s₀ x - (g x + (h (T x) - h x))
  have hq_ae : ((v₀ - (g₂ + (U h₂ - h₂)) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] q := by
    filter_upwards [Lp.coeFn_sub v₀ (g₂ + (U h₂ - h₂)), hs₀_mem2.coeFn_toLp,
      Lp.coeFn_add g₂ (U h₂ - h₂), hg_ae, Lp.coeFn_sub (U h₂) h₂, h_uh2_ae,
      hh_mem2.coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
    simp only [q, Pi.sub_apply, Pi.add_apply] at h1 h3 h5 ⊢
    rw [h1, h2, h3, h4, h5, h6, h7]
  have hq_mem2 : MemLp q 2 μ := (Lp.memLp (v₀ - (g₂ + (U h₂ - h₂)))).ae_eq hq_ae
  have hq_toLp : hq_mem2.toLp q = v₀ - (g₂ + (U h₂ - h₂)) :=
    (MemLp.toLp_congr hq_mem2 _ hq_ae.symm).trans (Lp.toLp_coeFn _ (Lp.memLp _))
  have hq_int_bound : ∫ x, |q x| ∂μ ≤ 2 * δ / 3 := by
    calc ∫ x, |q x| ∂μ
        ≤ ‖hq_mem2.toLp q‖ * M_univ := integral_abs_le_of_memLp_two hq_mem2
      _ = ‖v₀ - (g₂ + (U h₂ - h₂))‖ * M_univ := by rw [hq_toLp]
      _ ≤ (2 * δ / (3 * C)) * C :=
          mul_le_mul h_v0_approx.le (by linarith) hM_nonneg (by positivity)
      _ = 2 * δ / 3 := by have hC_ne : C ≠ 0 := hC_pos.ne'; field_simp
  have hf_s0_int : Integrable (f - ⇑s₀) μ :=
    hf.sub ((simpleFunc_memLp s₀ 1).integrable le_rfl)
  have hf_s0_bound : ∫ x, |f x - s₀ x| ∂μ < δ / 3 := by
    have h_eq : ∫ x, |f x - s₀ x| ∂μ = (eLpNorm (f - ⇑s₀) 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf_s0_int.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hf_s0_int.aestronglyMeasurable]
      simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [h_eq, ← ENNReal.toReal_ofReal hδ3_pos.le]
    exact (ENNReal.toReal_lt_toReal (hs₀_dist.trans_le le_top).ne
      ENNReal.ofReal_ne_top).mpr hs₀_dist
  have hq_int : Integrable q μ := hq_mem2.integrable one_le_two
  calc ∫ x, |f x - (g x + (h (T x) - h x))| ∂μ
      ≤ ∫ x, (|f x - s₀ x| + |q x|) ∂μ := by
        refine integral_mono (hf.sub (hg_int.add ((hT.integrable_comp_of_integrable
          ((simpleFunc_memLp h 1).integrable le_rfl)).sub
          ((simpleFunc_memLp h 1).integrable le_rfl)))).abs
          (hf_s0_int.abs.add hq_int.abs) fun x ↦ ?_
        dsimp only [q, Pi.sub_apply]
        have : f x - (g x + (h (T x) - h x)) =
            (f x - s₀ x) + (s₀ x - (g x + (h (T x) - h x))) := by ring
        rw [this]; exact abs_add_le _ _
    _ = (∫ x, |f x - s₀ x| ∂μ) + ∫ x, |q x| ∂μ := integral_add hf_s0_int.abs hq_int.abs
    _ < δ / 3 + 2 * δ / 3 := by linarith
    _ = δ := by ring

theorem MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condExp
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop
      (𝓝 (μ[f | MeasurableSpace.invariants T] x)) := by
  set φ : X → ℝ := μ[f | MeasurableSpace.invariants T]
  suffices h_null : ∀ k : ℕ,
      μ {x : X | ∃ᶠ n in atTop, (1 / ((k : ℝ) + 1)) ≤ |birkhoffAverage ℝ T f n x - φ x|} = 0 by
    have hall : ∀ᵐ x ∂μ, ∀ k : ℕ,
        ∀ᶠ n in atTop, |birkhoffAverage ℝ T f n x - φ x| < 1 / ((k : ℝ) + 1) := by
      rw [ae_all_iff]; intro k
      have hk := h_null k; rw [← compl_compl {x : X | _}, ← mem_ae_iff] at hk
      filter_upwards [hk] with x hx
      simpa only [mem_compl_iff, Set.mem_ofPred_eq, not_frequently, not_le] using hx
    filter_upwards [hall] with x hx
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx k)
    exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact (hN n hn).trans hk⟩
  intro k; set ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  set B : Set X := {x : X | ∃ᶠ n in atTop, ε ≤ |birkhoffAverage ℝ T f n x - φ x|}
  have hB_real_zero : μ.real B = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) measureReal_nonneg
    rw [zero_add]
    have hδ : 0 < (ε / 3) * (η / 2) := by positivity
    obtain ⟨g, h, hg_meas, hg_int, h_rem_lt⟩ := exists_invariants_add_coboundary_approx hT hf hδ
    let cob : X → ℝ := fun x ↦ h (T x) - h x
    let r : X → ℝ := fun x ↦ f x - (g x + cob x)
    have hh_int : Integrable (h : X → ℝ) μ := (simpleFunc_memLp h 1).integrable le_rfl
    have hcob_int : Integrable cob μ := (hT.integrable_comp_of_integrable hh_int).sub hh_int
    have hr_int : Integrable r μ := hf.sub (hg_int.add hcob_int)
    have h_cond_eq : φ =ᵐ[μ] fun x ↦ g x + μ[r | MeasurableSpace.invariants T] x := by
      have hf_eq : f = (g + cob) + r := by ext x; simp [cob, r]
      have h1 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ]
          μ[g + cob | MeasurableSpace.invariants T] + μ[r | MeasurableSpace.invariants T] :=
        hf_eq ▸ condExp_add (hg_int.add hcob_int) hr_int _
      have h2 : μ[g + cob | MeasurableSpace.invariants T] =ᵐ[μ]
          μ[g | MeasurableSpace.invariants T] + μ[cob | MeasurableSpace.invariants T] :=
        condExp_add hg_int hcob_int _
      have hg_ce : μ[g | MeasurableSpace.invariants T] = g :=
        condExp_of_stronglyMeasurable (MeasurableSpace.invariants_le T)
          hg_meas.stronglyMeasurable hg_int
      have hcob_ce : μ[cob | MeasurableSpace.invariants T] =ᵐ[μ] 0 :=
        condExp_comp_sub_ae_eq_zero hT hh_int
      filter_upwards [h1, h2, hcob_ce] with x hx1 hx2 hx3
      simp only [φ, Pi.add_apply, Pi.zero_apply] at hx1 hx2 hx3 ⊢
      rw [hx1, hx2, hg_ce, hx3, add_zero]
    have hg_inv : g ∘ T = g := MeasurableSpace.comp_eq_of_measurable_invariants hg_meas
    have hcob_tendsto : ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T cob n x) atTop (𝓝 0) :=
      fun x ↦ by
        have h_eq : ∀ n : ℕ, birkhoffAverage ℝ T cob n x =
            birkhoffAverage ℝ T (h : X → ℝ) n (T x) - birkhoffAverage ℝ T (h : X → ℝ) n x :=
          fun n ↦ by
            change birkhoffAverage ℝ T ((h : X → ℝ) ∘ T - (h : X → ℝ)) n x = _
            rw [birkhoffAverage_sub_apply, birkhoffAverage_comp_apply]
        simp_rw [h_eq]
        exact tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ
          (simpleFunc_isBounded_range h) T x
    let N₀ : Set X := {x : X | φ x ≠ g x + μ[r | MeasurableSpace.invariants T] x}
    have hN₀_zero : μ N₀ = 0 := h_cond_eq
    let E₁ : Set X := {x : X | ∃ n : ℕ, 1 ≤ n ∧ ε / 3 < |birkhoffAverage ℝ T r n x|}
    let E₂ : Set X := {x : X | ε / 3 ≤ |μ[r | MeasurableSpace.invariants T] x|}
    have hB_sub : B ⊆ N₀ ∪ (E₁ ∪ E₂) := by
      intro x hx
      by_cases hx0 : x ∈ N₀
      · exact Or.inl hx0
      · refine Or.inr (by_contra fun h_not ↦ ?_)
        have hφx : φ x = g x + μ[r | MeasurableSpace.invariants T] x := not_ne_iff.mp hx0
        have hnot1 : ∀ n : ℕ, 1 ≤ n → |birkhoffAverage ℝ T r n x| ≤ ε / 3 := fun n hn1 ↦
          not_lt.mp fun hgt ↦ h_not (Or.inl ⟨n, hn1, hgt⟩)
        have hnot2 : |μ[r | MeasurableSpace.invariants T] x| < ε / 3 :=
          not_le.mp fun hge ↦ h_not (Or.inr hge)
        have hcob_ev : ∀ᶠ n in atTop, |birkhoffAverage ℝ T cob n x| < ε / 3 := by
          filter_upwards [(hcob_tendsto x).eventually
            (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3))] with n hn
          simpa [Real.dist_eq] using hn
        have h_ev_lt : ∀ᶠ n in atTop, |birkhoffAverage ℝ T f n x - φ x| < ε := by
          filter_upwards [eventually_ge_atTop 1, hcob_ev] with n hn1 hcob_n
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hAn_g : birkhoffAverage ℝ T g n x = g x :=
            birkhoffAverage_apply_of_comp_eq ℝ hg_inv hn_ne x
          have hf_decomp : f = (g + cob) + r := by ext y; simp [cob, r]
          have hAn_f : birkhoffAverage ℝ T f n x =
              g x + birkhoffAverage ℝ T cob n x + birkhoffAverage ℝ T r n x := by
            rw [hf_decomp, birkhoffAverage_add_apply, birkhoffAverage_add_apply, hAn_g]
          have h_diff : birkhoffAverage ℝ T f n x - φ x =
              birkhoffAverage ℝ T cob n x + birkhoffAverage ℝ T r n x -
                μ[r | MeasurableSpace.invariants T] x := by
            rw [hAn_f, hφx]; ring
          have hr_n : |birkhoffAverage ℝ T r n x| ≤ ε / 3 := hnot1 n hn1
          calc |birkhoffAverage ℝ T f n x - φ x|
              = |(birkhoffAverage ℝ T cob n x + birkhoffAverage ℝ T r n x) -
                  μ[r | MeasurableSpace.invariants T] x| := by rw [h_diff]
            _ ≤ |birkhoffAverage ℝ T cob n x + birkhoffAverage ℝ T r n x| +
                  |μ[r | MeasurableSpace.invariants T] x| := abs_sub _ _
            _ ≤ |birkhoffAverage ℝ T cob n x| + |birkhoffAverage ℝ T r n x| +
                  |μ[r | MeasurableSpace.invariants T] x| := by
                gcongr; exact abs_add_le _ _
            _ < ε / 3 + ε / 3 + ε / 3 := by linarith
            _ = ε := by ring
        refine (not_frequently.mpr ?_) hx
        filter_upwards [h_ev_lt] with n hn using not_le.mpr hn
    have hE₁_bound : μ.real E₁ ≤ η / 2 := by
      have hw := hT.mul_measureReal_abs_birkhoffAverage_gt_le_integral_abs hr_int
        (c := ε / 3) (by positivity)
      exact le_of_mul_le_mul_left (hw.trans h_rem_lt.le) (by positivity)
    have hE₂_bound : μ.real E₂ ≤ η / 2 := by
      have hm := mul_measureReal_le_integral_of_nonneg (μ := μ)
        (integrable_condExp (m := MeasurableSpace.invariants T) (f := r)).abs
        (fun x ↦ abs_nonneg _) (ε := ε / 3) (by positivity)
      have h_ce_le : ∫ x, |μ[r | MeasurableSpace.invariants T] x| ∂μ ≤ ∫ x, |r x| ∂μ :=
        integral_abs_condExp_le r
      exact le_of_mul_le_mul_left (hm.trans (h_ce_le.trans h_rem_lt.le)) (by positivity)
    have hN₀_real : μ.real N₀ = 0 := by simp [measureReal_def, hN₀_zero]
    calc μ.real B
        ≤ μ.real (N₀ ∪ (E₁ ∪ E₂)) := measureReal_mono hB_sub (h₂ := measure_ne_top μ _)
      _ ≤ μ.real N₀ + μ.real (E₁ ∪ E₂) := measureReal_union_le _ _
      _ ≤ 0 + (μ.real E₁ + μ.real E₂) := by
          rw [hN₀_real]; gcongr; exact measureReal_union_le _ _
      _ ≤ η / 2 + η / 2 := by linarith
      _ = η := by ring
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hB_real_zero
  exact hB_real_zero.resolve_right (measure_ne_top μ B)

private lemma condExp_invariants_ae_eq_average (hT : Ergodic T μ) {f : X → ℝ} :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] const X (⨍ y, f y ∂μ) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [EventuallyEq, ae_zero]
  · have hsm : StronglyMeasurable[MeasurableSpace.invariants T]
        (μ[f | MeasurableSpace.invariants T]) := stronglyMeasurable_condExp
    have hinv : (μ[f | MeasurableSpace.invariants T]) ∘ T = μ[f | MeasurableSpace.invariants T] :=
      MeasurableSpace.comp_eq_of_measurable_invariants hsm.measurable
    have haesm : AEStronglyMeasurable (μ[f | MeasurableSpace.invariants T]) μ :=
      (hsm.mono (MeasurableSpace.invariants_le T)).aestronglyMeasurable
    obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae haesm (EventuallyEq.of_eq hinv)
    have hint_eq : ∫ y, f y ∂μ = μ.real univ * c := by
      calc ∫ y, f y ∂μ
          = ∫ y, (μ[f | MeasurableSpace.invariants T]) y ∂μ :=
            (integral_condExp (MeasurableSpace.invariants_le T)).symm
        _ = ∫ y, c ∂μ := integral_congr_ae hc
        _ = μ.real univ * c := by rw [integral_const, smul_eq_mul]
    have hμ_pos : μ.real univ ≠ 0 := by
      rw [Ne, measureReal_def, ENNReal.toReal_eq_zero_iff, not_or]
      exact ⟨NeZero.ne _, measure_ne_top μ univ⟩
    rwa [show c = ⨍ y, f y ∂μ by
      rw [average_eq, smul_eq_mul, hint_eq, inv_mul_cancel_left₀ hμ_pos]] at hc

theorem Ergodic.ae_tendsto_birkhoffAverage_average (hT : Ergodic T μ) {f : X → ℝ}
    (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (⨍ y, f y ∂μ)) := by
  filter_upwards [hT.toMeasurePreserving.ae_tendsto_birkhoffAverage_condExp hf,
    condExp_invariants_ae_eq_average hT (f := f)] with x hx hce
  rwa [hce, const_apply] at hx

end FiniteMeasure

section ProbabilityMeasure

variable [IsProbabilityMeasure μ]

theorem Ergodic.ae_tendsto_birkhoffAverage_integral (hT : Ergodic T μ) {f : X → ℝ}
    (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  simpa only [average_eq_integral] using hT.ae_tendsto_birkhoffAverage_average hf

theorem Ergodic.ae_tendsto_birkhoffAverage_indicator_prob (hT : Ergodic T μ)
    {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T (A.indicator 1) n x) atTop (𝓝 (μ.real A)) := by
  have hint : Integrable (A.indicator (1 : X → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA
  have h_eq : ∫ y, A.indicator (1 : X → ℝ) y ∂μ = μ.real A := by
    rw [integral_indicator hA]; change ∫ y in A, (1 : ℝ) ∂μ = μ.real A
    rw [setIntegral_const, smul_eq_mul, mul_one]
  simpa only [h_eq] using hT.ae_tendsto_birkhoffAverage_integral hint

end ProbabilityMeasure

end BirkhoffPointwiseErgodic

section SeparationWitnesses

section SwapAndConstant

variable {X : Type*}

/-- The involution on $X$ exchanging $x_0 \leftrightarrow x_1$ and fixing
$X \setminus \{x_0, x_1\}$, witnessing nontrivial separation of `maximalExceedanceSet`. -/
noncomputable def MeasureTheory.swapExceedanceMap (x₀ x₁ : X) : X → X := by
  classical exact ⇑(Equiv.swap x₀ x₁)

/-- Definitional characterization of `MeasureTheory.swapExceedanceMap` in terms of `Equiv.swap`. -/
lemma MeasureTheory.swapExceedanceMap_def [DecidableEq X] (x₀ x₁ : X) :
    swapExceedanceMap x₀ x₁ = ⇑(Equiv.swap x₀ x₁) := by
  ext x; simp only [swapExceedanceMap, Equiv.swap_apply_def]; split_ifs <;> rfl

/-- `swapExceedanceMap x₀ x₁` sends $x_0$ to $x_1$. -/
@[simp]
lemma MeasureTheory.swapExceedanceMap_apply_left (x₀ x₁ : X) : swapExceedanceMap x₀ x₁ x₀ = x₁ := by
  classical simp [swapExceedanceMap]

/-- `swapExceedanceMap x₀ x₁` sends $x_1$ to $x_0$. -/
@[simp]
lemma MeasureTheory.swapExceedanceMap_apply_right (x₀ x₁ : X) : swapExceedanceMap x₀ x₁ x₁ = x₀ := by
  classical simp [swapExceedanceMap]

/-- `swapExceedanceMap x₀ x₁` fixes every point outside $\{x_0, x_1\}$. -/
lemma MeasureTheory.swapExceedanceMap_apply_of_ne {x₀ x₁ x : X} (hx₀ : x ≠ x₀) (hx₁ : x ≠ x₁) :
    swapExceedanceMap x₀ x₁ x = x := by
  classical exact Equiv.swap_apply_of_ne_of_ne hx₀ hx₁

/-- The real-valued observable on $X$ taking value $1$ at $x_0$, $-2$ at $x_1$ (for $x_1 \ne x_0$),
and $-1$ outside $\{x_0, x_1\}$. -/
noncomputable def MeasureTheory.swapExceedanceObs (x₀ x₁ : X) (x : X) : ℝ := by
  classical exact if x = x₀ then 1 else if x = x₁ then -2 else -1

/-- Definitional characterization of `MeasureTheory.swapExceedanceObs`. -/
lemma MeasureTheory.swapExceedanceObs_def [DecidableEq X] (x₀ x₁ x : X) :
    swapExceedanceObs x₀ x₁ x = if x = x₀ then 1 else if x = x₁ then -2 else -1 := by
  simp only [swapExceedanceObs]; split_ifs <;> rfl

/-- At $x_0$, `swapExceedanceObs x₀ x₁` takes value $1$. -/
@[simp]
lemma MeasureTheory.swapExceedanceObs_apply_left (x₀ x₁ : X) : swapExceedanceObs x₀ x₁ x₀ = 1 := by
  classical simp [swapExceedanceObs]

/-- For $x_0 \ne x_1$, `swapExceedanceObs x₀ x₁` takes value $-2$ at $x_1$. -/
lemma MeasureTheory.swapExceedanceObs_apply_right {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    swapExceedanceObs x₀ x₁ x₁ = -2 := by
  classical simp [swapExceedanceObs, hne.symm]

/-- Outside $\{x_0, x_1\}$, `swapExceedanceObs x₀ x₁` takes value $-1$. -/
lemma MeasureTheory.swapExceedanceObs_apply_of_ne {x₀ x₁ x : X} (hx₀ : x ≠ x₀) (hx₁ : x ≠ x₁) :
    swapExceedanceObs x₀ x₁ x = -1 := by
  classical simp [swapExceedanceObs, hx₀, hx₁]

private lemma iterate_two_mul_swapExceedanceMap (x₀ x₁ : X) (k : ℕ) :
    ((swapExceedanceMap x₀ x₁)^[2 * k]) x₁ = x₁ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : ((swapExceedanceMap x₀ x₁)^[2]) x₁ = x₁ := by simp [Function.iterate_succ_apply']
    rw [Nat.mul_succ, Function.iterate_add_apply, h2, ih]

private lemma birkhoffSum_swapExceedance_even {x₀ x₁ : X} (hne : x₀ ≠ x₁) (m : ℕ) :
    birkhoffSum (swapExceedanceMap x₀ x₁) (swapExceedanceObs x₀ x₁) (2 * m) x₁ = -(m : ℝ) := by
  induction m with
  | zero => simp [birkhoffSum_zero_apply]
  | succ m ih =>
    rw [Nat.mul_succ, birkhoffSum_add_right_apply, ih,
      iterate_two_mul_swapExceedanceMap x₀ x₁ m,
      birkhoffSum_succ_apply, birkhoffSum_one_apply, Function.iterate_one,
      swapExceedanceMap_apply_right, swapExceedanceObs_apply_right hne,
      swapExceedanceObs_apply_left]
    push_cast; ring

/-- Under `swapExceedanceMap x₀ x₁` and `swapExceedanceObs x₀ x₁`, the point $x_0$ belongs to
`maximalExceedanceSet` (witnessed at $n = 1$ where $S_1 f(x_0) = 1 > 0$). -/
theorem MeasureTheory.mem_maximalExceedanceSet_swapExceedance (x₀ x₁ : X) :
    x₀ ∈ maximalExceedanceSet (swapExceedanceMap x₀ x₁) (swapExceedanceObs x₀ x₁) :=
  ⟨1, le_rfl, by simp [birkhoffSum_one_apply]⟩

/-- For distinct points $x_0 \ne x_1$ in $X$, the point $x_1$ does not belong to
`maximalExceedanceSet (swapExceedanceMap x₀ x₁) (swapExceedanceObs x₀ x₁)` because every
positive-length Birkhoff sum along its alternating orbit is strictly negative. -/
theorem MeasureTheory.notMem_maximalExceedanceSet_swapExceedance {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    x₁ ∉ maximalExceedanceSet (swapExceedanceMap x₀ x₁) (swapExceedanceObs x₀ x₁) := by
  rintro ⟨n, hn1, hpos⟩
  have hneg : birkhoffSum (swapExceedanceMap x₀ x₁) (swapExceedanceObs x₀ x₁) n x₁ < 0 := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm1 : 1 ≤ m := by omega
      rw [birkhoffSum_swapExceedance_even hne m]
      linarith [show (0 : ℝ) < m from Nat.cast_pos.mpr hm1]
    · rw [birkhoffSum_succ_apply, birkhoffSum_swapExceedance_even hne m,
        iterate_two_mul_swapExceedanceMap x₀ x₁ m, swapExceedanceObs_apply_right hne]
      linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith

/-- For the constant observable $f_+ \equiv 1$ under any self-map $T : X \to X$, the maximal
exceedance set equals `Set.univ`. -/
@[simp]
theorem MeasureTheory.maximalExceedanceSet_const_one (T : X → X) :
    maximalExceedanceSet T (fun _ ↦ (1 : ℝ)) = Set.univ := by
  ext x; simp only [mem_maximalExceedanceSet_iff, mem_univ, iff_true]
  exact ⟨1, le_rfl, by simp [birkhoffSum_one_apply]⟩

/-- For the constant observable $f_- \equiv -1$ under any self-map $T : X \to X$, the maximal
exceedance set is empty. -/
@[simp]
theorem MeasureTheory.maximalExceedanceSet_const_neg_one (T : X → X) :
    maximalExceedanceSet T (fun _ ↦ (-1 : ℝ)) = ∅ := by
  ext x; simp only [mem_maximalExceedanceSet_iff, mem_empty_iff_false, iff_false, not_exists,
    not_and]; intro n hn1
  have hconst : ((fun _ : X ↦ (-1 : ℝ)) ∘ T) = fun _ : X ↦ (-1 : ℝ) := rfl
  rw [birkhoffSum_apply_of_comp_eq hconst n x, nsmul_eq_mul]
  linarith [show (0 : ℝ) < n from Nat.cast_pos.mpr hn1]

end SwapAndConstant

private lemma iterate_int_sub_one (k : ℕ) (z : ℤ) :
    ((fun w : ℤ ↦ w - 1)^[k]) z = z - k := by
  induction k generalizing z with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih]; push_cast; ring

/-- Positive separation witness on $\mathbb{Z}$: under the unit backward shift $z \mapsto z - 1$
and observable $z \mapsto (z : \mathbb{R})$, the point $1 \in \mathbb{Z}$ belongs to
`maximalExceedanceSet` (attained at $n = 1$). -/
theorem MeasureTheory.mem_maximalExceedanceSet_int_sub_one :
    (1 : ℤ) ∈ maximalExceedanceSet (fun z : ℤ ↦ z - 1) (fun z : ℤ ↦ (z : ℝ)) :=
  ⟨1, le_rfl, by simp [birkhoffSum_one_apply]⟩

/-- Negative separation witness on $\mathbb{Z}$: under the unit backward shift $z \mapsto z - 1$
and observable $z \mapsto (z : \mathbb{R})$, the point $0 \in \mathbb{Z}$ does not belong to
`maximalExceedanceSet` since its forward orbit stays nonpositive. -/
theorem MeasureTheory.notMem_maximalExceedanceSet_int_sub_one :
    (0 : ℤ) ∉ maximalExceedanceSet (fun z : ℤ ↦ z - 1) (fun z : ℤ ↦ (z : ℝ)) := by
  rintro ⟨n, -, hn⟩
  have hle : birkhoffSum (fun z : ℤ ↦ z - 1) (fun z : ℤ ↦ (z : ℝ)) n 0 ≤ 0 := by
    clear hn; induction n with
    | zero => simp [birkhoffSum_zero_apply]
    | succ k ih =>
      rw [birkhoffSum_succ_apply, iterate_int_sub_one]
      linarith [show ((0 - (k : ℤ) : ℤ) : ℝ) ≤ 0 by simp]
  linarith

/-- Nontrivial positive existential witness for `maximalExceedanceSet` on $\mathbb{Z}$. -/
theorem MeasureTheory.exists_nontrivial_mem_maximalExceedanceSet :
    ∃ (T : ℤ → ℤ) (f : ℤ → ℝ) (x : ℤ), Nontrivial ℤ ∧ x ∈ maximalExceedanceSet T f :=
  ⟨fun z ↦ z - 1, fun z ↦ (z : ℝ), 1, inferInstance, mem_maximalExceedanceSet_int_sub_one⟩

/-- Nontrivial negative existential witness for `maximalExceedanceSet` on $\mathbb{Z}$. -/
theorem MeasureTheory.exists_nontrivial_notMem_maximalExceedanceSet :
    ∃ (T : ℤ → ℤ) (f : ℤ → ℝ) (x : ℤ), Nontrivial ℤ ∧ x ∉ maximalExceedanceSet T f :=
  ⟨fun z ↦ z - 1, fun z ↦ (z : ℝ), 0, inferInstance, notMem_maximalExceedanceSet_int_sub_one⟩

end SeparationWitnesses

end

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Measure/ProbabilityMeasure/Coding.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

noncomputable section

open MeasureTheory MeasurableSpace

open scoped ENNReal

section

namespace TauCeti.MeasureTheory
end TauCeti.MeasureTheory
open TauCeti.MeasureTheory
section

variable {α : Type*} [MeasurableSpace α] [CountablyGenerated α]

/-- The countable index type used to code a probability measure: the set algebra generated by
Mathlib's chosen countable generating family for the measurable space. -/
abbrev TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex (α : Type*) [MeasurableSpace α] [CountablyGenerated α] :=
  {s : Set α // s ∈ generateSetAlgebra (countableGeneratingSet α)}

instance instCountableProbabilityMeasureCodeIndex : Countable (ProbabilityMeasureCodeIndex α) :=
  Set.Countable.to_subtype (countable_generateSetAlgebra countable_countableGeneratingSet)

/-- The measurable evaluation code of a probability measure on a countably generated space. -/
def TauCeti.MeasureTheory.probabilityMeasureCode (P : ProbabilityMeasure α) : ProbabilityMeasureCodeIndex α → ℝ≥0∞ :=
  fun s => (P : Measure α) s.1

/-- Evaluation of the probability-measure code. -/
@[simp]
theorem TauCeti.MeasureTheory.probabilityMeasureCode_apply (P : ProbabilityMeasure α)
    (s : ProbabilityMeasureCodeIndex α) :
    probabilityMeasureCode P s = (P : Measure α) s.1 :=
  (rfl)

/-- Every member of the coding set algebra is measurable. -/
theorem TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex (s : ProbabilityMeasureCodeIndex α) :
    MeasurableSet (s.1 : Set α) :=
  (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).le _
    (measurableSet_generateFrom s.2)

/-- The evaluation code is measurable into its countable product space. -/
theorem TauCeti.MeasureTheory.measurable_probabilityMeasureCode : Measurable (probabilityMeasureCode (α := α)) :=
  Measurable.of_eval fun s =>
    (Measure.measurable_coe (measurableSet_probabilityMeasureCodeIndex s)).comp
      measurable_subtype_coe

/-- The Giry measurable space on probability measures over a countably generated space is the
pullback of the product measurable space along the canonical evaluation code. -/
theorem TauCeti.MeasureTheory.measurableSpace_probabilityMeasure_eq_comap_probabilityMeasureCode :
    (inferInstance : MeasurableSpace (ProbabilityMeasure α)) =
      MeasurableSpace.comap (probabilityMeasureCode (α := α)) inferInstance := by
  refine le_antisymm ?_ measurable_probabilityMeasureCode.comap_le
  -- With the coded σ-algebra on the domain, the underlying measure is measurable by the
  -- π-system criterion on the generating set algebra; hence so is the identity into the
  -- Giry σ-algebra.
  have hmeasure : Measurable[MeasurableSpace.comap probabilityMeasureCode inferInstance]
      fun P : ProbabilityMeasure α => (P : Measure α) :=
    .measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).symm
      isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem
      fun s hs => by
        simpa only [Function.comp_def, probabilityMeasureCode_apply] using
          (measurable_pi_apply ⟨s, hs⟩).comp (comap_measurable probabilityMeasureCode)
  have hid : @Measurable (ProbabilityMeasure α) (ProbabilityMeasure α)
      (MeasurableSpace.comap probabilityMeasureCode inferInstance) inferInstance id :=
    hmeasure.subtype_mk
  simpa only [MeasurableSpace.comap_id] using hid.comap_le

/-- A measurable function of a probability measure into a nonempty standard Borel space factors
measurably through its canonical code. The extension away from codes of actual probability
measures is not specified. -/
theorem Measurable.exists_eq_measurable_comp_probabilityMeasureCode
    {γ : Type*} [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ]
    {F : ProbabilityMeasure α → γ} (hF : Measurable F) :
    ∃ G : (ProbabilityMeasureCodeIndex α → ℝ≥0∞) → γ,
      Measurable G ∧ F = G ∘ probabilityMeasureCode :=
  (hF.mono measurableSpace_probabilityMeasure_eq_comap_probabilityMeasureCode.le
    le_rfl).exists_eq_measurable_comp

/-- The evaluation code determines a probability measure on a countably generated space. -/
theorem TauCeti.MeasureTheory.probabilityMeasureCode_injective :
    Function.Injective (probabilityMeasureCode (α := α)) := fun P Q hPQ =>
  ProbabilityMeasure.toMeasure_injective <| ext_of_generate_finite _
    (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).symm
    isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem
    (fun s hs => congrFun hPQ ⟨s, hs⟩) (by simp)

end

end

end

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Measure/GiryMonad.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory.Measure

section RandomMeasures

variable {X : Type*} [MeasurableSpace X]

/-- The measurable space on measures is induced by the joint evaluation map on all
measurable sets. -/
theorem measurableSpace_eq_comap_eval :
    (Measure.instMeasurableSpace : MeasurableSpace (Measure X)) =
      MeasurableSpace.comap
        (fun (μ : Measure X) (A : {A : Set X // MeasurableSet A}) ↦ μ A.val)
        MeasurableSpace.pi := by
  let e : Measure X → ({A : Set X // MeasurableSet A} → ℝ≥0∞) := fun μ A ↦ μ A.val
  apply le_antisymm
  · have hid : Measurable[MeasurableSpace.comap e inferInstance]
        (id : Measure X → Measure X) :=
      measurable_of_measurable_coe _ fun A hA ↦
        (measurable_pi_apply (⟨A, hA⟩ : {A : Set X // MeasurableSet A})).comp
          (comap_measurable e)
    simpa only [MeasurableSpace.comap_id] using hid.comap_le
  · exact (Measurable.of_eval fun A ↦ measurable_coe A.property).comap_le

/-- A measure-valued map generates the same measurable space as its joint evaluations
on all measurable sets. No measurability assumption on the map is needed. -/
theorem measurableSpace_comap_eq_comap_eval {Ω : Type*} (N : Ω → Measure X) :
    MeasurableSpace.comap N inferInstance =
      MeasurableSpace.comap
        (fun ω (A : {A : Set X // MeasurableSet A}) ↦ N ω A.val)
        MeasurableSpace.pi := by
  rw [measurableSpace_eq_comap_eval, MeasurableSpace.comap_comp, Function.comp_def]

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure X}

/-- On any countable family of sets with finite average mass, almost every realization has finite
mass on every set in that family. -/
theorem ae_forall_measure_lt_top_of_bind [Countable ι]
    (hN : AEMeasurable N P) {s : ι → Set X}
    (hfinite : ∀ i, P.bind N (s i) < ∞) :
    ∀ᵐ ω ∂P, ∀ i, N ω (s i) < ∞ := by
  rw [ae_all_iff]
  intro i
  have hs := measurableSet_toMeasurable (P.bind N) (s i)
  have h : ∀ᵐ ω ∂P, N ω (toMeasurable (P.bind N) (s i)) < ∞ := by
    apply ae_lt_top' (f := fun ω => N ω (toMeasurable (P.bind N) (s i)))
      ((Measure.measurable_coe hs).comp_aemeasurable hN)
    rw [← bind_apply hs hN, measure_toMeasurable]
    exact (hfinite i).ne
  filter_upwards [h] with ω hω
  exact (measure_mono (subset_toMeasurable (P.bind N) (s i))).trans_lt hω

/-- A random measure whose average is sigma-finite is almost surely sigma-finite.
The sample measure need not be finite, and no topology on either space is needed. -/
theorem ae_sigmaFinite_of_bind (hN : AEMeasurable N P) [SigmaFinite (P.bind N)] :
    ∀ᵐ ω ∂P, SigmaFinite (N ω) := by
  filter_upwards [ae_forall_measure_lt_top_of_bind hN
    (measure_spanningSets_lt_top (P.bind N))]
    with ω hω
  let S : (N ω).FiniteSpanningSetsIn {s | MeasurableSet s} :=
    ⟨spanningSets (P.bind N), measurableSet_spanningSets (P.bind N), hω,
      iUnion_spanningSets (P.bind N)⟩
  exact S.sigmaFinite

/-- An almost-everywhere measurable random measure with sigma-finite average admits a
measurable version with sigma-finite values everywhere, without changing its law. -/
theorem exists_measurable_ae_eq_sigmaFinite_of_bind (hN : AEMeasurable N P)
    [SigmaFinite (P.bind N)] :
    ∃ M : Ω → Measure X, Measurable M ∧ M =ᵐ[P] N ∧ ∀ ω, SigmaFinite (M ω) := by
  classical
  let N' := hN.mk N
  have hm : Measurable N' := hN.measurable_mk
  have hbind : P.bind N' = P.bind N := bind_congr_right hN.ae_eq_mk.symm
  let s := spanningSets (P.bind N)
  let good := {ω | ∀ n, N' ω (s n) < ∞}
  have hs : ∀ n, MeasurableSet (s n) := measurableSet_spanningSets (P.bind N)
  have hgood : MeasurableSet good := by
    simp only [good, ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_lt
      ((Measure.measurable_coe (hs n)).comp hm) measurable_const
  have hae : ∀ᵐ ω ∂P, ω ∈ good :=
    ae_forall_measure_lt_top_of_bind hm.aemeasurable fun n => by
      rw [hbind]
      exact measure_spanningSets_lt_top (P.bind N) n
  refine ⟨good.indicator N', hm.indicator hgood, ?_, ?_⟩
  · filter_upwards [hae, hN.ae_eq_mk] with ω hω heq
    exact (indicator_of_mem hω N').trans heq.symm
  · intro ω
    by_cases hω : ω ∈ good
    · rw [indicator_of_mem hω]
      let S : (N' ω).FiniteSpanningSetsIn {s | MeasurableSet s} :=
        ⟨s, hs, hω, iUnion_spanningSets (P.bind N)⟩
      exact S.sigmaFinite
    · rw [indicator_of_notMem hω]
      infer_instance

end RandomMeasures

section OrderAndAdditivity

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- `Measure.join` is monotone in the measure on measures. -/
theorem join_mono {m₁ m₂ : Measure (Measure α)} (h : m₁ ≤ m₂) : m₁.join ≤ m₂.join :=
  le_iff.2 fun _ hs => by
    rw [join_apply hs, join_apply hs]
    exact lintegral_mono' h le_rfl

/-- `Measure.join` distributes over binary addition of measures. -/
@[simp]
theorem join_add (m₁ m₂ : Measure (Measure α)) : (m₁ + m₂).join = m₁.join + m₂.join := by
  ext s hs
  simp [hs]

/-- `Measure.bind` is monotone in both the mixing measure and the kernel family. -/
theorem bind_mono {μ ν : Measure α} {f g : α → Measure β} (hμν : μ ≤ ν)
    (hfg : ∀ᵐ x ∂μ, f x ≤ g x) (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    μ.bind f ≤ ν.bind g :=
  le_iff.2 fun s hs => by
    rw [bind_apply hs hf, bind_apply hs hg]
    exact (lintegral_mono_ae (hfg.mono fun _ hx => hx s)).trans (lintegral_mono' hμν le_rfl)

/-- `Measure.bind` is monotone in the mixing measure. -/
theorem bind_mono_left {μ ν : Measure α} {f : α → Measure β} (hf : AEMeasurable f ν) (h : μ ≤ ν) :
    μ.bind f ≤ ν.bind f :=
  bind_mono h (Filter.Eventually.of_forall fun _ => le_rfl) (hf.mono_measure h) hf

/-- `Measure.bind` distributes over binary addition in the mixing measure. -/
theorem bind_add {μ ν : Measure α} {f : α → Measure β} (hf : AEMeasurable f (μ + ν)) :
    (μ + ν).bind f = μ.bind f + ν.bind f := by
  ext s hs
  rw [bind_apply hs hf, add_apply,
    bind_apply hs (hf.mono_measure (Measure.le_add_right le_rfl)),
    bind_apply hs (hf.mono_measure (Measure.le_add_left le_rfl)), lintegral_add_measure]

/-- `Measure.bind` distributes over `Finset` sums in the mixing measure. -/
theorem bind_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure α) {f : α → Measure β}
    (hf : AEMeasurable f (∑ i ∈ s, μ i)) :
    (∑ i ∈ s, μ i).bind f = ∑ i ∈ s, (μ i).bind f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hf ⊢
    rw [bind_add hf, ih (hf.mono_measure (Measure.le_add_left le_rfl)), Finset.sum_insert ha]

/-- **Singleton lower bound for `Measure.bind`.** Restricting the mixture integral to a single
input point `x` bounds `(μ.bind f) s` below by `μ {x} * f x s`, without requiring `s` to be
measurable. -/
theorem singleton_mul_apply_le_bind_apply (μ : Measure α) {f : α → Measure β}
    (hf : AEMeasurable f μ) (x : α) {s : Set β} :
    μ {x} * f x s ≤ (μ.bind f) s := by
  by_cases hx : μ {x} = 0
  · simp [hx]
  · let g := hf.mk f
    have hg : Measurable g := hf.measurable_mk
    have hfx : f x = g x := by
      by_contra hne
      have hnull : μ {a | f a ≠ g a} = 0 := ae_iff.mp hf.ae_eq_mk
      exact hx (measure_mono_null (singleton_subset_iff.mpr hne) hnull)
    let t := toMeasurable (μ.bind g) s
    have ht : MeasurableSet t := measurableSet_toMeasurable (μ.bind g) s
    rw [bind_congr_right hf.ae_eq_mk, hfx]
    calc
      μ {x} * g x s ≤ μ {x} * g x t := by
        gcongr; exact subset_toMeasurable (μ.bind g) s
      _ = ∫⁻ a in {x}, g a t ∂μ := by
        rw [mul_comm]
        exact (lintegral_singleton' (f := fun a => g a t) ((measurable_coe ht).comp hg) x).symm
      _ ≤ ∫⁻ a, g a t ∂μ := setLIntegral_le_lintegral _ _
      _ = (μ.bind g) t := (bind_apply ht hg.aemeasurable).symm
      _ = (μ.bind g) s := measure_toMeasurable s

end OrderAndAdditivity

end MeasureTheory.Measure

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Order/SymmDiff.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

namespace TauCeti

open scoped symmDiff

variable {α : Type*} [GeneralizedCoheytingAlgebra α] {a b c : α}

/-- The symmetric difference of `a ⊓ b` with `c` lies below the supremum of the symmetric
differences of `a` and `b` with `c`. -/
theorem inf_symmDiff_le_symmDiff_sup_symmDiff : (a ⊓ b) ∆ c ≤ a ∆ c ⊔ b ∆ c := by
  rw [symmDiff_def, sdiff_inf]
  exact sup_le (le_sup_of_le_left <| le_sup_of_le_left <| sdiff_le_sdiff_right inf_le_left)
    (sup_le_sup le_sup_right le_sup_right)

end TauCeti

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/OuterMeasure/SymmDiff.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

open Filter MeasureTheory Set
open scoped ENNReal symmDiff Topology

namespace TauCeti.MeasureTheory

variable {Ω F : Type*} [FunLike F (Set Ω) ℝ≥0∞] [OuterMeasureClass F Ω] {μ : F}

/-- For sets of finite outer measure, the difference of their masses is bounded by the mass
of their symmetric difference. No measurability or additivity is needed.

This generalizes Mathlib's `MeasureTheory.abs_measureReal_sub_le_measureReal_symmDiff'`
and its finite-measure wrapper `MeasureTheory.abs_measureReal_sub_le_measureReal_symmDiff`. -/
theorem abs_toReal_sub_le_toReal_symmDiff {s t : Set Ω} (hs : μ s ≠ ∞) (ht : μ t ≠ ∞) :
    |(μ s).toReal - (μ t).toReal| ≤ (μ (s ∆ t)).toReal := by
  have hle (a b : Set Ω) (ha : μ a ≠ ∞) (hb : μ b ≠ ∞) :
      (μ a).toReal ≤ (μ (a ∆ b)).toReal + (μ b).toReal := by
    have hab : μ (a ∆ b) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ha, hb⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le a b))
    exact ENNReal.toReal_le_add
      ((measure_mono (le_symmDiff_sup_right a b)).trans (measure_union_le _ _)) hab hb
  have hst := hle s t hs ht
  have hts := hle t s ht hs
  rw [symmDiff_comm t s] at hts
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If the two symmetric differences with `s` have finite outer measure, the mass of `A ∩ B`
is within their summed symmetric-difference masses of the mass of `s`. When `s` has infinite
outer measure, so does `A ∩ B`, and both masses are the junk value `0`. -/
theorem abs_toReal_inter_sub_le_toReal_symmDiff_add {A B s : Set Ω}
    (hA : μ (A ∆ s) ≠ ∞) (hB : μ (B ∆ s) ≠ ∞) :
    |(μ (A ∩ B)).toReal - (μ s).toReal| ≤ (μ (A ∆ s)).toReal + (μ (B ∆ s)).toReal := by
  by_cases hs : μ s = ∞
  · have hsub : s ⊆ (A ∩ B) ∪ (A ∆ s) ∪ (B ∆ s) := by
      intro x hx
      by_cases hxA : x ∈ A
      · by_cases hxB : x ∈ B
        · exact .inl (.inl ⟨hxA, hxB⟩)
        · exact .inr (mem_symmDiff.2 (.inr ⟨hx, hxB⟩))
      · exact .inl (.inr (mem_symmDiff.2 (.inr ⟨hx, hxA⟩)))
    have hle : μ s ≤ μ (A ∩ B) + μ (A ∆ s) + μ (B ∆ s) :=
      (measure_mono hsub).trans <| (measure_union_le _ _).trans <|
        (add_le_add_left (measure_union_le _ _) _)
    have hinter : μ (A ∩ B) = ∞ := by
      by_contra h
      exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h, hA⟩, hB⟩ (top_le_iff.1 (hs ▸ hle))
    rw [hs, hinter]
    simp only [ENNReal.toReal_top, sub_self, abs_zero]
    positivity
  have hAfin : μ A ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hs⟩)
    ((measure_mono (le_symmDiff_sup_right A s)).trans (measure_union_le _ _))
  calc
    |(μ (A ∩ B)).toReal - (μ s).toReal| ≤ (μ ((A ∩ B) ∆ s)).toReal :=
      abs_toReal_sub_le_toReal_symmDiff
        (ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)) hs
    _ ≤ (μ (A ∆ s)).toReal + (μ (B ∆ s)).toReal :=
      ENNReal.toReal_le_add
        ((measure_mono inf_symmDiff_le_symmDiff_sup_symmDiff).trans (measure_union_le _ _)) hA hB

/-- If the sets `t i` eventually have mass `c` and converge to `s` in symmetric-difference mass,
then `s` has mass `c`. -/
theorem measure_eq_of_tendsto_measure_symmDiff {ι : Type*} {l : Filter ι} [l.NeBot]
    {t : ι → Set Ω} {s : Set Ω} {c : ℝ≥0∞} (ht : ∀ᶠ i in l, μ (t i) = c)
    (h : Tendsto (fun i ↦ μ (t i ∆ s)) l (𝓝 0)) : μ s = c := by
  have hle (a b : Set Ω) : μ a ≤ μ (a ∆ b) + μ b :=
    (measure_mono (le_symmDiff_sup_right a b)).trans (measure_union_le _ _)
  refine le_antisymm (ge_of_tendsto (by simpa using h.add_const c) (ht.mono fun i hi => ?_))
    (ge_of_tendsto (by simpa using h.add_const (μ s)) (ht.mono fun i hi => ?_))
  · rw [← hi, symmDiff_comm]
    exact hle s (t i)
  · rw [← hi]
    exact hle (t i) s

end TauCeti.MeasureTheory

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Algebra/Order/Ring/Abs.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

namespace TauCeti

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `|x y - q²| ≤ e (2q + e)` when `x` and `y` are each within `e` of `q ≥ 0`; neither `x` nor
`y` need be nonnegative. -/
theorem abs_mul_sub_mul_self_le {x y q e : R} (hx : |x - q| ≤ e) (hy : |y - q| ≤ e)
    (hq0 : 0 ≤ q) :
    |x * y - q * q| ≤ e * (2 * q + e) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hx
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg he he, mul_nonneg he hq0, hx'.1, hx'.2, hy'.1, hy'.2]

/-- `|a c - b d| ≤ |a - b| + |c - d|` when `|b| ≤ 1` and `|c| ≤ 1`. -/
theorem abs_mul_sub_mul_le {a b c d : R} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * c - b * d| ≤ |a - b| + |c - d| :=
  calc |a * c - b * d| = |(a - b) * c + b * (c - d)| := by ring_nf
    _ ≤ |a - b| * |c| + |b| * |c - d| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ |a - b| * 1 + 1 * |c - d| := by gcongr
    _ = |a - b| + |c - d| := by ring

/-- Replacing `b` by `c` inside `|a - d * b|` costs at most `|b - c|` when `|d| ≤ 1`. -/
theorem abs_sub_mul_le_of_abs_le_one {a b c d : R} (hd : |d| ≤ 1) :
    |a - d * c| ≤ |a - d * b| + |b - c| :=
  calc |a - d * c| = |(a - d * b) + d * (b - c)| := by congr 1; ring
    _ ≤ |a - d * b| + |d * (b - c)| := abs_add_le _ _
    _ ≤ |a - d * b| + |b - c| := by
      rw [abs_mul]
      exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hd) _

end TauCeti

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Measure/ZeroOne.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

noncomputable section

open MeasureTheory Set

open scoped ENNReal symmDiff

namespace TauCeti

namespace MeasureTheory

/-- Two approximants within `e ≤ 1` of `s` whose intersection mass factors force
`|μ s - (μ s)²| ≤ e (2 μ s + 3)`. -/
private theorem abs_toReal_sub_mul_self_le_of_symmDiff_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {t t' s : Set Ω} {e : ℝ} (he : e ≤ 1) (h1 : μ.real (symmDiff t s) ≤ e)
    (h2 : μ.real (symmDiff t' s) ≤ e)
    (hinter : μ.real (t ∩ t') = μ.real t * μ.real t') :
    |μ.real s - μ.real s * μ.real s| ≤ e * (2 * μ.real s + 3) := by
  have hbt : |μ.real t - μ.real s| ≤ e :=
    (abs_toReal_sub_le_toReal_symmDiff (measure_ne_top μ _) (measure_ne_top μ _)).trans h1
  have hbt' : |μ.real t' - μ.real s| ≤ e :=
    (abs_toReal_sub_le_toReal_symmDiff (measure_ne_top μ _) (measure_ne_top μ _)).trans h2
  have he0 : 0 ≤ e := (abs_nonneg _).trans hbt
  have hbi : |μ.real (t ∩ t') - μ.real s| ≤ 2 * e :=
    (abs_toReal_inter_sub_le_toReal_symmDiff_add
      (measure_ne_top μ _) (measure_ne_top μ _)).trans (by
        simpa only [Measure.real] using
          (calc
            μ.real (t ∆ s) + μ.real (t' ∆ s) ≤ e + e := add_le_add h1 h2
            _ = 2 * e := (two_mul e).symm))
  have hprod : |μ.real t * μ.real t' - μ.real s * μ.real s| ≤
      e * (2 * μ.real s + e) :=
    TauCeti.abs_mul_sub_mul_self_le hbt hbt' ENNReal.toReal_nonneg
  rw [hinter] at hbi
  have hsplit : μ.real s - μ.real s * μ.real s =
      (μ.real s - μ.real t * μ.real t') +
        (μ.real t * μ.real t' - μ.real s * μ.real s) := by ring
  calc |μ.real s - μ.real s * μ.real s|
      ≤ |μ.real s - μ.real t * μ.real t'| +
          |μ.real t * μ.real t' - μ.real s * μ.real s| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ 2 * e + e * (2 * μ.real s + e) := by rw [abs_sub_comm]; linarith
    _ ≤ e * (2 * μ.real s + 3) := by nlinarith [ENNReal.toReal_nonneg (a := μ s)]

/-- **Arbitrarily close factoring approximants force a zero-one set.** Suppose that for every
`ε > 0`, the set `s` is within `ε` in symmetric-difference measure of two sets `t` and `t'`
whose intersection mass factors. Then `s` has measure `0` or `1`.

The sets need not be measurable, and the approximants need not have the same measure; only the
displayed factorization of their intersection is used. -/
theorem measure_eq_zero_or_one_of_forall_exists_symmDiff_lt_inter_eq_mul {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {s : Set Ω}
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ t t' : Set Ω,
        μ.real (symmDiff t s) < ε ∧ μ.real (symmDiff t' s) < ε ∧
        μ.real (t ∩ t') = μ.real t * μ.real t') :
    μ s = 0 ∨ μ s = 1 := by
  have hsq : μ.real s = μ.real s * μ.real s := by
    by_contra hne
    set d : ℝ := |μ.real s - μ.real s * μ.real s| with hd
    have hd0 : 0 < d := hd ▸ abs_pos.mpr (sub_ne_zero.mpr hne)
    have hq0 : 0 ≤ μ.real s := ENNReal.toReal_nonneg
    -- an `ε` at most `1` and small enough that `ε (2 μ s + 3) < d`
    set e : ℝ := min 1 (d / (2 * (2 * μ.real s + 3)))
    have he0 : 0 < e := lt_min one_pos (by positivity)
    obtain ⟨t, t', h1, h2, hinter⟩ := happrox e he0
    have hfinal := abs_toReal_sub_mul_self_le_of_symmDiff_le (min_le_left _ _)
      h1.le h2.le hinter
    rw [← hd] at hfinal
    have hle : e * (2 * μ.real s + 3) ≤ d / 2 := by
      calc e * (2 * μ.real s + 3) ≤
          d / (2 * (2 * μ.real s + 3)) * (2 * μ.real s + 3) := by
            gcongr; exact min_le_right _ _
        _ = d / 2 := by field_simp
    linarith
  have hfin : μ s ≠ ∞ := measure_ne_top μ s
  have h01 : μ.real s = 0 ∨ μ.real s = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp hsq.symm
  rcases h01 with h0 | h1
  · exact Or.inl (((ENNReal.toReal_eq_zero_iff (μ s)).mp h0).resolve_right hfin)
  · exact Or.inr ((ENNReal.toReal_eq_one_iff (μ s)).mp h1)

/-- **A zero-one law is almost surely constant along a measurable map.** The pushforward of a
nonzero zero-one measure along `f` is again a zero-one probability measure; on a standard Borel
space it is therefore a Dirac mass at some `q`, and `f` equals `q` almost everywhere.

The carrier `Ω` needs no topological or Borel structure of its own, and `f` need only be
almost-everywhere measurable. -/
theorem IsZeroOneMeasure.exists_ae_eq_const {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [StandardBorelSpace β] {π : Measure Ω} [NeZero π] [MeasureTheory.IsZeroOneMeasure π]
    {f : Ω → β} (hf : AEMeasurable f π) :
    ∃ q : β, ∀ᵐ ω ∂π, f ω = q := by
  have : IsProbabilityMeasure π := by
    rcases IsZeroOrProbabilityMeasure.measure_univ (μ := π) with (h | h)
    · simp_all
    · exact ⟨h⟩
  have : MeasureTheory.IsZeroOneMeasure (π.map f) := {
    zero_one₀ := fun s hs => by
      rw [Measure.map_apply_of_aemeasurable hf hs]
      exact MeasureTheory.Measure.zero_one π (f ⁻¹' s) }
  obtain ⟨q, hq⟩ := MeasureTheory.IsZeroOneMeasure.exists_eq_dirac (μ := π.map f)
  refine ⟨q, ae_of_ae_map (p := fun y => y = q) hf ?_⟩
  rw [hq]
  simp

end MeasureTheory

end TauCeti

end
end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Measure/ProbabilityMeasure/Ext.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

noncomputable section

open MeasureTheory Set MeasurableSpace

open scoped ENNReal

section

namespace TauCeti.MeasureTheory
end TauCeti.MeasureTheory
open TauCeti.MeasureTheory
section

variable {α : Type*} [MeasurableSpace α]

/-- Random probability measures on a countably generated space are almost everywhere equal if
their masses on each fixed measurable set are almost everywhere equal. The base measure is
arbitrary, and neither random map needs to be measurable. -/
theorem MeasureTheory.ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] [CountablyGenerated α] {μ : Measure Ω}
    {ν ν' : Ω → ProbabilityMeasure α}
    (h : ∀ s : Set α, MeasurableSet s →
      (fun ω => (ν ω : Measure α) s) =ᵐ[μ] fun ω => (ν' ω : Measure α) s) :
    ν =ᵐ[μ] ν' := by
  have hall : ∀ᵐ ω ∂μ, ∀ s : ProbabilityMeasureCodeIndex α,
      probabilityMeasureCode (ν ω) s = probabilityMeasureCode (ν' ω) s :=
    ae_all_iff.mpr fun s => by
      simpa only [Filter.EventuallyEq, probabilityMeasureCode_apply] using
        h s.1 (measurableSet_probabilityMeasureCodeIndex s)
  filter_upwards [hall] with ω hω
  exact probabilityMeasureCode_injective (funext hω)

/-- The index type for the all-evaluations map: the measurable subsets of `α`. -/
private abbrev MeasIdx (α : Type*) [MeasurableSpace α] := {s : Set α // MeasurableSet s}

/-- The all-evaluations map, sending a probability measure to its vector of real-valued
measures of the measurable sets. -/
private def evalReal (P : ProbabilityMeasure α) : MeasIdx α → ℝ := fun s => (P s.1 : ℝ)

/-- Evaluating a probability measure at a fixed measurable set is measurable, as a real-valued
function of the measure. -/
theorem TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real {s : Set α} (hs : MeasurableSet s) :
    Measurable fun P : ProbabilityMeasure α => (P s : ℝ) :=
  -- the Giry σ-algebra is generated by the `ℝ≥0∞`-valued evaluations, and `toReal` is measurable
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe hs).comp measurable_subtype_coe)

/-- Evaluating a probability measure at a fixed measurable set is measurable, as an `ℝ≥0∞`-valued
function of the underlying measure. -/
theorem TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply {s : Set α} (hs : MeasurableSet s) :
    Measurable fun P : ProbabilityMeasure α => (P : Measure α) s :=
  (Measure.measurable_coe hs).comp measurable_subtype_coe

/-- Evaluating a probability measure at a fixed measurable set is measurable, in the
`((P : Measure α) s).toReal` form.

Stated separately from `measurable_probabilityMeasure_apply_real` so that consumers whose goal is
phrased through `Measure.toReal` need not cross the coercion themselves. -/
theorem TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal {s : Set α} (hs : MeasurableSet s) :
    Measurable fun P : ProbabilityMeasure α => ((P : Measure α) s).toReal :=
  -- The two spellings are the same function: `ProbabilityMeasure`'s coercion to a function is
  -- `fun s => ((P : Measure α) s).toNNReal` (`ProbabilityMeasure.coeFn_def`), and `ENNReal.toReal`
  -- is by definition `fun a => (a.toNNReal : ℝ)`, so both reduce to the same term
  -- `(((P : Measure α) s).toNNReal : ℝ)`.
  measurable_probabilityMeasure_apply_real hs

/-- A family of evaluations is measurable into the product. -/
theorem TauCeti.MeasureTheory.measurable_probabilityMeasure_eval_family {ι : Type*}
    (B : ι → Set α) (hB : ∀ i, MeasurableSet (B i)) :
    Measurable fun P : ProbabilityMeasure α => fun i => (P (B i) : ℝ) :=
  Measurable.of_eval fun i => measurable_probabilityMeasure_apply_real (hB i)

/-- The defining equation of `evalReal`, stated so that proofs about it cite the unfolding
explicitly rather than relying on definitional equality. -/
private theorem evalReal_apply (P : ProbabilityMeasure α) (s : MeasIdx α) :
    evalReal P s = (P s.1 : ℝ) := rfl

private theorem measurable_evalReal : Measurable (evalReal (α := α)) :=
  Measurable.of_eval fun s => by
    simpa only [evalReal_apply] using measurable_probabilityMeasure_apply_real s.2

/-- Expresses the `ℝ≥0∞`-valued evaluation `P ↦ (P : Measure α) s` as `ENNReal.ofReal` of its
real-valued counterpart `evalReal`. -/
private theorem coe_apply_eq_ofReal_evalReal (s : MeasIdx α) :
    (fun P : ProbabilityMeasure α => (P : Measure α) s.1)
      = fun P => ENNReal.ofReal (evalReal P s) := by
  funext P
  rw [evalReal, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  simp

/-- The σ-algebra on `ProbabilityMeasure α` is the pullback of the product σ-algebra along
`evalReal`. The real-valued evaluations generate the same σ-algebra as the `ℝ≥0∞`-valued ones
defining the Giry structure, since each is measurable in terms of the other. -/
private theorem measurableSpace_probabilityMeasure_eq_comap :
    (inferInstance : MeasurableSpace (ProbabilityMeasure α))
      = MeasurableSpace.comap (evalReal (α := α)) MeasurableSpace.pi := by
  refine le_antisymm ?_ measurable_evalReal.comap_le
  -- `ProbabilityMeasure α` is a subtype of `Measure α`, and its instance is
  -- `inferInstanceAs (MeasurableSpace (Subtype _))`, i.e. `Subtype.instMeasurableSpace`, which is
  -- itself `Measure.instMeasurableSpace.comap Subtype.val`. Neither is accompanied by an equation
  -- lemma in Mathlib, so the unfolding is available only definitionally; naming it as an explicit
  -- `rfl` confines that to one step and keeps the rest of the proof propositional.
  have hinst : (inferInstance : MeasurableSpace (ProbabilityMeasure α))
      = MeasurableSpace.comap Subtype.val Measure.instMeasurableSpace := rfl
  rw [hinst]
  rw [MeasureTheory.Measure.measurableSpace_eq_comap_eval,
    MeasurableSpace.comap_comp, MeasurableSpace.pi,
    MeasurableSpace.comap_iSup]
  refine iSup_le fun s => ?_
  rw [MeasurableSpace.comap_comp]
  refine (measurable_iff_comap_le (f := fun P : ProbabilityMeasure α => (P : Measure α) s.1)).1 ?_
  rw [coe_apply_eq_ofReal_evalReal]
  have hev : Measurable[MeasurableSpace.comap (evalReal (α := α)) MeasurableSpace.pi]
      (evalReal (α := α)) := Measurable.of_comap_le le_rfl
  exact ENNReal.measurable_ofReal.comp ((measurable_pi_apply s).comp hev)

/-- **Finite evaluation laws determine the measure.** Two measures on `ProbabilityMeasure α` are
equal as soon as, for every finite family `B` of measurable subsets of `α`, the pushforwards under
the evaluation map `P ↦ (P (B 0), …, P (B (n-1)))` agree.

Only `π₁` need be assumed finite: the `n = 0` instance of the hypothesis equates the total
masses. -/
theorem TauCeti.MeasureTheory.Measure.ext_of_forall_map_probabilityMeasure_eval_eq
    {π₁ π₂ : Measure (ProbabilityMeasure α)} [IsFiniteMeasure π₁]
    (h : ∀ (n : ℕ) (B : Fin n → Set α), (∀ i, MeasurableSet (B i)) →
      π₁.map (fun P => fun i => (P (B i) : ℝ))
        = π₂.map (fun P => fun i => (P (B i) : ℝ))) :
    π₁ = π₂ := by
  have key : π₁.map (evalReal (α := α)) = π₂.map (evalReal (α := α)) := by
    have : ∀ I : Finset (MeasIdx α),
        IsFiniteMeasure ((π₁.map (evalReal (α := α))).map I.restrict) :=
      fun I => Measure.isFiniteMeasure_map _ _
    -- Each finite restriction of the two pushforwards agrees, so both are projective limits of
    -- the same family and `IsProjectiveLimit.unique` finishes.
    have hstep : ∀ I : Finset (MeasIdx α),
        (π₂.map (evalReal (α := α))).map I.restrict
          = (π₁.map (evalReal (α := α))).map I.restrict := by
      intro I
      set e := I.equivFin
      set B : Fin I.card → Set α := fun j => ((e.symm j : MeasIdx α) : Set α) with hB
      have hBm : ∀ j, MeasurableSet (B j) := fun j => (e.symm j : MeasIdx α).2
      set Φ : (Fin I.card → ℝ) → (I → ℝ) := fun x i => x (e i) with hΦ
      have hΦm : Measurable Φ := Measurable.of_eval fun i => measurable_pi_apply _
      have hfam := measurable_probabilityMeasure_eval_family B hBm
      have hfun : I.restrict ∘ (evalReal (α := α))
          = Φ ∘ fun P : ProbabilityMeasure α => fun j => (P (B j) : ℝ) := by
        funext P i
        simp [Finset.restrict, evalReal, hΦ, hB]
      have hcomp : ∀ π : Measure (ProbabilityMeasure α),
          (π.map (evalReal (α := α))).map I.restrict
            = (π.map fun P : ProbabilityMeasure α => fun j => (P (B j) : ℝ)).map Φ := by
        intro π
        rw [Measure.map_map (Finset.measurable_restrict I) measurable_evalReal,
          Measure.map_map hΦm hfam, hfun]
      rw [hcomp, hcomp, h _ B hBm]
    exact (IsProjectiveLimit.unique
      (P := fun I => (π₁.map (evalReal (α := α))).map I.restrict) hstep fun _ => rfl).symm
  refine Measure.ext fun T hT => ?_
  obtain ⟨U, hU, rfl⟩ : ∃ U, MeasurableSet U ∧ (evalReal (α := α)) ⁻¹' U = T := by
    have hT' : MeasurableSet[MeasurableSpace.comap (evalReal (α := α)) MeasurableSpace.pi] T := by
      rwa [← measurableSpace_probabilityMeasure_eq_comap]
    exact MeasurableSpace.measurableSet_comap.1 hT'
  rw [← Measure.map_apply measurable_evalReal hU, ← Measure.map_apply measurable_evalReal hU, key]

/-- A nonzero zero-one law on `ProbabilityMeasure α` is a Dirac measure when the measurable
space on `α` is countably generated.

Mathlib's `IsZeroOneMeasure.exists_eq_dirac` applies to a standard Borel *carrier*. The Giry
measurable space on `ProbabilityMeasure α` is not currently equipped with such an instance, so we
instead embed it measurably and injectively into a countable product of `ℝ≥0∞`: evaluate a
probability measure on the countable set algebra generated by `countableGeneratingSet α`. The
pushforward is a zero-one probability measure on a standard Borel product, hence Dirac; injectivity
of the evaluation map then pulls that conclusion back. -/
theorem TauCeti.MeasureTheory.IsZeroOneMeasure.exists_eq_dirac_probabilityMeasure [CountablyGenerated α]
    {π : Measure (ProbabilityMeasure α)} [NeZero π] [IsZeroOneMeasure π] :
    ∃ P : ProbabilityMeasure α, π = Measure.dirac P := by
  let : IsProbabilityMeasure π := by
    rcases IsZeroOrProbabilityMeasure.measure_univ (μ := π) with (h | h)
    · simp_all
    · exact ⟨h⟩
  let : ∀ _ : ProbabilityMeasureCodeIndex α, StandardBorelSpace ℝ≥0∞ :=
    fun _ => standardBorel_of_polish
  obtain ⟨q, heq⟩ := IsZeroOneMeasure.exists_ae_eq_const (π := π)
    measurable_probabilityMeasureCode.aemeasurable
  obtain ⟨P, hP⟩ := heq.exists
  have hid : (id : ProbabilityMeasure α → ProbabilityMeasure α) =ᵐ[π] fun _ => P :=
    heq.mono fun Q hQ => probabilityMeasureCode_injective (hQ.trans hP.symm)
  refine ⟨P, ?_⟩
  calc
    π = π.map id := Measure.map_id.symm
    _ = π.map (fun _ => P) := Measure.map_congr hid
    _ = Measure.dirac P := by simp [Measure.map_const]

end

end

end
end
