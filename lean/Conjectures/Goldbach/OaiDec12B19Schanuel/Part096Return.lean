import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part091MarkingBound

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

private lemma pair_ite_congr {p q : Prop} {α : Type*} {x y : α}
    {d : Decidable p} {e : Decidable q} (h : p ↔ q) :
    @ite α p d x y = @ite α q e x y := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (mt h.mpr hp)]

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Diagonal
section

/-!
# Two-level scores

Bursts multiply the exceptional rows by `exp(S/temp)`, with a scalar
damping on all rows to recenter this operation as a matrix isomorphism.
If the fraction is `ρ`, centering costs `ρ*S`, and centered action costs
`|S|*sqrt(ρ*(1-ρ))` on cold modes.

We use the binary case also to scale the lower block of a shear exactly by
conjugation. This eases corestriction to the MatrixIso signature for shears.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}
variable {M : ThermalReg w}

/-- Two-level diagonal. -/
structure TwoLevel (M : ThermalReg w) where
  S : ℝ
  bad : ∀ i, Finset (M i)
  ρ : ℝ
  limit : Tendsto (fun i => ((bad i).card : ℝ) / M.dim i) w.U (𝓝 ρ)

namespace TwoLevel

variable (b : TwoLevel M)

lemma frac_nonneg : 0 ≤ b.ρ := by
  apply ge_of_tendsto' b.limit
  exact fun i => div_nonneg (Nat.cast_nonneg _) (M.dim_pos i).le

lemma frac_le : b.ρ ≤ 1 := by
  apply le_of_tendsto' b.limit
  exact fun i =>
    (div_le_one (M.dim_pos i)).mpr (Nat.cast_le.mpr (Finset.card_le_univ _))

def score (i : ι) (j : M i) : ℝ :=
  (if j ∈ b.bad i then b.S else 0) - b.S * b.ρ

open scoped BigOperators

lemma moment (f : ℝ → ℝ) :
    Tendsto (fun i => 𝔼 j, f (b.score i j)) w.U
      (𝓝 ((f (b.S - b.S*b.ρ) - f (0 - b.S*b.ρ))*b.ρ + f (0 - b.S*b.ρ))) := by
  let a := f (b.S - b.S*b.ρ)
  let d := f (0 - b.S*b.ρ)
  apply ((b.limit.const_mul (a - d)).add_const d).congr'
  apply Eventually.of_forall; intro i
  have exactEq : (fun j => f (b.score i j)) =
      fun j => (if j ∈ b.bad i then a - d else 0) + d := by
    ext j; unfold score; split
    · exact (sub_add_cancel a d).symm
    · exact (zero_add d).symm
  dsimp only
  rw [exactEq, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  unfold Presentation.Frame.dim
  ring

lemma variance :
    Tendsto (fun i => 𝔼 j, (b.score i j)^2) w.U
      (𝓝 (b.S ^ 2 * b.ρ * (1 - b.ρ))) := by
  have e := b.moment (· ^ 2)
  convert e using 2
  ring

lemma adm : MatrixIso.Admissible w.U.toFilter M.toFrame b.score where
  center := by
    convert b.moment (fun x => x) using 2
    ring
  bdd := ⟨_, b.variance.eventually (ge_mem_nhds (lt_add_one _))⟩

def gate (b : TwoLevel M) : (GateSystem.Gate M M) := MatrixIso.dial M b.adm

lemma gate_mat (i : ι) :
    b.gate.mat i = diagonal (fun j => (Real.exp (b.score i j/w.temp i) : ℂ)) := rfl

lemma gate_back (i : ι) :
    b.gate.back i = diagonal (fun j => (Real.exp (-b.score i j/w.temp i) : ℂ)) := rfl

lemma score_abs_le (i : ι) (j : M i) : |b.score i j| ≤ |b.S| := by
  have : |b.ρ| ≤ 1 := by simpa [abs_of_nonneg b.frac_nonneg] using b.frac_le
  have h : |1 - b.ρ| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨by linarith [b.frac_le], by linarith [b.frac_nonneg]⟩
  unfold score
  split
  · rw [← mul_one_sub, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  · rw [zero_sub, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) this

end TwoLevel

lemma bound_diagonal {m : ι → Type*} [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]
    {d : ∀ i, m i → ℂ} {r : ℝ}
    (h : ∀ᶠ i in w.U, ∀ j, ‖d i j‖ ≤ Real.exp (r/w.temp i)) :
    Bound w (fun i => diagonal (d i)) r := by
  apply bound_exp
  filter_upwards [h] with i hi
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)]
  exact hi

namespace TwoLevel

variable (b : TwoLevel M)

lemma bound_gate : Bound w b.gate.mat |b.S| := by
  apply bound_diagonal
  apply Eventually.of_forall; intro i j
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right (w.temp_pos i)).mpr
    ((le_abs_self _).trans (b.score_abs_le i j)))

lemma bound_back : Bound w b.gate.back |b.S| := by
  apply bound_diagonal
  apply Eventually.of_forall; intro i j
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right (w.temp_pos i)).mpr
    ((neg_le_abs _).trans (b.score_abs_le i j)))

end TwoLevel

/-- Half-boost the second binary letter, damping the first by the same amount. -/
def binaryScale (w : ThermalScale ι) (r : ℝ) : TwoLevel (ThermalReg.const w (Fin 2)) where
  S := r
  bad _ := {1}
  ρ := 1/2
  limit := by
    change Tendsto (fun _ => (({1} : Finset (Fin 2)).card : ℝ) / Fintype.card (Fin 2)) _ _
    simp

lemma binaryScale_score (w : ThermalScale ι) (r : ℝ) (i : ι) :
    (binaryScale w r).score i = ![-(r/2), r/2] := by
  ext j; change Fin 2 at j; fin_cases j <;> simp [binaryScale, TwoLevel.score] <;> ring

/-- Factor a bounded diagonal through a contraction, scalar gain
and two-level centered burst. On large indices only. -/
lemma TwoLevel.factor (b : TwoLevel M) (d : ∀ i, M i → ℂ)
    (h : ∀ᶠ i in w.U, ∀ j,
      ‖d i j‖ ≤ Real.exp ((if j ∈ b.bad i then b.S else 0) / w.temp i)) :
    ∃ c : ∀ i, M i → ℂ,
      (∀ i j, ‖c i j‖ ≤ 1) ∧
      ∀ᶠ i in w.U, diagonal (d i) =
        scale w (b.S*b.ρ) (fun i => diagonal (c i) * b.gate.mat i) i := by
  classical
  let vol (i : ι) (j : M i) : ℝ := if j ∈ b.bad i then b.S else 0
  let x (i : ι) (j : M i) : ℝ := Real.exp (vol i j / w.temp i)
  have pos (i : ι) (j : M i) : 0 < x i j := Real.exp_pos _
  let c (i : ι) (j : M i) := if ‖d i j‖ ≤ x i j then d i j / x i j else 0
  refine ⟨c, ?_, ?_⟩
  · intro i j
    unfold c; split
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (pos i j).le]
      exact (div_le_one (pos i j)).mpr ‹_›
    · simp
  filter_upwards [h] with i hi
  rw [scale, TwoLevel.gate_mat, diagonal_mul_diagonal]
  ext j k
  by_cases hj : j = k
  · subst k
    rw [diagonal_apply_eq, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, mul_left_comm,
      ← Complex.ofReal_mul, ← Real.exp_add, ← add_div, TwoLevel.score, add_sub_cancel]
    change _ = c i j * (x i j)
    rw [show c i j = d i j / x i j from ite_eq_left (hi j)]
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pos i j).ne')]
  · rw [diagonal_apply_ne _ hj, Matrix.smul_apply, diagonal_apply_ne _ hj, smul_zero]

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.ExceptionalRows
section

/-!
# Failure rows
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter MeasureTheory Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace Failure
open scoped Classical BigOperators

theorem bump {S : Set Circle} {b : ℝ} (hs : IsClosed S) (hb : circleMeasure.real S < b) :
    ∃ f : C(Circle, ℝ), (∀ z, (if z ∈ S then (1:ℝ) else 0) ≤ f z) ∧
      (∫ z, f z ∂circleMeasure) ≤ b := by
  have bp : 0 < b := lt_of_le_of_lt measureReal_nonneg hb
  obtain ⟨U, hU, hu, hb'⟩ := S.exists_isOpen_lt_of_lt (μ := circleMeasure)
    (ENNReal.ofReal b) (by
      rwa [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal bp.le])
  obtain ⟨f,h0,h1,hf⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl hs
    (disjoint_compl_left.mono_right hU)
  refine ⟨f, fun z => ?_, ?_⟩
  · split
    · exact (h1 ‹_›).ge
    · exact (hf _).1
  calc
    _ ≤ ∫ z, U.indicator (fun _ => (1:ℝ)) z ∂circleMeasure := by
      apply integral_mono (loop_integrable f.continuous)
        ((integrable_const _).indicator hu.measurableSet)
      intro z
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz]; exact (hf z).2
      · rw [indicator_of_notMem hz]; exact (h0 hz).le
    _ ≤ b := by
      rw [integral_indicator hu.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      apply le_of_lt
      rwa [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal bp.le] at hb'

variable {M : ThermalReg w}

def frac (bad : ∀ i, Finset (M i)) (i : ι) : ℝ :=
  (bad i).card / M.dim i

def limit (bad : ∀ i, Finset (M i)) : ℝ :=
  limUnder w.U (frac bad)

theorem tendsto (bad : ∀ i, Finset (M i)) :
    Tendsto (frac bad) w.U (𝓝 (limit bad)) := by
  obtain ⟨x,-,h⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).ultrafilter_le_nhds
    (w.U.map (frac bad)) (by
      rw [le_principal_iff]
      change ∀ᶠ i in w.U, frac bad i ∈ Icc 0 1
      refine .of_forall fun i => ?_
      unfold frac
      have hd := M.dim_pos i
      exact ⟨by positivity, (div_le_one hd).mpr (Nat.cast_le.mpr (Finset.card_le_univ _))⟩)
  have ht : Tendsto (frac bad) w.U (𝓝 x) := h
  rwa [limit, ht.limUnder_eq]

theorem nonneg (bad : ∀ i, Finset (M i)) : 0 ≤ limit bad :=
  ge_of_tendsto (tendsto bad) (.of_forall fun i => by
    unfold frac
    have hd := M.dim_pos i
    positivity)

theorem frac_expect (bad : ∀ i, Finset (M i)) (i) :
    (𝔼 k, if k ∈ bad i then (1:ℝ) else 0) = frac bad i := by
  simp [frac, Finset.expect, NNRat.smul_def, Frame.dim, div_eq_inv_mul]

variable {J : Type} [Finite J]

def badRows (p : ∀ i, M i → J) (S : J → Set Circle) (z : Circle) (i : ι) : Finset (M i) :=
  Finset.univ.filter fun k => z ∈ S (p i k)

omit [Finite J] in
theorem mem_badRows (p : ∀ i, M i → J) (S : J → Set Circle)
    (z : Circle) (i : ι) (k : M i) :
    k ∈ badRows p S z i ↔ z ∈ S (p i k) := by simp [badRows]

private theorem cheap_convex (b : ℝ) :
    Convex ℝ {f : C(Circle, ℝ) | (∫ z, f z ∂circleMeasure) ≤ b} := by
  intro f hf g hg s t hs ht hst
  simp only [mem_ofPred_eq, ContinuousMap.add_apply, ContinuousMap.smul_apply] at *
  rw [integral_add, integral_smul, integral_smul]
    <;> try exact loop_integrable (by fun_prop)
  exact (add_le_add (smul_le_smul_of_nonneg_left hf hs)
    (smul_le_smul_of_nonneg_left hg ht)).trans
      (by rw [← add_smul, hst, one_smul])

/-- One continuous majorant on the limiting bad-row fraction,
by taking an ultralimit of averages of bumps from a finite palette. -/
theorem majorant (p : ∀ i, M i → J) (S : J → Set Circle)
    (hS : ∀ j, IsClosed (S j))
    {b : ℝ} (hb : ∀ j, circleMeasure.real (S j) < b) :
    ∃ f : C(Circle, ℝ), (∀ z, limit (badRows p S z) ≤ f z) ∧
      (∫ z, f z ∂circleMeasure) ≤ b := by
  choose g hg hg' using fun j => bump (hS j) (hb j)
  let a (i) : C(Circle, ℝ) :=
    ∑ k, (M.dim i)⁻¹ • g (p i k)
  obtain ⟨f,hf,h⟩ := ((finite_range g).isCompact_convexHull ℝ).ultrafilter_le_nhds
    (w.U.map a) (by
      rw [le_principal_iff]
      change ∀ᶠ i in w.U, a i ∈ convexHull ℝ (range g)
      refine .of_forall fun i => ?_
      have hd := M.dim_pos i
      exact (convex_convexHull ..).sum_mem (fun _ _ => by positivity)
        (by simp [Frame.dim])
        (fun _ _ => subset_convexHull _ _ (mem_range_self _)))
  refine ⟨f,fun z => ?_, convexHull_min ?_ (cheap_convex _) hf⟩
  · have ht : Tendsto a w.U (𝓝 f) := h
    apply le_of_tendsto_of_tendsto' (tendsto (badRows p S z))
      ((continuous_eval_const z).tendsto _ |>.comp ht)
    intro i
    rw [← frac_expect]
    calc
      _ ≤ 𝔼 k, g (p i k) z := by
        apply Finset.expect_le_expect
        intro k _
        simp only [mem_badRows]
        exact hg (p i k) z
      _ = _ := by
        simp [a, Finset.expect, NNRat.smul_def, ContinuousMap.sum_apply, Frame.dim,
          Finset.mul_sum]
  · rintro _ ⟨j,rfl⟩
    exact hg' j

theorem integral_sqrt_le (f : C(Circle, ℝ)) (hf : ∀ z, 0 ≤ f z)
    {b : ℝ} (hb : 0 < b) (h : (∫ z, f z ∂circleMeasure) ≤ b) :
    (∫ z, Real.sqrt (f z) ∂circleMeasure) ≤ Real.sqrt b := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt b by positivity)
  calc
    _ = ∫ z, 2 * Real.sqrt b * Real.sqrt (f z) ∂circleMeasure :=
      (integral_const_mul ..).symm
    _ ≤ ∫ z, b + f z ∂circleMeasure := by
      apply integral_mono (loop_integrable (by fun_prop)) (loop_integrable (by fun_prop))
      intro z
      nlinarith only [sq_nonneg (Real.sqrt b - Real.sqrt (f z)),
        Real.sq_sqrt hb.le, Real.sq_sqrt (hf z)]
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (loop_integrable f.continuous), integral_const,
          probReal_univ, one_smul]
      nlinarith only [h, Real.sq_sqrt hb.le]

variable {X : ThermalReg w → Type*} [Wires X] [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)]
variable {cold : ∀ A, X A} {V : ThermalReg w}

/-- Estimate the cost of replacing boundary data by exact successful returns,
with fallback to common source data on failure. -/
theorem dist_paint (P : RowMaps cold)
    (p : ∀ i, M i → J) (S : J → Set Circle) (z : Circle) (x y : J → X V)
    {B τ : ℝ} (hb : 0 ≤ B) (ht : 0 ≤ τ)
    (good : ∀ j, z ∉ S j → dist (x j) (y j) ≤ τ)
    (bad : ∀ j, z ∈ S j → dist (x j) (y j) ≤ B) :
    dist (P.paint p x) (P.paint p y) ≤ τ + B * Real.sqrt (limit (badRows p S z)) := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ τ^2 + B^2 * limit (badRows p S z) := by
      apply le_of_tendsto_of_tendsto' (P.dist_paint_sq p x y)
        (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto (badRows p S z))))
      intro i
      rw [← frac_expect]
      calc
        _ ≤ 𝔼 k, (τ^2 +
            B^2 * (if k ∈ badRows p S z i then 1 else 0)) := by
          apply Finset.expect_le_expect
          intro k _
          simp only [mem_badRows]
          split
          · rw [mul_one]
            exact (pow_le_pow_left₀ dist_nonneg (bad _ ‹_›) _).trans (le_add_of_nonneg_left
              (sq_nonneg _))
          · rw [mul_zero,add_zero]
            exact pow_le_pow_left₀ dist_nonneg (good _ ‹_›) _
        _ = _ := by simp [Finset.expect_add_distrib, Finset.mul_expect]
    _ ≤ _ := by
      rw [add_sq, mul_pow, Real.sq_sqrt (nonneg _)]
      gcongr
      exact le_add_of_nonneg_right (by positivity)

end Failure
end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.BlockGates
section

/-!
# Two-way block gates for row painting

Two gates with common source and target define a gate on double columns,
controlling by a row bit. This includes gates made from diagonal scores;
the row-controlled gate needn't be tight.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open CAT Circuit Presentation Filter
open scoped Topology BigOperators Kronecker

universe u

variable {ι : Type} {w : ThermalScale ι} {X : ThermalReg w → Type u}

open scoped Matrix.Norms.L2Operator

namespace Switch

variable {A B C : ThermalReg w}

/-- The two-way block gate with the given matrices exists. -/
private def Pairable (g h : (GateSystem.Gate A B)) : Prop :=
  ∃ d : (GateSystem.Gate (GateSystem.pair (double w) A) (GateSystem.pair (double w) B)), ∀ i,
    d.mat i = rowBlockDiagonal ![g.mat i, h.mat i]

private theorem pairable_self (g : (GateSystem.Gate A B)) : Pairable g g := by
  refine ⟨(GateSystem.par idG g), fun i => ?_⟩
  refine (rowBlockDiagonal_const (g.mat i)).symm.trans (congrArg rowBlockDiagonal ?_)
  funext j
  fin_cases j <;> rfl

private theorem Pairable.seq {g h : (GateSystem.Gate A B)} {k l : (GateSystem.Gate B C)}
    (p : Pairable g h) (q : Pairable k l) :
    Pairable ((GateSystem.seq g k)) ((GateSystem.seq h l)) := by
  obtain ⟨d, hd⟩ := p
  obtain ⟨e, he⟩ := q
  refine ⟨(GateSystem.seq d e), fun i => ?_⟩
  rw [MatrixIso.mat_seq, hd, he, ← rowBlockDiagonal_mul]
  apply congrArg
  funext j
  fin_cases j <;> rfl

private def IsSmall (g : (GateSystem.Gate A B)) : Prop :=
  MatrixIso.Tight w.U w.temp g.mat ∧ MatrixIso.Tight w.U w.temp g.back

private theorem isSmall_id : IsSmall (idG : (GateSystem.Gate A A)) := by
  constructor <;>
    exact .of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun i => Matrix.l2_opNorm_one_le)

private theorem IsSmall.inv {g : (GateSystem.Gate A B)} (h : IsSmall g) : IsSmall (invG g) :=
  And.symm h

private theorem tight_seq {g : (GateSystem.Gate A B)} {h : (GateSystem.Gate B C)}
    (hg : MatrixIso.Tight w.U w.temp g.mat) (hh : MatrixIso.Tight w.U w.temp h.mat) :
    MatrixIso.Tight w.U w.temp ((GateSystem.seq g h)).mat := by
  intro ε hε
  filter_upwards [hg _ (half_pos hε), hh _ (half_pos hε)] with i gi hi
  refine (Matrix.l2_opNorm_mul ..).trans ?_
  refine (mul_le_mul hi gi (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← add_div, add_halves]

private theorem IsSmall.seq {g : (GateSystem.Gate A B)} {h : (GateSystem.Gate B C)} (hg : IsSmall g) (hh : IsSmall h) :
    IsSmall ((GateSystem.seq g h)) :=
  ⟨tight_seq hg.1 hh.1, tight_seq (g := invG h) (h := invG g) hh.2 hg.2⟩

private theorem tight_cross {g h : (GateSystem.Gate A B)}
    (hg : MatrixIso.Tight w.U w.temp g.mat) (hh : MatrixIso.Tight w.U w.temp h.mat) :
    MatrixIso.Tight (X := ((GateSystem.pair (double w) A)).toFrame) (Y := ((GateSystem.pair (double w) B)).toFrame)
      w.U w.temp (fun i => rowBlockDiagonal ![g.mat i, h.mat i]) := by
  intro ε hε
  filter_upwards [hg _ hε, hh _ hε] with i gi hi
  rw [l2_norm_rowBlockDiagonal]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro j
  fin_cases j
  · exact gi
  · exact hi

private theorem cross_forward (g h : (GateSystem.Gate A B)) (i : ι) :
    rowBlockDiagonal ![g.mat i, h.mat i] * rowBlockDiagonal ![g.back i, h.back i] = 1 := by
  rw [← rowBlockDiagonal_mul, ← rowBlockDiagonal_one]
  apply congrArg
  funext j
  fin_cases j
  · exact g.forward i
  · exact h.forward i

private theorem pairable_small {g h : (GateSystem.Gate A B)} (hg : IsSmall g) (hh : IsSmall h) :
    Pairable g h :=
  ⟨⟨_, _, MatrixIso.OK.tight (cross_forward g h) (cross_forward (invG g) (invG h))
    (tight_cross hg.1 hh.1) (tight_cross (g := invG g) (h := invG h) hg.2 hh.2)⟩, fun _ => rfl⟩

private def gated (s : ∀ i, A i → ℝ) (i) (k : Fin 2 × A i) : ℝ :=
  if k.1 = 0 then s i k.2 else 0

private theorem admissible_gated {s : ∀ i, A i → ℝ}
    (h : MatrixIso.Admissible w.U A.toFrame s) :
    MatrixIso.Admissible w.U ((GateSystem.pair (double w) A)).toFrame (gated s) := by
  constructor
  · change Tendsto (fun i => 𝔼 j : Fin 2 × A i, _) _ _
    simpa [← Finset.univ_product_univ, Finset.expect_product,
      show ∀ f : Fin 2 → ℝ, (𝔼 j, f j) = 2⁻¹ * (f 0 + f 1) from fun f => by
        simp [Finset.expect, Fin.sum_univ_two, NNRat.smul_def, mul_add],
      gated] using h.center.const_mul (2⁻¹)
  · obtain ⟨C, hC⟩ := h.bdd
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi
    change (𝔼 j : Fin 2 × A i, _) ≤ C
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_le Finset.univ_nonempty fun k _ => le_trans ?_ hi
    refine Finset.expect_le_expect fun j _ => ?_
    simp only [gated]
    split_ifs
    · exact le_rfl
    · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (s i j)

private theorem pairable_diag {s : ∀ i, A i → ℝ}
    (h : MatrixIso.Admissible w.U A.toFrame s) : Pairable (MatrixIso.dial A h) idG := by
  refine ⟨MatrixIso.dial _ (admissible_gated h), fun i => ?_⟩
  rw [MatrixIso.mat_dial, MatrixIso.mat_dial, MatrixIso.mat_idG]
  ext ⟨j, a⟩ ⟨k, b⟩
  rw [rowBlockDiagonal_apply]
  by_cases e : j = k
  · subst k
    fin_cases j <;>
      simp [MatrixIso.expDiag, Matrix.diagonal_apply, gated, Matrix.one_apply] <;>
      exact pair_ite_congr (by rw [Prod.mk.injEq]; simp)
  · simp [e, MatrixIso.expDiag, Matrix.diagonal_apply]
    exact fun h => e (congrArg Prod.fst h)

/-- Lifting a gate controlled on the first row block. In this lemma we only
ask that on the other block some tight gate acts. That way if the
construction temporarily visits other register types (of the right
cardinality), tight matches stack automatically there. -/
private theorem exists_small (g : (GateSystem.Gate A B)) :
    ∃ h, Pairable g h ∧ IsSmall h := by
  obtain ⟨M, N, hg⟩ := g
  rcases A with ⟨A⟩; rcases B with ⟨B⟩
  dsimp only at M N hg
  induction hg with
  | tight _ _ m n => exact ⟨_, pairable_self _, m, n⟩
  | diag h => exact ⟨idG, pairable_diag h, isSmall_id⟩
  | seq _ _ hp hq =>
    obtain ⟨p, pp, sp⟩ := hp
    obtain ⟨q, pq, sq⟩ := hq
    have t := pp.seq pq
    exact ⟨(GateSystem.seq p q), t, sp.seq sq⟩

private theorem pairable_id (g : (GateSystem.Gate A A)) : Pairable g idG := by
  obtain ⟨h, ph, sh⟩ := exists_small g
  have p := ph.seq (pairable_small isSmall_id sh.inv)
  rw [seq_id, self_seq_inv] at p
  exact p

private theorem pairable (g h : (GateSystem.Gate A B)) : Pairable g h := by
  have p := (pairable_id ((GateSystem.seq g (invG h)))).seq (pairable_self h)
  rw [Circuit.seq_assoc, inv_seq_self, seq_id, id_seq] at p
  exact p

end Switch

variable {A B : ThermalReg w}

/-- Matrix isomorphism with two diagonal blocks. -/
def door₂ (g h : (GateSystem.Gate A B)) : (GateSystem.Gate (GateSystem.pair (double w) A) (GateSystem.pair (double w) B)) :=
  (Switch.pairable g h).choose

@[simp]
theorem mat_door₂ (g h : (GateSystem.Gate A B)) (i) :
    (door₂ g h).mat i = rowBlockDiagonal ![g.mat i, h.mat i] :=
  (Switch.pairable g h).choose_spec _

theorem RowMaps.run_door₂ [Wires X] [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)]
    {cold : ∀ A, X A} (P : RowMaps cold)
    (g h : (GateSystem.Gate A B)) (x y : X A) :
    run (door₂ g h) (P.paste x y) = P.paste (run g x) (run h y) :=
  P.run_block_paste _ _ _ _ _ (.of_forall (mat_door₂ g h))

@[simp]
theorem back_door₂ (g h : (GateSystem.Gate A B)) (i) :
    (door₂ g h).back i = rowBlockDiagonal ![g.back i, h.back i] := by
  apply Eq.trans (Matrix.mul_one _).symm
  rw [← Switch.cross_forward g h i, ← mat_door₂,
    ← Matrix.mul_assoc, MatrixIso.backward, Matrix.one_mul]

theorem invG_door₂ (g h : (GateSystem.Gate A B)) :
    invG (door₂ g h) = door₂ (invG g) (invG h) :=
  MatrixIso.ext (by funext i; rw [MatrixIso.mat_invG, back_door₂, mat_door₂, MatrixIso.mat_invG, MatrixIso.mat_invG])

theorem door₂_self (g : (GateSystem.Gate A B)) : door₂ g g = (GateSystem.par idG g) := by
  apply MatrixIso.ext
  funext i
  rw [mat_door₂]
  refine Eq.trans ?_ (rowBlockDiagonal_const _)
  exact congrArg rowBlockDiagonal (funext fun j => by fin_cases j <;> rfl)

theorem seq_door₂ {C : ThermalReg w} (g h : (GateSystem.Gate A B)) (k l : (GateSystem.Gate B C)) :
    (GateSystem.seq (door₂ g h) (door₂ k l)) = door₂ ((GateSystem.seq g k)) ((GateSystem.seq h l)) := by
  apply MatrixIso.ext
  funext i
  rw [MatrixIso.mat_seq, mat_door₂, mat_door₂, mat_door₂, ← rowBlockDiagonal_mul]
  exact congrArg rowBlockDiagonal (funext fun j => by fin_cases j <;> rfl)

namespace RowMaps

variable [Wires X] [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)]
variable {cold : ∀ A, X A} (P : RowMaps cold)

theorem paste_paste (x : Fin 2 × Fin 2 → X A) :
    P.paste (P.paste (x (0, 0)) (x (0, 1))) (P.paste (x (1, 0)) (x (1, 1))) =
      run assocG (P.paint (M := (GateSystem.pair (double w) (double w))) (fun _ k => k) x) := by
  have h := P.paint_paint (M := double w) (N := double w)
    (fun _ k => k) (fun _ k => k) (fun a b => x (a, b))
  rw [P.paint_two, P.paint_two, P.paint_two] at h
  exact h

theorem run_perm_paste_paste (e : Equiv.Perm (Fin 2 × Fin 2))
    (x : Fin 2 × Fin 2 → X A) :
    run ((GateSystem.seq (invG assocG) (GateSystem.seq (GateSystem.par (MatrixIso.perm (fun _ => e)) idG) assocG)))
      (P.paste (P.paste (x (0, 0)) (x (0, 1))) (P.paste (x (1, 0)) (x (1, 1)))) =
    P.paste (P.paste (x (e.symm (0, 0))) (x (e.symm (0, 1))))
      (P.paste (x (e.symm (1, 0))) (x (e.symm (1, 1)))) := by
  rw [P.paste_paste x, run_seq, run_inv, run_seq, P.run_perm_paint,
    P.paste_paste (fun j => x (e.symm j)), P.paint_comp (f := e.symm)]

end RowMaps
end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.PermutationBound
section

/-!
# Bands made of permutations: a completely bounded estimate

If each block of A belongs to the span of a fixed number of
permutation matrices, can expand

  A = ∑ coeff g ⊗ perm g,   ‖coeff g‖ ≤ C ‖A‖,

with C depending only on that number, *not* on permutation degree or
even mode count. Indeed the coefficients can be computed by testing single
entry slices against a finite set of patterns. This uniformity is useful
for bounding leakage at anchors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)

variable {G : Type} [Fintype G]

open scoped Classical

private def incidence (S : Set (Set G)) : Matrix S G ℂ :=
  Matrix.of fun s g => if g ∈ s.val then 1 else 0

private lemma selector (S : Set (Set G)) :
    ∃ M : Matrix G S ℂ, ∀ v : G → ℂ,
      incidence S *ᵥ M *ᵥ incidence S *ᵥ v = incidence S *ᵥ v := by
  let f := (incidence S).mulVecLin
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    f.range_rangeRestrict
  obtain ⟨t, ht⟩ := s.exists_extend
  refine ⟨LinearMap.toMatrix' t, fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  have he : t (incidence S *ᵥ v) = s (f.rangeRestrict v) :=
    DFunLike.congr_fun ht (f.rangeRestrict v)
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict v))

/-- Uniform cost of spelling an operator in a permutation band. -/
theorem perm_coefficients (G : Type) [Fintype G] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Z m n : Type} [Fintype Z] [Fintype m] [Fintype n] [DecidableEq Z] [DecidableEq n]
        (p : G → Equiv.Perm Z)
        (A : Matrix (m × Z) (n × Z) ℂ),
        InBand (Submodule.span ℂ (range (fun g => (p g).pmat ℂ))) A →
        ∃ coeff : G → Matrix m n ℂ, (∀ g, ‖coeff g‖ ≤ C * ‖A‖) ∧
          A = ∑ g, coeff g ⊗ₖ (p g).pmat ℂ := by
  choose M hM using (fun S : Set (Set G) => selector S)
  obtain ⟨C, hC⟩ := (finite_range (fun t : Set (Set G) × G => ∑ s, ‖M t.1 t.2 s‖)).bddAbove
  refine ⟨max 1 C, le_max_left .., ?_⟩
  intro Z m n _ _ _ _ _ p A h
  let pattern := fun ab : Z × Z => { g | (p g).symm ab.1 = ab.2 }
  obtain ⟨S, hS⟩ : ∃ S, S = range pattern := ⟨_, rfl⟩
  let label (a b : Z) : S := ⟨pattern (a,b), hS.symm ▸ mem_range_self _⟩
  choose pair hp using (fun s : S => show s.val ∈ range pattern from hS ▸ s.property)
  let slice (s : S) := A.submatrix (fun i => (i,(pair s).1)) (fun j => (j,(pair s).2))
  let coeff (g : G) := ∑ s, M S g s • slice s
  refine ⟨coeff, ?_, ?_⟩
  · intro g
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ s, ‖M S g s‖ * ‖A‖ := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (l2_opNorm_submatrix_le
          (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.fst e) A) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ((hC (mem_range_self (S, g))).trans (le_max_right ..))
          (norm_nonneg _)
  ext ⟨i, a⟩ ⟨j, b⟩
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h i j)
  have ent (a b : Z) (g : G) :
      (p g).pmat ℂ a b = incidence S (label a b) g := by
    simp [Equiv.pmat_apply, incidence, label, pattern]
  have slicev (a b : Z) :
      A (i,a) (j,b) = (incidence S *ᵥ v) (label a b) := by
    simpa only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ent,
      submatrix_apply, mul_comm] using congrArg (fun M => M a b) hv.symm
  have ce (g : G) :
      coeff g i j = (M S *ᵥ incidence S *ᵥ v) g := by
    simp only [coeff, slice, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, submatrix_apply,
      slicev]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [show label _ _ = s from Subtype.ext (hp s)]
  rw [slicev, ← hM]
  simp only [Matrix.sum_apply, kroneckerMap_apply, ent, ce]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

variable {ι : Type} {w : ThermalScale ι}

theorem perm_coefficients_cloud (V M N : ThermalReg w) (p : G → ∀ i, Equiv.Perm (V i))
    (A : ∀ i, Matrix (M i × V i) (N i × V i) ℂ)
    (h : ∀ᶠ i in w.U, InBand (Submodule.span ℂ (range (fun g => (p g i).pmat ℂ))) (A i))
    {r : ℝ} (ha : Bound w A r) :
    ∃ coeff : G → ∀ i, Matrix (M i) (N i) ℂ, (∀ g, Bound w (coeff g) r) ∧
      ∀ᶠ i in w.U, A i = ∑ g, coeff g i ⊗ₖ (p g i).pmat ℂ := by
  obtain ⟨C,hC,go⟩ := perm_coefficients G
  obtain ⟨s, hs, ex⟩ := eventually_iff_exists_mem.mp
    (h.mono fun i hi => go (fun g => p g i) (A i) hi)
  choose! c hc using ex
  refine ⟨fun g i => c i g, fun g => ?_, ?_⟩
  · rw [← zero_add r]
    refine (bound_const w C).of_norm_le_mul ha ?_
    filter_upwards [hs] with i hi
    simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hC)] using (hc i hi).1 g
  · filter_upwards [hs] with i hi using (hc i hi).2

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Shear
section

/-!
# Shears as Doors and elementary laws

The shear of a moderate family has determinant one, but use something simpler
than treating general determinant-one gates. Tight shears are immediate.
Now conjugate by a two-level diagonal matrix. This has the advantage of giving the basic
`scale` effect too.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace Derive

open CAT OAI.Analysis.BlockShear

variable {E : ThermalSystem w} {A B : ThermalReg w}

def boost (A : ThermalReg w) (r : ℝ) : (GateSystem.Gate (GateSystem.pair (double w) A) (GateSystem.pair (double w) A)) :=
  (GateSystem.par ((binaryScale w r).gate) idG)

private lemma boost_mat (A : ThermalReg w) (r : ℝ) (i : ι) :
    (boost A r).mat i =
      diagonal (fun j => (Real.exp ((binaryScale w r).score i j.1 / w.temp i) : ℂ)) := by
  ext ⟨j, x⟩ ⟨k, y⟩
  simp [boost, TwoLevel.gate_mat, diagonal_apply, Matrix.one_apply, mul_ite,
    ← ite_and, and_comm]
  exact pair_ite_congr (by rw [Prod.mk.injEq])

lemma boost_lower (A : ThermalReg w) (r : ℝ) (f : PostMat A) (i : ι) :
    (boost A r).mat i * lower (f i) =
      lower (scale w r f i) * (boost A r).mat i := by
  rw [boost_mat, binaryScale_score]
  ext ⟨j, x⟩ ⟨k, y⟩
  change Fin 2 at j k
  rw [diagonal_mul, mul_diagonal]
  fin_cases j <;> fin_cases k <;>
    simp [lower, blocks_00, blocks_01, blocks_10, blocks_11, Matrix.one_apply, mul_ite, ite_mul, -Complex.ofReal_exp]

  rw [mul_comm (scale w r f i x y), scale, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← add_div,
    show -(r/2)+r = r/2 from by ring]

lemma lower_cost {f : PostMat A} (hf : Bound w f 0) :
    Bound w (fun i => lower (f i)) 0 := by
  simp only [lower_single]
  apply (bound_one w).add
  simpa only [zero_add] using (bound_const w (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ))).kronecker hf

def tightShear {f : PostMat A} (hf : Bound w f 0) : (GateSystem.Gate (GateSystem.pair (double w) A) (GateSystem.pair (double w) A)) where
  mat i := lower (f i)
  back i := lower (-f i)
  ok := .tight
    (fun _ => by rw [← lower_add, add_neg_cancel, lower_zero])
    (fun _ => by rw [← lower_add, neg_add_cancel, lower_zero])
    (lower_cost hf) (lower_cost hf.neg)

private lemma existsIso {f : PostMat A} (hf : Moderate w f) :
    ∃ g : (GateSystem.Gate (GateSystem.pair (double w) A) (GateSystem.pair (double w) A)), ∀ i, g.mat i = lower (f i) := by
  obtain ⟨r, hf⟩ := hf
  have hb : Bound w (scale w (-r) f) 0 := by simpa using hf.scale (-r)
  refine ⟨(GateSystem.seq ((invG (boost A r))) (GateSystem.seq (tightShear hb) (boost A r))), fun i => ?_⟩
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_invG]
  change _ * lower _ * _ = _
  rw [boost_lower, scale_scale, add_neg_cancel, scale_zero, Matrix.mul_assoc,
    MatrixIso.forward, Matrix.mul_one]

lemma matrix (A : ThermalReg w) {f : PostMat A} (hf : Moderate w f) (i : ι) :
    (shear A f).mat i = lower (f i) := by
  rw [shear, dite_eq_left (And.intro hf (existsIso hf))]
  exact Classical.choose_spec (existsIso hf) i

lemma boost_shear (A : ThermalReg w) {f : PostMat A} (hf : Moderate w f) (r : ℝ) :
    (GateSystem.seq (shear A f) (boost A r)) = (GateSystem.seq (boost A r) (shear A (scale w r f))) := by
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, matrix A hf, matrix A (hf.scale r), boost_lower]

lemma mul_shear (A : ThermalReg w) {f g : PostMat A} (hf : Moderate w f)
    (hg : Moderate w g) :
    (GateSystem.seq (shear A g) (shear A f)) = shear A (fun i => f i + g i) := by
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_seq, matrix A hf, matrix A hg, matrix A (hf.add hg), lower_add]

lemma shear_zero (A : ThermalReg w) : shear A (fun _ => 0) = idG := by
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_idG, matrix A (moderate_zero w), lower_zero]

/-! ## Gate displacements -/

def cost (g : (GateSystem.Gate A A)) (x : E A) : ℝ := dist x (run g x)

lemma cost_conj (g : (GateSystem.Gate A A)) (h : (GateSystem.Gate B B)) (s : (GateSystem.Gate A B))
    (hh : (GateSystem.seq g s) = (GateSystem.seq s h)) (x : E A) :
    cost h (run s x) = cost g x := by
  rw [cost, cost, ← run_seq, ← hh, run_seq, dist_run]

lemma cost_inv (g : (GateSystem.Gate A A)) (x : E A) :
    cost (invG g) x = cost g x := by
  rw [cost, ← dist_run g, run_inv', dist_comm]
  rfl

lemma cost_lip (g : (GateSystem.Gate A A)) (x y : E A) :
    cost g x ≤ cost g y + 2 * dist x y := by
  unfold cost
  calc
    _ ≤ dist x y + dist y (run g y) + dist (run g y) (run g x) :=
      dist_triangle4 ..
    _ = _ := by rw [dist_run, dist_comm y x]; ring

lemma cost_seq (g h : (GateSystem.Gate A A)) (x : E A) :
    cost ((GateSystem.seq g h)) x ≤ cost h x + cost g x := by
  rw [cost, run_seq, cost, cost, ← dist_run h x (run g x)]
  exact dist_triangle ..

variable (P : RowMaps E.cold)

lemma cost_shear (x y : E A) (f : PostMat A) :
    cost (shear A f) (P.paste x y) = P.leak x y f := rfl

lemma nonneg (x y : E A) (f : PostMat A) :
    0 ≤ P.leak x y f := dist_nonneg

lemma lip (x y x' y' : E A) (f : PostMat A) :
    P.leak x y f ≤ P.leak x' y' f + 2 * max (dist x x') (dist y y') :=
  (cost_lip (shear A f) (P.paste x y) (P.paste x' y')).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.dist_paste_le ..) (by norm_num)))

lemma fallback (x y : E A) {f : PostMat A} (hf : ¬ Moderate w f) :
    P.leak x y f = 0 := by
  rw [RowMaps.leak, shear, dite_eq_right (mt And.left hf), run_id, dist_self]

lemma congr (x y : E A) {f g : PostMat A} (h : ∀ᶠ i in w.U, f i = g i) :
    P.leak x y f = P.leak x y g := by
  by_cases hf : Moderate w f
  · unfold RowMaps.leak
    apply congrArg _
    apply E.run_congr
    filter_upwards [h] with i hi
    rw [matrix A hf, matrix A (hf.congr h), hi]
  · rw [fallback P x y hf, fallback P x y (mt (fun hg => hg.congr (h.mono fun _ e => e.symm)) hf)]

lemma zero (x y : E A) :
    P.leak x y (fun _ => 0) = 0 := by
  rw [RowMaps.leak, shear_zero, run_id, dist_self]

lemma add (x y : E A) {f g : PostMat A} (hf : Moderate w f) (hg : Moderate w g) :
    P.leak x y (fun i => f i + g i) ≤ P.leak x y f + P.leak x y g := by
  rw [← cost_shear, ← mul_shear A hf hg]
  exact cost_seq ..

lemma neg (x y : E A) (f : PostMat A) :
    P.leak x y (fun i => -f i) = P.leak x y f := by
  by_cases hf : Moderate w f
  · rw [RowMaps.leak, ← dist_run (shear A f), ← run_seq,
      mul_shear A hf hf.neg]
    simp only [add_neg_cancel, shear_zero]
    rw [RowMaps.leak, dist_comm, run_id]
  · have hn : ¬ Moderate w (fun i => -f i) := fun h => hf (by simpa using h.neg)
    rw [fallback P x y hn, fallback P x y hf]

lemma paste_chord (x y x' y' : E A) (t : unitInterval) :
    P.paste (chord x x' t) (chord y y' t) = chord (P.paste x y) (P.paste x' y') t := by
  have ht : 0 ≤ 1 - (t:ℝ) := sub_nonneg.mpr t.prop.2
  apply eq_chord
  · refine le_of_sq_le_sq ?_ (mul_nonneg t.prop.1 dist_nonneg)
    rw [P.dist_paste_sq, mul_pow, P.dist_paste_sq, dist_chord_left, dist_chord_left]
    exact le_of_eq (by ring)
  · refine le_of_sq_le_sq ?_ (mul_nonneg ht dist_nonneg)
    rw [P.dist_paste_sq, mul_pow, P.dist_paste_sq, dist_chord_right, dist_chord_right]
    exact le_of_eq (by ring)

lemma chord_leak (x y x' y' : E A) (f : PostMat A) (t : unitInterval) :
    P.leak (CAT.chord x x' t) (CAT.chord y y' t) f ≤
      (1 - (t:ℝ)) * P.leak x y f + (t:ℝ) * P.leak x' y' f := by
  unfold RowMaps.leak
  rw [paste_chord, (isometry_run _).map_chord]
  exact dist_chord_le ..

lemma boost_cost (x y : E A) (r : ℝ) :
    cost (boost A r) (P.paste x y) ≤ |r| / 2 := by
  have hs : (cost (boost A r) (P.paste x y)) ^ 2 = r^2 * (1/2) * (1 - 1/2) := by
    let p (i : ι) : double w i → Fin 2 := id
    let s : Fin 2 → ℝ := ![-(r/2), r/2]
    have he : (binaryScale w r).score = fun i j => s (p i j) :=
      funext fun i => binaryScale_score w r i
    refine tendsto_nhds_unique (P.dist_dial_paint_sq p s (binaryScale w r).gate ?_ ![x,y]) ?_
    · rw [← he]
      exact .of_forall fun _ => rfl
    · have h := (binaryScale w r).variance
      rw [he] at h
      exact h
  apply le_of_sq_le_sq _ (by positivity)
  rw [hs, div_pow, sq_abs]
  exact le_of_eq (by ring)

lemma scale_leak (x y : E A) {f : PostMat A} (hf : Moderate w f) (r : ℝ) :
    P.leak x y (scale w r f) ≤ P.leak x y f + |r| := by
  rw [← cost_shear, ← cost_shear]
  apply (cost_lip _ _ (run (boost A r) (P.paste x y))).trans
  rw [cost_conj _ _ _ (boost_shear A hf r)]
  refine add_le_add le_rfl ?_
  change 2 * cost _ _ ≤ _
  linarith [boost_cost P x y r]

lemma par (x y : E A) (z : E B) {f : PostMat A} (hf : Moderate w f) :
    P.leak ((Wiring.pack x z)) ((Wiring.pack y z)) (fun i => f i ⊗ₖ (1 : Matrix (B i) (B i) ℂ)) =
      P.leak x y f := by
  rw [← cost_shear, P.paste_pack, cost_conj ((GateSystem.par (shear A f) idG))]
  · rw [cost, run_par, run_id, dist_pack_right]
    rfl
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_assocG, MatrixIso.mat_par, MatrixIso.mat_idG,
      matrix A hf, matrix ((GateSystem.pair A B)) (hf.kronecker (moderate_one w (N := B))),
      Equiv.pmat_mul, Equiv.mul_pmat]
  ext ⟨j, a, b⟩ ⟨⟨k, a'⟩, b'⟩
  change Fin 2 at j k
  fin_cases j <;> fin_cases k <;>
    simp [lower, blocks_00, blocks_01, blocks_10, blocks_11, Matrix.one_apply, ← ite_and, and_comm] <;>
    rw [Equiv.prodAssoc_apply] <;>
    simp [blocks_00, blocks_01, blocks_10, blocks_11, Matrix.one_apply, ← ite_and, and_comm]

lemma cold [TightFix E] (A : ThermalReg w) {f : PostMat A} (hf : Bound w f 0) :
    P.leak (E.cold A) (E.cold A) f = 0 := by
  have h : shear A f = tightShear hf :=
    MatrixIso.ext (funext (matrix A hf.moderate))
  rw [RowMaps.leak, h, P.paste_self, E.pack_cold, TightFix.run_tight]
  · exact dist_self _
  · exact lower_cost hf
  · exact lower_cost hf.neg

lemma mode [TightFix E] (M : ThermalReg w) (x : E A) {f : PostMat M}
    (hf : Bound w f 0) :
    P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) x))
      (fun i => f i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) = 0 :=
  (par P _ _ x hf.moderate).trans (cold P M hf)

private lemma cost_two {c : ι → ℂ} (hc : Bound w c 0) :
    Bound w (fun i => !![1, 0; c i, 1]) 0 := by
  let k : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  have hk := hc.smul (bound_const w k)
  rw [add_zero] at hk
  refine ((bound_one w).add hk).congr (.of_forall fun i => ?_)
  ext a b
  fin_cases a <;> fin_cases b <;> simp [k]

private def shot {c : ι → ℂ} (hc : Bound w c 0) : (GateSystem.Gate (double w) (double w)) where
  mat i := !![1, 0; c i, 1]
  back i := !![1, 0; -c i, 1]
  ok := .tight
    (fun _ => by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (fun _ => by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (cost_two hc) (cost_two hc.neg)

private lemma shear_shot (A : ThermalReg w) {c : ι → ℂ} (hc : Bound w c 0) :
    shear A (fun i => c i • 1) = (GateSystem.par (shot hc) idG) := by
  apply MatrixIso.ext; funext i
  rw [matrix A (hc.smul (bound_one w (N := A))).moderate, MatrixIso.mat_par, MatrixIso.mat_idG]
  ext ⟨j, a⟩ ⟨k, a'⟩
  change Fin 2 at j k
  fin_cases j <;> fin_cases k <;>
    simp [shot, lower, blocks_00, blocks_01, blocks_10, blocks_11]

lemma one [TightFix E] (x : E A) : P.leak x x (fun _ => 1) = 0 := by
  have hc := bound_const w (1 : ℂ)
  have h : shear A (fun _ => 1) = (GateSystem.par (shot hc) idG) := by
    simpa only [one_smul] using (shear_shot A hc)
  rw [RowMaps.leak, P.paste_self, h, run_par, run_id,
    TightFix.run_tight (shot hc) (cost_two hc) (cost_two hc.neg)]
  exact dist_self _

lemma fee {fee : ∀ {A}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) (x y : E A) {t : ℝ} (ht : 0 ≤ t) :
    P.leak x y (Leakage.scale w (-t) (fun _ => 1)) ≤ 2 * fee x y t := by
  have hc := (bound_rate w (-t)).mono (neg_nonpos.mpr ht)
  unfold RowMaps.leak
  have h : shear A (scale w (-t) (fun _ => 1)) = (GateSystem.par (shot hc) idG) :=
    shear_shot A hc
  rw [h]
  exact tail.shear _ _ ht _ (.of_forall fun _ => rfl)

end Derive

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Estimates
section

/-!
# Basic estimates for leakage

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

variable [ShearLaws] {E : ThermalSystem w} {V M : ThermalReg w}
variable (P : RowMaps E.cold)

theorem null_sums (x y : E V) {J : Type} (f : J → PostMat V)
    (hf : ∀ j, Bound w (f j) 0)
    (h : ∀ j, P.leak x y (f j) = 0) (s : Finset J) :
    P.leak x y (fun i => ∑ j ∈ s, f j i) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, P.law.zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    apply le_antisymm _ (P.law.nonneg ..)
    refine (P.law.add x y (hf a).moderate (bound_sum s f (fun j _ => hf j)).moderate).trans ?_
    rw [ih, h a, add_zero]

theorem null_perm [TightFix E] (x : E V)
    (p : ∀ i, Equiv.Perm (V i)) (hp : run (MatrixIso.perm p) x = x)
    {f : PostMat M} (hf : Bound w f 0) :
    P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) x)) (fun i => f i ⊗ₖ (p i).pmat ℂ) = 0 := by
  let t : (GateSystem.Gate (GateSystem.pair M V) (GateSystem.pair M V)) := (GateSystem.par idG (MatrixIso.perm p))
  have ht : Moderate w t.mat := ((bound_one w).kronecker (bound_pmat w p)).moderate
  let g : PostMat ((GateSystem.pair M V)) := fun i => f i ⊗ₖ (1 : Matrix (V i) (V i) ℂ)
  have hg : Moderate w g := (hf.kronecker (bound_one w)).moderate
  have e := P.law.pre t ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) x)) ht hg
  have ht' : run t ((Wiring.pack (E.cold M) x)) = (Wiring.pack (E.cold M) x) := by unfold t; rw [run_par, run_id, hp]
  rw [ht'] at e
  refine Eq.trans ?_ (e.trans (P.law.mode M x hf))
  apply P.law.congr
  refine .of_forall fun i => ?_
  dsimp [t,g]
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

section

variable {band : ∀ i, Band (V i)} {o : E V}
variable {fee : ∀ {A}, E A → E A → ℝ → ℝ}

/-- A fee applies with any number of parallel modes. -/
theorem mode_fee (tail : P.Tailed fee) (x y : E V) (M : ThermalReg w)
    {t : ℝ} (ht : 0 ≤ t) :
    P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) y))
      (scale w (-t) (fun _ => 1)) ≤ 2 * fee x y t := by
  have e := P.law.par' (E.cold M) x y ((moderate_one w).scale (-t))
  refine le_trans (le_of_eq (Eq.trans ?_ e)) (P.law.fee tail x y ht)
  apply P.law.congr
  refine .of_forall fun i => ?_
  rw [scale, scale, kronecker_smul, one_kronecker_one]

/-- Endpoint transfer from the safe anchor at extra attenuation. -/
theorem transfer (tail : P.Tailed fee) (safe : P.BandInvariant band o)
    (x : E V) {t ζ : ℝ} (ht : 0 ≤ t) (hζ : 0 ≤ ζ)
    (h : max (fee x o t) (fee o x t) ≤ ζ)
    {A : PostMat ((GateSystem.pair M V))} (hb : Bound w A 0)
    (hm : ∀ᶠ i in w.U, InBand (band i) (A i)) :
    P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) x)) (scale w (-(2*t)) A) ≤ 1000*ζ := by
  let X := (Wiring.pack (E.cold M) x)
  let O := (Wiring.pack (E.cold M) o)
  let B : PostMat ((GateSystem.pair M V)) := scale w (-t) (fun _ => 1)
  have hB : Moderate w B := (moderate_one w).scale (-t)
  have e : scale w (-(2*t)) A = (fun i => B i * A i * B i) := by
    rw [show -(2*t) = (-t) + (-t) by ring, ← scale_scale]
    funext i
    dsimp [B,scale]
    rw [smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one]
  rw [e]
  have hX : P.leak X O B ≤ 2*ζ :=
    (mode_fee P tail x o M ht).trans (by gcongr; exact (max_le_iff.mp h).1)
  have hO : P.leak O X B ≤ 2*ζ :=
    (mode_fee P tail o x M ht).trans (by gcongr; exact (max_le_iff.mp h).2)
  refine (P.law.mul X O X (hB.mmul hb.moderate) hB).trans ?_
  have hz : P.leak O O A = 0 := safe M A hb hm
  linarith only [hz, hX, hO, hζ, P.law.mul O O X hB hb.moderate]

/-- Uniform diagonal resize allowance; all rows. -/
theorem diag_all [TightFix E] [HasHol E]
    (x y : E V) {A : PostMat ((GateSystem.pair M V))} (ha : Moderate w A)
    {S : ℝ} (hS : 0 ≤ S)
    (d : ∀ i, M i → ℂ)
    (hd : ∀ᶠ i in w.U, ∀ j, ‖d i j‖ ≤ Real.exp (S / w.temp i)) :
    P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) y))
      (fun i => (diagonal (d i) ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i)
      ≤ P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) y)) A + 4 * S := by
  have ht : Tendsto (Failure.frac (M := M) (fun _ => Finset.univ)) w.U (𝓝 1) := by
    refine tendsto_const_nhds.congr fun i => ?_
    unfold Failure.frac
    rw [Finset.card_univ, ← Frame.dim, div_self (M.dim_pos _).ne']
  simpa using P.law.diag ((Wiring.pack (E.cold M) x)) y ha S _ 1 hS ht d (by simpa using hd)

/-- Suppress discrepancy on a few rows by transferring to the safe anchor
at greater attenuation and restoring only the affected rows. -/
theorem few_rows [TightFix E] [HasHol E] (tail : P.Tailed fee)
    (safe : P.BandInvariant band o)
    (x : E V) {T ζ : ℝ} (hT : 0 ≤ T) (hζ : 0 ≤ ζ)
    (h : max (fee x o T) (fee o x T) ≤ ζ)
    {A : PostMat ((GateSystem.pair M V))} (hb : Bound w A 0)
    (hm : ∀ᶠ i in w.U, InBand (band i) (A i))
    (bad : ∀ i, Finset (M i))
    (hz : ∀ᶠ i in w.U, ∀ k ∉ bad i, ∀ a b, A i (k,a) b = 0) :
    P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) x)) A ≤
      1000*ζ + 8*T*Real.sqrt (Failure.limit bad) := by
  let B := scale w (-(2*T)) A
  let d (i) (k : M i) : ℂ := Real.exp ((if k ∈ bad i then 2*T else 0)/w.temp i)
  have hB : Moderate w B := hb.moderate.scale _
  have ht := transfer P tail safe x hT hζ h hb hm
  change P.leak _ _ B ≤ _ at ht
  have hp := P.law.diag ((Wiring.pack (E.cold M) x)) x hB (2*T) bad _ (by positivity)
    (Failure.tendsto bad) d (.of_forall fun i k => by simp [d,-Complex.ofReal_exp])
  refine le_trans (le_of_eq ?_) (hp.trans (by linarith only [ht]))
  apply P.law.congr
  filter_upwards [hz] with i hi
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  refine Matrix.ext fun ⟨k,a⟩ b => ?_
  rw [diagonal_mul]
  dsimp [B,d,scale]
  rw [mul_one]
  by_cases h : k ∈ bad i
  · rw [ite_eq_left h, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_div, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  · rw [hi k h, mul_zero, mul_zero]

end

theorem safe_of_span [TightFix E] {band : ∀ i, Band (V i)}
    {G : Type} [Finite G] (p : G → ∀ i, Equiv.Perm (V i))
    (hb : ∀ᶠ i in w.U, band i ≤ Submodule.span ℂ (range fun g => (p g i).pmat ℂ))
    (o : E V) (fix : ∀ g, run (MatrixIso.perm (p g)) o = o) :
    P.BandInvariant band o := by
  let := Fintype.ofFinite G
  refine RowMaps.BandInvariant.mono ?_ hb
  intro M A ht ha
  obtain ⟨c,hc,e⟩ := perm_coefficients_cloud V M M p A ha ht
  refine (P.law.congr ((Wiring.pack (E.cold M) o)) ((Wiring.pack (E.cold M) o)) e).trans ?_
  exact null_sums P ((Wiring.pack (E.cold M) o)) ((Wiring.pack (E.cold M) o)) (fun g i => c g i ⊗ₖ (p g i).pmat ℂ) (fun g =>
      ((hc g).kronecker (bound_pmat w (p g))).mono (add_zero _).le)
    (fun g => null_perm (M := M) P o (p g) (fix g) (f := c g) (hc g)) Finset.univ

omit [ShearLaws] in
theorem select {A : ι → Type*} [∀ i, Nonempty (A i)]
    {p : ∀ i, A i → Prop} (h : ∀ᶠ i in w.U, ∃ a, p i a) :
    ∃ a : ∀ i, A i, ∀ᶠ i in w.U, p i (a i) := by
  obtain ⟨s,hs,h⟩ := eventually_iff_exists_mem.mp h
  choose! a ha using h
  exact ⟨a, mem_of_superset hs ha⟩

/-- Leakage price with cold modes and uniform attenuation. -/
def loss (M : ThermalReg w) (x y : E V) (s : ℝ) (A : PostMat ((GateSystem.pair M V))) :=
  P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) y)) (scale w (-s) A)

theorem loss_add (x y : E V) (s : ℝ) {A B : PostMat ((GateSystem.pair M V))}
    (ha : Bound w A 0) (hb : Bound w B 0) :
    loss P M x y s (fun i => A i + B i) ≤ loss P M x y s A + loss P M x y s B := by
  unfold loss
  refine le_trans (le_of_eq ?_) (P.law.add _ _ (ha.moderate.scale (-s)) (hb.moderate.scale (-s)))
  apply P.law.congr
  exact .of_forall fun i => smul_add _ (A i) (B i)

theorem loss_scalar [TightFix E] (x : E V) {s : ℝ} (hs : 0 ≤ s)
    {A : PostMat ((GateSystem.pair M V))} (ha : Bound w A 0)
    (h : ∀ᶠ i in w.U, ∃ c : Matrix (M i) (M i) ℂ, A i = c ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) :
    loss P M x x s A = 0 := by
  obtain ⟨c,hc⟩ := select h
  have hb : Bound w c 0 := by
    refine ha.of_norm_le ?_
    filter_upwards [hc] with i hi
    rw [hi, l2_opNorm_kronecker, norm_one, mul_one]
  refine Eq.trans ?_ (P.law.mode M x ((hb.scale (-s)).mono (by simpa)))
  apply P.law.congr
  filter_upwards [hc] with i hi
  rw [scale, scale, hi, smul_kronecker]

theorem loss_ribbon [TightFix E] (x : E V) {s : ℝ} (hs : 0 ≤ s)
    {A B : PostMat ((GateSystem.pair M V))}
    (ha : Bound w A 0) (hb : Bound w B 0)
    (h : ∀ᶠ i in w.U, ∃ c : Matrix (M i) (M i) ℂ,
      B i = A i + c ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) :
    loss P M x x s A = loss P M x x s B := by
  have h₁ : loss P M x x s (fun i => B i - A i) = 0 := by
    refine loss_scalar P x hs (hb.sub ha) ?_
    filter_upwards [h] with i hi
    obtain ⟨c,hc⟩ := hi
    exact ⟨c, by rw [hc, add_sub_cancel_left]⟩
  have h₂ : loss P M x x s (fun i => A i - B i) = 0 := by
    refine loss_scalar P x hs (ha.sub hb) ?_
    filter_upwards [h] with i hi
    obtain ⟨c,hc⟩ := hi
    refine ⟨-c, ?_⟩
    rw [hc, sub_add_cancel_left]
    exact Matrix.ext fun _ _ => (neg_mul _ _).symm
  apply le_antisymm
  · simpa only [sub_add_cancel, h₂, zero_add] using loss_add P x x s (ha.sub hb) hb
  simpa only [sub_add_cancel, h₁, zero_add] using loss_add P x x s (hb.sub ha) ha

theorem loss_unitary [TightFix E] (x y : E V) (s : ℝ)
    {A : PostMat ((GateSystem.pair M V))} (ha : Bound w A 0) (B : PostMat ((GateSystem.pair M V)))
    (h : ∀ᶠ i in w.U, ∃ U ∈ unitaryGroup (M i) ℂ,
      B i = (U ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i) :
    loss P M x y s B = loss P M x y s A := by
  obtain ⟨U,hU⟩ := select h
  refine Eq.trans ?_ (P.law.unitary _ y U
    (hU.mono fun _ hi => hi.1.1) (ha.moderate.scale (-s)))
  apply P.law.congr
  filter_upwards [hU] with i hi
  rw [scale, scale, hi.2, Matrix.mul_smul]

theorem loss_diag [TightFix E] [HasHol E] (x y : E V) (s : ℝ)
    {A : PostMat ((GateSystem.pair M V))} (ha : Bound w A 0) (B : PostMat ((GateSystem.pair M V)))
    {S : ℝ} (hs : 0 ≤ S)
    (h : ∀ᶠ i in w.U, ∃ d : M i → ℂ, (∀ k, ‖d k‖ ≤ Real.exp (S / w.temp i)) ∧
      B i = (diagonal d ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i) :
    loss P M x y s B ≤ loss P M x y s A + 4 * S := by
  obtain ⟨d,hd⟩ := select h
  refine le_trans (le_of_eq ?_)
    (diag_all P x y (ha.moderate.scale (-s)) hs d (hd.mono fun _ hi => hi.1))
  apply P.law.congr
  filter_upwards [hd] with i hi
  rw [scale, scale, hi.2, Matrix.mul_smul]

theorem loss_few [TightFix E] [HasHol E]
    {band : ∀ i, Band (V i)} {o : E V}
    {fee : ∀ {A}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) (safe : P.BandInvariant band o)
    (x : E V) {s : ℝ} (hs : 0 ≤ s)
    {T ζ : ℝ} (hT : 0 ≤ T) (hζ : 0 ≤ ζ)
    (h : max (fee x o T) (fee o x T) ≤ ζ)
    {A : PostMat ((GateSystem.pair M V))} (hb : Bound w A 0)
    (hm : ∀ᶠ i in w.U, InBand (band i) (A i))
    (bad : ∀ i, Finset (M i))
    (hz : ∀ᶠ i in w.U, ∀ k ∉ bad i, ∀ a b, A i (k,a) b = 0) :
    loss P M x x s A ≤ 1000*ζ + 8*T*Real.sqrt (Failure.limit bad) := by
  refine few_rows P tail safe x hT hζ h ((hb.scale (-s)).mono (by simpa))
    (hm.mono fun _ hi => hi.smul _) bad ?_
  filter_upwards [hz] with i hi k hk a b
  rw [scale, Matrix.smul_apply, hi k hk, smul_zero]

end CauchyEstimate
end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Submean
section

/-!
# Leakage submean, contraction and burst estimate
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace Derive

open CAT OAI.Analysis.BlockShear

variable {E : ThermalSystem w} {A B : ThermalReg w}

open MeasureTheory Metric

variable (P : RowMaps E.cold)

private lemma analytic_lower {m : Type*} [Fintype m] [DecidableEq m]
    {f : ℂ → Matrix m m ℂ} {s : Set ℂ} (hf : AnalyticOnNhd ℂ f s) :
    AnalyticOnNhd ℂ (fun z => lower (f z)) s := by
  refine analyticOnNhd_l2.mpr ?_
  rintro ⟨j, a⟩ ⟨k, b⟩
  simp only [lower_single, Matrix.add_apply, kroneckerMap_apply]
  exact analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_l2.mp hf a b))

lemma major [HasHol E] {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (x y : C(Circle, E A)) (c : C(Circle, ℝ))
    (h : ∀ (z : ι → Circle) (p : Circle), Tendsto z w.U (𝓝 p) →
      P.leak (x p) (y p) (fun i => f i (z i)) ≤ c p) :
    P.leak (wCenter x) (wCenter y) (fun i => f i 0) ≤ ∫ z, c z ∂circleMeasure := by
  let l : C(Circle, E ((GateSystem.pair (double w) A))) :=
    ⟨fun p => P.paste (x p) (y p),
      P.wMap_paste.continuous.comp (x.continuous.prodMk y.continuous)⟩
  rw [RowMaps.leak, P.wMap_paste.map x y l (fun _ => rfl), dist_comm]
  refine HasHol.major (fun i z => lower (f i z)) ?_
    (fun z => shear A (fun i => f i (z i))) ?_ l l c ?_
  · filter_upwards [hf] with i hi
    exact ⟨(analytic_lower hi).continuousOn, (analytic_lower hi).mono ball_subset_closedBall⟩
  · exact fun z hz => .of_forall (matrix A (hm z hz))
  · intro z p hz
    rw [dist_comm]
    exact h z p hz

lemma maximum [HasHol E] {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (x y : E A) {C : ℝ}
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) →
      P.leak x y (fun i => f i (z i)) ≤ C)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    P.leak x y (fun i => f i (z i)) ≤ C := by
  have ha : ∀ᶠ i in w.U,
      AnalyticOnNhd ℂ (fun t => f i (sandwich (z i) t)) (closedBall 0 1) := by
    filter_upwards [hf] with i hi
    refine hi.comp (sandwich_analytic (z i)) ?_
    intro t ht
    rw [mem_closedBall_zero_iff] at ht ⊢
    exact sandwich_le (hz i) ht
  have hi := major P _ ha
    (fun t ht => hm (fun i => sandwich (z i) (t i)) (fun i => sandwich_le (hz i) (ht i)))
    (.const _ x) (.const _ y) (.const _ C)
    (fun t _ _ => h _ (fun i => sandwich_norm (hz i) (Circle.norm_coe _)))
  simpa only [wCenter_const, sandwich_zero, ContinuousMap.const_apply, integral_const,
    probReal_univ, one_smul] using hi

/-! ## Mode effects -/

-- Here we take the postcomposition law as input; established separately.
def PostLaw : Prop :=
  ∀ {A : ThermalReg w} (t : (GateSystem.Gate A A)) (x y : E A)
    (_ : Moderate w t.mat) {f : PostMat A} (_ : Moderate w f),
    P.leak x (run t y) (fun i => t.mat i * f i) = P.leak x y f

variable (law : PostLaw P) {M : ThermalReg w}

private lemma mod_act (g : (GateSystem.Gate M M)) (hg : Moderate w g.mat) :
    Moderate w (((GateSystem.par g idG)) : (GateSystem.Gate (GateSystem.pair M A) (GateSystem.pair M A))).mat := by
  refine (hg.kronecker (moderate_one w (N := A))).congr (.of_forall fun i => ?_)
  rw [MatrixIso.mat_par, MatrixIso.mat_idG]

include law in
private lemma post_mode (g : (GateSystem.Gate M M)) (hg : Moderate w g.mat)
    (x : E ((GateSystem.pair M A))) (y : E A)
    {f : PostMat ((GateSystem.pair M A))} (hf : Moderate w f) :
    P.leak x ((Wiring.pack (run g (E.cold M)) y))
      (fun i => (g.mat i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) =
      P.leak x ((Wiring.pack (E.cold M) y)) f := by
  have h := law _ x ((Wiring.pack (E.cold M) y)) (mod_act g hg) hf
  rw [run_par, run_id] at h
  simpa only [MatrixIso.mat_par, MatrixIso.mat_idG] using h

private lemma findUnitary (u : PostMat M)
    (hu : ∀ᶠ i in w.U, (u i)ᴴ * u i = 1) :
    ∃ g : (GateSystem.Gate M M), Bound w g.mat 0 ∧ Bound w g.back 0 ∧
      ∀ᶠ i in w.U, u i = g.mat i := by
  classical
  let v : PostMat M := fun i => if (u i)ᴴ * u i = 1 then u i else 1
  have inv (i : ι) : star (v i) * v i = 1 := by
    unfold v
    split
    · exact ‹_›
    · simp
  have hv : Bound w v 0 := by
    refine bound_of_const 1 (.of_forall fun i => ?_)
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq, ← CStarRing.norm_star_mul_self, inv, one_pow]
    exact le_of_eq (norm_one)
  have hb : Bound w (fun i => star (v i)) 0 :=
    hv.of_norm_le (.of_forall fun i => (norm_star _).le)
  let g : (GateSystem.Gate M M) :=
    { mat := v
      back := fun i => star (v i)
      ok := .tight (fun i => mul_eq_one_comm.mpr (inv i)) inv hv hb }
  exact ⟨g, hv, hb, hu.mono fun i hi => (ite_eq_left hi).symm⟩

include law in
lemma unitary [TightFix E] {M A : ThermalReg w}
    (x : E ((GateSystem.pair M A))) (y : E A) (u : PostMat M)
    (hu : ∀ᶠ i in w.U, (u i)ᴴ * u i = 1) {f : PostMat ((GateSystem.pair M A))} (hf : Moderate w f) :
    P.leak x ((Wiring.pack (E.cold M) y))
      (fun i => (u i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) =
    P.leak x ((Wiring.pack (E.cold M) y)) f := by
  obtain ⟨g, hg, hb, hu⟩ := findUnitary u hu
  have hp := post_mode P law g hg.moderate x y hf
  rw [TightFix.run_tight g hg hb] at hp
  refine Eq.trans (congr P x _ ?_) hp
  filter_upwards [hu] with i hi
  rw [hi]

private lemma diag_unitary {m : Type} [DecidableEq m] [Fintype m]
    (d : m → ℂ) (h : ∀ j, ‖d j‖ = 1) :
    (diagonal d)ᴴ * diagonal d = 1 := by
  ext j k
  rw [mul_diagonal, conjTranspose_apply]
  by_cases e : j = k
  · subst k; simp [Complex.conj_mul', h]
  · simp [Matrix.one_apply, e, Ne.symm e]

private lemma analytic_door {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (d : m → ℂ) (f : Matrix (m × n) (m × n) ℂ) :
    AnalyticOnNhd ℂ (fun z =>
      (diagonal (fun j => sandwich (d j) z) ⊗ₖ (1 : Matrix n n ℂ)) * f)
      (closedBall 0 1) := by
  refine AnalyticOnNhd.mul ?_ analyticOnNhd_const
  refine analyticOnNhd_l2.mpr ?_
  rintro ⟨j, a⟩ ⟨k, b⟩
  simp only [kroneckerMap_apply]
  refine AnalyticOnNhd.mul ?_ analyticOnNhd_const
  by_cases e : j = k
  · subst k; simp only [diagonal_apply_eq]; exact sandwich_analytic _
  · simp only [diagonal_apply_ne _ e]
    exact analyticOnNhd_const

include law in
lemma contract [HasHol E] [TightFix E]
    (x : E ((GateSystem.pair M A))) (y : E A)
    {f : PostMat ((GateSystem.pair M A))} (hf : Moderate w f)
    (d : ∀ i, M i → ℂ) (hd : ∀ i j, ‖d i j‖ ≤ 1) :
    P.leak x ((Wiring.pack (E.cold M) y))
      (fun i => (diagonal (d i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) ≤
    P.leak x ((Wiring.pack (E.cold M) y)) f := by
  let u (i : ι) (z : ℂ) := diagonal (fun j => sandwich (d i j) z)
  let F (i : ι) (z : ℂ) := (u i z ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i
  have he : ∀ i, F i 0 = (diagonal (d i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i := by
    simp only [F, u, sandwich_zero, implies_true]
  simp only [← he]
  refine maximum P (A := (GateSystem.pair M A)) F (.of_forall fun i => ?_) ?_ x _ ?_ (fun _ => 0) (by simp)
  · exact analytic_door (d i) (f i)
  · intro z hz
    have hu : Bound w (fun i => u i (z i)) 0 := by
      refine bound_diagonal (.of_forall fun i j => ?_)
      rw [zero_div, Real.exp_zero]
      exact sandwich_le (hd i j) (hz i)
    exact (hu.moderate.kronecker (moderate_one w (N := A))).mmul hf
  · intro z hz
    refine (unitary P law x y (fun i => u i (z i)) ?_ hf).le
    exact .of_forall fun i => diag_unitary _ fun j => sandwich_norm (hd i j) (hz i)

include P in
lemma burst_cost (b : TwoLevel M) (hs : 0 ≤ b.S) (y : E A) :
    dist ((Wiring.pack (E.cold M) y)) ((Wiring.pack (run b.gate (E.cold M)) y)) ≤ b.S * Real.sqrt b.ρ := by
  let p (i : ι) (j : M i) := decide (j ∈ b.bad i)
  let s (c : Bool) := (if c then b.S else 0) - b.S * b.ρ
  have he : (fun i j => s (p i j)) = b.score := by
    ext i j
    simp [s, p, TwoLevel.score]
  have hm := P.dist_dial_paint_sq p s b.gate (by rw [he]; exact .of_forall fun _ => rfl)
    (fun _ => y)
  rw [P.paint_const, run_par, run_id] at hm
  have hv := b.variance
  rw [← he] at hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [tendsto_nhds_unique hm hv, mul_pow, Real.sq_sqrt b.frac_nonneg]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) b.frac_nonneg)
    (sub_le_self _ b.frac_nonneg)

include law in
lemma burst (b : TwoLevel M) (hs : 0 ≤ b.S)
    (x : E ((GateSystem.pair M A))) (y : E A)
    {f : PostMat ((GateSystem.pair M A))} (hf : Moderate w f) :
    P.leak x ((Wiring.pack (E.cold M) y))
      (fun i => (b.gate.mat i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) ≤
    P.leak x ((Wiring.pack (E.cold M) y)) f + 2 * (b.S * Real.sqrt b.ρ) := by
  apply (lip P x _ x ((Wiring.pack (run b.gate (E.cold M)) y)) _).trans
  rw [post_mode P law _ b.bound_gate.moderate x y hf,
    dist_self, max_eq_right dist_nonneg]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (burst_cost P b hs y) (by norm_num))

include law in
lemma diag [TightFix E] [HasHol E] {M A : ThermalReg w}
    (x : E ((GateSystem.pair M A))) (y : E A)
    {f : PostMat ((GateSystem.pair M A))} (hf : Moderate w f)
    (S : ℝ) (bad : ∀ i, Finset (M i)) (ρ : ℝ)
    (hs : 0 ≤ S) (hp : Tendsto (fun i => ((bad i).card : ℝ) / M.dim i) w.U (𝓝 ρ))
    (d : ∀ i, M i → ℂ)
    (hd : ∀ᶠ i in w.U, ∀ j, ‖d i j‖ ≤ Real.exp ((if j ∈ bad i then S else 0) / w.temp i)) :
    P.leak x ((Wiring.pack (E.cold M) y))
      (fun i => (diagonal (d i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) ≤
    P.leak x ((Wiring.pack (E.cold M) y)) f + 4 * S * Real.sqrt ρ := by
  let b : TwoLevel M := ⟨S, bad, ρ, hp⟩
  obtain ⟨c, hc, h⟩ := b.factor d hd
  let g := scale w (S*ρ) f
  let G : PostMat ((GateSystem.pair M A)) := fun i =>
    (b.gate.mat i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * g i
  have hg : Moderate w g := hf.scale _
  have hG : Moderate w G :=
    (b.bound_gate.moderate.kronecker (moderate_one w (N := A))).mmul hg
  have hρ : 0 ≤ ρ := b.frac_nonneg
  calc
    _ = P.leak x ((Wiring.pack (E.cold M) y)) (fun i =>
          (diagonal (c i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * G i) := by
      apply congr
      filter_upwards [h] with i hi
      dsimp only [G, g]
      rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hi,
        scale, scale, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul]
    _ ≤ P.leak x ((Wiring.pack (E.cold M) y)) G := contract P law x y hG c hc
    _ ≤ P.leak x ((Wiring.pack (E.cold M) y)) g + 2 * (S * Real.sqrt ρ) := burst P law b hs x y hg
    _ ≤ (P.leak x ((Wiring.pack (E.cold M) y)) f + |S*ρ|) + 2 * (S * Real.sqrt ρ) := add_le_add (scale_leak P x _ hf _) le_rfl

    _ ≤ _ := by
      have hp : ρ ≤ Real.sqrt ρ :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hρ b.frac_le)
      rw [abs_of_nonneg (mul_nonneg hs hρ)]
      linarith [mul_nonneg hs (Real.sqrt_nonneg ρ), mul_le_mul_of_nonneg_left hp hs]

end Derive

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Contraction
section

/-!
# Leakage: shrinking and extracting

Two uses of analytic lenses for leakage. In the shrinking estimate we
pay to change attenuation, but **only on a small fraction** of rows.
High rows of the lens have already been amplified analytically, for free.
In extraction we use all rows.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

open Real (exp)

variable {V : ThermalReg w} {D : ι → ℕ} [∀ i, NeZero (D i)]
variable {η H : ℝ}

/-- Simultaneous evaluations; row-wise and internally varying. -/
def samples (f : ∀ i, ℂ → ModeRow (V i) (D i))
    (z : ∀ i, Fin (D i) → ℂ) : PostMat ((GateSystem.pair (mode w D) V)) :=
  fun i => rows (fun k => f i (z i k))

omit [∀ i, NeZero (D i)] in
theorem array_bound (tune : Tuned w D η H)
    (A : ∀ i, Fin (D i) → ModeRow (V i) (D i))
    {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ᶠ i in w.U, ∀ k, ‖A i k‖ ≤ c) :
    Bound w (fun i => rows (A i)) 0 := by
  rw [← add_zero (0:ℝ)]
  refine tune.bound_sqrt.of_norm_le_mul (bound_const w c) ?_
  filter_upwards [ha] with i hi
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hc]
  simpa using norm_rows hc hi

variable {f : ∀ i, ℂ → ModeRow (V i) (D i)}

theorem samples_bound (tune : Tuned w D η H)
    (hf : ∀ᶠ i in w.U, Calm (f i))
    {z : ∀ i, Fin (D i) → ℂ}
    (hz : ∀ᶠ i in w.U, ∀ k, ‖z i k‖ ≤ 1) :
    Bound w (samples f z) 0 :=
  array_bound tune _ zero_le_one ((hf.and hz).mono fun _ h k => h.1.norm_le _ (h.2 k))

variable {A : ∀ i, ℂ → ModeMat (V i) (D i)}

omit [∀ i, NeZero (D i)] in
theorem lens_bound (tune : Tuned w D η H)
    (ha : ∀ᶠ i in w.U, Lens (f i) (A i))
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    Bound w (fun i => A i (z i)) 0 := by
  apply tune.bound_sqrt.of_norm_le
  filter_upwards [ha] with i hi
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hi.norm_le _ (hz i)

variable {E : ThermalSystem w} (P : RowMaps E.cold)

def Outer (x y : E V) (f : ∀ i, ℂ → ModeRow (V i) (D i)) (s L : ℝ) : Prop :=
  ∀ z : ∀ i, Fin (D i) → ℂ, (∀ᶠ i in w.U, ∀ k, ‖z i k‖ = 1) →
    loss P (mode w D) x y s (samples f z) ≤ L

def Inner (x : E V) (f : ∀ i, ℂ → ModeRow (V i) (D i)) (H s L : ℝ) : Prop :=
  ∀ z : ∀ i, Fin (D i) → ℂ, (∀ᶠ i in w.U, ∀ k, ‖z i k‖ ≤ exp (-H)) →
    loss P (mode w D) x x s (samples f z) ≤ L

section
variable [ShearLaws] [HasHol E] [TightFix E] {x y : E V} {s L : ℝ}

/-- Transfer outer bound through a lens. -/
theorem lens_loss (tune : Tuned w D η H) (hf : ∀ᶠ i in w.U, Calm (f i))
    (ha : ∀ᶠ i in w.U, Lens (f i) (A i))
    (h : Outer P x y f s L) :
    loss P (mode w D) x y s (fun i => A i 0) ≤ L := by
  refine P.law.maximum (A := (GateSystem.pair (mode w D) V))
    (fun i z => (exp (-s/w.temp i) : ℂ) • A i z)
    ?_ (fun z hz => (lens_bound tune ha z hz).moderate.scale (-s))
    _ _ ?_ (fun _ => 0) (by simp)
  · exact ha.mono fun _ hi => analyticOnNhd_const.smul hi.analytic
  intro t ht
  obtain ⟨z,hz⟩ := select (ha.mono fun i hi => hi.boundary _ (ht i))
  have hb := samples_bound tune hf (z := z) (hz.mono fun _ hi k => (hi.1 k).le)
  exact (loss_unitary P x y s hb (fun i => A i (t i)) (hz.mono fun _ hi => hi.2)).le.trans
    (h z (hz.mono fun _ hi => hi.1))

private def bendScale {d : ℕ} (H : ℝ) (j k : Fin d) : ℂ :=
  if k.val < j.val then 1 else ↑(exp (-((j.val:ℝ)*H)))

private theorem discount (x : E V) (s δ η H : ℝ) (hδ : 0 ≤ δ)
    (j : ∀ i, Fin (D i))
    (hlim : Tendsto (fun i => ((j i).val : ℝ) / D i) w.U (𝓝 (δ / η)))
    (hbig : ∀ᶠ i in w.U, δ / w.temp i ≤ ((j i).val : ℝ) * H)
    (A : PostMat ((GateSystem.pair (mode w D) V))) (ha : Bound w A 0) :
    loss P (mode w D) x x s (fun i =>
      (diagonal (bendScale H (j i)) ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i) ≤
      loss P (mode w D) x x (s+δ) A + shrinkCost η δ := by
  let d (i) := (exp (δ/w.temp i) : ℂ) • bendScale H (j i)
  let bad i := Finset.Iio (j i)
  have hp : Tendsto (fun i => ((bad i).card : ℝ) / ((mode w D)).dim i) w.U (𝓝 (δ / η)) := by
    refine hlim.congr fun i => ?_
    have : ((mode w D)).dim i = D i := by change (Fintype.card (Fin (D i)) : ℝ) = _; simp
    rw [this, Fin.card_Iio]
  have hd : ∀ᶠ i in w.U, ∀ k, ‖d i k‖ ≤ exp ((if k ∈ bad i then δ else 0)/w.temp i) := by
    filter_upwards [hbig] with i hi k
    unfold d bad
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    simp only [Finset.mem_Iio, Fin.lt_def, bendScale]
    split
    · simp
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← Real.exp_add, Real.exp_le_exp, zero_div]
      linarith only [hi]
  refine le_trans (le_of_eq ?_) (P.law.diag ((Wiring.pack (E.cold (mode w D)) x)) x
    (ha.moderate.scale (-(s+δ))) δ bad _ hδ hp d hd)
  apply P.law.congr
  refine .of_forall fun i => ?_
  unfold d
  rw [scale, scale, diagonal_smul, smul_kronecker, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, ← add_div]
  rw [show -(s+δ) + δ = -s by ring]

/-- Shrink: estimate inner evaluations with *less attenuation* than
outer evaluations. Crucially the cost is small even summed over iterations:
the change in attenuation is paid only on a fraction of the rows. -/
theorem shrink (tune : Tuned w D η H) (hf : ∀ᶠ i in w.U, Calm (f i))
    (s δ : ℝ) (hδ : 0 < δ) (hd : δ < η)
    (h : Outer P x x f (s+δ) L) :
    Inner P x f H s (L + shrinkCost η δ) := by
  obtain ⟨j,hlim,hbig⟩ := tune.exists_low hδ hd
  intro z hz
  obtain ⟨B,hB⟩ := select ((hf.and hz).mono fun i hi =>
    hi.1.compress tune.2.1 (j i).val hi.2)
  have hl : ∀ᶠ i in w.U, Lens (f i) (B i) := hB.mono fun _ hi => hi.1
  have hle : exp (-H) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr tune.2.1.le)
  have hb := samples_bound tune hf (z := z) (hz.mono fun _ hi k => (hi k).trans hle)
  refine le_trans ?_ ((discount P x s δ η H hδ.le j hlim hbig _
    (lens_bound tune hl (fun _ => 0) (by simp))).trans
      (add_le_add_left (lens_loss P tune hf hl h) _))
  refine (loss_unitary P x x s hb _ ?_).ge
  filter_upwards [hB] with i hi
  obtain ⟨U,hu,e⟩ := hi.2
  exact ⟨U,hu,e.symm⟩

end

variable {band : ∀ i, Band (V i)} {menu : Bool → Finset (Mask V)}
variable {target : ∀ i, ModeMat (V i) (D i)}
variable (blue : AnalyticData V D band η H menu target)

theorem end_lens :
    ∃ B : ∀ i, ℂ → ModeMat (V i) (D i), (∀ᶠ i in w.U, Lens (blue.F i) (B i)) ∧
      ∀ᶠ i in w.U, ∃ d : Fin (D i) → ℂ, (∀ k, ‖d k‖ ≤ exp (10000*η / w.temp i)) ∧
        target i = (diagonal d ⊗ₖ 1) * B i 0 := by
  obtain ⟨B,hB⟩ := select (blue.spec.mono fun _ hi => hi.target_calm.extract)
  refine ⟨B, hB.mono (fun _ hi => hi.1), ?_⟩
  filter_upwards [blue.spec,hB] with i hi he
  obtain ⟨c,hc,e⟩ := hi.target_jet
  let r : ℂ := Real.sqrt (D i)
  have hr : 1 ≤ ‖r‖ := by
    unfold r
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.one_le_sqrt]
    exact_mod_cast NeZero.one_le
  have hr0 : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hr)
  refine ⟨r⁻¹ • c, fun k => ?_, ?_⟩
  · rw [Pi.smul_apply, norm_smul, norm_inv]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)).trans (hc k)
  · rw [e, he.2, diagonal_smul, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_inv_cancel₀ hr0, one_smul]

include blue in
theorem target_bound (tune : Tuned w D η H) : Bound w target (10000*η) := by
  obtain ⟨B,hB,h⟩ := end_lens blue
  obtain ⟨d,hd⟩ := select h
  have hb := lens_bound tune hB (fun _ => 0) (by simp)
  have hdiag := bound_diagonal (d := d) (r := 10000*η) (hd.mono fun _ hi => hi.1)
  exact (((hdiag.kronecker (bound_one w (N := V))).mmul hb).mono (by simp)).congr
    (hd.mono fun _ hi => hi.2.symm)

/-- Jet extraction. -/
theorem finish [ShearLaws] [HasHol E] [TightFix E] {x y : E V} {L : ℝ}
    (tune : Tuned w D η H) (h : Outer P x y blue.F 0 L) :
    P.leak ((Wiring.pack (E.cold (mode w D)) x)) ((Wiring.pack (E.cold (mode w D)) y)) target ≤ L + 4*(10000*η) := by
  obtain ⟨B,hB,hd⟩ := end_lens blue
  have hb := lens_bound tune hB (fun _ => 0) (by simp)
  have hn : 0 ≤ 10000*η := mul_nonneg (by norm_num) tune.1.le
  have hl := lens_loss P tune (blue.spec.mono fun _ hi => hi.target_calm) hB h
  have he := (loss_diag (M := mode w D) P x y 0 hb target hn hd).trans (add_le_add_left hl _)
  simpa only [loss, neg_zero, scale_zero] using he

end CauchyEstimate
end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.BoundaryMean
section

/-!
# Leakage: masked disk submean

Given an analytic operator disk, a geometric return mask for each row,
and a leakage estimate after aligning the returns, integrate that estimate
to the center. Only require the masks to succeed on their good sets;
the cost of leaving exceptional rows unrotated is charged to an L² error.

-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

open Real (exp)
open MeasureTheory

open scoped Classical

variable {V M : ThermalReg w} {E : ThermalSystem w}
variable {J : Type}
variable (masks : J → Mask V)
variable (p : ∀ i, M i → J)

def fails (z : Circle) : ∀ i, Finset (M i) :=
  Failure.badRows p (fun j => (masks j).goodᶜ) z

def route (m : Mask V) (z : Circle) : ∀ i, Equiv.Perm (V i) :=
  if z ∈ m.good then m.perm z else fun _ => Equiv.refl _

/-- Permute all good rows. -/
def paths (z : Circle) : (GateSystem.Gate (GateSystem.pair M V) (GateSystem.pair M V)) :=
  MatrixIso.perm fun i => (Equiv.refl _).prodShear (fun k => route (masks (p i k)) z i)

theorem paths_mat (z : Circle) (i : ι) :
    (paths masks p z).mat i = rowBlockDiagonal (fun k =>
      (route (masks (p i k)) z i).pmat ℂ) := by
  refine Matrix.ext fun ⟨k,a⟩ ⟨j,b⟩ => ?_
  by_cases h : k = j <;> simp [h, paths, rowBlockDiagonal_apply, Equiv.pmat_apply, Equiv.prodShear] <;>
    first | exact pair_ite_congr (by rw [Prod.mk.injEq]; simp)
          | exact fun e => h (congrArg Prod.fst e)

/-- Align rows back by inverse routing. -/
def align (z : Circle) (A : PostMat ((GateSystem.pair M V))) : PostMat ((GateSystem.pair M V)) :=
  fun i => (paths masks p z).back i * A i

theorem paths_back (z : Circle) (i : ι) :
    (paths masks p z).back i = rowBlockDiagonal (fun k =>
      (route (masks (p i k)) z i).symm.pmat ℂ) := by
  refine Matrix.ext fun ⟨k,a⟩ ⟨j,b⟩ => ?_
  dsimp [paths, MatrixIso.perm]
  by_cases h : k = j <;> simp [h, rowBlockDiagonal_apply, Equiv.pmat_apply, Equiv.prodShear] <;>
    first | exact pair_ite_congr (by rw [Prod.mk.injEq]; simp)
          | exact fun e => h (congrArg Prod.fst e)

theorem align_bound (z : Circle) {A : PostMat ((GateSystem.pair M V))}
    (ha : Bound w A 0) : Bound w (align masks p z A) 0 := by
  have hb : Bound w (paths masks p z).back 0 := bound_pmat w _
  exact (hb.mmul ha).mono (zero_add _).le

variable (P : RowMaps E.cold)

theorem align_loss [ShearLaws] (x : E V) (z : Circle) (s : ℝ)
    {A : PostMat ((GateSystem.pair M V))} (ha : Bound w A 0) :
    loss P M x x s (align masks p z A) =
      P.leak ((Wiring.pack (E.cold M) x)) (run (paths masks p z) ((Wiring.pack (E.cold M) x))) (scale w (-s) A) := by
  let t := paths masks p z
  have ht : Moderate w (invG t).mat := (bound_pmat w _).moderate
  have e := P.law.post (invG t) ((Wiring.pack (E.cold M) x)) (run t ((Wiring.pack (E.cold M) x)))
    ht (ha.moderate.scale (-s))
  rw [run_inv] at e
  refine Eq.trans ?_ e
  apply P.law.congr
  refine .of_forall fun i => ?_
  rw [scale, scale, Matrix.mul_smul]
  rfl

variable [Finite J]

include P in
theorem loops (x y : E V)
    {B τ ω : ℝ} (hb : 0 ≤ B) (ht : 0 ≤ τ)
    (h : ∀ j, (masks j).Success x y (fun z => run (MatrixIso.perm ((masks j).perm z)) x) B τ ω) :
    ∃ f : C(Circle, E ((GateSystem.pair M V))),
      dist ((Wiring.pack (E.cold M) y)) (wCenter f) ≤ τ ∧
      ∀ z, dist (f z) (run (paths masks p z) ((Wiring.pack (E.cold M) x))) ≤
        τ + B * Real.sqrt (Failure.limit (fails masks p z)) := by
  choose f hc hf hg using fun j => (h j).2
  refine ⟨P.loop p f, ?_, ?_⟩
  · rw [dist_comm, P.wCenter_loop, ← P.paint_const p y]
    exact P.dist_paint_le p _ _ hc
  intro z
  rw [← P.paint_const p x, P.run_block_paint p
    (fun j => MatrixIso.perm (route (masks j) z)) _
    (.of_forall (paths_mat masks p z))]
  refine Failure.dist_paint P p _ z (fun j => f j z) _ hb ht ?_ ?_
  · intro j hj
    have hj : z ∈ (masks j).good := not_not.mp hj
    rw [route, ite_eq_left hj]
    exact hg j z hj
  · intro j hj
    have e : (MatrixIso.perm (route (masks j) z) : (GateSystem.Gate V V)) = (idG : (GateSystem.Gate V V)) := by
      rw [route, ite_eq_right (show z ∉ (masks j).good from hj)]
      exact MatrixIso.ext (funext fun _ => Equiv.pmat_refl)
    rw [e, run_id]
    exact hf j z

theorem allowance {ω : ℝ} (hw : 0 < ω)
    (h : ∀ j, circleMeasure.real (masks j).goodᶜ ≤ ω)
    (a b : ℝ) (hb : 0 ≤ b) :
    ∃ c : C(Circle, ℝ),
      (∀ z, a + b * Real.sqrt (Failure.limit (fails masks p z)) ≤ c z) ∧
      (∫ z, c z ∂circleMeasure) ≤ a + b * Real.sqrt (2*ω) := by
  obtain ⟨f,hf,hI⟩ := Failure.majorant p (fun j => (masks j).goodᶜ)
    (fun j => (masks j).isOpen_good.isClosed_compl) (b := 2*ω)
    (fun j => (h j).trans_lt (by linarith only [hw]))
  refine ⟨⟨fun z => a + b * Real.sqrt (f z), by fun_prop⟩,
    fun z => add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hf z)) hb), ?_⟩
  change (∫ z, a + b * Real.sqrt (f z) ∂circleMeasure) ≤ _
  rw [integral_add (integrable_const _) (Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (HasCompactSupport.of_compactSpace _)), integral_const_mul, integral_const]
  simpa using add_le_add (le_refl a) (mul_le_mul_of_nonneg_left
    (Failure.integral_sqrt_le f (fun z => (Failure.nonneg _).trans (hf z))
      (by positivity) hI) hb)

theorem lip_right [ShearLaws] (X Y Z : E ((GateSystem.pair M V))) {r : ℝ}
    (hd : dist Y Z ≤ r) (A : PostMat ((GateSystem.pair M V))) :
    P.leak X Y A ≤ P.leak X Z A + 2 * r := by
  refine (P.law.lip X Y X Z A).trans ?_
  rw [dist_self, max_eq_right dist_nonneg]
  gcongr

/-- Submean transfer with moving failed rows.
The analytic disk can be tested at cloud-dependent boundary points
limiting to an ordinary phase. Failures and alignment are taken
at that ordinary phase, so no regularity across the rims of the good sets
is needed. -/
theorem masked [ShearLaws] [HasHol E] (x y : E V)
    {B T τ ω : ℝ} (hb : 0 ≤ B) (hT : 0 ≤ T) (ht : 0 ≤ τ) (hw : 0 < ω)
    (h : ∀ j, (masks j).Success x y (fun z => run (MatrixIso.perm ((masks j).perm z)) x) B τ ω)
    (A : ∀ i, ℂ → Matrix (M i × V i) (M i × V i) ℂ)
    (ha : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (A i) (closedBall 0 1))
    (hn : ∀ t : ι → ℂ, (∀ i, ‖t i‖ ≤ 1) → Bound w (fun i => A i (t i)) 0)
    (s L ζ : ℝ)
    (rim : ∀ (t : ι → Circle) (z : Circle), Tendsto t w.U (𝓝 z) →
      loss P M x x s (align masks p z (fun i => A i (t i))) ≤
        L + (1000*ζ + 8*T*Real.sqrt (Failure.limit (fails masks p z)))) :
    loss P M x y s (fun i => A i 0) ≤ L + returnCost B T ζ τ ω := by
  obtain ⟨f,hc,hf⟩ := loops masks p P x y hb ht h
  obtain ⟨c,ch,cI⟩ := allowance masks p hw (fun j => (h j).1)
    (L + 1000*ζ + 2*τ) (2*B + 8*T) (by positivity)
  refine (lip_right P ((Wiring.pack (E.cold M) x)) _ _ hc (scale w (-s) (fun i => A i 0))).trans ?_
  suffices hm : P.leak ((Wiring.pack (E.cold M) x)) (wCenter f) (scale w (-s) (fun i => A i 0)) ≤
      ∫ z, c z ∂circleMeasure by
    unfold returnCost
    linarith only [hm,cI]
  rw [← wCenter_const ((Wiring.pack (E.cold M) x))]
  refine P.law.major (A := (GateSystem.pair M V))
    (fun i z => (exp (-s/w.temp i) : ℂ) • A i z)
    (ha.mono fun _ hi => analyticOnNhd_const.smul hi)
    (fun t ht => (hn t ht).moderate.scale (-s))
    _ _ c ?_
  intro t z hz
  refine (lip_right P ((Wiring.pack (E.cold M) x)) _ _ (hf z)
    (scale w (-s) (fun i => A i (t i)))).trans ?_
  rw [← align_loss masks p P x z s (hn (fun i => (t i : ℂ)) (by simp))]
  linarith only [rim t z hz, ch z]

end CauchyEstimate
end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Composition
section

/-!
# Composing leaky gates

Use a commutator. Isometric costs are subadditive when evaluated at the
same state. Paste four states; elementary jumps between two slots cost
the original leakage up to a constant factor for the extra slots.

Also: change-of-chart equivariance, transfer between states after attenuation,
and assembly.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace Derive

open CAT OAI.Analysis.BlockShear

variable {E : ThermalSystem w} {A B : ThermalReg w}

variable (P : RowMaps E.cold)

private lemma bundle (f g : (GateSystem.Gate A B)) :
    ∃ d : (GateSystem.Gate (GateSystem.pair (double w) A) (GateSystem.pair (double w) B)),
      ∀ i, d.mat i = rowBlockDiagonal ![f.mat i, g.mat i] :=
  ⟨door₂ f g, mat_door₂ f g⟩

/-! ## Equivariance -/

private lemma as_blocks {m n : Type} (a b : Matrix m n ℂ) :
    rowBlockDiagonal ![a, b] = blocks a 0 0 b := by
  ext ⟨j, x⟩ ⟨k, y⟩
  fin_cases j <;> fin_cases k <;>
    simp [rowBlockDiagonal_apply, blocks_00, blocks_01, blocks_10, blocks_11]

lemma equiv {A B : ThermalReg w} (s t : (GateSystem.Gate A B)) (x y : E A)
    {f : PostMat A} {g : PostMat B} (hf : Moderate w f) (hg : Moderate w g)
    (h : ∀ᶠ i in w.U, t.mat i * f i = g i * s.mat i) :
    P.leak (run s x) (run t y) g = P.leak x y f := by
  obtain ⟨d, hd⟩ := bundle s t
  rw [RowMaps.leak, ← P.run_block_paste x y s t d (.of_forall hd),
    RowMaps.leak, ← dist_run d (P.paste x y), ← run_seq, ← run_seq]
  apply congrArg _; apply E.run_congr
  apply h.mono
  intro i hi
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, matrix B hg, matrix A hf, hd, as_blocks]
  unfold lower
  rw [blocks_mul, blocks_mul]
  simp [hi]

lemma post {A : ThermalReg w} (t : (GateSystem.Gate A A)) (x y : E A)
    (ht : Moderate w t.mat) {f : PostMat A} (hf : Moderate w f) :
    P.leak x (run t y) (fun i => t.mat i * f i) = P.leak x y f := by
  have h := equiv P idG t x y hf (ht.mmul hf) (.of_forall fun i => by
    rw [MatrixIso.mat_idG, Matrix.mul_one])
  rw [run_id] at h
  exact h

lemma pre {A : ThermalReg w} (s : (GateSystem.Gate A A)) (x y : E A)
    (hs : Moderate w s.mat) {f : PostMat A} (hf : Moderate w f) :
    P.leak x y (fun i => f i * s.mat i) = P.leak (run s x) y f := by
  have h := equiv P s idG x y (hf.mmul hs) hf (.of_forall fun i => by
    rw [MatrixIso.mat_idG, Matrix.one_mul])
  rw [run_id] at h
  exact h.symm

lemma door [TightFix E] {A : ThermalReg w} (t : (GateSystem.Gate A A)) (x y : E A)
    (ht : Moderate w t.mat) :
    P.leak x y t.mat ≤ 2 * dist (run t x) y := by
  have h := pre P t x y ht (moderate_one w (N := A))
  simp only [Matrix.one_mul] at h
  rw [h]
  apply (lip P _ _ y y _).trans
  rw [one, dist_self, max_eq_left dist_nonneg, zero_add]

lemma par' {A B : ThermalReg w} (z : E B) (x y : E A) {f : PostMat A} (hf : Moderate w f) :
    P.leak ((Wiring.pack z x)) ((Wiring.pack z y)) (fun i => (1 : Matrix (B i) (B i) ℂ) ⊗ₖ f i) =
      P.leak x y f := by
  rw [← run_swap x z, ← run_swap y z]
  refine Eq.trans ?_ (par P x y z hf)
  exact equiv P swapG swapG _ _
    (hf.kronecker (moderate_one w (N := B)))
    ((moderate_one w (N := B)).kronecker hf)
    (.of_forall fun i => by
      rw [MatrixIso.mat_swapG, Equiv.pmat_mul, Equiv.mul_pmat]
      ext ⟨b, a⟩ ⟨a', b'⟩
      exact mul_comm _ _)

/-! ## Four slots -/

abbrev Slot := Fin 2 × Fin 2
abbrev quad (w : ThermalScale ι) := (GateSystem.pair (double w) (double w))

def board (x : Slot → E A) : E ((GateSystem.pair (quad w) A)) :=
  P.paint (fun _ a => a) x

def splitGate (A : ThermalReg w) (e : Equiv.Perm Slot) :
    (GateSystem.Gate (GateSystem.pair (quad w) A) (GateSystem.pair (double w) (((GateSystem.pair (double w) A))))) :=
  (GateSystem.seq (GateSystem.par (MatrixIso.perm (fun _ => e)) idG) assocG)

lemma run_splitGate (e : Equiv.Perm Slot) (x : Slot → E A) :
    run (splitGate A e) (board P x) =
      P.paste (P.paste (x (e.symm (0,0))) (x (e.symm (0,1))))
              (P.paste (x (e.symm (1,0))) (x (e.symm (1,1)))) := by
  let p (i : ι) : double w i → Fin 2 := fun k => k
  have h := P.paint_paint (M := double w) (N := double w) p p
    (fun j k => x (e.symm (j,k)))
  dsimp only [p] at h
  rw [P.paint_two, P.paint_two, P.paint_two] at h
  rw [h, board, splitGate, run_seq, P.run_perm_paint]
  apply congrArg _
  exact (P.paint_comp (M := quad w) (fun _ a => a) e.symm x).symm

def splitIx (n : Type) (e : Equiv.Perm Slot) :=
  (e.prodCongr (.refl n)).trans (Equiv.prodAssoc _ _ _)

lemma mat_splitGate (A : ThermalReg w) (e : Equiv.Perm Slot) (i : ι) :
    (splitGate A e).mat i = (splitIx (A i) e).pmat ℂ := by
  simp [splitGate, splitIx, Equiv.pmat_trans, Equiv.pmat_prodCongr]

section Matrix

variable {n : Type} [DecidableEq n]

def jump (a b : Slot) (f : Matrix n n ℂ) : Matrix (Slot × n) (Slot × n) ℂ :=
  1 + single b a (1 : ℂ) ⊗ₖ f

lemma route [Fintype n] (e : Equiv.Perm Slot) (f : Matrix n n ℂ) :
    rowBlockDiagonal ![lower f, 1] * (splitIx n e).pmat ℂ =
    (splitIx n e).pmat ℂ * jump (e.symm (0,0)) (e.symm (0,1)) f := by
  rw [Equiv.mul_pmat, Equiv.pmat_mul]
  ext u v
  obtain ⟨v, rfl⟩ := (splitIx n e).symm.surjective v
  rw [submatrix_apply, Equiv.apply_symm_apply, submatrix_apply, id_eq, id_eq]
  simp only [jump, Matrix.add_apply, Matrix.one_apply, (splitIx n e).symm.injective.eq_iff]
  rcases u with ⟨j, r, x⟩
  rcases v with ⟨k, s, y⟩
  fin_cases j <;> fin_cases k <;>
    simp [rowBlockDiagonal_apply, splitIx, lower_single, single_apply, Matrix.one_apply]

lemma relation [Fintype n] (a b c : Slot) (hbc : b ≠ c)
    (hac : a ≠ c) (f g : Matrix n n ℂ) :
    jump b c g * jump a b f =
    jump a b f * jump b c g * jump a c (g * f) := by
  simp [jump, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ hac,
    single_mul_single_of_ne _ _ _ _ hbc]
  abel

end Matrix

lemma slots {a b : Slot} (hab : a ≠ b) :
    ∃ e : Equiv.Perm Slot, e.symm (0,0) = a ∧ e.symm (0,1) = b := by
  let s := Equiv.swap (0,0) a
  have h : s (0,0) = a := Equiv.swap_apply_left ..
  have h' : a ≠ s (0,1) := h ▸ s.injective.ne (by decide : ((0,0):Slot) ≠ (0,1))
  refine ⟨(s.trans (Equiv.swap (s (0,1)) b)).symm, ?_, Equiv.swap_apply_left ..⟩
  rw [Equiv.symm_symm, Equiv.trans_apply, h, Equiv.swap_apply_of_ne_of_ne h' hab]

lemma jumping (x : Slot → E A) {a b : Slot} (hab : a ≠ b) {f : PostMat A}
    (hf : Moderate w f) :
    ∃ g : (GateSystem.Gate (GateSystem.pair (quad w) A) (GateSystem.pair (quad w) A)), (∀ i, g.mat i = jump a b (f i)) ∧
      cost g (board P x) * Real.sqrt 2 = P.leak (x a) (x b) f := by
  obtain ⟨e, rfl, rfl⟩ := slots hab
  obtain ⟨d, hd⟩ := bundle (shear A f) idG
  let s := splitGate A e
  refine ⟨(GateSystem.seq (((GateSystem.seq s d))) (invG s)), ?_, ?_⟩
  · intro i
    unfold s
    rw [MatrixIso.mat_seq, MatrixIso.mat_invG, MatrixIso.mat_seq, hd, MatrixIso.mat_idG, matrix A hf,
      mat_splitGate, route, ← mat_splitGate, ← Matrix.mul_assoc, MatrixIso.backward,
      Matrix.one_mul]
  · rw [cost, ← dist_run s, run_seq, run_inv', run_seq, run_splitGate,
      P.run_block_paste _ _ _ _ d (.of_forall hd), run_id]
    apply (sq_eq_sq₀ (by positivity) (nonneg P _ _ _)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num), P.dist_paste_sq, dist_self, RowMaps.leak]
    ring

-- Commute and compare the cost of two paths (no cost for feedback).
lemma commute (f g h : (GateSystem.Gate A A)) (he : (GateSystem.seq f g) = (GateSystem.seq h (((GateSystem.seq g f))))) (x : E A) :
    cost h x ≤ 2 * (cost f x + cost g x) := by
  have eq : h = (GateSystem.seq (((GateSystem.seq f g))) (invG ((GateSystem.seq g f)))) := by
    rw [he]
    apply MatrixIso.ext; funext i
    rw [MatrixIso.mat_seq, MatrixIso.mat_seq h, MatrixIso.mat_invG, ← Matrix.mul_assoc, MatrixIso.backward,
      Matrix.one_mul]
  rw [eq]
  apply (cost_seq ..).trans
  rw [cost_inv]
  exact (add_le_add (cost_seq ..) (cost_seq ..)).trans_eq (by ring)

lemma mul {A : ThermalReg w} (x y z : E A) {g f : PostMat A} (hg : Moderate w g) (hf : Moderate w f) :
    P.leak x z (fun i => g i * f i) ≤ 2 * (P.leak x y f + P.leak y z g) := by
  let a : Slot := (0,0)
  let b : Slot := (0,1)
  let c : Slot := (1,0)
  have hab : a ≠ b := by decide +revert
  have hbc : b ≠ c := by decide +revert
  have hac : a ≠ c := by decide +revert
  let X : Slot → E A := fun t => !![x, y; z, x] t.1 t.2
  obtain ⟨F, mF, hF⟩ := jumping P X hab hf
  obtain ⟨G, mG, hG⟩ := jumping P X hbc hg
  obtain ⟨H, mH, hH⟩ := jumping P X hac (hg.mmul hf)
  have he : (GateSystem.seq F G) = (GateSystem.seq H (((GateSystem.seq G F)))) := by
    apply MatrixIso.ext; funext i
    rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_seq, mF, mG, mH]
    exact relation _ _ _ hbc hac _ _
  change P.leak (X a) (X c) (fun i => g i * f i) ≤
    2 * (P.leak (X a) (X b) f + P.leak (X b) (X c) g)
  rw [← hH, ← hF, ← hG, ← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (commute F G H he _) (by positivity)

lemma slide {fee : ∀ {A : ThermalReg w}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) {A : ThermalReg w} (x y x' y' : E A) {t : ℝ} (ht : 0 ≤ t)
    {d : ℝ} (hx : fee x x' t ≤ d) (hy : fee y' y t ≤ d)
    {f : PostMat A} (hf : Moderate w f) :
    P.leak x y (Leakage.scale w (-(2*t)) f) ≤ 4 * P.leak x' y' f + 12 * d := by
  let lag : PostMat A := Leakage.scale w (-t) (fun _ => 1)
  have hm : Moderate w lag := (moderate_one w).scale _
  have he : Leakage.scale w (-(2*t)) f = fun i => lag i * (f i * lag i) := by
    rw [show -(2*t) = -t + -t by ring, ← scale_scale]
    funext i
    unfold lag scale
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [he]
  apply (mul P x y' y hm (hf.mmul hm)).trans
  have h1 : P.leak x x' lag ≤ 2 * d :=
    (Derive.fee P tail x x' ht).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have h2 : P.leak y' y lag ≤ 2 * d :=
    (Derive.fee P tail y' y ht).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  linarith only [h1, h2, mul P x x' y' hf hm]

lemma postLaw : PostLaw P := fun t x y ht _ hf => post P t x y ht hf

lemma all : P.Laws where
  nonneg := nonneg P
  lip := lip P
  chord := chord_leak P
  congr := congr P
  zero := zero P
  neg := neg P
  add := add P
  mul := mul P
  scale := scale_leak P
  equiv := equiv P
  post := post P
  pre := pre P
  par := par P
  par' := par' P
  cold := cold P
  mode := mode P
  one := one P
  door := door P
  unitary := unitary P (postLaw P)
  fee tail _ x y := fee P tail x y
  slide := slide P
  major := major P
  maximum := maximum P
  diag := diag P (postLaw P)

end Derive

theorem ShearLaws.of_estimates : ShearLaws where
  law := Derive.all
  shearMat := Derive.matrix

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Return
section

/-!
# Leakage: the return step

Use finite menu success to pass inner estimates to outer estimates,
for either side of the blueprint. Costs do not depend on how many masks
in the menu. This permits arbitrarily small errors in geometric realizations.

-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

open Real (exp)

variable {V : ThermalReg w} {D : ι → ℕ}
variable {η H : ℝ}

variable {band : ∀ i, Band (V i)} {menu : Bool → Finset (Mask V)}
variable {target : ∀ i, ModeMat (V i) (D i)}
variable (blue : AnalyticData V D band η H menu target)

/-- For an array of outer samples, a simultaneous choice of return disks. -/
structure Tour (b : Bool) (v : ∀ i, Fin (D i) → ℂ) where
  p : ∀ i, Fin (D i) → ↥(menu b)
  disk : ∀ i, Fin (D i) → ℂ → ModeRow (V i) (D i)
  returns : ∀ᶠ i in w.U, ∀ k, Return i (band i) H (blue.g i) (blue.F i)
    b (v i k) (p i k).val (disk i k)

variable {b : Bool} {v : ∀ i, Fin (D i) → ℂ}

theorem tour (b : Bool) (hv : ∀ᶠ i in w.U, ∀ k, ‖v i k‖ = 1) :
    Nonempty (Tour blue b v) := by
  have : Nonempty ↥(menu b) := by
    obtain ⟨i,hi⟩ := blue.spec.exists
    obtain ⟨m,hm,_⟩ := hi.returns b 1 (by simp)
    exact ⟨⟨m,hm⟩⟩
  obtain ⟨s,hs,ex⟩ := eventually_iff_exists_mem.mp (blue.spec.and hv)
  have h : ∀ i ∈ s, ∀ k, ∃ m : ↥(menu b), ∃ d, Return i (band i) H (blue.g i) (blue.F i)
      b (v i k) m.val d := by
    intro i hi k
    obtain ⟨m,hm,h⟩ := (ex i hi).1.returns b _ ((ex i hi).2 k)
    exact ⟨⟨m,hm⟩,h⟩
  choose! p d hd using h
  exact ⟨⟨p,d,mem_of_superset hs hd⟩⟩

namespace Tour
variable {blue} (r : Tour blue b v)

def stack (i : ι) (z : ℂ) : ModeMat (V i) (D i) :=
  rows (fun k => r.disk i k z)

theorem analytic :
    ∀ᶠ i in w.U, AnalyticOnNhd ℂ (r.stack i) (closedBall 0 1) :=
  r.returns.mono fun _ hi => analytic_rows fun k => (hi k).calm.analytic

theorem bound (tune : Tuned w D η H) (t : ι → ℂ) (ht : ∀ i, ‖t i‖ ≤ 1) :
    Bound w (fun i => r.stack i (t i)) 0 :=
  array_bound tune _ zero_le_one
    (r.returns.mono fun i hi k => (hi k).calm.norm_le _ (ht i))

variable [∀ i, NeZero (D i)]

def bad (z : Circle) : ∀ i, Finset (Fin (D i)) :=
  fails (M := (mode w D)) Subtype.val r.p z

theorem mem_bad (z : Circle) (i : ι) (k) :
    k ∈ r.bad z i ↔ z ∉ (r.p i k).val.good :=
  Failure.mem_badRows (M := (mode w D)) r.p _ z i k

/-- On failed rows, use the dummy inner sample `0`, recording an additive discrepancy. -/
def delta (z : Circle) (t : ι → Circle) (i : ι) (k : Fin (D i)) :=
  if k ∈ r.bad z i then r.disk i k (t i) - blue.g i 0 else 0

theorem delta_est (z : Circle) (t : ι → Circle) :
    ∀ᶠ i in w.U, ∀ k, ‖r.delta z t i k‖ ≤ 2 ∧ InRow (band i) (r.delta z t i k) := by
  filter_upwards [r.returns, blue.spec] with i hi he k
  unfold delta
  split
  · exact ⟨(norm_sub_le ..).trans (by
      rw [show (2:ℝ) = 1+1 by norm_num]
      exact add_le_add ((hi k).calm.norm_le _ (by simp))
        (he.source_calm.norm_le _ (by simp))),
      ((hi k).band _).sub (he.band _ (by simp))⟩
  · exact ⟨by simp, fun _ => (band i).zero_mem⟩

/-- Each aligned row matches an inner evaluation up to
the failed-row discrepancy and a scalar ribbon. -/
theorem match_rows (z : Circle) (t : ι → Circle) (ht : Tendsto t w.U (𝓝 z)) :
    ∀ᶠ i in w.U, ∀ k, ∃ u : ℂ, ‖u‖ ≤ exp (-H) ∧ ∃ c,
      (route (r.p i k).val z i).symm.pmat ℂ * r.disk i k (t i) =
        blue.g i u + r.delta z t i k + ribbon (V i) c := by
  have hp : ∀ᶠ i in w.U, ∀ j : ↥(menu b), z ∈ j.val.good →
      t i ∈ j.val.good ∧ j.val.perm (t i) = j.val.perm z := by
    rw [eventually_all]
    intro j
    by_cases h : z ∈ j.val.good
    · exact (ht.eventually (j.val.locally_eq z h)).mono (fun _ e _ => e)
    · simp [h]
  filter_upwards [hp,r.returns] with i he hi k
  unfold route delta
  by_cases h : z ∈ (r.p i k).val.good
  · have hk : k ∉ r.bad z i := by rwa [mem_bad, not_not]
    obtain ⟨hg,hp'⟩ := he _ h
    obtain ⟨u,c,hu,_,e⟩ := (hi k).good _ hg
    refine ⟨u,hu,c,?_⟩
    rw [ite_eq_left h, ite_eq_right hk, add_zero, e, ← Matrix.mul_assoc, hp',
      Equiv.pmat_symm_mul, Matrix.one_mul]
  · refine ⟨0, by simp [Real.exp_nonneg], fun _ => 0, ?_⟩
    have hz : ribbon (V i) (fun _ : Fin (D i) => 0) = 0 :=
      Matrix.ext fun _ _ => zero_mul _
    rw [ite_eq_right h, ite_eq_left ((r.mem_bad z i k).mpr h), hz, add_zero, add_sub_cancel,
      Equiv.refl_symm, Equiv.pmat_refl, Matrix.one_mul]

def errors (z : Circle) (t : ι → Circle) : PostMat ((GateSystem.pair (mode w D) V)) :=
  fun i => rows (r.delta z t i)

def dock (z : Circle) (t : ι → Circle) : PostMat ((GateSystem.pair (mode w D) V)) :=
  align Subtype.val r.p z (fun i => r.stack i (t i))

theorem matching (z : Circle) (t : ι → Circle) (ht : Tendsto t w.U (𝓝 z)) :
    ∃ u : ∀ i, Fin (D i) → ℂ, ∀ᶠ i in w.U, (∀ k, ‖u i k‖ ≤ exp (-H)) ∧
      ∃ c : Matrix (Fin (D i)) (Fin (D i)) ℂ,
        r.dock z t i = samples blue.g u i + r.errors z t i +
          c ⊗ₖ (1 : Matrix (V i) (V i) ℂ) := by
  obtain ⟨s,hs,h⟩ := eventually_iff_exists_mem.mp (r.match_rows z t ht)
  choose! u hu he using h
  refine ⟨u, ?_⟩
  filter_upwards [hs] with i hi
  choose c hc using he i hi
  refine ⟨hu i hi, Matrix.of c, ?_⟩
  unfold dock align stack samples errors
  rw [paths_back, cross_rows, ← rows_ribbon, ← rows_add, ← rows_add]
  exact congrArg rows (funext hc)

end Tour

variable [∀ i, NeZero (D i)]
variable {E : ThermalSystem w} {P : RowMaps E.cold}
variable {fee : ∀ {A}, E A → E A → ℝ → ℝ}

variable [ShearLaws] [TightFix E] [HasHol E]
variable {blue} {o x y : E V} {s T ζ L : ℝ}

theorem Tour.rim (r : Tour blue b v)
    (tune : Tuned w D η H)
    (tail : P.Tailed fee) (safe : P.BandInvariant band o)
    (hT : 0 ≤ T) (hζ : 0 ≤ ζ)
    (deep : max (fee x o T) (fee o x T) ≤ ζ)
    (hs : 0 ≤ s)
    (inner : Inner P x blue.g H s L)
    (t : ι → Circle) (z : Circle) (ht : Tendsto t w.U (𝓝 z)) :
    loss P (mode w D) x x s (r.dock z t) ≤
      L + (1000*ζ + 8*T*Real.sqrt (Failure.limit (M := mode w D) (r.bad z))) := by
  obtain ⟨u,h⟩ := r.matching z t ht
  have hu : ∀ᶠ i in w.U, ∀ k, ‖u i k‖ ≤ exp (-H) :=
    h.mono fun _ hi => hi.1
  have hb := samples_bound tune (blue.spec.mono fun _ hi => hi.source_calm)
    (z := u) (hu.mono fun _ hi k => (hi k).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr tune.2.1.le)))
  have he : Bound w (r.errors z t) 0 :=
    array_bound tune _ (by norm_num : (0:ℝ) ≤ 2)
      ((r.delta_est z t).mono fun _ hi k => (hi k).1)
  have hd : Bound w (r.dock z t) 0 :=
    align_bound _ _ _ (r.bound tune (fun i => (t i : ℂ)) (by simp))
  refine (loss_ribbon P x hs (hb.add he) hd (h.mono fun _ hi => hi.2)).ge.trans ?_
  refine (loss_add P x x s hb he).trans (add_le_add (inner u hu) ?_)
  refine loss_few P tail safe x hs hT hζ deep he ?_ _ ?_
  · exact (r.delta_est z t).mono fun _ hi => inBand_rows fun k => (hi k).2
  · exact .of_forall fun i k hk a b => by simp [errors,rows_apply,delta,hk]

theorem Tour.center (r : Tour blue b v) (x y : E V)
    (tune : Tuned w D η H) (hs : 0 ≤ s)
    (hv : ∀ᶠ i in w.U, ∀ k, ‖v i k‖ = 1) :
    loss P (mode w D) x (if b then y else x) s (samples (if b then blue.F else blue.g) v) ≤
    loss P (mode w D) x (if b then y else x) s (fun i => r.stack i 0) := by
  have hb := r.bound tune (fun _ => 0) (by simp)
  cases b with
  | false =>
    have ha := samples_bound tune (blue.spec.mono fun _ hi => hi.source_calm)
      (z := v) (hv.mono fun _ hi k => (hi k).le)
    refine (loss_ribbon P x hs ha hb ?_).le
    filter_upwards [r.returns] with i hi
    choose c _ hc using fun k => (hi k).source rfl
    refine ⟨Matrix.of c, ?_⟩
    rw [← rows_ribbon, samples, ← rows_add]
    exact congrArg rows (funext hc)
  | true =>
    refine (loss_diag (M := mode w D) P x y s hb (samples blue.F v) (le_refl 0) ?_).trans ?_
    · filter_upwards [r.returns] with i hi
      choose d hd he using fun k => (hi k).target rfl
      refine ⟨d, by simpa using hd, ?_⟩
      rw [stack, diag_rows]
      exact congrArg rows (funext he)
    · simp

variable {t B τ ω : ℝ}

theorem rebound (tune : Tuned w D η H) (tail : P.Tailed fee)
    (q : ErrorBudget η t T B ζ τ ω)
    (safe : P.BandInvariant band o)
    (deep : max (fee x o T) (fee o x T) ≤ ζ)
    (success : ∀ b, ∀ m ∈ menu b,
      m.Success x (if b then y else x) (fun z => run (MatrixIso.perm (m.perm z)) x) B τ ω)
    (hs : 0 ≤ s)
    (inner : Inner P x blue.g H s L) (b : Bool) :
    Outer P x (if b then y else x) (if b then blue.F else blue.g)
      s (L + returnCost B T ζ τ ω) := by
  intro v hv
  obtain ⟨r⟩ := tour blue b hv
  refine (r.center x y tune hs hv).trans ?_
  exact masked (M := mode w D) Subtype.val r.p P x (if b then y else x)
    q.B_pos.le q.T_pos.le q.tau_pos.le q.omega_pos
    (fun j => success b j.val j.property)
    r.stack r.analytic (r.bound tune) s L ζ
    (r.rim tune tail safe q.T_pos.le q.zeta_pos.le deep hs inner)

omit [TightFix E] [HasHol E] in
theorem terminal (tune : Tuned w D η H) (tail : P.Tailed fee)
    (safe : P.BandInvariant band o)
    (ht : 0 ≤ t)
    (short : max (fee x o t) (fee o x t) ≤ η) :
    Outer P x x blue.g (2*t) (1000*η) := by
  intro v hv
  have hb := samples_bound tune (blue.spec.mono fun _ hi => hi.source_calm)
    (z := v) (hv.mono fun _ hi k => (hi k).le)
  refine transfer P tail safe x ht tune.1.le short hb ?_
  filter_upwards [hv,blue.spec] with i hi he
  exact inBand_rows fun k => he.band _ (hi k).le

end CauchyEstimate
open CauchyEstimate

/-- Cauchy's bound from the elementary leakage laws. -/
theorem CauchyBound.of_estimates [ShearLaws] : CauchyBound where
  of_span P _ _ _ _ p hb o fix := safe_of_span P p hb o fix
  bound blue tune := target_bound blue tune
  estimate P _ tail _ _ _ _ η H _ _ blue tune _ _ _ _ _ _ q o x y safe short deep success := by
    obtain ⟨L,hl,hb⟩ := q.iterate (Inner P x blue.g H) (Outer P x x blue.g)
      (terminal tune tail safe q.t_pos.le short)
      (fun _ _ hs h => rebound tune tail q safe deep success hs h false)
      (fun s δ _ _ hδ hd h => shrink P tune
        (blue.spec.mono fun _ hi => hi.source_calm) s δ hδ hd h)
    refine (finish P blue tune (rebound tune tail q safe deep success (le_refl 0) hl true)).trans ?_
    linarith only [hb,q.eta_pos]

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end
end
