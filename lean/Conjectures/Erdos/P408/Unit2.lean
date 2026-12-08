import Conjectures.Erdos.P408.Unit1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Bound
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Order.Compact

section
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E: Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g: ℂ → E} {z w p c A: ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)
noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)
noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y
noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂
lemma HIntegral_symm :
    HIntegral f x₁ x₂ y = -HIntegral f x₂ x₁ y := integral_symm _ _

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im
noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w
noncomputable def UpperUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' T +
    I • (∫ y : ℝ in Ici T, f (σ' + y * I)) -
    I • (∫ y : ℝ in Ici T, f (σ + y * I))
noncomputable def LowerUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' (-T) -
    I • (∫ y : ℝ in Iic (-T), f (σ' + y * I)) +
    I • (∫ y : ℝ in Iic (-T), f (σ + y * I))
noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)
noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ
lemma verticalIntegral_split_three (a b: ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [VerticalIntegral, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]
lemma DiffVertRect_eq_UpperLowerUs {σ σ' T: ℝ}
    (f_int_σ : Integrable (fun (t : ℝ) ↦ f (σ + t * I)))
    (f_int_σ' : Integrable (fun (t : ℝ) ↦ f (σ' + t * I))) :
    VerticalIntegral f σ' - VerticalIntegral f σ -
      RectangleIntegral f (σ - I * T) (σ' + I * T) =
    UpperUIntegral f σ σ' T - LowerUIntegral f σ σ' T := by
  rw [verticalIntegral_split_three (-T) T f_int_σ, verticalIntegral_split_three (-T) T f_int_σ']
  simp only [RectangleIntegral, UpperUIntegral, LowerUIntegral]
  simp only [sub_re, mul_re, I_re, add_re, ofReal_re, I_im, ofReal_im, sub_im, mul_im, add_im]
  ring_nf
  abel
abbrev HolomorphicOn (f: ℂ → E) (s: Set ℂ): Prop :=
    DifferentiableOn ℂ f s
theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩
theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)
theorem RectangleIntegral_congr (h: Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩
theorem RectangleIntegral'_congr (h: Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]
theorem rectangleIntegral_symm (f: ℂ → E) (z w: ℂ) :
    RectangleIntegral f z w = RectangleIntegral f w z := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, intervalIntegral.integral_symm w.re,
    intervalIntegral.integral_symm w.im, sub_neg_eq_add, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, neg_add_eq_sub, sub_add_eq_add_sub]
theorem rectangleIntegral_symm_re (f: ℂ → E) (z w: ℂ) :
    RectangleIntegral f (w.re + z.im * I) (z.re + w.im * I) = -RectangleIntegral f z w := by
  simp only [RectangleIntegral, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add, neg_sub, ← sub_eq_zero, sub_zero]
  rw [HIntegral_symm (y := z.im), HIntegral_symm (y := w.im)]
  abel
def RectangleBorderIntegrable (f: ℂ → E) (z w: ℂ): Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im
theorem RectangleBorderIntegrable.add {f g: ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf: ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf: ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩
theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)
theorem HolomorphicOn.rectangleBorderIntegrable (hf: HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable
lemma RectangleIntegralHSplit {a x₀ x₁ y₀ y₁: ℝ}
    (f_int_x₀_a_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume x₀ a)
    (f_int_a_x₁_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume a x₁)
    (f_int_x₀_a_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume x₀ a)
    (f_int_a_x₁_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume a x₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_x₀_a_bot f_int_a_x₁_bot
  have h₂ := integral_add_adjacent_intervals f_int_x₀_a_top f_int_a_x₁_top
  have h₁' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₀ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₀ * I) := by
    simpa [add_comm] using h₁
  have h₂' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₁ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₁ * I) := by
    simpa [add_comm] using h₂
  rw [← h₁', ← h₂']
  have hcomm₁ :
      ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₀ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  have hcomm₂ :
      ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₁ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  rw [hcomm₁, hcomm₂]
  abel
lemma RectangleIntegralHSplit' {a x₀ x₁ y₀ y₁: ℝ}
    (ha : a ∈ [[x₀, x₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) :=
  RectangleIntegralHSplit
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
lemma RectangleIntegralVSplit {b x₀ x₁ y₀ y₁: ℝ}
    (f_int_y₀_b_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume y₀ b)
    (f_int_b_y₁_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume b y₁)
    (f_int_y₀_b_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume y₀ b)
    (f_int_b_y₁_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume b y₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_y₀_b_left f_int_b_y₁_left
  have h₂ := integral_add_adjacent_intervals f_int_y₀_b_right f_int_b_y₁_right
  rw [← h₁, ← h₂]
  module
lemma RectangleIntegralVSplit' {b x₀ x₁ y₀ y₁: ℝ}
    (hb : b ∈ [[y₀, y₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) :=
  RectangleIntegralVSplit
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)

lemma RectanglePullToNhdOfPole' [CompleteSpace E] {z₀ z₁ z₂ z₃ p: ℂ}
    (h_orientation : z₀.re ≤ z₃.re ∧ z₀.im ≤ z₃.im ∧
      z₁.re ≤ z₂.re ∧ z₁.im ≤ z₂.im)
    (hp : Rectangle z₁ z₂ ∈ 𝓝 p) (hz : Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃)
    (fHolo : HolomorphicOn f (Rectangle z₀ z₃ \ {p})) :
    RectangleIntegral f z₀ z₃ = RectangleIntegral f z₁ z₂ := by
  obtain ⟨hz₀_re, hz₀_im, hz₁_re, hz₁_im⟩ := h_orientation
  have := rect_subset_iff.mp hz
  rw [Rectangle, uIcc_of_le hz₀_re, uIcc_of_le hz₀_im] at this
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := this
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ :=
    (uIoo_of_le hz₁_re) ▸ (uIoo_of_le hz₁_im) ▸ rectangle_mem_nhds_iff.mp hp
  obtain ⟨_, _, _, _⟩ := show
      p.re < z₂.re ∧ p.re < z₃.re ∧ p.im < z₂.im ∧ p.im < z₃.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨_, _, _, _⟩ := show
      z₀.re < p.re ∧ z₁.re < p.re ∧ z₀.im < p.im ∧ z₁.im < p.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have fCont := fHolo.continuousOn
  have hbot : RectangleBorderIntegrable f (↑z₀.re + ↑z₀.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have htop : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have hleft : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  have hright : RectangleBorderIntegrable f (↑z₁.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  all_goals try {
    refine ContinuousOn.rectangleBorder_integrable
      (fCont.mono (rectangleBorder_subset_punctured_rect ?_ ?_))
    · simp_all
    · simpa using ⟨by linarith, by linarith, by linarith, by linarith⟩
  }
  have hbot' : z₁.im ∈ [[z₀.im, z₃.im]] := ?_
  have htop' : z₂.im ∈ [[z₁.im, z₃.im]] := ?_
  have hleft' : z₁.re ∈ [[z₀.re, z₃.re]] := ?_
  have hright' : z₂.re ∈ [[z₁.re, z₃.re]] := ?_
  all_goals try {
    rw [Set.uIcc_of_le]
    constructor
    all_goals assumption
  }
  have hbot'' : Rectangle (↑z₀.re + ↑z₀.im * I) (↑z₃.re + ↑z₁.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have htop'' : Rectangle (↑z₀.re + ↑z₂.im * I) (↑z₃.re + ↑z₃.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hleft'' : Rectangle (↑z₀.re + ↑z₁.im * I) (↑z₁.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hright'' : Rectangle (↑z₂.re + ↑z₁.im * I) (↑z₃.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  all_goals try { apply rectangle_subset_punctured_rect <;> simp_all }
  have h₁ := RectangleIntegralVSplit' hbot' hbot
  have h₂ := fHolo.vanishesOnRectangle hbot''
  have h₃ := RectangleIntegralVSplit' htop' htop
  have h₄ := fHolo.vanishesOnRectangle htop''
  have h₅ := RectangleIntegralHSplit' hleft' hleft
  have h₆ := fHolo.vanishesOnRectangle hleft''
  have h₇ := RectangleIntegralHSplit' hright' hright
  have h₈ := fHolo.vanishesOnRectangle hright''
  simp only [re_add_im] at *
  linear_combination (norm := module) h₁ + h₂ + h₃ + h₄ + h₅ + h₆ + h₇ + h₈
lemma RectanglePullToNhdOfPole [CompleteSpace E] {z w p: ℂ}
    (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral f z w = RectangleIntegral f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, SmallSquareInRectangle hp]
  intro c ⟨cpos, _⟩ hc
  simp_rw [mul_comm I]
  exact RectanglePullToNhdOfPole' (by simp_all [cpos.le])
    (square_mem_nhds p (ne_of_gt cpos)) hc fHolo

theorem ResidueTheoremAtOrigin_aux1c (a b: ℝ) :
    let f : ℝ → ℂ := fun y => (y + I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable



theorem RectangleIntegral.const_smul (f: ℂ → E) (z w c: ℂ) :
    RectangleIntegral (fun s => c • f s) z w = c • RectangleIntegral f z w := by
  simp [RectangleIntegral, HIntegral, VIntegral, smul_add, smul_sub, smul_smul, mul_comm]
theorem RectangleIntegral.const_mul' (f: ℂ → E) (z w c: ℂ) :
    RectangleIntegral' (fun s => c • f s) z w = c • RectangleIntegral' f z w := by
  simp [RectangleIntegral', RectangleIntegral.const_smul, smul_smul]
  ring_nf
theorem RectangleIntegral.translate (f: ℂ → E) (z w p: ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]
theorem RectangleIntegral.translate' (f: ℂ → E) (z w p: ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]
lemma Complex.inv_re_add_im: (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring
lemma sq_add_sq_ne_zero (hy: y ≠ 0): x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]
lemma continuous_self_div_sq_add_sq (hy: y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)
lemma integral_self_div_sq_add_sq (hy: y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)
lemma integral_const_div_sq_add_sq (hy: y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring
set_option maxHeartbeats 1000000 in
lemma integral_const_div_self_add_im (hy: y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    have hd : Continuous (fun x : ℝ => (x ^ 2 + y ^ 2)⁻¹) :=
      ((continuous_id.pow 2).add continuous_const).inv₀ (fun _ => sq_add_sq_ne_zero hy)
    have hc : Continuous (fun x : ℝ => (A * I * (y : ℂ)) * (((x ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ)) :=
      continuous_const.mul (continuous_ofReal.comp hd)
    simpa only [ofReal_inv, ofReal_add, ofReal_pow, div_eq_mul_inv] using hc
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]
lemma integral_const_div_re_add_self (hx: x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]
lemma ResidueTheoremAtOrigin' {z w c: ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf
theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]
lemma ResidueTheoremAtOrigin :
    RectangleIntegral' (fun s ↦ 1 / s) (-1 - I) (1 + I) = 1 := by
  rw [RectangleIntegral', ResidueTheoremAtOrigin']
  all_goals simp [field]
set_option maxHeartbeats 1000000 in
lemma ResidueTheoremOnRectangleWithSimplePole {f g: ℂ → ℂ} {z w p A: ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have principalPart' : Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply, ← principalPart hs, Pi.sub_apply, sub_add_cancel]
  have : Set.EqOn f (g + (fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior)⟩
  rw [RectangleIntegral'_congr this]
  have t1 : RectangleBorderIntegrable g z w :=
    gHolo.rectangleBorderIntegrable
  have t2 : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_, hs⟩
      exact hs
  have t3 : RectangleBorderIntegrable (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [RectangleIntegral', RectangleBorderIntegrable.add t1 t3, smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior
lemma IsBigO_to_BddAbove {f: ℂ → ℂ} {p: ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U
theorem BddAbove_on_rectangle_of_bdd_near {z w p: ℂ} {f: ℂ → ℂ}
    (f_cont : ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, V_in_nhds, V_prop⟩ := IsBigO_to_BddAbove f_near_p
  rw [mem_nhds_iff] at V_in_nhds
  obtain ⟨W, W_subset, W_open, p_in_W⟩ := V_in_nhds
  set U := Rectangle z w
  have : U \ {p} = (U \ W) ∪ ((U ∩ W) \ {p}) := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
    constructor
    · intro ⟨xu, x_not_p⟩
      tauto
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
      · refine ⟨h1, ?_⟩
        intro h
        rw [← h] at p_in_W
        exact h2 p_in_W
      · tauto
  rw [this, image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · apply IsCompact.diff _ W_open
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    · apply f_cont.norm.mono
      apply Set.sdiff_subset_sdiff_right
      simpa
  · exact V_prop.mono
      (image_mono <| Set.sdiff_subset_sdiff_left <| subset_trans inter_subset_right W_subset)
set_option maxHeartbeats 1000000 in
theorem ResidueTheoremOnRectangleWithSimplePole' {f: ℂ → ℂ} {z w p A: ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p}))
    (near_p : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = A := by
  set g := f - (fun s ↦ A / (s - p))
  have gHolo : HolomorphicOn g (Rectangle z w \ {p}) := by
    apply DifferentiableOn.sub fHolo
    intro s hs
    have : s - p ≠ 0 := sub_ne_zero.mpr hs.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have := BddAbove_on_rectangle_of_bdd_near gHolo.continuousOn near_p
  obtain ⟨h, ⟨hHolo, hEq⟩⟩ := existsDifferentiableOn_of_bddAbove pInRectInterior gHolo this
  exact ResidueTheoremOnRectangleWithSimplePole zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq
def HasSimplePolesOn (f: ℂ → ℂ) (s: Set ℂ): Prop :=
  ∀ z ∈ s, (-1 : ℤ) ≤ meromorphicOrderAt f z
lemma HasSimplePolesOn.mono {f: ℂ → ℂ} {s t: Set ℂ}
    (h : HasSimplePolesOn f t) (hst : s ⊆ t) : HasSimplePolesOn f s := by
  intro z hz
  exact h z (hst hz)
noncomputable def residue (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin z₀ {z₀}ᶜ) (fun z ↦ (z - z₀) * f z)
noncomputable def sumResiduesIn (f : ℂ → ℂ) (S : Set ℂ) : ℂ :=
  ∑' z : S, residue f z
lemma residue_eq_of_tendsto {f: ℂ → ℂ} {p c: ℂ}
    (h : Filter.Tendsto (fun z ↦ (z - p) * f z) (nhdsWithin p {p}ᶜ) (nhds c)) :
    residue f p = c := by
  unfold residue
  exact h.limUnder_eq

lemma simplePole_sub_residue_isBigO_one {f: ℂ → ℂ} {p: ℂ}
    (hf : MeromorphicAt f p) (hord : meromorphicOrderAt f p = (-1 : ℤ)) :
    (f - (fun z ↦ residue f p / (z - p))) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨g, hg_analytic, hg_ne, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hord
  have hres : residue f p = g p :=
    residue_eq_of_tendsto (hg_analytic.continuousAt.continuousWithinAt.tendsto.congr'
      (show (fun z ↦ (z - p) * f z) =ᶠ[nhdsWithin p {p}ᶜ] g from by
        filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
        simp [hz, sub_ne_zero.mpr hz_ne]).symm)
  have hdslope : (fun z ↦ (z - p)⁻¹ * (g z - g p)) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
    have hcont : ContinuousAt (dslope g p) p :=
      continuousAt_dslope_same.2 hg_analytic.differentiableAt
    have hbig : dslope g p =O[nhds p] (1 : ℂ → ℂ) :=
      hcont.norm.isBoundedUnder_le.isBigO_one ℂ
    have hbig_ne : dslope g p =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) :=
      IsBigO.mono hbig inf_le_left
    simpa [slope] using! hbig_ne.congr' (dslope_eventuallyEq_slope_nhdsNE (f := g) (a := p)) .rfl
  refine hdslope.congr' ?_ .rfl
  filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
  simp [hz, hres, div_eq_mul_inv, sub_eq_add_neg]; ring
private lemma intervalIntegral_congr_ae_of_codiscreteWithin_along_path
    {f g : ℂ → ℂ} {R : Set ℂ}
    (heq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    {a b : ℝ} {p : ℝ → ℂ}
    (hp_an : AnalyticOnNhd ℝ p (Set.uIcc a b))
    (hp_nonconst : ∀ x ∈ Set.uIcc a b, ¬Filter.EventuallyConst p (nhds x))
    (hp_maps : Set.MapsTo p (Set.uIcc a b) R) :
    ∫ x in a..b, f (p x) = ∫ x in a..b, g (p x) := by
  refine intervalIntegral.integral_congr_ae_restrict (μ := volume) ?_
  apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
  change {x : ℝ | f (p x) = g (p x)} ∈ Filter.codiscreteWithin (Set.uIoc a b)
  simpa [Set.preimage] using Filter.codiscreteWithin_mono Set.uIoc_subset_uIcc
    (hp_an.preimage_mem_codiscreteWithin hp_nonconst
      (Filter.codiscreteWithin_mono
        (by intro s hs; rcases hs with ⟨x, hx, rfl⟩; exact hp_maps hx) heq))
private lemma meromorphicOrderAt_eq_neg_one_of_simplePole
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    meromorphicOrderAt f p = (-1 : ℤ) := by
  lift meromorphicOrderAt f p to ℤ using hpneg.ne_top with n hn
  have hsimple : (-1 : ℤ) ≤ n := WithTop.coe_le_coe.mp (hn ▸ hf_simple p hpU)
  have hneg : n < 0 := by exact_mod_cast hpneg
  have hn1 : n = -1 := by omega
  simp [hn1]
private lemma residue_toMeromorphicNFOn_eq_residue
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_mero : MeromorphicOn f U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    residue (toMeromorphicNFOn f U) p = residue f p := by
  have hmero : MeromorphicAt f p := hf_mero p hpU
  have h_exists : ∃ c, Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds c) := by
    have hmul_mero : MeromorphicAt (fun z : ℂ ↦ (z - p) * f z) p :=
      (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p).mul hmero
    have hmul_nonneg : 0 ≤ meromorphicOrderAt (fun z : ℂ ↦ (z - p) * f z) p := by
      change 0 ≤ meromorphicOrderAt ((fun z ↦ z - p) * f) p
      rw [meromorphicOrderAt_mul (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p) hmero,
        meromorphicOrderAt_id_sub_const,
        meromorphicOrderAt_eq_neg_one_of_simplePole hpU hf_simple hpneg]
      norm_num
    exact tendsto_nhds_of_meromorphicOrderAt_nonneg hmul_mero hmul_nonneg
  have h_tendsto : Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds (residue f p)) := by
    simpa [residue] using tendsto_nhds_limUnder h_exists
  have h_eq :
      (fun z ↦ (z - p) * toMeromorphicNFOn f U z) =ᶠ[nhdsWithin p ({p}ᶜ)]
        (fun z ↦ (z - p) * f z) := by
    filter_upwards [hf_mero.toMeromorphicNFOn_eq_self_on_nhdsNE hpU] with z hz
    simp [hz]
  exact residue_eq_of_tendsto
    (h_tendsto.congr' h_eq.symm)
private lemma horizontalPath_not_eventuallyConst (h: ℝ) (x: ℝ) :
    ¬Filter.EventuallyConst (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * Complex.I)
  have hconst : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact one_ne_zero (hpath.unique hconst)
lemma verticalPath_not_eventuallyConst (r: ℝ) (x: ℝ) :
    ¬Filter.EventuallyConst (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) Complex.I x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).const_add (r : ℂ)
  have hconst : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact Complex.I_ne_zero (hpath.unique hconst)
private lemma HIntegral_congr_codiscreteWithin {f g: ℂ → ℂ} {R: Set ℂ} {a b c: ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ x ∈ Set.uIcc a b, (↑x + ↑c * Complex.I) ∈ R) :
    HIntegral f a b c = HIntegral g a b c := by
  unfold HIntegral
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro x _; exact (Complex.ofRealCLM.analyticAt x).add analyticAt_const)
    (fun x _ ↦ horizontalPath_not_eventuallyConst c x) hmaps
private lemma VIntegral_congr_codiscreteWithin {f g: ℂ → ℂ} {R: Set ℂ} {c a b: ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ y ∈ Set.uIcc a b, (↑c + ↑y * Complex.I) ∈ R) :
    VIntegral f c a b = VIntegral g c a b := by
  unfold VIntegral; simp only [smul_eq_mul]; congr 1
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro y _; exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt y).mul analyticAt_const))
    (fun x _ ↦ verticalPath_not_eventuallyConst c x) hmaps
private lemma rectangleIntegral'_toMeromorphicNFOn_eq {f: ℂ → ℂ} {z w: ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w)) :
    RectangleIntegral' f z w = RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w := by
  classical
  let R : Set ℂ := Rectangle z w
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  have h_eq : {s : ℂ | f s = fNF s} ∈ Filter.codiscreteWithin R := by
    simpa [Filter.EventuallyEq, Filter.Eventually, fNF] using
      (toMeromorphicNFOn_eqOn_codiscrete (f := f) (U := R) f_mero)
  have hbot := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_im z w)
  have htop := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_im z w)
  have hright := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_re z w)
  have hleft := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_re z w)
  unfold RectangleIntegral'; congr 1; unfold RectangleIntegral
  rw [hbot, htop, hright, hleft]
set_option maxHeartbeats 1000000 in
private lemma principalPart_meromorphicOn {R: Set ℂ} {polesFin: Finset ℂ} {c: ℂ → ℂ} :
    MeromorphicOn (fun s ↦ ∑ p ∈ polesFin, c p / (s - p)) R := by
  intro x _
  refine MeromorphicAt.fun_sum (G := fun p s ↦ c p / (s - p)) ?_
  intro p _
  exact (analyticAt_const.meromorphicAt.div
    ((analyticAt_id.sub analyticAt_const).meromorphicAt))
private lemma sub_principalPart_analyticAt_of_not_mem_poles
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {x : ℂ}
    (h_nf : MeromorphicNFAt f x)
    (hxnp : x ∉ polesFin)
    (hxneg : 0 ≤ meromorphicOrderAt f x) :
    AnalyticAt ℂ (f - fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
  have h_f_analytic : AnalyticAt ℂ f x :=
    h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 hxneg
  have h_principal_analytic : AnalyticAt ℂ (fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
    refine Finset.analyticAt_fun_sum polesFin ?_
    intro p hp
    have hxp : x ≠ p := by
      intro heq
      subst heq
      exact hxnp hp
    have : AnalyticAt ℂ (fun z : ℂ ↦ residue f p / (z - p)) x := by
      fun_prop (disch := exact sub_ne_zero.mpr hxp)
    simpa using this
  exact h_f_analytic.sub h_principal_analytic
private lemma meromorphicOrderAt_sub_principalPart_nonneg
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {p : ℂ}
    (hpFin : p ∈ polesFin)
    (h_mero : MeromorphicAt f p)
    (h_ord : meromorphicOrderAt f p = -1) :
    0 ≤ meromorphicOrderAt (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) p := by
  have hcore : (f - fun z ↦ residue f p / (z - p)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    exact simplePole_sub_residue_isBigO_one h_mero h_ord
  let rest : ℂ → ℂ := fun z ↦ ∑ q ∈ polesFin.erase p, residue f q / (z - q)
  have hrest_cont : ContinuousAt rest p := by
    dsimp [rest]
    refine tendsto_finsetSum _ (fun q hq ↦ ?_)
    have hpq : p - q ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm
    have h_cont : ContinuousAt (fun z : ℂ ↦ residue f q / (z - q)) p := by
      fun_prop (disch := exact hpq)
    exact h_cont
  have hrest : rest =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have hbig : rest =O[nhds p] (1 : ℂ → ℂ) :=
      hrest_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono hbig inf_le_left
  have hraw_big : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have htmp : (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) :=
      hcore.sub hrest
    have hdecomp : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =
        (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) := by
      funext z
      dsimp [rest]
      rw [← Finset.add_sum_erase (s := polesFin) (f := fun q ↦ residue f q / (z - q)) hpFin]
      simp [sub_eq_add_neg, add_assoc, add_comm]
    simpa [hdecomp, rest] using htmp
  by_contra hneg
  have hnorm : Filter.Tendsto (fun z : ℂ ↦ ‖(f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) z‖) (nhdsWithin p ({p}ᶜ)) Filter.atTop := by
    rw [tendsto_norm_atTop_iff_cobounded]
    exact tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.mp hneg)
  exact (Filter.not_isBoundedUnder_of_tendsto_atTop hnorm) hraw_big.isBoundedUnder_le
private lemma holoPart_holomorphicOn {f: ℂ → ℂ} {z w: ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w))
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    HolomorphicOn (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
      fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) (Rectangle z w) := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart := toMeromorphicNFOn (fNF - principalPart) R
  have h_fNF_mero : MeromorphicOn fNF R := by
    simpa [fNF] using
      (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
  have h_principalPart_mero : MeromorphicOn principalPart R := principalPart_meromorphicOn
  have h_raw_mero : MeromorphicOn (fNF - principalPart) R := h_fNF_mero.sub h_principalPart_mero
  intro x hx
  have h_raw_nonneg : 0 ≤ meromorphicOrderAt (fNF - principalPart) x := by
    by_cases hxp : x ∈ poles
    · have hpFin : x ∈ polesFin := by simpa [polesFin, poles] using hxp
      have hord : meromorphicOrderAt f x = (-1 : ℤ) :=
        meromorphicOrderAt_eq_neg_one_of_simplePole hxp.1 f_simple_poles hxp.2
      have hordNF : meromorphicOrderAt fNF x = (-1 : ℤ) := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hxp.1)]
        exact hord
      exact meromorphicOrderAt_sub_principalPart_nonneg hpFin (h_fNF_mero x hxp.1) hordNF
    · have hxnp : x ∉ polesFin := by
        intro h
        exact hxp (by simpa [polesFin, poles] using h)
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF x := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hx)]
        exact le_of_not_gt fun hxneg => hxp ⟨hx, hxneg⟩
      have h_fNF_nf : MeromorphicNFAt fNF x := by
        simpa [fNF] using
          (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hx)
      exact (sub_principalPart_analyticAt_of_not_mem_poles h_fNF_nf hxnp h_fNF_nonneg).meromorphicOrderAt_nonneg
  have h_nf : MeromorphicNFAt holoPart x := by
    simpa [holoPart] using
      (meromorphicNFOn_toMeromorphicNFOn (f := fNF - principalPart) (U := R) hx)
  have h_ord :
      meromorphicOrderAt holoPart x = meromorphicOrderAt (fNF - principalPart) x := by
    simpa [holoPart] using
      (meromorphicOrderAt_toMeromorphicNFOn (f := fNF - principalPart) (U := R) h_raw_mero hx)
  exact (h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 (h_ord.symm ▸ h_raw_nonneg)).differentiableAt.differentiableWithinAt
private lemma principalPart_borderIntegrable {f: ℂ → ℂ} {z w: ℂ}
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp f_no_poles_boundary
    ((by simpa [polesFin, poles] using hp : p ∈ poles).2) (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ residue fNF p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt
private lemma rectangle_mem_nhds_of_interior {z w p: ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (hpR : p ∈ Rectangle z w) (hpnot : p ∉ RectangleBorder z w) :
    Rectangle z w ∈ nhds p := by
  rw [mem_Rect zRe_le_wRe zIm_le_wIm] at hpR
  have hp_re_left : z.re < p.re :=
    lt_of_le_of_ne hpR.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_re_right : p.re < w.re :=
    lt_of_le_of_ne hpR.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_im_left : z.im < p.im :=
    lt_of_le_of_ne hpR.2.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  have hp_im_right : p.im < w.im :=
    lt_of_le_of_ne hpR.2.2.2 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  rw [rectangle_mem_nhds_iff, mem_reProdIm, Set.uIoo_of_le zRe_le_wRe, Set.uIoo_of_le zIm_le_wIm]
  exact ⟨⟨hp_re_left, hp_re_right⟩, ⟨hp_im_left, hp_im_right⟩⟩
private lemma sum_div_rectangleBorderIntegrable {z w: ℂ} {S: Finset ℂ}
    (hS_disjoint : Disjoint (RectangleBorder z w) S) (c : ℂ → ℂ) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w := by
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp hS_disjoint hp (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ c p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt
private lemma rectangleIntegral'_sum_div_sub {z w: ℂ} (zRe_le_wRe: z.re ≤ w.re) (zIm_le_wIm: z.im ≤ w.im)
    {S : Finset ℂ} (hS_subset : (S : Set ℂ) ⊆ Rectangle z w)
    (hS_disjoint : Disjoint (RectangleBorder z w) S)
    (c : ℂ → ℂ) :
    RectangleIntegral' (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w = ∑ p ∈ S, c p := by
  classical
  have h_partial_border : ∀ (S' : Finset ℂ), S' ⊆ S → RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
    intro S' hS'
    exact sum_div_rectangleBorderIntegrable (Disjoint.mono_right hS' hS_disjoint) c
  have h_term_integral : ∀ {p : ℂ}, p ∈ S → RectangleIntegral' (fun s ↦ c p / (s - p)) z w = c p :=
    fun {p} hp => ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm
      (rectangle_mem_nhds_of_interior zRe_le_wRe zIm_le_wIm
        (hS_subset hp) (Set.disjoint_right.mp hS_disjoint hp))
  have h_partial_integral :
      ∀ (S' : Finset ℂ), S' ⊆ S →
        RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w =
          ∑ p ∈ S', c p := by
    intro S' hS'
    revert hS'
    refine Finset.induction_on S' ?_ ?_
    · intro _
      simp [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral]
    · intro a S' ha ih hS'
      obtain ⟨haFin, hSsub⟩ := Finset.insert_subset_iff.mp hS'
      have hterm_border :
          RectangleBorderIntegrable (fun s ↦ c a / (s - a)) z w :=
        by simpa using h_partial_border ({a} : Finset ℂ) (Finset.singleton_subset_iff.mpr haFin)
      have hfun :
          (fun s ↦ ∑ p ∈ insert a S', c p / (s - p)) =
            (fun s ↦ c a / (s - a)) +
              (fun s ↦ ∑ p ∈ S', c p / (s - p)) := by
        funext s; simp [Finset.sum_insert, ha]
      have h_add_primed :
          RectangleIntegral' ((fun s ↦ c a / (s - a)) + (fun s ↦ ∑ p ∈ S', c p / (s - p))) z w =
            RectangleIntegral' (fun s ↦ c a / (s - a)) z w +
              RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
        unfold RectangleIntegral'
        rw [RectangleBorderIntegrable.add hterm_border (h_partial_border S' hSsub), smul_add]
      rw [hfun, h_add_primed, h_term_integral haFin, ih hSsub, Finset.sum_insert ha]
  exact h_partial_integral S (by intro p hp; exact hp)
private lemma toMeromorphicNFOn_add_integral {f: ℂ → ℂ} {z w: ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w =
      RectangleIntegral' (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
        fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) z w +
      RectangleIntegral' (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_holoPart_border : RectangleBorderIntegrable holoPart z w :=
    (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).rectangleBorderIntegrable
  have h_fNF_eq :
      Set.EqOn fNF (holoPart + principalPart) (RectangleBorder z w) := by
    intro s hs
    have hsR : s ∈ R := rectangleBorder_subset_rectangle z w hs
    have hsnp : s ∉ poles := fun hsp => Set.disjoint_right.mp f_no_poles_boundary hsp.2 hs
    have hraw_analytic : AnalyticAt ℂ (fNF - principalPart) s := by
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF s := by
        rw [show meromorphicOrderAt fNF s = meromorphicOrderAt f s by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hsR)]
        exact le_of_not_gt fun hsneg => hsnp ⟨hsR, hsneg⟩
      exact sub_principalPart_analyticAt_of_not_mem_poles
        (by simpa [fNF] using meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hsR)
        (fun h => hsnp (by simpa [polesFin, poles] using h))
        h_fNF_nonneg
    have hs_eq : holoPart s = (fNF - principalPart) s := by
      rw [show holoPart = toMeromorphicNFOn (fNF - principalPart) R by rfl]
      have h_fNF_mero : MeromorphicOn fNF R := by
        simpa [fNF] using (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
      have hf_sub_mero : MeromorphicOn (fNF - principalPart) R :=
        h_fNF_mero.sub principalPart_meromorphicOn
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (f := fNF - principalPart) (U := R) hf_sub_mero hsR]
      exact congr_fun (toMeromorphicNFAt_eq_self.2 hraw_analytic.meromorphicNFAt) s
    calc
      fNF s = (fNF - principalPart) s + principalPart s := by simp
      _ = holoPart s + principalPart s := by rw [← hs_eq]
  rw [RectangleIntegral'_congr h_fNF_eq, RectangleIntegral',
    RectangleBorderIntegrable.add h_holoPart_border
      (principalPart_borderIntegrable f_no_poles_boundary f_poles_finite), smul_add]
lemma RectangleIntegral'_eq_sumResiduesIn {f: ℂ → ℂ} {z w: ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' f z w = sumResiduesIn f (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}) := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_residue_congr : sumResiduesIn f poles = sumResiduesIn fNF poles := by
    rw [sumResiduesIn, sumResiduesIn]
    apply tsum_congr
    intro p
    exact (residue_toMeromorphicNFOn_eq_residue p.2.1 f_mero f_simple_poles p.2.2).symm
  have h_principalPart_integral : RectangleIntegral' principalPart z w = sumResiduesIn fNF poles := by
    have h_sum : RectangleIntegral' principalPart z w = ∑ p ∈ polesFin, residue fNF p := by
      apply rectangleIntegral'_sum_div_sub zRe_le_wRe zIm_le_wIm
      · intro p hp
        dsimp [polesFin, poles, R] at hp
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hp
        exact hp.1
      · exact Disjoint.mono_right (by rw [f_poles_finite.coe_toFinset]; exact Set.inter_subset_right) f_no_poles_boundary
    rw [h_sum]
    have h_eq_poles : poles = ↑polesFin := by
      dsimp [poles, polesFin, R]
      exact f_poles_finite.coe_toFinset.symm
    rw [sumResiduesIn, h_eq_poles,
      tsum_fintype (f := fun p : (polesFin : Set ℂ) => residue fNF p),
      ← Finset.sum_coe_sort polesFin]; rfl
  calc
    RectangleIntegral' f z w = RectangleIntegral' fNF z w := rectangleIntegral'_toMeromorphicNFOn_eq f_mero
    _ = RectangleIntegral' holoPart z w + RectangleIntegral' principalPart z w :=
      toMeromorphicNFOn_add_integral f_mero f_no_poles_boundary f_poles_finite f_simple_poles
    _ = 0 + sumResiduesIn fNF poles := by
      rw [h_principalPart_integral]
      rw [RectangleIntegral',
        (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).vanishesOnRectangle subset_rfl]
      simp
    _ = sumResiduesIn fNF poles := by simp
    _ = sumResiduesIn f poles := h_residue_congr.symm


end

section
open Asymptotics Complex ComplexConjugate Topology Filter Real MeasureTheory Set
open scoped Interval
lemma zeroTendstoDiff (L₁ L₂: ℂ) (f: ℝ → ℂ) (h: ∀ᶠ T in atTop, f T = 0)
    (h' : Tendsto f atTop (𝓝 (L₂ - L₁))) : L₁ = L₂ := by
  rw [← zero_add L₁, ← @eq_sub_iff_add_eq]
  exact tendsto_nhds_unique (EventuallyEq.tendsto h) h'
lemma RectangleIntegral_tendsTo_VerticalIntegral {σ σ' : ℝ} {f: ℂ → ℂ}
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (T : ℝ) ↦ RectangleIntegral f (σ - I * T) (σ' + I * T)) atTop
      (𝓝 (VerticalIntegral f σ' - VerticalIntegral f σ)) := by
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add, zero_sub, add_im]
  apply Tendsto.sub
  · rewrite [← zero_add (VerticalIntegral _ _), ← zero_sub_zero]
    apply Tendsto.add <| Tendsto.sub (hbot.comp tendsto_neg_atTop_atBot) htop
    exact (intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul I
  · exact (intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id).const_smul I
lemma verticalIntegral_eq_verticalIntegral {σ σ' : ℝ} {f: ℂ → ℂ}
    (hf : HolomorphicOn f ([[σ, σ']] ×ℂ univ))
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    VerticalIntegral f σ = VerticalIntegral f σ' := by
  refine zeroTendstoDiff _ _ _ (univ_mem' fun _ ↦ ?_)
    (RectangleIntegral_tendsTo_VerticalIntegral hbot htop hleft hright)
  exact integral_boundary_rect_eq_zero_of_differentiableOn f _ _
    (hf.mono fun z hrect ↦ ⟨by simpa using hrect.1, trivial⟩)
lemma verticalIntegral_sub_verticalIntegral_eq_squareIntegral
    {σ σ' : ℝ} {f : ℂ → ℂ} {p : ℂ} (hσ : σ < p.re ∧ p.re < σ')
    (hf : HolomorphicOn f (Icc σ σ' ×ℂ univ \ {p}))
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop :
      Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    ∀ᶠ (c : ℝ) in 𝓝[>] 0, VerticalIntegral f σ' - VerticalIntegral f σ =
    RectangleIntegral f (-c - c * I + p) (c + c * I + p) := by
  have : Icc σ σ' ×ℂ univ ∈ 𝓝 p := by
    rw [← mem_interior_iff_mem_nhds, Complex.interior_reProdIm, interior_Icc, interior_univ]
    refine ⟨⟨?_, ?_⟩, trivial⟩ <;> linarith
  obtain ⟨c', hc'0, hc'⟩ := ((nhds_hasBasis_square p).1 _).mp this
  filter_upwards [Ioo_mem_nhdsGT hc'0] with c ⟨hc0, hcc'⟩
  have hsub : Square p c ⊆ Icc σ σ' ×ℂ univ := (square_subset_square hc0 hcc'.le).trans hc'
  apply tendsto_nhds_unique (RectangleIntegral_tendsTo_VerticalIntegral hbot htop hleft hright)
  apply Filter.EventuallyEq.tendsto
  filter_upwards [Filter.Ioi_mem_atTop ((c - p.im) ⊔ (c + p.im))] with y hy
  have : c - p.im < y ∧ c + p.im < y := sup_lt_iff.mp hy
  have : c + σ ≤ p.re := by simpa using (hsub ⟨left_mem_uIcc, left_mem_uIcc⟩).1.1
  have : c + p.re ≤ σ' := by simpa using (hsub ⟨right_mem_uIcc, right_mem_uIcc⟩).1.2
  apply RectanglePullToNhdOfPole'
  · simpa using ⟨by linarith, by linarith, by linarith⟩
  · exact square_mem_nhds p (ne_of_gt hc0)
  · apply RectSubRect' <;> simpa using by linarith
  · refine hf.mono (Set.sdiff_subset_sdiff ?_ subset_rfl)
    simpa [Rectangle, uIcc_of_lt (hσ.1.trans hσ.2)] using! fun x ⟨hx, _⟩ ↦ ⟨hx, trivial⟩
theorem tendsto_truncated_vertical_shift_with_simple_pole
    {σ σ' : ℝ} {f : ℂ → ℂ} {p A : ℂ} (hσ : σ < p.re ∧ p.re < σ')
    (hf : HolomorphicOn f (Icc σ σ' ×ℂ univ \ {p}))
    (hpole : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ))
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π * I) : ℂ) • VIntegral f σ (-T) T)
      atTop (𝓝 (VerticalIntegral' f σ' - A)) := by
  have hrect : ∀ᶠ T : ℝ in atTop,
      RectangleIntegral' f ((σ : ℂ) - I * (T : ℂ)) ((σ' : ℂ) + I * (T : ℂ)) = A := by
    filter_upwards [eventually_gt_atTop (|p.im| + 1)] with T hT
    have hTabs : |p.im| < T := by linarith
    have hTpos : 0 < T := lt_of_le_of_lt (abs_nonneg p.im) hTabs
    refine ResidueTheoremOnRectangleWithSimplePole' ?_ ?_ ?_ ?_ hpole
    · simp [le_of_lt (hσ.1.trans hσ.2)]
    · simp only [sub_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul,
        zero_add, zero_sub, add_im]
      linarith
    · rw [rectangle_mem_nhds_iff]
      simp only [mem_reProdIm, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
        mul_zero, sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add,
        zero_sub, add_im]
      constructor
      · rw [uIoo_of_lt (hσ.1.trans hσ.2)]
        exact ⟨hσ.1, hσ.2⟩
      · rw [uIoo_of_lt (by linarith)]
        exact abs_lt.mp hTabs
    · refine hf.mono (sdiff_subset_sdiff ?_ subset_rfl)
      intro z hz
      rw [Rectangle] at hz
      simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_self, sub_zero, add_re, add_zero, uIcc_of_le (le_of_lt (hσ.1.trans hσ.2)),
        mem_reProdIm] at hz
      exact ⟨hz.1, trivial⟩
  have hleft_eq : ∀ᶠ T : ℝ in atTop,
      (1 / (2 * π * I) : ℂ) • VIntegral f σ (-T) T =
        (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' (-T) -
          (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' T +
          (1 / (2 * π * I) : ℂ) • VIntegral f σ' (-T) T - A := by
    filter_upwards [hrect] with T hT
    have hT' : (1 / (2 * π * I) : ℂ) •
        RectangleIntegral f ((σ : ℂ) - I * (T : ℂ)) ((σ' : ℂ) + I * (T : ℂ)) = A := by
      simpa [RectangleIntegral'] using hT
    calc
      (1 / (2 * π * I) : ℂ) • VIntegral f σ (-T) T
          = (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' (-T) -
              (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' T +
              (1 / (2 * π * I) : ℂ) • VIntegral f σ' (-T) T -
              (1 / (2 * π * I) : ℂ) •
                RectangleIntegral f ((σ : ℂ) - I * (T : ℂ)) ((σ' : ℂ) + I * (T : ℂ)) := by
            simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
              ofReal_im, mul_zero, sub_self, sub_zero, sub_im, mul_im, one_mul, zero_add,
              zero_sub, add_re, add_zero, add_im]
            module
      _ = (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' (-T) -
              (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' T +
              (1 / (2 * π * I) : ℂ) • VIntegral f σ' (-T) T - A := by
            rw [hT']
  have hbotT :
      Tendsto (fun T : ℝ ↦ (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' (-T))
        atTop (𝓝 0) := by
    simpa [HIntegral] using
      (hbot.comp tendsto_neg_atTop_atBot).const_smul (1 / (2 * π * I) : ℂ)
  have htopT :
      Tendsto (fun T : ℝ ↦ (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' T)
        atTop (𝓝 0) := by
    simpa [HIntegral] using htop.const_smul (1 / (2 * π * I) : ℂ)
  have hrightT :
      Tendsto (fun T : ℝ ↦ (1 / (2 * π * I) : ℂ) • VIntegral f σ' (-T) T)
        atTop (𝓝 (VerticalIntegral' f σ')) := by
    simpa [VIntegral, VerticalIntegral', VerticalIntegral] using
      ((intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul
        I).const_smul (1 / (2 * π * I) : ℂ)
  have hA : Tendsto (fun _ : ℝ => A) atTop (𝓝 A) := tendsto_const_nhds
  have hsum := ((hbotT.sub htopT).add hrightT).sub hA
  have hleft_eq_symm := hleft_eq.mono (fun _ hT => hT.symm)
  simpa [sub_eq_add_neg, add_assoc] using (hsum.congr' hleft_eq_symm)

lemma RectangleIntegral_tendsTo_UpperU {σ σ' T: ℝ} {f: ℂ → ℂ}
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (U : ℝ) ↦ RectangleIntegral f (σ + I * T) (σ' + I * U)) atTop
      (𝓝 (UpperUIntegral f σ σ' T)) := by
  have h_re  (s : ℝ) (t : ℝ) : (s  + I * t).re = s  := by simp
  have h_im  (s : ℝ) (t : ℝ) : (s  + I * t).im = t  := by simp
  have hbot : Tendsto (fun (_ : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + T * I)) atTop
      (𝓝 <| ∫ (x : ℝ) in σ..σ', f (x + T * I)) := by exact tendsto_const_nhds
  have hvert (s : ℝ) (int : Integrable (fun (y : ℝ) ↦ f (s + y * I))) :
      Tendsto (fun (U : ℝ) ↦ I * ∫ (y : ℝ) in T..U, f (s + y * I)) atTop
        (𝓝 <| I * ∫ (y : ℝ) in Ioi T, f (s + y * I)) := by
    exact (intervalIntegral_tendsto_integral_Ioi T int.restrict tendsto_id).const_smul I
  have := ((hbot.sub htop).add (hvert σ' hright)).sub (hvert σ hleft)
  simpa only [RectangleIntegral, UpperUIntegral, h_re, h_im, sub_zero,
    ← integral_Ici_eq_integral_Ioi]
lemma RectangleIntegral_tendsTo_LowerU {σ σ' T: ℝ} {f: ℂ → ℂ}
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (U : ℝ) ↦ RectangleIntegral f (σ - I * U) (σ' - I * T)) atTop
      (𝓝 (- LowerUIntegral f σ σ' T)) := by
  have h_re  (s : ℝ) (t : ℝ) : (s  - I * t).re = s  := by simp
  have h_im  (s : ℝ) (t : ℝ) : (s  - I * t).im = -t  := by simp
  have hbot' :
      Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x - y * I)) atTop (𝓝 0) := by
    convert (hbot.comp tendsto_neg_atTop_atBot) using 1
    ext; simp only [Function.comp_apply, ofReal_neg, neg_mul]; rfl
  have htop : Tendsto (fun (_ : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x - T * I)) atTop
      (𝓝 <| ∫ (x : ℝ) in σ..σ', f (x - T * I)) := tendsto_const_nhds
  have hvert (s : ℝ) (int : Integrable (fun (y : ℝ) ↦ f (s + y * I))) :
      Tendsto (fun (U : ℝ) ↦ I * ∫ (y : ℝ) in -U..-T, f (s + y * I)) atTop
        (𝓝 <| I * ∫ (y : ℝ) in Iic (-T), f (s + y * I)) := by
    have := (intervalIntegral_tendsto_integral_Iic (-T) int.restrict tendsto_id).const_smul I
    convert! (this.comp tendsto_neg_atTop_atBot) using 1
  have := ((hbot'.sub htop).add (hvert σ' hright)).sub (hvert σ hleft)
  rw [zero_sub] at this
  simp_rw [RectangleIntegral, LowerUIntegral, HIntegral, VIntegral, h_re, h_im, ofReal_neg, neg_mul,
    neg_add_rev, neg_sub]
  have final :
      (((-∫ (x : ℝ) in σ..σ', f (↑x - ↑T * I)) +
          I * ∫ (y : ℝ) in Iic (-T), f (↑σ' + ↑y * I)) -
          I * ∫ (y : ℝ) in Iic (-T), f (↑σ + ↑y * I)) =
      (-(I * ∫ (y : ℝ) in Iic (-T), f (↑σ + ↑y * I)) +
        ((I * ∫ (y : ℝ) in Iic (-T), f (↑σ' + ↑y * I)) -
          ∫ (x : ℝ) in σ..σ', f (↑x - ↑T * I))) := by
    ring_nf
    congr
    ext
    ring_nf
  exact final ▸ this
lemma limitOfConstant {a: ℝ → ℂ} {σ: ℝ} (σpos: 0 < σ)
    (ha : ∀ (σ' : ℝ) (σ'' : ℝ) (_ : 0 < σ') (_ : 0 < σ''), a σ' = a σ'')
    (ha' : Tendsto a atTop (𝓝 0)) : a σ = 0 := by
  have := eventuallyEq_of_mem (mem_atTop σ) fun σ' h ↦ ha σ' σ (σpos.trans_le h) σpos
  exact tendsto_const_nhds_iff.mp (ha'.congr' this)
lemma limitOfConstantLeft {a: ℝ → ℂ} {σ: ℝ} (σlt: σ ≤ -3 / 2)
    (ha : ∀ (σ' : ℝ) (σ'' : ℝ) (_ : σ' ≤ -3 / 2) (_ : σ'' ≤ -3 / 2), a σ' = a σ'')
    (ha' : Tendsto a atBot (𝓝 0)) : a σ = 0 := by
  have := eventuallyEq_of_mem (mem_atBot (-3/2)) fun σ' h ↦ ha σ' σ h σlt
  exact tendsto_const_nhds_iff.mp (ha'.congr' this)
lemma tendsto_rpow_atTop_nhds_zero_of_norm_lt_one {x: ℝ} (xpos: 0 < x) (x_lt_one: x < 1)
    (C : ℝ) :
    Tendsto (fun (σ : ℝ) ↦ x ^ σ * C) atTop (𝓝 0) := by
  have := Tendsto.mul_const C (tendsto_rpow_atTop_of_base_lt_one x (by linarith) x_lt_one)
  simpa only [rpow_eq_pow, zero_mul] using this
lemma tendsto_rpow_atTop_nhds_zero_of_norm_gt_one {x: ℝ} (x_gt_one: 1 < x) (C: ℝ) :
    Tendsto (fun (σ : ℝ) ↦ x ^ σ * C) atBot (𝓝 0) := by
  have := (zero_lt_one.trans x_gt_one)
  have h := tendsto_rpow_atTop_nhds_zero_of_norm_lt_one (inv_pos.mpr this)
    (inv_lt_one_of_one_lt₀ x_gt_one) C
  convert (h.comp tendsto_neg_atBot_atTop) using 1
  ext; simp only [this.le, inv_rpow, Function.comp_apply, rpow_neg, inv_inv]
lemma Complex.cpow_eq_exp_log_ofReal (x: ℝ) (hx: 0 < x) (y: ℂ) :
    (x : ℂ) ^ y = Complex.exp (Real.log x * y) := by
  simp [← Complex.cpow_eq_pow, Complex.cpow, hx.ne.symm, ← Complex.ofReal_log hx.le]
lemma Complex.cpow_neg_eq_inv_pow_ofReal_pos {a: ℝ} (ha: 0 < a) (r: ℂ) :
    (a : ℂ) ^ (-r) = (a⁻¹ : ℂ) ^ r := by
  rw [cpow_neg, ← Complex.inv_cpow]
  exact slitPlane_arg_ne_pi (Or.inl ha)
namespace Perron
variable {x σ σ' σ'' T: ℝ}
noncomputable abbrev f (x : ℝ) := fun (s : ℂ) ↦ x ^ s / (s * (s + 1))
lemma f_mul_eq_f {x t: ℝ} (tpos: 0 < t) (xpos: 0 < x) (s: ℂ) :
    f t s * (x : ℂ) ^ (-s) = f (t / x) s := by
  by_cases s_eq_zero : s = 0
  · simp [f, s_eq_zero]
  by_cases s_eq_neg_one : s = -1
  · simp [f, s_eq_neg_one]
  field_simp [f, s_eq_zero,
    show s + 1 ≠ 0 from fun hs ↦ add_eq_zero_iff_eq_neg.mp hs |> s_eq_neg_one]
  convert (Complex.mul_cpow_ofReal_nonneg tpos.le (inv_pos.mpr xpos).le s).symm using 2
  · convert Complex.cpow_neg_eq_inv_pow_ofReal_pos xpos s
    exact ofReal_inv x
  · norm_cast
lemma isHolomorphicOn (xpos: 0 < x): HolomorphicOn (f x) {0, -1}ᶜ := by
  unfold f
  simp_rw [Complex.cpow_def_of_ne_zero <| ofReal_ne_zero.mpr <| ne_of_gt xpos]
  apply DifferentiableOn.div
    <| DifferentiableOn.cexp <| DifferentiableOn.const_mul differentiableOn_id _
  · exact DifferentiableOn.mul differentiableOn_id
      <| DifferentiableOn.add_const _ differentiableOn_id
  · intro x hx
    obtain ⟨h0, h1⟩ := not_or.mp hx
    exact mul_ne_zero h0 <| add_ne_add_left 1 |>.mpr h1 |>.trans_eq (neg_add_cancel 1)
lemma integral_one_div_const_add_sq_pos (c: ℝ) (hc: 0 < c) :
    0 < ∫ (t : ℝ), 1 / (c + t ^ 2) := by
  have hfun_eq (t : ℝ) : 1 / (c + t ^ 2) = c⁻¹ * (1 + (c.sqrt⁻¹ * t) ^ 2)⁻¹ := by
    field_simp [hc.ne.symm]
    simp [hc.le]
    ring
  simp_rw [hfun_eq, integral_const_mul,
    Measure.integral_comp_mul_left (fun t ↦ (1 + t ^ 2)⁻¹) (a:=c.sqrt⁻¹)]
  simp [abs_eq_self.mpr <| Real.sqrt_nonneg c,
    mul_pos (inv_pos.mpr hc) <| mul_pos (sqrt_pos.mpr hc) Real.pi_pos]
lemma Integrable.one_div_const_add_sq (c: ℝ) (hc: 0 < c) :
    Integrable fun (t : ℝ) ↦ 1 / (c + t ^ 2) :=
  .of_integral_ne_zero (integral_one_div_const_add_sq_pos c hc).ne'
lemma integralPosAux'_of_le (c₁ c₂: ℝ) (c₁_pos: 0 < c₁) (hle: c₁ ≤ c₂) :
    0 < ∫ (t : ℝ), 1 / ((c₁ + t ^ 2).sqrt * (c₂ + t ^ 2).sqrt) := by
  have c₂_pos : 0 < c₂ := by linarith
  have hlower (t : ℝ) :
      1 / (c₂ + t ^ 2) ≤ 1 / ((c₁ + t ^ 2).sqrt * (c₂ + t ^ 2).sqrt) := by
    gcongr
    calc
      _ ≤ (c₂ + t ^ 2).sqrt * (c₂ + t ^ 2).sqrt := by gcongr
      _ ≤ c₂ + t ^ 2 := by rw [← Real.sqrt_mul, sqrt_mul_self] <;> positivity
  have hupper (t : ℝ) :
      1 / ((c₁ + t ^ 2).sqrt * (c₂ + t ^ 2).sqrt) ≤ 1 / (c₁ + t ^ 2) := by
      gcongr
      calc
        _ ≥ (c₁ + t ^ 2).sqrt * (c₁ + t ^ 2).sqrt := by gcongr
        _ ≥ c₁ + t ^ 2 := by rw [← Real.sqrt_mul, sqrt_mul_self] <;> positivity
  calc 0 < ∫ t, 1 / (c₂ + t^2) := integral_one_div_const_add_sq_pos c₂ c₂_pos
       _ ≤ ∫ t, 1 / (Real.sqrt (c₁ + t^2) * Real.sqrt (c₂ + t^2)) := ?_
  refine integral_mono (Integrable.one_div_const_add_sq c₂ c₂_pos) ?_ hlower
  apply MeasureTheory.Integrable.mono (g := fun t : ℝ ↦ 1 / (c₁ + t ^ 2))
    <| Integrable.one_div_const_add_sq c₁ c₁_pos
  · refine (measurable_const.div <| Measurable.mul ?_ ?_).aestronglyMeasurable <;>
      exact (measurable_const.add <| measurable_id'.pow_const 2).sqrt
  · refine ae_of_all _ (fun x ↦ ?_)
    repeat rewrite [norm_of_nonneg (by positivity)]
    exact hupper x
lemma integralPosAux' (c₁ c₂: ℝ) (c₁_pos: 0 < c₁) (c₂_pos: 0 < c₂) :
    0 < ∫ (t : ℝ), 1 / ((c₁ + t^2).sqrt * (c₂ + t^2).sqrt) := by
  by_cases hc : c₁ ≤ c₂
  · exact integralPosAux'_of_le c₁ c₂ c₁_pos hc
  · convert integralPosAux'_of_le c₂ c₁ c₂_pos (by linarith) using 4; rw [mul_comm]
lemma integralPosAux: 0 < ∫ (t: ℝ), 1 / ((1 + t^2).sqrt * (2 + t^2).sqrt) := by
  apply integralPosAux' <;> norm_num
set_option maxHeartbeats 2800000 in
lemma vertIntBound (xpos: 0 < x) (σ_gt_one: 1 < σ) :
    ‖VerticalIntegral (f x) σ‖ ≤
      x ^ σ * ∫ (t : ℝ), 1 / ((1 + t ^ 2).sqrt * (2 + t ^ 2).sqrt) := by
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
  let w (t : ℝ) : ℝ := 1 / (‖z t‖ * ‖z t + 1‖)
  let g (t : ℝ) : ℝ := 1 / (Real.sqrt (1 + t ^ 2) * Real.sqrt (2 + t ^ 2))
  have hnorm (t : ℝ) : ‖f x (z t)‖ = x ^ σ * w t := by
    simp [f, z, w, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos xpos, div_eq_mul_inv]
  have hw (t : ℝ) : w t ≤ g t := by
    have ha : Real.sqrt (1 + t ^ 2) ≤ ‖z t‖ := by
      rw [Complex.norm_def]
      apply Real.sqrt_le_sqrt
      dsimp [z]
      rw [normSq_add_mul_I]
      nlinarith [sq_nonneg (σ - 1)]
    have he : z t + 1 = ((σ + 1 : ℝ) : ℂ) + t * I := by dsimp [z]; push_cast; ring
    have hb : Real.sqrt (2 + t ^ 2) ≤ ‖z t + 1‖ := by
      rw [he, Complex.norm_def]
      apply Real.sqrt_le_sqrt
      rw [normSq_add_mul_I]
      nlinarith [sq_nonneg σ]
    exact one_div_le_one_div_of_le (show 0 < Real.sqrt (1 + t ^ 2) * Real.sqrt (2 + t ^ 2) by positivity)
      (mul_le_mul ha hb (Real.sqrt_nonneg _) (norm_nonneg _))
  have hg : Integrable g := Integrable.of_integral_ne_zero (ne_of_gt integralPosAux)
  have hwg : (∫ t : ℝ, w t) ≤ ∫ t : ℝ, g t :=
    integral_mono_of_nonneg (ae_of_all _ (fun t => by dsimp [w]; positivity)) hg (ae_of_all _ hw)
  calc
    ‖VerticalIntegral (f x) σ‖ = ‖∫ t : ℝ, f x (z t)‖ := by
      simp only [VerticalIntegral, z, norm_smul, norm_I, one_mul]
    _ ≤ ∫ t : ℝ, ‖f x (z t)‖ := norm_integral_le_integral_norm _
    _ = x ^ σ * ∫ t : ℝ, w t := by simp_rw [hnorm]; rw [integral_const_mul]
    _ ≤ x ^ σ * ∫ t : ℝ, g t := mul_le_mul_of_nonneg_left hwg (Real.rpow_nonneg xpos.le _)
lemma vertIntBoundLeft (xpos: 0 < x) :
    ∃ C, ∀ (σ : ℝ) (_ : σ < -3 / 2), ‖VerticalIntegral' (f x) σ‖ ≤ C * x ^ σ := by
  use 1 / (2 * π) *
    ‖(∫ (t : ℝ), 1 / ((4⁻¹ + t ^ 2).sqrt * (4⁻¹ + t ^ 2).sqrt : ℂ))‖
  intro σ hσ
  simp only [VerticalIntegral', smul_eq_mul, norm_mul]
  rw [(by simp : ‖1 / (2 * ↑π * I)‖ = 1 / (2 * π)), mul_assoc]
  apply (mul_le_mul_iff_right₀ (by simp [pi_pos])).mpr
  calc
    _ = ‖∫ (t : ℝ), x ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1))‖ := ?_
    _ ≤ ∫ (t : ℝ), ‖x ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ (t : ℝ), x ^ σ / ‖((σ + t * I) * (σ + t * I + 1))‖ := ?_
    _ = x ^ σ * ∫ (t : ℝ), 1 / (‖σ + t * I‖ * ‖σ + t * I + 1‖) := ?_
    _ ≤ x ^ σ * ∫ (t : ℝ), 1 / ((4⁻¹ + t ^ 2).sqrt * (4⁻¹ + t ^ 2).sqrt) := ?_
    _ ≤ _ := ?_
  · simp [VerticalIntegral]
  · congr with t
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos xpos, add_re, ofReal_re,
      re_ofReal_mul, I_re, mul_zero, add_zero]
  · simp_rw [div_eq_mul_inv, integral_const_mul, one_mul, norm_mul]
  · gcongr x ^ σ * ?_
    by_cases hint : Integrable fun (a : ℝ) ↦ 1 / (‖σ + ↑a * I‖ * ‖σ + ↑a * I + 1‖)
    swap
    · rw [integral_undef hint]
      exact integral_nonneg <| fun t ↦ by simp only [Pi.zero_apply]; positivity
    apply integral_mono hint
    · have := integralPosAux' (4⁻¹) (4⁻¹) (by norm_num) (by norm_num)
      contrapose! this
      simp_rw [integral_undef this, le_rfl]
    rw [Pi.le_def]
    intro t
    gcongr <;> (rw [Complex.norm_def]; apply sqrt_le_sqrt)
    · rw [normSq_add_mul_I, add_le_add_iff_right]; ring_nf; nlinarith
    · rw [(by push_cast; ring : σ + t * I + 1 = ofReal (σ + 1) + t * I),
        normSq_add_mul_I, add_le_add_iff_right]; ring_nf; nlinarith
  · rw [mul_comm]
    gcongr
    · have : 0 ≤ ∫ (t : ℝ), 1 / (Real.sqrt (4⁻¹ + t ^ 2) * Real.sqrt (4⁻¹ + t ^ 2)) :=
        by positivity
      rw [← norm_of_nonneg this, ← Complex.norm_real]
      apply le_of_eq; congr; norm_cast
lemma map_conj (hx: 0 ≤ x) (s: ℂ): f x (conj s) = conj (f x s) := by
  simp only [f, map_div₀, map_mul, map_add, map_one]
  congr
  rw [cpow_conj, Complex.conj_ofReal]
  rw [Complex.arg_ofReal_of_nonneg hx]
  exact pi_ne_zero.symm
theorem isTheta_uniformlyOn_uIcc {x: ℝ} (xpos: 0 < x) (σ' σ'' : ℝ) :
    (fun (σ, (y : ℝ)) ↦ f x (σ + y * I)) =Θ[𝓟 [[σ', σ'']] ×ˢ (atBot ⊔ atTop)]
    ((fun y ↦ 1 / y^2) ∘ Prod.snd) := by
  set l := 𝓟 [[σ', σ'']] ×ˢ (atBot ⊔ atTop : Filter ℝ) with hl
  refine IsTheta.div (isTheta_norm_left.mp ?_) ?_
  · suffices (fun (σ, _y) ↦ |x| ^ σ) =Θ[l] fun _ ↦ (1 : ℝ) by
      simpa [Complex.norm_cpow_of_ne_zero <| ofReal_ne_zero.mpr (ne_of_gt xpos),
        arg_ofReal_of_nonneg xpos.le] using this
    exact (continuousOn_const.rpow continuousOn_id fun _ _ ↦
        Or.inl <| ne_of_gt (abs_pos_of_pos xpos))
      |>.const_isThetaUniformlyOn_isCompact isCompact_uIcc (by norm_num)
      (fun i _ ↦ ne_of_gt <| rpow_pos_of_pos (abs_pos_of_pos xpos) _) _
  · have h_c {c : ℂ} : (fun (_ : ℝ × ℝ) ↦ c) =o[l] Prod.snd := by
      rewrite [hl, Filter.prod_sup, isLittleO_sup]
      exact ⟨isLittleO_const_snd_atBot c _, isLittleO_const_snd_atTop c _⟩
    have h_yI : (fun ((_σ, y) : ℝ × ℝ) ↦ y * I) =Θ[l] Prod.snd :=
      IsTheta.of_norm_eventuallyEq_norm (by simp)
    have h_σ_yI : (fun (σy : ℝ × ℝ) ↦ σy.1 + σy.2 * I) =Θ[l] Prod.snd := by
      refine IsLittleO.add_isTheta ?_ h_yI
      exact continuous_ofReal.continuousOn.const_isBigOUniformlyOn_isCompact isCompact_uIcc
        (by norm_num : ‖(1 : ℂ)‖ ≠ 0) _ |>.trans_isLittleO h_c
    simp_rw [sq]; exact h_σ_yI.mul (h_σ_yI.add_isLittleO h_c)
theorem isTheta_uniformlyOn_uIoc {x: ℝ} (xpos: 0 < x) (σ' σ'' : ℝ) :
    (fun (σ, (y : ℝ)) ↦ f x (σ + y * I)) =Θ[𝓟 (uIoc σ' σ'') ×ˢ (atBot ⊔ atTop)]
    fun (_, y) ↦ 1 / y^2 := by
  refine (𝓟 (uIoc σ' σ'')).eq_or_neBot.casesOn (fun hbot ↦ by simp [hbot]) (fun _ ↦ ?_)
  have : NeBot (atBot (α := ℝ) ⊔ atTop) := sup_neBot.mpr (Or.inl atBot_neBot)
  exact (isTheta_uniformlyOn_uIcc xpos σ' σ'').mono (by simpa using! Ioc_subset_Icc_self)
lemma isTheta (xpos: 0 < x) :
    ((fun (y : ℝ) ↦ f x (σ + y * I)) =Θ[atBot] fun (y : ℝ) ↦ 1 / y^2) ∧
    (fun (y : ℝ) ↦ f x (σ + y * I)) =Θ[atTop] fun (y : ℝ) ↦ 1 / y^2 :=
  isTheta_sup.mp <| isTheta_of_isThetaUniformly (isTheta_uniformlyOn_uIcc xpos σ σ) left_mem_uIcc
lemma isIntegrable (xpos: 0 < x) (σ_ne_zero: σ ≠ 0) (σ_ne_neg_one: σ ≠ -1) :
    Integrable fun (t : ℝ) ↦ f x (σ + t * I) := by
  have : Continuous (fun (y : ℝ) ↦ f x (σ + y * I)) := by
    refine (isHolomorphicOn xpos).continuousOn.comp_continuous (by continuity) fun x ↦
      not_or.mpr ?_
    simp [Complex.ext_iff, σ_ne_zero, σ_ne_neg_one]
  refine this.locallyIntegrable.integrable_of_isBigO_atTop_of_norm_isNegInvariant
    (univ_mem' fun y ↦ ?_) (isTheta xpos).2.isBigO ⟨Ioi 1, Ioi_mem_atTop 1, ?_⟩
  ·
    change ‖f x (↑σ + ↑y * I)‖ = ‖f x (↑σ + ↑(-y) * I)‖
    have : (↑σ + ↑(-y) * I) = conj (↑σ + ↑y * I) := Complex.ext (by simp) (by simp)
    simp_rw [this, map_conj xpos.le, norm_conj]
  ·
    refine integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num)
      (show (0 : ℝ) < 1 by norm_num) |>.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    have hy0 : (0 : ℝ) < y := (show (0 : ℝ) < 1 by norm_num).trans hy
    change (y : ℝ) ^ (-2 : ℝ) = 1 / y ^ 2
    rw [eq_div_iff (pow_ne_zero 2 hy0.ne'), ← rpow_natCast y 2, ← rpow_add hy0]
    norm_num
theorem horizontal_integral_isBigO {x: ℝ} (xpos: 0 < x) (σ' σ'' : ℝ) (μ: Measure ℝ)
    [IsLocallyFiniteMeasure μ] :
    (fun (y : ℝ) ↦ ∫ (σ : ℝ) in σ'..σ'', f x (σ + y * I) ∂μ) =O[atBot ⊔ atTop]
      fun y ↦ 1 / y^2 := by
  let g := fun ((σ, y) : ℝ × ℝ) ↦ f x (σ + y * I)
  calc
    _ =Θ[atBot ⊔ atTop] fun (y : ℝ) ↦ ∫ (σ : ℝ) in uIoc σ' σ'', g (σ, y) ∂μ :=
        IsTheta.of_norm_eventuallyEq_norm <| univ_mem'
          fun _ ↦ intervalIntegral.norm_intervalIntegral_eq _ _ _ _
    _ =O[atBot ⊔ atTop] fun y ↦ 1 / y^2 :=
      (isTheta_uniformlyOn_uIoc xpos σ' σ'').isBigO.set_integral_isBigO
        (g := fun x => 1 / (x ^ 2))
        measure_Ioc_lt_top
lemma tendsto_zero_Lower (xpos: 0 < x) (σ' σ'' : ℝ) :
    Tendsto (fun (t : ℝ) ↦ ∫ (σ : ℝ) in σ'..σ'', f x (σ + t * I)) atBot (𝓝 0) := by
  have hcast : (fun (y : ℝ) ↦ 1 / y ^ 2) =ᶠ[atBot] fun y ↦ (-y) ^ (-2 : ℝ) := by
    filter_upwards [Iic_mem_atBot 0] with y hy using
      by rw [rpow_neg (neg_nonneg.mpr hy), inv_eq_one_div, rpow_two, neg_sq]
  exact isBigO_sup.mp (horizontal_integral_isBigO xpos σ' σ'' volume)
    |>.1.trans_eventuallyEq hcast |>.trans_tendsto
    <| tendsto_rpow_neg_atTop (by norm_num) |>.comp tendsto_neg_atBot_atTop
lemma tendsto_zero_Upper (xpos: 0 < x) (σ' σ'' : ℝ) :
    Tendsto (fun (t : ℝ) ↦ ∫ (σ : ℝ) in σ'..σ'', f x (σ + t * I)) atTop (𝓝 0) := by
  have hcast : (fun (y : ℝ) ↦ 1 / y ^ 2) =ᶠ[atTop] fun y ↦ y ^ (-2 : ℝ) := by
    filter_upwards [Ici_mem_atTop 0] with y hy using by rw [rpow_neg hy, inv_eq_one_div, rpow_two]
  refine isBigO_sup.mp (horizontal_integral_isBigO xpos σ' σ'' volume)
    |>.2.trans_eventuallyEq hcast |>.trans_tendsto <| tendsto_rpow_neg_atTop (by norm_num)
lemma contourPull {σ' σ'' : ℝ} (xpos: 0 < x) (hσ0: 0 ∉ [[σ', σ'']])
    (hσ1 : -1 ∉ [[σ', σ'']]) :
    VerticalIntegral (f x) σ' = VerticalIntegral (f x) σ'' := by
  refine verticalIntegral_eq_verticalIntegral ((isHolomorphicOn xpos).mono ?_)
    (tendsto_zero_Lower xpos σ' σ'') (tendsto_zero_Upper xpos σ' σ'')
    (isIntegrable xpos (fun h ↦ hσ0 (h ▸ left_mem_uIcc))
      (fun h ↦ hσ1 (h ▸ left_mem_uIcc)))
    (isIntegrable xpos (fun h ↦ hσ0 (h ▸ right_mem_uIcc))
      (fun h ↦ hσ1 (h ▸ right_mem_uIcc)))
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨hc | hc⟩ <;> simp_all [Complex.ext_iff]
lemma formulaLtOne (xpos: 0 < x) (x_lt_one: x < 1) (σ_pos: 0 < σ)
    : VerticalIntegral (f x) σ = 0 := by
  have h_contourPull (σ' σ'' : ℝ) (σ'pos : 0 < σ') (σ''pos : 0 < σ'') :
      VerticalIntegral (f x) σ' = VerticalIntegral (f x) σ'' :=
    contourPull xpos (notMem_uIcc_of_lt σ'pos σ''pos)
      (notMem_uIcc_of_lt (by linarith) (by linarith))
  have VertIntBound : ∃ C > 0, ∀ σ' > 1, ‖VerticalIntegral (f x) σ'‖ ≤ x^σ' * C := by
    let C := ∫ (t : ℝ), 1 / ((1 + t ^ 2).sqrt * (2 + t ^ 2).sqrt)
    exact ⟨C, integralPosAux, fun _ ↦ vertIntBound xpos⟩
  have AbsVertIntTendsto :
      Tendsto ((‖·‖ : ℂ → ℝ) ∘ (VerticalIntegral (f x))) atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := VertIntBound
    have := tendsto_rpow_atTop_nhds_zero_of_norm_lt_one xpos x_lt_one C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    · filter_upwards; exact fun _ ↦ norm_nonneg _
    · filter_upwards [eventually_gt_atTop 1]; exact hC
  have VertIntTendsto : Tendsto (VerticalIntegral (f x)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr AbsVertIntTendsto
  exact limitOfConstant σ_pos h_contourPull VertIntTendsto
theorem HolomorphicOn.upperUIntegral_eq_zero {f: ℂ → ℂ} {σ σ' T: ℝ} (hσ: σ ≤ σ')
    (hf : HolomorphicOn f {z : ℂ | σ ≤ z.re ∧ z.re ≤ σ' ∧ T ≤ z.im})
    (htop : Tendsto (fun y : ℝ ↦ ∫ (x : ℝ) in σ..σ', f (↑x + ↑y * I)) atTop (𝓝 0))
    (hleft : Integrable fun y : ℝ ↦ f (↑σ + ↑y * I))
    (hright : Integrable fun y : ℝ ↦ f (↑σ' + ↑y * I)) :
    UpperUIntegral f σ σ' T = 0 := by
  apply tendsto_nhds_unique (RectangleIntegral_tendsTo_UpperU htop hleft hright)
  apply EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop T]
  refine fun _ hTU ↦ hf.vanishesOnRectangle fun _ ↦ ?_
  rw [mem_Rect (by simp [hσ]) (by simp [hTU])]
  simpa using by tauto
theorem HolomorphicOn.lowerUIntegral_eq_zero {f: ℂ → ℂ} {σ σ' T: ℝ} (hσ: σ ≤ σ')
    (hf : HolomorphicOn f {z : ℂ | σ ≤ z.re ∧ z.re ≤ σ' ∧ z.im ≤ -T})
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (hleft : Integrable fun y : ℝ ↦ f (↑σ + ↑y * I))
    (hright : Integrable fun y : ℝ ↦ f (↑σ' + ↑y * I)) :
    LowerUIntegral f σ σ' T = 0 := by
  suffices h : - LowerUIntegral f σ σ' T = 0 by exact neg_eq_zero.mp h
  apply tendsto_nhds_unique (RectangleIntegral_tendsTo_LowerU hbot hleft hright)
  apply EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop T]
  refine fun _ hTU ↦ hf.vanishesOnRectangle fun _ ↦ ?_
  rw [mem_Rect (by simp [hσ]) (by simp [hTU])]
  simpa using by tauto
lemma sPlusOneNeZero {s: ℂ} (s_ne_neg_one: s ≠ -1): s + 1 ≠ 0 :=
  fun h ↦ s_ne_neg_one (add_eq_zero_iff_eq_neg.mp h)
lemma keyIdentity (x: ℝ) {s: ℂ} (s_ne_zero: s ≠ 0) (s_ne_neg_one: s ≠ -1) :
    (x : ℂ) ^ s / (s * (s + 1))
      = (x : ℂ) ^ s / s - (x : ℂ) ^ s / (s + 1) := by
    field_simp [sPlusOneNeZero, mul_ne_zero]; ring_nf
variable {α β: Type*} [LinearOrder β] [NoMaxOrder β] [TopologicalSpace β]
  [ClosedIciTopology β] {y : β} {l : Filter α}
lemma eventuallyBoundedAbove {f: α → β} (hf: Tendsto f l (𝓝 y)) :
    ∀ᶠ s in l.smallSets, BddAbove (f '' s) := by
  obtain ⟨y', hy'⟩ := exists_gt y
  obtain ⟨s, hsl, hs⟩ := (Tendsto.eventually_le_const hy' hf).exists_mem
  simp_rw [Filter.eventually_smallSets, bddAbove_def]
  refine ⟨s, hsl, fun t ht ↦ ⟨y', fun y hy ↦ ?_⟩⟩
  obtain ⟨x, hxt, hxy⟩ := hy
  exact hxy ▸ hs x (ht hxt)
lemma bddAbove_square_of_tendsto {f: ℂ → β} {x: ℂ}
    (hf : Tendsto f (𝓝[≠] x) (𝓝 y)) :
    ∀ᶠ (c : ℝ) in 𝓝[>] 0, BddAbove (f '' (Square x c \ {x})) := by
  obtain ⟨t, htf, ht⟩ := eventually_smallSets.mp (eventuallyBoundedAbove hf)
  obtain ⟨ε, hε0, hε⟩ := nhdsWithin_hasBasis (nhds_hasBasis_square x) {x}ᶜ |>.1 t |>.mp htf
  filter_upwards [Ioo_mem_nhdsGT hε0] with ε' ⟨hε'0, hε'⟩
  exact ht _ <| (Set.sdiff_subset_sdiff (square_subset_square hε'0 hε'.le) subset_rfl).trans hε
lemma diffBddAtZero {x: ℝ} (xpos: 0 < x) :
    ∀ᶠ (c : ℝ) in 𝓝[>] 0,
      BddAbove ((norm ∘ (fun (s : ℂ) ↦ (x : ℂ) ^ s / (s * (s + 1)) - 1 / s)) ''
        (Square 0 c \ {0})) := by
  apply bddAbove_square_of_tendsto
  suffices
      Tendsto
        (norm ∘ (fun (s : ℂ) ↦ ↑x ^ s / s - ↑x ^ (0 : ℂ) / s - ↑x ^ s / (1 + s)))
        (𝓝[≠] 0)
        (𝓝 (‖(deriv (fun (s : ℂ) ↦ (x : ℂ) ^ s) 0) -
          x ^ (0 : ℂ) / (1 + 0)‖))
    by
    apply this.congr'
    filter_upwards
      [sdiff_mem_nhdsWithin_compl (isOpen_compl_singleton.mem_nhds
        (Set.mem_compl_singleton_iff.mpr (by norm_num : (0 : ℂ) ≠ -1))) {0}]
    with s hs
    rw [Function.comp_apply, Function.comp_apply, keyIdentity _ hs.2 hs.1, cpow_zero]; ring_nf
  have hx0 : (x : ℂ) ≠ 0 := slitPlane_ne_zero (.inl xpos)
  refine (Tendsto.sub ?_ (tendsto_nhdsWithin_of_tendsto_nhds ?_)).norm
  · convert hasDerivAt_iff_tendsto_slope.mp
      (differentiableAt_fun_id.const_cpow (.inl hx0)).hasDerivAt using 2
    rw [slope_def_field]; ring
  · exact (continuous_id.const_cpow (.inl hx0)).tendsto 0
      |>.div (tendsto_const_nhds.add tendsto_id) (by norm_num)
lemma diffBddAtNegOne {x: ℝ} (xpos: 0 < x) :
    ∀ᶠ (c : ℝ) in 𝓝[>] 0,
      BddAbove ((norm ∘ (fun (s : ℂ) ↦ (x : ℂ) ^ s / (s * (s + 1)) -
          (-x⁻¹) / (s + 1))) '' (Square (-1) c \ {-1})) := by
  apply bddAbove_square_of_tendsto
  suffices
      Tendsto (norm ∘ (fun (s : ℂ) ↦ ↑x ^ s / s - (↑x ^ s / (s + 1) - x⁻¹ / (s + 1))))
        (𝓝[≠] (-1))
        (𝓝 (‖x ^ (-1 : ℂ) / -1 - (deriv (fun (s : ℂ) ↦ (x : ℂ) ^ s) (-1))‖))
    by
    apply this.congr'
    filter_upwards
      [sdiff_mem_nhdsWithin_compl (isOpen_compl_singleton.mem_nhds
        (Set.mem_compl_singleton_iff.mpr (by norm_num : (-1 : ℂ) ≠ 0))) {-1}]
    with s hs
    rw [Function.comp_apply, Function.comp_apply, keyIdentity _ hs.1 hs.2]
    ring_nf
  have hx0 : (x : ℂ) ≠ 0 := slitPlane_ne_zero (.inl xpos)
  refine (Tendsto.sub (tendsto_nhdsWithin_of_tendsto_nhds ?_) ?_).norm
  · exact ((continuous_id.const_cpow (.inl hx0)).tendsto _).div tendsto_id (by norm_num)
  · convert hasDerivAt_iff_tendsto_slope.mp
      (differentiableAt_fun_id.const_cpow (.inl hx0)).hasDerivAt using 2
    rw [slope_def_field, cpow_neg_one, ofReal_inv]; ring
set_option maxHeartbeats 1000000 in
lemma residueAtZero (xpos: 0 < x): ∀ᶠ (c: ℝ) in 𝓝[>] 0,
    RectangleIntegral' (f x) (-c - c * I) (c + c * I) = 1 := by
  filter_upwards
    [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1 / 2), diffBddAtZero xpos]
  intro c hc bddAbove
  obtain ⟨cpos, _⟩ := hc
  have RectSub : Square 0 c \ {0} ⊆ {0, -1}ᶜ := by
    refine fun s ⟨hs, hs0⟩ ↦ not_or.mpr ⟨hs0, ?_⟩
    rw [Square, mem_Rect (by simpa using by linarith) (by simp [cpos.le])] at hs
    replace hs : -c ≤ s.re ∧ s.re ≤ c ∧ -c ≤ s.im ∧ s.im ≤ c := by simpa using hs
    simpa [Complex.ext_iff] using fun h ↦ by linarith
  have fHolo : HolomorphicOn (f x) (Square 0 c \ {0}) := (isHolomorphicOn xpos).mono RectSub
  have f1Holo : HolomorphicOn ((f x) - (fun (s : ℂ) ↦ 1 / s)) (Square 0 c \ {0}) :=
    fHolo.sub (by simpa [one_div] using (differentiableOn_inv.mono (show Square (0 : ℂ) c \ {0} ⊆ {0}ᶜ from fun _ hs ↦ hs.2)))
  have RectMemNhds : Square 0 c ∈ 𝓝 0 := square_mem_nhds 0 (ne_of_gt cpos)
  obtain ⟨g, gHolo, g_eq_fDiff⟩ :=
    existsDifferentiableOn_of_bddAbove RectMemNhds f1Holo bddAbove
  simp_rw [Square, add_zero] at fHolo gHolo RectMemNhds
  refine ResidueTheoremOnRectangleWithSimplePole ?_ ?_ RectMemNhds gHolo ?_
  any_goals simpa using cpos.le
  convert g_eq_fDiff using 3 <;> simp [Square]
set_option maxHeartbeats 1000000 in
lemma residueAtNegOne (xpos: 0 < x): ∀ᶠ (c: ℝ) in 𝓝[>] 0,
    RectangleIntegral' (f x) (-c - c * I - 1) (c + c * I - 1) = -x⁻¹ := by
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1 / 2), diffBddAtNegOne xpos]
  intro c hc bddAbove
  obtain ⟨cpos, _⟩ := hc
  have h_mem {s : ℂ} (hs : s ∈ Square (-1) c) :
      -c ≤ s.re + 1 ∧ s.re + 1 ≤ c ∧ -c ≤ s.im ∧ s.im ≤ c := by
    rw [Square, mem_Rect (by simpa using by linarith) (by simp [cpos.le])] at hs
    simpa using hs
  have RectSub : Square (-1) c \ {-1} ⊆ {0, -1}ᶜ := by
    refine fun s ⟨hs, hs1⟩ ↦ not_or.mpr ⟨?_, hs1⟩
    simpa [Complex.ext_iff] using fun _ _ ↦ by linarith [h_mem hs]
  have fHolo : HolomorphicOn (f x) (Square (-1) c \ {-1}) := (isHolomorphicOn xpos).mono RectSub
  have f1Holo :
      HolomorphicOn ((f x) - (fun (s : ℂ) ↦ -x⁻¹ / (s + 1))) (Square (-1) c \ {-1}) := by
    refine fHolo.sub <| (differentiableOn_const _).neg.div ?_
      fun x hx ↦ sPlusOneNeZero hx.2
    exact differentiableOn_id.add (differentiableOn_const 1)
  have RectMemNhds : Square (-1) c ∈ 𝓝 (-1) := square_mem_nhds (-1) (ne_of_gt cpos)
  obtain ⟨g, gHolo, g_eq_fDiff⟩ :=
    existsDifferentiableOn_of_bddAbove RectMemNhds f1Holo bddAbove
  simp_rw [Square] at fHolo gHolo RectMemNhds
  refine ResidueTheoremOnRectangleWithSimplePole ?_ ?_ RectMemNhds gHolo ?_
  · simpa using cpos.le
  · simpa using cpos.le
  · convert! g_eq_fDiff using 3 <;> simp
lemma residuePull1 (x_gt_one: 1 < x) (σ_pos: 0 < σ) :
    VerticalIntegral' (f x) σ = 1 + VerticalIntegral' (f x) (-1 / 2) := by
  apply eq_add_of_sub_eq
  have xpos : 0 < x := zero_lt_one.trans x_gt_one
  have hf : HolomorphicOn (f x) (Icc (-1 / 2) σ ×ℂ univ \ {0}) :=
    (isHolomorphicOn xpos).mono fun s ⟨⟨⟨_, _⟩, _⟩, hs0⟩ hc ↦ hc.casesOn
      (fun hc ↦ hs0 hc) (fun hc ↦ by linarith [show s.re = -1 from congrArg _ hc])
  have := (residueAtZero xpos).and <| verticalIntegral_sub_verticalIntegral_eq_squareIntegral
    (by simpa using ⟨by linarith, by linarith⟩) hf
    (tendsto_zero_Lower xpos _ _) (tendsto_zero_Upper xpos _ _)
    (isIntegrable xpos (by norm_num) (by norm_num))
    (isIntegrable xpos (by linarith) (by linarith))
  obtain ⟨c, hcf, hc⟩ := this.exists_mem
  obtain ⟨ε, hε, hεc⟩ := Metric.mem_nhdsWithin_iff.mp hcf
  obtain hε := hc (ε/2)
    (hεc ⟨mem_ball_iff_norm.mpr (by simp [abs_of_pos hε, hε]), half_pos hε⟩)
  rw [VerticalIntegral', ← smul_sub, hε.2, ← RectangleIntegral', add_zero, add_zero, hε.1]
set_option maxHeartbeats 1000000 in
lemma residuePull2 (x_gt_one: 1 < x) :
    VerticalIntegral' (fun s ↦ x ^ s / (s * (s + 1))) (-1 / 2)
    = -1 / x + VerticalIntegral' (fun s ↦ x ^ s / (s * (s + 1))) (-3 / 2) := by
  apply eq_add_of_sub_eq
  have xpos : 0 < x := zero_lt_one.trans x_gt_one
  have hf : HolomorphicOn (f x) (Icc (-3 / 2) (-1 / 2) ×ℂ univ \ {-1}) :=
    (isHolomorphicOn xpos).mono fun s ⟨⟨⟨_, _⟩, _⟩, hs1⟩ hc ↦ hc.casesOn
      (fun hc ↦ by linarith [show s.re = 0 from congrArg _ hc]) (fun hc ↦ hs1 hc)
  have := (residueAtNegOne xpos).and <| verticalIntegral_sub_verticalIntegral_eq_squareIntegral
    (by simpa using ⟨by linarith, by linarith⟩) hf
    (tendsto_zero_Lower xpos _ _) (tendsto_zero_Upper xpos _ _)
    (isIntegrable xpos (by norm_num) (by norm_num))
    (isIntegrable xpos (by norm_num) (by norm_num))
  obtain ⟨c, hcf, hc⟩ := this.exists_mem
  obtain ⟨ε, hε, hεc⟩ := Metric.mem_nhdsWithin_iff.mp hcf
  replace hε := hc (ε/2)
    (hεc ⟨mem_ball_iff_norm.mpr (by simp [abs_of_pos, hε]), half_pos hε⟩)
  rw [VerticalIntegral', ← smul_sub, hε.2, ← RectangleIntegral', neg_div, one_div,
    ← ofReal_inv]
  exact hε.1
lemma contourPull3 (x_gt_one: 1 < x) (σ'le: σ' ≤ -3 / 2) (σ''le: σ'' ≤ -3 / 2) :
    VerticalIntegral' (fun s ↦ x ^ s / (s * (s + 1))) σ' =
      VerticalIntegral' (fun s ↦ x ^ s / (s * (s + 1))) σ'' := by
  apply congrArg (fun v : ℂ => (1 / (2 * (Real.pi : ℂ) * I) : ℂ) • v)
  exact contourPull (x := x) (σ' := σ') (σ'' := σ'') (by linarith) (notMem_uIcc_of_gt (by linarith) (by linarith))
    (notMem_uIcc_of_gt (by linarith) (by linarith))
lemma formulaGtOne (x_gt_one: 1 < x) (σ_pos: 0 < σ) :
    VerticalIntegral' (fun s ↦ x^s / (s * (s + 1))) σ = 1 - 1 / x := by
  set f : ℂ → ℂ := (fun s ↦ x^s / (s * (s + 1)))
  rw [residuePull1 x_gt_one σ_pos]
  rw [residuePull2 x_gt_one]
  have contourPull₃ (σ' σ'' : ℝ) (hσ' : σ' ≤ -3/2) (hσ'' : σ'' ≤ -3/2) :
      VerticalIntegral' f σ' = VerticalIntegral' f σ'' :=
    contourPull3 x_gt_one hσ' hσ''
  have VertIntBound : ∃ C, ∀ σ' < -3/2, ‖VerticalIntegral' f σ'‖ ≤ C * x ^ σ' :=
    vertIntBoundLeft (by linarith : 0 < x)
  have AbsVertIntTendsto :
      Tendsto ((‖·‖ : ℂ → ℝ) ∘ (VerticalIntegral' f)) atBot (𝓝 0) := by
    obtain ⟨C, hC⟩ := VertIntBound
    have := tendsto_rpow_atTop_nhds_zero_of_norm_gt_one x_gt_one C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    · filter_upwards using fun _ ↦ norm_nonneg _
    · filter_upwards [eventually_lt_atBot (-3/2)]
      (conv at hC => intro σ hσ; rw [mul_comm]); exact fun _ ↦ hC _
  rw [limitOfConstantLeft (σ := -3/2) (Eq.le rfl) contourPull₃ ?_]
  · ring
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr AbsVertIntTendsto
end Perron
end

section
namespace Erdos408
open Real
noncomputable section
def logLog (x: ℝ): ℝ :=
  Real.log (Real.log x)
def logLogLog (x: ℝ): ℝ :=
  Real.log (logLog x)
def slotCount (x: ℝ) {k: ℕ} (u v: Fin (k + 1) → ℝ) (B: (Fin k → ℕ) → ℝ) (n: ℕ): ℝ :=
  ∑ Q ∈ slotTuples x u v with ∏ i, Q i ∣ n, B (Fin.init Q)
def slotMean (x: ℝ) {k: ℕ} (u v: Fin (k + 1) → ℝ) (B: (Fin k → ℕ) → ℝ): ℝ :=
  ∑ Q ∈ slotTuples x u v, B (Fin.init Q) / ∏ i, (Q i : ℝ)
def sieveDepth (Ch x: ℝ): ℕ :=
  2 * ⌈Ch * logLogLog x⌉₊
def presieveExponent (c Ch x: ℝ): ℝ :=
  c / logLog x ^ 20 / 4 / (4 * sieveDepth Ch x + 3)
def compositeCutoff (Cj x: ℝ): ℕ :=
  ⌈Cj * logLogLog x⌉₊
def inertExponent (K: ℕ) (x: ℝ) (c i: ℕ): ℝ :=
  11 / 100 + c * (8 / 100 / K) + i * (2 / logLog x)
def inertPerCluster (K: ℕ) (CN x: ℝ): ℕ :=
  ⌈CN * logLogLog x / K⌉₊
def bandWeight (q x a: ℝ) (n: ℕ): ℝ :=
  markedWeight (Finset.univ : Finset Unit) q (fun _ => band x a) n
def inertPoly (q cw: ℝ) (K: ℕ) (CN x: ℝ) (n: ℕ): ℝ :=
  ∏ c ∈ Finset.range K,
    (1 - ∏ i ∈ Finset.range (inertPerCluster K CN x),
      (1 - cw * bandWeight q x (inertExponent K x c i) n))
def endpoint (q cw: ℝ) (K: ℕ) (CN x: ℝ) {k: ℕ} (u v: Fin (k + 1) → ℝ)
    (B : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  inertPoly q cw K CN x n * (slotCount x u v B n - slotMean x u v B)
def dyadicGroup (y: ℝ): Finset ℕ :=
  primesIcc (Real.exp y) (⌈Real.exp (2 * y)⌉₊ - 1 : ℕ)
def doublingGroups (x a b: ℝ): Finset (Finset ℕ) :=
  ((Finset.range (⌊Real.logb 2 (Real.log x ^ (b - a))⌋₊)).filter
      fun i => 2 ^ (i + 1) * Real.log x ^ a ≤ Real.log x ^ b).image
    fun i => dyadicGroup (2 ^ i * Real.log x ^ a)
def smallGroups (x: ℝ): Finset (Finset ℕ) :=
  doublingGroups x (28 / 100) (35 / 100)
def bigGroups (x: ℝ): Finset (Finset ℕ) :=
  doublingGroups x (40 / 100) (45 / 100)
def candidatePrimes (x: ℝ): Finset ℕ :=
  (smallGroups x ∪ bigGroups x).biUnion id
def proxyCutoff (x: ℝ): ℝ :=
  Real.exp (Real.log x / logLog x ^ 25)
def candidateOmega (x: ℝ) (n: ℕ): ℕ :=
  ∑ p ∈ n.primeFactors with p ∈ candidatePrimes x, n.factorization p
def candidateStrip (x: ℝ) (n: ℕ): ℕ :=
  stripPrimes (candidatePrimes x) n
def dampedWeight (x: ℝ) (j: ℕ) (n: ℕ): ℝ :=
  if ∀ p ∈ (candidateStrip x n).primeFactors, proxyCutoff x < p then
    ((j : ℝ)⁻¹) ^ candidateOmega x n
  else 0
def dampedDensity (x: ℝ) (j: ℕ): ℝ :=
  (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) *
    ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹
def unstrippedProxy (x γ: ℝ) (j: ℕ) (n: ℕ): ℝ :=
  if x ^ γ < n then dampedWeight x j n / (dampedDensity x j * Real.log n) else 0
def strippedProxy (x γ: ℝ) (j: ℕ) (n: ℕ): ℝ :=
  if x ^ γ < candidateStrip x n then
    dampedWeight x j n / (dampedDensity x j * Real.log (candidateStrip x n))
  else 0
def compositeSum (q cw: ℝ) (K: ℕ) (CN x γ κ: ℝ) (j: ℕ) (Φ: ℝ → ℝ) {k: ℕ}
    (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ p ∈ Fintype.piFinset fun _ : Fin j => primesIcc (x ^ γ) (κ * x + 1),
    if (∀ i, x ^ γ < p i) then
      Φ (((∏ i, p i : ℕ) - 1 : ℝ) / x) * endpoint q cw K CN x u v B ((∏ i, p i) - 1)
    else 0
def proxySum (q cw: ℝ) (K: ℕ) (CN x γ κ: ℝ) (j: ℕ) (Φ: ℝ → ℝ) {k: ℕ}
    (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ m ∈ Fintype.piFinset fun _ : Fin j => Finset.Icc 1 ⌊κ * x + 1⌋₊,
    Φ (((∏ i, m i : ℕ) - 1 : ℝ) / x) * endpoint q cw K CN x u v B ((∏ i, m i) - 1) *
      ∏ i, strippedProxy x γ j (m i)
def IsCutoff (κ CΦ: ℝ) (M: ℕ → ℝ) (x: ℝ) (Φ: ℝ → ℝ): Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧ (∀ y, 0 ≤ Φ y) ∧
    (∀ y, Φ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) ∧
    ∀ (r : ℕ) (y : ℝ), |iteratedDeriv r Φ y| ≤ M r * logLog x ^ (CΦ * r)
def AdmissibleSlots (c x: ℝ) {k: ℕ} (u v: Fin (k + 1) → ℝ): Prop :=
  (∀ i, c / logLog x ^ 20 ≤ u i) ∧ ∑ i, v i ≤ 1 - c / logLog x ^ 20
end
end Erdos408
end

section
namespace Erdos408
open Filter Real
lemma tendsto_logLog_atTop: Tendsto logLog atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop
lemma eventually_le_logLog (C: ℝ): ∀ᶠ x: ℝ in atTop, C ≤ logLog x :=
  tendsto_logLog_atTop.eventually_ge_atTop C
lemma eventually_le_log (C: ℝ): ∀ᶠ x: ℝ in atTop, C ≤ Real.log x :=
  tendsto_log_atTop.eventually_ge_atTop C
lemma eventually_mul_logLogLog_le (D: ℝ) {ε: ℝ} (hε: 0 < ε) :
    ∀ᶠ x : ℝ in atTop, D * logLogLog x ≤ ε * logLog x := by
  have h := (isLittleO_log_id_atTop.bound (c := ε / (|D| + 1)) (by positivity))
  filter_upwards [tendsto_logLog_atTop.eventually h, eventually_le_logLog 1] with x hx hT
  simp only [norm_eq_abs, id] at hx
  rw [abs_of_pos (show 0 < logLog x by linarith)] at hx
  have hs : |logLogLog x| ≤ ε / (|D| + 1) * logLog x := by
    rw [logLogLog]
    exact hx
  calc D * logLogLog x ≤ |D| * |logLogLog x| := by
        rw [← abs_mul]
        exact le_abs_self _
    _ ≤ (|D| + 1) * (ε / (|D| + 1) * logLog x) := by
        gcongr
        linarith
    _ = ε * logLog x := by field_simp
lemma eventually_logLog_rpow_le (D: ℝ) {δ: ℝ} (hδ: 0 < δ) :
    ∀ᶠ x : ℝ in atTop, logLog x ^ D ≤ Real.log x ^ δ := by
  filter_upwards [eventually_mul_logLogLog_le D hδ, eventually_le_logLog 1,
    eventually_le_log 1] with x hx hT hL
  rw [rpow_def_of_pos (by linarith), rpow_def_of_pos (by linarith)]
  refine exp_le_exp.2 ?_
  rw [mul_comm, mul_comm (Real.log (Real.log x))]
  exact hx
lemma eventually_exp_neg_rpow_le {a: ℝ} (ha: 0 < a) (D: ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-(Real.log x ^ a)) ≤ Real.log x ^ (-D) := by
  filter_upwards [eventually_le_logLog (2 * |D| / a ^ 2 + 1), eventually_le_log 1] with x hT hL
  have hT0 : 0 < logLog x := by
    have : 0 ≤ 2 * |D| / a ^ 2 := by positivity
    linarith
  rw [rpow_def_of_pos (by linarith), rpow_def_of_pos (by linarith), mul_comm _ a,
    mul_comm _ (-D)]
  refine exp_le_exp.2 ?_
  have hq := quadratic_le_exp_of_nonneg (show 0 ≤ a * logLog x by positivity)
  have h1 : |D| * logLog x ≤ (a * logLog x) ^ 2 / 2 := by
    have h2 : 2 * |D| / a ^ 2 ≤ logLog x := by linarith
    rw [div_le_iff₀ (by positivity)] at h2
    nlinarith [abs_nonneg D]
  have h3 : -D * logLog x ≥ -(|D| * logLog x) := by
    nlinarith [le_abs_self D]
  have h4 : 0 ≤ a * logLog x := by positivity
  rw [logLog] at *
  nlinarith
lemma eventually_mul_logLogLog_cube_le (D: ℝ) :
    ∀ᶠ x : ℝ in atTop, D * (logLogLog x + 1) ^ 3 ≤ logLog x := by
  filter_upwards [eventually_le_logLog ((125 * |D| + 1) ^ 4)] with x hT
  set T := logLog x
  have hD1 : 1 ≤ 125 * |D| + 1 := by linarith [abs_nonneg D]
  have hT1 : 1 ≤ T := le_trans (one_le_pow₀ hD1) hT
  have hT0 : 0 < T := by linarith
  set q := T ^ (1 / 4 : ℝ) with hqdef
  have hq1 : 1 ≤ q := one_le_rpow hT1 (by norm_num)
  have hq4 : q ^ 4 = T := by
    rw [hqdef, ← rpow_natCast, ← rpow_mul hT0.le]
    norm_num
  have hs : logLogLog x ≤ 4 * q := by
    have := Real.log_le_rpow_div hT0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [logLogLog]
    rw [hqdef]
    linarith
  have hs0 : 0 ≤ logLogLog x := Real.log_nonneg hT1
  have hqD : 125 * |D| + 1 ≤ q := by
    by_contra h
    push Not at h
    have : q ^ 4 < (125 * |D| + 1) ^ 4 := pow_lt_pow_left₀ h (by linarith) (by norm_num)
    linarith
  calc D * (logLogLog x + 1) ^ 3 ≤ |D| * (5 * q) ^ 3 := by
        have h1 : (logLogLog x + 1) ^ 3 ≤ (5 * q) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        have h2 : D * (logLogLog x + 1) ^ 3 ≤ |D| * (logLogLog x + 1) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
        exact h2.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg D))
    _ = 125 * |D| * q ^ 3 := by ring
    _ ≤ q * q ^ 3 := by gcongr; linarith
    _ = T := by rw [← hq4]; ring
end Erdos408
end

section
namespace Erdos408
open Finset
noncomputable section
def keepPrimes (P: Finset ℕ) (n: ℕ): ℕ :=
  ∏ p ∈ n.primeFactors with p ∈ P, p ^ n.factorization p
private lemma prod_filter_eq_prod (q: ℕ → Prop) [DecidablePred q] (n: ℕ) :
    ∏ p ∈ n.primeFactors with q p, p ^ n.factorization p =
      (n.factorization.filter q).prod fun p k => p ^ k := by
  rw [Finsupp.prod, Finsupp.support_filter, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  rw [Finsupp.filter_apply_pos _ _ (mem_filter.1 hp).2]
private lemma factorization_prod_filter (q: ℕ → Prop) [DecidablePred q] (n: ℕ) :
    (∏ p ∈ n.primeFactors with q p, p ^ n.factorization p).factorization =
      n.factorization.filter q := by
  rw [prod_filter_eq_prod]
  refine Nat.prod_pow_factorization_eq_self fun p hp => ?_
  rw [Finsupp.support_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
lemma factorization_stripPrimes (P: Finset ℕ) (n: ℕ) :
    (stripPrimes P n).factorization = n.factorization.filter (· ∉ P) :=
  factorization_prod_filter _ n
lemma factorization_keepPrimes (P: Finset ℕ) (n: ℕ) :
    (keepPrimes P n).factorization = n.factorization.filter (· ∈ P) :=
  factorization_prod_filter _ n
lemma stripPrimes_ne_zero (P: Finset ℕ) (n: ℕ): stripPrimes P n ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero
lemma keepPrimes_ne_zero (P: Finset ℕ) (n: ℕ): keepPrimes P n ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero
lemma stripPrimes_mul_keepPrimes (P: Finset ℕ) {n: ℕ} (hn: n ≠ 0) :
    stripPrimes P n * keepPrimes P n = n := by
  refine Nat.eq_of_factorization_eq
    (mul_ne_zero (stripPrimes_ne_zero P n) (keepPrimes_ne_zero P n)) hn fun p => ?_
  rw [Nat.factorization_mul (stripPrimes_ne_zero P n) (keepPrimes_ne_zero P n),
    factorization_stripPrimes, factorization_keepPrimes, Finsupp.add_apply,
    Finsupp.filter_apply, Finsupp.filter_apply]
  by_cases h : p ∈ P <;> simp [h]
private lemma eq_of_factorization_filter {q: ℕ → Prop} [DecidablePred q] {a b: ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hqa : ∀ p ∈ a.primeFactors, q p)
    (hqb : ∀ p ∈ b.primeFactors, ¬ q p) :
    (a * b).factorization.filter q = a.factorization := by
  rw [Nat.factorization_mul ha hb, Finsupp.filter_add]
  ext p
  rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
  by_cases h : q p
  · have : b.factorization p = 0 := by
      by_contra hne
      exact hqb p (Nat.support_factorization b ▸ Finsupp.mem_support_iff.2 hne) h
    simp [h, this]
  · have : a.factorization p = 0 := by
      by_contra hne
      exact h (hqa p (Nat.support_factorization a ▸ Finsupp.mem_support_iff.2 hne))
    simp [h, this]
lemma stripPrimes_keepPrimes_mul {P: Finset ℕ} {e c: ℕ} (he: e ≠ 0) (hc: c ≠ 0)
    (heP : ∀ p ∈ e.primeFactors, p ∉ P) (hcP : ∀ p ∈ c.primeFactors, p ∈ P) :
    stripPrimes P (e * c) = e ∧ keepPrimes P (e * c) = c := by
  constructor
  · refine Nat.eq_of_factorization_eq (stripPrimes_ne_zero P _) he fun p => ?_
    rw [factorization_stripPrimes, eq_of_factorization_filter he hc heP
      fun p hp h => h (hcP p hp)]
  · refine Nat.eq_of_factorization_eq (keepPrimes_ne_zero P _) hc fun p => ?_
    rw [factorization_keepPrimes, mul_comm, eq_of_factorization_filter hc he hcP
      fun p hp h => heP p hp h]
lemma not_mem_of_mem_primeFactors_stripPrimes {P: Finset ℕ} {n p: ℕ}
    (hp : p ∈ (stripPrimes P n).primeFactors) : p ∉ P := by
  rw [← Nat.support_factorization, factorization_stripPrimes, Finsupp.support_filter] at hp
  exact (mem_filter.1 hp).2
lemma mem_of_mem_primeFactors_keepPrimes {P: Finset ℕ} {n p: ℕ}
    (hp : p ∈ (keepPrimes P n).primeFactors) : p ∈ P := by
  rw [← Nat.support_factorization, factorization_keepPrimes, Finsupp.support_filter] at hp
  exact (mem_filter.1 hp).2
lemma not_mem_of_dvd_stripPrimes {P: Finset ℕ} {n e p: ℕ} (he: e ∣ stripPrimes P n)
    (hp : p ∈ e.primeFactors) : p ∉ P :=
  not_mem_of_mem_primeFactors_stripPrimes
    (Nat.primeFactors_mono he (stripPrimes_ne_zero P n) hp)
lemma mem_of_dvd_keepPrimes {P: Finset ℕ} {n c p: ℕ} (hc: c ∣ keepPrimes P n)
    (hp : p ∈ c.primeFactors) : p ∈ P :=
  mem_of_mem_primeFactors_keepPrimes (Nat.primeFactors_mono hc (keepPrimes_ne_zero P n) hp)
lemma stripPrimes_prod {P: Finset ℕ} {d: ℕ} {m: Fin d → ℕ} (hm: ∀ i, m i ≠ 0) :
    ∏ i, stripPrimes P (m i) = stripPrimes P (∏ i, m i) := by
  refine Nat.eq_of_factorization_eq (prod_ne_zero_iff.2 fun i _ => stripPrimes_ne_zero P _)
    (stripPrimes_ne_zero P _) fun p => ?_
  rw [Nat.factorization_prod fun i _ => stripPrimes_ne_zero P _, factorization_stripPrimes,
    Nat.factorization_prod fun i _ => hm i, Finsupp.filter_sum]
  simp only [factorization_stripPrimes]
lemma keepPrimes_prod {P: Finset ℕ} {d: ℕ} {m: Fin d → ℕ} (hm: ∀ i, m i ≠ 0) :
    ∏ i, keepPrimes P (m i) = keepPrimes P (∏ i, m i) := by
  refine Nat.eq_of_factorization_eq (prod_ne_zero_iff.2 fun i _ => keepPrimes_ne_zero P _)
    (keepPrimes_ne_zero P _) fun p => ?_
  rw [Nat.factorization_prod fun i _ => keepPrimes_ne_zero P _, factorization_keepPrimes,
    Nat.factorization_prod fun i _ => hm i, Finsupp.filter_sum]
  simp only [factorization_keepPrimes]
lemma stripPrimes_stripPrimes {P Q: Finset ℕ} (hQP: Q ⊆ P) (n: ℕ) :
    stripPrimes P (stripPrimes Q n) = stripPrimes P n := by
  refine Nat.eq_of_factorization_eq (stripPrimes_ne_zero P _) (stripPrimes_ne_zero P _)
    fun p => ?_
  rw [factorization_stripPrimes, factorization_stripPrimes, factorization_stripPrimes,
    Finsupp.filter_apply, Finsupp.filter_apply, Finsupp.filter_apply]
  by_cases h : p ∈ P
  · simp [h]
  · have hq : p ∉ Q := fun hq => h (hQP hq)
    simp [h, hq]
theorem sum_finMulAntidiag_eq_mul (P: Finset ℕ) (d: ℕ) {n: ℕ} (hn: n ≠ 0)
    (φ ψ : ℕ → ℝ) :
    ∑ m ∈ Nat.finMulAntidiag d n, ∏ i, φ (stripPrimes P (m i)) * ψ (keepPrimes P (m i)) =
      (∑ e ∈ Nat.finMulAntidiag d (stripPrimes P n), ∏ i, φ (e i)) *
        ∑ c ∈ Nat.finMulAntidiag d (keepPrimes P n), ∏ i, ψ (c i) := by
  rw [sum_mul_sum, ← sum_product']
  simp_rw [← prod_mul_distrib]
  refine sum_nbij' (fun m => (fun i => stripPrimes P (m i), fun i => keepPrimes P (m i)))
    (fun ec i => ec.1 i * ec.2 i) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro m hm
    have hm' := Nat.ne_zero_of_mem_finMulAntidiag hm
    have hprod := Nat.prod_eq_of_mem_finMulAntidiag hm
    simp only [mem_product, Nat.mem_finMulAntidiag]
    exact ⟨⟨by rw [stripPrimes_prod hm', hprod], stripPrimes_ne_zero P n⟩,
      by rw [keepPrimes_prod hm', hprod], keepPrimes_ne_zero P n⟩
  · rintro ⟨e, c⟩ hec
    simp only [mem_product, Nat.mem_finMulAntidiag] at hec ⊢
    refine ⟨?_, hn⟩
    rw [prod_mul_distrib, hec.1.1, hec.2.1, stripPrimes_mul_keepPrimes P hn]
  · intro m hm
    funext i
    exact stripPrimes_mul_keepPrimes P (Nat.ne_zero_of_mem_finMulAntidiag hm i)
  · rintro ⟨e, c⟩ hec
    simp only [mem_product] at hec
    have h : ∀ i, stripPrimes P (e i * c i) = e i ∧ keepPrimes P (e i * c i) = c i :=
      fun i => stripPrimes_keepPrimes_mul (Nat.ne_zero_of_mem_finMulAntidiag hec.1 i)
        (Nat.ne_zero_of_mem_finMulAntidiag hec.2 i)
        (fun p hp => not_mem_of_dvd_stripPrimes (Nat.dvd_of_mem_finMulAntidiag hec.1 i) hp)
        (fun p hp => mem_of_dvd_keepPrimes (Nat.dvd_of_mem_finMulAntidiag hec.2 i) hp)
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩
theorem card_finMulAntidiag_le (d: ℕ) :
    ∀ n : ℕ, (Nat.finMulAntidiag d n).card ≤ d ^ ArithmeticFunction.cardFactors n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp [Nat.finMulAntidiag_zero_right]
      · simp [Nat.finMulAntidiag_one]
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    obtain ⟨m, rfl⟩ := hpn
    have hm : m ≠ 0 := by rintro rfl; omega
    have hlt : m < p * m := lt_mul_left (Nat.pos_of_ne_zero hm) hp.one_lt
    rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hm,
      ArithmeticFunction.cardFactors_apply_prime hp, add_comm, pow_succ']
    calc (Nat.finMulAntidiag d (p * m)).card
        ≤ ((univ : Finset (Fin d)) ×ˢ Nat.finMulAntidiag d m).card := by
          refine card_le_card_of_surjOn
            (fun ig => Function.update ig.2 ig.1 (p * ig.2 ig.1)) fun f hf => ?_
          have hf' := Nat.prod_eq_of_mem_finMulAntidiag hf
          obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1
            (hf' ▸ dvd_mul_right p m)
          obtain ⟨a, ha⟩ := hi
          refine ⟨(i, Function.update f i a), ?_, ?_⟩
          · simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, mem_coe,
              Nat.mem_finMulAntidiag, true_and]
            refine ⟨?_, hm⟩
            rw [← mul_prod_erase univ f (mem_univ i), ha, mul_assoc] at hf'
            rw [prod_update_of_mem (mem_univ i), ← Nat.eq_of_mul_eq_mul_left hp.pos hf']
            congr 1
            exact prod_congr (by ext; simp) fun _ _ => rfl
          · simp [← ha]
      _ ≤ d * d ^ ArithmeticFunction.cardFactors m := by
          rw [card_product, card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_left _ (ih m hlt)
end
end Erdos408
end

section
namespace Erdos408
open Finset
noncomputable section
def candidateGroups (x: ℝ): Finset (Finset ℕ) :=
  smallGroups x ∪ bigGroups x
def coreFactor (x γ: ℝ) (j e: ℕ): ℝ :=
  if x ^ γ < e ∧ ∀ p ∈ e.primeFactors, proxyCutoff x < p then
    1 / (dampedDensity x j * Real.log e)
  else 0
def proxyCore (x γ: ℝ) (j v: ℕ): ℝ :=
  ∑ e ∈ Nat.finMulAntidiag j (candidateStrip x v), ∏ i, coreFactor x γ j (e i)
def proxyCoeff (x γ: ℝ) (j v: ℕ): ℝ :=
  ∑ m ∈ Nat.finMulAntidiag j v, ∏ i, strippedProxy x γ j (m i)
def allocationFactor (x: ℝ) (j v: ℕ): ℝ :=
  (Nat.finMulAntidiag j (keepPrimes (candidatePrimes x) v)).card *
    ((j : ℝ)⁻¹) ^ candidateOmega x v
lemma candidateOmega_eq_cardFactors (x: ℝ) (n: ℕ) :
    candidateOmega x n = ArithmeticFunction.cardFactors (keepPrimes (candidatePrimes x) n) := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, factorization_keepPrimes,
    Finsupp.sum, Finsupp.support_filter, Nat.support_factorization, candidateOmega]
  refine sum_congr rfl fun p hp => ?_
  rw [Finsupp.filter_apply_pos _ _ (mem_filter.1 hp).2]
lemma candidateOmega_keepPrimes (x: ℝ) (n: ℕ) :
    candidateOmega x (keepPrimes (candidatePrimes x) n) = candidateOmega x n := by
  rw [candidateOmega_eq_cardFactors, candidateOmega_eq_cardFactors]
  congr 1
  refine Nat.eq_of_factorization_eq (keepPrimes_ne_zero _ _) (keepPrimes_ne_zero _ _)
    fun p => ?_
  rw [factorization_keepPrimes, factorization_keepPrimes]
  simp only [Finsupp.filter_apply]
  split_ifs <;> rfl
lemma strippedProxy_eq (x γ: ℝ) (j m: ℕ) :
    strippedProxy x γ j m = coreFactor x γ j (candidateStrip x m) *
      ((j : ℝ)⁻¹) ^ candidateOmega x (keepPrimes (candidatePrimes x) m) := by
  rw [candidateOmega_keepPrimes]
  unfold strippedProxy coreFactor dampedWeight
  split_ifs with h₁ h₂ h₃ h₃ <;> first | (exfalso; tauto) | ring
lemma cardFactors_prod {ι: Type*} (s: Finset ι) {f: ι → ℕ} (hf: ∀ i ∈ s, f i ≠ 0) :
    ArithmeticFunction.cardFactors (∏ i ∈ s, f i) =
      ∑ i ∈ s, ArithmeticFunction.cardFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ArithmeticFunction.cardFactors_mul
      (hf a (mem_insert_self a s)) (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]
theorem proxyCoeff_eq (x γ: ℝ) (j: ℕ) {v: ℕ} (hv: v ≠ 0) :
    proxyCoeff x γ j v = proxyCore x γ j v * allocationFactor x j v := by
  simp only [proxyCoeff, proxyCore, strippedProxy_eq, candidateStrip]
  rw [sum_finMulAntidiag_eq_mul _ _ hv (coreFactor x γ j)
    fun c => ((j : ℝ)⁻¹) ^ candidateOmega x c]
  congr 1
  rw [allocationFactor, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun c hc => ?_
  rw [prod_pow_eq_pow_sum]
  congr 1
  have hc0 := Nat.ne_zero_of_mem_finMulAntidiag hc
  simp_rw [candidateOmega_eq_cardFactors]
  rw [← cardFactors_prod _ fun i _ => keepPrimes_ne_zero _ _, keepPrimes_prod hc0,
    Nat.prod_eq_of_mem_finMulAntidiag hc, ← candidateOmega_eq_cardFactors,
    ← candidateOmega_eq_cardFactors, candidateOmega_keepPrimes]
lemma allocationFactor_nonneg (x: ℝ) (j v: ℕ): 0 ≤ allocationFactor x j v := by
  unfold allocationFactor
  positivity
lemma allocationFactor_le_one (x: ℝ) {j: ℕ} (hj: 1 ≤ j) (v: ℕ) :
    allocationFactor x j v ≤ 1 := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  rw [allocationFactor, candidateOmega_eq_cardFactors, inv_pow, ← div_eq_mul_inv,
    div_le_one (by positivity)]
  exact_mod_cast card_finMulAntidiag_le j _
lemma allocationFactor_eq_one (x: ℝ) {j: ℕ} (hj: 1 ≤ j) {v: ℕ}
    (hv : Squarefree (keepPrimes (candidatePrimes x) v)) : allocationFactor x j v = 1 := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  rw [allocationFactor, Nat.card_finMulAntidiag_of_squarefree hv,
    (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
      (keepPrimes_ne_zero _ _)).2 hv, ← candidateOmega_eq_cardFactors]
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ hj0, one_pow]
lemma exists_sq_dvd_of_not_squarefree (x: ℝ) {v: ℕ} (hv: v ≠ 0)
    (h : ¬ Squarefree (keepPrimes (candidatePrimes x) v)) :
    ∃ p ∈ candidatePrimes x, p * p ∣ v := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hpp⟩ := h
  refine ⟨p, mem_of_mem_primeFactors_keepPrimes (Nat.mem_primeFactors.2
    ⟨hp, (dvd_mul_right p p).trans hpp, keepPrimes_ne_zero _ _⟩), hpp.trans ?_⟩
  exact ⟨stripPrimes _ v, by rw [mul_comm, stripPrimes_mul_keepPrimes _ hv]⟩
lemma prime_of_mem_candidatePrimes {x: ℝ} {p: ℕ} (hp: p ∈ candidatePrimes x) :
    p.Prime := by
  obtain ⟨g, hg, hpg⟩ := mem_biUnion.1 hp
  rcases mem_union.1 hg with hg | hg <;>
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hg
    exact (mem_filter.1 hpg).2
lemma dampedDensity_pos (x: ℝ) {j: ℕ} (hj: 1 ≤ j): 0 < dampedDensity x j := by
  have hj1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
  refine mul_pos (prod_pos fun p hp => ?_) (prod_pos fun p hp => inv_pos.2 ?_)
  · have hp2 : (2 : ℝ) ≤ p := by
      have := (mem_filter.1 hp).1
      rw [mem_Icc, Nat.ceil_le] at this
      exact this.1
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_candidatePrimes hp).two_le
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
lemma coreFactor_nonneg {x γ: ℝ} {j: ℕ} (hj: 1 ≤ j) (hxγ: 1 ≤ x ^ γ) (e: ℕ) :
    0 ≤ coreFactor x γ j e := by
  unfold coreFactor
  split_ifs with h
  · have := dampedDensity_pos x hj
    have : 0 < Real.log e := Real.log_pos (by linarith [h.1])
    positivity
  · exact le_rfl
lemma proxyCore_nonneg {x γ: ℝ} {j: ℕ} (hj: 1 ≤ j) (hxγ: 1 ≤ x ^ γ) (v: ℕ) :
    0 ≤ proxyCore x γ j v :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => coreFactor_nonneg hj hxγ _
lemma proxyCore_stripPrimes {x γ: ℝ} {j: ℕ} {S: Finset ℕ} (hS: S ⊆ candidatePrimes x)
    (v : ℕ) : proxyCore x γ j (stripPrimes S v) = proxyCore x γ j v := by
  rw [proxyCore, proxyCore, candidateStrip, candidateStrip, stripPrimes_stripPrimes hS]
end
end Erdos408
end

section
noncomputable section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.Blueprint.Graph
def L (x: ℝ): ℝ := Real.log x
def T (x: ℝ): ℝ := Real.log (L x)
def W (x: ℝ): ℝ := Real.exp (Real.sqrt (L x))
def phase (t: ℝ): ℂ := Complex.exp (2 * Real.pi * t * Complex.I)
def imaginaryPower (n: ℕ) (ζ: ℝ): ℂ := Complex.exp (ζ * Real.log n * Complex.I)
structure FixedData where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  c₀ : ℝ
  C₀ : ℝ
  vMin : ℝ
  vMax : ℝ
  q : ℝ
  ell : ℕ
  a_pos : 0 < a
  ab : a < b
  bc : b < c
  cd : c < d
  d_lt : d < (47 : ℝ) / 100
  c₀_pos : 0 < c₀
  C₀_pos : 0 < C₀
  vMin_pos : 0 < vMin
  vMax_pos : 0 < vMax
  q_pos : 0 < q
  q_lt : q < 1
  ell_pos : 1 ≤ ell
structure PrimeGroups where
  count : ℕ
  primes : Fin count → Finset ℕ
  big : Fin count → Bool
  prime : ∀ g p, p ∈ primes g → Nat.Prime p
  disjoint : ∀ g h, g ≠ h → Disjoint (primes g) (primes h)
namespace PrimeGroups
variable (P: PrimeGroups)
abbrev Group := Fin P.count
abbrev Prime (g: P.Group) := {p: ℕ // p ∈ P.primes g}
def smallGroups: Finset P.Group := Finset.univ.filter (fun g => P.big g = false)
def bigGroups: Finset P.Group := Finset.univ.filter (fun g => P.big g = true)
def allPrimes: Finset ℕ := Finset.univ.biUnion P.primes
def V (g: P.Group): ℝ := ∑ p ∈ P.primes g, (p: ℝ)⁻¹
def mu (g: P.Group) (p: P.Prime g): ℝ := (P.V g * p.val)⁻¹
def omegaGroup (g: P.Group) (n: ℤ): ℕ := (P.primes g |>.filter (fun p: ℕ => (p: ℤ) ∣ n)).card
def omega (n: ℤ): ℕ := ∑ g, P.omegaGroup g n
def Admissible (F: FixedData) (x: ℝ): Prop :=
  F.c₀ * T x ≤ (P.smallGroups.card : ℝ) ∧
  (P.smallGroups.card : ℝ) ≤ F.C₀ * T x ∧
  F.c₀ * T x ≤ (P.bigGroups.card : ℝ) ∧
  (P.bigGroups.card : ℝ) ≤ F.C₀ * T x ∧
  (∀ g, F.vMin ≤ P.V g ∧ P.V g ≤ F.vMax) ∧
  (∀ g p, p ∈ P.primes g →
    if P.big g then Real.exp ((L x) ^ F.c) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((L x) ^ F.d)
    else Real.exp ((L x) ^ F.a) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((L x) ^ F.b))
abbrev Labels (M: ℕ) := (g: P.Group) → Fin M → P.Prime g
abbrev BigGroup := {g: P.Group // P.big g = true}
abbrev BigLabels (M: ℕ) := (g: P.BigGroup) → Fin M → P.Prime g.val
abbrev Aux (J: ℕ) := (g: P.Group) → Fin J → P.Prime g
abbrev BigAux (J: ℕ) := (g: P.BigGroup) → Fin J → P.Prime g.val
abbrev Permutations (M: ℕ) := P.Group → Equiv.Perm (Fin M)
abbrev BigPermutations (M: ℕ) := P.BigGroup → Equiv.Perm (Fin M)
def restrictBig {M: ℕ} (a: P.Labels M): P.BigLabels M := fun g => a g.val
def physical (M: ℕ) (n: ℤ) (a: P.Labels M): Prop :=
  ∀ g, Function.Injective (a g) ∧ ∀ i, ((a g i).val : ℤ) ∣ n
def markMass (M: ℕ): ℝ := ∏ g, (P.V g) ^ (-(M: ℤ))
def idealMass {M: ℕ} (a: P.BigLabels M): ℝ := ∏ g, ∏ i, P.mu g.val (a g i)
def act {M: ℕ} (π: P.Permutations M) (a: P.Labels M): P.Labels M :=
  fun g i => a g (π g i)
def actBig {M: ℕ} (π: P.BigPermutations M) (a: P.BigLabels M): P.BigLabels M :=
  fun g i => a g (π g i)
end PrimeGroups
structure Pattern (P : PrimeGroups) (J ell m : ℕ) where
  changed : P.Group → Finset (Fin J)
  small : ∀ g, P.big g = false → changed g = ∅
  bound : ∀ g, (changed g).card ≤ m
  coefficient : P.BigLabels (J + ell) → P.BigLabels (J + ell) → P.BigAux J → ℂ
  coefficient_aux_ext : ∀ a b u v,
    (∀ g i, i ∈ changed g.val → u g i = v g i) → coefficient a b u = coefficient a b v
namespace Pattern
variable {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
def slot (_ν: Pattern P J ell m) (i: Fin J): Fin (J + ell) := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right J ell)⟩
def shared (g: P.Group) (i: Fin (J + ell)): Prop :=
  ∃ j : Fin J, ν.slot j = i ∧ j ∉ ν.changed g
def t (g: P.Group): ℕ := ell + (ν.changed g).card
def D (a: P.Labels (J + ell)) (u: P.Aux J): ℕ :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val
def DBig (a: P.BigLabels (J + ell)) (u: P.BigAux J): ℕ :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g.val then (u g i).val else (a g (ν.slot i)).val
def compatible (a b: P.Labels (J + ell)): Prop :=
  ∀ g i, ν.shared g i → a g i = b g i
def matchesBig (a b: P.BigLabels (J + ell)): Prop :=
  ∀ g i, ν.shared g.val i → a g i = b g i
def ban (a b: P.Labels (J + ell)) (u: P.Aux J): Prop :=
  ∀ g i, i ∈ ν.changed g → ∀ j, u g i ≠ a g j ∧ u g i ≠ b g j
def auxMass (_ν: Pattern P J ell m) (u: P.Aux J): ℝ := ∏ g, ∏ i, P.mu g (u g i)
def bigAuxMass (_ν: Pattern P J ell m) (u: P.BigAux J): ℝ := ∏ g, ∏ i, P.mu g.val (u g i)
def freshMass (b: P.BigLabels (J + ell)): ℝ :=
  ∏ g, ∏ i, if ν.shared g.val i then 1 else P.mu g.val (b g i)
def physicalTargetMass: ℝ := ∏ g, (P.V g) ^ (-(ν.t g: ℤ))
end Pattern
structure Model (F : FixedData) (P : PrimeGroups) (J m : ℕ) where
  patternCount : ℕ
  pattern : Fin patternCount → Pattern P J F.ell m
  k : ℤ
  zeta : ℝ
namespace Model
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ} (A: Model F P J m)
abbrev Labels (_A: Model F P J m) := P.Labels (J + F.ell)
abbrev BigLabels (_A: Model F P J m) := P.BigLabels (J + F.ell)
abbrev State := ℤ × A.Labels
def idealRaw (θ: ℝ) (a b: A.BigLabels): ℂ :=
  ∑ v, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b then
      ((A.pattern v).bigAuxMass u * (A.pattern v).freshMass b : ℝ) *
      (A.pattern v).coefficient a b u * imaginaryPower ((A.pattern v).DBig a u) A.zeta *
      phase (θ * (A.pattern v).DBig a u)
    else 0
def idealKernel (θ: ℝ) (a b: A.BigLabels): ℂ :=
  ((Fintype.card (P.BigPermutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
    ∑ π : P.BigPermutations (J + F.ell), ∑ τ : P.BigPermutations (J + F.ell),
      A.idealRaw θ (P.actBig π a) (P.actBig τ b)
def damping (_A: Model F P J m) (n: ℤ): ℝ := F.q ^ (((P.omega n: ℝ) - (J + F.ell) * P.count) / 2)
def physicalRaw (absolute: Bool) (z z' : A.State): ℂ :=
  if P.physical (J + F.ell) z.1 z.2 ∧ P.physical (J + F.ell) z'.1 z'.2 then
    ∑ v, ∑ u : P.Aux J,
      if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
          z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
        let c := (A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
          (fun g => u g.val) * imaginaryPower ((A.pattern v).D z.2 u) A.zeta
        ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
          A.damping z.1 * A.damping z'.1 : ℝ) * (if absolute then (‖c‖ : ℂ) else c)
      else 0
  else 0
def physicalKernel (absolute: Bool) (z z' : A.State): ℂ :=
  ((Fintype.card (P.Permutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
    ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
      A.physicalRaw absolute (z.1, P.act π z.2) (z'.1, P.act τ z'.2)
def stateMass (z: A.State): ℝ :=
  if P.physical (J + F.ell) z.1 z.2 then P.markMass (J + F.ell) else 0
def patternMass: ℝ := ∑ v, sSup (Set.range (fun (z: A.BigLabels × A.BigLabels × P.BigAux J) =>
  ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
end Model
def dyad (X: ℝ): Finset ℤ := Finset.Ico ⌈X⌉ ⌈2 * X⌉
def R (x: ℝ): ℕ := ⌈(L x) ^ ((52: ℝ) / 100)⌉₊
def N (x: ℝ): ℕ := 2 * R x
def kernelComp {α: Type*} (K H: α → α → ℂ) (a b: α): ℂ := ∑' z, K a z * H z b
def kernelPower {α: Type*} (K: α → α → ℂ): ℕ → α → α → ℂ
  | 0, a, b => if a = b then 1 else 0
  | n + 1, a, b => kernelComp K (kernelPower K n) a b
namespace Model
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ} (A: Model F P J m)
def adjointKernel (a b: A.State): ℂ := star (A.physicalKernel false b a)
def rootMoment (r: ℕ) (n: ℤ): ℝ :=
  (∑ a : A.Labels, ∑ b : A.Labels, (A.stateMass (n, a) : ℂ) *
    kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) r (n, a) (n, b)).re
def averageMoment (x X: ℝ): ℝ :=
  ((dyad X).card : ℝ)⁻¹ * ∑ n ∈ dyad X, A.rootMoment (R x) n
def pair (s t: Finset A.State) (f g: A.State → ℂ): ℂ :=
  ∑ a ∈ s, ∑ b ∈ t, (A.stateMass a : ℂ) * star (f a) * A.physicalKernel false a b * g b
def normSq (s: Finset A.State) (f: A.State → ℂ): ℝ :=
  ∑ z ∈ s, A.stateMass z * ‖f z‖ ^ 2
end Model
namespace PrimeGroups
variable (P: PrimeGroups)
abbrev GroupPrime := {p: ℕ // p ∈ P.allPrimes}
abbrev Residues := (p: P.GroupPrime) → Fin p.val
def pathFactor (n: ℕ) (q: Fin (n + 1) → ℝ) (h: Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (z : ℤ) : ℝ :=
  ∏ p ∈ P.allPrimes, ∏ i : Fin (n + 1),
    if p ∈ active i then (if (p : ℤ) ∣ z + h i then 1 else 0)
    else if (p : ℤ) ∣ z + h i then q i else 1
def residuePathFactor (n: ℕ) (q: Fin (n + 1) → ℝ) (h: Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (y : P.Residues) : ℝ :=
  ∏ p : P.GroupPrime, ∏ i : Fin (n + 1),
    if p.val ∈ active i then (if (p.val : ℤ) ∣ (y p).val + h i then 1 else 0)
    else if (p.val : ℤ) ∣ (y p).val + h i then q i else 1
def residueExpectation (n: ℕ) (q: Fin (n + 1) → ℝ) (h: Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) : ℝ :=
  (Fintype.card P.Residues : ℝ)⁻¹ * ∑ y : P.Residues, P.residuePathFactor n q h active y
end PrimeGroups
end Erdos821.Blueprint.Graph
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
