import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part069Connectivity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part095Systems
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part096Riemann
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part098Proof
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part023Dictionary
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part024PeriodGeneration
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part025Compare
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part051Path
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part066Integer
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part067DimensionSmooth
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part113HdR
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.Recognition
section

section

open AlgebraicGeometry MeasureTheory KaehlerDifferential
open scoped ContDiff

namespace OAI.NumberTheory.Transcendence.Curves.Recognition

section
variable (k A : Type) [Field k] [CommRing A] [Algebra k A]

theorem smooth_relative :
    SmoothCurve k A ↔
      SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
  smoothCurve_iff_sp.trans Scheme.Hom.smoothOfRelativeDimension_iff_rdim.symm

theorem smooth_connected :
    SmoothCurve k A ∧ ConnectedSpace (PrimeSpectrum A) ↔
      Algebra.Smooth k A ∧ IsDomain A ∧ ringKrullDim A = 1 := by
  let f := Sp.map (algebraMap k A)
  have sm : Smooth f ↔ Algebra.Smooth k A :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).trans RingHom.smooth_algebraMap
  have dim [Smooth f] [ConnectedSpace (Sp A)] (x : Sp A) :
      f.rdim x = 1 ↔ ringKrullDim A = 1 := by
    have h := (f.rdim_eq_dim x).trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A)
    rw [← h]
    norm_cast
  rw [smoothCurve_iff_sp]
  constructor
  · rintro ⟨⟨(s : Smooth f), d⟩, (c : ConnectedSpace (Sp A))⟩
    let ⟨x⟩ := c.toNonempty
    exact ⟨sm.mp s, (affine_isIntegral_iff _).mp f.isIntegral_of_smooth, (dim x).mp (d x)⟩
  · rintro ⟨sm', _, d⟩
    have := sm.mpr sm'
    have c : ConnectedSpace (PrimeSpectrum A) := inferInstance
    have c' : ConnectedSpace (Sp A) := c
    exact ⟨⟨this, fun x => (dim x).mpr d⟩, c⟩

/-- ∧ⁿ Ω = 0 for n ≥ 2, so all regular differentials are closed. -/
theorem exterior [SmoothCurve k A] {n : ℕ} (hn : 1 < n) :
    Subsingleton (⋀[A]^n Ω[A⁄k]) := by
  have := SmoothCurve.smooth_aff k A
  have := Geo.NΓ_subsingleton_high (SFT.aff k A) (i := n) (fun x => by
    rw [SmoothCurve.rdim_aff]; exact_mod_cast hn)
  let i := GA.Exterior.power A (LogFam.rd (algebraMap k A)).Omega n
  have := ((HdR.sectionMap_bij k A n).injective.comp i.injective).subsingleton
  exact (exteriorPower.map_surjective (f := (HdR.readOmega k A).symm.toLinearMap)
    (HdR.readOmega k A).symm.surjective).subsingleton

end

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {ι : k →+* ℂ}

theorem poles (L : Line k) (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
    (σ : K →+* ℂ) :
    (L.poles (σ.comp (algebraMap k K)) : Set ℂ) = σ '' L.d.rootSet K := by
  let := (σ.comp (algebraMap k K)).toAlgebra
  have h := (IsAlgClosed.splits (L.d.map (algebraMap k K))).image_rootSet
    (show K →ₐ[k] ℂ from { σ with commutes' := fun _ => rfl })
  change σ '' _ = _ at h
  rw [h]
  ext z
  rw [Finset.mem_coe, Line.mem_poles, Polynomial.mem_rootSet, and_iff_right L.ne]
  rfl

theorem curve_of_cover {L : Line k} (B : Cover L) : SmoothCurve k B :=
  inferInstance

private theorem coord : CurveCoord := CurveCoord.assemblyStep

/-- Coordinate chart with regular parameter and analytic inverse. -/
theorem chart [SmoothCurve k A] (x : Sol ι A) :
    ∃ (e : OpenPartialHomeomorph (Sol ι A) ℂ) (t : A),
      x ∈ e.source ∧
      (∀ y ∈ e.source, e y = y t) ∧
      (∀ z ∈ e.target, ∀ b : A, AnalyticAt ℂ (fun u => e.symm u b) z) := by
  obtain ⟨e,hx,t,he⟩ := coord.coordinate x
  exact ⟨_, t, hx, he, fun z hz b =>
    ((Sol.regAt_iff.mp (e.symm_regAt hz)).self_of_nhds b).analyticAt⟩

open Set

variable {c : ℝ → Sol ι A}

/-- Pullback coefficient at a differentiable parameter: depends only on
the differential itself, not the expression. -/
theorem pullCoeff_independent (t : ℝ)
    (d : ∀ a, DifferentiableAt ℝ (fun s => c s a) t)
    {e f : List (A × A)} (h : omegaExpr k e = omegaExpr k f) :
    pullCoeff c e t = pullCoeff c f t := by
  let := ι.toAlgebra
  let := (c t).toRingHom.toAlgebra
  have : IsScalarTower k A ℂ := .of_algebraMap_eq fun a => ((c t).commutes a).symm
  let D : Derivation k A ℂ :=
    { toFun a := deriv (fun s => c s a) t
      map_add' a b := by
        simp only [map_add]
        exact deriv_fun_add (d a) (d b)
      map_smul' r a := by
        simp only [Sol.map_smul]
        exact deriv_const_mul (ι r) (d a)
      map_one_eq_zero' := by
        change deriv (fun s => c s 1) t = 0
        simp
      leibniz' a b := by
        change deriv (fun s => c s (a*b)) t = _
        simp only [map_mul]
        rw [deriv_fun_mul (d a) (d b), mul_comm _ (c t b), add_comm]
        rfl }
  have eq (l) : pullCoeff c l t = D.liftKaehlerDifferential (omegaExpr k l) := by
    simp only [pullCoeff, omegaExpr, map_list_sum, List.map_map, Function.comp_def,
      map_smul, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  rw [eq, eq, h]

/-! ### The simplex version of iterated integrals -/

variable {n : ℕ}

/-- Open simplex in reverse chronological indexing. -/
def simplex (n : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {t | StrictAnti t ∧ ∀ i, t i ∈ Ioo 0 x}

private lemma measurable_simplex (n : ℕ) (x : ℝ) :
    MeasurableSet (simplex n x) := by
  rw [simplex, Set.ofPred_and]
  refine .inter ?_ ?_
  · unfold StrictAnti
    simp only [Set.ofPred_forall]
    exact .iInter fun i => .iInter fun j => .iInter fun _ =>
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  · rw [Set.ofPred_forall]
    exact .iInter fun _ => (measurable_pi_apply _) measurableSet_Ioo

private lemma cons {s : ℝ} {t : Fin n → ℝ} {x : ℝ} :
    Fin.cons s t ∈ simplex (n+1) x ↔ s ∈ Ioo 0 x ∧ t ∈ simplex n s := by
  simp only [simplex, Set.mem_ofPred_eq, StrictAnti, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.succ_lt_succ_iff, mem_Ioo]
  simp
  exact ⟨fun ⟨⟨h,e⟩,a,b⟩ => ⟨a,e,fun i => ⟨(b i).1,h i⟩⟩,
    fun ⟨a,e,b⟩ => ⟨⟨fun i => (b i).2,e⟩,a,fun i => ⟨(b i).1,(b i).2.trans a.2⟩⟩⟩

variable {α : Type}
variable {w : α → ℝ → ℂ}

/-- Integrability and simplex formula for arbitrary L¹ integrands. -/
theorem integrable_simplex (hw : ∀ i, IntervalIntegrable (w i) volume 0 1)
    (l : Fin n → α) {x : ℝ} (hx : x ≤ 1) :
    IntegrableOn (fun t => ∏ i, w (l i) (t i)) (simplex n x) := by
  suffices IntegrableOn (fun t => ∏ i, w (l i) (t i))
      (univ.pi fun _ => Ioc 0 1) from
    this.mono_set (fun _ h i _ => ⟨(h.2 i).1, (h.2 i).2.le.trans hx⟩)
  rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  exact .fintype_prod fun i => (hw (l i)).1

theorem simplex_formula (hw : ∀ i, IntervalIntegrable (w i) volume 0 1)
    (l : Fin n → α) {x : ℝ} (hx : x ∈ Icc 0 1) :
    wordIntegral w (List.ofFn l) x = ∫ t in simplex n x, ∏ i, w (l i) (t i) := by
  induction n generalizing x with
  | zero =>
    have : simplex 0 x = univ := by simp [simplex, StrictAnti]
    simp [wordIntegral, this, Measure.real, volume_pi]
  | succ n ih =>
    symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have he : MeasurePreserving e :=
      .symm _ (volume_preserving_piFinSuccAbove _ _)
    rw [← integral_indicator (measurable_simplex _ _),
      ← he.integral_comp e.measurableEmbedding, Measure.volume_eq_prod, integral_prod]
    · rw [List.ofFn_succ, wordIntegral, intervalIntegral.integral_of_le hx.1,
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1
      funext s
      have ec (t : Fin n → ℝ) : e (s,t) = Fin.cons s t := by
        simp [e]
      simp_rw [ec]
      by_cases hs : s ∈ Ioo 0 x
      · rw [indicator_of_mem hs,
          ih _ ⟨hs.1.le,hs.2.le.trans hx.2⟩, ← integral_indicator (measurable_simplex _ _),
          ← integral_const_mul]
        congr 1
        funext t
        by_cases ht : t ∈ simplex n s
        · rw [indicator_of_mem (cons.mpr ⟨hs,ht⟩), indicator_of_mem ht, Fin.prod_univ_succ]
          simp
        · rw [indicator_of_notMem (mt cons.mp fun h => ht h.2), indicator_of_notMem ht, mul_zero]
      · classical
        simp [Set.indicator, cons, hs]
    · have h := (integrable_indicator_iff (measurable_simplex _ _)).mpr
        (integrable_simplex hw l hx.2)
      exact (he.integrable_comp h.1).mpr h

/-- Simplex formula on our curves. -/
theorem iterated (hc : PiecewiseSmooth c) (l : Fin n → List (A × A)) :
    IntegrableOn (fun t => ∏ i, pullCoeff c (l i) (t i)) (simplex n 1) ∧
    wordIntegral (pullCoeff c) (List.ofFn l) 1 =
      ∫ t in simplex n 1, ∏ i, pullCoeff c (l i) (t i) :=
  have hi := CurvePeriods.Coefficient.pullCoeff_integrable hc
  ⟨integrable_simplex hi l le_rfl, simplex_formula hi l ⟨zero_le_one,le_rfl⟩⟩

/-- Differential characterization at finite truncation, coefficientwise.
Empty coefficient normalized throughout. -/
structure Solves (n : ℕ) (t : ℕ → ℝ) (w : α → ℝ → ℂ)
    (U : List α → ℝ → ℂ) (j : ℕ) : Prop where
  continuous (l : List α) (hj : l.length ≤ j) : ContinuousOn (U l) (Icc 0 1)
  nil : EqOn (U []) (fun _ => 1) (Icc 0 1)
  init (a : α) (l : List α) (hj : l.length < j) : U (a :: l) 0 = 0
  cons (a : α) (l : List α) (hj : l.length < j)
      (i) (hi : i < n) (s) (hs : s ∈ Ioo (t i) (t (i+1))) :
    HasDerivAt (U (a :: l)) (w a s * U l s) s

variable {t : ℕ → ℝ}

private lemma unique_pieces (z : t 0 = 0) (o : t n = 1)
    (m : ∀ i, i < n → t i < t (i+1)) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) (z' : f 0 = 0)
    (d : ∀ i, i < n → ∀ x ∈ Ioo (t i) (t (i+1)), x ∈ Icc (0:ℝ) 1 → HasDerivAt f 0 x)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    f x = 0 := by
  suffices h : ∀ i (hi : i ≤ n) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
      (hle : x ≤ t i), f x = 0 from h n le_rfl x hx (o ▸ hx.2)
  have ht : MonotoneOn t (Iic n) :=
    monotoneOn_of_le_succ ordConnected_Iic (fun i _ _ hi => (m i hi).le)
  intro i hi
  induction i with
  | zero =>
    intro x hx hle
    rw [z] at hle
    rwa [le_antisymm hle hx.1]
  | succ i ih =>
    intro x hx hle
    have h : i ≤ n := Nat.le_of_succ_le hi
    have h0 : 0 ≤ t i := z ▸ ht (Nat.zero_le _) h (Nat.zero_le _)
    rcases le_total x (t i) with hle' | hle'
    · exact ih h x hx hle'
    have sub := Icc_subset_Icc h0 hx.2
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle'
      (hf.mono sub) (f' := fun _ => 0)
      (fun y hy => d i hi y ⟨hy.1,hy.2.trans_le hle⟩ (sub ⟨hy.1.le,hy.2.le⟩))
      intervalIntegrable_const
    simpa [ih h _ (sub ⟨le_rfl,hle'⟩) le_rfl] using eq.symm

theorem Solves.unique (z : t 0 = 0) (o : t n = 1)
    (m : ∀ i, i < n → t i < t (i+1))
    {U V : List α → ℝ → ℂ} {j : ℕ} (u : Solves n t w U j) (v : Solves n t w V j)
    (l : List α) (hj : l.length ≤ j) :
    EqOn (U l) (V l) (Icc 0 1) := by
  induction l with
  | nil => exact u.nil.trans v.nil.symm
  | cons a l ih =>
    intro x hx
    refine sub_eq_zero.mp (unique_pieces z o m
      ((u.continuous _ hj).sub (v.continuous _ hj)) ?_ ?_ x hx)
    · simp [u.init a l hj, v.init a l hj]
    · intro i hi s hs hs'
      have d := (u.cons a l hj i hi s hs).sub (v.cons a l hj i hi s hs)
      simpa [ih (Nat.le_of_succ_le hj) hs'] using d

theorem solves_integral (z : t 0 = 0) (o : t n = 1)
    (cont : ContinuousOn c (Icc 0 1))
    (piece : ∀ i, i < n → t i < t (i+1) ∧
      ∀ a : A, ContDiffOn ℝ 1 (fun s => c s a) (Icc (t i) (t (i+1))))
    (e : α → List (A × A)) (j : ℕ) :
    Solves n t (fun a => pullCoeff c (e a))
      (fun l => wordIntegral (pullCoeff c) (l.map e)) j := by
  have hc : PiecewiseSmooth c := ⟨cont, n, t, z, o, piece⟩
  have ht : MonotoneOn t (Iic n) :=
    monotoneOn_of_le_succ ordConnected_Iic (fun i _ _ hi => (piece i hi).1.le)
  constructor
  · intro l _
    exact (CurvePeriods.Coefficient.continuousOn_word hc _).mono Icc_subset_uIcc
  · intro; simp [wordIntegral]
  · simp [wordIntegral]
  · intro a l _ i hi s hs
    have h0 : 0 ≤ t i := z ▸ ht (Nat.zero_le _) hi.le (Nat.zero_le _)
    have h1 : t (i+1) ≤ 1 := o ▸ ht hi self_mem_Iic hi
    have hsub : Ioo (t i) (t (i+1)) ⊆ uIcc 0 1 :=
      Ioo_subset_Icc_self.trans ((Icc_subset_Icc h0 h1).trans Icc_subset_uIcc)
    have hcoeff (b : List (A × A)) :
        ContinuousOn (pullCoeff c b) (Ioo (t i) (t (i+1))) := by
      have d (f : A) := ((piece i hi).2 f).mono Ioo_subset_Icc_self
      induction b with
      | nil => exact continuousOn_const
      | cons p b ih =>
        exact ((d p.1).continuousOn.mul
          ((d p.2).deriv_of_isOpen (m := 0) isOpen_Ioo (by simp)).continuousOn).add ih
    have cf := (hcoeff (e a)).mul
      ((CurvePeriods.Coefficient.continuousOn_word hc (l.map e)).mono hsub)
    simp only [List.map_cons, wordIntegral]
    exact intervalIntegral.integral_hasDerivAt_right
      (CurvePeriods.Coefficient.intervalIntegrable_word hc _ _ (hsub hs))
      (cf.stronglyMeasurableAtFilter isOpen_Ioo _ hs) (isOpen_Ioo.continuousOn_iff.mp cf hs)

/-- Every class on a smooth affine curve is represented by a smooth
path, even after constant extension through the endpoints. -/
theorem smooth [SmoothCurve k A] {x y : Sol ι A} (γ : πpath x y) :
    ∃ p : Path x y, Path.Homotopic.Quotient.mk p = γ ∧
      (∀ a : A, ContDiff ℝ ∞ (fun t => p.extend t a)) ∧ PiecewiseSmooth p.extend := by
  let := coord
  obtain ⟨p,rfl,h,hp⟩ := IteratedComparison.assemblyStep.smooth γ
  exact ⟨p,rfl,fun _ => contDiff_iff_contDiffAt.mpr fun t =>
    ((Sol.regAt_apply _ _).comp (h t)).contDiffAt, hp⟩

/-- Flexibility of the generator set. -/
def Strict : Prop :=
  ∀ z : ℂ, z ∈ periods ↔
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra qbar A) (_ : SmoothCurve qbar A),
      GeoConn qbar A ∧
      ∃ c : ℝ → Sol (algebraMap qbar ℂ) A, PiecewiseSmooth c ∧
        (∀ a : A, ContDiff ℝ ∞ (fun t => c t a)) ∧
        (∀ a, c 0 a ∈ qbar) ∧ (∀ a, c 1 a ∈ qbar) ∧
        ∃ l, z = wordIntegral (pullCoeff c) l 1

end OAI.NumberTheory.Transcendence.Curves.Recognition

end
end

-- OAI.NumberTheory.Transcendence.Curves.Capture
section

/-!
# Capturing finite sets of curve periods in loop matrices

We simultaneously descend finitely many ordinary generators, each a word
on a cover by the general shrinking results. Descend covers and endpoint
pairs. Then for the base changes of frames, all word coefficients at
the pair are captured by loop matrices at the two points.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Drive Groups

variable {K : IntermediateField ℚ ℂ}

local instance fieldbpi306p0 : OAI.piProjectionType (@analyticCurve) := @analyticCurve

namespace PathFrame
variable [NumberField K]
variable {A α : Type} [CommRing A] [Algebra K A] [SmoothCurve K A] [Finite α] [DecidableEq α]
  (F : PathFrame K A α) [CurveTopo] [Perfect]

theorem matrixField_iff (n : ℕ) (M : IntermediateField qbar ℂ) :
    matrixField qbar (F.vertex n).P ≤ M ↔
      ∀ γ : πpath F.xc F.yc, ∀ w : List Ω[A⁄K], w.length ≤ n → regularWord γ w ∈ M := by
  rw [matrixField_le_iff, vertex_P]
  simp_rw [F.b.compGL_row_mem F.basis]
  constructor
  · intro h γ
    refine regularWord.mem_of_spanning M
      (fun a => M.algebraMap_mem (inclQbar K (F.x a)))
      (fun a => M.algebraMap_mem (inclQbar K (F.y a)))
      γ F.basis.span n (fun w hw => h ⟨w,hw⟩ γ)
  · intro h w γ
    exact h γ _ ((List.length_map ..).trans_le w.2)

/-- Descent along a base change of the pointed curve. -/
lemma word_mem_change (n : ℕ)
    {B : Type} [CommRing B] [Algebra qbar B] [SmoothCurve qbar B]
    {x y : Sol (algebraMap qbar ℂ) B} (hx : ∀ b, x b ∈ qbar) (hy : ∀ b, y b ∈ qbar)
    (f : A →+* B) (hf : IsChange (inclQbar K).toRingHom f)
    (xe : ∀ a, x (f a) = F.xc a) (ye : ∀ a, y (f a) = F.yc a)
    (γ : πpath x y) (w : List Ω[B⁄qbar]) (hw : w.length ≤ n) :
    regularWord γ w ∈ matrixField qbar (F.vertex n).P := by
  let := (inclQbar K).toRingHom.toAlgebra
  let := f.toAlgebra
  let := Algebra.compHom B (inclQbar K).toRingHom
  have : IsScalarTower K qbar B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K A B := .of_algebraMap_eq fun a => (hf.commutes a).symm
  change IsChange (algebraMap K qbar) (algebraMap A B) at hf
  have : Algebra.IsPushout K qbar A B :=
    ⟨.of_equiv hf.tensorEquiv.toLinearEquiv (fun a => by simp)⟩
  let g := IsScalarTower.toAlgHom K A B
  let c : C(Sol (algebraMap qbar ℂ) B, Sol (algebraMap K ℂ) A) := ⟨_, (hf.solHomeomorph (algebraMap qbar ℂ)).continuous⟩
  let M := matrixField qbar (F.vertex n).P
  refine regularWord.mem_of_spanning M (fun a => M.algebraMap_mem ⟨_,hx a⟩)
    (fun a => M.algebraMap_mem ⟨_,hy a⟩) γ
    (F.basis.baseChange g (HdR.isBaseChange ..)).span n ?_ w hw
  intro l hl
  have e : l.map (fun i => omegaMapTo qbar g (F.ω i)) =
      (l.map F.ω).map (omegaMapTo qbar g) := (List.map_map ..).symm
  have ex : c x = F.xc := Sol.ext xe
  have ey : c y = F.yc := Sol.ext ye
  rw [e, ← regularWord.mapTo γ g c (fun _ _ => rfl), ← regularWord.cast _ ex.symm ey.symm]
  exact (F.matrixField_iff n M).mp le_rfl _ _ ((List.length_map ..).trans_le hl)

end PathFrame

namespace LoopCapture
open IntermediateField

private lemma finite_periods {s : Set ℂ} (hs : s.Finite) (h : s ⊆ periodField) :
    ∃ t : Set ℂ, t.Finite ∧ t.Nonempty ∧ t ⊆ periods ∧ s ⊆ adjoin qbar t := by
  choose u hu he using fun x : s => exists_finset_of_mem_adjoin (h x.2)
  have := hs.fintype
  refine ⟨insert 0 (⋃ x, (u x : Set ℂ)), (Set.finite_iUnion (fun _ => Finset.finite_toSet _)).insert 0,
    ⟨0,Set.mem_insert ..⟩, Set.insert_subset (log_mem_periods (by simp)) (Set.iUnion_subset hu), ?_⟩
  intro x hx
  exact adjoin.mono qbar _ _
    ((Set.subset_iUnion (fun a => (u a : Set ℂ)) ⟨x,hx⟩).trans (Set.subset_insert ..)) (he ⟨x,hx⟩)

private def Catches (K : IntermediateField ℚ ℂ) (s : Set ℂ) :=
  ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι) (V : Vertex K ι),
    Loops V ∧ s ⊆ matrixField qbar V.P

private lemma catches_union {s t} (hs : Catches K s) (ht : Catches K t) :
    Catches K (s ∪ t) := by
  obtain ⟨ι,_,_,V,hv,hs⟩ := hs
  obtain ⟨κ,_,_,W,hw,ht⟩ := ht
  refine ⟨_,_,_,V.sum W,hv.sum hw, ?_⟩
  rw [matrixField_sum]
  exact Set.union_subset (hs.trans (SetLike.coe_subset_coe.mpr le_sup_left))
    (ht.trans (SetLike.coe_subset_coe.mpr le_sup_right))

private lemma catches_finite {s : Set ℂ} (hs : s.Finite) (hne : s.Nonempty)
    (h : ∀ x ∈ s, Catches K {x}) : Catches K s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp at hne
  | @insert x s _ _ ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · simpa using h x (Set.mem_insert ..)
    rw [← Set.singleton_union]
    exact catches_union (h x (Set.mem_insert ..)) (ih hs' (fun a ha => h a (.inr ha)))

variable [CurveTopo] [CurveConn] [FreeCover] [FreeCurve] [Perfect]

private lemma catches_cover [NumberField K]
    {L : Line qbar} (hL : 2 ≤ (L.poles (algebraMap qbar ℂ)).card)
    {B : Cover L} (hB : GeoConn qbar B)
    {x y : Sol (algebraMap qbar ℂ) B} (hx : ∀ b, x b ∈ qbar) (hy : ∀ b, y b ∈ qbar)
    {L' : Line K} {A : Cover L'} (e : Cover.Change (inclQbar K).toRingHom A B)
    (x' y' : Sol (.id K) A) (xe : ∀ a, x (e a) = x' a) (ye : ∀ a, y (e a) = y' a)
    (p : πpath x y) (w : List Ω[B⁄qbar]) :
    Catches K {regularWord p w} := by
  classical
  have := hB.connected (algebraMap qbar ℂ)
  let g : Sol (algebraMap qbar ℂ) B ≃ₜ Sol (algebraMap K ℂ) A := e.homeo rfl
  have := g.connectedSpace_iff.mp this
  have hA := (CurveConn.iff_connected _ _).mpr this
  have hL' : 2 ≤ (L'.poles (algebraMap K ℂ)).card := by rw [e.line.poles] at hL; exact hL
  obtain ⟨β,_,⟨b⟩,-⟩ := FreeCover.basis_card B (algebraMap qbar ℂ)
  have hr : 2 ≤ Module.finrank ℂ (LoopChar x) := by
    rw [b.finrank_loopChar]; exact hL.trans b.card_poles_le
  let n := w.length + 1
  obtain ⟨α,_,F,hF,hF'⟩ := PathFrame.exists_frame x' x'
  obtain ⟨δ,_,G,hG,hG'⟩ := PathFrame.exists_frame y' y'
  have v := Loops.frame hL' A hA F (hF.trans hF'.symm) n (Nat.succ_pos _)
  have t := Loops.frame hL' A hA G (hG.trans hG'.symm) n (Nat.succ_pos _)
  refine ⟨_,_,_,_, v.sum t, Set.singleton_subset_iff.mpr ?_⟩
  rw [matrixField_sum]
  subst x' y'
  refine regularWord.mem_of_loops _ hr p w ?_ ?_
  · exact fun γ l hl => (le_sup_left (a := matrixField qbar _))
      (F.word_mem_change n hx hx _ e.isChange xe (by rw [PathFrame.yc,hF']; exact xe) γ l hl)
  · exact fun γ l hl => (le_sup_right (b := matrixField qbar _))
      (G.word_mem_change n hy hy _ e.isChange ye (by rw [PathFrame.yc,hG']; exact ye) γ l hl)

theorem assemblyStep [CurveComponents] [IteratedComparison] : LoopCapture where
  capture E _ s hs h := by
    obtain ⟨t,ht,hne,htp,hst⟩ := finite_periods hs h
    have := ht.fintype
    -- Choose one representation of each.
    choose L hL B hB x y hx hy p w hw using
      fun z : t => exists_cover_of_period (htp z.property)
    choose x' hx' using fun z => exists_extend_of_mem_range (x z)
      (fun a => ⟨⟨_,hx z a⟩,rfl⟩)
    choose y' hy' using fun z => exists_extend_of_mem_range (y z)
      (fun a => ⟨⟨_,hy z a⟩,rfl⟩)
    let i : qbar := ⟨Complex.I,IsIntegral.of_pow (n := 2) (by decide)
      (Complex.I_sq.symm ▸ isIntegral_one.neg)⟩
    obtain ⟨K,_,_,hK,hi,he⟩ := Cover.spread_qbar B (fun _ => Set.finite_empty)
      (fun z => (Set.finite_singleton (x' z)).insert (y' z)) (Set.finite_singleton i) E
    obtain ⟨u,hu⟩ := hi (Set.mem_singleton i)
    have hi : (u : ℂ) = Complex.I := congrArg Subtype.val hu
    refine ⟨K, inferInstance,hK,hi ▸ u.property, ?_⟩
    suffices Catches K t by
      obtain ⟨_,_,_,V,hV,htV⟩ := this
      exact ⟨_,_,_,V,hV,fun z hz => adjoin_le_iff.mpr htV (hst hz)⟩
    refine catches_finite ht hne ?_
    intro z hz
    lift z to t using hz
    rw [hw]
    obtain ⟨L',A,e,-,ep⟩ := he z
    obtain ⟨a,ha⟩ := ep (x' z) (.inr rfl)
    obtain ⟨b,hb⟩ := ep (y' z) (.inl rfl)
    exact catches_cover (hL z) (hB z) (hx z) (hy z) e a b
      (fun d => (hx' z _).symm.trans (congrArg Subtype.val (ha d).symm))
      (fun d => (hy' z _).symm.trans (congrArg Subtype.val (hb d).symm))
      (p z) (w z)

end LoopCapture

open IntermediateField

theorem assemblyStepNFLoop [LoopCapture] [CurveTopo] [Perfect] :
    CurvePeriods.Coefficient.NFLoopField := by
  intro M h
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := NumberField.of_module_finite ℚ _
  refine LoopCapture.lower ⊥ M ?_
  intro K _ _ _ L hL A hA α _ _ F he j _
  have ex : F.xc = F.yc := by rw [PathFrame.xc, he]
  obtain ⟨β,_,ω,hω,h⟩ := h K (algebraMap K ℂ) L hL A hA F.xc
    (fun a => ⟨F.x a,rfl⟩) j
  have hx (a) : F.xc a ∈ M := M.algebraMap_mem (inclQbar K (F.x a))
  rw [F.matrixField_iff, ← ex]
  exact fun γ => regularWord.mem_of_spanning M hx hx γ hω j (h γ)

lemma Loops.ready [NumberField K] [Closure] (Q : Prop) [CoverReady Q]
    {ι : Type} [DecidableEq ι] [Fintype ι] {V : Vertex K ι}
    (h : Loops V) (hk : Dense (K : Set ℂ)) : V.Ready Q := by
  induction h with
  | frame _ A _ F _ j _ => exact CoverReady.ready hk A F j
  | sum _ _ ih jh => exact ih.sum jh

lemma Loops.continuous [NumberField K] [ProGalois]
    {ι : Type} [DecidableEq ι] [Fintype ι] {V : Vertex K ι}
    (h : Loops V) : Continuous V.gal := by
  induction h with
  | frame => exact PathFrame.continuous_gal ..
  | sum _ _ ih jh => exact Vertex.continuous_gal_sum ih jh

theorem assemblyStepCurveDrive [LoopCapture] [Closure] [CoverReadyQuant] [ProGalois] :
    MixedTate.CurveDriveSpec := by
  intro α _ x hx
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := NumberField.of_module_finite ℚ _
  obtain ⟨K,_,_,hi,_,_,_,V,hv,h⟩ :=
    LoopCapture.capture ⊥ (Set.finite_range x) (Set.range_subset_iff.mpr hx)
  exact ⟨K, inferInstance, _, _, _, V, hv.ready True (dense_of_I_mem hi),
    hv.continuous, Set.range_subset_iff.mp h⟩

end OAI.NumberTheory.Transcendence.Curves

/-! ## Flexibility of generators (separated from Recognition) -/

namespace OAI.NumberTheory.Transcendence.Curves.Recognition

theorem Strict.assemblyStep [CurveTopo] [CurveConn] [CurveComponents]
    [IteratedComparison] : Strict := by
  intro z
  constructor
  · intro hz
    obtain ⟨_, -, B,hB,x,y,hx,hy,γ,w,rfl⟩ := exists_cover_of_period hz
    obtain ⟨p,rfl,h,hp⟩ := smooth γ
    obtain ⟨l,rfl⟩ : ∃ l, List.map (omegaExpr qbar) l = w := by
      clear hz
      induction w with
      | nil => exact ⟨[],rfl⟩
      | cons a w ih =>
        obtain ⟨a,rfl⟩ := exists_omegaExpr a
        obtain ⟨w,rfl⟩ := ih
        exact ⟨a::w,rfl⟩
    exact ⟨B, inferInstance, inferInstance, inferInstance, hB, p.extend, hp, h,
      by simpa using hx, by simpa using hy, l,
      IteratedComparison.word p hp (by simp) l⟩
  · rintro ⟨A,_,_,_, -, c,hc,-,h⟩
    exact ⟨A,_,_,inferInstance,c,hc,h⟩

end OAI.NumberTheory.Transcendence.Curves.Recognition

end
end
end
