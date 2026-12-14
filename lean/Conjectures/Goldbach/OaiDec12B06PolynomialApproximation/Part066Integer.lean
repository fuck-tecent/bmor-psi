import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part047Crossing
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part040Analytic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part069Connectivity
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part001IntegerHeight
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part044Results
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part054Integral
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Defs
section

/-!
# Projective subspace property

We let the coefficient matrix at place v have entries in a subfield of
`closureAt v.base`, i.e., ℂ at infinity, `PadicAlgCl` at a finite place.
At a finite place this models an algebraic closure of Kᵥ, since Kᵥ is
finite over ℚ_p and embeds isometrically into `PadicAlgCl`
(`OAI.NumberTheory.Transcendence.Arith.Place.Padic`). Heights are in natural log units;
the `h` in the paper equals `projHt` divided by log 2.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith

variable {K : Type} [Field K] [NumberField K]
variable {d : Type} [Fintype d]

/-- Normalized product, `m v x i` denoting the absolute value
of the i-th linear form at v evaluated on x. -/
def normalizedProduct {S : Marks K} (m : S → (d → K) → d → ℝ) (x : d → K) : ℝ :=
  ∏ v : S, ∏ i, (m v x i / supNormAt v.val x) ^ v.val.weight

def ProductConclusion (S : Marks K) (m : S → (d → K) → d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ U : Finset (Submodule K (d → K)), (∀ W ∈ U, W ≠ ⊤) ∧
    ∀ x : d → K, x ≠ 0 →
      normalizedProduct m x < Real.exp (-(Fintype.card d + ε) * projHt x) →
      ∃ W ∈ U, x ∈ W

/-- Coefficient fields: given E at infinity and all algebraic coefficients
at finite places. -/
def coeffFieldAt (E : IntermediateField ℚ ℂ) (b : Option Nat.Primes) :
    IntermediateField ℚ (closureAt b) :=
  Option.rec (motive := fun b => IntermediateField ℚ (closureAt b))
    E (fun _ => algebraicClosure ℚ _) b

def ProjectiveAt (S : Marks K) (E : IntermediateField ℚ ℂ) : Prop :=
  ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
  ∀ σ : ∀ v : S, K →+* closureAt v.val.base, (∀ v x, ‖σ v x‖ = v.val.abv x) →
  ∀ L : ∀ v : S, Matrix d d (closureAt v.val.base),
    (∀ v : S, LinearIndependent (closureAt v.val.base) (L v).row) →
    (∀ v i j, L v i j ∈ coeffFieldAt E v.val.base) →
    ProductConclusion S (fun v x i => ‖(L v).mulVec (fun j => σ v (x j)) i‖)

/-- The property over all number fields. -/
def GeneralProjective (E : IntermediateField ℚ ℂ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Marks K), ProjectiveAt S E

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
section

/-!
# Subspace theorem for curve periods: statements

Integer version: thm:subspace.
Projective version: thm:projective.
See `CurvePeriods.Projective.Defs` for conventions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

def PeriodComplex : IntermediateField ℚ ℂ :=
  Curves.periodField.restrictScalars ℚ

def PeriodReal : IntermediateField ℚ ℝ :=
  PeriodComplex.comap (algebraMap ℝ ℂ).toRatAlgHom

theorem mem_periodComplex {x : ℂ} : x ∈ PeriodComplex ↔ x ∈ Curves.periodField := Iff.rfl
theorem mem_periodReal {x : ℝ} : x ∈ PeriodReal ↔ (x : ℂ) ∈ Curves.periodField := Iff.rfl

/-- Subspace theorem (projective). -/
def ProjectiveTheorem : Prop :=
  GeneralProjective PeriodComplex

local instance fieldbpi10p0 : OAI.piProjectionType (@Arith.primes_fact) := @Arith.primes_fact

/-- Subspace theorem (integer). -/
def IntegerTheorem : Prop :=
  ∀ S : Finset Nat.Primes, IntegerProduct S PeriodComplex
    (P := fun p => PadicAlgCl p.val.val) (fun _ => algebraicClosure ℚ _)

/-- Integer specialization to ℝ at infinity and ℚ_p at p. -/
def RPInteger : Prop :=
  ∀ S : Finset Nat.Primes, IntegerProduct S PeriodReal
    (P := fun p => ℚ_[p.val.val]) (fun _ => algebraicClosure ℚ _)

def IQReal : Prop :=
  IntegerProduct ∅ PeriodReal (P := fun p => ℚ_[p.val.val]) (fun _ => ⊥)

def IQComplex : Prop :=
  IntegerProduct ∅ PeriodComplex (P := fun p => ℚ_[p.val.val]) (fun _ => ⊥)

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Spec
section

/-!
# Sharp approximation for periods: statements

For the conditional counting theorem (including targets at finite
places) see also `Count.IntegerCount` in `Approx.Plan`.
For concrete examples not mentioning the period field, see also
`Approx.Defs`.
-/

section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Approx

def PeriodRank : Prop := RankLaw PeriodReal

def PeriodLists : Prop := ListLaw PeriodReal

def PeriodRealLaw : Prop := RealLaw PeriodReal

def PeriodMV : Prop := MVLaw PeriodReal

def PeriodComplexLaw : Prop := ComplexLaw PeriodComplex

def PeriodForm : Prop := FormLaw PeriodComplex

def PeriodExtension : Prop := ExtensionLaw PeriodComplex

def PeriodComplexMV : Prop := ComplexMVLaw PeriodComplex

end Approx

namespace Count

def PeriodCount : Prop := Law ∅ PeriodReal (fun _ ↦ ⊥)

def PeriodNearest : Prop := NearestLaw PeriodReal

def PeriodCubic : Prop :=
  ∃ y : ℝ, (y : ℂ) = riemannZeta 3 ∧ Cubic.Conclusion Real.pi y

end Count

/-! ## Auxiliary inputs -/

namespace Approx

open scoped ComplexConjugate

def ConjStable : Prop := ∀ z ∈ PeriodComplex, conj z ∈ PeriodComplex

def PiTranscendental : Prop := Transcendental ℚ Real.pi

def PiPeriod : Prop := Real.pi ∈ PeriodReal

def CubicPair : Prop :=
  ∃ y : ℝ, (y : ℂ) = riemannZeta 3 ∧ y ∈ PeriodReal ∧
    AlgebraicIndependent ℚ ![Real.pi, y]

end Approx

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end

-- OAI.NumberTheory.Transcendence.Curves.PeriodBasic
section

/-!
# Basic periods

We can feed the raw period definition data with coefficients over any
field embedded in the algebraic numbers. Complex conjugation preserves
the field; the multiplicative group gives all branches of logarithms.
-/

section
noncomputable section

open TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

lemma wordIntegral_map {α β : Type*} {f : α → β} {w : α → ℝ → ℂ} {w' : β → ℝ → ℂ}
    (h : ∀ a, w' (f a) = w a) (l : List α) :
    wordIntegral w' (l.map f) = wordIntegral w l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext t
    simp only [List.map_cons, wordIntegral, h, ih]

section BaseChange
variable {K : Type} [Field K] [Algebra k K] {ι : K →+* ℂ}

lemma PiecewiseSmooth.extendTensor {c : ℝ → Sol (ι.comp (algebraMap k K)) A}
    (h : PiecewiseSmooth c) : PiecewiseSmooth (fun s => (c s).extendTensor) := by
  obtain ⟨hc,n,t,h₀,h₁,h⟩ := h
  refine ⟨Sol.tensorHomeomorph.symm.continuous.comp_continuousOn hc, n,t,h₀,h₁,
    fun i hi => ⟨(h i hi).1, fun x => ?_⟩⟩
  induction x with
  | tmul a b =>
    simp only [Sol.extendTensor_tmul]
    exact contDiffOn_const.mul ((h i hi).2 b)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy

end BaseChange

lemma periods_subset : periods ⊆ periodField :=
  IntermediateField.subset_adjoin _ _

lemma wordIntegral_mem_periods [SmoothCurve k A] {ι : k →+* ℂ}
    {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c)
    (h₀ : ∀ f, c 0 f ∈ qbar) (h₁ : ∀ f, c 1 f ∈ qbar) (l : List (List (A × A))) :
    wordIntegral (pullCoeff c) l 1 ∈ periods := by
  have hι (x : k) : ι x ∈ qbar := by
    rw [← (c 0).commutes]
    exact h₀ _
  let := (ι.codRestrict qbar hι).toAlgebra
  change ℝ → Sol ((algebraMap qbar ℂ).comp (algebraMap k qbar)) A at c
  let c' (s) : Sol (algebraMap qbar ℂ) (qbar ⊗[k] A) := (c s).extendTensor
  have hmem (s) (hs : ∀ f, c s f ∈ qbar) (x) : c' s x ∈ qbar := by
    induction x with
    | tmul a b =>
      dsimp [c']
      rw [Sol.extendTensor_tmul]
      exact mul_mem a.property (hs b)
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  let f (a : A × A) := ((1 : qbar) ⊗ₜ[k] a.1, (1 : qbar) ⊗ₜ[k] a.2)
  refine ⟨_, inferInstance, inferInstance, inferInstance, c', ?_, hmem 0 h₀, hmem 1 h₁,
    l.map (List.map f), ?_⟩
  · exact PiecewiseSmooth.extendTensor (c := c) hc
  · rw [wordIntegral_map (w := pullCoeff c)]
    · rfl
    intro e
    funext s
    simp [pullCoeff, f, c', Function.comp_def]

lemma qbar_subset_periodField : ↑qbar ⊆ (periodField : Set ℂ) := fun z hz =>
  periodField.algebraMap_mem ⟨z,hz⟩

open scoped ComplexConjugate

lemma PiecewiseSmooth.conjugate {ι : k →+* ℂ} {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c) :
    PiecewiseSmooth (fun s => (c s).map conj) := by
  obtain ⟨hc,n,t,h₀,h₁,h⟩ := hc
  refine ⟨?_, n,t,h₀,h₁,
    fun i hi => ⟨(h i hi).1, fun a => Complex.conjCLE.contDiff.comp_contDiffOn ((h i hi).2 a)⟩⟩
  exact Continuous.comp_continuousOn
    ((Sol.continuous_iff (fun p => p.map conj)).mpr fun a =>
      Complex.continuous_conj.comp (Sol.continuous_apply a)) hc

private lemma deriv_conj' (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun s => conj (f s)) x = conj (deriv f x) :=
  DFunLike.congr_fun (Complex.conjCLE.comp_fderiv (f := f) (x := x)) (1 : ℝ)

lemma wordIntegral_conjugate {ι : k →+* ℂ} (c : ℝ → Sol ι A) (l : List (List (A×A))) (s : ℝ) :
    wordIntegral (pullCoeff (fun t => (c t).map conj)) l s =
      conj (wordIntegral (pullCoeff c) l s) := by
  induction l generalizing s with
  | nil => simp [wordIntegral]
  | cons a l ih =>
    have hp (t) : pullCoeff (fun u => (c u).map conj) a t = conj (pullCoeff c a t) := by
      simp [pullCoeff, deriv_conj', map_list_sum, Function.comp_def]
    simp only [wordIntegral, hp, ih, ← map_mul, intervalIntegral, integral_conj, map_sub]

private lemma conj_mem {z : ℂ} (hz : z ∈ qbar) : conj z ∈ qbar :=
  mem_algebraicClosure_iff.mpr <|
    IsAlgebraic.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)
      (mem_algebraicClosure_iff.mp hz)

lemma conjugate_mem_periods {z : ℂ} (hz : z ∈ periods) : conj z ∈ periods := by
  obtain ⟨A,_,_,_,c,hc,h₀,h₁,l,rfl⟩ := hz
  rw [← wordIntegral_conjugate]
  exact wordIntegral_mem_periods hc.conjugate (fun a => conj_mem (h₀ a))
    (fun a => conj_mem (h₁ a)) l

lemma conj_mem_periodField {z : ℂ} (hz : z ∈ periodField) : conj z ∈ periodField := by
  induction hz using IntermediateField.adjoin_induction with
  | mem _ hz => exact periods_subset (conjugate_mem_periods hz)
  | algebraMap x => exact qbar_subset_periodField (conj_mem x.property)
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | inv _ _ ih => rw [map_inv₀]; exact inv_mem ih
  | mul _ _ _ _ ih jh => rw [map_mul]; exact mul_mem ih jh

lemma PiecewiseSmooth.of_contDiff {ι : k →+* ℂ} {c : ℝ → Sol ι A}
    (hc : ∀ f, ContDiff ℝ 1 (fun s => c s f)) : PiecewiseSmooth c :=
  ⟨((Sol.continuous_iff c).mpr fun _ => (hc _).continuous).continuousOn,
   1,(fun n => n), Nat.cast_zero, Nat.cast_one,
   fun _ _ => ⟨Nat.cast_lt.mpr (Nat.lt_succ_self _), fun f => (hc f).contDiffOn⟩⟩

open Polynomial in
/-- Every logarithm of a nonzero algebraic number is already one of the
generating periods. -/
lemma log_mem_periods {z : ℂ} (hz : Complex.exp z ∈ qbar) : z ∈ periods := by
  let E (t : ℝ) := Complex.exp (↑t * z)
  let L : Line qbar := ⟨X,X_ne_zero⟩
  let ι := algebraMap qbar ℂ
  let c (t : ℝ) := L.eval ι (E t) (by
    change IsUnit (eval₂ ι (E t) X)
    rw [eval₂_X]; exact (Complex.exp_ne_zero _).isUnit)
  have ct (t) : c t L.t = E t := L.eval_t ..
  have hform (a : L.R) : ∃ (n : ℕ) (p : Polynomial qbar),
      ∀ t, c t a = p.eval₂ ι (E t) * ((E t)⁻¹) ^ n := by
    have : IsLocalization.Away L.d L.R :=
      (show ∀ M : Line qbar, IsLocalization.Away M.d M.R from fun _ => inferInstance) L
    obtain ⟨n,p,h⟩ := IsLocalization.Away.surj L.d a
    change a * L.t ^ n = _ at h
    refine ⟨n,p,fun t => ?_⟩
    rw [← ct t, ← L.sol_poly, ← h, map_mul, map_pow, ct,
      inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), mul_one]
  have hc : PiecewiseSmooth c := by
    refine .of_contDiff fun a => ?_
    obtain ⟨n,p,h⟩ := hform a
    simp only [h]
    have hE : ContDiff ℝ 1 E :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    refine ContDiff.mul ?_ ?_
    · clear h
      induction p using Polynomial.induction_on' with
      | add _ _ ih jh => simp only [eval₂_add]; exact ih.add jh
      | monomial n _ => simp only [eval₂_monomial]; exact contDiff_const.mul (hE.pow n)
    · simp only [E, ← Complex.exp_neg]
      exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).neg.cexp).pow n
  have he (t) (ht : E t ∈ qbar) (a) : c t a ∈ qbar := by
    obtain ⟨n,p,h⟩ := hform a
    rw [h]
    refine mul_mem ?_ (pow_mem (inv_mem ht) n)
    clear h
    induction p using Polynomial.induction_on' with
    | add _ _ ih jh => rw [eval₂_add]; exact add_mem ih jh
    | monomial n b => rw [eval₂_monomial]; exact mul_mem b.property (pow_mem ht n)
  have ht : IsUnit L.t := L.d_unit
  let a : L.R := ↑(ht.unit⁻¹)
  have a_mul : a * L.t = 1 := ht.unit.inv_mul
  have hp (s : ℝ) : pullCoeff c [(a,L.t)] s = z := by
    have hd : HasDerivAt E (E s * z) s := by
      have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := by
        simpa using! (Complex.ofRealCLM.hasDerivAt (x := s))
      simpa using (h.mul_const z).cexp
    simp only [pullCoeff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ct]
    rw [hd.deriv, ← mul_assoc, ← ct, ← map_mul, a_mul, map_one, one_mul]
  refine ⟨_,inferInstance,inferInstance,inferInstance,c,hc,
    he 0 (by simp [E]), he 1 (by simpa [E]), [[(a,L.t)]], ?_⟩
  simp [wordIntegral,hp]

lemma log_mem_periodField {z : ℂ} (hz : Complex.exp z ∈ qbar) : z ∈ periodField :=
  periods_subset (log_mem_periods hz)

lemma pi_mem_periodField : (Real.pi : ℂ) ∈ periodField := by
  have hi : Complex.I ∈ qbar :=
    mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic
  rw [← mul_div_cancel_right₀ (Real.pi : ℂ) Complex.I_ne_zero]
  refine div_mem (log_mem_periodField ?_) (qbar_subset_periodField hi)
  rw [Complex.exp_pi_mul_I]
  exact neg_mem (one_mem _)

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Combine
section

/-!
# Sharp approximation for periods: assembly

Apply the generic results to the period fields using the sharp
subspace theorem. Also work out the examples of π, iπ and π+i.
-/

section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Approx

theorem PeriodRank.assemblyStep (rank : RankCore) (iq : IQReal) : PeriodRank :=
  rank _ iq

theorem PeriodLists.assemblyStep (lists : ListsCore) (rank : PeriodRank) : PeriodLists :=
  lists _ rank

theorem PeriodRealLaw.assemblyStep (real : RealCore) (lists : PeriodLists) : PeriodRealLaw :=
  real _ lists

theorem PeriodMV.assemblyStep (mv : MVCore) (lists : PeriodLists) : PeriodMV :=
  mv _ lists

theorem PeriodForm.assemblyStep (form : FormCore) (iq : IQComplex) : PeriodForm :=
  form _ iq

theorem PeriodExtension.assemblyStep (ext : ExtensionCore) (form : PeriodForm) :
    PeriodExtension :=
  ext _ form

theorem PeriodComplexMV.assemblyStep (mv : ComplexMVCore) (ext : PeriodExtension) :
    PeriodComplexMV :=
  mv _ ext

private theorem complex_mem {z : ℂ} (h : IsAlgebraic ℚ z) : z ∈ PeriodComplex :=
  Curves.qbar_subset_periodField <| mem_algebraicClosure_iff.mpr h

private theorem I_alg : IsAlgebraic ℚ Complex.I :=
  (Complex.isIntegral_I ℚ).isAlgebraic

private theorem coe_alg {x : ℝ} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x : ℂ) :=
  h.algHom (algebraMap ℝ ℂ).toRatAlgHom

theorem RealAlgebraicLaw.assemblyStep (alg : RealAlgebraicCore) (lists : PeriodLists) :
    RealAlgebraicLaw :=
  alg _ lists fun _ h ↦ complex_mem (coe_alg h)

theorem ConjStable.assemblyStep : ConjStable :=
  fun _ ↦ Curves.conj_mem_periodField

theorem PeriodComplexLaw.assemblyStep (compl : ComplexCore) (rank : PeriodRank)
    (iq : IQReal) (conj : ConjStable) : PeriodComplexLaw := by
  apply compl PeriodReal PeriodComplex iq rank
  intro z hz
  change (z.re : ℂ) ∈ PeriodComplex ∧ (z.im : ℂ) ∈ PeriodComplex
  rw [Complex.re_eq_add_conj, Complex.im_eq_sub_conj]
  have hm : (2 : ℂ) ∈ PeriodComplex := by simp
  exact ⟨div_mem (add_mem hz (conj z hz)) hm, div_mem (sub_mem hz (conj z hz))
    (mul_mem hm (complex_mem I_alg))⟩

theorem PiPeriod.assemblyStep : PiPeriod := Curves.pi_mem_periodField

theorem PiHeadline.assemblyStep (real : PeriodRealLaw) (mem : PiPeriod)
    (ht : PiTranscendental) : PiHeadline :=
  RealLaw.headline real Real.pi mem ht

private theorem rat_alg (q : ℚ) : IsAlgebraic ℚ (q : ℝ) :=
  isAlgebraic_algebraMap q

private theorem pi_no_relation (lines : LinesCircles) (ht : Transcendental ℚ Real.pi) :
    ¬ relation (Real.pi + Complex.I) := by
  rw [lines _ (by simp)]
  rintro (⟨a,ha⟩|⟨a,b,_,heq⟩)
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero] at ha
    exact ht (ha.symm ▸ rat_alg a)
  · have h : Transcendental ℚ (Real.pi - a) := fun hh ↦ ht <| by
      simpa using hh.add (rat_alg a)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at heq
    simp at heq
    apply h.pow (n := 2) (by decide)
    rw [sq, eq_sub_of_add_eq heq]
    simpa using rat_alg (b - 1)

private theorem even_floor (z : ℂ) (h : relation z) (d : ℕ) :
    complexExponent z d = ((d/2 : ℕ) : ℝ) := by
  unfold complexExponent
  split
  · next he =>
      rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
      exact_mod_cast (show d = d/2*2 by have := Nat.even_iff.mp he.1; omega)
  · next he =>
      have hm : ¬Even d := fun e ↦ he ⟨e,h⟩
      rw [Nat.even_iff] at hm
      rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0), sub_eq_iff_eq_add]
      exact_mod_cast (show d = d/2*2+1 by omega)

theorem ComplexExamples.assemblyStep (law : PeriodComplexLaw) (mem : PiPeriod)
    (ht : PiTranscendental) (lines : LinesCircles) : ComplexExamples := by
  have ht' : Transcendental ℚ (Real.pi : ℂ) :=
    fun h ↦ ht ((isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp h)
  have mp : (Real.pi : ℂ) ∈ PeriodComplex := mem
  have mi := complex_mem I_alg
  constructor
  · intro d hd
    have hr : relation (Complex.I * Real.pi) := ⟨0,1,0, by simp, by simp⟩
    rw [← even_floor _ hr]
    apply law _ (mul_mem mi mp) (by simp) _ d hd
    exact fun h ↦ ht' (by simpa [← mul_assoc] using I_alg.neg.mul h)
  · intro d hd
    have he : complexExponent (Real.pi + Complex.I) d = ((d:ℝ) - 1)/2 :=
      ite_eq_right (fun h ↦ pi_no_relation lines ht h.2)
    rw [← he]
    apply law _ (add_mem mp mi) (by simp) _ d hd
    exact fun h ↦ ht' (by simpa using h.sub I_alg)

end Approx

namespace Count

open Approx

theorem general_of_independent (inputs : LocalInputs) {S : Finset Nat.Primes}
    {T : TransportSystem S} {F : Family} (h : T.Independent F) : T.General F :=
  ⟨h.size, inputs.spark _ _ h.arch, fun p ↦ inputs.spark _ _ (h.finite p),
    fun p ↦ inputs.witness F _ (h.size.finite p) (h.finite p) (h.valOK p)⟩

theorem IntegerCount.assemblyStep (core : IntegerCountCore) (inputs : LocalInputs) :
    IntegerCount :=
  fun S E Ep iq ↦ ⟨fun F T hf h ↦ core S E Ep iq F T hf (general_of_independent inputs h),
    core S E Ep iq⟩

theorem PeriodCount.assemblyStep (count : IntegerCount) (iq : IQReal) :
    PeriodCount :=
  count ∅ _ _ iq

theorem PeriodNearest.assemblyStep (core : NearestCore) (count : PeriodCount) :
    PeriodNearest :=
  core _ count

theorem PeriodCubic.assemblyStep (core : CubicCore) (count : PeriodCount)
    (mem : PiPeriod) (pair : CubicPair) : PeriodCubic := by
  obtain ⟨y,hz,hy,hi⟩ := pair
  exact ⟨y, hz, core _ count _ y mem hy hi⟩

end Count

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Integer
section

/-!
# Integer and projective formulations over ℚ

As in paper 6 §fields. We first work with the absolute values of local form
evaluations; normalization only involves these real numbers. Then we bridge
the chosen conventions for marking places.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Real qMarks
open scoped Classical

variable {d : Type} [Fintype d]

def IntegerConclusion (m : (d → ℤ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ U : Finset (Submodule ℚ (d → ℚ)), (∀ W ∈ U, W ≠ ⊤) ∧
    ∀ x : d → ℤ, x ≠ 0 → m x ≤ ‖x‖ ^ (-ε) →
      ∃ W ∈ U, (fun i => (x i : ℚ)) ∈ W

variable {S : Marks ℚ} {m : S → (d → ℚ) → d → ℝ}

lemma normalizedProduct_eq (x : d → ℚ) :
    normalizedProduct m x =
    (∏ v, ∏ i, m v x i) / (∏ v : S, supNormAt v.val x) ^ Fintype.card d := by
  simp [normalizedProduct, Finset.prod_div_distrib, Finset.prod_pow]

def raw (m : S → (d → ℚ) → d → ℝ) (x : d → ℤ) : ℝ :=
  ∏ v, ∏ i, m v (fun j => (x j : ℚ)) i

lemma IntegerConclusion.of_projective (hd : 2 ≤ Fintype.card d) (h : ProductConclusion S m) :
    IntegerConclusion (raw m) := by
  intro ε hε
  obtain ⟨U,hU,cov⟩ := h (ε/2) (by positivity)
  have hf := (isCompact_closedBall (0 : d → ℤ) 1).finite_of_discrete
  let line (x : d → ℤ) := Submodule.span ℚ {fun i => (x i : ℚ)}
  refine ⟨U ∪ hf.toFinset.image line, ?_, ?_⟩
  · intro W hW
    obtain hW|hW := Finset.mem_union.mp hW
    · exact hU W hW
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hW
    intro he
    have hh := finrank_span_le_card (R := ℚ) {fun i => (x i : ℚ)}
    rw [show Submodule.span ℚ _ = ⊤ from he] at hh
    simp at hh
    omega
  intro x hx hi
  rcases le_or_gt ‖x‖ 1 with hsmall|hlarge
  · refine ⟨line x, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_),
      Submodule.subset_span rfl⟩
    simpa using hsmall
  have ha := exp_projHt_le_prod S hx
  have hb := ha.trans (prod_supNormAt_le_norm S x)
  refine (cov _ (castVec_ne_zero hx) ?_).imp
    (fun W hh => ⟨Finset.mem_union_left _ hh.1, hh.2⟩)
  rw [normalizedProduct_eq, div_lt_iff₀ (pow_pos ((exp_pos _).trans_le ha) _)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le ha _) (exp_pos _).le)
  have hh : ‖x‖ ^ (-ε) < ‖x‖ ^ (-(ε/2)) :=
    rpow_lt_rpow_of_exponent_lt hlarge (by linarith)
  refine ((hi.trans_lt hh).trans_le
    (rpow_le_rpow_of_nonpos (exp_pos _) hb (by linarith))).trans_eq ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_mul]
  congr 1
  ring

lemma ProductConclusion.of_integer
    (hscale : ∀ v (a : ℚ) x i, m v (a • x) i = v.val.abv a * m v x i)
    (h : IntegerConclusion (raw m)) : ProductConclusion S m := by
  intro ε hε
  obtain ⟨U,hU,cov⟩ := h ε hε
  refine ⟨U,hU,?_⟩
  intro x hx hi
  obtain ⟨a,y,rfl,hg⟩ := exists_primitive_repr hx
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simp [← Pi.zero_def])
  refine (cov y hy ?_).imp (fun W hh => ⟨hh.1, W.smul_mem _ hh.2⟩)
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have he (z : d → ℚ) : normalizedProduct m (a • z) = normalizedProduct m z := by
    unfold normalizedProduct
    exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun _ _ => by
      rw [hscale, supNormAt_smul, mul_div_mul_left _ _ (v.val.abv.pos ha).ne']
  rw [he, normalizedProduct_eq, S.prod (fun v => supNormAt v.val _),
    projHt_smul ha, projHt_gcd hg] at hi
  simp only [Fintype.prod_unique, supNormAt_finite_gcd _ hg, Finset.prod_const_one,
    supNormAt_inf_intCast, mul_one] at hi
  rw [div_lt_iff₀ (pow_pos hnorm _)] at hi
  apply hi.le.trans
  rw [rpow_def_of_pos hnorm, ← exp_log hnorm, ← exp_nat_mul, ← exp_add]
  exact le_of_eq (by simp; ring_nf)

section Rows
variable {F G : Type} [NormedField F] [NormedField G]

def QR (E : Set F) (val : (d → ℚ) → d → ℝ) : Prop :=
  ∃ M : Matrix d d F, LinearIndependent F M.row ∧ (∀ i j, M i j ∈ E) ∧
    val = (fun x i => ‖M.mulVec (fun j => (x j : F)) i‖)

variable {E : Set F} {D : Set G} {val : (d → ℚ) → d → ℝ}

lemma QR.map (f : F →+* G) (hf : ∀ x, ‖f x‖ = ‖x‖) (hD : Set.MapsTo f E D)
    (h : QR E val) : QR D val := by
  obtain ⟨M,hli,hm,rfl⟩ := h
  refine ⟨M.map f, ?_, fun i j => hD (hm i j), ?_⟩
  · rw [Matrix.linearIndependent_rows_iff_isUnit] at hli ⊢
    exact hli.map f.mapMatrix
  · funext x i
    rw [← hf, f.map_mulVec]
    simp [Function.comp_def]

lemma QR.iff_equiv (e : F ≃+* G) (hf : ∀ x, ‖e x‖ = ‖x‖) (hD : ∀ x, x ∈ E ↔ e x ∈ D) :
    QR E val ↔ QR D val :=
  ⟨QR.map e.toRingHom hf (fun x => (hD x).mp),
   QR.map e.symm.toRingHom (by
      intro y
      change ‖e.symm y‖ = _
      rw [← hf, RingEquiv.apply_symm_apply])
     (fun y hy => (hD (e.symm y)).mpr (by simpa))⟩

lemma QR.scale [CharZero F] (h : QR E val) (a : ℚ) (x : d → ℚ) (i : d) :
    val (a • x) i = ‖(a : F)‖ * val x i := by
  obtain ⟨M,_,_,rfl⟩ := h
  dsimp only
  rw [show (fun j => ((a • x) j : F)) = (a : F) • (fun j => (x j : F)) by ext; simp,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul]

end Rows

local instance (priority := 2000) fieldbpi131p0 : OAI.piProjectionType (@Place.instAlgebraCompletion) := @Place.instAlgebraCompletion

lemma joint_iff (C : LocalCoeff S) :
    JointSubspace S C ↔ ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
      ∀ m : S → (d → ℚ) → d → ℝ,
        (∀ v, QR (C v : Set v.val.Completion) (m v)) → IntegerConclusion (raw m) := by
  constructor
  · intro h d _ hd m hm
    choose M hli hM he using hm
    apply IntegerConclusion.of_projective hd
    rw [funext he]
    exact h d hd M hli hM
  · intro h d _ hd M hli hM
    let m v (x : d → ℚ) i := ‖(M v).mulVec (fun j => (x j : v.val.Completion)) i‖
    have hm v : QR (C v : Set v.val.Completion) (m v) := ⟨M v,hli v,hM v,rfl⟩
    change ProductConclusion S m
    refine ProductConclusion.of_integer ?_ (h d hd m hm)
    intro v a x i
    rw [(hm v).scale]
    exact congrArg (· * _) (v.val.norm_algebraMap a)

variable {s : Finset Nat.Primes}
local instance fieldbpi131p1 : OAI.piProjectionType (@Arith.primes_fact) := @Arith.primes_fact

section
variable {F : Type} [NormedField F] [CharZero F] {P : s → Type}
  [∀ p, NormedField (P p)] [∀ p, CharZero (P p)]

omit [CharZero F] [∀ p, CharZero (P p)] in
lemma raw_eq (a : Matrix d d F) (b : ∀ p, Matrix d d (P p))
    (m : qMarks s → (d → ℚ) → d → ℝ)
    (ha : m (arch s) = fun x i => ‖a.mulVec (fun j => (x j : F)) i‖)
    (hb : ∀ p, m (fin p) = fun x i => ‖(b p).mulVec (fun j => (x j : P p)) i‖) :
    raw m = fun x =>
      (∏ i, ‖a.mulVec (fun j => x j) i‖) *
      (∏ p, ∏ i, ‖(b p).mulVec (fun j => x j) i‖) := by
  funext x
  rw [raw, qMarks.prod]
  simp [ha, hb]

lemma integer_iff (E : IntermediateField ℚ F) (D : ∀ p, IntermediateField ℚ (P p)) :
    IntegerProduct s E D ↔ ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
      ∀ m : qMarks s → (d → ℚ) → d → ℝ,
        QR (E : Set F) (m (arch s)) → (∀ p, QR (D p : Set (P p)) (m (fin p))) →
        IntegerConclusion (raw m) := by
  constructor
  · rintro h d _ hd m ⟨a,hli,ha,ea⟩ hp
    choose b hli' hb eb using hp
    rw [raw_eq a b m ea eb]
    exact h d hd a b hli hli' ha hb
  · intro h d _ hd a b hli hli' ha hb
    let m : qMarks s → (d → ℚ) → d → ℝ :=
      qMarks.elim (fun x i => ‖a.mulVec (fun j => (x j : F)) i‖)
        (fun p x i => ‖(b p).mulVec (fun j => (x j : P p)) i‖)
    have hm := h d hd m ⟨a,hli,ha, by simp [m]⟩
      (fun p => ⟨b p,hli' p,hb p, by simp [m]⟩)
    rw [raw_eq a b m (by simp [m]) (fun _ => by simp [m])] at hm
    exact hm

end

lemma coeff_qr (E : IntermediateField ℚ ℝ) (D : ∀ p : s, IntermediateField ℚ ℚ_[p.val.val])
    (m : qMarks s → (d → ℚ) → d → ℝ) :
    (∀ v, QR (coeff E D v : Set v.val.Completion) (m v)) ↔
      QR (E : Set ℝ) (m (arch s)) ∧ (∀ p, QR (D p : Set ℚ_[p.val.val]) (m (fin p))) := by
  have a : QR (coeff E D (arch s) : Set _) (m (arch s)) ↔ QR (E : Set ℝ) (m (arch s)) :=
    QR.iff_equiv (archEquiv s).toRingEquiv (fun _ => norm_archEquiv _)
      (by rw [coeff_arch]; exact fun _ => Iff.rfl)
  have b p : QR (coeff E D (fin p) : Set _) (m (fin p)) ↔ QR (D p : Set _) (m (fin p)) :=
    QR.iff_equiv (finEquiv p).toRingEquiv (fun _ => norm_finEquiv _ _)
      (by rw [coeff_fin]; exact fun _ => Iff.rfl)
  exact ⟨fun h => ⟨a.mp (h _), fun p => (b p).mp (h _)⟩,
    fun h => qMarks.elim (a.mpr h.1) (fun p => (b p).mpr (h.2 p))⟩

theorem IntegerEquivalence.assemblyStep : IntegerEquivalence := by
  intro s E D
  rw [integer_iff, joint_iff]
  simp only [coeff_qr, and_imp]

lemma integer_of_projective (E : IntermediateField ℚ ℂ)
    (h : ProjectiveAt (qMarks s) E) :
    IntegerProduct s E (P := fun p => PadicAlgCl p.val.val)
      (fun _ => algebraicClosure ℚ _) := by
  rw [integer_iff]
  intro d _ hd m ha hb
  apply IntegerConclusion.of_projective hd
  have hm : ∀ v : qMarks s,
      QR (coeffFieldAt E v.val.base : Set (closureAt v.val.base)) (m v) := by
    refine qMarks.elim ha ?_
    intro p
    rw [fin_val, Place.base_fin, qFinPlace_resPrime]
    exact hb p
  choose M hli hM he using hm
  rw [funext he]
  exact h d hd (fun _ => Rat.castHom _) (by
    intro v x
    have hpos : 0 < Nat.card {σ : ℚ →+* closureAt v.val.base //
        Emb.place ⟨_,σ⟩ = v.val} := by rw [Emb.card_place_fiber]; exact v.val.deg_pos
    obtain ⟨⟨σ,hσ⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    rw [Subsingleton.elim (Rat.castHom _) σ]
    let w : Emb ℚ := ⟨_,σ⟩
    exact (w.norm_hom x).trans (by rw [← w.place_abv, show w.place = _ from hσ])) M hli hM

theorem IntegerProduct.transfer
    {A B : Type} [NormedField A] [CharZero A] [NormedField B] [CharZero B]
    {E : IntermediateField ℚ A} {F : IntermediateField ℚ B}
    {P Q : s → Type}
    [∀ p, NormedField (P p)] [∀ p, CharZero (P p)] [∀ p, NormedField (Q p)] [∀ p, CharZero (Q p)]
    {D : ∀ p, IntermediateField ℚ (P p)} {C : ∀ p, IntermediateField ℚ (Q p)}
    (h : IntegerProduct s F C)
    (a : A →+* B) (ha : ∀ x, ‖a x‖ = ‖x‖) (hE : ∀ x ∈ E, a x ∈ F)
    (b : ∀ p, P p →+* Q p) (hb : ∀ p x, ‖b p x‖ = ‖x‖) (hD : ∀ p x, x ∈ D p → b p x ∈ C p) :
    IntegerProduct s E D := by
  rw [integer_iff] at h ⊢
  exact fun d _ hd m h₁ h₂ => h d hd m
    (h₁.map a ha (fun _ => hE _)) (fun p => (h₂ p).map (b p) (hb p) (fun _ => hD p _))

theorem IntegerTheorem.assemblyStep (h : ProjectiveTheorem) : IntegerTheorem :=
  fun _ => integer_of_projective _ (h ℚ _)

theorem RPInteger.assemblyStep (h : IntegerTheorem) : RPInteger :=
  fun s => IntegerProduct.transfer (h s)
    (algebraMap ℝ ℂ) (norm_algebraMap' _) (fun _ hx => hx)
    (fun _ => algebraMap _ _) (fun _ => norm_algebraMap' _)
    (fun p _ hx => mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp hx).algHom
      (algebraMap ℚ_[p.val.val] (PadicAlgCl p.val.val)).toRatAlgHom))

theorem IQReal.assemblyStep (h : RPInteger) : IQReal :=
  IntegerProduct.transfer (h ∅) (RingHom.id _) (fun _ => rfl) (fun _ hx => hx)
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))

theorem IQComplex.assemblyStep (h : IntegerTheorem) : IQComplex :=
  IntegerProduct.transfer (h ∅) (RingHom.id _) (fun _ => rfl) (fun _ hx => hx)
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
