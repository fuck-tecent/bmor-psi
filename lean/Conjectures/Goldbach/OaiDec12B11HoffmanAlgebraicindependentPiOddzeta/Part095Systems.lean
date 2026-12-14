import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part024RectField
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part039TopPath
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part045Exact
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part061Horizontal
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part069Connectivity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part076Words
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part077Period
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part094ArithmeticBridge
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.GM.Basic
section

/-!
# Gm as a punctured line

Puncture at zero, with singleton index type. We consistently work with
the coordinate algebra of that punctured line; we also provide an
isomorphism with Laurent polynomials.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Polynomial

variable (k : Type) [Field k]

def puncture : Unit ↪ k := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩

@[simp] theorem puncture_apply (i) : puncture k i = 0 := rfl

abbrev line := poleLine (puncture k)

abbrev R := (line k).R

abbrev t : R k := (line k).t

@[simp] theorem d_eq : (line k).d = X := by
  have h : (Set.finite_range (puncture k)).toFinset = {0} := by ext; simp [eq_comm]
  simp only [line, poleLine, h, Line.punctured, Finset.prod_singleton, map_zero, sub_zero]

theorem isUnit_t : IsUnit (t k) := by
  have h := (line k).d_unit
  rwa [d_eq] at h

abbrev ω : KaehlerDifferential k (R k) := poleDlog (puncture k) ()

@[simp] theorem coe_poleUnit (i) : (poleUnit (puncture k) i).val = t k := by
  simp [poleUnit_val]

theorem ω_eq : ω k = (Ring.inverse (t k)) • KaehlerDifferential.D k (R k) (t k) := by
  unfold ω
  rw [poleDlog_eq, ← coe_poleUnit k (), Ring.inverse_unit]

local instance : IsLocalization (Submonoid.powers (X : k[X])) (R k) := by
  rw [← d_eq]
  infer_instance

local instance : IsScalarTower k k[X] (LaurentPolynomial k) :=
  .of_algebraMap_eq fun x => by
    rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]

def laurentEquiv : R k ≃ₐ[k] LaurentPolynomial k :=
  (IsLocalization.algEquiv (Submonoid.powers (X : k[X])) _ _).restrictScalars k

@[simp] theorem laurentEquiv_t : laurentEquiv k (t k) = LaurentPolynomial.T 1 := by
  rw [laurentEquiv, AlgEquiv.restrictScalars_apply, t, Line.t, AlgEquiv.commutes,
    LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]

@[simp] theorem laurentEquiv_symm_T :
    (laurentEquiv k).symm (LaurentPolynomial.T 1) = t k :=
  (laurentEquiv k).symm_apply_eq.mpr (laurentEquiv_t k).symm

variable {k}

section
variable {M : Type*} [CommRing M] (ι : k →+* M)

def pt (z : M) (hz : IsUnit z) : Sol ι (R k) :=
  polePt (puncture k) ι z (by simpa using hz)

@[simp] theorem pt_t (z : M) (hz) : pt ι z hz (t k) = z := polePt_t ..

theorem ext {x y : Sol ι (R k)} (h : x (t k) = y (t k)) : x = y :=
  (line k).sol_ext h

end

@[simp] theorem val_ne_zero {ι : k →+* ℂ} (x : Sol ι (R k)) : x (t k) ≠ 0 :=
  ((isUnit_t k).map x).ne_zero

def base (k : Type) [Field k] : Sol (RingHom.id k) (R k) :=
  pt (RingHom.id k) 1 isUnit_one

@[simp] theorem base_t : (base k) (t k) = 1 := pt_t ..

variable {ι : k →+* ℂ} {x y : Sol ι (R k)}

open Complex

/-- A path with chosen logarithm. -/
def expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) : Path x y where
  toFun s := pt ι (exp (ℓ * (s : ℝ)) * x (t k)) (by simp)
  continuous_toFun := by
    rw [(poleEquiv (puncture k) ι).isInducing.continuous_iff, continuous_induced_rng]
    simp only [Function.comp_def, poleEquiv_apply, pt_t]
    fun_prop
  source' := ext ι (by simp)
  target' := ext ι (by simp [h])

@[simp] theorem expPath_val (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) (s) :
    expPath ℓ h s (t k) = exp (ℓ * (s : ℝ)) * x (t k) :=
  pt_t _ _ (by simp)

theorem single_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    iteratedIntegral ((Path.Homotopic.Quotient.mk (expPath ℓ h)).map (poleEquiv (puncture k) ι))
      [poleForm (poleMap (puncture k) ι) ()] = ℓ := by
  have H := single_pole_log (poleMap (puncture k) ι) ()
    ((expPath ℓ h).map (poleEquiv (puncture k) ι).continuous)
    (fun s => ℓ * (s : ℝ)) (by fun_prop) (by simp [poleEquiv_apply])
  simpa using! H

section
variable [CurveTopo]

local instance fieldb103p0 : OAI.projectionType (@analyticCurve) := @analyticCurve

theorem regularWord_ω (γ : πpath x y) :
    regularWord γ [ω k] =
      iteratedIntegral (γ.map (poleEquiv (puncture k) ι))
        [poleForm (poleMap (puncture k) ι) ()] := by
  rw [iteratedIntegral_map _ _ (hol_poleEquiv (puncture k) ι)]
  simp only [regularWord, ω, List.map_cons, List.map_nil, oneForm_poleDlog]
  rfl

theorem regularWord_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    regularWord (.mk (expPath ℓ h)) [ω k] = ℓ := by
  rw [regularWord_ω, single_expPath]

theorem exp_regularWord (γ : πpath x y) :
    exp (regularWord γ [ω k]) = y (t k) / x (t k) := by
  rw [regularWord_ω, exp_single_pole]
  simp [poleEquiv_apply]

end

end OAI.NumberTheory.Transcendence.Curves.GM

end
end

-- OAI.NumberTheory.Transcendence.Curves.GM.Matrix
section

/-!
# The Kummer matrix is a path matrix

In length one on Gm with dlog and a path giving the desired logarithm.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Complex MixedTate
open Matrix hiding one_zpow

def letter : Word Unit 1 := ⟨[()], le_rfl⟩
def empty : Word Unit 1 := ⟨[], Nat.zero_le _⟩

@[simp] theorem val_letter : letter.val = [()] := rfl
@[simp] theorem val_empty : empty.val = [] := rfl

theorem casesWord {motive : Word Unit 1 → Prop}
    (h : motive letter) (g : motive empty) (w : Word Unit 1) : motive w := by
  rcases w with ⟨_ | ⟨⟨⟩, _ | _⟩, hw⟩
  · exact g
  · exact h
  · simp at hw

theorem extSeries {A : Type*} [Zero A] {x y : TWords A Unit 1}
    (h : x letter = y letter) (g : x empty = y empty) : x = y := by
  apply Series.coeff_injective
  funext i
  rw [Series.coeff_eq, Series.coeff_eq]
  cases i using casesWord
  · exact h
  · exact g

def wordEquiv : Fin 2 ≃ Word Unit 1 where
  toFun := ![letter, empty]
  invFun w := if w = letter then 0 else 1
  left_inv i := by fin_cases i <;> simp [show empty ≠ letter by decide]
  right_inv w := by cases w using casesWord <;> simp [show empty ≠ letter by decide]

@[simp] theorem wordEquiv_zero : wordEquiv 0 = letter := rfl
@[simp] theorem wordEquiv_one : wordEquiv 1 = empty := rfl
@[simp] theorem wordEquiv_symm_letter : wordEquiv.symm letter = 0 := wordEquiv.symm_apply_apply 0
@[simp] theorem wordEquiv_symm_empty : wordEquiv.symm empty = 1 := wordEquiv.symm_apply_apply 1

variable (ℓ : ℂ)

def matrix : TMatrix (Word Unit 1) :=
  (TMatrix.step 0 ℓ).reindex wordEquiv

theorem matrix_apply (i j) :
    (matrix ℓ).P i j =
      !![tatePeriod, ℓ; 0, 1] (wordEquiv.symm i) (wordEquiv.symm j) := by
  simp [matrix, TMatrix.reindex_apply, TMatrix.step_P]

theorem matrix_toSys : (matrix ℓ).toSys = (kummer ℓ).reindex wordEquiv :=
  TMatrix.reindex_toSys ..

theorem matrix_deg (i) : (matrix ℓ).deg i = (i.val.length : ℤ) := by
  cases i using casesWord <;> simp [matrix, TMatrix.step_deg]

variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}

private theorem hol_eq
    (γ : πpath (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y)) (n : ℤ)
    (hn : iteratedIntegral γ [poleForm (poleMap (puncture k) ι) ()] = ℓ + n * tatePeriod) :
    poleHolonomy (poleMap (puncture k) ι) (.fin 1) γ =
      (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty := by
  apply extSeries <;>
    rw [Series.add_apply, Series.smul_apply, wordColumn_coeff, wordColumn_coeff,
      poleHolonomy, holonomy_apply _ _ (BWord.allows_length _)] <;>
    simp [hn, matrix_apply, add_comm, Rat.smul_def]

theorem isPathMatrix (h : exp ℓ = y (t k) / x (t k)) :
    IsPathMatrix (poleMap (puncture k) ι) (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y) 1 (matrix ℓ) := by
  refine ⟨matrix_deg ℓ, le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
  · let V := ordinaryRat (poleMap (puncture k) ι) (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y) 1
    have hmem (n : ℤ) :
        (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty ∈ V := by
      have hn : exp (ℓ + n * tatePeriod) = y (t k) / x (t k) := by
        rw [← h, exp_add, exp_int_mul, exp_tatePeriod, one_zpow, mul_one]
      rw [← hol_eq _ _ _ (single_expPath _ hn)]
      exact poleHolonomy_mem _ _ _
    have he : wordColumn (matrix ℓ) empty ∈ V := by simpa using hmem 0
    rintro _ ⟨w,rfl⟩
    cases w using casesWord
    · simpa using V.sub_mem (hmem 1) he
    · exact he
  · rintro _ ⟨γ,rfl⟩
    have he : exp (iteratedIntegral γ [poleForm (poleMap (puncture k) ι) ()]) = exp ℓ := by
      simp [exp_single_pole, h, poleEquiv_apply]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp he
    dsimp only [SetLike.mem_coe]
    rw [hol_eq _ _ _ hn]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))
      (Submodule.subset_span ⟨_,rfl⟩)

end OAI.NumberTheory.Transcendence.Curves.GM

end
end

-- OAI.NumberTheory.Transcendence.Curves.GM.Basis
section

/-!
# Path basis on Gm with prescribed comparison

We normalize the loop generator to have period 2πi, and the chosen
path to correspond to a given logarithm. This needs distinct endpoints
(unless the log is zero) since PathBasis fixes the reference path between
a point and itself.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace PathBasis

theorem exists_adjusted {C α : Type*} [TopologicalSpace C] (b : PathBasis C α)
    {x y : C} (hne : x ≠ y) (γ : πpath x y) :
    ∃ c : PathBasis C α, (∀ i, c.gen x i = b.gen x i) ∧ c.refPath x y = γ := by
  classical
  let f := Function.update (b.refPath x) y γ
  have h : f x = .refl x := by simp [f, hne]
  refine ⟨.ofFundamentalGroup f (b.loops x), ?_, ?_⟩
  · intro i
    rw [ofFundamentalGroup_gen _ _ h]
    rfl
  · rw [ofFundamentalGroup_refPath, h]
    simp [f]

end PathBasis

namespace GM

open Matrix Complex

theorem sumWord {M : Type*} [AddCommMonoid M] (f : Word Unit 1 → M) :
    ∑ i, f i = f letter + f empty := by
  rw [← wordEquiv.sum_comp, Fin.sum_univ_two, wordEquiv_zero, wordEquiv_one]

variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}

abbrev forms (k : Type) [Field k] := poleDlog (puncture k)

/-- Alignment of the comparison matrix. -/
def Aligned (b : PathBasis (Sol ι (R k)) Unit) (x y : Sol ι (R k)) (ℓ : ℂ) : Prop :=
  b.compGL (forms k) 1 x y = (matrix ℓ).P

variable [CurveTopo] [Perfect] [FreeLine] {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}

theorem aligned_of
    (h : regularWord (b.gen x ()) [ω k] = tatePeriod)
    (g : regularWord (b.refPath x y) [ω k] = ℓ) :
    Aligned b x y ℓ := by
  have B := poleDlog_basis (puncture k) ι
  apply Units.ext
  ext i j
  rw [matrix_apply]
  cases i using casesWord <;> cases j using casesWord
  · rw [b.compGL_leading B _ _ _ _ _ rfl, wordEquiv_symm_letter]
    change (b.firstPeriod (poleDlog (puncture k)) x () ()) * 1 = tatePeriod
    rw [mul_one]
    exact h
  · have H := congrFun (b.compGL_betti B _ (b.refPath x y)) letter
    rw [regularHolonomy_coeff, b.betti_refPath, Matrix.mulVec, dotProduct, sumWord] at H
    simp [Series.coeff_eq] at H
    simp
    exact H.trans g
  · rw [b.compGL_triangular B _ _ _ _ _ (by decide)]
    simp
  · rw [b.compGL_leading B _ _ _ _ _ rfl]
    rfl

theorem exists_aligned (h : exp ℓ = y (t k) / x (t k)) (he : x = y → ℓ = 0) :
    ∃ b, Aligned b x y ℓ := by
  obtain ⟨b, hb⟩ := poleLine_normal (puncture k) ι
  have hg : regularWord (b.gen x ()) [ω k] = tatePeriod :=
    (hb x () ()).trans (ite_eq_left rfl)
  by_cases hne : x = y
  · subst y
    have : IsAnalyticCurve (Sol ι (R k)) := analyticCurve
    exact ⟨b, aligned_of hg (by simp [regularWord, he rfl])⟩
  · obtain ⟨c, hc, hr⟩ := b.exists_adjusted hne (.mk (expPath ℓ h))
    exact ⟨c, aligned_of (by rw [hc, hg]) (by rw [hr, regularWord_expPath])⟩

theorem Aligned.log_eq (h : Aligned b x y ℓ) (γ : πpath x y) :
    regularWord γ [ω k] = tatePeriod * (b.betti ℤ 1 γ [()] : ℂ) + ℓ := by
  have H := congrFun (b.compGL_betti (poleDlog_basis (puncture k) ι) _ γ) letter
  rw [h, regularHolonomy_coeff, Matrix.mulVec, dotProduct, sumWord, Series.coeff_eq,
    Series.coeff_eq] at H
  simp [matrix_apply] at H
  rw [← b.map_betti (Int.castRingHom ℂ)] at H
  simpa [-PathBasis.map_betti] using H.symm

end GM
end OAI.NumberTheory.Transcendence.Curves

end
end

-- OAI.NumberTheory.Transcendence.Curves.GM.Cover
section

/-!
# nth roots on Gm

Using the Kummer cover from `EtRoot`, and analytic transport of roots.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

variable {k : Type} [Field k]

variable (k) in
theorem exists_root_cover [CharZero k] (n : ℕ) [NeZero n] :
    ∃ (A : Cover (line k)) (r : A), r ^ n = A.t ∧
      ∃ q : Sol (RingHom.id k) A, q r = 1 := by
  have hn : IsUnit (n : R k) := by
    rw [← map_natCast (algebraMap k (R k))]
    exact (NeZero.ne (n : k)).isUnit.map _
  let p : EtRoot (R k) := ⟨n, NeZero.ne _, t k, isUnit_t k, hn⟩
  let A := Cover.ofRing (line k) p.Alg
  refine ⟨A, p.root, p.root_pow, ?_⟩
  have hu : (1 : k) ^ p.n = (base k).toRingHom p.t := by simp [p]
  let q := p.lift (base k).toRingHom 1 hu
  refine ⟨⟨q.toRingHom, ?_⟩, p.lift_root _ _ hu⟩
  intro a
  rw [IsScalarTower.algebraMap_apply k (R k) A]
  exact (q.commutes _).trans ((base k).commutes a)

open Complex

/-- Analytic transport of roots is multiplication by exponentials
of dlog integrals divided by n. -/
theorem root_transport [CurveTopo] {ι : k →+* ℂ} {x y : Sol ι (R k)}
    (γ : Path x y) (n : ℕ) [NeZero n] (f : unitInterval → ℂ)
    (hc : Continuous f) (hf : ∀ s, f s ^ n = γ s (t k)) :
    f 1 = f 0 * exp (regularWord (.mk γ) [ω k] / n) := by
  have h (s) : f s ≠ 0 := by
    intro e
    exact val_ne_zero _ ((hf s).symm.trans (by rw [e, zero_pow (NeZero.ne n)]))
  obtain ⟨g,hg,-⟩ := isCoveringMap_exp.exists_path_lifts
    ⟨_, hc.subtype_mk h⟩ (log (f 0)) (Subtype.ext (exp_log (h 0)).symm)
  have e (s) : exp (g s) = f s := congrArg Subtype.val (congrFun hg s)
  have L := single_pole_log _ () (γ.map (poleEquiv (puncture k) ι).continuous)
    (fun s => n * g s) (by fun_prop) (by
      intro s
      rw [exp_sub, exp_nat_mul, exp_nat_mul, e, e, hf, hf]
      simp [poleEquiv_apply])
  have w : regularWord (.mk γ) [ω k] = n * g 1 - n * g 0 := by
    rw [regularWord_ω]
    exact L
  rw [w, ← mul_sub, mul_div_cancel_left₀ _ (NeZero.ne _), exp_sub, e, e,
    mul_div_cancel₀ _ (h _)]

end OAI.NumberTheory.Transcendence.Curves.GM

end
end

-- OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Groups Matrix Drive

/-- Path frame. -/
structure PathFrame (K : IntermediateField ℚ ℂ) (A : Type)
    [CommRing A] [Algebra K A] (α : Type) where
  x : Sol (RingHom.id K) A
  y : Sol (RingHom.id K) A
  b : PathBasis (Sol (algebraMap K ℂ) A) α
  ω : α → Ω[A⁄K]
  basis : IsFormBasis ω

variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {A : Type} [CommRing A] [Algebra K A] {α : Type}

namespace PathFrame

variable (F : PathFrame K A α)

abbrev xc : Sol (algebraMap K ℂ) A := F.x.extend (algebraMap K ℂ)

abbrev yc : Sol (algebraMap K ℂ) A := F.y.extend (algebraMap K ℂ)

variable [Finite α] [DecidableEq α]

/-- Path vertex with comparison and integral Galois representation.
Use when K is a number field and A a smooth curve. -/
def vertex (j : ℕ) : Vertex K (Word α j) where
  P := F.b.compGL F.ω j F.xc F.yc
  gal := F.b.gal j F.x F.y

/-- Comparison system in the given frames. -/
abbrev sys (j : ℕ) (S : Set Nat.Primes) : RSys qbar (↥S × ↥(GK K)) (Word α j) :=
  (F.vertex j).sys S

theorem vertex_P (j : ℕ) :
    (F.vertex j).P = F.b.compGL F.ω j F.xc F.yc := rfl

theorem vertex_gal (j : ℕ) :
    (F.vertex j).gal = F.b.gal j F.x F.y := rfl

end PathFrame

/-- An ordinary path (or loop) presentation letter. -/
inductive PathLetter (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) :
    RSys.Pred qbar (↥S × ↥(GK K)) where
  | sys {A : Type} [CommRing A] [Algebra K A] [SmoothCurve K A] {α : Type}
      [Finite α] [DecidableEq α] (F : PathFrame K A α) (j : ℕ) :
      PathLetter K S (F.sys j S)

/-- Path-generated comparison systems over a number field. -/
abbrev PathGenerated : RSys.Pred qbar (↥S × ↥(GK K)) :=
  RSys.Pred.Generate (PathLetter K S)

theorem PathFrame.pathGenerated [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F : PathFrame K A α) (j : ℕ) (S : Set Nat.Primes) :
    PathGenerated (F.sys j S) :=
  .of (.sys F j)

theorem tensorClosed_pathGenerated (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) :
    RSys.Pred.TensorClosed (PathGenerated (K := K) (S := S)) :=
  RSys.Pred.tensorClosed_generate _

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Slot restriction. -/
abbrev sysRestrict (h : K ≤ L) (t : T ⊆ S)
    (X : RSys qbar (↥S × ↥(GK K)) ι) : RSys qbar (↥T × ↥(GK L)) ι :=
  X.restrict qbar (Prod.map (Set.inclusion t) (Subgroup.inclusion (GK_antitone h)))

/-- Field extension on systems. -/
abbrev sysBase (h : K ≤ L)
    (X : RSys qbar (↥S × ↥(GK K)) ι) : RSys qbar (↥S × ↥(GK L)) ι :=
  sysRestrict h (Set.Subset.refl _) X

/-- Path-generated over some finite extension of the number field. -/
def PotentialPathGenerated : RSys.Pred qbar (↥S × ↥(GK K)) :=
  fun _ _ _ X => ∃ (L : IntermediateField ℚ ℂ), NumberField L ∧
    ∃ h : K ≤ L, PathGenerated (sysBase h X)

theorem PathGenerated.potential [NumberField K]
    {X : RSys qbar (↥S × ↥(GK K)) ι} (h : PathGenerated X) : PotentialPathGenerated X :=
  ⟨K, inferInstance, le_rfl, h⟩

/-- Assembly interface for path drive construction on finite covers. -/
class CoverReady (Q : Prop) : Prop where
  ready {K : IntermediateField ℚ ℂ} [NumberField K] (hK : Dense (K : Set ℂ))
    {L : Line K} (A : Cover L) {α : Type} [Finite α] [DecidableEq α]
    (F : PathFrame K A α) (j : ℕ) : (F.vertex j).Ready Q

abbrev CoverReadyQual := CoverReady False
abbrev CoverReadyQuant := CoverReady True

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.GM.Galois
section

/-!
# The Galois action on Gm-paths

In aligned bases for the path module of words of length ≤ 1 (thus
comparison matrix the Kummer matrix), Galois acts at every finite
level n by the affine-linear substitution `z ↦ χ*z + c` given
by the cyclotomic character and Kummer cocycle.

We compare the letter coefficient of Betti paths with transport on the
nth-root cover. The computation does not require a presentation
of the entire profinite π₁ or any spanning theorem by loops.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Matrix Complex PadicLogarithms

variable [CurveTopo] [Perfect] [FreeLine]

section

variable {k : Type} [Field k] {ι : k →+* ℂ}
  {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}

/-- Transport on a cover with nth root, evaluated on pro-paths upstairs. -/
theorem transport_map
    (B : FinEt k (R k)) (n : ℕ) [NeZero n] (r : B)
    (hr : r ^ n = algebraMap (R k) B (t k))
    {x y : Sol ι B} (h : Aligned b (B.proj ι x) (B.proj ι y) ℓ)
    (p : ProPath x y) :
    y r = x r * (exp (ℓ / n) *
      (tateChar n (b.proBetti (ZMod n) 1 (p.map (B.proj ι)) [()]) : ℂ)) := by
  induction p using ProPath.induction with
  | closed =>
    refine isClosed_eq continuous_const <| continuous_const.mul (continuous_const.mul ?_)
    exact (continuous_of_discreteTopology
      (f := fun a => (tateChar n a : ℂ))).comp ((Series.continuous_get [()]).comp (b.continuous_proBetti.comp (ProPath.continuous_map (B.proj ι))))
  | of p =>
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      have H := root_transport (γ.map (B.proj ι).continuous) n
        (fun s => γ s r) ((Sol.continuous_apply _).comp γ.continuous) (fun s => by
          rw [← map_pow, hr]; rfl)
      rw [γ.target, γ.source, h.log_eq] at H
      rw [H, ProPath.map_of, b.proBetti_of,
        ← b.map_betti (Int.castRingHom (ZMod n)), Series.map_apply,
        Int.coe_castRingHom, coe_tateChar_intCast, ← exp_add]
      rw [add_div, add_comm]
      rfl

/-- Transport on a cover with nth root. -/
theorem Aligned.transport {x y : Sol ι (R k)} (h : Aligned b x y ℓ)
    (B : FinEt k (R k)) (n : ℕ) [NeZero n] (r : B)
    (hr : r ^ n = algebraMap (R k) B (t k))
    (p : ProPath x y) (u : B.Fiber x) :
    B.tr p u r = u r * (exp (ℓ / n) *
      (tateChar n (b.proBetti (ZMod n) 1 p [()]) : ℂ)) := by
  obtain ⟨q, hq⟩ := (B.tr_eq_iff p u _).mp rfl
  have hu : Aligned b (B.proj ι (B.point u)) (B.proj ι (B.point (B.tr p u))) ℓ := by
    simpa [B.proj_point]
  have e := transport_map B n r hr hu q
  rw [hq, b.proBetti_cast] at e
  exact e

omit [CurveTopo] [Perfect] [FreeLine] in
theorem exists_finEt [CharZero k] (ι : k →+* ℂ) (n : ℕ) [NeZero n] :
    ∃ (B : FinEt k (R k)) (r : B), r ^ n = algebraMap (R k) B (t k) ∧
      ∃ u : B.Fiber ((base k).extend ι), u r = 1 := by
  obtain ⟨A, r, hr, q, hq⟩ := exists_root_cover k n
  let B : FinEt k (R k) := {carrier := A}
  refine ⟨B, r, hr, B.fiberEquiv _ ⟨q.extend ι, ?_⟩, ?_⟩
  · apply ext ι
    change ι (q A.t) = _
    simp [← hr, hq]
  · change ι (q r) = 1
    simp [hq]

theorem Aligned.conj_transport [CharZero k] {y : Sol ι (R k)}
    (h : Aligned b ((base k).extend ι) y ℓ)
    {p p' : ProPath ((base k).extend ι) y} {σ : Gal(ℂ/ℚ)} (hp : ProPath.GalRel σ p p')
    (n : ℕ) [NeZero n] :
    σ (exp (ℓ / n) * (tateChar n (b.proBetti (ZMod n) 1 p [()]) : ℂ)) =
      exp (ℓ / n) * (tateChar n (b.proBetti (ZMod n) 1 p' [()]) : ℂ) := by
  obtain ⟨B, r, hr, u, hu⟩ := exists_finEt ι n
  have e := hp.tr B (Sol.Conj.conj σ hp.source u) r
  erw [h.transport B n r hr, h.transport B n r hr, Sol.conj_apply, hu, map_one,
    one_mul, one_mul] at e
  exact e

end

variable [ProGalois] {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type*}
    (L : LogData K ι) (i : ι)

variable {y : Sol (RingHom.id K) (R K)}
    {b : PathBasis (Sol (algebraMap K ℂ) (R K)) Unit}
    (h : Aligned b ((base K).extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (L.ell i))

include h in
theorem proBetti_gal (n : ℕ) [NeZero n] (σ : GK K)
    (p : ProPath ((base K).extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    b.proBetti (ZMod n) 1 (ProPath.galK (base K) y σ p) [()] =
      (modCyc n σ).val * b.proBetti (ZMod n) 1 p [()] + L.kum n σ i := by
  have e := h.conj_transport (ProPath.galK_rel (base K) y σ p (galRes_liftGQ _)) n
  rw [← L.coe_root, map_mul, liftGQ_apply, liftGQ_apply, L.gal_root,
    gal_tateChar] at e
  apply injective_tateChar
  refine mul_left_cancel₀ (L.root_ne_zero n i) ?_
  rw [add_comm, AddChar.map_add_eq_mul, ← mul_assoc]
  exact Subtype.ext e.symm

include h in
theorem gal_matrix (n : ℕ) [NeZero n] (σ : GK K) :
    (GeneralLinearGroup.map (ZHat.mod n) (b.gal 1 (base K) y σ)).val =
      Matrix.reindex wordEquiv wordEquiv !![(modCyc n σ).val, L.kum n σ i; 0, 1] := by
  apply b.matrix_ext_pro ((base K).extend _) (y.extend _)
  intro p
  rw [b.map_gal_proBetti _ _ _ (ZHat.continuous_mod _)]
  funext w
  rw [mulVec, dotProduct, sumWord]
  have H (q : ProPath ((base K).extend _) (y.extend _)) : b.proBetti (ZMod n) 1 q [] = 1 :=
    b.aug_proBetti (R := ZMod n) (n := 1) q
  cases w using casesWord <;> simp [Series.coeff_eq, proBetti_gal L i h, H]

/-- Frame with prescribed comparison and all finite-level Galois matrices. -/
theorem exists_frame (h : L.alpha i = 1 → L.ell i = 0) :
    ∃ F : PathFrame K (R K) Unit,
      F.x = base K ∧ F.yc (t K) = L.alpha i ∧ F.ω = forms K ∧
      (F.vertex 1).P = (matrix (L.ell i)).P ∧
      ∀ (n : ℕ) [NeZero n] (σ : GK K),
        (GeneralLinearGroup.map (ZHat.mod n) ((F.vertex 1).gal σ)).val =
          Matrix.reindex wordEquiv wordEquiv !![(modCyc n σ).val, L.kum n σ i; 0, 1] := by
  let j := algebraMap K ℂ
  let x := base K
  let z : K := ⟨_, L.mem i⟩
  have hz : z ≠ 0 :=
    fun e => L.alpha_ne_zero i (Subtype.ext (congrArg j e))
  let y := pt (RingHom.id K) z hz.isUnit
  have hx : x.extend j (t K) = 1 := by simp [x]
  have hy : y.extend j (t K) = L.alpha i := by simp [y, j, z]
  obtain ⟨b, hb⟩ := exists_aligned (x := x.extend j) (y := y.extend j)
    (ℓ := L.ell i) (by rw [L.exp_ell, hx, hy, div_one])
    (fun e => h (Subtype.ext (by rw [← hy, ← e, hx]; rfl)))
  exact ⟨⟨x, y, b, forms K, poleDlog_basis (puncture K) j⟩, rfl, hy, rfl, hb, gal_matrix L i hb⟩

end OAI.NumberTheory.Transcendence.Curves.GM

end
end

-- OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
section

/-!
# Binary direct sums

`matInl n m R`, `matInr`, `matFst`, `matSnd`: inclusion and projection matrices.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective Surjective)

section
variable (n m R : Type*) [CommRing R] [DecidableEq n] [DecidableEq m]

/-- Matrix inclusion (left). -/
def matInl : Matrix (n ⊕ m) n R := fromRows 1 0

/-- Matrix projection (left). -/
def matFst : Matrix n (n ⊕ m) R := fromCols 1 0

/-- Matrix inclusion (right). -/
def matInr : Matrix (n ⊕ m) m R := fromRows 0 1

/-- Matrix projection (right). -/
def matSnd : Matrix m (n ⊕ m) R := fromCols 0 1

variable {n m R} {l : Type*}

section
omit [DecidableEq m]

lemma transpose_matInl : (matInl n m R)ᵀ = matFst n m R := by
  rw [matInl, transpose_fromRows, transpose_one, transpose_zero]; rfl

lemma transpose_matFst : (matFst n m R)ᵀ = matInl n m R := by
  rw [← transpose_matInl, transpose_transpose]

lemma matInl_mulVec [Fintype n] (v : n → R) :
    matInl n m R *ᵥ v = Sum.elim v 0 := by
  rw [matInl, fromRows_mulVec, one_mulVec, zero_mulVec]

variable [Fintype n] [Fintype m]

lemma matFst_mulVec (v : n ⊕ m → R) : matFst n m R *ᵥ v = v ∘ Sum.inl := by
  simp [matFst, fromCols_mulVec]

lemma matFst_mul_rows (A : Matrix n l R) (B : Matrix m l R) :
    matFst n m R * fromRows A B = A := by
  simp [matFst, fromCols_mul_fromRows]

lemma cols_mul_matInl (A : Matrix l n R) (B : Matrix l m R) :
    fromCols A B * matInl n m R = A := by
  simp [matInl, fromCols_mul_fromRows]

end

section
omit [DecidableEq n]

lemma transpose_matInr : (matInr n m R)ᵀ = matSnd n m R := by
  rw [matInr, transpose_fromRows, transpose_one, transpose_zero]; rfl

lemma transpose_matSnd : (matSnd n m R)ᵀ = matInr n m R := by
  rw [← transpose_matInr, transpose_transpose]

lemma matInr_mulVec [Fintype m] (v : m → R) :
    matInr n m R *ᵥ v = Sum.elim (0 : n → R) v := by
  rw [matInr, fromRows_mulVec, one_mulVec, zero_mulVec]

variable [Fintype n] [Fintype m]

lemma matSnd_mulVec (v : n ⊕ m → R) : matSnd n m R *ᵥ v = v ∘ Sum.inr := by
  simp [matSnd, fromCols_mulVec]

lemma matSnd_mul_rows (A : Matrix n l R) (B : Matrix m l R) :
    matSnd n m R * fromRows A B = B := by
  simp [matSnd, fromCols_mul_fromRows]

lemma cols_mul_matInr (A : Matrix l n R) (B : Matrix l m R) :
    fromCols A B * matInr n m R = B := by
  simp [matInr, fromCols_mul_fromRows]

end

variable [Fintype n] [Fintype m]

section
omit [DecidableEq m]

lemma matFst_mul (A : Matrix (n ⊕ m) l R) : matFst n m R * A = A.toRows₁ :=
  calc
    _ = matFst n m R * fromRows A.toRows₁ A.toRows₂ := by rw [fromRows_toRows]
    _ = _ := matFst_mul_rows ..

lemma mul_matInl (A : Matrix l (n ⊕ m) R) : A * matInl n m R = A.toCols₁ :=
  calc
    _ = fromCols A.toCols₁ A.toCols₂ * matInl n m R := by rw [fromCols_toCols]
    _ = _ := cols_mul_matInl ..

lemma matFst_mul_matInl : matFst n m R * matInl n m R = 1 :=
  matFst_mul_rows ..

lemma minj_matInl : Injective (matInl n m R).mulVec :=
  minj_of_leftInverse matFst_mul_matInl

lemma msurj_matFst : Surjective (matFst n m R).mulVec :=
  msurj_of_rightInverse matFst_mul_matInl

end

section
omit [DecidableEq n]

lemma matSnd_mul (A : Matrix (n ⊕ m) l R) : matSnd n m R * A = A.toRows₂ :=
  calc
    _ = matSnd n m R * fromRows A.toRows₁ A.toRows₂ := by rw [fromRows_toRows]
    _ = _ := matSnd_mul_rows ..

lemma mul_matInr (A : Matrix l (n ⊕ m) R) : A * matInr n m R = A.toCols₂ :=
  calc
    _ = fromCols A.toCols₁ A.toCols₂ * matInr n m R := by rw [fromCols_toCols]
    _ = _ := cols_mul_matInr ..

lemma matSnd_mul_matInr : matSnd n m R * matInr n m R = 1 :=
  matSnd_mul_rows ..

lemma minj_matInr : Injective (matInr n m R).mulVec :=
  minj_of_leftInverse matSnd_mul_matInr

lemma msurj_matSnd : Surjective (matSnd n m R).mulVec :=
  msurj_of_rightInverse matSnd_mul_matInr

end

lemma matFst_mul_matInr : matFst n m R * matInr n m R = 0 :=
  matFst_mul_rows ..

lemma matSnd_mul_matInl : matSnd n m R * matInl n m R = 0 :=
  matSnd_mul_rows ..

lemma mat_rows_ext {A B : Matrix (n ⊕ m) l R}
    (h : matFst n m R * A = matFst n m R * B)
    (k : matSnd n m R * A = matSnd n m R * B) : A = B := by
  rw [matFst_mul, matFst_mul] at h
  rw [matSnd_mul, matSnd_mul] at k
  rw [← fromRows_toRows A, h, k, fromRows_toRows]

lemma mat_cols_ext {A B : Matrix l (n ⊕ m) R}
    (h : A * matInl n m R = B * matInl n m R)
    (k : A * matInr n m R = B * matInr n m R) : A = B := by
  rw [mul_matInl, mul_matInl] at h
  rw [mul_matInr, mul_matInr] at k
  rw [← fromCols_toCols A, h, k, fromCols_toCols]

lemma matInl_mul_matFst_add :
    matInl n m R * matFst n m R + matInr n m R * matSnd n m R = 1 := by
  apply mat_cols_ext <;>
    simp [Matrix.add_mul, Matrix.mul_assoc, matFst_mul_matInl, matSnd_mul_matInr,
      matFst_mul_matInr, matSnd_mul_matInl]

end

section
variable {n m l p R : Type*} [CommRing R]
variable (A : Matrix l n R) (B : Matrix p m R)

section
variable [DecidableEq n] [DecidableEq l]

lemma msq_matInl [Fintype n] [Fintype m] [Fintype l] :
    matInl l p R * A = fromBlocks A 0 0 B * matInl n m R :=
  msq_fromRows (msq_id A) (msq_zero A B)

lemma msq_matFst [Fintype n] [Fintype l] [Fintype p] :
    matFst l p R * fromBlocks A 0 0 B = A * matFst n m R :=
  msq_fromCols (msq_id A) (msq_zero B A)

end

section
variable [DecidableEq m] [DecidableEq p]

lemma msq_matInr [Fintype n] [Fintype m] [Fintype p] :
    matInr l p R * B = fromBlocks A 0 0 B * matInr n m R :=
  msq_fromRows (msq_zero B A) (msq_id B)

lemma msq_matSnd [Fintype m] [Fintype l] [Fintype p] :
    matSnd l p R * fromBlocks A 0 0 B = B * matSnd n m R :=
  msq_fromCols (msq_zero A B) (msq_id B)

end

end

variable {n m R R' : Type*} [CommRing R] [CommRing R']

lemma map_matInl [DecidableEq n] (φ : R →+* R') :
    (matInl n m R).map φ = matInl n m R' := by
  simp [matInl, fromRows_map]

lemma map_matFst [DecidableEq n] (φ : R →+* R') :
    (matFst n m R).map φ = matFst n m R' := by
  simp [matFst, fromCols_map]

lemma map_matInr [DecidableEq m] (φ : R →+* R') :
    (matInr n m R).map φ = matInr n m R' := by
  simp [matInr, fromRows_map]

lemma map_matSnd [DecidableEq m] (φ : R →+* R') :
    (matSnd n m R).map φ = matSnd n m R' := by
  simp [matSnd, fromCols_map]

namespace RSys

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)

lemma dR_matInl :
    X.dR (X.sum Y) (matInl n m ℂ) = matInl n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matInl X.P.val Y.P.val)

lemma dR_matFst :
    (X.sum Y).dR X (matFst n m ℂ) = matFst n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matFst X.P.val Y.P.val)

lemma isHom_matInl : X.IsHom (X.sum Y) (matInl n m ℂ) :=
  IsHom.fromRows X.isHom_id (X.isHom_zero Y)

lemma isHom_matFst : (X.sum Y).IsHom X (matFst n m ℂ) :=
  IsHom.fromCols X.isHom_id (Y.isHom_zero X)

lemma subquotient_sum_left : X.Subquotient (X.sum Y) :=
  .of_mono (X.isHom_matInl Y) minj_matInl

lemma generatedBy_sum_left : X.GeneratedBy (X.sum Y) :=
  (X.subquotient_sum_left Y).generatedBy

lemma dR_matInr :
    Y.dR (X.sum Y) (matInr n m ℂ) = matInr n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matInr X.P.val Y.P.val)

lemma dR_matSnd :
    (X.sum Y).dR Y (matSnd n m ℂ) = matSnd n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matSnd X.P.val Y.P.val)

lemma isHom_matInr : Y.IsHom (X.sum Y) (matInr n m ℂ) :=
  IsHom.fromRows (Y.isHom_zero X) Y.isHom_id

lemma isHom_matSnd : (X.sum Y).IsHom Y (matSnd n m ℂ) :=
  IsHom.fromCols (X.isHom_zero Y) Y.isHom_id

lemma subquotient_sum_right : Y.Subquotient (X.sum Y) :=
  .of_mono (X.isHom_matInr Y) minj_matInr

lemma generatedBy_sum_right : Y.GeneratedBy (X.sum Y) :=
  (X.subquotient_sum_right Y).generatedBy

variable {X Y Z W}

lemma IsHom.toRows₁ {f : Matrix (n ⊕ m) l ℂ} (h : Z.IsHom (X.sum Y) f) :
    Z.IsHom X f.toRows₁ := by
  rw [← matFst_mul]
  exact (X.isHom_matFst Y).comp h

lemma IsHom.toCols₁ {f : Matrix l (n ⊕ m) ℂ} (h : (X.sum Y).IsHom Z f) :
    X.IsHom Z f.toCols₁ := by
  rw [← mul_matInl]
  exact h.comp (X.isHom_matInl Y)

lemma IsHom.toRows₂ {f : Matrix (n ⊕ m) l ℂ} (h : Z.IsHom (X.sum Y) f) :
    Z.IsHom Y f.toRows₂ := by
  rw [← matSnd_mul]
  exact (X.isHom_matSnd Y).comp h

lemma IsHom.toCols₂ {f : Matrix l (n ⊕ m) ℂ} (h : (X.sum Y).IsHom Z f) :
    Y.IsHom Z f.toCols₂ := by
  rw [← mul_matInr]
  exact h.comp (X.isHom_matInr Y)

lemma isHom_fromRows_iff {f : Matrix n l ℂ} {g : Matrix m l ℂ} :
    Z.IsHom (X.sum Y) (fromRows f g) ↔ Z.IsHom X f ∧ Z.IsHom Y g :=
  ⟨fun h => ⟨h.toRows₁, h.toRows₂⟩, fun h => h.1.fromRows h.2⟩

lemma isHom_fromCols_iff {f : Matrix l n ℂ} {g : Matrix l m ℂ} :
    (X.sum Y).IsHom Z (fromCols f g) ↔ X.IsHom Z f ∧ Y.IsHom Z g :=
  ⟨fun h => ⟨h.toCols₁, h.toCols₂⟩, fun h => h.1.fromCols h.2⟩

lemma isHom_fromBlocks_iff {a : Matrix l n ℂ} {b : Matrix l m ℂ}
    {c : Matrix p n ℂ} {d : Matrix p m ℂ} :
    (X.sum Y).IsHom (Z.sum W) (fromBlocks a b c d) ↔
      X.IsHom Z a ∧ Y.IsHom Z b ∧ X.IsHom W c ∧ Y.IsHom W d := by
  rw [← fromRows_fromCols_eq_fromBlocks, isHom_fromRows_iff, isHom_fromCols_iff,
    isHom_fromCols_iff, and_assoc]

end RSys

end OAI.NumberTheory.Transcendence.Groups

end
end

-- OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
section

/-!
# Reindexing and tensor isomorphisms

`RSys.reindex` API, including canonical reindexings for tensor operations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-! ## Reindexing and tensor operations -/

section gl

variable {R n m k n' m' : Type*} [CommRing R]
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
variable (x : GL n R) (y : GL m R) (z : GL k R)
variable (e : n ≃ n') (f : m ≃ m')

@[simp] lemma glReindex_refl : glReindex (Equiv.refl _) x = x := rfl

lemma glReindex_trans (g : n' ≃ k) :
    glReindex (e.trans g) x = glReindex g (glReindex e x) := rfl

@[simp] lemma glReindex_symm_apply (e : n ≃ n') :
    glReindex e.symm (glReindex e x) = x :=
  (glReindex e).symm_apply_apply _

@[simp] lemma glReindex_apply_symm (e : n' ≃ n) :
    glReindex e (glReindex e.symm x) = x :=
  (glReindex e).apply_symm_apply _

lemma glReindex_sumCongr :
    glReindex (Equiv.sumCongr e f) (glSum (x, y)) =
      glSum (glReindex e x, glReindex f y) := by
  ext i j
  cases i <;> cases j <;> rfl

lemma glReindex_sumComm :
    glReindex (Equiv.sumComm n m) (glSum (x, y)) = glSum (y, x) := by
  ext i j
  cases i <;> cases j <;> rfl

lemma glReindex_sumAssoc :
    glReindex (Equiv.sumAssoc n m k) (glSum (glSum (x, y), z)) =
      glSum (x, glSum (y, z)) := by
  ext i j
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> rfl

lemma glReindex_sumEmpty [IsEmpty m] :
    glReindex (Equiv.sumEmpty n m) (glSum (x, y)) = x := rfl

lemma glReindex_emptySum [IsEmpty n] :
    glReindex (Equiv.emptySum n m) (glSum (x, y)) = y := rfl

lemma glReindex_prodCongr :
    glReindex (Equiv.prodCongr e f) (glTens (x, y)) =
      glTens (glReindex e x, glReindex f y) := rfl

lemma glReindex_prodComm :
    glReindex (Equiv.prodComm n m) (glTens (x, y)) = glTens (y, x) := by
  ext ⟨i', i⟩ ⟨j', j⟩
  exact mul_comm (x.val i j) (y.val i' j')

lemma glReindex_prodAssoc :
    glReindex (Equiv.prodAssoc n m k) (glTens (glTens (x, y), z)) =
      glTens (x, glTens (y, z)) := by
  ext ⟨i, i', i''⟩ ⟨j, j', j''⟩
  exact mul_assoc (x.val i j) (y.val i' j') (z.val i'' j'')

lemma glReindex_prodPUnit :
    glReindex (Equiv.prodPUnit n) (glTens (x, (1 : GL PUnit R))) = x := by
  ext i j
  simp

lemma glReindex_punitProd :
    glReindex (Equiv.punitProd n) (glTens ((1 : GL PUnit R), x)) = x := by
  ext i j
  simp

lemma glReindex_sumProdDistrib :
    glReindex (Equiv.sumProdDistrib n m k) (glTens (glSum (x, y), z)) =
      glSum (glTens (x, z), glTens (y, z)) := by
  ext i j
  cases i <;> cases j <;> simp

lemma glReindex_prodSumDistrib :
    glReindex (Equiv.prodSumDistrib n m k) (glTens (x, glSum (y, z))) =
      glSum (glTens (x, y), glTens (x, z)) := by
  ext i j
  cases i <;> cases j <;> simp

lemma glReindex_glDual : glReindex e (glDual x) = glDual (glReindex e x) := rfl

lemma glDual_glSum : glDual (glSum (x, y)) = glSum (glDual x, glDual y) := by
  ext i j
  cases i <;> cases j <;> rfl

lemma glDual_glTens : glDual (glTens (x, y)) = glTens (glDual x, glDual y) := rfl

end gl

variable {n m k n' m' : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']

namespace TensorExpr

/-- The reindexing induced on the interpretation of a tensor expression. -/
def idxCongr (e : n ≃ n') (u : TensorExpr) : u.idx n ≃ u.idx n' :=
  TensorExpr.rec (motive := fun v => v.idx n ≃ v.idx n')
    e (.refl Unit) (fun _ _ i j => .sumCongr i j) (fun _ _ i j => .prodCongr i j)
      (fun _ i => i) u

lemma glReindex_eval {R : Type*} [CommRing R] (x : GL n R) (e : n ≃ n') (u : TensorExpr) :
    glReindex (u.idxCongr e) (u.eval x) = u.eval (glReindex e x) := by
  induction u with
  | x => rfl
  | one => rfl
  | plus u v ih jh =>
    rw [eval_plus, eval_plus, ← ih, ← jh]
    exact glReindex_sumCongr ..
  | tens u v ih jh =>
    rw [eval_tens, eval_tens, ← ih, ← jh]
    exact glReindex_prodCongr ..
  | dual u ih => rw [eval_dual, eval_dual, ← ih]; rfl

end TensorExpr

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I k)
variable (e : n ≃ n') (f : m ≃ m')

@[simp] lemma reindex_refl : X.reindex (.refl _) = X := rfl

lemma reindex_trans (g : n' ≃ k) : X.reindex (e.trans g) = (X.reindex e).reindex g := rfl

@[simp] lemma reindex_reindex_symm : (X.reindex e).reindex e.symm = X := by
  rw [← reindex_trans, Equiv.self_trans_symm, reindex_refl]

@[simp] lemma reindex_symm_reindex (e : n' ≃ n) :
    (X.reindex e.symm).reindex e = X :=
  X.reindex_reindex_symm e.symm

lemma reindex_eq_iff_eq_reindex_symm (e : n ≃ m) :
    X.reindex e = Y ↔ X = Y.reindex e.symm :=
  ⟨fun h => by rw [← h, reindex_reindex_symm], fun h => by rw [h, reindex_symm_reindex]⟩

lemma reindex_sumCongr :
    (X.sum Y).reindex (Equiv.sumCongr e f) = (X.reindex e).sum (Y.reindex f) :=
  RSys.ext (glReindex_sumCongr ..) (funext fun _ => glReindex_sumCongr ..)

lemma reindex_sumComm :
    (X.sum Y).reindex (Equiv.sumComm n m) = Y.sum X :=
  RSys.ext (glReindex_sumComm ..) (funext fun _ => glReindex_sumComm ..)

lemma reindex_sumAssoc :
    ((X.sum Y).sum Z).reindex (Equiv.sumAssoc n m k) = X.sum (Y.sum Z) :=
  RSys.ext (glReindex_sumAssoc ..) (funext fun _ => glReindex_sumAssoc ..)

lemma reindex_sumEmpty [IsEmpty m] :
    (X.sum Y).reindex (Equiv.sumEmpty n m) = X :=
  RSys.ext (glReindex_sumEmpty ..) (funext fun _ => glReindex_sumEmpty ..)

lemma reindex_emptySum [IsEmpty n] :
    (X.sum Y).reindex (Equiv.emptySum n m) = Y :=
  RSys.ext (glReindex_emptySum ..) (funext fun _ => glReindex_emptySum ..)

lemma reindex_prodCongr :
    (X.tens Y).reindex (Equiv.prodCongr e f) = (X.reindex e).tens (Y.reindex f) :=
  RSys.ext (glReindex_prodCongr ..) (funext fun _ => glReindex_prodCongr ..)

lemma reindex_prodComm :
    (X.tens Y).reindex (Equiv.prodComm n m) = Y.tens X :=
  RSys.ext (glReindex_prodComm ..) (funext fun _ => glReindex_prodComm ..)

lemma reindex_prodAssoc :
    ((X.tens Y).tens Z).reindex (Equiv.prodAssoc n m k) = X.tens (Y.tens Z) :=
  RSys.ext (glReindex_prodAssoc ..) (funext fun _ => glReindex_prodAssoc ..)

lemma reindex_prodPUnit :
    (X.tens (unit K I)).reindex (Equiv.prodPUnit n) = X :=
  RSys.ext (glReindex_prodPUnit ..) (funext fun _ => glReindex_prodPUnit ..)

lemma reindex_punitProd :
    ((unit K I).tens X).reindex (Equiv.punitProd n) = X :=
  RSys.ext (glReindex_punitProd ..) (funext fun _ => glReindex_punitProd ..)

lemma reindex_sumProdDistrib :
    ((X.sum Y).tens Z).reindex (Equiv.sumProdDistrib n m k) = (X.tens Z).sum (Y.tens Z) :=
  RSys.ext (glReindex_sumProdDistrib ..) (funext fun _ => glReindex_sumProdDistrib ..)

lemma reindex_prodSumDistrib :
    (X.tens (Y.sum Z)).reindex (Equiv.prodSumDistrib n m k) = (X.tens Y).sum (X.tens Z) :=
  RSys.ext (glReindex_prodSumDistrib ..) (funext fun _ => glReindex_prodSumDistrib ..)

lemma reindex_dual :
    X.dual.reindex e = (X.reindex e).dual := rfl

lemma reindex_eval (u : TensorExpr) :
    (X.eval u).reindex (u.idxCongr e) = (X.reindex e).eval u :=
  RSys.ext (u.glReindex_eval ..) (funext fun _ => u.glReindex_eval ..)

lemma reindex_changeFrames (b d) :
    (X.changeFrames b d).reindex e =
      (X.reindex e).changeFrames (glReindex e b) (glReindex e d) := by
  simp [RSys.ext_iff, funext_iff]

@[simp] lemma reindex_trivialSys :
    (trivialSys K I n).reindex e = trivialSys K I n' := by
  simp [RSys.ext_iff, funext_iff]

@[simp] lemma dual_dual : X.dual.dual = X := rfl

@[simp] lemma dual_unit : (unit K I).dual = unit K I := by
  simp [RSys.ext_iff, funext_iff]

lemma dual_sum : (X.sum Y).dual = X.dual.sum Y.dual :=
  RSys.ext (glDual_glSum ..) (funext fun _ => glDual_glSum ..)

lemma dual_tens : (X.tens Y).dual = X.dual.tens Y.dual := rfl

@[simp] lemma dual_trivialSys :
    (trivialSys K I n).dual = trivialSys K I n := by
  simp [RSys.ext_iff, funext_iff]

lemma dual_eval (u : TensorExpr) :
    (X.eval u).dual = X.dual.eval u := by
  induction u with
  | x => rfl
  | one => exact dual_unit
  | plus _ _ ih jh => rw [eval_plus, dual_sum, ih, jh, eval_plus]
  | tens _ _ ih jh => rw [eval_tens, dual_tens, ih, jh, eval_tens]
  | dual _ ih => rw [eval_dual, ih, eval_dual]

/-! ## The reindexing morphism -/

open MatrixApprox

lemma dR_reindex :
    X.dR (X.reindex e) (basisMap ℂ e) = basisMap ℂ e := by
  rw [dR, reindex_P, gl_mul_inv_eq, msq_glReindex]

lemma isHom_reindex : X.IsHom (X.reindex e) (basisMap ℂ e) where
  rat := fun σ _ => basisMap_map ℂ e σ
  rat_dR := by
    rw [dR_reindex]
    exact fun σ _ => basisMap_map ℂ e σ
  comm _ := msq_glReindex ..

lemma reindex_dR (g : Matrix m n ℂ) :
    (X.reindex e).dR (Y.reindex f) (Matrix.reindex f e g) =
      Matrix.reindex f e (X.dR Y g) := by
  simp [dR]

variable {X Y} in
lemma IsHom.reindex {g : Matrix m n ℂ} (h : X.IsHom Y g) :
    (X.reindex e).IsHom (Y.reindex f) (Matrix.reindex f e g) where
  rat σ hσ := congrArg (Matrix.reindex f e) (h.rat σ hσ)
  rat_dR := by
    rw [reindex_dR]
    exact fun σ hσ => congrArg (Matrix.reindex f e) (h.rat_dR σ hσ)
  comm i := by simp [h.comm]

lemma reindex_subquotient : (X.reindex e).Subquotient X :=
  ⟨.of n, X, _, _, X.isHom_reindex (.refl n), (mbij_basisMap _).1,
    X.isHom_reindex e, (mbij_basisMap _).2⟩

lemma subquotient_reindex : X.Subquotient (X.reindex e) := by
  simpa using (X.reindex e).reindex_subquotient e.symm

variable {p : Pred K I}

lemma Pred.TensorClosed.reindex (h : p.TensorClosed) {X : RSys K I n} (hx : p X)
    (e : n ≃ n') : p (X.reindex e) :=
  h.subquotient hx (X.reindex_subquotient e)

lemma Pred.TensorClosed.reindex_iff (h : p.TensorClosed) :
    p (X.reindex e) ↔ p X :=
  ⟨fun hx => h.subquotient hx (X.subquotient_reindex e), fun hx => h.reindex hx e⟩

end RSys
end OAI.NumberTheory.Transcendence.Groups

end
end
end

-- OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
section

/-!
# Subquotients of systems

* `Subquotient.trans`, `Subquotient.of_epi_mono`: by a pullback construction.
* `Subquotient.sum`, `Subquotient.tens`, `Subquotient.dual`.
* Transfer between pairs of systems (even with different index types and base fields).
  All one needs to transfer is subobjects on the direct sum. Variants include
  `Subquotient.of_gen`, `Subquotient.of_reads`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)

variable {X Y Z W}

/-! ## Pullback -/

/-- Given X→Z epi, Y→Z mono, construct a roof completing it to a commutative square. -/
lemma exists_roof_of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    ∃ (u : FI) (V : RSys K I u) (i : Matrix n u ℂ) (q : Matrix m u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ V.IsHom Y q ∧ Surjective q.mulVec ∧
        f * i = g * q ∧ i.mulVecLin.range = g.mulVecLin.range.comap f.mulVecLin := by
  obtain ⟨u, V, i, hiV, hii, he⟩ := (hg.range.comap hf).exists_mono
  have hr : (f * i).mulVecLin.range = g.mulVecLin.range := by
    rw [mat_range_mul, he, Submodule.map_comap_eq_of_surjective (f := f.mulVecLin) hs]
  obtain ⟨q, hq, heq⟩ := hg.lift hi (hf.comp hiV) hr.le
  refine ⟨u, V, i, q, hiV, hii, hq, ?_, heq.symm, he⟩
  rw [← heq] at hr
  intro v
  obtain ⟨w, hw⟩ := hr.ge (show g *ᵥ v ∈ g.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, hi ((mulVec_mulVec ..).trans hw)⟩

namespace Subquotient

lemma of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    Y.Subquotient X := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq', _⟩ := exists_roof_of_epi_mono hf hs hg hi
  exact .of_mono_epi hi hi' hq hq'

lemma trans (h : X.Subquotient Y) (h' : Y.Subquotient Z) :
    X.Subquotient Z := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  obtain ⟨_, _, _, _, ha, ha', hb, hb'⟩ := of_epi_mono hr hr' hi hi'
  exact .of_mono_epi (hj.comp ha) (minj_mul hj' ha') (hq.comp hb) (msurj_mul hq' hb')

/-! ## Tensor operations -/

lemma sum (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.sum Z).Subquotient (Y.sum W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.sum hj) (minj_sum hi' hj')
    (hq.sum hr) (msurj_sum hq' hr')

lemma tens (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.tens Z).Subquotient (Y.tens W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.tens hj) (minj_kronecker hi' hj')
    (hq.tens hr) (msurj_kronecker hq' hr')

lemma dual (h : X.Subquotient Y) :
    X.dual.Subquotient Y.dual := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  exact .of_epi_mono hi.dual (msurj_transpose.mpr hi') hq.dual (minj_transpose.mpr hq')

lemma eval (h : X.Subquotient Y) (e : TensorExpr) :
    (X.eval e).Subquotient (Y.eval e) := by
  induction e with
  | x => exact h
  | one => exact .refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual

end Subquotient

lemma subquotient_dual_iff : X.dual.Subquotient Y.dual ↔ X.Subquotient Y :=
  ⟨fun h => h.dual, fun h => h.dual⟩

lemma subquotient_iff_epi_mono :
    X.Subquotient Y ↔
      ∃ (u : FI) (V : RSys K I u) (f : Matrix u m ℂ) (g : Matrix u n ℂ),
        Y.IsHom V f ∧ Surjective f.mulVec ∧ X.IsHom V g ∧ Injective g.mulVec := by
  constructor
  · intro h
    obtain ⟨u, V, i, q, hi, hi', hq, hq'⟩ := h.dual
    exact ⟨u, V.dual, iᵀ, qᵀ, hi.dual, msurj_transpose.mpr hi', hq.dual,
      minj_transpose.mpr hq'⟩
  · rintro ⟨_, _, _, _, hf, hf', hg, hg'⟩
    exact .of_epi_mono hf hf' hg hg'

lemma isomorphic_reindex (X : RSys K I n) (e : n ≃ m) :
    X.Isomorphic (X.reindex e) :=
  (X.isHom_reindex e).isomorphic (mbij_basisMap e)

lemma Isomorphic.subquotient_iff (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    X.Subquotient Z ↔ Y.Subquotient W :=
  ⟨fun hx => (h.symm.subquotient.trans hx).trans h'.subquotient,
    fun hy => (h.subquotient.trans hy).trans h'.symm.subquotient⟩

lemma subquotient_reindex_iff (e : n ≃ l) (d : m ≃ p) :
    (X.reindex e).Subquotient (Y.reindex d) ↔ X.Subquotient Y :=
  ((X.isomorphic_reindex e).subquotient_iff (Y.isomorphic_reindex d)).symm

/-! ## Relations -/

/-- X is a subquotient of Y iff there is a relation in Y⊕X which is a subobject,
on which the left projection is injective and the right projection surjective.
-/
lemma subquotient_iff_relation :
    X.Subquotient Y ↔
      ∃ S, (Y.sum X).IsSub S ∧
        (SetLike.coe S).InjOn (matFst m n ℂ).mulVec ∧
        S.map (matSnd m n ℂ).mulVecLin = ⊤ := by
  constructor
  · rintro ⟨_, _, i, q, hi, hi', hq, hq'⟩
    refine ⟨_, (hi.fromRows hq).range, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ he
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec,
        matFst_mul_rows] at he
      rw [hi' he]
    · rw [← mat_range_mul, matSnd_mul_rows, mat_range_eq_top]
      exact hq'
  · rintro ⟨S, h, h₁, h₂⟩
    obtain ⟨_, _, i, hi, hi', rfl⟩ := h.exists_mono
    rw [← mat_range_mul, mat_range_eq_top] at h₂
    refine .of_mono_epi ((Y.isHom_matFst X).comp hi) ?_ ((Y.isHom_matSnd X).comp hi) h₂
    intro v w he
    rw [← mulVec_mulVec, ← mulVec_mulVec] at he
    exact hi' (h₁ ⟨v, rfl⟩ ⟨w, rfl⟩ he)

namespace Subquotient

variable {U : RSys L J n} {V : RSys L J m}

/-- Transfer of generation data using only subobjects on the direct sum. -/
lemma transfer (h : U.Subquotient V)
    (h' : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    X.Subquotient Y := by
  obtain ⟨S, hS, h₁, h₂⟩ := subquotient_iff_relation.mp h
  exact subquotient_iff_relation.mpr ⟨S, h' S hS, h₁, h₂⟩

lemma of_gen (h : U.Subquotient V)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.Subquotient Y := by
  refine h.transfer fun S hS => hS.of_gen fun i => ?_
  obtain ⟨j, hx, hy⟩ := h' i
  exact ⟨j, by rw [sum_gen, sum_gen, hx, hy]⟩

lemma of_reads (h : U.Subquotient V)
    {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.Subquotient Y :=
  h.transfer fun _ hS => hS.of_reads (hY.sum hX)

end Subquotient

/-- Two matrices with a common source, jointly injective, are simultaneously morphisms
for some system on the source iff they are rational and the joint range is a subobject. -/
lemma exists_homs_iff {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    (hi : Injective (fromRows i q).mulVec) :
    (∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q) ↔
      IsRationalPoint ℚ i ∧ IsRationalPoint ℚ q ∧
        (Y.sum X).IsSub (fromRows i q).mulVecLin.range := by
  constructor
  · rintro ⟨_, hi, hq⟩
    exact ⟨hi.rat, hq.rat, (hi.fromRows hq).range⟩
  · rintro ⟨ri, rq, h⟩
    obtain ⟨Z, hZ⟩ := h.exists_domain (ri.fromRows rq) hi
    exact ⟨Z, isHom_fromRows_iff.mp hZ⟩

lemma transfer_roof {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    {U : RSys L J n} {V : RSys L J m} {R : RSys L J l}
    (hi : R.IsHom V i) (hi' : Injective i.mulVec) (hq : R.IsHom U q)
    (h : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    ∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q := by
  have hm : Injective (fromRows i q).mulVec :=
    minj_of_mul (A := matFst m n ℂ) (by rwa [matFst_mul_rows])
  exact (exists_homs_iff hm).mpr ⟨hi.rat, hq.rat, h _ (hi.fromRows hq).range⟩

/-- The graph criterion. -/
lemma isHom_iff_graph {f : Matrix m n ℂ} :
    X.IsHom Y f ↔ (X.sum Y).IsSub (fromRows (1 : Matrix n n ℂ) f).mulVecLin.range := by
  refine ⟨fun h => (X.isHom_id.fromRows h).range, fun h => ?_⟩
  obtain ⟨_, R, i, hi, _, he⟩ := h.exists_mono
  let g := matFst n m ℂ * i
  have hg : R.IsHom X g := (X.isHom_matFst Y).comp hi
  have hs : Surjective g.mulVec := by
    dsimp only [g]
    rw [← mat_range_eq_top, mat_range_mul, he,
      ← mat_range_mul, matFst_mul_rows, mat_range_eq_top]
    exact msurj_one
  have hf : f * g = matSnd n m ℂ * i := by
    dsimp only [g]
    obtain ⟨j, rfl⟩ := mat_range_lift he.le
    rw [← Matrix.mul_assoc (matFst n m ℂ), ← Matrix.mul_assoc (matSnd n m ℂ),
      matFst_mul_rows, matSnd_mul_rows, Matrix.one_mul]
  apply hg.cancel_right hs
  rw [hf]
  exact (X.isHom_matSnd Y).comp hi

end OAI.NumberTheory.Transcendence.Groups.RSys

end
end

-- OAI.NumberTheory.Transcendence.Groups.RSys.GoursatDefs
section

/-!
# Intersection of tensor subcategories: group side

Interfaces towards paper 1, common periods. See also `IntersectionDefs`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]

/-- The tensor subcategory generated by one object. -/
def Principal (X : RSys K I n) : Pred K I :=
  fun _ _ _ Y => Y.GeneratedBy X

/-- Having a tensor generator. -/
def Pred.SinglyGenerated (p : Pred K I) : Prop :=
  ∃ (n : FI) (X : RSys K I n), p = X.Principal

theorem singlyGenerated_principal (X : RSys K I n) : Pred.SinglyGenerated X.Principal :=
  ⟨.of n, X, rfl⟩

universe u

/-- The group on the joint system is the fiber product of the individual
groups over the group for the intersection category. -/
class Goursat : Prop where
  criterion {K : IntermediateField ℚ ℂ} {I : Type u} {n m : Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      (X : RSys K I n) (Y : RSys K I m) (a b) :
    glSum (a, b) ∈ (X.sum Y).group ↔
      ∀ ⦃r : Type⦄ [DecidableEq r] [Fintype r] ⦃Z : RSys K I r⦄,
        Z.GeneratedBy X → Z.GeneratedBy Y →
        ∃ c, glSum (a, c) ∈ (X.sum Z).group ∧ glSum (b, c) ∈ (Y.sum Z).group

  criterion_single {K : IntermediateField ℚ ℂ} {I : Type u} {n m r : Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq r] [Fintype r]
      {X : RSys K I n} {Y : RSys K I m} {Z : RSys K I r} :
    X.Principal ⊓ Y.Principal = Z.Principal → ∀ {a b},
      glSum (a, b) ∈ (X.sum Y).group ↔
        ∃ c, glSum (a, c) ∈ (X.sum Z).group ∧ glSum (b, c) ∈ (Y.sum Z).group

  singly_generated {K : IntermediateField ℚ ℂ} {I : Type u} {p q : Pred K I} :
    p.TensorClosed → q.SinglyGenerated → p ≤ q → p.SinglyGenerated

end OAI.NumberTheory.Transcendence.Groups.RSys

end
end

-- OAI.NumberTheory.Transcendence.Groups.RSys.Generated
section

/-!
# Systems generated by systems

Working concretely with the generated tensor subcategories.

* `tensorClosed_principal`, `Pred.TensorClosed.principal_le`.
* `GeneratedBy.trans`.
* `GeneratedBy.induction`, `GeneratedBy.induction_epi` (and construction helpers for
  `Pred.TensorClosed`). The latter principle only needs base case, unit, direct sums,
  tensor products, duals and surjective morphisms.
* `GeneratedBy.of_gen`, `GeneratedBy.of_reads` for transfer.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)

/-! ## The principal class -/

namespace GeneratedBy

lemma unit : (RSys.unit K I).GeneratedBy X :=
  ⟨.one, .refl _⟩

variable {X Y Z}

lemma sum (h : X.GeneratedBy Z) (h' : Y.GeneratedBy Z) :
    (X.sum Y).GeneratedBy Z :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := h'
  ⟨.plus e f, he.sum hf⟩

lemma tens (h : X.GeneratedBy Z) (h' : Y.GeneratedBy Z) :
    (X.tens Y).GeneratedBy Z :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := h'
  ⟨.tens e f, he.tens hf⟩

lemma dual (h : X.GeneratedBy Y) :
    X.dual.GeneratedBy Y :=
  let ⟨e, he⟩ := h
  ⟨.dual e, he.dual⟩

lemma subquotient (h : Y.GeneratedBy Z) (h' : X.Subquotient Y) :
    X.GeneratedBy Z :=
  let ⟨e, he⟩ := h
  ⟨e, h'.trans he⟩

end GeneratedBy

lemma tensorClosed_principal : X.Principal.TensorClosed where
  unit := GeneratedBy.unit X
  sum _ _ _ _ _ _ _ _ := GeneratedBy.sum
  tens _ _ _ _ _ _ _ _ := GeneratedBy.tens
  dual _ _ _ _ := GeneratedBy.dual
  subquotient _ _ _ _ _ _ _ _ := GeneratedBy.subquotient

lemma principal_apply : Y.Principal X ↔ X.GeneratedBy Y := Iff.rfl

lemma principal_self : X.Principal X := GeneratedBy.refl X

lemma eval_generatedBy (e : TensorExpr) : (X.eval e).GeneratedBy X :=
  ⟨e, .refl _⟩

lemma sum_generatedBy_iff :
    (X.sum Y).GeneratedBy Z ↔ X.GeneratedBy Z ∧ Y.GeneratedBy Z :=
  ⟨fun h => ⟨h.subquotient (X.subquotient_sum_left Y),
    h.subquotient (X.subquotient_sum_right Y)⟩,
    fun h => h.1.sum h.2⟩

variable {X Y Z W} {P Q : Pred K I}

lemma GeneratedBy.trans (h : X.GeneratedBy Y) (h' : Y.GeneratedBy Z) :
    X.GeneratedBy Z :=
  Z.tensorClosed_principal.generatedBy h' h

lemma GeneratedBy.eval (h : X.GeneratedBy Y) (e : TensorExpr) :
    (X.eval e).GeneratedBy Y :=
  (X.eval_generatedBy e).trans h

lemma Pred.TensorClosed.principal_le (h : P.TensorClosed) (hX : P X) :
    X.Principal ≤ P :=
  fun _ _ _ _ hY => h.generatedBy hX hY

lemma Pred.TensorClosed.principal_le_iff (h : P.TensorClosed) :
    X.Principal ≤ P ↔ P X :=
  ⟨fun h' => h' _ _ _ X X.principal_self, h.principal_le⟩

lemma GeneratedBy.principal_le (h : X.GeneratedBy Y) :
    X.Principal ≤ Y.Principal :=
  Y.tensorClosed_principal.principal_le h

lemma principal_le_principal :
    X.Principal ≤ Y.Principal ↔ X.GeneratedBy Y :=
  Y.tensorClosed_principal.principal_le_iff

lemma principal_eq_principal :
    X.Principal = Y.Principal ↔ X.GeneratedBy Y ∧ Y.GeneratedBy X :=
  le_antisymm_iff.trans (and_congr principal_le_principal principal_le_principal)

lemma Isomorphic.generatedBy (h : X.Isomorphic Y) :
    X.GeneratedBy Y :=
  h.subquotient.generatedBy

lemma Isomorphic.principal_eq (h : X.Isomorphic Y) : X.Principal = Y.Principal :=
  principal_eq_principal.mpr ⟨h.generatedBy, h.symm.generatedBy⟩

lemma Isomorphic.generatedBy_iff (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    X.GeneratedBy Z ↔ Y.GeneratedBy W := by
  simp only [← principal_le_principal, h.principal_eq, h'.principal_eq]

lemma principal_dual (X : RSys K I n) : X.dual.Principal = X.Principal :=
  principal_eq_principal.mpr
    ⟨(GeneratedBy.refl X).dual, (GeneratedBy.refl X.dual).dual⟩

lemma dual_generatedBy_iff : X.dual.GeneratedBy Y ↔ X.GeneratedBy Y :=
  ⟨fun h => h.dual, GeneratedBy.dual⟩

lemma generatedBy_dual_iff : X.GeneratedBy Y.dual ↔ X.GeneratedBy Y := by
  simp only [← principal_apply, principal_dual]

lemma principal_reindex (X : RSys K I n) (e : n ≃ m) :
    (X.reindex e).Principal = X.Principal :=
  (X.isomorphic_reindex e).symm.principal_eq

lemma GeneratedBy.reindex (h : X.GeneratedBy Y) (e : n ≃ l) :
    (X.reindex e).GeneratedBy Y :=
  h.subquotient (X.reindex_subquotient e)

/-! ## Predicates -/

namespace Pred

lemma generate_mono : Monotone (Generate (K := K) (I := I)) :=
  fun _ Q le => generate_le (le.trans (le_generate Q)) Q.tensorClosed_generate

lemma TensorClosed.generate_le_iff (h : Q.TensorClosed) :
    P.Generate ≤ Q ↔ P ≤ Q :=
  ⟨(le_generate P).trans, fun le => Pred.generate_le le h⟩

lemma TensorClosed.generate_eq (h : P.TensorClosed) : P.Generate = P :=
  le_antisymm (h.generate_le_iff.mpr le_rfl) (le_generate P)

lemma generate_generate (P : Pred K I) : P.Generate.Generate = P.Generate :=
  P.tensorClosed_generate.generate_eq

lemma generate_bot : Generate (⊥ : Pred K I) = (unit K I).Principal :=
  le_antisymm (generate_le bot_le (tensorClosed_principal _))
    ((tensorClosed_generate _).principal_le Generate.unit)

lemma apply_le (h : P ≤ Q) (hX : P X) : Q X :=
  h _ _ _ _ hX

lemma inf_iff : (P ⊓ Q) X ↔ P X ∧ Q X := Iff.rfl

lemma sup_iff : (P ⊔ Q) X ↔ P X ∨ Q X := Iff.rfl

variable {α : Sort*} (p : α → Pred K I) (X)

lemma iInf_iff : (⨅ i, p i) X ↔ ∀ i, p i X := by
  simp only [iInf_apply, iInf_Prop_eq]

lemma iSup_iff : (⨆ i, p i) X ↔ ∃ i, p i X := by
  simp only [iSup_apply, iSup_Prop_eq]

variable {X p}

lemma tensorClosed_iff_generate_le : P.TensorClosed ↔ P.Generate ≤ P :=
  ⟨fun h => h.generate_eq.le, fun h =>
    (le_antisymm h (le_generate _)) ▸ P.tensorClosed_generate⟩

lemma TensorClosed.inf (h : P.TensorClosed) (h' : Q.TensorClosed) :
    (P ⊓ Q).TensorClosed :=
  tensorClosed_iff_generate_le.mpr
    (le_inf (generate_le inf_le_left h) (generate_le inf_le_right h'))

lemma tensorClosed_iInf (h : ∀ i, (p i).TensorClosed) :
    (⨅ i, p i).TensorClosed :=
  tensorClosed_iff_generate_le.mpr (le_iInf fun i => generate_le (iInf_le p i) (h i))

lemma tensorClosed_top : TensorClosed (⊤ : Pred K I) :=
  tensorClosed_iff_generate_le.mpr le_top

lemma exists_both_of_directed (h : Directed (· ≤ ·) p)
    (hx : (⨆ i, p i) X) (hy : (⨆ i, p i) Y) :
    ∃ i, p i X ∧ p i Y := by
  obtain ⟨i, hi⟩ := (iSup_iff _ _).mp hx
  obtain ⟨j, hj⟩ := (iSup_iff _ _).mp hy
  obtain ⟨k, hik, hjk⟩ := h i j
  exact ⟨k, apply_le hik hi, apply_le hjk hj⟩

lemma tensorClosed_iSup_of_directed [Nonempty α] (h : ∀ i, (p i).TensorClosed)
    (hd : Directed (· ≤ ·) p) :
    (⨆ i, p i).TensorClosed where
  unit := (iSup_iff _ _).mpr ⟨Classical.arbitrary α, (h _).unit⟩
  sum _ _ _ _ _ _ _ _ hx hy := by
    obtain ⟨i, hx', hy'⟩ := exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).sum hx' hy')
  tens _ _ _ _ _ _ _ _ hx hy := by
    obtain ⟨i, hx', hy'⟩ := exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).tens hx' hy')
  dual _ _ _ _ hx := by
    obtain ⟨i, hx'⟩ := (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).dual hx')
  subquotient _ _ _ _ _ _ _ _ hx he := by
    obtain ⟨i, hx'⟩ := (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).subquotient hx' he)

lemma generate_iSup_of_directed [Nonempty α] (hd : Directed (· ≤ ·) p) :
    (⨆ i, p i).Generate = ⨆ i, (p i).Generate := by
  apply le_antisymm _ (iSup_le (fun i => generate_mono (le_iSup p i)))
  apply generate_le (iSup_mono fun i => le_generate _)
  apply tensorClosed_iSup_of_directed (fun i => tensorClosed_generate _)
  intro i j
  obtain ⟨k, hik, hjk⟩ := hd i j
  exact ⟨k, generate_mono hik, generate_mono hjk⟩

namespace TensorClosed

lemma mono (h : P.TensorClosed) (hy : P Y) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hi : Injective f.mulVec) : P X :=
  h.subquotient hy (.of_mono hf hi)

lemma epi (h : P.TensorClosed) (hx : P X) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hs : Surjective f.mulVec) : P Y :=
  h.subquotient hx (.of_epi hf hs)

lemma iso (h : P.TensorClosed) (hx : P X) (e : X.Isomorphic Y) : P Y :=
  h.subquotient hx e.symm.subquotient

lemma iso_iff (h : P.TensorClosed) (e : X.Isomorphic Y) : P X ↔ P Y :=
  ⟨fun hx => h.iso hx e, fun hy => h.iso hy e.symm⟩

lemma dual_iff (h : P.TensorClosed) : P X.dual ↔ P X :=
  ⟨fun hx => h.dual hx, fun hx => h.dual hx⟩

lemma sum_iff (h : P.TensorClosed) : P (X.sum Y) ↔ P X ∧ P Y :=
  ⟨fun hxy => ⟨h.subquotient hxy (X.subquotient_sum_left Y),
    h.subquotient hxy (X.subquotient_sum_right Y)⟩,
    fun hxy => h.sum hxy.1 hxy.2⟩

end TensorClosed

lemma TensorClosed.of_epi (unit : P (RSys.unit K I))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.tens B))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄, P A → P A.dual)
    (epi : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄,
      P A → A.IsHom B f → Surjective f.mulVec → P B) :
    P.TensorClosed where
  unit := unit
  sum := sum
  tens := tens
  dual := dual
  subquotient _ _ _ _ _ _ _ _ hy h := by
    obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
    exact epi (dual (epi (dual hy) hi.dual (msurj_transpose.mpr hi'))) hq hq'

lemma TensorClosed.of_mono (unit : P (RSys.unit K I))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.tens B))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄, P A → P A.dual)
    (mono : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄,
      P B → A.IsHom B f → Injective f.mulVec → P A) :
    P.TensorClosed :=
  .of_epi unit sum tens dual <| by
    intro _ _ _ _ _ _ _ _ _ hx hf hs
    exact dual (mono (dual hx) hf.dual (minj_transpose.mpr hs))

end Pred

/-! ## Induction -/

namespace GeneratedBy

variable {motive : ∀ {a : Type} [DecidableEq a] [Fintype a] (A : RSys K I a),
  A.GeneratedBy Y → Prop}
variable
    (base : motive Y (.refl _))
    (unit : motive (RSys.unit K I) (.unit _))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : A.GeneratedBy Y) (k : B.GeneratedBy Y),
      motive A h → motive B k → motive (A.sum B) (h.sum k))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : A.GeneratedBy Y) (k : B.GeneratedBy Y),
      motive A h → motive B k → motive (A.tens B) (h.tens k))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄
      (h : A.GeneratedBy Y),
      motive A h → motive A.dual h.dual)

include base unit sum tens dual

lemma induction
    (subquotient : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : B.GeneratedBy Y) (k : A.Subquotient B),
      motive B h → motive A (h.subquotient k))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  suffices aux : ∀ e : TensorExpr, motive (Y.eval e) (Y.eval_generatedBy e) by
    obtain ⟨e, he⟩ := h
    exact subquotient _ he (aux e)
  intro e
  induction e with
  | x => exact base
  | one => exact unit
  | plus _ _ ih jh => exact sum _ _ ih jh
  | tens _ _ ih jh => exact tens _ _ ih jh
  | dual _ ih => exact dual _ ih

lemma induction_epi
    (epi : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄
      (h : A.GeneratedBy Y) (hf : A.IsHom B f) (hs : Surjective f.mulVec),
      motive A h → motive B (h.subquotient (.of_epi hf hs)))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  refine GeneratedBy.induction base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ h k ih
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := k
  exact epi _ hq hq' (dual _ (epi _ hi.dual (msurj_transpose.mpr hi') (dual h ih)))

lemma induction_mono
    (mono : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄
      (h : B.GeneratedBy Y) (hf : A.IsHom B f) (hi : Injective f.mulVec),
      motive B h → motive A (h.subquotient (.of_mono hf hi)))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  refine induction_epi base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ _ h hf hs ih
  exact dual _ (mono _ hf.dual (minj_transpose.mpr hs) (dual h ih))

end GeneratedBy

/-! ## Joins -/

lemma principal_sum (X : RSys K I n) (Y : RSys K I m) :
    (X.sum Y).Principal = Pred.Generate (X.Principal ⊔ Y.Principal) :=
  le_antisymm
    ((Pred.tensorClosed_generate _).principal_le (.sum
      (.of (Or.inl X.principal_self)) (.of (Or.inr Y.principal_self))))
    (Pred.generate_le
      (sup_le (X.generatedBy_sum_left Y).principal_le (X.generatedBy_sum_right Y).principal_le)
      (tensorClosed_principal _))

lemma Pred.SinglyGenerated.tensorClosed (h : P.SinglyGenerated) : P.TensorClosed := by
  obtain ⟨_, _, rfl⟩ := h
  exact tensorClosed_principal _

lemma Pred.SinglyGenerated.generate_sup (h : P.SinglyGenerated) (h' : Q.SinglyGenerated) :
    (Pred.Generate (P ⊔ Q)).SinglyGenerated := by
  obtain ⟨_, X, rfl⟩ := h
  obtain ⟨_, Y, rfl⟩ := h'
  rw [← principal_sum]
  exact singlyGenerated_principal _

/-! ## Transfer -/

namespace GeneratedBy

variable {U : RSys L J n} {V : RSys L J m}

lemma transfer (h : U.GeneratedBy V)
    (h' : ∀ e S, ((V.eval e).sum U).IsSub S → ((Y.eval e).sum X).IsSub S) :
    X.GeneratedBy Y :=
  let ⟨e, he⟩ := h
  ⟨e, he.transfer (h' e)⟩

lemma of_gen (h : U.GeneratedBy V)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.GeneratedBy Y := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, he.of_gen fun i => ?_⟩
  obtain ⟨j, hx, hy⟩ := h' i
  exact ⟨j, hx, by rw [eval_gen, eval_gen, hy]⟩

lemma of_reads (h : U.GeneratedBy V)
    {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.GeneratedBy Y :=
  h.transfer fun e _ hS => hS.of_reads ((hY.eval e).sum hX)

end GeneratedBy

end OAI.NumberTheory.Transcendence.Groups.RSys

end
end

-- OAI.NumberTheory.Transcendence.Curves.Integrals.Systems
section

/-!
# Path systems

Path comparisons commute with restriction and algebraic pushforward;
they assemble into systems generated by the special case of covers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Matrix Groups Drive

variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {ι : Type} [DecidableEq ι] [Fintype ι] {A : Type} [CommRing A] [Algebra K A] {α : Type}

namespace PathFrame

theorem connected (F : PathFrame K A α) : ConnectedSpace (Sol (algebraMap K ℂ) A) :=
  F.b.connectedOfPt F.xc

theorem exists_frame [SmoothCurve K A] [ConnectedSpace (Sol (algebraMap K ℂ) A)]
    [FreeCurve] [Perfect] (x y : Sol (RingHom.id K) A) :
    ∃ α : Type, Finite α ∧ ∃ F : PathFrame K A α, F.x = x ∧ F.y = y := by
  obtain ⟨α, _, ⟨b⟩⟩ := FreeCurve.exists_basis A (algebraMap K ℂ)
  obtain ⟨ω, hω⟩ := b.exists_isFormBasis
  exact ⟨α, inferInstance, ⟨x, y, b, ω, hω⟩, rfl, rfl⟩

open scoped TensorProduct
open KaehlerDifferential

def baseChange (F : PathFrame K A α) (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    PathFrame L (L ⊗[K] A) α :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { x := Sol.extendTensor (σ := .id L) (F.x.extend (algebraMap K L))
    y := Sol.extendTensor (σ := .id L) (F.y.extend (algebraMap K L))
    b := F.b.comapHomeo (Sol.tensorHomeomorph (σ := algebraMap L ℂ) (R := K) (A := A))
    ω := _
    basis := F.basis.tensor L }

private theorem point_eq (h : K ≤ L) (x : Sol (RingHom.id K) A) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let y : Sol (RingHom.id L) (L ⊗[K] A) :=
      Sol.extendTensor (σ := .id L) (x.extend (algebraMap K L))
    Sol.tensorHomeomorph (y.extend (algebraMap L ℂ)) =
      x.extend ((algebraMap L ℂ).comp (algebraMap K L)) := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  dsimp only
  apply Sol.ext; intro a
  change algebraMap L ℂ (Sol.extendTensor (R := K) (A := A) (σ := .id L)
    (x.extend (algebraMap K L)) (1 ⊗ₜ[K] a)) = _
  rw [Sol.extendTensor_tmul, map_one, one_mul]
  rfl

variable [Finite α] [DecidableEq α] (F : PathFrame K A α)
variable [NumberField K] [SmoothCurve K A]

theorem continuous_gal [ProGalois] (j : ℕ) : Continuous (F.vertex j).gal :=
  F.b.continuous_gal ..

open Series

private theorem vertex_eq [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] [Algebra K L] {B : Type} [CommRing B]
    [Algebra K B] [Algebra L B] [IsScalarTower K L B] [SmoothCurve L B]
    (h : K ≤ L) (G : PathFrame L B α)
    (f : A →ₐ[K] B) (e : Sol (algebraMap L ℂ) B ≃ₜ Sol (algebraMap K ℂ) A)
    (he : ∀ x a, e x a = x (f a))
    (hb : G.b = F.b.comapHomeo e) (hw : G.ω = fun i => omegaMapTo L f (F.ω i))
    (hx : e G.xc = F.xc) (hy : e G.yc = F.yc)
    (j : ℕ) :
    G.vertex j = (F.vertex j).baseChange h := by
  apply Vertex.ext
  · rw [vertex_P, hb, hw, F.b.compGL_comapHomeo F.basis f e he, hx, hy]
    rfl
  · apply MonoidHom.ext; intro τ
    let τ' := Subgroup.inclusion (GK_antitone h) τ
    have hp : G.b.push ZHat j F.b e G.xc G.yc = LinearMap.id := by
      rw [hb, F.b.comapHomeo_push]
    have := G.b.gal_natural j G.x G.y F.b F.x F.y f.toRingHom
      (f := (e : C(_, _))) he hx hy τ τ' rfl
    rw [hp, toMatrix_id, one_mul, mul_one] at this
    exact Units.ext this.symm

theorem vertex_baseChange [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] (h : K ≤ L) (j : ℕ) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    (F.baseChange h).vertex j = (F.vertex j).baseChange h := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let G : PathFrame L (L ⊗[K] A) α := F.baseChange h
  let e : Sol (algebraMap L ℂ) (L ⊗[K] A) ≃ₜ Sol (algebraMap K ℂ) A :=
    Sol.tensorHomeomorph
  let f : A →ₐ[K] (L ⊗[K] A) := Algebra.TensorProduct.includeRight
  refine F.vertex_eq h G f e (fun _ _ => rfl) rfl ?_
    (point_eq h F.x) (point_eq h F.y) j
  dsimp only [G, baseChange, f]

variable {B β : Type} [Finite β] [DecidableEq β] [CommRing B] [Algebra K B]
  [SmoothCurve K B] (G : PathFrame K B β)

theorem isHom_push [CurveTopo] [Perfect] [ProGalois]
    (f : B →ₐ[K] A)
    (g : C(Sol (algebraMap K ℂ) A, Sol (algebraMap K ℂ) B))
    (hg : ∀ x b, g x b = x (f b))
    (hx : g F.xc = G.xc) (hy : g F.yc = G.yc)
    (j : ℕ) (S : Set Nat.Primes) :
    (F.sys j S).IsHom (G.sys j S) (toMatrix (F.b.push ℂ j G.b g F.xc F.yc)) := by
  have P {R : Type} [CommRing R] (φ : R →+* ℂ) :
      (toMatrix (F.b.push R j G.b g F.xc F.yc)).map φ =
        toMatrix (F.b.push ℂ j G.b g F.xc F.yc) := by
    rw [toMatrix_map_iff]
    exact F.b.map_push G.b g φ _ _
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_, P (algebraMap ℚ ℂ)⟩
  · obtain ⟨D, hD⟩ := F.b.compGL_push (x := F.xc) (y := F.yc) G.b F.basis G.basis j f g hg
      (fun a => ⟨F.x a, rfl⟩) (fun a => ⟨F.y a, rfl⟩)
    rw [hx, hy] at hD
    rw [RSys.dR, sys, sys, Vertex.sys_P, Vertex.sys_P,
      vertex_P, vertex_P, ← hD, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    exact (isRationalPoint_matrix_iff_range.mpr ⟨D, rfl⟩).weaken (nf_le_qbar K)
  · intro i
    letI : Fact (Nat.Prime (i.1.val.val)) := ⟨i.1.val.property⟩
    let σ := (@Arith.Local.stdEmbInt i.1.val.val ⟨i.1.val.property⟩).comp (ZHat.proj i.1.val)
    have := congrArg (fun M => M.map σ) (F.b.gal_natural j F.x F.y G.b G.x G.y f.toRingHom
      (f := g) hg hx hy i.2 i.2 rfl)
    rw [Matrix.map_mul, Matrix.map_mul, P] at this
    exact this.symm

end PathFrame

variable {X : RSys qbar (↥S × ↥(GK K)) ι}
variable [NumberField K] [CurveTopo] [Perfect]

theorem PathGenerated.matrixField_le [IteratedComparison] (h : PathGenerated X) :
    matrixField qbar X.P ≤ periodField :=
  RSys.Pred.generate_le (by
    rintro _ _ _ _ ⟨F, j⟩
    rw [matrixField_le_iff]
    exact F.b.compGL_period F.basis j (F.x.algebraic_extend _) (F.y.algebraic_extend _))
    (RSys.tensorClosed_matrixField_le periodField) _ _ _ X h

variable [ProGalois]

theorem PathGenerated.restrict [NumberField L] (p : PathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PathGenerated (sysRestrict h t X) := by
  refine RSys.Pred.Generate.restrict p le_rfl _ ?_
  rintro _ _ _ _ ⟨F, j⟩
  rw [PathFrame.sys, ← Vertex.baseChange_sys, ← PathFrame.vertex_baseChange]
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact (F.baseChange h).pathGenerated _ _

theorem PathGenerated.base [NumberField L] (p : PathGenerated X) (h : K ≤ L) :
    PathGenerated (sysBase h X) :=
  p.restrict _ _

section
variable [Shrinking] [FreeCurve]

theorem PathFrame.subquotient_cover [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F : PathFrame K A α) :
    ∃ (D : Line K) (B : Cover D) (β : Type) (_ : Finite β) (_ : DecidableEq β)
      (G : PathFrame K B β), ∀ j S, (F.sys j S).Subquotient (G.sys j S) := by
  classical
  obtain ⟨P, hP⟩ := Shrinking.rational {F.x, F.y}
  have hx : IsUnit (F.x P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have hy : IsUnit (F.y P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have := (P.connected_iff _).mpr F.connected
  obtain ⟨β, _, G, hGx, hGy⟩ := exists_frame
    (F.x.liftAway P.B P.s hx) (F.y.liftAway P.B P.s hy)
  refine ⟨P.L, P.B, β, inferInstance, inferInstance, G, fun j S => ?_⟩
  refine .of_epi (G.isHom_push F (IsScalarTower.toAlgHom K A P.B)
    (Sol.restrictC A) (fun _ _ => rfl) ?_ ?_ j S) ?_
  · change ((G.x.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGx, Sol.restrict_liftAway]
  · change ((G.y.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGy, Sol.restrict_liftAway]
  · rintro v
    obtain ⟨w, rfl⟩ := Series.coeffEquiv.surjective v
    obtain ⟨u, rfl⟩ := G.b.push_surjective F.b _ G.xc G.yc (P.surjective_path _ _ _) w
    exact ⟨u.coeff, Series.toMatrix_mulVec ..⟩

theorem pathGenerated_le (p : RSys.Pred qbar (↥S × ↥(GK K))) (hp : p.TensorClosed)
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, p (G.sys j S)) :
    PathGenerated ≤ p := by
  apply RSys.Pred.generate_le _ hp
  rintro _ _ _ _ ⟨F, j⟩
  obtain ⟨D, B, β, _, _, G, h⟩ := F.subquotient_cover
  exact hp.subquotient (hcov ..) (h j S)

theorem PathGenerated.exists_vertex (h : PathGenerated X)
    (W : ∀ {n : Type} [DecidableEq n] [Fintype n], Vertex K n → Prop)
    (h0 : ∃ (n : FI) (V : Vertex K n), W V)
    (hs : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {V : Vertex K n} {U : Vertex K m}, W V → W U → W (V.sum U))
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, W (G.vertex j)) :
    ∃ (n : FI) (V : Vertex K n), W V ∧ X.GeneratedBy (V.sys S) := by
  let I := Σ n : FI, {V : Vertex K n // W V}
  let u (i : I) := (i.2.val.sys S).Principal
  have : Nonempty I := by obtain ⟨n, V, hV⟩ := h0; exact ⟨⟨n, V, hV⟩⟩
  have cl : (⨆ i, u i).TensorClosed := by
    apply RSys.Pred.tensorClosed_iSup_of_directed (fun _ => RSys.tensorClosed_principal _)
    rintro ⟨n, V, hV⟩ ⟨m, U, hU⟩
    use ⟨⟨_⟩, V.sum U, hs hV hU⟩
    change (V.sys S).Principal ≤ ((V.sum U).sys S).Principal ∧
      (U.sys S).Principal ≤ ((V.sum U).sys S).Principal
    rw [Vertex.sum_sys]
    obtain ⟨a, b⟩ := (RSys.sum_generatedBy_iff (V.sys S) (U.sys S) _).mp (.refl _)
    exact ⟨a.principal_le, b.principal_le⟩
  have cov : PathGenerated ≤ ⨆ i, u i := by
    refine pathGenerated_le _ cl ?_
    intro D B β _ _ G j
    rw [RSys.Pred.iSup_iff]
    exact ⟨⟨⟨_⟩, G.vertex j, hcov ..⟩, RSys.GeneratedBy.refl _⟩
  obtain ⟨⟨n, V, hV⟩, e⟩ := (RSys.Pred.iSup_iff _ _).mp (cov _ _ _ X h)
  exact ⟨n, V, hV, e⟩

theorem PathGenerated.exists_ready (h : PathGenerated X)
    (Q : Prop) [CoverReady Q] [Closure] (hK : Dense (K : Set ℂ)) :
    ∃ (n : FI) (V : Vertex K n),
      Continuous V.gal ∧ V.Ready Q ∧ X.GeneratedBy (V.sys S) := by
  simp only [← and_assoc]
  refine h.exists_vertex (fun V => Continuous V.gal ∧ V.Ready Q) ?_ ?_ ?_
  · exact ⟨⟨Empty⟩, Vertex.unit K _, continuous_const, Closure.empty _⟩
  · rintro n m _ _ _ _ _ _ ⟨hV, h⟩ ⟨hU, g⟩
    exact ⟨Vertex.continuous_gal_sum hV hU, h.sum g⟩
  · intro D B β _ _ G j
    exact ⟨G.continuous_gal _, CoverReady.ready hK B G _⟩

end

set_option maxHeartbeats 2000000 in
theorem tensorClosed_potentialPathGenerated :
    RSys.Pred.TensorClosed (PotentialPathGenerated (K := K) (S := S)) where
  unit := PathGenerated.potential .unit
  sum := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).sum (q.base le_sup_right)⟩
  tens := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).tens (q.base le_sup_right)⟩
  dual := by
    rintro _ _ _ _ ⟨L, _, h, p⟩
    exact ⟨L, inferInstance, h, p.dual⟩
  subquotient := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ g
    exact ⟨L, inferInstance, h, p.subquotient (g.restrict le_rfl _)⟩

omit [NumberField K] in
theorem PotentialPathGenerated.restrict [NumberField L] (p : PotentialPathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PotentialPathGenerated (sysRestrict h t X) := by
  obtain ⟨M, _, g, p⟩ := p
  exact ⟨L ⊔ M, inferInstance, le_sup_left, PathGenerated.restrict p le_sup_right t⟩

/-- To generate X after field extension, it suffices to hit vectors spanning it,
even allowing varying fields. -/
theorem PotentialPathGenerated.of_span (h : ∀ W : Submodule ℂ (ι → ℂ), W ≠ ⊤ →
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
      (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y ∧ Y.IsHom (sysBase h X) f ∧ ¬ f.mulVecLin.range ≤ W) :
    PotentialPathGenerated X := by
  suffices hh : ∀ W : Submodule ℂ (ι → ℂ),
      ∀ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
        (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y → Y.IsHom (sysBase h X) f → f.mulVecLin.range = W →
        PotentialPathGenerated X from
    hh _ K inferInstance le_rfl ⟨_⟩ _ 0 .unit (RSys.isHom_zero ..) rfl
  intro W
  induction W using (show WellFounded (fun a b : Submodule ℂ (ι → ℂ) => b < a) from wellFounded_gt).induction with
  | h W ih =>
    rintro M _ p n Y f hY hf rfl
    by_cases e : f.mulVecLin.range = ⊤
    · exact ⟨M, inferInstance, p, hY.subquotient (.of_epi hf (LinearMap.range_eq_top.mp e))⟩
    obtain ⟨N, _, q, m, Z, g, hZ, hg, hg'⟩ := h _ e
    let a : M ≤ M ⊔ N := le_sup_left
    let b : N ≤ M ⊔ N := le_sup_right
    have hf' : (sysBase a Y).IsHom (sysBase (p.trans a) X) f :=
      hf.restrict le_rfl _
    have hg'' : (sysBase b Z).IsHom (sysBase (p.trans a) X) g :=
      hg.restrict le_rfl _
    refine ih _ ?_ (M ⊔ N) inferInstance (p.trans a) ⟨n ⊕ m⟩
      ((sysBase a Y).sum (sysBase b Z)) (fromCols f g)
      ((hY.base a).sum (hZ.base b)) (hf'.fromCols hg'') rfl
    change f.mulVecLin.range < (fromCols f g).mulVecLin.range
    rw [lt_iff_le_not_ge]
    constructor
    · rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim x 0, by simp⟩
    · intro e
      refine hg' (le_trans ?_ e)
      rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim 0 x, by simp⟩

end OAI.NumberTheory.Transcendence.Curves

end
end
end
