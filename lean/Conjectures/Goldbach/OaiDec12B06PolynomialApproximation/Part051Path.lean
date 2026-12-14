import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part111Cyclic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part095Systems
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part069Connectivity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part077Period
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part054Tile
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part027ComparisonPower
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part040Spec

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Armory.Defs
section

/-!
# Arms (paper 6)

Interface between the curve-theoretic source of comparisons, the loop gate, and
the arithmetic exchange proof. An `Arm` is a comparison equipped with a family
of elementary loop actions, and additional modular data for transporting
sheet labels across embeddings.

Ultimately we need comparisons assembled by tensor products and sums. They
have loop actions coming from *a single factor each*, embedded in a bigger
matrix space; simultaneously we embed the modular position groups. To permit
a loop-gate proof independent of the precise details of the assembly, we give
the notion `Repeat` and ask for the gate for a primitive loop uniformly for
every `Repeat`.

Every construction, including the modular data, is made over a single base
number field `K`, enlarged at the outset to contain the fields for all the
relevant curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open NumberField Arith
open scoped Matrix

/-! ## Repetition of an action -/

section
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Expand a matrix action faithfully, using individual entries and constants.
Think of repeating the action in several blocks, and identity on the rest.
We ask separately for the few relevant properties, to simplify composition.
Index sets `n m` are graded by `a b`. -/
structure Repeat (a : n → ℕ) (b : m → ℕ) where
  /-- Lift the action to the larger space. -/
  lift : ∀ {R : Type} [CommRing R], Matrix n n R → Matrix m m R
  /-- Each entry either agrees with the identity matrix, or copies an entry. -/
  entry (i j : m) :
    (∀ {R : Type} [CommRing R] (M : Matrix n n R), lift M i j = (1 : Matrix m m R) i j) ∨
    (∃ k l, ∀ {R : Type} [CommRing R] (M : Matrix n n R), lift M i j = M k l)
  lift_one {R : Type} [CommRing R] : lift (1 : Matrix n n R) = 1
  lift_mul {R : Type} [CommRing R] (M N : Matrix n n R) : lift (M * N) = lift M * lift N
  lift_injective {R : Type} [CommRing R] : Function.Injective (lift (R := R))
  lift_tri {R : Type} [CommRing R] {M : Matrix n n R} :
    M.BlockUnitriangular a → (lift M).BlockUnitriangular b

namespace Repeat

variable {a : n → ℕ} {b : m → ℕ} (r : Repeat a b) {R S : Type} [CommRing R] [CommRing S]

@[simp] alias projbpi15p0 := lift_one

lemma lift_map (M : Matrix n n R) {F : Type*} [FunLike F R S] [ZeroHomClass F R S]
    [OneHomClass F R S] (f : F) :
    r.lift (M.map f) = (r.lift M).map f := by
  ext i j
  rw [Matrix.map_apply]
  obtain h|⟨k,l,h⟩ := r.entry i j
  · rw [h, h, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  · rw [h, h, Matrix.map_apply]

def liftHom : Matrix n n R →* Matrix m m R where
  toFun := r.lift
  map_one' := r.lift_one
  map_mul' := r.lift_mul

lemma isUnit_lift {M : Matrix n n R} (h : IsUnit M) : IsUnit (r.lift M) :=
  h.map r.liftHom

lemma lift_inv {M : Matrix n n R} (h : IsUnit M) : r.lift M⁻¹ = (r.lift M)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← r.lift_mul, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp h), r.lift_one]

/-- Group embedding. -/
def liftGL : GL n R →* GL m R := Units.map r.liftHom

@[simp] lemma coe_liftGL (M : GL n R) :
    (r.liftGL M : Matrix m m R) = r.lift (M : Matrix n n R) := rfl

lemma liftGL_injective : Function.Injective (r.liftGL (R := R)) := by
  intro x y h
  replace h := congrArg (fun z : GL m R => (z : Matrix m m R)) h
  exact Units.ext (r.lift_injective h)

end Repeat
end

/-! ## Arms -/

variable (K n : Type) [Field K] [Fintype n] [DecidableEq n]

/-- Loop armament on a comparison. The orbit span under words lets the exchange
synthesize arbitrary integral phase translations; the unit vectors alone
would not in general span. The underlying action notion is matrix-theoretic:
no algebra structure or Hopf operations are required. -/
structure Arm where
  cmp : Comparison K n
  /-- Reverse length grading (so loops act strictly upper-unitriangular). -/
  grade : n → ℕ
  tri (v) : (cmp.mat v).BlockTriangular grade
  /-- Each archimedean place has a collection of elementary loops (integer matrices). -/
  loop : InfinitePlace K → Set (Matrix n n ℤ)
  loop_tri {v g} : g ∈ loop v → g.BlockUnitriangular grade
  loop_inv {v g} : g ∈ loop v → g⁻¹ ∈ loop v
  /-- Modular orientation from the high embedding (taken as inclusion, over v)
  to the low σ; only used for σ fixing i. -/
  orient (v : InfinitePlace K) (σ : qbar →+* ℂ) (t : ℕ) [NeZero t] :
    Matrix n n (ZMod t)
  orient_unit (v σ t) [NeZero t] : IsUnit (orient v σ t)
  orient_high (v t) [NeZero t] : orient v (algebraMap qbar ℂ) t = 1
  /-- A set of unit vectors. -/
  units : Set (n → ℤ)
  fixed {a} : a ∈ units → ∀ v, cmp.mat v *ᵥ (fun j => (a j : ℂ)) = fun j => (a j : ℂ)
  orient_fixed {a} : a ∈ units → ∀ v σ t [NeZero t],
    orient v σ t *ᵥ (fun j => (a j : ZMod t)) = fun j => (a j : ZMod t)
  /-- Span under loop words, integrally. We allow the loop set to be empty
  (useful to realize trivial comparisons). -/
  span (v) : Submodule.span ℤ {x : n → ℤ |
      ∃ l : List (Matrix n n ℤ), (∀ g ∈ l, g ∈ loop v) ∧
      ∃ a ∈ units, l.prod *ᵥ a = x} = ⊤

variable {K n} {m : Type} [Fintype m] [DecidableEq m]

/-- A repetition respecting comparison of matrix actions and orientation. -/
structure ArmRepeat (A : Arm K n) (B : Arm K m) extends Repeat A.grade B.grade where
  lift_cmp (v M) : lift (A.cmp.mat v * M * (A.cmp.mat v)⁻¹) =
    B.cmp.mat v * lift M * (B.cmp.mat v)⁻¹
  /-- Transporting low sheet labels back to the high frame commutes with lifting. -/
  lift_orient (v σ t) [NeZero t] (M) :
    lift ((A.orient v σ t)⁻¹ * M * A.orient v σ t) =
      (B.orient v σ t)⁻¹ * lift M * B.orient v σ t

lemma Arm.conj_tri (A : Arm K n) (v : InfinitePlace K) {M : Matrix n n ℂ}
    (h : M.BlockUnitriangular A.grade) :
    (A.cmp.mat v * M * (A.cmp.mat v)⁻¹).BlockUnitriangular A.grade :=
  h.conj (A.tri v) (A.cmp.unit v)

/-- Class of primitive arms (possibly depending on base field and orientation). -/
structure ArmClass where
  mem : ∀ {K : Type} [Field K] [NumberField K], RootI K →
        ∀ {n : Type} [Fintype n] [DecidableEq n], Arm K n → Prop

def ArmClass.Le (P Q : ArmClass) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {i : RootI K}
    {n : Type} [Fintype n] [DecidableEq n] {A : Arm K n},
    P.mem i A → Q.mem i A

variable [NumberField K]

/-- Each loop action is obtained from a primitive action by repetition.
Phrasing the assemblage condition this way hides the construction tree. -/
def Arm.Lifted (A : Arm K n) (P : ArmClass) (i : RootI K) : Prop :=
  ∀ ⦃v g⦄, g ∈ A.loop v →
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d)
      (B : Arm K d) (_ : P.mem i B) (r : ArmRepeat B A),
      ∃ g' ∈ B.loop v, r.lift g' = g

/-- Archimedean entry field, including base-field scalars. -/
def Comparison.entryField (c : Comparison K n) (i : RootI K) (v : InfinitePlace K) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range (i.embedding v) ∪ {z | ∃ k l, c.mat v k l = z})

/-- A primitive complex value captured uniformly: there is a number field
`k ⊆ ℂ` such that whenever the embedding under consideration includes `k`
in its image, some primitive arm has that value in its entry field.
For curves we can work over this single `k`, pulling back the indexing
of comparisons along the field embedding rather than geometrically base-changing. -/
def Generates (P : ArmClass) (z : ℂ) : Prop :=
  ∃ k : IntermediateField ℚ ℂ, NumberField k ∧
    ∀ (K : Type) [Field K] [NumberField K] (i : RootI K) (v : InfinitePlace K)
      (f : k →+* K), (∀ x, i.embedding v (f x) = (x : ℂ)) →
      ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d)
        (A : Arm K d), P.mem i A ∧ z ∈ A.cmp.entryField i v

omit [DecidableEq n] in
lemma Comparison.entry_mem (c : Comparison K n) (i : RootI K) (v : InfinitePlace K) (k l : n) :
    c.mat v k l ∈ c.entryField i v :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨k,l,rfl⟩)

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Armory.ArcPrimitives
section

/-!
# Arc primitives (paper 6)

Primitive comparisons with the arc property for their loops.
`ArcPrimitivesGenerate` is the target for the geometric source
of these comparisons.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open NumberField Arith Arc Matrix

variable {K : Type} [Field K] [NumberField K]
variable {d : Type} [Fintype d] [DecidableEq d]
variable (i : RootI K) (A : Arm K d) (v : InfinitePlace K)

namespace Arm

def embedded : IntermediateField ℚ ℂ :=
  (i.embedding v).toRatAlgHom.fieldRange

instance : NumberField (embedded i v) :=
  .of_ringEquiv K _ (AlgEquiv.ofInjective _ (i.embedding v).toRatAlgHom.injective).toRingEquiv

def endpoint : Endpoint d where
  period σ := (A.cmp.unit (i.move v (emb σ))).unit
  orient σ n _ := (A.orient_unit v (emb σ) n).unit

def transition (g : GL d ℤ) : Transition d where
  K := embedded i v
  valid σ := RootI.Good (emb σ)
  grade := A.grade
  src := A.endpoint i v
  dst := A.endpoint i v
  delta := 0
  target := g
  moves σ := {g' | g'.val ∈ A.loop (i.move v (emb σ))}

variable (σ : GQ)

lemma endpoint_period :
    ((A.endpoint i v).period σ).val = A.cmp.mat (i.move v (emb σ)) := rfl

lemma endpoint_orient (n : ℕ) [NeZero n] :
    ((A.endpoint i v).orient σ n).val = A.orient v (emb σ) n := rfl

lemma transition_dR (g g' : GL d ℤ) :
    ((A.transition i v g).dR σ g').val =
      A.cmp.mat (i.move v (emb σ)) * g'.val.map (Int.castRingHom ℂ) *
        (A.cmp.mat (i.move v (emb σ)))⁻¹ := by
  rw [← endpoint_period]
  simp [Transition.dR, transition]

lemma transition_step (g g' : GL d ℤ) (n : ℕ) [NeZero n] :
    ((A.transition i v g).step σ n g').val =
      (A.orient v (emb σ) n)⁻¹ * g'.val.map (Int.castRingHom _) *
        A.orient v (emb σ) n := by
  rw [← endpoint_orient (i := i)]
  simp [Transition.step, transition]

instance (g : GL d ℤ) : NumberField (A.transition i v g).K :=
  inferInstanceAs (NumberField (embedded i v))

end Arm

/-- Arms with the arc property. -/
def ArcPrimitives : ArmClass where
  mem i d _ _ A :=
    ∀ {v} {g : GL d ℤ}, g.val ∈ A.loop v → Available (A.transition i v g) False

/-- These suffice, up to extension of the base, to generate the period field. -/
def ArcPrimitivesGenerate : Prop :=
  Curves.periodField ≤ IntermediateField.adjoin qbar {z | Generates ArcPrimitives z}

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.CaptureSpec
section

/-!
# Capturing curve periods in matrices

Tuple form of the ordinary loop-field theorem, for application in EI and EP etc.
-/

section
namespace OAI.NumberTheory.Transcendence.Curves

open Drive Groups

variable {K : IntermediateField ℚ ℂ}

/-- (Nonempty) finite sum of loop vertices of covers. -/
inductive Loops : ∀ {ι : Type} [DecidableEq ι] [Fintype ι], Vertex K ι → Prop
  | frame {L : Line K} (hL : 2 ≤ (L.poles (algebraMap K ℂ)).card)
      (A : Cover L) (hA : GeoConn K A) {α : Type} [Finite α] [DecidableEq α]
      (F : PathFrame K A α) (he : F.x = F.y)
      (j : ℕ) (hj : 0 < j) : Loops (F.vertex j)
  | sum {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
      {V : Vertex K ι} {W : Vertex K κ} :
      Loops V → Loops W → Loops (V.sum W)

class LoopCapture : Prop where
  capture (E : IntermediateField ℚ ℂ) [NumberField E]
    {s : Set ℂ} (hs : s.Finite) (h : s ⊆ periodField) :
    ∃ (K : IntermediateField ℚ ℂ), NumberField K ∧ E ≤ K ∧ Complex.I ∈ K ∧
      ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι) (V : Vertex K ι),
        Loops V ∧ s ⊆ matrixField qbar V.P

lemma matrixField_sum {ι κ : Type} [DecidableEq ι] [Fintype ι]
    [DecidableEq κ] [Fintype κ] (V : Vertex K ι) (W : Vertex K κ) :
    matrixField qbar (V.sum W).P = matrixField qbar V.P ⊔ matrixField qbar W.P :=
  matrixField_glSum qbar V.P W.P

lemma LoopCapture.lower [LoopCapture] (E : IntermediateField ℚ ℂ) [NumberField E]
    (M : IntermediateField qbar ℂ)
    (h : ∀ (K : IntermediateField ℚ ℂ) [NumberField K], E ≤ K → Complex.I ∈ K →
      ∀ (L : Line K), 2 ≤ (L.poles (algebraMap K ℂ)).card →
      ∀ (A : Cover L), GeoConn K A →
      ∀ {α : Type} [Finite α] [DecidableEq α] (F : PathFrame K A α), F.x = F.y →
      ∀ j : ℕ, 0 < j → matrixField qbar (F.vertex j).P ≤ M) :
    periodField ≤ M := by
  intro z hz
  obtain ⟨K,_,hK,hI,ι,_,_,V,hV,hz⟩ :=
    capture E (Set.finite_singleton z) (Set.singleton_subset_iff.mpr hz)
  suffices matrixField qbar V.P ≤ M from this (hz rfl)
  clear hz
  induction hV with
  | frame hL A hA F he j hj => exact h K hK hI _ hL A hA F he j hj
  | sum _ _ ih jh => rw [matrixField_sum]; exact sup_le ih jh

end OAI.NumberTheory.Transcendence.Curves

end
end

-- OAI.NumberTheory.Approximation.Weak
section

/-! # Weak -/

section

namespace OAI.NumberTheory.Approximation.Weak.HodgeWeakApproximation

/-
WeakApproximation uses nontrivial, pairwise inequivalent real-valued absolute values to model
finitely many distinct places. Mathlib's abstract weak approximation theorem
gives density in the product of the corresponding `WithAbs` spaces; the
continuous dense completion maps then give the specified local completions.
The number-field hypothesis is retained from the statement specification.
-/

/-- Weak approximation for finitely many distinct places of a number field. -/
theorem weak_approximation
    (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ)
    (h_nontrivial : ∀ i, (v i).IsNontrivial)
    (h_distinct : Pairwise fun i j => ¬ (v i).IsEquiv (v j)) :
    DenseRange
      (fun x : K => fun i : ι => (algebraMap K (v i).Completion x)) := by
  let c : ((i : ι) → WithAbs (v i)) → ((i : ι) → (v i).Completion) :=
    fun x i => (x i : (v i).Completion)
  have hc : DenseRange c :=
    DenseRange.piMap (fun i =>
      (AbsoluteValue.Completion.denseRange_coe (v i) :
        DenseRange ((↑) : WithAbs (v i) → (v i).Completion)))
  have hcont : Continuous c :=
    continuous_pi (fun i =>
      (AbsoluteValue.Completion.continuous_coe (v i) :
        Continuous ((↑) : WithAbs (v i) → (v i).Completion)).comp (continuous_apply i))
  suffices (fun x : K => fun i : ι => algebraMap K (v i).Completion x) = c ∘ (algebraMap K ((i : ι) → WithAbs (v i))) by
    rw [this]
    exact hc.comp (AbsoluteValue.denseRange_algebraMap_pi h_nontrivial h_distinct) hcont
  funext x i
  rw [AbsoluteValue.Completion.algebraMap_def]
  rfl

end OAI.NumberTheory.Approximation.Weak.HodgeWeakApproximation

end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Armory.Path
section

/-!
# Arms from path frames

This proves that arms with the arc property suffice as primitives
for sharp approximation. Take loop frames on a cover (the loop capture
theorem says this suffices); allow a larger number field for indexing
the comparisons. Weak approximation for this field lets us realize
the transitions for all the required embeddings.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith

lemma Arith.RootI.denseRange_embedding_pi {K : Type*} [Field K] [NumberField K] (i : RootI K) :
    DenseRange (fun x v => i.embedding v x) := by
  let e (v : InfinitePlace K) := (Place.inf v).completionEquiv.symm.trans (i.equiv v)
  have h := Approximation.Weak.HodgeWeakApproximation.weak_approximation K
    (fun v : InfinitePlace K => (Place.inf v).abv) (fun v => (Place.inf v).isNontrivial)
    (fun v w hne h => hne (Place.inf.inj (((Place.inf v).isEquiv_iff_eq (Place.inf w)).mp h)))
  have hs : Function.Surjective (fun x : ∀ v : InfinitePlace K, (Place.inf v).abv.Completion =>
      fun v => e v (x v)) :=
    fun z => ⟨fun v => (e v).symm (z v), funext fun _ => RingEquiv.apply_symm_apply ..⟩
  have he (v : InfinitePlace K) : Isometry (e v) :=
    (i.isometry_equiv v).comp (Isometry.of_dist_eq fun _ _ => rfl)
  exact hs.denseRange.comp h (continuous_pi fun v => (he v).continuous.comp (continuous_apply v))

namespace CurvePeriods

open Arc Curves Matrix KaehlerDifferential

variable {α : Type}

section

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {K : Type} [Field K] [NumberField K]

/-- Loop frames at every embedding. -/
structure LoopFrames (A : Cover L) (α : Type) where
  x : Sol (RingHom.id k) A
  b : ∀ ι : k →+* ℂ, PathBasis (A.Pt ι) α
  ω : α → Ω[A⁄k]
  basis : IsFormBasis ω

namespace LoopFrames

variable (F : LoopFrames A α) (n : ℕ) (i : RootI K) (f : k →+* K)

def family : Family A α (InfinitePlace K) where
  H := K
  f := f
  σ := i.embedding
  ι v := (i.embedding v).comp f
  restrict _ _ := rfl
  dense := i.denseRange_embedding_pi
  ω := F.ω
  basis := F.basis
  b _ := F.b _
  a := F.x

variable [Finite α] [DecidableEq α]

def cmp (ι : k →+* ℂ) := (F.b ι).compGL F.ω n (F.x.extend ι) (F.x.extend ι)

abbrev Loop (v) :=
  πpath (F.x.extend ((F.family i f).ι v)) (F.x.extend _)

open scoped Classical in
def orient (v : InfinitePlace K) (σ : qbar →+* ℂ) (m : ℕ) [NeZero m] : Sheet (Word α n) m :=
  if RootI.Good σ then
    (F.family i f).o n v (i.move v σ) (galOfEmbedding σ) F.x m
  else 1

variable [ProGalois]

lemma orient_fixed (v) (σ : qbar →+* ℂ) (m : ℕ) [NeZero m] :
    (F.orient n i f v σ m).val *ᵥ (fun w => (nilVec α n w : ZMod m)) =
      fun w => (nilVec α n w : ZMod m) := by
  rw [orient]
  split
  next h =>
    refine (F.family i f).o_fixed _ _ _ _ ?_ m
    intro r
    change liftGQ _ (i.embedQ v (f r) : ℂ) = i.embedding _ (f r)
    rw [← coe_galRes, galRes_liftGQ, coe_galOfEmbedding, i.embedding_move_apply v h]
  next => simp

variable [NumberField k]

lemma orient_high (v) (m : ℕ) [NeZero m] :
    F.orient n i f v (algebraMap qbar ℂ) m = 1 := by
  rw [orient, ite_eq_left RootI.good_algebraMap, galOfEmbedding_algebraMap, i.move_algebraMap,
    Family.o]
  have hx := F.x.algebraic_extend ((F.family i f).ι v)
  rw [show (F.family i f).a = F.x from rfl]
  rw [← PathBasis.galMatrix_ext _ _ _ hx hx (.one _) (.one _) (by simp),
    PathBasis.galMatrix_one, map_one]

variable [Curves.Perfect] [CurveTopo]

def arm : Arm K (Word α n) where
  cmp := .ofUnit (fun v => ((F.family i f).p n v F.x).val) (fun _ => Units.isUnit _)
  grade := revLen
  tri v := (F.family i f).p_tri n v F.x
  loop v := Set.range (fun q : F.Loop i f v => ((F.family i f).transport n v q).val)
  loop_tri := by
    rintro v _ ⟨q, rfl⟩
    exact (F.family i f).transport_tri q n
  loop_inv := by
    rintro v _ ⟨q, rfl⟩
    exact ⟨q.symm, by simp⟩
  orient v σ m _ := (F.orient n i f v σ m).val
  orient_unit _ _ _ _ := Units.isUnit _
  orient_high v m _ := by rw [F.orient_high]; rfl
  units := {nilVec α n}
  fixed ha v := (Set.mem_singleton_iff.mp ha) ▸ (F.family i f).p_fixed n v
  orient_fixed ha v σ m _ := (Set.mem_singleton_iff.mp ha) ▸ F.orient_fixed n i f v σ m
  span v := by
    apply top_unique
    rw [← (F.family i f).span n v (F.x.extend _) (F.x.extend _)]
    apply Submodule.span_mono
    rintro _ ⟨q, rfl⟩
    refine ⟨[((F.family i f).transport n v q).val], ?_, _, rfl, ?_⟩
    · intro g hg
      rw [List.mem_singleton.mp hg]
      exact ⟨q, rfl⟩
    · simp

variable (v : InfinitePlace K)

lemma arm_cmp :
    (F.arm n i f).cmp.mat v = (F.cmp n ((i.embedding v).comp f)).val := rfl

lemma reads {τ : GQ} (h : RootI.Good (emb τ)) :
    (F.family i f).Reads v (i.move v (emb τ)) τ F.x ((F.arm n i f).endpoint i v) where
  period := Units.ext rfl
  orient m _ := by
    apply Units.ext
    change (F.orient n i f v (emb τ) m).val = _
    have e : galOfEmbedding (emb τ) = τ := galOfEmbedding.apply_symm_apply τ
    rw [orient, ite_eq_left h, e]

open Cover Continuation

omit [ProGalois] [Curves.Perfect] [CurveTopo] in
private lemma fixed_image (τ : GK (Arm.embedded i v)) (x : K) :
    emb τ (i.embedQ v x) = i.embedding v x :=
  congrArg Subtype.val (τ.property ⟨_, (show (i.embedQ v x : ℂ) ∈ Arm.embedded i v from ⟨x,rfl⟩)⟩)

def route (γ : ∀ w, F.Loop i f w) :
    (F.family i f).Route
      ((F.arm n i f).transition i v ((F.family i f).transport n v (γ v))) where
  x := F.x
  y := F.x
  γ := γ
  r := i.embedQ v
  mem x := ⟨x, rfl⟩
  delta := (sub_self _).symm
  grade := rfl
  low τ := i.move v (emb τ)
  commute h x := (i.embedding_move_apply v h x).symm
  high := v
  valid τ := by
    change emb τ RootI.QI = _
    have ht := fixed_image i v (show GK (Arm.embedded i v) from τ) i.val
    exact (congrArg (emb τ) (i.embedQ_val v).symm).trans (ht.trans (i.embedding_val v))
  low_gk τ := by rw [RootI.move,
    show (emb τ).comp (i.embedQ v) = i.embedding v from RingHom.ext (fixed_image i v τ),
    i.mk_embedding v]
  src h := F.reads n i f v h
  dst h := F.reads n i f v h
  target := rfl
  moves _ q := ⟨q, rfl⟩

theorem primitive [FrameSheets] [WindowKit]
    (hT : HasTransferQual) (hc : ContinuationClaim) :
    ArcPrimitives.mem i (F.arm n i f) := by
  classical
  rintro v g ⟨q, hq⟩
  let γ : ∀ w, F.Loop i f w := Function.update (fun _ => .refl _) v q
  have hv : γ v = q := Function.update_self ..
  have hg : g = (F.family i f).transport n v (γ v) := by rw [hv]; exact Units.ext hq.symm
  rw [hg]
  exact (F.route n i f v γ).available hT hc

end LoopFrames
end

open Cover Continuation
variable [ProGalois] [Curves.Perfect] [CurveTopo] [FrameSheets] [WindowKit]

variable {k : IntermediateField ℚ ℂ} [NumberField k] {L : Line k} {A : Cover L}
    [Finite α] [DecidableEq α]

lemma LoopFrames.generates (hT : HasTransferQual) (hc : ContinuationClaim)
    (F : LoopFrames A α) (n : ℕ) (a b) :
    Generates ArcPrimitives ((F.cmp n (algebraMap k ℂ)).val a b) := by
  refine ⟨k, inferInstance, fun K _ _ i v f hf =>
    ⟨_, _, _, F.arm n i f, F.primitive n i f hT hc, ?_⟩⟩
  have hf' : (i.embedding v).comp f = algebraMap k ℂ := RingHom.ext hf
  rw [← hf', ← F.arm_cmp]
  exact Comparison.entry_mem _ i v a b

theorem ArcPrimitivesGenerate.assemblyStep [CurveConn] [FreeCurve] [LoopCapture]
    (hT : HasTransferQual) (hc : ContinuationClaim) :
    ArcPrimitivesGenerate := by
  classical
  apply LoopCapture.lower ⊥
  intro k _ _ _ L _ A ha α _ _ F he n _
  have := ha.connected
  let b := Function.update (fun ι => (F.basis.pathBasis ι).some) (algebraMap k ℂ) F.b
  let G : LoopFrames A α := ⟨F.x, b, F.ω, F.basis⟩
  have hb : G.b (algebraMap k ℂ) = F.b := by simp [G, b]
  have hp : (F.vertex n).P = G.cmp n (algebraMap k ℂ) := by
    rw [PathFrame.vertex_P, PathFrame.yc, ← he, LoopFrames.cmp, hb]
  rw [hp, Groups.matrixField_le_iff]
  exact fun i j => IntermediateField.subset_adjoin _ _ (G.generates hT hc n i j)

end CurvePeriods
end OAI.NumberTheory.Transcendence

end
end
end
