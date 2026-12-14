import Mathlib.Algebra.Star.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Arcs.Blocks
section

/-! # Blocks of a coordinate space

An API for the direct sum of a tuple of cohomology spaces (in
coordinates). We often want to talk about unions of blocks, cut
spaces, actions and operators, referring to the same global coordinate
space throughout.

The two types are ι (coordinate indices) and I (component/block
indices). See `Blocks.sigma` for the sigma-type case.

* `scale c` for the action by tuples
* `cut b` and `atBlock i` for projection, `Supported b` predicate
* `join` for choosing the i-th part from the i-th vector
* `Aligned` predicate of block diagonal matrices
* `weave` for the block diagonal matrix from a tuple of matrices
-/

section
noncomputable section

open Matrix Classical

namespace OAI.NumberTheory.Transcendence.Arcs

variable {ι I R : Type*}

structure Blocks (ι I : Type*) where
  part : ι → I

namespace Blocks
variable (S : Blocks ι I)

def sigma (k : I → Type*) : Blocks ((i : I) × k i) I where
  part := Sigma.fst

@[simp] theorem part_sigma (k : I → Type*) : (sigma k).part = Sigma.fst := rfl

def Supported [Zero R] (b : Set I) (x : ι → R) : Prop :=
  ∀ j, S.part j ∉ b → x j = 0

def Aligned [Zero R] (A : Matrix ι ι R) : Prop :=
  ∀ j k, S.part j ≠ S.part k → A j k = 0

variable [CommRing R]

def scale : (I → R) →ₐ[R] Module.End R (ι → R) where
  toFun c := {
    toFun x j := c (S.part j) * x j
    map_add' _ _ := funext fun _ => mul_add ..
    map_smul' _ _ := funext fun _ => mul_left_comm .. }
  map_zero' := LinearMap.ext fun _ => funext fun _ => zero_mul _
  map_one' := LinearMap.ext fun _ => funext fun _ => one_mul _
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => add_mul ..
  map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => mul_assoc ..
  commutes' r := LinearMap.ext fun x => funext fun j => by
    change algebraMap R (I → R) r (S.part j) * x j = r * x j
    simp

theorem scale_apply (c : I → R) (x : ι → R) (j : ι) :
    S.scale c x j = c (S.part j) * x j := rfl

theorem scale_scale (c d : I → R) (x : ι → R) :
    S.scale c (S.scale d x) = S.scale (c * d) x := by
  rw [map_mul]; rfl

theorem scale_comm (c d : I → R) (x : ι → R) :
    S.scale c (S.scale d x) = S.scale d (S.scale c x) := by
  rw [scale_scale, scale_scale, mul_comm]

@[simp] theorem scale_const (r : R) (x : ι → R) :
    S.scale (fun _ => r) x = r • x := rfl

def cut (b : Set I) : Module.End R (ι → R) :=
  S.scale (b.indicator 1)

/-- Singleton cut. -/
abbrev atBlock (i : I) : Module.End R (ι → R) :=
  S.cut {i}

theorem cut_apply (b : Set I) (x : ι → R) (j : ι) :
    S.cut b x j = if S.part j ∈ b then x j else 0 := by
  by_cases h : S.part j ∈ b <;> simp [cut, scale_apply, h]

theorem atBlock_apply (i : I) (x : ι → R) (j : ι) :
    S.atBlock i x j = if S.part j = i then x j else 0 := by
  simp [atBlock, cut_apply]

@[simp] theorem cut_apply_mem (b : Set I) (x : ι → R) (j : ι) (h : S.part j ∈ b) :
    S.cut b x j = x j := by simp [cut_apply, h]

@[simp] theorem cut_apply_notMem (b : Set I) (x : ι → R) (j : ι) (h : S.part j ∉ b) :
    S.cut b x j = 0 := by simp [cut_apply, h]

@[simp] theorem atBlock_apply_self (x : ι → R) (j : ι) : S.atBlock (S.part j) x j = x j :=
  cut_apply_mem S _ _ _ (Set.mem_singleton _)

theorem ext_atBlock {x y : ι → R} (h : ∀ i, S.atBlock i x = S.atBlock i y) :
    x = y := by
  ext j
  rw [← S.atBlock_apply_self x, ← S.atBlock_apply_self y, h]

@[simp] theorem supported_cut (b : Set I) (x : ι → R) : S.Supported b (S.cut b x) :=
  S.cut_apply_notMem b x

@[simp] theorem supported_atBlock (i : I) (x : ι → R) : S.Supported {i} (S.atBlock i x) :=
  S.supported_cut _ _

@[simp] theorem cut_empty (x : ι → R) : S.cut ∅ x = 0 := by ext; simp
@[simp] theorem cut_univ (x : ι → R) : S.cut Set.univ x = x := by ext; simp

@[simp] theorem cut_cut (b d : Set I) (x : ι → R) :
    S.cut b (S.cut d x) = S.cut (b ∩ d) x := by
  ext; simp [cut_apply, ite_and]

theorem cut_comm (b d : Set I) (x : ι → R) :
    S.cut b (S.cut d x) = S.cut d (S.cut b x) := by
  rw [cut_cut, cut_cut, Set.inter_comm]

theorem cut_add_compl (b : Set I) (x : ι → R) :
    S.cut b x + S.cut bᶜ x = x := by
  ext j
  by_cases h : S.part j ∈ b <;> simp [h]

theorem cut_compl (b : Set I) (x : ι → R) :
    S.cut bᶜ x = x - S.cut b x :=
  eq_sub_of_add_eq' (cut_add_compl ..)

theorem cut_scale (b : Set I) (c : I → R) (x : ι → R) :
    S.cut b (S.scale c x) = S.scale c (S.cut b x) :=
  S.scale_comm ..

def space (b : Set I) : Submodule R (ι → R) := {
  carrier := {x | S.Supported b x}
  zero_mem' _ _ := rfl
  , add_mem' x y j h := by rw [Pi.add_apply, x j h, y j h, add_zero]
  smul_mem' r _ x j h := by rw [Pi.smul_apply, x j h, smul_zero] }

variable {S} {b d : Set I} {i : I} {x y : ι → R}

@[simp] theorem mem_space : x ∈ S.space b ↔ S.Supported b x := Iff.rfl

namespace Supported

@[simp] theorem zero : S.Supported b (0 : ι → R) := (S.space (R := R) b).zero_mem
protected theorem add : S.Supported b x → S.Supported b y → S.Supported b (x+y) :=
  (S.space (R := R) b).add_mem
protected theorem sub : S.Supported b x → S.Supported b y → S.Supported b (x-y) :=
  (S.space (R := R) b).sub_mem
protected theorem neg : S.Supported b x → S.Supported b (-x) :=
  (S.space (R := R) b).neg_mem
protected theorem smul (h : S.Supported b x) (r : R) : S.Supported b (r • x) :=
  (S.space (R := R) b).smul_mem r h

protected theorem scale (h : S.Supported b x) (c : I → R) : S.Supported b (S.scale c x) :=
  fun j hj => by rw [scale_apply, h j hj, mul_zero]

protected theorem cut (h : S.Supported b x) (d : Set I) : S.Supported b (S.cut d x) :=
  h.scale _

theorem mono (h : S.Supported b x) (hd : b ⊆ d) : S.Supported d x :=
  fun j hj => h j fun hj' => hj (hd hj')

theorem scale_congr (h : S.Supported b x) {c f : I → R} (e : b.EqOn c f) :
    S.scale c x = S.scale f x := by
  ext j
  rw [scale_apply, scale_apply]
  by_cases hj : S.part j ∈ b
  · rw [e hj]
  · rw [h _ hj, mul_zero, mul_zero]

theorem scale_singleton (h : S.Supported {i} x) (c : I → R) :
    S.scale c x = c i • x :=
  h.scale_congr (f := fun _ => c i) (fun _ h => congrArg c h)

theorem cut_eq (h : S.Supported b x) : S.cut b x = x := by
  ext j
  by_cases hj : S.part j ∈ b
  · exact cut_apply_mem S _ _ _ hj
  · rw [cut_apply_notMem _ _ _ _ hj, h j hj]

theorem cut_zero (h : S.Supported b x) (e : Disjoint b d) : S.cut d x = 0 := by
  rw [← h.cut_eq, cut_cut, Set.disjoint_iff_inter_eq_empty.mp e.symm, cut_empty]

theorem atBlock_zero (h : S.Supported b x) (hi : i ∉ b) : S.atBlock i x = 0 :=
  h.cut_zero (Set.disjoint_singleton_right.mpr hi)

end Supported

theorem supported_iff : S.Supported b x ↔ S.cut b x = x :=
  ⟨Supported.cut_eq, fun e => e ▸ supported_cut S b x⟩

theorem cut_eq_iff :
    S.cut b x = S.cut b y ↔ ∀ j, S.part j ∈ b → x j = y j := by
  refine ⟨fun h j hj => by simpa [hj] using congrFun h j, ?_⟩
  intro h
  ext j
  by_cases hj : S.part j ∈ b <;> simp [hj, h]

variable (S)

@[simp] theorem scale_atBlock (i : I) (c : I → R) (x : ι → R) :
    S.scale c (S.atBlock i x) = c i • S.atBlock i x :=
  (S.supported_atBlock i x).scale_singleton _

@[simp] theorem atBlock_scale (i : I) (c : I → R) (x : ι → R) :
    S.atBlock i (S.scale c x) = c i • S.atBlock i x :=
  (S.cut_scale _ _ _).trans (S.scale_atBlock ..)

theorem atBlock_cut (i : I) (b : Set I) (x : ι → R) :
    S.atBlock i (S.cut b x) = if i ∈ b then S.atBlock i x else 0 := by
  rw [cut, atBlock_scale]
  by_cases h : i ∈ b <;> simp [h]

@[simp] theorem atBlock_atBlock (i j : I) (x : ι → R) :
    S.atBlock i (S.atBlock j x) = if i = j then S.atBlock i x else 0 := by
  rw [show S.atBlock j x = S.cut {j} x from rfl, atBlock_cut]
  simp

def join : (I → ι → R) →ₗ[R] (ι → R) where
  toFun f j := f (S.part j) j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem join_apply (f : I → ι → R) (j : ι) :
    S.join f j = f (S.part j) j := rfl

@[simp] theorem join_const (x : ι → R) : S.join (fun _ => x) = x := rfl

@[simp] theorem atBlock_join (f : I → ι → R) (i : I) :
    S.atBlock i (S.join f) = S.atBlock i (f i) :=
  cut_eq_iff.mpr fun j (h : S.part j = i) => by rw [join_apply, h]

theorem sum_atBlock_join [Fintype I] (f : I → ι → R) :
    ∑ i, S.atBlock i (f i) = S.join f := by
  ext j; simp [Finset.sum_apply, atBlock_apply, join_apply]

theorem sum_atBlock [Fintype I] (x : ι → R) :
    ∑ i, S.atBlock i x = x :=
  S.sum_atBlock_join (fun _ => x)

theorem scale_eq_sum [Fintype I] (c : I → R) (x : ι → R) :
    S.scale c x = ∑ i, c i • S.atBlock i x := by
  simpa only [atBlock_scale] using (S.sum_atBlock (S.scale c x)).symm

theorem cut_eq_sum (t : Finset I) (x : ι → R) :
    S.cut t x = ∑ i ∈ t, S.atBlock i x := by
  ext j; simp [Finset.sum_apply, cut_apply]

@[simp] theorem join_atBlock (x : ι → R) : S.join (fun i => S.atBlock i x) = x :=
  funext fun j => S.atBlock_apply_self x j

variable {S}

section matrix
variable {A B : Matrix ι ι R}

def weave (S : Blocks ι I) : (I → Matrix ι ι R) →ₗ[R] Matrix ι ι R where
  toFun F := of fun j k => if S.part j = S.part k then F (S.part j) j k else 0
  map_add' F G := by ext; simp [ite_add_ite]
  map_smul' c F := by ext; simp

theorem weave_apply (S : Blocks ι I) (F : I → Matrix ι ι R) (j k : ι) :
    S.weave F j k = if S.part j = S.part k then F (S.part j) j k else 0 := rfl

theorem aligned_weave (S : Blocks ι I) (F : I → Matrix ι ι R) :
    S.Aligned (S.weave F) :=
  fun _ _ h => ite_eq_right h

namespace Aligned

theorem weave_const (a : S.Aligned A) : S.weave (fun _ => A) = A := by
  ext j k
  rw [weave_apply]
  split
  · rfl
  · exact (a _ _ ‹_›).symm

protected theorem zero : S.Aligned (0 : Matrix ι ι R) := fun _ _ _ => rfl

protected theorem add (a : S.Aligned A) (b : S.Aligned B) : S.Aligned (A+B) :=
  fun _ _ h => by rw [Matrix.add_apply, a _ _ h, b _ _ h, add_zero]

protected theorem smul (a : S.Aligned A) (c : R) : S.Aligned (c • A) :=
  fun _ _ h => by rw [Matrix.smul_apply, a _ _ h, smul_zero]

protected theorem neg (a : S.Aligned A) : S.Aligned (-A) :=
  fun _ _ h => by rw [Matrix.neg_apply, a _ _ h, neg_zero]

protected theorem sub (a : S.Aligned A) (b : S.Aligned B) : S.Aligned (A-B) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

protected theorem map {T : Type*} [Zero T] (a : S.Aligned A) (f : R → T) (h : f 0 = 0) :
    S.Aligned (A.map f) :=
  fun _ _ k => by rw [map_apply, a _ _ k, h]

protected theorem transpose (a : S.Aligned A) : S.Aligned Aᵀ :=
  fun _ _ k => a _ _ k.symm

protected theorem diagonal [DecidableEq ι] (x : ι → R) : S.Aligned (diagonal x) :=
  fun _ _ k => diagonal_apply_ne _ (ne_of_apply_ne _ k)

protected theorem one [DecidableEq ι] : S.Aligned (1 : Matrix ι ι R) :=
  .diagonal _

end Aligned

section
variable (S) [DecidableEq ι]

def scaleMatrix (c : I → R) : Matrix ι ι R :=
  diagonal (c ∘ S.part)

theorem aligned_scaleMatrix (c : I → R) : S.Aligned (S.scaleMatrix c) :=
  .diagonal _

def cutMatrix (b : Set I) : Matrix ι ι R :=
  S.scaleMatrix (b.indicator 1)

abbrev atMatrix (i : I) : Matrix ι ι R :=
  S.cutMatrix {i}

variable [Fintype ι]

@[simp] theorem scaleMatrix_mulVec (c : I → R) (x : ι → R) :
    S.scaleMatrix c *ᵥ x = S.scale c x :=
  funext (mulVec_diagonal _ x)

@[simp] theorem cutMatrix_mulVec (b : Set I) (x : ι → R) :
    S.cutMatrix b *ᵥ x = S.cut b x :=
  S.scaleMatrix_mulVec ..

@[simp] theorem scaleMatrix_mul (c : I → R) (A : Matrix ι ι R) (j k : ι) :
    (S.scaleMatrix c * A) j k = c (S.part j) * A j k :=
  diagonal_mul ..

@[simp] theorem mul_scaleMatrix (c : I → R) (A : Matrix ι ι R) (j k : ι) :
    (A * S.scaleMatrix c) j k = A j k * c (S.part k) :=
  mul_diagonal ..

end

variable [Fintype ι]

namespace Aligned

theorem commute_scaleMatrix [DecidableEq ι] (a : S.Aligned A) (c : I → R) :
    Commute (S.scaleMatrix c) A := by
  show _ * _ = _
  ext j k
  rw [mul_scaleMatrix, scaleMatrix_mul]
  by_cases h : S.part j = S.part k
  · rw [h, mul_comm]
  · rw [a _ _ h, zero_mul, mul_zero]

theorem commute_cutMatrix [DecidableEq ι] (a : S.Aligned A) (b : Set I) :
    Commute (S.cutMatrix b) A :=
  a.commute_scaleMatrix _

theorem scale_mulVec (a : S.Aligned A) (c : I → R) (x : ι → R) :
    S.scale c (A *ᵥ x) = A *ᵥ S.scale c x := by
  rw [← scaleMatrix_mulVec, ← scaleMatrix_mulVec, mulVec_mulVec,
    mulVec_mulVec, (a.commute_scaleMatrix _).eq]

theorem cut_mulVec (a : S.Aligned A) (b : Set I) (x : ι → R) :
    S.cut b (A *ᵥ x) = A *ᵥ S.cut b x :=
  a.scale_mulVec ..

theorem atBlock_mulVec (a : S.Aligned A) (i : I) (x : ι → R) :
    S.atBlock i (A *ᵥ x) = A *ᵥ S.atBlock i x :=
  a.cut_mulVec ..

theorem supported_mulVec (a : S.Aligned A) (h : S.Supported b x) :
    S.Supported b (A *ᵥ x) :=
  supported_iff.mpr (by rw [a.cut_mulVec, h.cut_eq])

end Aligned

theorem aligned_iff :
    S.Aligned A ↔ ∀ i x, S.atBlock i (A *ᵥ x) = A *ᵥ S.atBlock i x := by
  refine ⟨Aligned.atBlock_mulVec, ?_⟩
  intro h j k hj
  have e : S.atBlock (S.part j) (Pi.single k 1 : ι → R) = 0 := by
    ext l
    by_cases p : l = k <;> simp [atBlock_apply, p, hj.symm]
  have w := congrFun (h (S.part j) (Pi.single k 1)) j
  simpa [e] using w

theorem aligned_iff_commute [DecidableEq ι] :
    S.Aligned A ↔ ∀ i, Commute (S.atMatrix i) A := by
  refine ⟨fun a i => a.commute_cutMatrix _, fun h => aligned_iff.mpr ?_⟩
  intro i v
  simp only [atBlock, ← S.cutMatrix_mulVec, mulVec_mulVec]
  rw [(h i).eq]

protected theorem Aligned.mul (a : S.Aligned A) (b : S.Aligned B) :
    S.Aligned (A * B) := by
  rw [aligned_iff_commute]
  intro i
  exact (a.commute_cutMatrix _).mul_right (b.commute_cutMatrix _)

omit [Fintype ι] in
theorem aligned_weave_eq (F : I → Matrix ι ι R) (a : S.Aligned A)
    (h : ∀ i j k, S.part j = i → S.part k = i → A j k = F i j k) :
    S.weave F = A := by
  ext j k
  rw [weave_apply]
  split
  · exact (h _ _ _ rfl (Eq.symm ‹_›)).symm
  · exact (a _ _ ‹_›).symm

variable (S)

theorem weave_mulVec (F : I → Matrix ι ι R) (x : ι → R) :
    S.weave F *ᵥ x = S.join fun i => F i *ᵥ S.atBlock i x := by
  ext j
  rw [join_apply]
  apply Finset.sum_congr rfl
  intro k _
  change S.weave F j k * _ = _
  by_cases h : S.part j = S.part k
  · rw [weave_apply, ite_eq_left h, atBlock_apply, ite_eq_left h.symm]
  · rw [weave_apply, ite_eq_right h, atBlock_apply, ite_eq_right (Ne.symm h), zero_mul, mul_zero]

theorem atBlock_weave_mulVec (F : I → Matrix ι ι R) (x : ι → R) (i : I) :
    S.atBlock i (S.weave F *ᵥ x) = S.atBlock i (F i *ᵥ S.atBlock i x) := by
  rw [weave_mulVec, atBlock_join]

theorem weave_mul_atBlock (F : I → Matrix ι ι R) (i : I) (h : S.Aligned (F i))
    (x : ι → R) :
    S.weave F *ᵥ S.atBlock i x = F i *ᵥ S.atBlock i x := by
  rw [← (S.aligned_weave _).atBlock_mulVec, atBlock_weave_mulVec, h.atBlock_mulVec]
  simp

theorem weave_mul (F G : I → Matrix ι ι R) (g : ∀ i, S.Aligned (G i)) :
    S.weave (F * G) = S.weave F * S.weave G := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec]
  apply S.ext_atBlock
  intro i
  rw [atBlock_weave_mulVec, Pi.mul_apply, ← mulVec_mulVec, atBlock_weave_mulVec,
    (S.aligned_weave G).atBlock_mulVec, weave_mul_atBlock _ _ _ (g i)]

theorem Aligned.join_mulVec {S} (h : Blocks.Aligned S A) (f : I → ι → R) :
    S.join (fun i => A *ᵥ f i) = A *ᵥ S.join f := by
  apply S.ext_atBlock
  intro i
  rw [atBlock_join, h.atBlock_mulVec, h.atBlock_mulVec, atBlock_join]

theorem scale_dot (c : I → R) (x y : ι → R) :
    S.scale c x ⬝ᵥ y = x ⬝ᵥ S.scale c y := by
  apply Finset.sum_congr rfl
  intro j _
  rw [scale_apply, scale_apply, mul_assoc, mul_left_comm]

theorem cut_dot (b : Set I) (x y : ι → R) :
    S.cut b x ⬝ᵥ y = x ⬝ᵥ S.cut b y :=
  S.scale_dot ..

theorem atBlock_dot (i : I) (x y : ι → R) :
    S.atBlock i x ⬝ᵥ y = x ⬝ᵥ S.atBlock i y :=
  S.cut_dot ..

end matrix

variable (S)

section star
variable [StarRing R]

theorem scale_star (c : I → R) (x : ι → R) :
    S.scale c (star x) = star (S.scale (star c) x) := by
  ext; simp [scale_apply, mul_comm]

theorem cut_star (b : Set I) (x : ι → R) :
    S.cut b (star x) = star (S.cut b x) := by
  ext j
  by_cases h : S.part j ∈ b <;> simp [h]

theorem atBlock_star (i : I) (x : ι → R) :
    S.atBlock i (star x) = star (S.atBlock i x) :=
  S.cut_star ..

end star

section sigma

variable {k : I → Type*}

def assemble : ((i : I) → k i → R) ≃ₗ[R] ((Σ i, k i) → R) where
  toFun f j := f j.1 j.2
  invFun x i j := x ⟨i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def project (i : I) : ((Σ i, k i) → R) →ₗ[R] (k i → R) :=
  (LinearMap.proj i).comp assemble.symm.toLinearMap

def embed (i : I) : (k i → R) →ₗ[R] ((Σ i, k i) → R) :=
  assemble.toLinearMap.comp (LinearMap.single R (fun j => k j → R) i)

theorem project_apply (i : I) (x : (Σ i, k i) → R) (j : k i) :
    project i x j = x ⟨i, j⟩ := rfl

theorem project_ext {x y : (Σ i, k i) → R} (h : ∀ i, project i x = project i y) : x = y :=
  assemble.symm.injective (funext h)

@[simp] theorem project_assemble (i : I) (f : (i : I) → k i → R) :
    project i (assemble f) = f i := rfl

@[simp] theorem project_embed (i : I) (x : k i → R) :
    project i (embed i x) = x :=
  by simp [embed]

@[simp] theorem project_embed_ne (i j : I) (h : i ≠ j) (x : k j → R) :
    project i (embed j x) = 0 :=
  by simp [embed, h]

@[simp] theorem project_scale (i : I) (c : I → R) (x : (Σ i, k i) → R) :
    project i ((sigma k).scale c x) = c i • project i x := rfl

theorem project_cut (i : I) (b : Set I) (x : (Σ i, k i) → R) :
    project i ((sigma k).cut b x) = if i ∈ b then project i x else 0 := by
  rw [cut, project_scale]; by_cases h : i ∈ b <;> simp [h]

@[simp] theorem project_atBlock (i j : I) (x : (Σ i, k i) → R) :
    project i ((sigma k).atBlock j x) = if i = j then project i x else 0 := by
  simp [atBlock, project_cut]

@[simp] theorem embed_project (i : I) (x : (Σ i, k i) → R) :
    embed i (project i x) = (sigma k).atBlock i x := by
  refine project_ext fun j => ?_
  obtain rfl | h := eq_or_ne j i <;> simp [*]

@[simp] theorem supported_embed (i : I) (x : k i → R) :
    (sigma k).Supported {i} (embed i x) :=
  supported_iff.mpr (by rw [← atBlock, ← embed_project, project_embed])

variable [DecidableEq I]

@[simp] theorem aligned_blockDiagonal (A : (i : I) → Matrix (k i) (k i) R) :
    (sigma k).Aligned (blockDiagonal' A) :=
  fun _ _ h => blockDiagonal'_apply_ne _ _ _ h

variable [Fintype I] [∀ i, Fintype (k i)]

@[simp] theorem project_mulVec (i : I) (A : (i : I) → Matrix (k i) (k i) R)
    (x : (Σ i, k i) → R) :
    project i (blockDiagonal' A *ᵥ x) = A i *ᵥ project i x := by
  ext j
  rw [project_apply, mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [mulVec, dotProduct, project_apply]
  · intro l _ h
    simp [blockDiagonal'_apply_ne _ _ _ h.symm]
  · simp

@[simp] theorem mulVec_embed (A : (i : I) → Matrix (k i) (k i) R)
    (i : I) (x : k i → R) :
    blockDiagonal' A *ᵥ embed i x = embed i (A i *ᵥ x) := by
  refine project_ext fun j => ?_
  obtain rfl | h := eq_or_ne j i <;> simp [*]

end sigma

end Blocks
end OAI.NumberTheory.Transcendence.Arcs

end
end
end

-- OAI.NumberTheory.Transcendence.Arcs.Pairing
section

/-!
# Real structures and alternating pairings for relative periods

* Vectors, matrices and spaces over ℂ, standard real structure.
* Conjugation `star` on vectors, `barM` on matrices; `vx`, `vy` real and imaginary
  parts of vectors (still complex).
* `Pairing`: real skew-symmetric matrix ω.
* `ω.area p`: area Ω(Re p, Im p).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs

open Matrix
open Complex (I)
open scoped ComplexConjugate Matrix.Norms.Elementwise

variable {ι κ σ : Type*}

/-- Entrywise conjugation. -/
def barM (A : Matrix ι κ ℂ) : Matrix ι κ ℂ := A.map conj

@[simp] lemma barM_apply (A : Matrix ι κ ℂ) (i j) : barM A i j = conj (A i j) := rfl

@[simp] lemma barM_barM (A : Matrix ι κ ℂ) : barM (barM A) = A := by ext; simp

@[simp] lemma barM_transpose (A : Matrix ι κ ℂ) : barM Aᵀ = (barM A)ᵀ := rfl

lemma barM_eq (A : Matrix ι κ ℂ) : barM A = (Aᴴ)ᵀ := rfl

@[simp] lemma barM_zero : barM (0 : Matrix ι κ ℂ) = 0 := by ext; simp
@[simp] lemma barM_add (A B : Matrix ι κ ℂ) : barM (A+B) = barM A + barM B := by ext; simp
@[simp] lemma barM_neg (A : Matrix ι κ ℂ) : barM (-A) = -barM A := by ext; simp
@[simp] lemma barM_sub (A B : Matrix ι κ ℂ) : barM (A-B) = barM A - barM B := by ext; simp

@[simp] lemma barM_smul (c : ℂ) (A : Matrix ι κ ℂ) :
    barM (c • A) = conj c • barM A := by ext; simp
@[simp] lemma barM_real_smul (r : ℝ) (A : Matrix ι κ ℂ) :
    barM (r • A) = r • barM A := by ext; simp [Complex.real_smul]

@[simp] lemma barM_one [DecidableEq ι] : barM (1 : Matrix ι ι ℂ) = 1 := by
  rw [barM_eq, conjTranspose_one, transpose_one]

@[simp] lemma barM_mul [Fintype κ] (A : Matrix ι κ ℂ) (B : Matrix κ σ ℂ) :
    barM (A*B) = barM A * barM B := Matrix.map_mul

@[simp] lemma barM_inv [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    barM A⁻¹ = (barM A)⁻¹ := by
  rw [barM_eq, barM_eq, conjTranspose_nonsing_inv, transpose_nonsing_inv]

lemma star_mv [Fintype κ] (A : Matrix ι κ ℂ) (x) :
    star (A *ᵥ x) = barM A *ᵥ star x := by rw [barM_eq, mulVec_transpose, star_mulVec]

lemma conj_dot [Fintype ι] (x y : ι → ℂ) :
    conj (x ⬝ᵥ y) = star x ⬝ᵥ star y := by simp [dotProduct]

@[simp] lemma norm_barM [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    ‖barM A‖ = ‖A‖ := by rw [barM_eq, norm_transpose, norm_conjTranspose]

lemma continuous_barM : Continuous (barM (ι:=ι) (κ:=κ)) := by
  rw [show barM = fun A : Matrix ι κ ℂ => Aᴴᵀ from funext barM_eq]
  fun_prop

/-- Conjugate submodule. -/
def barV (V : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) := {
  carrier := {x | star x ∈ V}
  , add_mem' := by simp; exact V.add_mem
  zero_mem' := by simp
  smul_mem' := by simp; exact fun _ _ => V.smul_mem _ }

lemma mem_barV {V : Submodule ℂ (ι → ℂ)} {x} : x ∈ barV V ↔ star x ∈ V := Iff.rfl

@[simp] lemma star_mem_barV {V : Submodule ℂ (ι → ℂ)} {x} :
    star x ∈ barV V ↔ x ∈ V := by simp [mem_barV]

@[simp] lemma barV_barV (V : Submodule ℂ (ι → ℂ)) : barV (barV V) = V := by
  ext; simp [mem_barV]

lemma barV_eq_self {V : Submodule ℂ (ι → ℂ)} (h : ∀ x ∈ V, star x ∈ V) :
    barV V = V := (show V ≤ barV V from h).antisymm' (fun x hx => by simpa using h _ hx)

lemma star_mem_real {V : Submodule ℂ (ι → ℂ)} (h : barV V = V) {x} :
    star x ∈ V ↔ x ∈ V := by nth_rw 1 [← h]; exact star_mem_barV

/-- Real part as complex vector. -/
def vx : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) where
  toFun x i := (x i).re
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp [Complex.real_smul]

/-- Imaginary part as complex vector. -/
def vy : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) where
  toFun x i := (x i).im
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp [Complex.real_smul]

@[simp] lemma vx_apply (x : ι → ℂ) (i) : vx x i = (x i).re := rfl
@[simp] lemma vy_apply (x : ι → ℂ) (i) : vy x i = (x i).im := rfl

@[simp] lemma vx_add_vy (x : ι → ℂ) : vx x + I • vy x = x := by funext; apply Complex.ext <;> simp

@[simp] lemma vx_sub_vy (x : ι → ℂ) : vx x - I • vy x = star x := by funext; apply Complex.ext <;> simp

@[simp] lemma vx_star (x : ι → ℂ) : vx (star x) = vx x := by ext; simp
@[simp] lemma vy_star (x : ι → ℂ) : vy (star x) = -vy x := by ext; simp
@[simp] lemma star_vx (x : ι → ℂ) : star (vx x) = vx x := by ext; simp
@[simp] lemma star_vy (x : ι → ℂ) : star (vy x) = vy x := by ext; simp

@[simp] lemma vx_I (x : ι → ℂ) : vx (I • x) = -vy x := by ext; simp
@[simp] lemma vy_I (x : ι → ℂ) : vy (I • x) = vx x := by ext; simp

lemma vx_eq (x : ι → ℂ) : vx x = (2 : ℂ)⁻¹ • (x + star x) := by
  funext; apply Complex.ext <;> simp
  ring

lemma vy_eq (x : ι → ℂ) : vy x = (I / 2) • (star x - x) := by
  funext; apply Complex.ext <;> simp
  ring

lemma vx_real {x : ι → ℂ} (h : star x = x) : vx x = x := by
  rw [vx_eq, h, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

lemma vy_real {x : ι → ℂ} (h : star x = x) : vy x = 0 := by rw [vy_eq, h]; simp

@[simp] lemma vx_vx (x : ι → ℂ) : vx (vx x) = vx x := vx_real (star_vx _)
@[simp] lemma vy_vx (x : ι → ℂ) : vy (vx x) = 0 := vy_real (star_vx _)
@[simp] lemma vx_vy (x : ι → ℂ) : vx (vy x) = vy x := vx_real (star_vy _)
@[simp] lemma vy_vy (x : ι → ℂ) : vy (vy x) = 0 := vy_real (star_vy _)

lemma vx_mem {V : Submodule ℂ (ι → ℂ)} (h : barV V = V) {x} (hx : x ∈ V) :
    vx x ∈ V := vx_eq x ▸ V.smul_mem _ (V.add_mem hx ((star_mem_real h).mpr hx))

lemma vy_mem {V : Submodule ℂ (ι → ℂ)} (h : barV V = V) {x} (hx : x ∈ V) :
    vy x ∈ V := vy_eq x ▸ V.smul_mem _ (V.sub_mem ((star_mem_real h).mpr hx) hx)

lemma vx_mv [Fintype κ] {A : Matrix ι κ ℂ} (h : barM A = A) (x) :
    vx (A *ᵥ x) = A *ᵥ vx x := by simp only [vx_eq, star_mv, h, mulVec_smul, mulVec_add]

lemma vy_mv [Fintype κ] {A : Matrix ι κ ℂ} (h : barM A = A) (x) :
    vy (A *ᵥ x) = A *ᵥ vy x := by simp only [vy_eq, star_mv, h, mulVec_smul, mulVec_sub]

/-- Alternating pairing over the reals (complexified). -/
structure Pairing (ι : Type*) where
  mat : Matrix ι ι ℂ
  skew : matᵀ = -mat
  real : barM mat = mat

namespace Pairing

variable [Fintype ι] (ω : Pairing ι) {x y : ι → ℂ}

def bilin : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x ⬝ᵥ (ω.mat *ᵥ y))
    (by simp [add_dotProduct]) (by simp [smul_dotProduct])
    (by simp [dotProduct_add, mulVec_add]) (by simp [dotProduct_smul, mulVec_smul])

lemma bilin_eq (x y) : ω.bilin x y = x ⬝ᵥ (ω.mat *ᵥ y) := rfl

def rad : Submodule ℂ (ι → ℂ) := LinearMap.ker ω.mat.mulVecLin

lemma comm (x y) : ω.bilin x y = -ω.bilin y x := by
  rw [bilin_eq, bilin_eq, dotProduct_mulVec, ← mulVec_transpose, skew, neg_mulVec,
    neg_dotProduct, dotProduct_comm]

@[simp] lemma self (x) : ω.bilin x x = 0 := by
  have h : 2 * ω.bilin x x = 0 := two_mul _ |>.trans (eq_neg_iff_add_eq_zero.mp (ω.comm x x))
  simpa using h

@[simp] lemma conj_bilin (x y) : conj (ω.bilin x y) = ω.bilin (star x) (star y) := by
  rw [bilin_eq, bilin_eq, conj_dot, star_mv, real]

lemma mem_rad : x ∈ ω.rad ↔ ω.mat *ᵥ x = 0 := Iff.rfl

lemma rad_right (hy : y ∈ ω.rad) (x) : ω.bilin x y = 0 := by
  rw [bilin_eq, ω.mem_rad.mp hy, dotProduct_zero]

lemma rad_left (hx : x ∈ ω.rad) (y) : ω.bilin x y = 0 := by
  rw [comm, ω.rad_right hx, neg_zero]

lemma rad_iff_right : y ∈ ω.rad ↔ ∀ x, ω.bilin x y = 0 := by
  classical
  refine ⟨ω.rad_right, fun h => ω.mem_rad.mpr (funext fun i => ?_)⟩
  simpa [bilin_eq] using h (Pi.single i 1)

lemma rad_iff_left : x ∈ ω.rad ↔ ∀ y, ω.bilin x y = 0 :=
  ⟨ω.rad_left, fun h => ω.rad_iff_right.mpr fun y => by rw [comm, h, neg_zero]⟩

@[simp] lemma barV_rad : barV ω.rad = ω.rad := by
  apply barV_eq_self
  simp only [mem_rad]
  intro x hx
  simpa [star_mv, real] using congrArg star hx

lemma single [DecidableEq ι] (i j) :
    ω.bilin (Pi.single i 1) (Pi.single j 1) = ω.mat i j := by
  rw [bilin_eq, single_dotProduct, mulVec_single]; simp

lemma preserve_iff [Fintype κ] (ν : Pairing κ) (A : Matrix ι κ ℂ) :
    (∀ x y, ω.bilin (A *ᵥ x) (A *ᵥ y) = ν.bilin x y) ↔ Aᵀ * ω.mat * A = ν.mat := by
  classical
  have alg (x y) : ω.bilin (A *ᵥ x) (A *ᵥ y) = x ⬝ᵥ ((Aᵀ * ω.mat * A) *ᵥ y) := by
    rw [bilin_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  refine ⟨fun h => ext_iff_mulVec.mpr fun y => funext fun i => ?_,
    fun h x y => by rw [alg, h, bilin_eq]⟩
  simpa only [alg, ν.bilin_eq, single_dotProduct, one_mul] using h (Pi.single i 1) y

def area (p : ι → ℂ) : ℝ := (ω.bilin (vx p) (vy p)).re

lemma ofReal_area (p) : (ω.area p : ℂ) = ω.bilin (vx p) (vy p) := by
  exact Complex.conj_eq_iff_re.mp (by simp)

lemma area_eq (p) : (ω.area p : ℂ) = I / 2 * ω.bilin p (star p) := by
  rw [ofReal_area, vx_eq, vy_eq]
  simp
  rw [ω.comm (star p) p]
  ring

@[simp] lemma area_star (p) : ω.area (star p) = -ω.area p := by simp [area]

@[simp] lemma area_smul (c : ℂ) (p) : ω.area (c • p) = ‖c‖^2 * ω.area p := by
  apply Complex.ofReal_injective
  rw [area_eq, Complex.ofReal_mul, area_eq, Complex.ofReal_pow, ← Complex.mul_conj']
  simp [star_smul]; ring

@[simp] lemma area_real_smul (r : ℝ) (p) : ω.area (r • p) = r^2 * ω.area p := by
  simpa using ω.area_smul (r : ℂ) p

lemma area_add_rad (hy : y ∈ ω.rad) (x) : ω.area (x+y) = ω.area x := by
  apply Complex.ofReal_injective
  have hy' : star y ∈ ω.rad := (star_mem_real (barV_rad _)).mpr hy
  simp [area_eq, ω.rad_right hy', ω.rad_left hy]

lemma continuous_bilin {X : Type*} [TopologicalSpace X] {f g : X → ι → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => ω.bilin (f x) (g x) := by simp only [bilin_eq]; fun_prop

lemma continuous_area : Continuous ω.area := by
  have : Continuous fun p => (ω.area p : ℂ) := by simp only [area_eq]; fun_prop
  have h := Complex.continuous_re.comp this
  exact h

end Pairing
end OAI.NumberTheory.Transcendence.Arcs

end
end
end

-- OAI.NumberTheory.Transcendence.Arcs.Conjugate
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs

open Matrix

abbrev Galois := ℂ ≃+* ℂ

variable {ι : Type*}

local instance fieldsch19112p0 : OAI.schProjectionType (@RingHomInvPair.of_ringEquiv) := @RingHomInvPair.of_ringEquiv
local instance fieldsch19112p1 : OAI.schProjectionType (@RingHomInvPair.of_ringEquiv_symm) := @RingHomInvPair.of_ringEquiv_symm

/-- Coordinatewise scalar automorphism as a semilinear equivalence. -/
def conjugateLinear (σ : Galois) : (ι → ℂ) ≃ₛₗ[(σ : ℂ →+* ℂ)] (ι → ℂ) where
  toFun := fun v => σ ∘ v
  invFun := fun v => σ.symm ∘ v
  left_inv _ := funext fun _ => σ.left_inv _
  right_inv _ := funext fun _ => σ.right_inv _
  map_add' _ _ := funext fun _ => map_add σ _ _
  map_smul' _ _ := funext fun _ => map_mul σ _ _

/-- Apply an automorphism to a subspace, via coordinates. -/
def conjugate (σ : Galois) :
    Submodule ℂ (ι → ℂ) ≃o Submodule ℂ (ι → ℂ) :=
  Submodule.orderIsoMapComap (conjugateLinear σ)

theorem coe_conjugate (σ : Galois) (V : Submodule ℂ (ι → ℂ)) :
    (conjugate σ V : Set (ι → ℂ)) = (σ ∘ ·) '' (V : Set (ι → ℂ)) := rfl

variable {σ τ : Galois} {U V : Submodule ℂ (ι → ℂ)} {x : ι → ℂ}

theorem mem_conjugate : x ∈ conjugate σ V ↔ σ.symm ∘ x ∈ V :=
  V.mem_map_equiv (e := conjugateLinear σ)

@[simp]
theorem comp_mem_conjugate : σ ∘ x ∈ conjugate σ V ↔ x ∈ V := by
  rw [mem_conjugate, show σ.symm ∘ σ ∘ x = x from funext fun _ => σ.left_inv _]

@[simp]
theorem conjugate_one (V : Submodule ℂ (ι → ℂ)) : conjugate 1 V = V :=
  Submodule.ext fun _ => mem_conjugate

theorem conjugate_mul (σ τ : Galois) (V : Submodule ℂ (ι → ℂ)) :
    conjugate (σ * τ) V = conjugate σ (conjugate τ V) := by
  ext x
  rw [mem_conjugate, mem_conjugate, mem_conjugate]; rfl

/-- Finite orbit under conjugation (for finite ι: definition over algebraic numbers). -/
def Algebraic (V : Submodule ℂ (ι → ℂ)) : Prop :=
  (Set.range fun σ => conjugate σ V).Finite

/-- The subspace is real, meaning defined over ℝ. -/
def RealSubspace (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ ⦃x⦄, x ∈ V → star x ∈ V

/-- All conjugate subspaces are real. -/
def FullyReal (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ σ, RealSubspace (conjugate σ V)

theorem FullyReal.real (h : FullyReal V) : RealSubspace V := by simpa using h 1

theorem Algebraic.conj (h : Algebraic V) (σ : Galois) :
    Algebraic (conjugate σ V) :=
  h.subset (by rintro _ ⟨τ, rfl⟩; exact ⟨_, conjugate_mul _ _ _⟩)

theorem FullyReal.conj (h : FullyReal V) (σ : Galois) :
    FullyReal (conjugate σ V) := by
  intro τ
  rw [← conjugate_mul]
  apply h

/-- Complex conjugation automorphism. -/
def conjugation : Galois where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' := map_mul (starRingEnd ℂ)
  map_add' := star_add

theorem realSubspace_iff : RealSubspace V ↔ conjugate conjugation V = V := by
  constructor
  · intro h
    ext x
    rw [mem_conjugate]
    change star x ∈ V ↔ _
    exact ⟨fun hx => star_star x ▸ h hx, fun hx => h hx⟩
  · intro h x hx
    rw [← h]
    exact (comp_mem_conjugate (σ := conjugation)).2 hx

variable {κ : Type*}

theorem conjugate_mulVec [Fintype ι] (σ : Galois) (A : Matrix κ ι ℂ) (x : ι → ℂ) :
    σ ∘ (A *ᵥ x) = A.map σ *ᵥ (σ ∘ x) :=
  funext ((σ : ℂ →+* ℂ).map_mulVec A x)

theorem conjugate_map [Fintype ι] (A : Matrix κ ι ℂ) (V : Submodule ℂ (ι → ℂ)) (σ : Galois) :
    conjugate σ (V.map A.mulVecLin) = (conjugate σ V).map (A.map σ).mulVecLin := by
  apply SetLike.coe_injective
  rw [coe_conjugate, Submodule.map_coe, Submodule.map_coe, coe_conjugate, Set.image_image,
    Set.image_image]
  apply Set.image_congr
  intro x _
  exact conjugate_mulVec σ A x

theorem RealSubspace.map [Fintype ι] (h : RealSubspace V)
    {A : Matrix κ ι ℂ} (ha : A.map star = A) :
    RealSubspace (V.map A.mulVecLin) := by
  rw [realSubspace_iff, conjugate_map, realSubspace_iff.1 h,
    show A.map conjugation = A from ha]

theorem Algebraic.map_of_finite [Fintype ι] (h : Algebraic V) {A : Matrix κ ι ℂ}
    (ha : (Set.range fun σ : Galois => A.map σ).Finite) :
    Algebraic (V.map A.mulVecLin) :=
  (Set.Finite.image2 (fun (A : Matrix κ ι ℂ) (V : Submodule ℂ (ι → ℂ)) => V.map A.mulVecLin)
    ha h).subset (by
      rintro _ ⟨σ, rfl⟩
      exact ⟨A.map σ, ⟨σ, rfl⟩, conjugate σ V, ⟨σ, rfl⟩, (conjugate_map A V σ).symm⟩)

theorem Algebraic.of_fixed (h : ∀ σ, conjugate σ V = V) :
    Algebraic V := by simp [Algebraic, h]

theorem FullyReal.of_fixed (h : ∀ σ, conjugate σ V = V) :
    FullyReal V := by simp [FullyReal, realSubspace_iff, h]

theorem Algebraic.map [Fintype ι] (h : Algebraic V)
    {A : Matrix κ ι ℂ} (ha : ∀ σ : Galois, A.map σ = A) :
    Algebraic (V.map A.mulVecLin) :=
  h.map_of_finite (by simp [ha])

theorem FullyReal.map [Fintype ι] (h : FullyReal V)
    {A : Matrix κ ι ℂ} (ha : ∀ σ : Galois, A.map σ = A) :
    FullyReal (V.map A.mulVecLin) := by
  intro σ
  rw [conjugate_map, ha]
  exact (h σ).map (ha conjugation)

theorem Algebraic.inf (hU : Algebraic U) (hV : Algebraic V) :
    Algebraic (U ⊓ V) :=
  (Set.Finite.image2 (· ⊓ ·) hU hV).subset (by
    rintro _ ⟨σ, rfl⟩
    exact ⟨_, ⟨σ, rfl⟩, _, ⟨σ, rfl⟩, (map_inf (conjugate σ) U V).symm⟩)

theorem Algebraic.sup (hU : Algebraic U) (hV : Algebraic V) :
    Algebraic (U ⊔ V) :=
  (Set.Finite.image2 (· ⊔ ·) hU hV).subset (by
    rintro _ ⟨σ, rfl⟩
    exact ⟨_, ⟨σ, rfl⟩, _, ⟨σ, rfl⟩, (map_sup (conjugate σ) U V).symm⟩)

end OAI.NumberTheory.Transcendence.Arcs

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.SL2Defs
section

/-! # Coordinates on SL₂(ℝ)

Public definitions for expanding arcs and related dynamics. See SL2 for theorems.
Matrices act on the left on columns. `geo` uses time base 2.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SL2

open Matrix

abbrev G := SpecialLinearGroup (Fin 2) ℝ

def rot (t : ℝ) : G :=
  ⟨!![Real.cos t, -Real.sin t; Real.sin t, Real.cos t], by
    simpa [sq] using Real.cos_sq_add_sin_sq t⟩

def hor (r : ℝ) : G :=
  ⟨!![1, r; 0, 1], by simp⟩

def low (r : ℝ) : G :=
  ⟨!![1, 0; r, 1], by simp⟩

def geo (t : ℝ) : G :=
  SpecialLinearGroup.diag2 ((2 : ℝ) ^ t) (by positivity)

/-- ℝ² realized by ℂ. -/
def act (g : G) : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap {
  toFun z := ⟨g 0 0 * z.re + g 0 1 * z.im, g 1 0 * z.re + g 1 1 * z.im⟩
  map_add' := by intros; apply Complex.ext <;> simp <;> ring
  map_smul' := by intros; apply Complex.ext <;> simp <;> ring
}

def stretch (g : G) : ℝ := ‖act g‖

open scoped Matrix.Norms.Elementwise in
/-- The elementwise (max) ambient distance on G. -/
scoped instance : MetricSpace G :=
  inferInstanceAs <| MetricSpace (Subtype _)

end OAI.NumberTheory.Transcendence.SL2

end
end
end

-- OAI.NumberTheory.Transcendence.Arcs.BlockPairing
section

/-!
# Block diagonal pairings

* `Blocks.Splits` for spaces stable under the componentwise action.
* `BlockPairing` extends `Blocks` and `Pairing`. `parts`: the tuple of alternating pairings.
* `BlockPairing.Triple`: spaces closed under a ternary product defined using this tuple.
* `BlockPairing.Tied`: equivalence relation tying blocks by equality of forms on a subspace.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs
open Matrix
open scoped ComplexConjugate

variable {ι I : Type*} {V : Submodule ℂ (ι → ℂ)}

namespace Blocks

variable {x y : ι → ℂ} {S : Blocks ι I}

/-- Stable by all componentwise scalars. -/
def Splits (S : Blocks ι I) (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ (c : I → ℂ) ⦃x⦄, x ∈ V → S.scale c x ∈ V

theorem splits_top : S.Splits ⊤ := fun _ _ _ => Submodule.mem_top

theorem Splits.cut (h : S.Splits V) (b : Set I) (hx : x ∈ V) : S.cut b x ∈ V :=
  h _ hx

theorem Splits.atBlock (h : S.Splits V) (i : I) (hx : x ∈ V) : S.atBlock i x ∈ V :=
  h _ hx

theorem splits_iff [Finite I] :
    S.Splits V ↔ ∀ i : I, ∀ x ∈ V, S.atBlock i x ∈ V := by
  refine ⟨fun h i _ => h.atBlock i, fun h c x hx => ?_⟩
  cases nonempty_fintype I
  rw [S.scale_eq_sum]
  exact V.sum_mem fun i _ => V.smul_mem _ (h i x hx)

theorem Splits.mem_iff [Finite I] (h : S.Splits V) :
    x ∈ V ↔ ∀ i, S.atBlock i x ∈ V := by
  cases nonempty_fintype I
  refine ⟨fun hx i => h.atBlock i hx, fun hi => ?_⟩
  rw [← S.sum_atBlock x]
  exact V.sum_mem fun i _ => hi i

theorem Splits.join [Finite I] (h : S.Splits V) {f : I → ι → ℂ}
    (hf : ∀ i, f i ∈ V) : S.join f ∈ V :=
  h.mem_iff.mpr fun i => by rw [atBlock_join]; exact h.atBlock i (hf i)

variable (S)

theorem cut_vx (b : Set I) (p : ι → ℂ) : S.cut b (vx p) = vx (S.cut b p) := by
  rw [vx_eq, map_smul, map_add, cut_star, ← vx_eq]

theorem cut_vy (b : Set I) (p : ι → ℂ) : S.cut b (vy p) = vy (S.cut b p) := by
  rw [vy_eq, map_smul, map_sub, cut_star, ← vy_eq]

theorem atBlock_vx (i : I) (p : ι → ℂ) : S.atBlock i (vx p) = vx (S.atBlock i p) :=
  S.cut_vx _ _

theorem atBlock_vy (i : I) (p : ι → ℂ) : S.atBlock i (vy p) = vy (S.atBlock i p) :=
  S.cut_vy _ _

end Blocks

/-- A pairing and a decomposition into pairwise orthogonal blocks. -/
structure BlockPairing (ι I : Type*) extends Blocks ι I, Pairing ι where
  aligned : toBlocks.Aligned mat

namespace BlockPairing
open Pairing Blocks

section
variable [Fintype ι] (ω : BlockPairing ι I)

/-- The tuple of alternating forms. -/
def parts : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] (I → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y i => ω.bilin (ω.atBlock i x) y)
    (by intros; funext; simp) (by intros; funext; simp)
    (by intros; funext; simp) (by intros; funext; simp)

variable (x y : ι → ℂ)

/-- Left-slot definition. -/
theorem parts_apply (i : I) :
    ω.parts x y i = ω.bilin (ω.atBlock i x) y := rfl

theorem bilin_scale (c : I → ℂ) :
    ω.bilin (ω.scale c x) y = ω.bilin x (ω.scale c y) := by
  rw [bilin_eq, bilin_eq, scale_dot, ω.aligned.scale_mulVec]

theorem bilin_cut (b : Set I) :
    ω.bilin (ω.cut b x) y = ω.bilin x (ω.cut b y) :=
  ω.bilin_scale ..

theorem bilin_atBlock (i : I) :
    ω.bilin (ω.atBlock i x) y = ω.bilin x (ω.atBlock i y) :=
  ω.bilin_scale ..

theorem parts_apply' (i : I) :
    ω.parts x y i = ω.bilin x (ω.atBlock i y) :=
  ω.bilin_atBlock ..

theorem parts_eq (i : I) :
    ω.parts x y i = ω.bilin (ω.atBlock i x) (ω.atBlock i y) := by
  rw [parts_apply', bilin_atBlock]; simp

theorem parts_sum [Fintype I] :
    ∑ i, ω.parts x y i = ω.bilin x y := by
  simp_rw [parts_apply']
  rw [← map_sum, sum_atBlock]

theorem parts_comm : ω.parts x y = -ω.parts y x := by
  funext i
  rw [Pi.neg_apply, parts_eq, parts_eq, ω.comm]

@[simp] theorem parts_self : ω.parts x x = 0 := by funext; simp [parts_eq]

@[simp] theorem star_parts : star (ω.parts x y) = ω.parts (star x) (star y) := by
  funext; simp [parts_apply, atBlock_star]

theorem parts_scale_left (c : I → ℂ) :
    ω.parts (ω.scale c x) y = c * ω.parts x y := by
  funext; simp [parts_apply]

theorem parts_scale_right (c : I → ℂ) :
    ω.parts x (ω.scale c y) = c * ω.parts x y := by
  funext; simp [parts_apply']

theorem parts_cut_left (b : Set I) :
    ω.parts (ω.cut b x) y = b.indicator (ω.parts x y) := by
  rw [cut, parts_scale_left]
  funext i; by_cases h : i ∈ b <;> simp [h]

theorem parts_cut_right (b : Set I) :
    ω.parts x (ω.cut b y) = b.indicator (ω.parts x y) := by
  rw [cut, parts_scale_right]
  funext i; by_cases h : i ∈ b <;> simp [h]

@[simp] theorem parts_atBlock_left (i : I) :
    ω.parts (ω.atBlock i x) y i = ω.parts x y i := by
  simp [atBlock, parts_cut_left]

@[simp] theorem parts_atBlock_right (i : I) :
    ω.parts x (ω.atBlock i y) i = ω.parts x y i := by
  simp [atBlock, parts_cut_right]

@[simp] theorem parts_join_left (f : I → ι → ℂ) (i : I) :
    ω.parts (ω.join f) y i = ω.parts (f i) y i := by simp [parts_apply]

@[simp] theorem parts_join_right (f : I → ι → ℂ) (i : I) :
    ω.parts x (ω.join f) i = ω.parts x (f i) i := by simp [parts_apply']

theorem splits_rad : ω.Splits ω.rad := by
  intro c v hv
  rw [mem_rad, ← ω.aligned.scale_mulVec, ω.mem_rad.mp hv, map_zero]

variable {x y}

theorem parts_rad_right (hy : y ∈ ω.rad) (x) : ω.parts x y = 0 :=
  funext fun _ => ω.rad_right hy _

theorem parts_rad_left (hx : x ∈ ω.rad) (y) : ω.parts x y = 0 := by
  rw [parts_comm, ω.parts_rad_right hx, neg_zero]

theorem parts_congr {u v} (hx : x - u ∈ ω.rad) (hy : y - v ∈ ω.rad) :
    ω.parts x y = ω.parts u v := by
  have ex := ω.parts_rad_left hx y
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at ex
  have ey := ω.parts_rad_right hy u
  rw [map_sub, sub_eq_zero] at ey
  exact ex.trans ey

/-- Component areas of a period vector. -/
def areas (p : ι → ℂ) (i : I) : ℝ := ω.area (ω.atBlock i p)

theorem ofReal_areas (p : ι → ℂ) (i : I) :
    (ω.areas p i : ℂ) = ω.parts (vx p) (vy p) i := by
  rw [areas, ofReal_area, parts_eq, atBlock_vx, atBlock_vy]

theorem areas_eq (p : ι → ℂ) (i : I) :
    (ω.areas p i : ℂ) = Complex.I / 2 * ω.parts p (star p) i := by
  rw [areas, area_eq, parts_eq, atBlock_star]

theorem areas_sum [Fintype I] (p : ι → ℂ) : ∑ i, ω.areas p i = ω.area p := by
  apply Complex.ofReal_injective
  simp [ofReal_areas, parts_sum, ofReal_area]

theorem areas_eq_one (p : ι → ℂ) :
    ω.areas p = 1 ↔ ω.parts (vx p) (vy p) = 1 := by
  rw [funext_iff, funext_iff]
  simp [← ofReal_areas]

@[simp] theorem areas_scale (c : I → ℂ) (p : ι → ℂ) (i : I) :
    ω.areas (ω.scale c p) i = ‖c i‖ ^ 2 * ω.areas p i := by simp [areas]

@[simp] theorem areas_scale_real (c : I → ℝ) (p : ι → ℂ) (i : I) :
    ω.areas (ω.scale (fun j => (c j : ℂ)) p) i = (c i) ^ 2 * ω.areas p i := by
  rw [areas_scale]
  simp

theorem areas_add_rad (hy : y ∈ ω.rad) (p) : ω.areas (p + y) = ω.areas p := by
  funext i
  rw [areas, areas, map_add, ω.area_add_rad (ω.splits_rad.atBlock i hy)]

theorem continuous_parts {X : Type*} [TopologicalSpace X] {f g : X → ι → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => ω.parts (f x) (g x) := by
  refine continuous_pi fun i => ?_
  simp only [parts_apply]
  exact ω.continuous_bilin ((ω.atBlock (R := ℂ) i).continuous_of_finiteDimensional.comp hf) hg

theorem continuous_areas : Continuous ω.areas :=
  continuous_pi fun i => ω.continuous_area.comp
    (ω.atBlock (R := ℂ) i).continuous_of_finiteDimensional

/-- Closed under the ternary operation of scaling a member by a pairing between members. -/
def Triple (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ ⦃x y z⦄, x ∈ V → y ∈ V → z ∈ V → ω.scale (ω.parts x y) z ∈ V

theorem triple_of_splits (h : ω.Splits V) : ω.Triple V :=
  fun _ _ _ _ _ hz => h _ hz

/-- Two components tied together: their pairings agree on V. -/
def Tied (V : Submodule ℂ (ι → ℂ)) (i j : I) : Prop :=
  ∀ ⦃x y⦄, x ∈ V → y ∈ V → ω.parts x y i = ω.parts x y j

variable {ω} {i j k : I}

namespace Tied

theorem refl (i : I) : ω.Tied V i i :=
  fun _ _ _ _ => rfl

theorem symm (h : ω.Tied V i j) : ω.Tied V j i :=
  fun _ _ hx hy => (h hx hy).symm

theorem trans (h : ω.Tied V i j) (h' : ω.Tied V j k) : ω.Tied V i k :=
  fun _ _ hx hy => (h hx hy).trans (h' hx hy)

theorem areas_eq (h : ω.Tied V i j) {p} (hx : vx p ∈ V) (hy : vy p ∈ V) :
    ω.areas p i = ω.areas p j :=
  Complex.ofReal_injective (by rw [ofReal_areas, ofReal_areas, h hx hy])

theorem eq_of_splits (h : ω.Tied V i j) (s : ω.Splits V) (hx : x ∈ V) (hy : y ∈ V)
    (ne : ω.parts x y i ≠ 0) : i = j := by
  by_contra e
  have t := h (s.atBlock i hx) hy
  rw [parts_atBlock_left, atBlock, parts_cut_left,
    Set.indicator_of_notMem (by simpa using Ne.symm e)] at t
  exact ne t

end Tied

theorem tied_equivalence : Equivalence (ω.Tied V) := ⟨.refl, .symm, .trans⟩

end

end BlockPairing
open Pairing Blocks

section sigma
variable {κ : I → Type*}

namespace Blocks

theorem project_star (i : I) (p : (Σ i, κ i) → ℂ) :
    project i (star p) = star (project i p) := rfl

theorem project_vx (i : I) (p : (Σ i, κ i) → ℂ) :
    project i (vx p) = vx (project i p) := rfl

theorem project_vy (i : I) (p : (Σ i, κ i) → ℂ) :
    project i (vy p) = vy (project i p) := rfl

theorem embed_star (i : I) (x : κ i → ℂ) :
    embed i (star x) = star (embed i x) := by
  refine project_ext fun j => ?_
  rw [project_star]
  obtain rfl | h := eq_or_ne j i <;> simp [*]

theorem embed_vx (i : I) (x : κ i → ℂ) :
    embed i (vx x) = vx (embed i x) := by
  rw [vx_eq, vx_eq, map_smul, map_add, embed_star]

theorem embed_vy (i : I) (x : κ i → ℂ) :
    embed i (vy x) = vy (embed i x) := by
  rw [vy_eq, vy_eq, map_smul, map_sub, embed_star]

theorem dot_sigma {R : Type*} [CommRing R] [Fintype I] [∀ i, Fintype (κ i)]
    (x y : (Σ i, κ i) → R) :
    x ⬝ᵥ y = ∑ i, project i x ⬝ᵥ project i y :=
  Fintype.sum_sigma _

end Blocks

variable [DecidableEq I]

@[simp] theorem barM_blockDiagonal' {μ : I → Type*} (A : ∀ i, Matrix (κ i) (μ i) ℂ) :
    barM (blockDiagonal' A) = blockDiagonal' (fun i => barM (A i)) :=
  blockDiagonal'_map A _ (map_zero conj)

namespace BlockPairing
variable (ω : ∀ i, Pairing (κ i))

/-- Orthogonal direct sum. -/
def sigma : BlockPairing (Σ i, κ i) I where
  toBlocks := Blocks.sigma κ
  mat := blockDiagonal' (fun i => (ω i).mat)
  skew := by
    rw [blockDiagonal'_transpose, ← blockDiagonal'_neg]
    exact congrArg blockDiagonal' (funext fun i => (ω i).skew)
  real := by simp [real]
  aligned := aligned_blockDiagonal _

@[simp] theorem sigma_toBlocks : (sigma ω).toBlocks = Blocks.sigma κ := rfl

@[simp] theorem sigma_mat : (sigma ω).mat = blockDiagonal' (fun i => (ω i).mat) := rfl

variable [Fintype I] [∀ i, Fintype (κ i)]

theorem sigma_bilin (x y) :
    (sigma ω).bilin x y = ∑ i, (ω i).bilin (project i x) (project i y) := by
  rw [bilin_eq, dot_sigma]
  simp [bilin_eq]

@[simp] theorem sigma_parts (x y) (i : I) :
    (sigma ω).parts x y i = (ω i).bilin (project i x) (project i y) := by
  rw [parts_apply, sigma_bilin, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

@[simp] theorem sigma_areas (p) (i : I) :
    (sigma ω).areas p i = (ω i).area (project i p) :=
  Complex.ofReal_injective (by rw [ofReal_areas, sigma_parts, project_vx, project_vy, ofReal_area])

theorem sigma_area (p) :
    (sigma ω).area p = ∑ i, (ω i).area (project i p) := by
  rw [← (sigma ω).areas_sum]; simp

@[simp] theorem sigma_bilin_embed_left (i : I) (x y) :
    (sigma ω).bilin (embed i x) y = (ω i).bilin x (project i y) := by
  rw [sigma_bilin, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

@[simp] theorem sigma_bilin_embed_right (i : I) (x y) :
    (sigma ω).bilin x (embed i y) = (ω i).bilin (project i x) y := by
  rw [(sigma ω).comm, sigma_bilin_embed_left, ← (ω i).comm]

theorem sigma_rad {x} :
    x ∈ (sigma ω).rad ↔ ∀ i, project i x ∈ (ω i).rad := by
  simp only [mem_rad, sigma_mat]
  refine ⟨fun h i => by simpa using congrArg (project i) h, fun h => project_ext (fun i => ?_)⟩
  simpa using h i

@[simp] theorem sigma_rad_embed (i : I) (x) :
    embed i x ∈ (sigma ω).rad ↔ x ∈ (ω i).rad := by
  rw [sigma_rad]
  refine ⟨fun h => by simpa using h i, fun h j => ?_⟩
  obtain rfl | e := eq_or_ne j i <;> simp [*]

end BlockPairing
end sigma

/-! ## Multiplier algebra and ties -/

namespace Blocks

/-- The scalar tuples preserving a subspace. -/
def multipliers (S : Blocks ι I) (V : Submodule ℂ (ι → ℂ)) :
    Subalgebra ℂ (I → ℂ) := {
  carrier := {c | ∀ ⦃x⦄, x ∈ V → S.scale c x ∈ V}
  mul_mem' ha hb x hx := by rw [← scale_scale]; exact ha (hb hx)
  , add_mem' ha hb x hx := by
    rw [map_add, LinearMap.add_apply]; exact V.add_mem (ha hx) (hb hx)
  algebraMap_mem' c x hx := by rw [S.scale.commutes]; exact V.smul_mem c hx }

theorem mem_multipliers {S : Blocks ι I} {c : I → ℂ} :
    c ∈ S.multipliers V ↔ ∀ ⦃x⦄, x ∈ V → S.scale c x ∈ V := Iff.rfl

/-- Elementary interpolation on a finite type. -/
theorem mem_pi_subalgebra {K : Type*} [Field K] [Finite I] (A : Subalgebra K (I → K))
    (c : I → K) (h : ∀ i j, (∀ a ∈ A, a i = a j) → c i = c j) : c ∈ A := by
  classical
  cases nonempty_fintype I
  have aux (s : Finset I) : ∃ a ∈ A, ∀ j ∈ s, a j = c j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, A.zero_mem, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a, ha, ea⟩ := ih
      by_cases e : a i = c i
      · exact ⟨a, ha, (Finset.forall_mem_insert ..).mpr ⟨e, ea⟩⟩
      have sep (j : s) : ∃ b ∈ A, b i = 1 ∧ b j = 0 := by
        have n : ¬ ∀ a ∈ A, a i = a j :=
          fun w => e (by rw [w a ha, h i j w, ea _ j.2])
        push Not at n
        obtain ⟨b, hb, ne⟩ := n
        exact ⟨(b i - b j)⁻¹ • (b - algebraMap K _ (b j)),
          A.smul_mem (A.sub_mem hb (A.algebraMap_mem _)) _,
          by simp [sub_ne_zero.mpr ne], by simp⟩
      choose b hb eb zb using sep
      refine ⟨a + (c i - a i) • ∏ j, b j,
        A.add_mem ha (A.smul_mem (prod_mem fun j _ => hb j) _),
        (Finset.forall_mem_insert ..).mpr ⟨by simp [Finset.prod_apply, eb], ?_⟩⟩
      intro j hj
      rw [Pi.add_apply, Pi.smul_apply, Finset.prod_apply,
        Finset.prod_eq_zero (Finset.mem_univ (⟨j,hj⟩ : s)) (zb _), smul_zero, add_zero, ea j hj]
  obtain ⟨a, ha, ea⟩ := aux Finset.univ
  exact (show a = c from funext fun j => ea j (Finset.mem_univ _)) ▸ ha

end Blocks

namespace BlockPairing

variable [Fintype ι] {ω : BlockPairing ι I} {x y : ι → ℂ} {i j : I}

theorem Tied.eq_of_multiplier (h : ω.Tied V i j) (hx : x ∈ V) (hy : y ∈ V)
    (ne : ω.parts x y i ≠ 0) {c : I → ℂ} (hc : c ∈ ω.multipliers V) :
    c i = c j := by
  have e := h (mem_multipliers.mp hc hx) hy
  rw [parts_scale_left, Pi.mul_apply, Pi.mul_apply, ← h hx hy] at e
  exact mul_right_cancel₀ ne e

namespace Triple

theorem parts_mem (h : ω.Triple V) (hx : x ∈ V) (hy : y ∈ V) :
    ω.parts x y ∈ ω.multipliers V :=
  mem_multipliers.mpr fun _ => h hx hy

variable [Finite I]

theorem multiplier_mem (h : ω.Triple V) (c : I → ℂ)
    (hc : ∀ i j, ω.Tied V i j → c i = c j) : c ∈ ω.multipliers V :=
  mem_pi_subalgebra _ _ fun i j e => hc i j fun _ _ hx hy => e _ (h.parts_mem hx hy)

theorem scale_mem (h : ω.Triple V) (c : I → ℂ)
    (hc : ∀ i j, ω.Tied V i j → c i = c j)
    (hx : x ∈ V) : ω.scale c x ∈ V :=
  mem_multipliers.mp (h.multiplier_mem c hc) hx

theorem splits (h : ω.Triple V) (e : ∀ i j, ω.Tied V i j → i = j) :
    ω.Splits V :=
  fun c _ => h.scale_mem c fun i j hij => congrArg c (e i j hij)

theorem splits_iff (h : ω.Triple V) (hx : x ∈ V) (hy : y ∈ V)
    (ne : ∀ i, ω.parts x y i ≠ 0) :
    ω.Splits V ↔ ∀ i j, ω.Tied V i j → i = j :=
  ⟨fun s i _ hij => hij.eq_of_splits s hx hy (ne i), h.splits⟩

theorem cut_mem (h : ω.Triple V) (b : Set I)
    (hb : ∀ i j, ω.Tied V i j → (i ∈ b ↔ j ∈ b))
    (hx : x ∈ V) : ω.cut b x ∈ V := by
  refine h.scale_mem _ (fun i j hij => ?_) hx
  by_cases hi : i ∈ b
  · simp [hi, (hb i j hij).mp hi]
  · simp [hi, (hb i j hij).not.mp hi]

theorem cut_tied_mem (h : ω.Triple V) (i : I) (hx : x ∈ V) :
    ω.cut {j | ω.Tied V i j} x ∈ V :=
  h.cut_mem _ (fun _ _ e => ⟨(·.trans e), (·.trans e.symm)⟩) hx

end Triple
end BlockPairing
end OAI.NumberTheory.Transcendence.Arcs

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.SL2
section

/-! # Coordinates on SL₂(ℝ)

See `SL2Defs` for conventions. Cartan and Iwasawa decompositions; estimates.
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SL2

open Filter Function Set Topology Matrix
open scoped Matrix.Norms.Elementwise Real

variable (g h : G) (t s r : ℝ)

protected lemma det (g : G) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two _, SpecialLinearGroup.det_coe]

protected lemma ext (ha : g 0 0 = h 0 0) (hb : g 0 1 = h 0 1)
    (hc : g 1 0 = h 1 0) (hd : g 1 1 = h 1 1) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

protected lemma mul_apply (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

protected lemma val_inv :
    g⁻¹.val = !![g 1 1, -(g 0 1); -(g 1 0), g 0 0] := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]

lemma val_geo : (geo t).val = !![2 ^ t, 0; 0, (2 ^ t)⁻¹] :=
  SpecialLinearGroup.diag2_coe' (by positivity)

@[simp] lemma geo_00 : geo t 0 0 = 2 ^ t := by simp [val_geo]
@[simp] lemma geo_01 : geo t 0 1 = 0 := by simp [val_geo]
@[simp] lemma geo_10 : geo t 1 0 = 0 := by simp [val_geo]
@[simp] lemma geo_11 : geo t 1 1 = (2 ^ t)⁻¹ := by simp [val_geo]

@[simp] lemma geo_zero : geo 0 = 1 := by
  apply SL2.ext <;> simp

lemma geo_add (s t : ℝ) : geo (s + t) = geo s * geo t := by
  apply SL2.ext <;> rw [SL2.mul_apply] <;> simp [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    mul_comm]

@[simp] lemma geo_inv : (geo t)⁻¹ = geo (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← geo_add, add_neg_cancel, geo_zero])

lemma continuous_geo : Continuous geo := by
  refine SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr ?_
  refine continuous_matrix (m := Fin 2) (n := Fin 2) (R := ℝ) fun i j => ?_
  change Continuous (fun r : ℝ => geo r i j)
  have hp : Continuous (fun r : ℝ => (2 : ℝ) ^ r) :=
    Real.continuous_const_rpow (by norm_num)
  fin_cases i <;> fin_cases j
  · change Continuous (fun r : ℝ => geo r 0 0)
    exact hp.congr (fun r => (geo_00 r).symm)
  · change Continuous (fun r : ℝ => geo r 0 1)
    exact continuous_const.congr (fun r => (geo_01 r).symm)
  · change Continuous (fun r : ℝ => geo r 1 0)
    exact continuous_const.congr (fun r => (geo_10 r).symm)
  · change Continuous (fun r : ℝ => geo r 1 1)
    exact (hp.inv₀ (fun r => (Real.rpow_pos_of_pos (by norm_num) r).ne')).congr
      (fun r => (geo_11 r).symm)

lemma val_hor : (hor t).val = !![1, t; 0, 1] := rfl

@[simp] lemma hor_00 : hor t 0 0 = 1 := rfl
@[simp] lemma hor_01 : hor t 0 1 = t := rfl
@[simp] lemma hor_10 : hor t 1 0 = 0 := rfl
@[simp] lemma hor_11 : hor t 1 1 = 1 := rfl

@[simp] lemma hor_zero : hor 0 = 1 := by
  apply SL2.ext <;> simp

lemma hor_add (s t : ℝ) : hor (s + t) = hor s * hor t := by
  apply SL2.ext <;> rw [SL2.mul_apply] <;> simp [add_comm]

@[simp] lemma hor_inv : (hor t)⁻¹ = hor (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← hor_add, add_neg_cancel, hor_zero])

lemma continuous_hor : Continuous hor := by
  refine SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr ?_
  refine continuous_matrix (m := Fin 2) (n := Fin 2) (R := ℝ) fun i j => ?_
  change Continuous (fun t : ℝ => hor t i j)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma val_low : (low t).val = !![1, 0; t, 1] := rfl

@[simp] lemma low_00 : low t 0 0 = 1 := rfl
@[simp] lemma low_01 : low t 0 1 = 0 := rfl
@[simp] lemma low_10 : low t 1 0 = t := rfl
@[simp] lemma low_11 : low t 1 1 = 1 := rfl

@[simp] lemma low_zero : low 0 = 1 := by
  apply SL2.ext <;> simp

lemma low_add (s t : ℝ) : low (s + t) = low s * low t := by
  apply SL2.ext <;> rw [SL2.mul_apply] <;> simp [add_comm]

@[simp] lemma low_inv : (low t)⁻¹ = low (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← low_add, add_neg_cancel, low_zero])

lemma continuous_low : Continuous low := by
  refine SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr ?_
  refine continuous_matrix (m := Fin 2) (n := Fin 2) (R := ℝ) fun i j => ?_
  change Continuous (fun t : ℝ => low t i j)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma val_rot : (rot t).val = !![Real.cos t, - Real.sin t; Real.sin t, Real.cos t] := rfl

@[simp] lemma rot_00 : rot t 0 0 = Real.cos t := rfl
@[simp] lemma rot_01 : rot t 0 1 = - Real.sin t := rfl
@[simp] lemma rot_10 : rot t 1 0 = Real.sin t := rfl
@[simp] lemma rot_11 : rot t 1 1 = Real.cos t := rfl

@[simp] lemma rot_zero : rot 0 = 1 := by
  apply SL2.ext <;> simp

lemma rot_add (s t : ℝ) : rot (s + t) = rot s * rot t := by
  apply SL2.ext <;> rw [SL2.mul_apply] <;> simp [Real.cos_add, Real.sin_add] <;> ring

@[simp] lemma rot_inv : (rot t)⁻¹ = rot (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← rot_add, add_neg_cancel, rot_zero])

lemma continuous_rot : Continuous rot := by
  refine SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr ?_
  refine continuous_matrix (m := Fin 2) (n := Fin 2) (R := ℝ) fun i j => ?_
  change Continuous (fun t : ℝ => rot t i j)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma four_rpow : (4 : ℝ)^t = (2^t)^2 := by
  rw [sq, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)]
  norm_num

lemma geo_mul_hor : geo t * hor r = hor (4^t * r) * geo t := by
  apply SL2.ext <;> rw [SL2.mul_apply, SL2.mul_apply] <;> simp
  rw [four_rpow]
  field_simp

lemma geo_mul_low : geo t * low r = low (r / 4^t) * geo t := by
  apply SL2.ext <;> rw [SL2.mul_apply, SL2.mul_apply] <;> simp
  rw [four_rpow]
  field_simp

lemma hor_mul_geo : hor r * geo t = geo t * hor (r / 4^t) := by
  rw [geo_mul_hor, mul_div_cancel₀ _ (by positivity)]

lemma low_mul_geo : low r * geo t = geo t * low (4^t * r) := by
  rw [geo_mul_low, mul_div_cancel_left₀ _ (by positivity)]

lemma geo_mul_rot_quarter : geo t * rot (π/2) = rot (π/2) * geo (-t) := by
  apply SL2.ext <;> rw [SL2.mul_apply, SL2.mul_apply] <;>
    simp [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

lemma hor_mul_rot_quarter : hor r * rot (π/2) = rot (π/2) * low (-r) := by
  apply SL2.ext <;> rw [SL2.mul_apply, SL2.mul_apply] <;> simp

lemma periodic_rot : Periodic rot (2 * π) := by
  intro t
  apply SL2.ext <;> simp

variable (z : ℂ)

lemma re_act : (act g z).re = g 0 0 * z.re + g 0 1 * z.im := rfl
lemma im_act : (act g z).im = g 1 0 * z.re + g 1 1 * z.im := rfl

lemma act_mul : act (g*h) = (act g).comp (act h) := by
  refine ContinuousLinearMap.ext fun z => Complex.ext ?_ ?_ <;>
    simp only [ContinuousLinearMap.comp_apply, re_act, im_act, SL2.mul_apply] <;> ring

lemma act_mul_apply : act (g*h) z = act g (act h z) := by rw [act_mul]; rfl

@[simp] lemma act_one : act 1 = ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun z => Complex.ext ?_ ?_ <;> simp [re_act, im_act]

@[simp] lemma act_inv_act : act g⁻¹ (act g z) = z := by simp [← act_mul_apply]

@[simp] lemma act_act_inv : act g (act g⁻¹ z) = z := by simp [← act_mul_apply]

lemma act_ne_zero {z : ℂ} (hz : z ≠ 0) : act g z ≠ 0 := fun h =>
  hz (by rw [← act_inv_act g z, h, map_zero])

lemma act_rot : act (rot t) z = Complex.exp (t * Complex.I) * z := by
  apply Complex.ext <;> simp [re_act, im_act, sub_eq_add_neg, add_comm]

@[simp] lemma norm_act_rot : ‖act (rot t) z‖ = ‖z‖ := by simp [act_rot]

protected lemma dist_eq : dist g h = ‖g.val - h.val‖ := dist_eq_norm_sub g.val h.val

lemma entry_sub_le_dist (i j : Fin 2) : |g i j - h i j| ≤ dist g h := by
  rw [SL2.dist_eq]
  exact Matrix.norm_entry_le_entrywise_sup_norm (g.val - h.val) (i := i) (j := j)

lemma norm_act_sub_le_dist : ‖act g - act h‖ ≤ 4 * dist g h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have bd (i : Fin 2) :
      |(g i 0 * z.re + g i 1 * z.im) - (h i 0 * z.re + h i 1 * z.im)| ≤
      dist g h * ‖z‖ + dist g h * ‖z‖ := by
    rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    · exact entry_sub_le_dist ..
    · exact Complex.abs_re_le_norm z
    · exact entry_sub_le_dist ..
    · exact Complex.abs_im_le_norm z
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_apply, Complex.sub_re, Complex.sub_im,
    re_act, re_act, im_act, im_act]
  linarith [bd 0, bd 1]

lemma continuous_act : Continuous act :=
  (LipschitzWith.of_dist_le_mul (K := 4) <| by
    intro g h
    simpa [dist_eq_norm_sub] using norm_act_sub_le_dist g h).continuous

lemma continuous_stretch : Continuous stretch := continuous_act.norm

lemma norm_act_le : ‖act g z‖ ≤ stretch g * ‖z‖ := (act g).le_opNorm z

lemma stretch_nonneg : 0 ≤ stretch g := norm_nonneg _

lemma stretch_mul_le : stretch (g * h) ≤ stretch g * stretch h := by
  unfold stretch
  rw [act_mul]
  exact ContinuousLinearMap.opNorm_comp_le ..

lemma entry_le (i j : Fin 2) : |g i j| ≤ stretch g := by
  have h1 := norm_act_le g 1
  have h2 := norm_act_le g Complex.I
  rw [norm_one, mul_one] at h1
  rw [Complex.norm_I, mul_one] at h2
  fin_cases i <;> fin_cases j
  · simpa [re_act] using (Complex.abs_re_le_norm _).trans h1
  · simpa [re_act] using (Complex.abs_re_le_norm _).trans h2
  · simpa [im_act] using (Complex.abs_im_le_norm _).trans h1
  · simpa [im_act] using (Complex.abs_im_le_norm _).trans h2

@[simp] lemma stretch_one : stretch 1 = 1 := by simp [stretch]

private lemma stretch_rot_le : stretch (rot t) ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)

@[simp] lemma stretch_rot_mul : stretch (rot t * g) = stretch g := by
  have le (t) (h) := (stretch_mul_le (rot t) h).trans <|
    mul_le_of_le_one_left (stretch_nonneg h) (stretch_rot_le t)
  exact (le t g).antisymm (by simpa [← mul_assoc, ← rot_add] using le (-t) (rot t * g))

@[simp] lemma stretch_mul_rot : stretch (g * rot t) = stretch g := by
  have le (h) (t) := (stretch_mul_le h (rot t)).trans <|
    mul_le_of_le_one_right (stretch_nonneg h) (stretch_rot_le t)
  exact (le g t).antisymm (by simpa [mul_assoc, ← rot_add] using le (g * rot t) (-t))

@[simp] lemma stretch_rot : stretch (rot t) = 1 := by
  simpa only [one_mul, stretch_one] using stretch_mul_rot 1 t

lemma stretch_geo_of_nonneg {t : ℝ} (ht : 0 ≤ t) : stretch (geo t) = 2^t := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_)
    (by simpa using (le_abs_self _).trans (entry_le (geo t) 0 0))
  refine le_of_sq_le_sq ?_ (by positivity)
  simp only [Complex.sq_norm, Complex.normSq_apply, re_act, im_act]
  simp
  have ho : 1 ≤ (2:ℝ)^t := Real.one_le_rpow (by norm_num) ht
  have : ((2:ℝ)^t)⁻¹ ^ 2 * z.im ^ 2 ≤ ((2:ℝ)^t)^2 * z.im ^ 2 := by
    gcongr
    exact (inv_le_one_of_one_le₀ ho).trans ho
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
  nlinarith

lemma stretch_geo : stretch (geo t) = 2 ^ |t| := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h, stretch_geo_of_nonneg h]
  rw [abs_of_nonpos h, ← stretch_mul_rot (geo t) (π/2),
    geo_mul_rot_quarter, stretch_rot_mul, stretch_geo_of_nonneg (neg_nonneg.mpr h)]

lemma triangular {g : G} {t : ℝ} (h : g 1 0 = 0) (ht : 2 ^ t = g 0 0) :
    g = geo t * hor (g 0 1 / 2^t) := by
  have hd := SL2.det g
  rw [h, ← ht, mul_zero, sub_zero] at hd
  apply SL2.ext <;> rw [SL2.mul_apply] <;> simp
  · exact ht.symm
  · rw [mul_div_cancel₀ _ (by positivity)]
  · exact h
  · exact (eq_inv_of_mul_eq_one_right hd)

lemma iwasawa : ∃ s r : ℝ, g = rot s * geo (Real.logb 2 ‖act g 1‖) * hor r := by
  let s := (act g 1).arg
  let t := Real.logb 2 ‖act g 1‖
  let h := (rot s)⁻¹ * g
  have h₁ : act (rot s) ‖act g 1‖ = act g 1 := by
    rw [act_rot, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  have h₂ : act h 1 = ‖act g 1‖ := by
    simpa [h, act_mul_apply, ← rot_inv] using (congrArg (act (rot s)⁻¹) h₁).symm
  have h₃ : h 1 0 = 0 := by simpa [im_act] using congrArg Complex.im h₂
  have h₄ : 2^t = h 0 0 := by
    unfold t
    rw [Real.rpow_logb (by norm_num) (by norm_num)
      (norm_pos_iff.mpr (act_ne_zero _ one_ne_zero))]
    simpa [re_act] using congrArg Complex.re h₂.symm
  exact ⟨s, _, by rw [mul_assoc]; exact (inv_mul_eq_iff_eq_mul).mp (triangular h₃ h₄)⟩

private def dot (g : G) : ℝ := g 0 0 * g 0 1 + g 1 0 * g 1 1

private lemma exists_dot_zero : ∃ t : ℝ, dot (g * rot t) = 0 := by
  have hc : Continuous (fun t => dot (g * rot t)) := by
    have h : Continuous (fun t => g * rot t) := continuous_const.mul continuous_rot
    exact ((h.subtype_val.matrix_elem 0 0).mul (h.subtype_val.matrix_elem 0 1)).add ((h.subtype_val.matrix_elem 1 0).mul (h.subtype_val.matrix_elem 1 1))
  have hn : dot (g * rot (π/2)) = -dot g := by simp [dot, SL2.mul_apply]; ring
  rcases le_total (dot g) 0 with h|h
  · exact intermediate_value_univ 0 (π/2) hc (by simpa [mem_Icc, hn])
  · exact intermediate_value_univ (π/2) 0 hc (by simpa [mem_Icc, hn])

private lemma dot_rot (θ : ℝ) : dot (rot θ * g) = dot g := by
  calc
    _ = dot g * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      simp only [dot, SL2.mul_apply, rot_00, rot_01, rot_10, rot_11]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private lemma kak_raw : ∃ θ t φ, g = rot θ * geo t * rot φ := by
  obtain ⟨r,hr⟩ := exists_dot_zero g
  obtain ⟨θ,s,h⟩ := iwasawa (g * rot r)
  generalize Real.logb .. = t at h
  rw [mul_assoc] at h
  rw [h, dot_rot] at hr
  have hp : (2 : ℝ)^t ≠ 0 := by positivity
  have : s = 0 := by simpa [dot, SL2.mul_apply, hp] using hr
  rw [this, hor_zero, mul_one] at h
  exact ⟨θ, t, -r, by rw [← h, mul_assoc, ← rot_add, add_neg_cancel, rot_zero, mul_one]⟩

lemma kak : ∃ θ t φ, 0 ≤ t ∧ g = rot θ * geo t * rot φ := by
  obtain ⟨θ, t, φ, rfl⟩ := kak_raw g
  rcases le_total 0 t with h|h
  · exact ⟨_,_,_,h,rfl⟩
  · refine ⟨θ + π/2, -t, -(π/2) + φ, neg_nonneg.mpr h, ?_⟩
    rw [rot_add, mul_assoc (rot θ) (rot (π / 2)), ← geo_mul_rot_quarter]
    simp only [mul_assoc, ← rot_add, add_neg_cancel_left]

lemma one_le_stretch : 1 ≤ stretch g := by
  obtain ⟨_,_,_,_,rfl⟩ := kak g
  rw [stretch_mul_rot, stretch_rot_mul, stretch_geo]
  exact Real.one_le_rpow (by norm_num) (abs_nonneg _)

lemma stretch_pos : 0 < stretch g := lt_of_lt_of_le zero_lt_one (one_le_stretch g)

@[simp] lemma stretch_inv : stretch g⁻¹ = stretch g := by
  obtain ⟨_,_,_,_,rfl⟩ := kak g
  simp [stretch_geo]

lemma isCompact_rot : IsCompact (range rot) := by
  rw [← periodic_rot.image_Icc (by positivity) 0]
  exact isCompact_Icc.image continuous_rot

scoped instance : ProperSpace G where
  isCompact_closedBall g r :=
    SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
      (isCompact_closedBall g.val r)

scoped instance : PathConnectedSpace G :=
  have sur : Surjective (fun p : ℝ × ℝ × ℝ => rot p.1 * geo p.2.1 * rot p.2.2) := by
    intro g
    obtain ⟨θ,t,φ,_,rfl⟩ := kak g
    exact ⟨(θ,t,φ),rfl⟩
  sur.pathConnectedSpace (((continuous_rot.comp continuous_fst).mul (continuous_geo.comp (continuous_fst.comp continuous_snd))).mul (continuous_rot.comp (continuous_snd.comp continuous_snd)))

lemma norm_val_le : ‖g.val‖ ≤ stretch g :=
  (Matrix.norm_le_iff (stretch_nonneg _)).mpr (entry_le g)

lemma dist_one_le : dist g 1 ≤ stretch g + 1 := by
  rw [SL2.dist_eq]
  simpa only [stretch_one] using
    (norm_sub_le g.val (1:G).val).trans (add_le_add (norm_val_le g) (norm_val_le 1))

lemma isCompact_stretch_le (r : ℝ) : IsCompact {g : G | stretch g ≤ r} :=
  (isCompact_closedBall (1:G) (r+1)).of_isClosed_subset
    (isClosed_le continuous_stretch continuous_const)
    (fun g hg => (dist_one_le g).trans (by gcongr; exact hg))

lemma hor_eq_transvection :
    hor r = SpecialLinearGroup.transvection zero_ne_one r := by
  apply SL2.ext <;>
    simp [SpecialLinearGroup.transvection_coe]

lemma low_eq_transvection :
    low r = SpecialLinearGroup.transvection one_ne_zero r := by
  apply SL2.ext <;>
    simp [SpecialLinearGroup.transvection_coe]

lemma induction_hr (P : G → Prop)
    (hor : ∀ r, P (hor r))
    (low : ∀ r, P (low r))
    (mul : ∀ x y, P x → P y → P (x * y)) (g : G) : P g := by
  refine Matrix.SL2.transvection_induction P ?_ mul g
  intro i j h c
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · simpa only [hor_eq_transvection] using! hor c
  · simpa only [low_eq_transvection] using! low c
  · exact (h rfl).elim

protected lemma dist_le_iff {r : ℝ} (hr : 0 ≤ r) :
    dist g h ≤ r ↔ ∀ i j : Fin 2, |g i j - h i j| ≤ r := by
  rw [SL2.dist_eq]
  exact Matrix.norm_le_iff hr

lemma dist_hor (x y : ℝ) : dist (hor x) (hor y) = dist x y := by
  rw [Real.dist_eq]
  apply le_antisymm
  · rw [SL2.dist_le_iff _ _ (abs_nonneg _)]
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · exact entry_sub_le_dist (hor x) (hor y) 0 1

lemma dist_low (x y : ℝ) : dist (low x) (low y) = dist x y := by
  rw [Real.dist_eq]
  apply le_antisymm
  · rw [SL2.dist_le_iff _ _ (abs_nonneg _)]
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · exact entry_sub_le_dist (low x) (low y) 1 0

lemma dist_hor_one : dist (hor r) 1 = |r| := by simpa using dist_hor r 0

lemma dist_low_one : dist (low r) 1 = |r| := by simpa using dist_low r 0

set_option maxHeartbeats 1200000 in
lemma dist_rot_le (x y : ℝ) : dist (rot x) (rot y) ≤ dist x y := by
  rw [SL2.dist_le_iff _ _ dist_nonneg, Real.dist_eq]
  intro i j
  fin_cases i <;> fin_cases j
  · exact Real.abs_cos_sub_cos_le x y
  · change |-Real.sin x - -Real.sin y| ≤ _
    rw [← neg_sub', abs_neg]
    exact Real.abs_sin_sub_sin_le x y
  · exact Real.abs_sin_sub_sin_le x y
  · exact Real.abs_cos_sub_cos_le x y




lemma stretch_hor_le : stretch (hor r) ≤ 1 + |r| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have eq : act (hor r) z = z + ((r * z.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [re_act, im_act]
  rw [eq, add_mul, one_mul]
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  gcongr
  exact Complex.abs_im_le_norm z

lemma stretch_low_le : stretch (low r) ≤ 1 + |r| := by
  simpa [hor_mul_rot_quarter] using
    (stretch_mul_rot (hor (-r)) (π/2)).trans_le (stretch_hor_le (-r))

protected lemma dist_mul_left_le (u g h : G) :
    dist (u*g) (u*h) ≤ 2 * stretch u * dist g h := by
  have := stretch_pos u
  rw [SL2.dist_le_iff _ _ (by positivity)]
  intro i j
  rw [SL2.mul_apply, SL2.mul_apply, add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, two_mul, add_mul]
  gcongr
  all_goals first | exact entry_le .. | exact entry_sub_le_dist ..

protected lemma dist_mul_right_le (u g h : G) :
    dist (g*u) (h*u) ≤ dist g h * (2 * stretch u) := by
  have := stretch_pos u
  rw [SL2.dist_le_iff _ _ (by positivity)]
  intro i j
  rw [SL2.mul_apply, SL2.mul_apply, add_sub_add_comm, ← sub_mul, ← sub_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, two_mul, mul_add]
  gcongr
  all_goals first | exact entry_le .. | exact entry_sub_le_dist ..

protected lemma dist_inv : dist g⁻¹ h⁻¹ = dist g h := by
  have le (g h : G) : dist g⁻¹ h⁻¹ ≤ dist g h := by
    rw [SL2.dist_le_iff _ _ dist_nonneg]
    intro i j
    rw [SL2.val_inv, SL2.val_inv]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val_zero,
        cons_val_one, ← neg_sub', abs_neg] <;>
      exact entry_sub_le_dist ..
  exact (le ..).antisymm (by simpa using le g⁻¹ h⁻¹)

scoped instance : MeasurableSpace G := borel G

scoped instance : BorelSpace G := ⟨rfl⟩

end OAI.NumberTheory.Transcendence.SL2

end
end
end

-- OAI.NumberTheory.Transcendence.Arcs.Row
section

/-! # Acting on the horizontal and vertical period rows
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

open OAI.NumberTheory.Transcendence.SL2 Matrix

variable {ι κ I : Type*}

namespace Blocks

variable (B : Blocks ι I)

/-- Componentwise action of SL₂ on the two period rows. -/
def rows (g : I → G) : (ι → ℂ) ≃ₗ[ℝ] (ι → ℂ) where
  toFun x i := act (g (B.part i)) (x i)
  map_add' x y := funext fun i => map_add (act (g (B.part i))) (x i) (y i)
  map_smul' r x := funext fun i => map_smul (act (g (B.part i))) r (x i)
  invFun x i := act (g (B.part i))⁻¹ (x i)
  left_inv _ := funext fun _ => act_inv_act ..
  right_inv _ := funext fun _ => act_act_inv ..

@[simp]
lemma rows_apply (g : I → G) (x i) : B.rows g x i = act (g (B.part i)) (x i) := rfl

@[simp] lemma rows_symm (g : I → G) : (B.rows g).symm = B.rows g⁻¹ := LinearEquiv.ext fun _ => rfl

@[simp] lemma rows_one (x) : B.rows 1 x = x := by funext; simp

lemma rows_mul (g h : I → G) (x) : B.rows (g*h) x = B.rows g (B.rows h x) :=
  funext fun _ => act_mul_apply ..

lemma continuous_rows_apply {X : Type*} [TopologicalSpace X] {g : X → I → G}
    {x : X → ι → ℂ} (hg : Continuous g) (hx : Continuous x) :
    Continuous fun y => B.rows (g y) (x y) := by
  apply continuous_pi; intro i
  simp only [rows_apply]
  exact (continuous_act.comp ((continuous_apply (B.part i)).comp hg)).clm_apply ((continuous_apply i).comp hx)

lemma vx_rows (g : I → G) (x) : vx (B.rows g x) =
    B.scale (fun i => (g i 0 0 : ℂ)) (vx x) + B.scale (fun i => (g i 0 1 : ℂ)) (vy x) := by
  funext; simp [scale_apply, re_act]

lemma vy_rows (g : I → G) (x) : vy (B.rows g x) =
    B.scale (fun i => (g i 1 0 : ℂ)) (vx x) + B.scale (fun i => (g i 1 1 : ℂ)) (vy x) := by
  funext; simp [scale_apply, im_act]

lemma rows_scale (g : I → G) (c : I → ℝ) (x) :
    B.rows g (B.scale (fun i => (c i : ℂ)) x) = B.scale (fun i => (c i : ℂ)) (B.rows g x) := by
  funext; simp [scale_apply, ← Complex.real_smul]

lemma rows_cut (g : I → G) (c : Set I) (x) :
    B.rows g (B.cut c x) = B.cut c (B.rows g x) := by
  funext i; by_cases h : B.part i ∈ c <;> simp [h]

end Blocks

/-- Action of SL₂ on period rows. -/
def rowAct (g : G) : (ι → ℂ) ≃ₗ[ℝ] (ι → ℂ) :=
  Blocks.rows (I := Unit) ⟨fun _ => ()⟩ (fun _ => g)

lemma Blocks.rows_const (B : Blocks ι I) (g : G) :
    B.rows (fun _ => g) = rowAct g := rfl

@[simp]
lemma rowAct_apply (g : G) (x : ι → ℂ) (i) : rowAct g x i = act g (x i) := rfl

@[simp] lemma rowAct_one (x : ι → ℂ) : rowAct 1 x = x := by funext; simp

@[simp] lemma rowAct_symm (g : G) : (rowAct (ι:=ι) g).symm = rowAct g⁻¹ :=
  LinearEquiv.ext fun _ => rfl

lemma rowAct_mul (g h : G) (x : ι → ℂ) : rowAct (g*h) x = rowAct g (rowAct h x) :=
  funext fun _ => act_mul_apply ..

lemma continuous_rowAct_apply {X : Type*} [TopologicalSpace X] {g : X → G}
    {x : X → ι → ℂ} (hg : Continuous g) (hx : Continuous x) :
    Continuous fun y => rowAct (g y) (x y) := by
  exact continuous_pi fun i => (continuous_act.comp hg).clm_apply ((continuous_apply i).comp hx)

lemma vx_rowAct (g : G) (x : ι → ℂ) :
    vx (rowAct g x) = (g 0 0 : ℂ) • vx x + (g 0 1 : ℂ) • vy x :=
  Blocks.vx_rows (I := Unit) ⟨fun _ => ()⟩ _ _

lemma vy_rowAct (g : G) (x : ι → ℂ) :
    vy (rowAct g x) = (g 1 0 : ℂ) • vx x + (g 1 1 : ℂ) • vy x :=
  Blocks.vy_rows (I := Unit) ⟨fun _ => ()⟩ _ _

lemma Blocks.atBlock_rows (B : Blocks ι I) (g : I → G) (x) (i : I) :
    B.atBlock i (B.rows g x) = rowAct (g i) (B.atBlock i x) := by
  funext j
  by_cases h : B.part j = i <;> simp [h]

@[simp]
lemma rowAct_rot (θ : ℝ) (x : ι → ℂ) :
    rowAct (rot θ) x = Complex.exp (θ * Complex.I) • x :=
  funext fun _ => act_rot ..

lemma rowAct_mv [Fintype κ] {A : Matrix ι κ ℂ} (h : barM A = A)
    (g : G) (x : κ → ℂ) : rowAct g (A *ᵥ x) = A *ᵥ rowAct g x := by
  rw [← vx_add_vy (rowAct g x), ← vx_add_vy (rowAct g (A *ᵥ x))]
  simp only [vx_rowAct, vy_rowAct, vx_mv h, vy_mv h, mulVec_smul, mulVec_add]

namespace RealSubspace

variable {V : Submodule ℂ (ι → ℂ)}

lemma barV_eq (h : RealSubspace V) : barV V = V := barV_eq_self fun _ hx => h hx

lemma vx_mem (h : RealSubspace V) {x} (hx : x ∈ V) : vx x ∈ V := Arcs.vx_mem h.barV_eq hx

lemma vy_mem (h : RealSubspace V) {x} (hx : x ∈ V) : vy x ∈ V := Arcs.vy_mem h.barV_eq hx

lemma mem_iff (h : RealSubspace V) {x} : x ∈ V ↔ vx x ∈ V ∧ vy x ∈ V :=
  ⟨fun hx => ⟨h.vx_mem hx, h.vy_mem hx⟩, fun hx => by
    rw [← vx_add_vy x]
    exact V.add_mem hx.1 (V.smul_mem _ hx.2)⟩

lemma row_mem (h : RealSubspace V) (g : G) {x} (hx : x ∈ V) : rowAct g x ∈ V := by
  rw [h.mem_iff, vx_rowAct, vy_rowAct]
  constructor <;> exact V.add_mem (V.smul_mem _ (h.vx_mem hx)) (V.smul_mem _ (h.vy_mem hx))

end RealSubspace

variable [Fintype ι]

lemma norm_rowAct_le (g : G) (x : ι → ℂ) : ‖rowAct g x‖ ≤ stretch g * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (stretch_nonneg _) (norm_nonneg _))).mpr
    fun i => (norm_act_le g (x i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (stretch_nonneg _))

@[simp] lemma Pairing.area_rowAct (ω : Pairing ι) (g : G) (x : ι → ℂ) :
    ω.area (rowAct g x) = ω.area x := by
  apply Complex.ofReal_injective
  rw [ofReal_area, ofReal_area, vx_rowAct, vy_rowAct]
  have hdet := congrArg Complex.ofReal (SL2.det g)
  push_cast at hdet
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, self,
    smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [ω.comm (vy x) (vx x)]
  linear_combination (ω.bilin (vx x) (vy x)) * hdet

end OAI.NumberTheory.Transcendence.Arcs

end
end
end
