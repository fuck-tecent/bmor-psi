import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.UnitInterval
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part008Pairing

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Betti.Simplex
section

/-! # Finite barycentric coordinates

The semialgebraic and singular models use simplices as subspaces of finite
products of real lines, with coordinates that sum to one.
-/

section

namespace OAI.NumberTheory.Transcendence

/-- The simplex in the Euclidean coordinates indexed by a finite set. -/
def barycentricSimplex (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

namespace BarycentricSimplex
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

instance : FunLike (barycentricSimplex X) X ℝ where
  coe w := w.val
  coe_injective := fun _ _ h => Subtype.ext h

@[simp] lemma coordinate_nonneg (w : barycentricSimplex X) (i : X) : 0 ≤ w i :=
  w.property.1 i

@[simp] lemma coordinate_sum (w : barycentricSimplex X) : ∑ i, w i = 1 :=
  w.property.2

lemma le_one (w : barycentricSimplex X) (i : X) : w i ≤ 1 := by
  classical
  calc
    w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => coordinate_nonneg w j) (Finset.mem_univ i)
    _ = 1 := coordinate_sum w

/-- The vertex at the given index. -/
def vertex [DecidableEq X] (i : X) : barycentricSimplex X :=
  ⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h], by simp⟩

@[simp] lemma vertex_val [DecidableEq X] (i : X) : (vertex i).val = Pi.single i 1 := rfl

@[simp] lemma vertex_apply [DecidableEq X] (i j : X) :
    vertex i j = if j = i then 1 else 0 := Pi.single_apply _ _ _

lemma convex (X : Type*) [Fintype X] : Convex ℝ (barycentricSimplex X) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  change ∑ i, (a * x i + b * y i) = 1
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, mul_one] using hab

instance : CompactSpace (barycentricSimplex X) := by
  apply isCompact_iff_compactSpace.mp
  have description : barycentricSimplex X =
      (⋂ i : X, {w : X → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
    ext w
    simp [barycentricSimplex]
  have closed : IsClosed (barycentricSimplex X) := by
    rw [description]
    exact (isClosed_iInter fun i : X => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop : Continuous (fun w : X → ℝ => ∑ i, w i)) continuous_const)
  have cube : IsCompact (Set.Icc (0 : X → ℝ) 1) := isCompact_Icc
  refine cube.of_isClosed_subset closed (fun w hw => ?_)
  exact ⟨hw.1, fun i => le_one ⟨w, hw⟩ i⟩

instance [Nonempty X] : PathConnectedSpace (barycentricSimplex X) := by
  classical
  exact isPathConnected_iff_pathConnectedSpace.mp
    (Convex.isPathConnected (convex X) ⟨_, (vertex (Classical.arbitrary X)).property⟩)

instance [Subsingleton X] : Subsingleton (barycentricSimplex X) where
  allEq x y := by
    apply Subtype.ext
    funext i
    classical
    have weight (w : barycentricSimplex X) : w i = 1 :=
      (Fintype.sum_eq_single i (fun j h => (h (Subsingleton.elim j i)).elim)).symm.trans
        (coordinate_sum w)
    exact (weight x).trans (weight y).symm

/-- Add together the coordinates whose indices have the same image. -/
noncomputable def map (f : X → Y) (x : barycentricSimplex X) : barycentricSimplex Y :=
  ⟨FunOnFinite.linearMap ℝ ℝ f x.val, by
    classical
    refine ⟨fun j => ?_, ?_⟩
    · rw [FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_nonneg (fun i _ => coordinate_nonneg x i)
    · simpa only [FunOnFinite.linearMap_apply_apply] using
        (Finset.sum_fiberwise Finset.univ f x.val).trans (coordinate_sum x)⟩

lemma continuous_map (f : X → Y) : Continuous (map f) :=
  ((FunOnFinite.continuous_linearMap ℝ ℝ f).comp
    continuous_subtype_val).subtype_mk _

@[simp] lemma map_id_apply (x : barycentricSimplex X) : map id x = x :=
  Subtype.ext (by simp [map])

lemma map_comp_apply (f : X → Y) (g : Y → Z) (x : barycentricSimplex X) :
    map g (map f x) = map (g ∘ f) x :=
  Subtype.ext (by simp [map, FunOnFinite.linearMap_comp])

@[simp] lemma map_vertex [DecidableEq X] [DecidableEq Y] (f : X → Y) (i : X) :
    map f (vertex i) = vertex (f i) :=
  Subtype.ext (by simp [map, vertex])

/-- The simplex point with all coordinates equal. -/
noncomputable def barycenter [Nonempty X] : barycentricSimplex X :=
  ⟨fun _ => (Fintype.card X : ℝ)⁻¹, by
    refine ⟨fun _ => by positivity, ?_⟩
    simp⟩

@[simp] lemma barycenter_apply [Nonempty X] (i : X) :
    (barycenter : barycentricSimplex X) i = (Fintype.card X : ℝ)⁻¹ := rfl

lemma intervalWeights_mem (t : unitInterval) :
    ![1 - (t : ℝ), (t : ℝ)] ∈ barycentricSimplex (Fin 2) := by
  refine ⟨Fin.forall_fin_two.mpr ⟨sub_nonneg.mpr t.property.2, t.property.1⟩, ?_⟩
  simp [Fin.sum_univ_two]

/-- Identify a two-coordinate probability vector with its second coordinate. -/
noncomputable def interval : barycentricSimplex (Fin 2) ≃ₜ unitInterval where
  toFun x := ⟨x 1, coordinate_nonneg x 1, le_one x 1⟩
  invFun t := ⟨_, intervalWeights_mem t⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have h := coordinate_sum x
    rw [Fin.sum_univ_two] at h
    fin_cases i
    · change 1 - x 1 = x 0
      linarith
    · rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk _ intervalWeights_mem
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_subtype_val

end BarycentricSimplex
end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Basic
section

/-!
# Singular cochains

`OAI.NumberTheory.Transcendence.Betti.cochain A X` is the singular cochain complex
with coefficients in an additive group `A` (`Type`). Its cohomology is the
usual singular cohomology of the space `X` (`Type`). Degrees are integers.
The differential is the alternating sum of faces with signs starting +.
We use unnormalized cochains. `pull A f` and `post X g` act by pullback in
spaces and postcomposition on coefficients. `cochains A` is the functor
`TopCatᵒᵖ ⥤ Cx`.

More generally we construct the cochain complex of a simplicial set
in namespace `SS` here; this also lets us use variants such as smooth
simplices with exactly the same conventions. See elsewhere for
comparison to Mathlib singular set/chains and the `Cx` Mathlib bridge.
-/

section

noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti

/-! ## Double alternating sums -/

section

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- Alternating sum starting with +. -/
def altSum (f : Fin n → A) : A :=
  ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • f i

lemma map_altSum (g : A →+ B) (f : Fin n → A) :
    g (altSum f) = altSum fun i => g (f i) := by simp [altSum]

@[simp] lemma altSum_zero : altSum (fun _ : Fin n => (0 : A)) = 0 := by simp [altSum]

lemma altSum_add (f g : Fin n → A) :
    altSum (fun i => f i + g i) = altSum f + altSum g := by
  simp [altSum, smul_add, Finset.sum_add_distrib]

lemma altSum_sub (f g : Fin n → A) :
    altSum (fun i => f i - g i) = altSum f - altSum g := by
  simp [altSum, smul_sub, Finset.sum_sub_distrib]

@[simp] lemma altSum_nil (f : Fin 0 → A) : altSum f = 0 := by simp [altSum]

lemma altSum_succ (f : Fin (n + 1) → A) :
    altSum f = f 0 - altSum fun i => f i.succ := by
  rw [altSum, Fin.sum_univ_succ]
  simp [pow_succ, altSum, sub_eq_add_neg]

lemma altSum_altSum (f : Fin (n + 1) → Fin n → A)
    (h : ∀ i j : Fin n, i ≤ j → f i.castSucc j = f j.succ i) :
    altSum (fun i => altSum (f i)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altSum_succ]
    have e : (fun i : Fin (n + 1) => altSum (f i.succ)) =
        fun i => f 0 i - altSum (fun j => f i.succ j.succ) := by
      funext i
      rw [altSum_succ, ← h 0 i (Fin.zero_le i)]
      rfl
    have e' := ih (fun i j => f i.succ j.succ)
      (fun i j hij => h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij))
    rw [e, altSum_sub, e', sub_zero, sub_self]

end

/-! ## Cochains of a simplicial set -/

namespace SS

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {K L M : SSet.{0}} {i j : ℤ} {n : ℕ}

/-- Generators indexing the cochains in a given degree. -/
def Gen (K : SSet.{0}) : ℤ → Type
  | .ofNat n => K _⦋n⦌
  | .negSucc _ => Empty

instance : IsEmpty (Gen K (.negSucc n)) := inferInstanceAs (IsEmpty Empty)

def Gen.map (f : K ⟶ L) : {i : ℤ} → Gen K i → Gen L i
  | .ofNat _ => f.app _
  | .negSucc _ => fun s => s

def dNat : (Gen K n → A) →+ (Gen K ((n + 1 : ℕ) : ℤ) → A) where
  toFun x s := altSum fun i => x (K.δ i s)
  map_zero' := funext fun _ => altSum_zero
  map_add' _ _ := funext fun _ => altSum_add _ _

def diff (h : i + 1 = j) : (Gen K i → A) →+ (Gen K j → A) := by
  subst j
  exact match i with
    | .ofNat n => dNat (n := n)
    | .negSucc _ => 0

/-- Unnormalized cochain complex of a simplicial set. -/
def cochain (A : Type) [AddCommGroup A] (K : SSet.{0}) : Cx where
  E i := .of (Gen K i → A)
  d h := diff h
  d_d {i j k} h g x := by
    subst k j
    cases i with
    | negSucc n =>
      change diff _ (0 : Gen K (Int.negSucc n + 1) → A) = 0
      exact map_zero _
    | ofNat n =>
      funext s
      change altSum (fun i : Fin (n + 3) => altSum fun j => x (K.δ j (K.δ i s))) = 0
      apply altSum_altSum
      intro i j hij
      exact congrArg x (ConcreteCategory.congr_hom (K.δ_comp_δ hij).symm s)

instance neg_subsingleton (n : ℕ) : Subsingleton ((cochain A K).E (.negSucc n)) :=
  inferInstanceAs (Subsingleton (Gen K (.negSucc n) → A))

lemma isGE : (cochain A K).IsGE 0 := by
  rintro (n|_) h
  · change (n : ℤ) < 0 at h
    omega
  · infer_instance

/-- Evaluate cochains in nonnegative degrees. The redundant degree proof
is for robustness over degree expressions not syntactically a cast
from the naturals. E.g., `eval 2 (by rfl) x s`. -/
def eval (n : ℕ) (h : (n : ℤ) = i) : (cochain A K).E i ≃+ (K _⦋n⦌ → A) := by
  subst i
  exact AddEquiv.refl _

lemma ext (n : ℕ) (h : (n : ℤ) = i) {x y : (cochain A K).E i}
    (e : ∀ s, eval n h x s = eval n h y s) : x = y :=
  (eval n h).injective (funext e)

lemma eval_d (h : ((n + 1 : ℕ) : ℤ) = j) (g : i + 1 = j)
    (x : (cochain A K).E i) (s : K _⦋n + 1⦌) :
    eval (n + 1) h ((cochain A K).d g x) s =
      altSum fun j => eval n (by omega) x (K.δ j s) := by
  obtain rfl : i = n := by omega
  subst j
  rfl

lemma cycle_iff (n : ℕ) (h : (n : ℤ) = i) (x : (cochain A K).E i) :
    (cochain A K).Cycle x ↔
      ∀ s : K _⦋n + 1⦌, (altSum fun j => eval n h x (K.δ j s)) = 0 := by
  subst i
  exact ⟨fun e s => congrFun e s, fun e => funext e⟩

/-- Pullback of simplicial cochains. -/
def pull (A : Type) [AddCommGroup A] (f : K ⟶ L) : (Cx.Hom (cochain A L) (cochain A K)) where
  f _ :=
    { toFun := fun x s => x (Gen.map f s)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm {i j} h x := by
    subst j
    cases i with
    | negSucc n => rfl
    | ofNat n =>
      funext s
      change altSum (fun j => x (f.app _ (K.δ j s))) =
        altSum (fun j => x (L.δ j (f.app _ s)))
      exact congrArg altSum (funext fun j => congrArg x
        (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ j).op) s))

@[simp] lemma eval_pull (f : K ⟶ L) (h : (n : ℤ) = i)
    (x : (cochain A L).E i) (s : K _⦋n⦌) :
    eval n h ((pull A f).f i x) s = eval n h x (f.app _ s) := by
  subst i; rfl

@[simp] lemma pull_id : pull A (𝟙 K) = Cx.Hom.id _ := by
  apply Cx.Hom.ext; intro i x
  cases i <;> rfl

@[simp] lemma pull_comp (f : K ⟶ L) (g : L ⟶ M) :
    pull A (f ≫ g) = (pull A f).comp (pull A g) := by
  apply Cx.Hom.ext; intro i x
  cases i <;> rfl

/-- Change of coefficients. -/
def post (K : SSet.{0}) (f : A →+ B) : (Cx.Hom (cochain A K) (cochain B K)) where
  f _ :=
    { toFun := fun x s => f (x s)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add .. }
  comm {i j} h x := by
    subst j
    funext s
    cases i with
    | negSucc n => exact (map_zero f).symm
    | ofNat n => exact (map_altSum f (fun j => x (K.δ j s))).symm

@[simp] lemma eval_post (f : A →+ B) (h : (n : ℤ) = i)
    (x : (cochain A K).E i) (s : K _⦋n⦌) :
    eval n h ((post K f).f i x) s = f (eval n h x s) := by
  subst i; rfl

@[simp] lemma post_id : post K (AddMonoidHom.id A) = Cx.Hom.id _ := rfl

@[simp] lemma post_comp (g : B →+ C) (f : A →+ B) :
    post K (g.comp f) = (post K g).comp (post K f) := rfl

@[simp] lemma post_zero : post K (0 : A →+ B) = 0 := rfl

@[simp] lemma post_add (f g : A →+ B) : post K (f + g) = post K f + post K g := rfl

lemma post_pull (f : A →+ B) (g : K ⟶ L) :
    (post K f).comp (pull A g) = (pull B g).comp (post L f) := rfl

/-- Augmentation by constant 0-cocycles. -/
def aug (K : SSet.{0}) : A →+ (cochain A K).E 0 where
  toFun a _ := a
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma eval_aug (a : A) (s : K _⦋0⦌) :
    eval 0 (by rfl) (aug K a) s = a := rfl

@[simp] lemma cycle_aug (a : A) : (cochain A K).Cycle (aug K a) := by
  rw [cycle_iff 0 (by rfl)]
  simp [altSum_succ]

@[simp] lemma pull_aug (f : K ⟶ L) (a : A) :
    (pull A f).f 0 (aug L a) = aug K a := rfl

@[simp] lemma post_aug (f : A →+ B) (a : A) :
    (post K f).f 0 (aug K a) = aug K (f a) := rfl

end SS

/-! ## Singular simplices -/

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {i j : ℤ} {n m k : ℕ}

/-- The topological standard simplex, in barycentric coordinates, with
the vertex ordering 0 to n. -/
abbrev simplex (n : ℕ) : Type := ↥(barycentricSimplex (Fin (n + 1)))

def vertex (j : Fin (n + 1)) : simplex n :=
  BarycentricSimplex.vertex j

def simplexMap (f : Fin (n + 1) → Fin (m + 1)) : C(simplex n, simplex m) :=
  ⟨_, BarycentricSimplex.continuous_map f⟩

@[simp] lemma simplexMap_id : simplexMap id = ContinuousMap.id (simplex n) :=
  ContinuousMap.ext fun x => BarycentricSimplex.map_id_apply x

lemma simplexMap_comp (g : Fin (m + 1) → Fin (k + 1)) (f : Fin (n + 1) → Fin (m + 1)) :
    simplexMap (g ∘ f) = (simplexMap g).comp (simplexMap f) :=
  ContinuousMap.ext fun x => (BarycentricSimplex.map_comp_apply f g x).symm

@[simp] lemma simplexMap_vertex (f : Fin (n + 1) → Fin (m + 1)) (j : Fin (n + 1)) :
    simplexMap f (vertex j) = vertex (f j) :=
  BarycentricSimplex.map_vertex f j

/-- Insert zero at coordinate j. -/
def face (j : Fin (n + 2)) : C(simplex n, simplex (n + 1)) :=
  simplexMap j.succAbove

@[simp] lemma face_vertex (j : Fin (n + 2)) (p : Fin (n + 1)) :
    face j (vertex p) = vertex (j.succAbove p) :=
  simplexMap_vertex _ _

/-- Singular set; we use this (naturally isomorphic) model of
`TopCat.toSSet.obj` to get simplices definitionally `C(simplex n, X)`. -/
def sing (X : Type) [TopologicalSpace X] : SSet.{0} where
  obj n := C(simplex n.unop.len, X)
  map f := ↾fun s => s.comp (simplexMap f.unop)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change s.comp (simplexMap id) = s
    rw [simplexMap_id, ContinuousMap.comp_id]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change s.comp (simplexMap (f.unop ∘ g.unop)) =
      (s.comp (simplexMap f.unop)).comp (simplexMap g.unop)
    rw [simplexMap_comp]
    rfl

def singMap (f : C(X, Y)) : sing X ⟶ sing Y where
  app _ := ↾fun s => f.comp s
  naturality _ _ _ := rfl

@[simp] lemma singMap_id : singMap (ContinuousMap.id X) = 𝟙 _ := rfl

@[simp] lemma singMap_comp (f : C(Y, Z)) (g : C(X, Y)) :
    singMap (f.comp g) = singMap g ≫ singMap f := rfl

/-! ## Singular cochains -/

/-- Singular cochain complex of a space with coefficients `A`. -/
abbrev cochain (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] : Cx :=
  SS.cochain A (sing X)

/-- Singular cohomology. -/
abbrev cohom (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] (i : ℤ) :
    AddCommGrpCat.{0} :=
  (cochain A X).H i

lemma isGE : (cochain A X).IsGE 0 := SS.isGE

/-- Evaluate singular cochains in nonnegative degrees. Typical usage:
`eval 2 (by rfl) x s`. -/
def eval (n : ℕ) (h : (n : ℤ) = i) :
    (cochain A X).E i ≃+ (C(simplex n, X) → A) :=
  SS.eval n h

lemma eval_ext (n : ℕ) (h : (n : ℤ) = i) {x y : (cochain A X).E i}
    (e : ∀ s, eval n h x s = eval n h y s) : x = y :=
  (eval n h).injective (funext e)

lemma eval_d (h : ((n + 1 : ℕ) : ℤ) = j) (g : i + 1 = j)
    (x : (cochain A X).E i) (s : C(simplex (n + 1), X)) :
    eval (n + 1) h ((cochain A X).d g x) s =
      altSum fun j => eval n (by omega) x (s.comp (face j)) :=
  SS.eval_d h g x s

lemma cycle_iff (n : ℕ) (h : (n : ℤ) = i) (x : (cochain A X).E i) :
    (cochain A X).Cycle x ↔
      ∀ s : C(simplex (n + 1), X), (altSum fun j => eval n h x (s.comp (face j))) = 0 :=
  SS.cycle_iff n h x

/-- Pullback on singular cochains. -/
abbrev pull (A : Type) [AddCommGroup A] (f : C(X, Y)) : (Cx.Hom (cochain A Y) (cochain A X)) :=
  SS.pull A (singMap f)

@[simp] lemma pull_id : pull A (ContinuousMap.id X) = Cx.Hom.id _ :=
  SS.pull_id

@[simp] lemma pull_comp (f : C(Y, Z)) (g : C(X, Y)) :
    pull A (f.comp g) = (pull A g).comp (pull A f) :=
  SS.pull_comp (singMap g) (singMap f)

@[simp] lemma eval_pull (f : C(X, Y)) (h : (n : ℤ) = i)
    (x : (cochain A Y).E i) (s : C(simplex n, X)) :
    eval n h ((pull A f).f i x) s = eval n h x (f.comp s) :=
  SS.eval_pull (singMap f) h x s

/-- The singular cochain functor. -/
abbrev cochains (A : Type) [AddCommGroup A] : TopCat.{0}ᵒᵖ ⥤ Cx where
  obj X := cochain A X.unop
  map f := pull A f.unop.hom
  map_id _ := pull_id
  map_comp f g := pull_comp f.unop.hom g.unop.hom

lemma cochains_obj (X : TopCat.{0}ᵒᵖ) : (cochains A).obj X = cochain A X.unop := rfl

lemma cochains_map {X Y : TopCat.{0}ᵒᵖ} (f : X ⟶ Y) :
    (cochains A).map f = pull A f.unop.hom := rfl

/-- Change of coefficients. -/
abbrev post (X : Type) [TopologicalSpace X] (f : A →+ B) : (Cx.Hom (cochain A X) (cochain B X)) :=
  SS.post _ f

@[simp] lemma eval_post (f : A →+ B) (h : (n : ℤ) = i)
    (x : (cochain A X).E i) (s : C(simplex n, X)) :
    eval n h ((post X f).f i x) s = f (eval n h x s) :=
  SS.eval_post f h x s

@[simp] lemma post_id : post X (AddMonoidHom.id A) = Cx.Hom.id _ := rfl

@[simp] lemma post_comp (g : B →+ C) (f : A →+ B) :
    post X (g.comp f) = (post X g).comp (post X f) := rfl

@[simp] lemma post_zero : post X (0 : A →+ B) = 0 := rfl

@[simp] lemma post_add (f g : A →+ B) : post X (f + g) = post X f + post X g := rfl

lemma post_pull (f : A →+ B) (g : C(X, Y)) :
    (post X f).comp (pull A g) = (pull B g).comp (post Y f) := rfl

def postNat (f : A →+ B) : cochains A ⟶ cochains B where
  app X := post X.unop f
  naturality _ _ _ := rfl

lemma postNat_app (f : A →+ B) (X : TopCat.{0}ᵒᵖ) :
    (postNat f).app X = post X.unop f := rfl

@[simp] lemma postNat_id : postNat (AddMonoidHom.id A) = 𝟙 _ := rfl

@[simp] lemma postNat_comp (g : B →+ C) (f : A →+ B) :
    postNat (g.comp f) = postNat f ≫ postNat g := rfl

/-- Constant singular 0-cocycles. -/
def aug (X : Type) [TopologicalSpace X] : A →+ (cochain A X).E 0 :=
  SS.aug _

@[simp] lemma eval_aug (a : A) (s : C(simplex 0, X)) :
    eval 0 (by rfl) (aug X a) s = a := rfl

@[simp] lemma cycle_aug (a : A) : (cochain A X).Cycle (aug X a) := SS.cycle_aug a

@[simp] lemma pull_aug (f : C(X, Y)) (a : A) :
    (pull A f).f 0 (aug Y a) = aug X a := rfl

@[simp] lemma post_aug (f : A →+ B) (a : A) :
    (post X f).f 0 (aug X a) = aug X (f a) := rfl

/-- Classes of constants in singular cohomology. -/
def constClass (X : Type) [TopologicalSpace X] : A →+ cohom A X 0 where
  toFun a := (cochain A X).cl (aug X a)
  map_zero' := by simp
  map_add' a b := by rw [map_add, Cx.cl_add (cycle_aug (X := X) a) (cycle_aug (X := X) b)]

@[simp] lemma cl_aug (a : A) :
    (cochain A X).cl (aug X a) = constClass X a := rfl

@[simp] lemma pull_constClass (f : C(X, Y)) (a : A) :
    (pull A f).H 0 (constClass Y a) = constClass X a := by
  rw [← cl_aug, Cx.Hom.H_cl _ (cycle_aug a), pull_aug, cl_aug]

@[simp] lemma post_constClass (f : A →+ B) (a : A) :
    (post X f).H 0 (constClass X a) = constClass X (f a) := by
  rw [← cl_aug, Cx.Hom.H_cl _ (cycle_aug a), post_aug, cl_aug]

instance [IsEmpty X] : Subsingleton ((cochain A X).E i) := by
  cases i with
  | ofNat n =>
    constructor
    intro x y
    refine eval_ext n rfl fun s => ?_
    exact isEmptyElim (s (vertex 0))
  | negSucc => infer_instance

lemma pull_surjective (f : C(X, Y)) (hf : Function.Injective f) :
    Function.Surjective ((pull A f).f i) := by
  cases i with
  | ofNat n =>
    have hinj : Function.Injective (f.comp : C(simplex n, X) → _) := by
      intro s t h
      ext p
      exact hf (DFunLike.congr_fun h p)
    exact hinj.surjective_comp_right (γ := A)
  | negSucc => exact fun _ => ⟨0, Subsingleton.elim ..⟩

lemma pull_bijective (f : C(X, Y)) (hf : IsHomeomorph f) :
    Function.Bijective ((pull A f).f i) := by
  refine ⟨?_, pull_surjective _ hf.bijective.1⟩
  let g : C(Y, X) := (hf.homeomorph f).symm
  have h : f.comp g = ContinuousMap.id Y :=
    ContinuousMap.ext fun y => (hf.homeomorph f).apply_symm_apply y
  intro x y e
  have e' : ((pull A g).comp (pull A f)).f i x =
      ((pull A g).comp (pull A f)).f i y := congrArg ((pull A g).f i) e
  rwa [← pull_comp, h, pull_id] at e'

lemma pull_qiso_of_homeo (f : C(X, Y)) (hf : IsHomeomorph f) :
    (pull A f).Qiso :=
  (pull A f).qiso_of_bijective fun _ => pull_bijective f hf

end OAI.NumberTheory.Transcendence.Betti

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Test
section

/-!
# Test spaces

A space equipped with a specified simplicial subset of its singular set,
and continuous maps respecting these. We will compare cohomology
using various choices of test simplices (smooth, semialgebraic, etc.)
via sheaf cohomology.
-/

section
noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti

/-! ### Rational affine maps of simplices -/

variable {n m k : ℕ}

/-- Rational simplex point. -/
def RatPt (x : simplex n) : Prop := ∀ i, ∃ r : ℚ, (r : ℝ) = x.val i

theorem ratPt_vertex (j : Fin (n + 1)) : RatPt (vertex j) := by
  intro i
  by_cases e : i = j
  · exact ⟨1, by simp [vertex, e]⟩
  · exact ⟨0, by simp [vertex, e]⟩

/-- Affine simplex given its vertices. -/
def blend (v : Fin (n + 1) → simplex m) : C(simplex n, simplex m) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    Convex.sum_mem (BarycentricSimplex.convex _) (fun i _ => x.property.1 i) x.property.2
      (fun i _ => (v i).property)⟩
  continuous_toFun := (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const).subtype_mk _

theorem blend_val (v : Fin (n + 1) → simplex m) (x) :
    (blend v x).val = ∑ i, x.val i • (v i).val := rfl

theorem blend_coord (v : Fin (n + 1) → simplex m) (x) (j) :
    (blend v x).val j = ∑ i, x.val i * (v i).val j := by
  rw [blend_val, Finset.sum_apply]; rfl

theorem RatPt.blend {x : simplex n} (h : RatPt x) {v : Fin (n + 1) → simplex m}
    (hv : ∀ i, RatPt (v i)) : RatPt (blend v x) := by
  intro j
  choose t ht using h
  choose s hs using fun i => hv i j
  exact ⟨∑ i, t i * s i, by simp only [Rat.cast_sum, Rat.cast_mul, ht, hs, blend_coord]⟩

@[simp] 
theorem blend_vertex (v : Fin (n + 1) → simplex m) (i) :
    blend v (vertex i) = v i := by
  apply Subtype.ext
  simp [blend_val, vertex, Pi.single_apply]

theorem blend_comp (w : Fin (m + 1) → simplex k) (v : Fin (n + 1) → simplex m) :
    (blend w).comp (blend v) = blend (fun i => blend w (v i)) := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun j => ?_)
  simp only [ContinuousMap.comp_apply, blend_coord, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem simplexMap_eq_blend (f : Fin (n + 1) → Fin (m + 1)) :
    simplexMap f = blend (fun i => vertex (f i)) := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun j => ?_)
  rw [blend_coord]
  change FunOnFinite.linearMap ℝ ℝ f x.val j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  simp [vertex, Pi.single_apply, eq_comm]

@[simp] 
theorem blend_id :
    blend (vertex (n := n)) = ContinuousMap.id _ :=
  (simplexMap_eq_blend (n := n) id).symm.trans simplexMap_id

theorem blend_comp_simplexMap (v : Fin (m + 1) → simplex k) (f : Fin (n + 1) → Fin (m + 1)) :
    (blend v).comp (simplexMap f) = blend (v ∘ f) := by
  simp only [simplexMap_eq_blend, blend_comp, blend_vertex]
  rfl

theorem blend_comp_face (v : Fin (n + 2) → simplex k) (j) :
    (blend v).comp (face j) = blend (fun i => v (j.succAbove i)) :=
  blend_comp_simplexMap _ _

@[simp] 
theorem blend_const (p : simplex m) :
    blend (fun _ : Fin (n + 1) => p) = ContinuousMap.const _ p := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  rw [blend_val, ← Finset.sum_smul, x.property.2, one_smul]
  rfl

/-- Sum coordinates marked `1`, for prism times. -/
def clock (b : Fin (n + 1) → Fin 2) : C(simplex n, unitInterval) where
  toFun x := ⟨(simplexMap (m := 1) b x).val 1,
    (simplexMap (m := 1) b x).property.1 _, BarycentricSimplex.le_one _ _⟩
  continuous_toFun := ((continuous_apply _).comp (continuous_subtype_val.comp
    (simplexMap (m := 1) b).continuous)).subtype_mk _

theorem clock_simplexMap (b : Fin (m + 1) → Fin 2)
    (f : Fin (n + 1) → Fin (m + 1)) (x) :
    clock b (simplexMap f x) = clock (b ∘ f) x :=
  Subtype.ext (congrArg (fun y => (y x).val 1)
    (simplexMap_comp (k := 1) b f).symm)

theorem clock_real (b : Fin (n + 1) → Fin 2) (x) :
    (clock b x : ℝ) = ∑ i with b i = 1, x.val i :=
  FunOnFinite.linearMap_apply_apply ..

@[simp] theorem clock_zero (x : simplex n) : clock (fun _ => 0) x = 0 :=
  Subtype.ext ((clock_real _ x).trans (by simp))

@[simp] theorem clock_one (x : simplex n) : clock (fun _ => 1) x = 1 :=
  Subtype.ext ((clock_real _ x).trans (by simp [x.property.2]))

/-! ### Test category -/

/-- A space with a specified family of allowed simplices (a simplicial
subset of the singular set). -/
structure Test where
  space : TopCat.{0}
  K : SSet.{0}
  run : K ⟶ sing space
  inj (n : ℕ) : Function.Injective (run.app (Opposite.op ⦋n⦌))

namespace Test

instance : CoeSort Test (Type) := ⟨fun X => X.space⟩

variable (X : Test)

/-- Underlying continuous simplex. -/
abbrev eval (s : X.K _⦋n⦌) : C(simplex n, X) := X.run.app _ s

def OK (s : C(simplex n, X)) : Prop := s ∈ Set.range X.eval

theorem ok_eval (s : X.K _⦋n⦌) : X.OK (X.eval s) := ⟨s, rfl⟩

theorem eval_op (θ : ⦋n⦌ ⟶ ⦋m⦌) (s : X.K _⦋m⦌) :
    X.eval (X.K.map θ.op s) = (X.eval s).comp (simplexMap θ) :=
  ConcreteCategory.congr_hom (X.run.naturality θ.op) s

theorem eval_δ (j : Fin (n + 2)) (s : X.K _⦋n + 1⦌) :
    X.eval (X.K.δ j s) = (X.eval s).comp (face j) :=
  X.eval_op (SimplexCategory.δ j) s

structure Hom (X Y : Test) where
  map : C(X, Y)
  app : X.K ⟶ Y.K
  eval_app {n : ℕ} (s : X.K _⦋n⦌) : Y.eval (app.app _ s) = map.comp (X.eval s)

instance : Category Test where
  Hom := Hom
  id _ := ⟨.id _, 𝟙 _, fun _ => rfl⟩
  comp f g := ⟨g.map.comp f.map, f.app ≫ g.app, fun s =>
    (g.eval_app (f.app.app _ s)).trans (by rw [f.eval_app]; rfl)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {X} {Y Z : Test}

@[simp] theorem id_map : (𝟙 X : X ⟶ X).map = .id _ := rfl
@[simp] theorem id_app : (𝟙 X : X ⟶ X).app = 𝟙 _ := rfl
@[simp] theorem comp_map (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).map = g.map.comp f.map := rfl
@[simp] theorem comp_app (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).app = f.app ≫ g.app := rfl

theorem Hom.ext {f g : X ⟶ Y} (h : f.map = g.map) : f = g := by
  have he : f.app = g.app := by
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro s
    exact Y.inj i.unop.len ((f.eval_app s).trans (by rw [h]; exact (g.eval_app s).symm))
  cases f
  cases g
  cases h; cases he; rfl

theorem Hom.ok (f : X ⟶ Y) {s : C(simplex n, X)} (hs : X.OK s) :
    Y.OK (f.map.comp s) := by
  obtain ⟨t, rfl⟩ := hs
  exact ⟨_, f.eval_app t⟩

def OK.lift {s : C(simplex n, X)} (h : X.OK s) : X.K _⦋n⦌ := h.choose

@[simp] theorem OK.eval_lift {s : C(simplex n, X)} (h : X.OK s) :
    X.eval h.lift = s := h.choose_spec

theorem OK.op {s : C(simplex m, X)} (h : X.OK s) (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    X.OK (s.comp (simplexMap θ)) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨_, X.eval_op θ t⟩

/-- Construct a morphism given its action on simplices.
No naturality check is needed. -/
abbrev homMk (f : C(X, Y)) (a : ∀ n, X.K _⦋n⦌ → Y.K _⦋n⦌)
    (ha : ∀ n s, Y.eval (a n s) = f.comp (X.eval s)) : X ⟶ Y where
  map := f
  app :=
    { app := fun i => ↾(a i.unop.len)
      naturality := by
        intro i j θ
        apply ConcreteCategory.hom_ext
        intro s
        refine Y.inj j.unop.len ?_
        change Y.eval (a _ (X.K.map θ.unop.op s)) =
          Y.eval (Y.K.map θ.unop.op (a _ s))
        rw [ha, X.eval_op θ.unop, Y.eval_op θ.unop, ha]; rfl }
  eval_app := ha _

abbrev homOfOK (f : C(X, Y)) (h : ∀ n (s : X.K _⦋n⦌), Y.OK (f.comp (X.eval s))) :
    X ⟶ Y :=
  homMk f (fun n s => (h n s).lift) (fun n s => (h n s).eval_lift)

abbrev forget : Test ⥤ TopCat.{0} where
  obj X := X.space
  map f := TopCat.ofHom f.map
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev simplices : Test ⥤ SSet.{0} where
  obj X := X.K
  map f := f.app
  map_id _ := rfl
  map_comp _ _ := rfl

/-- All singular simplices. -/
abbrev all (Z : Type) [TopologicalSpace Z] : Test where
  space := TopCat.of Z
  K := sing Z
  run := 𝟙 _
  inj _ := Function.injective_id

@[simp] 
theorem ok_all {Z : Type} [TopologicalSpace Z] (s : C(simplex n, Z)) :
    (all Z).OK s := ⟨s, rfl⟩

abbrev singular : TopCat.{0} ⥤ Test where
  obj Z := all Z
  map f :=
    { map := f.hom
      app := singMap f.hom
      eval_app := fun _ => rfl }
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

/-- The inclusion into all simplices. -/
abbrev incl (X : Test) : X ⟶ all X where
  map := .id _
  app := X.run
  eval_app _ := rfl

abbrev unit : 𝟭 Test ⟶ forget ⋙ singular where
  app X := incl X
  naturality _ _ _ := Hom.ext rfl

/-! ### Predicate constructor -/

structure Pred (Z : Type) [TopologicalSpace Z] where
  Ok : {n : ℕ} → C(simplex n, Z) → Prop
  op : ∀ {n m : ℕ} {s : C(simplex m, Z)}, Ok s → ∀ θ : ⦋n⦌ ⟶ ⦋m⦌, Ok (s.comp (simplexMap θ))

namespace Pred

variable {D E : Type} [TopologicalSpace D] [TopologicalSpace E]

abbrev test (p : Pred D) : Test where
  space := TopCat.of D
  K :=
    { obj := fun i => {s : C(simplex i.unop.len, D) // p.Ok s}
      map := fun θ => ↾fun s => ⟨_, p.op s.property θ.unop⟩
      map_id := fun _ => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
        (ConcreteCategory.congr_hom ((sing D).map_id _) s.val)
      map_comp := fun θ ψ => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
        (ConcreteCategory.congr_hom ((sing D).map_comp θ ψ) s.val) }
  run :=
    { app := fun _ => ↾Subtype.val
      naturality := fun _ _ _ => rfl }
  inj _ := Subtype.val_injective

@[simp] 
theorem ok_test (p : Pred D) (s : C(simplex n, D)) : p.test.OK s ↔ p.Ok s := by
  constructor
  · rintro ⟨t, rfl⟩
    exact t.property
  · exact fun h => ⟨⟨s, h⟩, rfl⟩

abbrev hom (p : Pred D) (q : Pred E) (f : C(D, E))
    (h : ∀ ⦃n⦄ (s : C(simplex n, D)), p.Ok s → q.Ok (f.comp s)) :
    p.test ⟶ q.test :=
  homMk f (fun _ s => ⟨_, h s.val s.property⟩) (fun _ _ => rfl)

end Pred

/-! ### Subspaces -/

def In (X : Test) (U : Set X) (s : X.K _⦋n⦌) : Prop := ∀ x, X.eval s x ∈ U

variable {U V : Set X} {W : Set Y}

theorem In.mono {s : X.K _⦋n⦌} (h : X.In U s) (hu : U ⊆ V) :
    X.In V s :=
  fun x => hu (h x)

theorem In.op {s : X.K _⦋m⦌} (h : X.In U s) (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    X.In U (X.K.map θ.op s) := by
  intro x
  rw [eval_op]
  exact h _

theorem In.map {s : X.K _⦋n⦌} (h : X.In U s)
    (f : X ⟶ Y) (hf : Set.MapsTo f.map U W) :
    Y.In W (f.app.app _ s) := by
  intro x
  rw [f.eval_app]
  exact hf (h x)

abbrev cmRestrict {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    (f : C(D, E)) (U : Set E) (h : ∀ x, f x ∈ U) : C(D, U) :=
  ⟨_, f.continuous.subtype_mk h⟩

abbrev cmVal {D : Type} [TopologicalSpace D] (U : Set D) : C(U, D) :=
  ⟨Subtype.val, continuous_subtype_val⟩

abbrev sub (X : Test) (U : Set X) : Test where
  space := TopCat.of U
  K :=
    { obj := fun i => {s : X.K.obj i // X.In U s}
      map := fun θ => ↾fun s => ⟨_, s.property.op θ.unop⟩
      map_id := fun _ => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
        (ConcreteCategory.congr_hom (X.K.map_id _) s.val)
      map_comp := fun θ ψ => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
        (ConcreteCategory.congr_hom (X.K.map_comp θ ψ) s.val) }
  run :=
    { app := fun _ => ↾fun s => cmRestrict (X.eval s.val) U s.property
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun s =>
        ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun (X.eval_op θ.unop s.val) x) }
  inj n := by
    intro s t e
    exact Subtype.ext (X.inj n (congrArg (cmVal U).comp e))

abbrev val (X : Test) (U : Set X) : X.sub U ⟶ X :=
  homMk (cmVal U) (fun _ s => s.val) (fun _ _ => rfl)

abbrev Hom.codRestrict (f : X ⟶ Y) (V : Set Y) (h : ∀ x, f.map x ∈ V) : X ⟶ Y.sub V :=
  homMk (cmRestrict f.map V h)
    (fun _ s => ⟨f.app.app _ s, by intro x; rw [f.eval_app]; exact h _⟩)
    (fun _ s => ContinuousMap.ext fun x =>
      Subtype.ext (DFunLike.congr_fun (f.eval_app s) x))

abbrev inclusion (h : U ⊆ V) : X.sub U ⟶ X.sub V :=
  (X.val U).codRestrict V (fun x => h x.property)

abbrev Hom.restrict (f : X ⟶ Y) (h : Set.MapsTo f.map U W) :
    X.sub U ⟶ Y.sub W :=
  (X.val U ≫ f).codRestrict W (fun x => h x.property)

theorem ok_sub (s : C(simplex n, U)) :
    (X.sub U).OK s ↔ X.OK ((cmVal U).comp s) := by
  refine ⟨(X.val U).ok, ?_⟩
  rintro ⟨t, e⟩
  exact ⟨⟨t, by intro x; rw [e]; exact (s x).property⟩,
    ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun e x)⟩

/-! ### Good local geometry -/

/-- Closed under restriction along rational affine maps (for subdivision). -/
def Subdivides (X : Test) : Prop :=
  ∀ ⦃m n : ℕ⦄ ⦃s : C(simplex m, X)⦄, X.OK s →
    ∀ v : Fin (n + 1) → simplex m, (∀ i, RatPt (v i)) → X.OK (s.comp (blend v))

theorem subdivides_all {Z : Type} [TopologicalSpace Z] : (all Z).Subdivides :=
  fun _ _ _ _ _ _ => ok_all _

theorem Subdivides.sub (h : X.Subdivides) (U : Set X) : (X.sub U).Subdivides :=
  fun _ _ _ hs v hv => (ok_sub _).mpr (h ((ok_sub _).mp hs) v hv)

/-- Admissible vertex. -/
def Has (X : Test) (x : X) : Prop := X.OK (ContinuousMap.const (simplex 0) x)

theorem Has.ok_const {x : X} (h : X.Has x) (n) :
    X.OK (ContinuousMap.const (simplex n) x) :=
  OK.op h (default : ⦋n⦌ ⟶ ⦋0⦌)

/-- A homotopy over which the prism construction works. -/
def Prism (X Y : Test) (F : C(unitInterval × X, Y)) : Prop :=
  ∀ ⦃n⦄ ⦃s : C(simplex n, X)⦄, X.OK s →
    ∀ b : Fin (n + 1) → Fin 2, Y.OK (F.comp ((clock b).prodMk s))

/-- The inclusion of `V` is null-homotopic in `U`, with homotopy
respecting test simplices, and the endpoint an admissible vertex. -/
def Contracts (X : Test) (V U : Set X) : Prop :=
  V ⊆ U ∧ ∃ (y : U) (F : C(unitInterval × V, U)), X.Has y ∧
    (∀ x : V, (F (0, x)).val = x.val) ∧ (∀ x : V, F (1, x) = y) ∧
    (X.sub V).Prism (X.sub U) F

/-- Local contractibility respecting test simplices. -/
def Local (X : Test) : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V, IsOpen V ∧ x ∈ V ∧ X.Contracts V U

theorem local_all {Z : Type} [TopologicalSpace Z]
    (h : ∀ (x : Z) (U : Set Z), IsOpen U → x ∈ U →
      ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∃ (y : U) (F : C(unitInterval × V, U)),
          (∀ x : V, (F (0, x)).val = x.val) ∧ (∀ x : V, F (1, x) = y)) :
    (all Z).Local := by
  intro x U hu hx
  obtain ⟨V, hv, hxv, hvu, y, F, h0, h1⟩ := h x U hu hx
  exact ⟨V, hv, hxv, hvu, y, F, ok_all _, h0, h1,
    fun _ _ _ _ => (ok_sub _).mpr (ok_all _)⟩

theorem Local.all_of (h : X.Local) : (all X).Local := by
  apply local_all
  intro x U hu hx
  obtain ⟨V, hv, hxv, hvu, y, F, _, h0, h1, _⟩ := h x U hu hx
  exact ⟨V, hv, hxv, hvu, y, F, h0, h1⟩

theorem Local.dense (h : X.Local) : Dense {x | X.Has x} := by
  intro x
  refine mem_closure_iff.mpr fun U hu hx => ?_
  obtain ⟨_, _, _, _, y, _, hy, _⟩ := h x U hu hx
  exact ⟨y, y.property, hy⟩

open TopologicalSpace

structure Good (X : Test) : Prop where
  metrizable : MetrizableSpace X
  local_test : X.Local
  subdivides : X.Subdivides

theorem Good.all_of (h : X.Good) : (all X).Good :=
  ⟨h.metrizable, h.local_test.all_of, subdivides_all⟩

/-! ### Cochains -/

abbrev cochain (X : Test) (A : Type) [AddCommGroup A] := SS.cochain A X.K

abbrev pull (A : Type) [AddCommGroup A] (f : X ⟶ Y) :
    (Cx.Hom (Y.cochain A) (X.cochain A)) :=
  SS.pull A f.app

variable {A : Type} [AddCommGroup A] {i : ℤ}

theorem pull_id : pull A (𝟙 X) = .id _ := SS.pull_id

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull A (f ≫ g) = (pull A f).comp (pull A g) :=
  SS.pull_comp _ _

theorem Hom.injective_app (f : X ⟶ Y) (hf : Function.Injective f.map) (n) :
    Function.Injective (f.app.app (Opposite.op ⦋n⦌)) := by
  intro s t e
  have he := (f.eval_app s).symm.trans ((congrArg Y.eval e).trans (f.eval_app t))
  exact X.inj n (ContinuousMap.ext fun x => hf (DFunLike.congr_fun he x))

theorem pull_surjective (f : X ⟶ Y) (hf : Function.Injective f.map) :
    Function.Surjective ((pull A f).f i) := by
  cases i with
  | ofNat n => exact (f.injective_app hf n).surjective_comp_right (γ := A)
  | negSucc _ => exact fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- Restrict to simplices with image in `U`. -/
abbrev res (U : Set X) : (Cx.Hom (X.cochain A) ((X.sub U).cochain A)) :=
  pull A (X.val U)

theorem res_surjective : Function.Surjective ((res (A := A) U).f i) :=
  pull_surjective _ Subtype.val_injective

theorem res_pull (f : X ⟶ Y) (h : Set.MapsTo f.map U W) :
    (res U).comp (pull A f) = (pull A (f.restrict h)).comp (res W) := by
  unfold res
  rw [← pull_comp, ← pull_comp]; rfl

theorem pull_inclusion_res (h : U ⊆ V) :
    (pull A (inclusion h)).comp (res V) = res U :=
  (pull_comp _ _).symm

theorem res_eq_mono {c d : (X.cochain A).E i}
    (e : (res V).f i c = (res V).f i d) (h : U ⊆ V) :
    (res U).f i c = (res U).f i d := by
  rw [← pull_inclusion_res h]
  exact congrArg ((pull A (inclusion h)).f i) e

theorem res_zero_mono {c : (X.cochain A).E i} (e : (res V).f i c = 0) (h : U ⊆ V) :
    (res U).f i c = 0 := by
  rw [← pull_inclusion_res h]
  exact (congrArg _ e).trans (map_zero ((pull A (inclusion h)).f i))

theorem res_eq_iff (n : ℕ) (h : (n : ℤ) = i) (c d : (X.cochain A).E i) :
    (res U).f i c = (res U).f i d ↔
      ∀ s : X.K _⦋n⦌, X.In U s → SS.eval n h c s = SS.eval n h d s := by
  subst i
  exact ⟨fun e s hs => congrFun e ⟨s, hs⟩, fun e => funext fun s => e s.val s.property⟩

theorem res_zero_iff (n : ℕ) (h : (n : ℤ) = i) (c : (X.cochain A).E i) :
    (res U).f i c = 0 ↔
      ∀ s : X.K _⦋n⦌, X.In U s → SS.eval n h c s = 0 := by
  simpa using res_eq_iff (U := U) n h c 0

theorem res_univ_injective :
    Function.Injective ((res (X := X) (A := A) Set.univ).f i) := by
  intro c d e
  cases i with
  | ofNat n => exact funext fun s => (res_eq_iff n rfl c d).mp e s (fun _ => trivial)
  | negSucc _ => exact Subsingleton.elim _ _

end Test

end OAI.NumberTheory.Transcendence.Betti

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Simplicial.Shuffle
section

/-!
# Shuffle signs

`sh h f` is a sum over signed paths in an `a` by `b` rectangle,
testing each path by applying `f` to its two coordinate maps in Δ.
It's defined by recursion (prepend a step) rather than choosing
a type for paths.

We prove the boundary formula in functional form. For positive
dimensions it is `sh_boundary`; at dimension zero the shuffle
simplifies to a single term (`sh_zero_left`, `sh_zero_right`).
We also prove symmetry and associativity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SC

open CategoryTheory SimplexCategory Simplicial Cx

variable {n a b c : ℕ}

namespace Sh

/-- Function underlying a map in Δ. -/
def val (α : ⦋n⦌ ⟶ ⦋a⦌) : Fin (n+1) → Fin (a+1) :=
  α.toOrderHom

lemma ext {α β : ⦋n⦌ ⟶ ⦋a⦌} (h : ∀ i, val α i = val β i) :
    α = β :=
  SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ h)

@[simp] lemma val_id (i : Fin (n+1)) : val (𝟙 _) i = i := rfl

@[simp] lemma val_comp (α : ⦋n⦌ ⟶ ⦋a⦌) (β : ⦋a⦌ ⟶ ⦋b⦌) (i : Fin (n+1)) :
    val (α ≫ β) i = val β (val α i) := rfl

@[simp] lemma val_δ (j : Fin (n+2)) (i : Fin (n+1)) :
    val (δ j) i = j.succAbove i := rfl

/-- Prepend the vertex zero. -/
def stay (α : ⦋n⦌ ⟶ ⦋a⦌) : ⦋n+1⦌ ⟶ ⦋a⦌ :=
  mkHom {
    toFun := Fin.cons 0 (val α)
    monotone' := by
      intro i j hij
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          simp only [Fin.cons_succ]
          exact α.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij)
  }

@[simp] lemma stay_zero (α : ⦋n⦌ ⟶ ⦋a⦌) : val (stay α) 0 = 0 := by
  simp [stay,val]

@[simp] lemma stay_succ (α : ⦋n⦌ ⟶ ⦋a⦌) (i : Fin (n+1)) :
    val (stay α) i.succ = val α i := by
  simp [stay,val]

/-- Prepend 0 and shift old vertices. -/
def step (α : ⦋n⦌ ⟶ ⦋a⦌) : ⦋n+1⦌ ⟶ ⦋a+1⦌ := stay (α ≫ δ 0)

@[simp] lemma step_zero (α : ⦋n⦌ ⟶ ⦋a⦌) : val (step α) 0 = 0 := stay_zero _

@[simp] lemma step_succ (α : ⦋n⦌ ⟶ ⦋a⦌) (i : Fin (n+1)) :
    val (step α) i.succ = (val α i).succ := by
  simp [step]

@[simp] lemma step_id : step (𝟙 ⦋n⦌) = 𝟙 _ :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp, by simp⟩)

@[simp] lemma step_step (α : ⦋n⦌ ⟶ ⦋a⦌) (β : ⦋a⦌ ⟶ ⦋b⦌) :
    step α ≫ step β = step (α ≫ β) :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp, by simp⟩)

@[simp] lemma step_stay (α : ⦋n⦌ ⟶ ⦋a⦌) (β : ⦋a⦌ ⟶ ⦋b⦌) :
    step α ≫ stay β = stay (α ≫ β) :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp, by simp⟩)

lemma stay_comp (α : ⦋n⦌ ⟶ ⦋a⦌) {β : ⦋a⦌ ⟶ ⦋b⦌} (h : val β 0 = 0) :
    stay α ≫ β = stay (α ≫ β) :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp [h], by simp⟩)

lemma δ_succ (i : Fin (n+2)) : δ i.succ = step (δ i) :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp, by simp⟩)

lemma δ_zero_step (α : ⦋n⦌ ⟶ ⦋a⦌) : δ 0 ≫ step α = α ≫ δ 0 :=
  ext (by simp)

lemma δ_zero_stay (α : ⦋n⦌ ⟶ ⦋a⦌) : δ 0 ≫ stay α = α :=
  ext (by simp)

end Sh

open Sh

def collapse (n : ℕ) : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0

@[simp] 
lemma comp_collapse (α : ⦋n⦌ ⟶ ⦋a⦌) : α ≫ collapse a = collapse n :=
  Subsingleton.elim _ _

@[simp] 
lemma Sh.stay_collapse : stay (collapse n) = collapse (n+1) :=
  Subsingleton.elim _ _

@[simp] 
lemma Sh.val_collapse (i : Fin (n+1)) : val (collapse n) i = 0 :=
  by rfl

abbrev Sh.Form (n a b : ℕ) (G : Type*) := (⦋n⦌ ⟶ ⦋a⦌) → (⦋n⦌ ⟶ ⦋b⦌) → G

variable {G : Type*} [AddCommGroup G]

/-- Signed shuffle recursion. -/
def sh : ∀ {a b n : ℕ}, a + b = n → Form n a b G → G
  | 0, b, n, h, f => f (collapse _) (eqToHom (by congr; omega))
  | a+1, 0, n, h, f => f (eqToHom (by congr; omega)) (collapse _)
  | _+1, _+1, 0, h, _ => by omega
  | a+1, b+1, n+1, h, f =>
      sh (by omega) (fun (α : ⦋n⦌ ⟶ ⦋a⦌) β => f (step α) (stay β)) +
      sign ((a+1:ℕ):ℤ) •
        sh (by omega) (fun α (β : ⦋n⦌ ⟶ ⦋b⦌) => f (stay α) (step β))
termination_by structural _ _ n => n

lemma sh_zero_left (h : 0+b=b) (f : Form b 0 b G) :
    sh h f = f (collapse _) (𝟙 _) := by rw [sh]; rfl

lemma sh_zero_right (h : a+0=a) (f : Form a a 0 G) :
    sh h f = f (𝟙 _) (collapse _) := by
  cases a with
  | zero =>
    rw [sh_zero_left, show collapse 0 = 𝟙 _ from Subsingleton.elim _ _]
  | succ a => rw [sh]; rfl

lemma sh_succ (h : (a+1)+(b+1)=n+1) (f : Form (n+1) (a+1) (b+1) G) :
    sh h f =
      sh (by omega) (fun α β => f (step α) (stay β)) +
      sign ((a+1:ℕ):ℤ) • sh (by omega) (fun α β => f (stay α) (step β)) := by
  rw [sh]

/-- Induction on a split `a+b=n`. -/

lemma Sh.induction {P : ∀ a b n : ℕ, a+b=n → Prop}
    (left : ∀ b, P 0 b b (Nat.zero_add b))
    (right : ∀ a, P a 0 a rfl)
    (step : ∀ (a b n : ℕ) (h : (a+1)+(b+1)=n+1),
      P a (b+1) n (by omega) → P (a+1) b n (by omega) → P (a+1) (b+1) (n+1) h)
    (a b n : ℕ) (h : a+b=n) :
    P a b n h := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    apply left
  | succ n ih =>
    cases a with
    | zero => obtain rfl : b = n+1 := by omega
              apply left
    | succ a =>
      cases b with
      | zero => obtain rfl : a = n := by omega
                apply right
      | succ b => exact step a b n h (ih _ _ (by omega)) (ih _ _ (by omega))

lemma map_sh {G' : Type*} [AddCommGroup G']
    {F : Type*} [FunLike F G G'] [AddMonoidHomClass F G G']
    (g : F) (h : a+b=n) (f : Form n a b G) :
    g (sh h f) = sh h (fun α β => g (f α β)) := by
  induction a,b,n,h using Sh.induction with
  | left => rw [sh_zero_left, sh_zero_left]
  | right => rw [sh_zero_right, sh_zero_right]
  | step a b n h ha hb =>
    rw [sh_succ h, sh_succ h, map_add, map_zsmul, ha, hb]

lemma sh_add (h : a+b=n) (f g : Form n a b G) :
    sh h (f + g) = sh h f + sh h g := by
  induction a,b,n,h using Sh.induction with
  | left => rw [sh_zero_left, sh_zero_left, sh_zero_left]; rfl
  | right => rw [sh_zero_right, sh_zero_right, sh_zero_right]; rfl
  | step a b n h ha hb =>
    rw [sh_succ h, sh_succ h, sh_succ h]
    rw [add_add_add_comm (sh _ (fun α β => f (step α) (stay β))), ← smul_add]
    rw [← ha, ← hb]
    rfl

@[simp] 
lemma sh_zero (h : a+b=n) : sh h (0 : Form n a b G) = 0 :=
  (AddMonoidHom.mk' (sh h) (sh_add h)).map_zero

def shAdd (G : Type*) [AddCommGroup G] (h : a+b=n) : Form n a b G →+ G :=
  AddMonoidHom.mk' (sh h) (sh_add h)

lemma sh_sub (h : a+b=n) (f g : Form n a b G) :
    sh h (f - g) = sh h f - sh h g := map_sub (shAdd G h) _ _

lemma sh_add' (h : a+b=n) (f g : Form n a b G) :
    sh h (fun α β => f α β + g α β) = sh h f + sh h g := sh_add h f g

lemma sh_zsmul (h : a+b=n) (z : ℤ) (f : Form n a b G) :
    sh h (fun α β => z • f α β) = z • sh h f :=
  map_zsmul (shAdd G h) z f

lemma sh_sum {ι : Type*} (h : a+b=n) (s : Finset ι) (f : ι → Form n a b G) :
    sh h (fun α β => ∑ i ∈ s, f i α β) = ∑ i ∈ s, sh h (f i) := by
  change _ = ∑ i ∈ s, shAdd G h (f i)
  rw [← map_sum]
  change _ = sh h _
  congr 1
  funext α β; rw [Finset.sum_apply, Finset.sum_apply]

lemma sh_congr (h : a+b=n) {f g : Form n a b G}
    (hfg : ∀ α β, val α 0 = 0 → val β 0 = 0 → f α β = g α β) :
    sh h f = sh h g := by
  cases a with
  | zero =>
    obtain rfl : b = n := by omega
    rw [sh_zero_left, sh_zero_left]
    exact hfg _ _ (by simp) rfl
  | succ a =>
    cases b with
    | zero =>
      obtain rfl : a+1 = n := by omega
      rw [sh_zero_right, sh_zero_right]
      exact hfg _ _ rfl (by simp)
    | succ b =>
      cases n with
      | zero => omega
      | succ n =>
        rw [sh_succ h, sh_succ h]
        have A : (fun (α : ⦋n⦌ ⟶ ⦋a⦌) β => f (step α) (stay β)) =
            (fun α β => g (step α) (stay β)) := by
          funext α β; exact hfg _ _ (by simp) (by simp)
        have B : (fun α β => f (stay α) (step β)) =
            (fun α β => g (stay α) (step β)) := by
          funext α β; exact hfg _ _ (by simp) (by simp)
        rw [A, B]

lemma sh_flip (h : a+b=n) (f : Form n a b G) :
    sh (by omega) (fun β α => f α β) = sign ((a:ℤ)*b) • sh h f := by
  induction a,b,n,h using Sh.induction with
  | left => rw [sh_zero_left, sh_zero_right]; simp
  | right => rw [sh_zero_right, sh_zero_left]; simp
  | step a b n h ha hb =>
    rw [sh_succ h, sh_succ]
    rw [hb (fun α β => f (stay α) (step β)), ha (fun α β => f (step α) (stay β))]
    rw [add_comm, smul_add]
    congr 1
    · rw [smul_smul, ← sign_add]
      congr 2
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [add_comm]
    · push_cast
      rw [mul_add, mul_one, sign_add, mul_smul, sign_smul_sign_smul]

section Assoc

variable {p q : ℕ}

private abbrev Tri (n a b c : ℕ) (G : Type*) :=
  (⦋n⦌ ⟶ ⦋a⦌) → (⦋n⦌ ⟶ ⦋b⦌) → (⦋n⦌ ⟶ ⦋c⦌) → G

private def left (hp : a+b=p) (hn : p+c=n)
    (f : Tri n a b c G) :=
  sh hp fun α β => sh hn fun μ γ => f (μ ≫ α) (μ ≫ β) γ

private def right (hq : b+c=q) (hn : a+q=n)
    (f : Tri n a b c G) :=
  sh hq fun β γ => sh hn fun α ν => f α (ν ≫ β) (ν ≫ γ)

private lemma left_rec (hp : a+1+(b+1)=p+1) (hn : p+1+(c+1)=n+1)
    (f : Tri (n+1) (a+1) (b+1) (c+1) G) :
    left hp hn f =
      left (p:=p) (by omega) (by omega) (fun α β γ => f (step α) (stay β) (stay γ)) +
      sign ((a+1:ℕ):ℤ) •
        left (p:=p) (by omega) (by omega) (fun α β γ => f (stay α) (step β) (stay γ)) +
      sign ((p+1:ℕ):ℤ) • left hp (by omega) (fun α β γ => f (stay α) (stay β) (step γ)) := by
  unfold left
  simp only [sh_succ hn, sh_add', sh_zsmul]
  congr 1
  · rw [sh_succ hp]
    simp only [step_step, step_stay]
  · congr 1
    apply sh_congr
    intro α β ha hb
    simp only [stay_comp _ ha, stay_comp _ hb]

private lemma right_rec (hq : b+1+(c+1)=q+1) (hn : a+1+(q+1)=n+1)
    (f : Tri (n+1) (a+1) (b+1) (c+1) G) :
    right hq hn f =
      right hq (by omega) (fun α β γ => f (step α) (stay β) (stay γ)) +
      sign ((a+1:ℕ):ℤ) •
        (right (q:=q) (by omega) (by omega) (fun α β γ => f (stay α) (step β) (stay γ)) +
        sign ((b+1:ℕ):ℤ) •
          right (q:=q) (by omega) (by omega) (fun α β γ => f (stay α) (stay β) (step γ))) := by
  unfold right
  simp only [sh_succ hn, sh_add', sh_zsmul]
  congr 1
  · apply sh_congr
    intro β γ hb hc
    simp only [stay_comp _ hb, stay_comp _ hc]
  · rw [sh_succ hq]
    simp only [step_step, step_stay]

lemma sh_assoc (hp : a+b=p) (hl : p+c=n) (hq : b+c=q) (hr : a+q=n)
    (f : (⦋n⦌ ⟶ ⦋a⦌) → (⦋n⦌ ⟶ ⦋b⦌) → (⦋n⦌ ⟶ ⦋c⦌) → G) :
    sh hp (fun α β => sh hl (fun μ γ => f (μ ≫ α) (μ ≫ β) γ)) =
      sh hq (fun β γ => sh hr (fun α ν => f α (ν ≫ β) (ν ≫ γ))) := by
  change left hp hl f = right hq hr f
  induction n using Nat.strong_induction_on generalizing a b c p q with
  | ind n ih =>
    cases a with
    | zero =>
      obtain rfl : b = p := by omega
      obtain rfl : q = n := by omega
      simp [left, right, sh_zero_left]
    | succ a =>
      cases b with
      | zero =>
        obtain rfl : a+1 = p := by omega
        obtain rfl : c = q := by omega
        simp [left, right, sh_zero_left, sh_zero_right]
      | succ b =>
        cases c with
        | zero =>
          obtain rfl : p = n := by omega
          obtain rfl : b+1 = q := by omega
          simp [left, right, sh_zero_right]
        | succ c =>
          obtain _|p := p
          · omega
          obtain _|q := q
          · omega
          obtain _|n := n
          · omega
          rw [left_rec, right_rec, smul_add, ← add_assoc (right ..), smul_smul,
            show sign ((a+1:ℕ):ℤ) * sign ((b+1:ℕ):ℤ) = sign ((p+1:ℕ):ℤ)
              by rw [← sign_add, ← Nat.cast_add, hp]]
          congr 3
          all_goals apply ih n (Nat.lt_succ_self n)

end Assoc

section Boundary

private def flip (f : Form n a b G) : Form n b a G :=
  fun β α => f α β

private def horiz (f : Form (n+1) (a+1) b G) : Form n a b G :=
  fun α β => f (step α) (stay β)

private def vert (f : Form (n+1) a (b+1) G) : Form n a b G :=
  fun α β => f (stay α) (step β)

private def diag (f : Form (n+1) (a+1) (b+1) G) : Form n a b G :=
  fun α β => f (step α) (step β)

private lemma sh_expand (h : a+1+(b+1)=n+1) (f : Form (n+1) (a+1) (b+1) G) :
    sh h f = sh (by omega) (horiz f) +
      sign ((a+1:ℕ):ℤ) • sh (by omega) (vert f) :=
  sh_succ h f

private lemma sh_v (h : 0+(b+1)=n+1) (f : Form (n+1) 0 (b+1) G) :
    sh h f = sh (by omega) (vert f) := by
  obtain rfl : n = b := by omega
  rw [sh_zero_left, sh_zero_left, vert, step_id, stay_collapse]

private def alternating (f : Fin n → G) : G :=
  ∑ i, sign i.val • f i

private lemma alternating_succ (f : Fin (n+1) → G) :
    alternating f = f 0 - alternating (fun i => f i.succ) := by
  rw [alternating, Fin.sum_univ_succ, alternating]
  simp [sub_eq_add_neg]

private def dD (f : Form n a b G) : Form (n+1) a b G :=
  fun α β => alternating fun i => f (δ i ≫ α) (δ i ≫ β)
private def dH (f : Form n (a+1) b G) : Form n a b G :=
  fun α β => alternating fun i => f (α ≫ δ i) β
private def dV (f : Form n a (b+1) G) : Form n a b G :=
  fun α β => alternating fun i => f α (β ≫ δ i)

private def tailH (f : Form n (a+1) b G) : Form n a b G :=
  fun α β => alternating fun i => f (α ≫ δ i.succ) β
private def tailV (f : Form n a (b+1) G) : Form n a b G :=
  fun α β => alternating fun i => f α (β ≫ δ i.succ)

private lemma horiz_dD (f : Form (n+1) (a+1) b G) :
    horiz (dD f) = dH f + (tailH f - dD (horiz f)) := by
  funext α β
  rw [horiz, dD, alternating_succ, δ_zero_step, δ_zero_stay]
  simp only [δ_succ, step_step, step_stay]
  change _ - dD (horiz f) α β = dH f α β + _
  rw [dH, alternating_succ]
  change _ = (f _ _ - tailH f α β) + (tailH f α β - dD (horiz f) α β)
  rw [sub_add_sub_cancel]

private lemma dH_horiz (f : Form (n+1) (a+1+1) b G) :
    dH (horiz f) = horiz (tailH f) := by
  funext α β
  simp [horiz, dH, tailH, δ_succ]

private lemma dV_horiz (f : Form (n+1) (a+1) (b+1) G) :
    dV (horiz f) = diag f - horiz (tailV f) := by
  funext α β
  rw [dV, alternating_succ]
  have e (i : Fin (b+1)) : stay β ≫ δ i.succ = stay (β ≫ δ i.succ) :=
    stay_comp β (by simp)
  change _ = diag f α β - _
  simp only [horiz, tailV, e]
  rfl

private def residual (f : Form (n+1) (a+1) (b+1) G) : Form n a b G :=
  vert (tailH f) - (diag f - horiz (tailV f))

private lemma residual_flip (f : Form (n+1) (a+1) (b+1) G) :
    residual (flip f) = flip (residual f) := by
  funext β α
  change horiz (tailV f) α β - (diag f α β - vert (tailH f) α β) =
    vert (tailH f) α β - (diag f α β - horiz (tailV f) α β)
  rw [sub_sub_eq_add_sub, sub_sub_eq_add_sub, add_comm]

/-- Boundary formula when the input form is of degree n. -/
private def Formula (G : Type*) [AddCommGroup G] (n : ℕ) : Prop :=
  ∀ {a b : ℕ} (h : a+1+(b+1)=n+1) (f : Form n (a+1) (b+1) G),
    sh h (dD f) = sh (by omega) (dH f) + sign ((a+1:ℕ):ℤ) • sh (by omega) (dV f)

private lemma dD_left (h : 0+(b+1)=n+1) (f : Form n 0 (b+1) G) :
    sh h (dD f) = sh (by omega) (dV f) := by
  obtain rfl : n = b := by omega
  rw [sh_zero_left, sh_zero_left]
  simp [dD, dV]

/- Compare boundary in the horizontal-step term with the horizontal boundary.
The residual contribution from both steps is symmetric, so it cancels. -/
private lemma formula_horiz (ih : Formula G n)
    (h : a + (b+1)=n+1) (f : Form (n+1) (a+1) (b+1) G) :
    sh h (horiz (dD f)) = sh h (dH f) + sign a • sh (by omega) (residual f) := by
  rw [horiz_dD, sh_add, sh_sub, residual]
  congr 1
  cases a with
  | zero =>
    rw [dD_left, dV_horiz, sh_v _ (tailH f), ← sh_sub]
    simp
  | succ a =>
    rw [ih, dH_horiz, dV_horiz, sh_expand _ (tailH f)]
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← sh_sub]

private lemma sh_flip' (h : a+b=n) (f : Form n a b G) :
    sh (by omega) (flip f) = sign ((a:ℤ)*b) • sh h f :=
  sh_flip h f

private lemma formula_vert (ih : Formula G n)
    (h : a+1 + b=n+1) (f : Form (n+1) (a+1) (b+1) G) :
    sh h (vert (dD f)) = sh h (dV f) + sh (by omega) (residual f) := by
  have e := formula_horiz ih (by omega) (flip f)
  rw [residual_flip] at e
  change sh _ (flip (vert (dD f))) = sh _ (flip (dV f)) + _ at e
  have h' : a+b=n := by omega
  rw [sh_flip' h, sh_flip' h, sh_flip' h', smul_smul, ← sign_add] at e
  have z : (b:ℤ) + a*b = ((a+1:ℕ):ℤ) * b := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  rw [z, ← smul_add] at e
  rw [← sub_eq_zero, ← sign_smul_eq_zero (((a+1:ℕ):ℤ)*b), smul_sub, e, sub_self]

private lemma formula : Formula G n := by
  induction n with
  | zero => intro a b h; omega
  | succ n ih =>
    intro a b h f
    rw [sh_expand, formula_horiz ih, formula_vert ih, smul_add, add_add_add_comm]
    have cancel : ∀ x : G, sign a • x + sign ((a+1:ℕ):ℤ) • x = 0 := by simp
    rw [cancel, add_zero]

/-- Boundary of the shuffle, both dimensions positive. -/
lemma sh_boundary (h : a+1+(b+1)=n+1) (f : Form n (a+1) (b+1) G) :
    sh h (fun α β => ∑ i : Fin (n+2), sign i.val • f (δ i ≫ α) (δ i ≫ β)) =
      sh (by omega) (fun α β => ∑ i : Fin (a+2), sign i.val • f (α ≫ δ i) β) +
      sign ((a+1:ℕ):ℤ) •
        sh (by omega) (fun α β => ∑ i : Fin (b+2), sign i.val • f α (β ≫ δ i)) :=
  formula h f

end Boundary

section Cut

/-- Front `a`-face for a cut at `a`. -/
def front (h : a+b=n) : ⦋a⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => h⟩

/-- Back `b`-face for a cut at `a`. -/
def back (h : a+b=n) : ⦋b⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨a + i.val, by omega⟩, fun _ _ h => Nat.add_le_add_left h _⟩

@[simp] lemma front_end : front (a:=a) (b:=0) rfl = 𝟙 _ :=
  ext fun _ => rfl

@[simp] lemma back_begin : back (Nat.zero_add b) = 𝟙 _ :=
  ext fun _ => Fin.ext (Nat.zero_add _)

lemma val_front (h : a+b=n) (i : Fin (a+1)) :
    val (front h) i = ⟨i.val, by omega⟩ :=
  rfl

lemma val_back (h : a+b=n) (i : Fin (b+1)) :
    val (back h) i = ⟨a+i.val, by omega⟩ :=
  rfl

private lemma front_succ (h : a+1+b=n+1) :
    front h = step (front (a:=a) (b:=b) (n:=n) (by omega)) :=
  ext (Fin.forall_fin_succ.mpr ⟨by simp [val_front], by intro; simp [val_front]⟩)

private lemma back_succ (h : a+1+b=n+1) :
    back h = back (a:=a) (b:=b) (n:=n) (by omega) ≫ δ 0 :=
  ext fun i => by simp [val_back]; omega

private lemma step_ne {α : ⦋a⦌ ⟶ ⦋a⦌} (h : α ≠ 𝟙 _) : step α ≠ 𝟙 _ := by
  intro e
  apply h
  apply Sh.ext
  intro i
  have := congrArg (fun f => val f i.succ) e
  simpa using this

private lemma front_stay_ne (h : a+1+b=n+1) {α : ⦋n⦌ ⟶ ⦋a+1⦌} (hα : val α 0 = 0) :
    front h ≫ stay α ≠ 𝟙 _ := by
  intro e
  rw [front_succ] at e
  have := congrArg (fun f => val f (Fin.succ 0)) e
  simp only [step_stay, stay_succ, val_comp, val_id] at this
  rw [show val (front (a:=a) (b:=b) (n:=n) (by omega)) 0 = 0 from rfl, hα] at this
  exact Fin.succ_ne_zero _ this.symm

lemma sh_null (h : a+b=n) {f : Form n a b G}
    (hf : ∀ α β, val α 0 = 0 → val β 0 = 0 → f α β = 0) :
    sh h f = 0 :=
  (sh_congr (g:=0) h hf).trans (sh_zero h)

/-- Alexander–Whitney on a shuffle: for the matching cut,
a test normalized on just the first factor suffices. -/
lemma sh_cut (h : a+b=n)
    (g : (⦋a⦌ ⟶ ⦋a⦌) → (⦋b⦌ ⟶ ⦋b⦌) → G)
    (hg : ∀ α β, α ≠ 𝟙 _ → g α β = 0) :
    sh h (fun α β => g (front h ≫ α) (back h ≫ β)) = g (𝟙 _) (𝟙 _) := by
  induction a,b,n,h using Sh.induction with
  | left =>
    rw [sh_zero_left, back_begin, Category.id_comp]
    congr 1
    exact Subsingleton.elim _ _
  | right =>
    rw [sh_zero_right, front_end, Category.id_comp]
    congr 1
    exact Subsingleton.elim _ _
  | step a b n h ih _ =>
    rw [sh_succ h]
    have e : a+1+b=n := by omega
    rw [sh_null e (fun α β hα _ => hg _ _ (front_stay_ne h hα)), smul_zero, add_zero]

    simp only [front_succ h, back_succ h, step_step, Category.assoc, δ_zero_stay]
    rw [ih (fun α β => g (step α) β) (fun _ _ he => hg _ _ (step_ne he)), step_id]

/-- The unequal-cuts vanishing (use normalization on both factors). -/
lemma sh_cut_ne {i j : ℕ} (h : a+b=n) (e : i+j=n) (ha : a ≠ i)
    (g : (⦋i⦌ ⟶ ⦋a⦌) → (⦋j⦌ ⟶ ⦋b⦌) → G)
    (left : ∀ α β, ¬ Mono α → g α β = 0)
    (right : ∀ α β, ¬ Mono β → g α β = 0) :
    sh h (fun α β => g (front e ≫ α) (back e ≫ β)) = 0 := by
  apply sh_null
  intro α β _ _
  rcases lt_or_gt_of_ne ha with hlt|hgt
  · apply left
    intro hm
    exact hlt.not_ge (le_of_mono (front e ≫ α))
  · apply right
    intro hm
    have := le_of_mono (back e ≫ β)
    omega

end Cut

end OAI.NumberTheory.Transcendence.SC

end
end
end
