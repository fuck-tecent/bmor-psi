import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part059Carry
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part075Rect

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Mobile.Algebra
section

/-!
# Algebra for mobile sensors

This file provides:
* blocks of matrices with pair indices; composition of matrices
  routed along a permutation on the first index
* the action of our instruction blocks on evaluation vectors
* functoriality of arithmetic programs under change of ring
* the gauge group and its action on programs
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction

variable {R K : Type}

lemma Slot.ext {e : Layout} {x y : e.Slot} (h : x.tag = y.tag)
    (hu : x.u = y.u) (hs : x.S = y.S) (hg : x.guess = y.guess) : x = y := by
  cases x; cases y; congr

lemma ite_hMul {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a a' : A) (b : B) :
    (if p then a else a') * b = if p then a * b else a' * b := by split <;> rfl

lemma hMul_ite {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a : A) (b b' : B) :
    a * (if p then b else b') = if p then a * b else a * b' := by split <;> rfl

section Blocks
variable {I J L S U V W : Type}

def blk (A : Matrix (I × V) (J × U) R) (i : I) (j : J) : Matrix V U R :=
  A.submatrix (Prod.mk i) (Prod.mk j)

lemma blk_apply (A : Matrix (I × V) (J × U) R) (i j v u) :
    blk A i j v u = A (i,v) (j,u) := rfl

lemma blk_ext {A B : Matrix (I × V) (J × U) R}
    (h : ∀ i j, blk A i j = blk B i j) : A = B := by
  ext ⟨i,v⟩ ⟨j,u⟩
  exact congrFun (congrFun (h i j) v) u

section
variable [Semiring R]

lemma blk_mul [Fintype J] [Fintype V]
    (A : Matrix (I × W) (J × V) R) (B : Matrix (J × V) (L × U) R) (i k) :
    blk (A * B) i k = ∑ j, blk A i j * blk B j k := by
  ext w u
  rw [blk_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

lemma blk_one [DecidableEq I] [DecidableEq U] (i j : I) :
    blk (1 : Matrix (I × U) (I × U) R) i j = if i = j then 1 else 0 := by
  ext
  by_cases h : i = j <;> simp [blk_apply, Matrix.one_apply, h]

lemma blk_kronecker (A : Matrix I J R) (B : Matrix V U R) (i j) :
    blk (A ⊗ₖ B) i j = A i j • B := rfl

lemma blk_routed [DecidableEq S] (p : Equiv.Perm S)
    (A : S → Matrix V U R) (i j) :
    blk (routed p A) i j = if i = p j then A j else 0 := by
  ext
  by_cases h : i = p j <;> simp [blk_apply, routed, h]

lemma blk_copied [DecidableEq S] (A : Matrix (I × V) (I × U) R) (i j : S × I) :
    blk (copied A) i j = if i.1 = j.1 then blk A i.2 j.2 else 0 := by
  ext
  by_cases h : i.1 = j.1 <;> simp [blk_apply, copied, h]

variable [DecidableEq S]

lemma kron_as_routed (A : Matrix V U R) :
    (1 : Matrix S S R) ⊗ₖ A = routed 1 (fun _ => A) := by
  apply blk_ext; intro i j
  rw [blk_kronecker, blk_routed]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma routed_one [DecidableEq U] :
    routed (1 : Equiv.Perm S) (fun _ => (1 : Matrix U U R)) = 1 := by
  apply blk_ext; intro i j
  rw [blk_routed, blk_one]
  rfl

variable [Fintype S] [Fintype V]

lemma blk_mul_routed
    (A : Matrix (I × W) (S × V) R)
    (p : Equiv.Perm S) (B : S → Matrix V U R) (i j) :
    blk (A * routed p B) i j = blk A i (p j) * B j := by
  simp [blk_mul, blk_routed, hMul_ite]

lemma blk_routed_mul
    (p : Equiv.Perm S) (A : S → Matrix W V R)
    (B : Matrix (S × V) (J × U) R) (i j) :
    blk (routed p A * B) (p i) j = A i * blk B i j := by
  simp [blk_mul, blk_routed, ite_hMul]

lemma routed_mul_routed (p q : Equiv.Perm S)
    (A : S → Matrix W V R) (B : S → Matrix V U R) :
    routed p A * routed q B = routed (p*q) (fun i => A (q i) * B i) := by
  apply blk_ext; intro i j
  simp [blk_mul_routed, blk_routed, ite_hMul]; rfl

end
end Blocks

variable {e : Layout} [CommRing R]

/-- Evaluation vector, with inputs grouped as register and memory. -/
def point (z : e.B → R) (μ : e.Memory → R) : e.MonIdx → R :=
  evalVec e.deg (Sum.elim z μ)

lemma evalVec_ext {σ I : Type} [Fintype σ] {d : ℕ} [Field K] [Infinite K]
    {A B : Matrix I (Mon σ d) K}
    (h : ∀ x, A *ᵥ evalVec d x = B *ᵥ evalVec d x) : A = B := by
  classical
  apply Matrix.toLin'.injective
  apply LinearMap.ext_on (span_evalVec d)
  rintro _ ⟨x, rfl⟩
  exact h x

lemma point_ext {I : Type} [Field K] [Infinite K] {A B : Matrix I e.MonIdx K}
    (h : ∀ z μ, A *ᵥ point z μ = B *ᵥ point z μ) : A = B := by
  apply evalVec_ext; intro x
  rw [← Sum.elim_comp_inl_inr x]
  exact h _ _

lemma read_point (M : Matrix e.Memory e.B R) (b : e.Memory → R) (z μ) :
    readMat M b *ᵥ point z μ = point z (μ + (M *ᵥ z + b)) := by
  rw [readMat, point, point, affMat_mulVec_evalVec]
  simp [fromBlocks_mulVec, ← Sum.elim_add_add, add_comm, add_left_comm]

lemma write_point (P : Matrix e.B e.B R) (z μ) :
    writeMat P *ᵥ point z μ = point (z + P *ᵥ (μ ∘ Sum.inr)) μ := by
  simp [writeMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec, fromCols_mulVec]

lemma shift_point (b : e.B → R) (z μ) :
    shiftMat b *ᵥ point z μ = point (z + b) μ := by
  simp [shiftMat, point, affMat_mulVec_evalVec, ← Sum.elim_add_add]

lemma registerPoint (T : Matrix e.B e.B R) (z μ) :
    registerMat e T *ᵥ point z μ = point (T *ᵥ z) μ := by
  simp [registerMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec]

lemma Machine.scanM_mulVec (m : e.Machine R) (b a) (z : e.B → R) :
    m.scanM b a *ᵥ z = (e.n * z m.r) • m.ctl.speed b a := by
  funext i
  simp [scanM, mulVec, dotProduct, ite_mul]
  ring

lemma Machine.scan_point (m : e.Machine R) (b a s z μ) :
    m.scanMat b a s *ᵥ point z μ =
      point z (μ + (e.n * z m.r + m.scanCarry b a s) • m.ctl.speed b a) := by
  rw [scanMat, read_point, scanM_mulVec, add_smul]

/-! ## Change of rings -/

section Map
variable [CommRing K] (φ : R →+* K)

def Control.map (ctl : e.Control R) : e.Control K where
  speed b a := φ ∘ ctl.speed b a
  pen := ctl.pen.map φ

def Machine.map (m : e.Machine R) : e.Machine K :=
  { m with η := fun i => φ ∘ m.η i
           move := fun v a => (m.move v a).map φ
           ctl := m.ctl.map φ }

lemma map_routed {S U V : Type} [DecidableEq S] (p) (A : S → Matrix V U R) :
    (routed p A).map φ = routed p (fun s => (A s).map φ) := by
  ext; simp [routed, apply_ite φ]

lemma map_copied {S I U V : Type} [DecidableEq S] (A : Matrix (I × V) (I × U) R) :
    (copied (S := S) A).map φ = copied (A.map φ) := by
  ext; simp [copied, apply_ite φ]

lemma map_shiftMat (b : e.B → R) :
    (shiftMat b).map φ = shiftMat (φ ∘ b) := by
  simp only [shiftMat, map_affMat, Matrix.map_one _ (map_zero φ) (map_one φ)]
  congr 1
  ext (i|i) <;> simp

lemma map_readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    (readMat M b).map φ = readMat (M.map φ) (φ ∘ b) := by
  simp only [readMat, map_affMat, fromBlocks_map, Matrix.map_one _ (map_zero φ) (map_one φ),
    Matrix.map_zero _ (map_zero φ)]
  congr 1
  ext (i|i) <;> simp

lemma map_writeMat (P : Matrix e.B e.B R) :
    (writeMat P).map φ = writeMat (P.map φ) := by
  simp only [writeMat, map_affMat_linear, fromBlocks_map, fromCols_map,
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_zero _ (map_zero φ)]

namespace Machine
variable (m : e.Machine R)

lemma map_scanMat (b a s) :
    (m.scanMat b a s).map φ = (m.map φ).scanMat b a s := by
  rw [scanMat, scanMat, map_readMat]
  congr 1
  · ext; simp [scanM, Machine.map, Control.map, apply_ite φ]; rfl
  · ext
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, scanCarry, map_mul, map_sub,
      map_natCast, map_intCast]
    rfl

lemma map_op (a) : (m.op a).map φ = (m.map φ).op a := by
  cases a with
  | step => rw [op, op, map_copied]; rfl
  | scan => simp_rw [op, map_routed, map_scanMat]
  | write => simp_rw [op, map_routed, map_writeMat]; rfl
  | pulse b =>
    simp_rw [op, map_routed, map_shiftMat]
    congr 1; funext s; congr 1
    cases b <;> (ext; simp [Machine.map])

lemma map_run (li) : (m.run li).map φ = (m.map φ).run li := by
  induction li with
  | nil => exact Matrix.map_one _ (map_zero φ) (map_one φ)
  | cons a li ih => rw [run_cons, run_cons, Matrix.map_mul, map_op, ih]

lemma map_full : m.full.map φ = (m.map φ).full :=
  map_run φ m _

end Machine

variable (w : e.WorldData) (z : e.SampleData)

lemma map_family (σ : qbar →+* R) (t : Param w z → R) :
    (family w z σ t).map φ = family w z (φ.comp σ) (φ ∘ t) := by
  unfold family load Machine.map
  congr 1
  · funext i j; exact MvPolynomial.map_eval₂Hom ..
  · funext v a; ext i j; exact MvPolynomial.map_eval₂Hom ..

lemma eval_polyMachine (σ : qbar →+* K) (t : Param w z → K) :
    (polyMachine w z).map (MvPolynomial.eval₂Hom σ t) = family w z σ t := by
  rw [polyMachine, map_family]
  congr 1 <;> ext <;> simp

/-- Combine all parameters into one. -/
def pack (u : w.Param → K) (v : z.Param → K) (ctl : e.Control K) :
    Param w z → K
  | .move a => u a
  | .sample a => v a
  | .speed b a i => ctl.speed b a i
  | .pen i j => ctl.pen i j

lemma family_pack (σ : qbar →+* K) (u v ctl) :
    family w z σ (pack w z u v ctl) = load w z σ u v ctl := rfl

end Map

/-! ## Gauge group

Permutations of sectors with affine changes on the mobile register.
-/

/-- Sector routing with affine changes. -/

structure Gauge (e : Layout) (R : Type) [CommRing R] where
  perm : Equiv.Perm e.Sector
  aff : e.Sector → AGL e.B R

lemma Gauge.ext {e : Layout} {R : Type} [CommRing R] {u v : Gauge e R} (h0 : @u.perm = @v.perm) (h1 : @u.aff = @v.aff) : u = v := by
  cases u; cases v; congr

/-- Joint monomial matrix of a gauge block. -/
def reg : AGL e.B R →* Matrix e.MonIdx e.MonIdx R where
  toFun f := affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0)
  map_one' := by simp
  map_mul' f g := by
    simp [affMat_mul, AGL.act, fromBlocks_multiply, fromBlocks_mulVec, ← Sum.elim_add_add]

lemma reg_apply (f : AGL e.B R) :
    reg f = affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0) := rfl

lemma reg_point (f : AGL e.B R) (z μ) :
    reg f *ᵥ point z μ = point (f.act z) μ := by
  simp [reg_apply, point, affMat_mulVec_evalVec, fromBlocks_mulVec, ← Sum.elim_add_add, AGL.act]

lemma reg_linear (g : GL e.B R) :
    reg (AGL.linear g) = registerMat e g.val := by
  simp [reg_apply, registerMat]

lemma reg_shift (d : e.B → R) :
    reg (AGL.shift d) = shiftMat d := by
  simp [reg_apply, shiftMat]

namespace Gauge

variable (g h : e.Gauge R)

instance : One (e.Gauge R) := ⟨⟨1, fun _ => 1⟩⟩

instance : Mul (e.Gauge R) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun s => g.aff (h.perm s) * h.aff s⟩⟩

instance : Inv (e.Gauge R) :=
  ⟨fun g => ⟨g.perm⁻¹, fun s => (g.aff (g.perm⁻¹ s))⁻¹⟩⟩

@[simp] lemma perm_one : (1 : e.Gauge R).perm = 1 := rfl
@[simp] lemma aff_one (s) : (1 : e.Gauge R).aff s = 1 := rfl
@[simp] lemma perm_mul : (g * h).perm = g.perm * h.perm := rfl
@[simp] lemma aff_mul (s) : (g * h).aff s = g.aff (h.perm s) * h.aff s := rfl
@[simp] lemma perm_inv : g⁻¹.perm = g.perm⁻¹ := rfl
@[simp] lemma aff_inv (s) : g⁻¹.aff s = (g.aff (g.perm⁻¹ s))⁻¹ := rfl

instance : Group (e.Gauge R) where
  mul_assoc g h k := Gauge.ext (mul_assoc ..) (by funext s; simp [mul_assoc])
  one_mul g := Gauge.ext (by simp) (by funext s; simp)
  mul_one g := Gauge.ext (by simp) (by funext s; simp)
  inv_mul_cancel g := Gauge.ext (by simp) (by funext s; simp)

section Representation

variable {V : Type} [Fintype V] [DecidableEq V] (ρ : AGL e.B R →* Matrix V V R)

/-- Representation built from a representation of the affine block group. -/
def repr : e.Gauge R →* Matrix (e.Sector × V) (e.Sector × V) R where
  toFun g := routed g.perm (fun s => ρ (g.aff s))
  map_one' := by simp [routed_one]
  map_mul' g h := by simp [routed_mul_routed]

lemma repr_def : repr ρ g = routed g.perm (fun s => ρ (g.aff s)) := rfl

end Representation

/-- Matrix of the gauge in joint degrees. -/
def mat (g : e.Gauge R) : Matrix e.Full e.Full R := repr reg g

lemma mat_def : g.mat = routed g.perm (fun s => reg (g.aff s)) := rfl

@[simp] lemma mat_one : (1 : e.Gauge R).mat = 1 := map_one _

lemma mat_mul : (g * h).mat = g.mat * h.mat := map_mul _ _ _

@[simp] lemma mat_inv_mul : g⁻¹.mat * g.mat = 1 := by rw [← mat_mul]; simp
@[simp] lemma mat_mul_inv : g.mat * g⁻¹.mat = 1 := by rw [← mat_mul]; simp

end Gauge

abbrev FullMat (e : Layout) (R : Type) := Matrix e.Full e.Full R

section Twist

variable (g h : e.Gauge R) (A : e.FullMat R)

/-- Change gauge at the destination by `g`, source by `h`. -/
def twist : e.FullMat R := g.mat * A * h⁻¹.mat

lemma twist_twist (g' h') :
    twist g h (twist g' h' A) = twist (g * g') (h * h') A := by
  simp [twist, Gauge.mat_mul, mul_assoc]

@[simp] lemma twist_id : twist 1 1 A = A := by simp [twist]

@[simp] lemma twist_cancel : twist g⁻¹ h⁻¹ (twist g h A) = A := by simp [twist_twist]

@[simp] lemma twist_one : twist g g 1 = 1 := by simp [twist]

lemma twist_mul (B : e.FullMat R) (k) :
    twist g h (A * B) = twist g k A * twist k h B := by
  simp only [twist, ← mul_assoc]
  rw [mul_assoc _ k⁻¹.mat k.mat, Gauge.mat_inv_mul, mul_one]

lemma blk_twist (s t) :
    blk (twist g h A) (g.perm s) (h.perm t) =
      reg (g.aff s) * blk A s t * reg (h.aff t)⁻¹ := by
  simp [twist, Gauge.mat_def, blk_mul_routed, blk_routed_mul]

/-- Intertwining on one column-sector. -/
def MatchAt (B : e.FullMat R) (t : e.Sector) : Prop :=
  ∀ s, reg (g.aff s) * blk A s t =
    blk B (g.perm s) (h.perm t) * reg (h.aff t)

variable {g h A} {B : e.FullMat R} {t : e.Sector}

lemma MatchAt.twist_eq (hm : MatchAt g h A B t) (s) :
    blk (twist g h A) s (h.perm t) = blk B s (h.perm t) := by
  obtain ⟨s, rfl⟩ := g.perm.surjective s
  rw [blk_twist, hm, mul_assoc, ← map_mul]
  simp

lemma twist_eq_of_match (hm : ∀ t, MatchAt g h A B t) : twist g h A = B := by
  apply blk_ext; intro s t
  obtain ⟨t, rfl⟩ := h.perm.surjective t
  exact (hm t).twist_eq s

lemma match_routed {P Q : e.Sector → Matrix e.MonIdx e.MonIdx R}
    {p q : Equiv.Perm e.Sector}
    (hp : g.perm (p t) = q (h.perm t))
    (hm : reg (g.aff (p t)) * P t = Q (h.perm t) * reg (h.aff t)) :
    MatchAt g h (routed p P) (routed q Q) t := by
  intro s
  rw [blk_routed, blk_routed, ← hp]
  by_cases hst : s = p t
  · subst s; simpa using hm
  · simp [hst]

end Twist

/-- Vertex gauges. -/
abbrev Dress (e : Layout) (R : Type) [CommRing R] := Bool → e.Gauge R

/-- An instruction list interpreted in a change of gauges. -/
def worn (g : e.Dress R) (ops : e.Inst → e.FullMat R) (a : e.Inst) : e.FullMat R :=
  twist (g a.dst) (g a.src) (ops a)

lemma worn_worn (g h : e.Dress R) (ops) :
    worn g (worn h ops) = worn (g * h) ops :=
  funext fun _ => twist_twist ..

@[simp] lemma worn_id (ops : e.Inst → e.FullMat R) : worn 1 ops = ops :=
  funext fun _ => twist_id _

lemma Walk.twist_prod {v w} {li : List e.Inst} (h : Walk v w li)
    (g : e.Dress R) (ops) :
    twist (g w) (g v) (li.map ops).prod = (li.map (worn g ops)).prod := by
  induction h with
  | nil => exact twist_one _
  | cons a _ ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [twist_mul _ _ _ _ (g a.src), ih]
    rfl

lemma twist_full (g : e.Dress R) (m : e.Machine R) :
    twist (g false) (g false) m.full = (e.recipe.map (worn g m.op)).prod :=
  walk_recipe.twist_prod ..

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

abbrev MoveMat (e : Layout) (R : Type) := Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R

def moveGauge (D : GL e.B R) : e.MoveMat R :=
  (1 : Matrix e.J e.J R) ⊗ₖ registerMat e D.val

lemma moveGauge_def (D : GL e.B R) :
    moveGauge D = routed 1 (fun _ => reg (AGL.linear D)) := by
  rw [moveGauge, kron_as_routed, reg_linear]

lemma moveGauge_mul (D E : GL e.B R) :
    moveGauge (D * E) = moveGauge D * moveGauge E := by
  simp [moveGauge_def, routed_mul_routed]

@[simp] lemma moveGauge_one : moveGauge (1 : GL e.B R) = 1 := by
  simp [moveGauge_def, routed_one]

def pushMove (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (v : Bool)
    (A : e.MoveMat R) : e.MoveMat R :=
  reindexed p⁻¹ v (moveGauge (D (!v)) * A * moveGauge (D v)⁻¹)

omit [CommRing R] in
lemma reindexed_round (p : Bool → Equiv.Perm e.J) (v) (A : e.MoveMat R) :
    reindexed p v (reindexed p⁻¹ v A) = A := by
  ext; simp [reindexed]

lemma pushMove_comm (p D v) (A : e.MoveMat R) :
    moveGauge (D (!v)) * A = reindexed p v (pushMove p D v A) * moveGauge (D v) := by
  rw [pushMove, reindexed_round, mul_assoc, ← moveGauge_mul]
  simp

/-- Change of the pen under remarking. -/
def Control.push (ctl : e.Control R) (D : GL e.B R) : e.Control R :=
  { ctl with pen := D.val * ctl.pen }

@[simp] lemma Control.push_one (ctl : e.Control R) : ctl.push 1 = ctl := by
  simp [push]

structure Alignment (m m' : e.Machine R) (p : Bool → Equiv.Perm e.J)
    (D : Bool → GL e.B R) (g g' h : GL e.B e.Z) : Prop where
  base i : m'.handle false (p false i) * h = g * m.handle false i
  probe i : m'.handle true (p true i) * h = g' * m.handle true i
  finite_obs (x) : (g'.val *ᵥ x) m'.r = x m.r
  obs (x) : ((D true).val *ᵥ x) m'.r = x m.r
  label s : m'.tagLabel s = g.val *ᵥ m.tagLabel s
  eta s : m'.η s = (D false).val *ᵥ m.η s
  ctl : m'.ctl = m.ctl.push (D false)
  step v a : moveGauge (D (!v)) * m.move v a =
    reindexed p v (m'.move v a) * moveGauge (D v)

namespace Alignment

variable (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R)
  (g h : GL e.B e.Z)

def rename (i : e.Slot) : e.Slot :=
  { i with u := h.val *ᵥ i.u
           S := h.val * i.S * g⁻¹.val }

lemma rename_cancel (i) : rename g⁻¹ h⁻¹ (rename g h i) = i := by
  simp [rename, ← Matrix.mul_assoc]

def slotPerm : Equiv.Perm e.Slot where
  toFun := rename g h
  invFun := rename g⁻¹ h⁻¹
  left_inv := rename_cancel g h
  right_inv i := by simpa using rename_cancel g⁻¹ h⁻¹ i

def change (v : Bool) : Equiv.Perm e.Sector :=
  (slotPerm g h).prodCongr (p v)

def dress : e.Dress R :=
  fun v => ⟨change p g h v, fun _ => AGL.linear (D v)⟩

@[simp] lemma change_fst (v s) : (change p g h v s).1 = slotPerm g h s.1 := rfl
@[simp] lemma change_snd (v s) : (change p g h v s).2 = p v s.2 := rfl

@[simp] lemma perm_dress (v) : (dress p D g h v).perm = change p g h v := rfl
@[simp] lemma aff_dress (v s) : (dress p D g h v).aff s = AGL.linear (D v) := rfl

section
variable {p D g h} {g' : GL e.B e.Z} {m m' : e.Machine R}
    (a : Alignment m m' p D g g' h)
include a

lemma carry (b i s) : m'.scanCarry b i (change p g h true s) = m.scanCarry b i s := by
  have hs : m'.position true (change p g h true s) = g'.val *ᵥ m.position true s := by
    change (m'.handle true (p true s.2)).val *ᵥ (h.val *ᵥ _) = g'.val *ᵥ (_ *ᵥ _)
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (fun x : GL e.B e.Z => x.val *ᵥ _) (a.probe s.2)
  rw [Machine.scanCarry, hs, a.finite_obs]
  rfl

lemma pulse (b s) :
    change p g h false (m.pulsePerm b s) = m'.pulsePerm b (change p g h false s) := by
  let f := (m.handle false s.2)⁻¹
  let q := (m'.handle false (p false s.2))⁻¹
  have h1 : h * f = q * g := by
    unfold f
    rw [mul_inv_eq_iff_eq_mul, mul_assoc]
    exact (inv_mul_eq_iff_eq_mul.mpr (a.base s.2).symm).symm
  have h1' : h.val * f.val = q.val * g.val := congrArg Units.val h1
  refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
  · rw [Machine.pulsePerm_u]
    change h.val *ᵥ (s.1.u + signed b (f.val *ᵥ m.tagLabel s.1.tag)) =
      h.val *ᵥ s.1.u + signed b (q.val *ᵥ m'.tagLabel s.1.tag)
    rw [a.label, signed_mulVec, signed_mulVec, signed_mulVec,
      mulVec_add, mulVec_mulVec, h1', mulVec_mulVec]
  · rw [Machine.pulsePerm_S]
    change h.val * (s.1.S + signed b f.val) * g⁻¹.val =
      h.val * s.1.S * g⁻¹.val + signed b q.val
    cases b <;> simp [mul_add, add_mul, h1']

lemma step_match (v i t) :
    MatchAt (dress p D g h (!v)) (dress p D g h v)
      (m.op (.step v i)) (m'.op (.step v i)) t := by
  intro s
  have h' := congrArg (fun A => blk A s.2 t.2) (a.step v i)
  simp only [Machine.op, blk_copied, aff_dress, perm_dress, change_fst, change_snd,
    EmbeddingLike.apply_eq_iff_eq]
  split
  · rw [moveGauge_def, moveGauge_def] at h'
    rw [show s.2 = (1 : Equiv.Perm e.J) s.2 from rfl, blk_routed_mul, blk_mul_routed] at h'
    exact h'
  · simp

end

lemma exact_op [Field K] [Infinite K]
    {m m' : e.Machine K} {p} {D} {g g' h} (a : Alignment m m' p D g g' h) :
    worn (dress p D g h) m.op = m'.op := by
  funext opcode
  apply twist_eq_of_match; intro t
  cases opcode with
  | step => exact a.step_match _ _ t
  | scan =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec, reg_point,
      Machine.scan_point, a.carry, a.ctl, AGL.act_linear, a.obs]
    rfl
  | pulse b =>
    rw [Machine.op, Machine.op]
    refine match_routed (a.pulse b t) ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec,
      reg_point, shift_point, a.eta, signed_mulVec, AGL.act_linear, mulVec_add]
    rfl
  | write =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, ← mulVec_mulVec, reg_point,
      write_point, a.ctl, Control.push, AGL.act_linear, mulVec_add]

end Alignment

def remarked (w : e.WorldData) (z : e.SampleData) (σ : GQ) (g : GL e.B e.Z)
    (u : w.Param → ℂ) (v : z.Param → ℂ) (ctl : e.Control ℂ) : e.Machine ℂ :=
  { load w z (conjHom σ) u v ctl with
    tagLabel := fun s => g.val *ᵥ z.label s
    move := w.atPlace refHom u }

/-- Remarking after archimedean conjugation. -/
lemma remark_op {w : e.WorldData} {σ g} (hr : w.Remarks σ g)
    (z : e.SampleData) {u} (hu : UnitBound u) (v ctl) :
    ∃ (u' : w.Param → ℂ) (G : e.Dress ℂ), UnitBound u' ∧ (∀ b s, (G b).aff s = 1) ∧
      worn G (load w z (conjHom σ) u v ctl).op = (remarked w z σ g u' v ctl).op := by
  obtain ⟨p, ⟨g', h, hb, hp, ho⟩, hr⟩ := hr
  obtain ⟨u', hu', hr⟩ := hr u hu
  refine ⟨u', Alignment.dress p 1 g h, hu', by simp, Alignment.exact_op (g' := g') ?_⟩
  refine ⟨hb, hp, ho, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load, hr]

def Machine.cross (m : e.Machine R) (w' : e.WorldData)
    (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (g : GL e.B e.Z) : e.Machine R where
  tagLabel s := g.val *ᵥ m.tagLabel s
  handle := w'.handle
  r := w'.r
  η s := (D false).val *ᵥ m.η s
  move v i := pushMove p D v (m.move v i)
  ctl := m.ctl.push (D false)

/-- Exact gauge change to cross worlds. -/
lemma cross_op [Field K] [Infinite K] {w w' : e.WorldData} {p g}
    (hm : HandleMatch w w' g p) {D : Bool → GL e.B K}
    (ho : ∀ x, ((D true).val *ᵥ x) w'.r = x w.r)
    (z : e.SampleData) (σ u v ctl) :
    let m := load w z σ u v ctl
    ∃ G : e.Dress K, (∀ b s, (G b).aff s = AGL.linear (D b)) ∧
      worn G m.op = (m.cross w' p D g).op := by
  obtain ⟨g', h, hb, hp, hr⟩ := hm
  exact ⟨Alignment.dress p D g h, fun _ _ => rfl,
    Alignment.exact_op (g' := g') ⟨hb, hp, hr, ho, fun _ => rfl, fun _ => rfl, rfl,
      fun _ _ => pushMove_comm ..⟩⟩

end OAI.NumberTheory.Transcendence.Mobile.Layout

end
end
end

-- OAI.NumberTheory.Transcendence.Mobile.Clock
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix hiding mul_inv_rev
open Real (exp log)
open MatrixApprox

variable {e : Layout}

lemma one_le_s (e : Layout) : 1 ≤ (e.s : ℝ) := by
  exact_mod_cast (Nat.succ_le_of_lt e.valid.b_pos).trans e.valid.b_le

lemma log_cardB (e : Layout) : log (Fintype.card e.B) ≤ e.s :=
  (Real.log_le_self (by positivity)).trans (by exact_mod_cast e.valid.b_le)

/-- Data underlying a localization. -/
structure Net (w : e.WorldData) (R : ℝ) where
  F : Bool → e.J → GL e.B ℤ
  U : Bool → e.B → Matrix e.J e.J ℂ
  wide : (e.s : ℝ) ≤ R
  bounded : ∀ v i, GLBound R (F v i)
  valid : w.Valid
  active v a i j : U v a i j ≠ 0 →
    glCast e.Z (F (!v) i * (F v j)⁻¹) =
      w.handle (!v) i * (w.handle v j)⁻¹

variable {w : e.WorldData} {R : ℝ}

namespace Net
variable (f : Net w R)

/-- Comparison map for the flat frame. -/
def chart (v : Bool) (j : e.J) : GL e.B ℂ :=
  w.P v * glCast ℂ (f.F v j)

/-- Map from handle coordinates to the flat frame. -/
def port (v : Bool) (j : e.J) : GL e.B e.Z :=
  (glCast e.Z (f.F v j))⁻¹ * w.handle v j

/-- Compare two charts. -/
def hop (v : Bool) (i j : e.J) : GL e.B ℂ :=
  f.chart (!v) i * (f.chart v j)⁻¹

def move (v : Bool) (a : e.B) : e.MoveMat ℂ :=
  w.fromFrames v f.F (f.U v a)

structure Local (m : e.Machine ℂ) : Prop where
  handle : m.handle = w.handle
  r : m.r = w.r
  step : m.move = f.move

include f

lemma range_one : 1 ≤ R := e.one_le_s.trans f.wide

lemma log_le : log (Fintype.card e.B) ≤ R := e.log_cardB.trans f.wide

lemma bound_chart (v j) : GLBound (3*R) (f.chart v j) :=
  ((f.valid.P_bound v).mul (f.bounded v j).complex).mono (by linarith [f.wide, f.log_le])

lemma port_eq {v a i j} (h : f.U v a i j ≠ 0) :
    f.port (!v) i = f.port v j := by
  rw [port, port, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul]
  simpa only [map_mul, map_inv] using (f.active v a i j h).symm

lemma hop_eq (v i j) :
    f.hop v i j = w.action v (f.F (!v) i * (f.F v j)⁻¹) := by
  simp [hop, chart, World.action, mul_assoc]

lemma blk_move (v a i j) :
    blk (f.move v a) i j = f.U v a i j • registerMat e (f.hop v i j).val := by
  rw [hop_eq]
  rfl

lemma blk_step {m} (hm : f.Local m) (v a s t) :
    blk (m.op (.step v a)) s t =
      if s.1 = t.1 then f.U v a s.2 t.2 • registerMat e (f.hop v s.2 t.2).val
      else 0 := by
  rw [Machine.op, blk_copied, hm.step, blk_move]

end Net

lemma exists_net {u precision} (hw : w.Valid) (hr : (e.s : ℝ) ≤ R)
    (h : w.LocalAt u R precision) :
    ∃ f : Net w R, ∀ v a,
      Near (e.moveRank e.B e.J) (-precision) (w.atPlace refHom u v a) (f.move v a) := by
  obtain ⟨F, hf, hu⟩ := h
  choose U hU hn using hu
  exact ⟨⟨F, U, hr, hf, hw, hU⟩, hn⟩

/-- Add a sample increment. -/
def Machine.nudge (m : e.Machine ℂ) (P : GL e.B ℂ) (d : e.SampleIdx → e.B → ℤ) :
    e.Machine ℂ :=
  { m with tagLabel := fun i => m.tagLabel i + reduce e.n (d i)
           η := fun i => m.η i - P • frac e.n (d i) }

lemma Net.Local.nudge {f : Net w R} {m} (hm : f.Local m) (P d) :
    f.Local (m.nudge P d) :=
  ⟨hm.handle, hm.r, hm.step⟩

namespace ClockShift
variable (f : Net w R) (d : e.SampleIdx → e.B → ℤ)

/-- Clock in the finite flat frame. -/
def tick (k : GL e.B e.Z) (i : e.Slot) : e.B → e.Z :=
  k • (i.S *ᵥ reduce e.n (d i.tag))

/-- Integral vector used for the change, in Betti coordinates. -/
def jump (v : Bool) (s : e.Sector) : e.B → ℤ :=
  f.F v s.2 • sawVec (10 * R) (tick d (f.port v s.2) s.1)

def offset (v : Bool) (s : e.Sector) : e.B → ℂ :=
  -(w.P v • frac e.n (jump f d v s))

def slot (r : ℝ) (k : GL e.B e.Z) : Equiv.Perm e.Slot where
  toFun i :=
    { i with u := i.u + k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  invFun i :=
    { i with u := i.u - k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  left_inv i := by simp [tick]
  right_inv i := by simp [tick]

def perm (v : Bool) : Equiv.Perm e.Sector where
  toFun s := (slot d R (f.port v s.2) s.1, s.2)
  invFun s := ((slot d R (f.port v s.2)).symm s.1, s.2)
  left_inv s := by simp
  right_inv s := by simp

def dress : e.Dress ℂ :=
  fun v => ⟨perm f d v, fun s => AGL.shift (offset f d v s)⟩

lemma bound_jump (v s) : VecSmall (-8 * R) (frac e.n (jump f d v s)) := by
  rw [jump, frac_gsmul]
  exact ((sawVec_bound _ _).gsmul (f.bounded v s.2).complex).mono (by linarith [f.log_le])

lemma bound_offset (v s) : VecSmall 0 (offset f d v s) :=
  ((bound_jump f d v s).gsmul (f.valid.P_bound v)).neg.mono (by
    linarith [f.wide, f.log_le, f.range_one])

lemma offset_eq (v s) :
    offset f d v s = -(f.chart v s.2 •
      frac e.n (sawVec (10 * R) (tick d (f.port v s.2) s.1))) := by
  rw [offset, jump, frac_gsmul, Net.chart, mul_smul]

lemma perm_fst (v s) :
    (perm f d v s).1 = slot d R (f.port v s.2) s.1 := rfl

@[simp] lemma perm_snd (v s) : (perm f d v s).2 = s.2 := rfl

lemma perm_u (v s) :
    (perm f d v s).1.u =
      s.1.u + (w.handle v s.2)⁻¹ • reduce e.n (jump f d v s) := by
  rw [jump, reduce_gsmul, ← mul_smul]
  have h : (w.handle v s.2)⁻¹ * glCast e.Z (f.F v s.2) = (f.port v s.2)⁻¹ := by
    simp [Net.port]
  rw [h]
  rfl

@[simp] lemma perm_jump (v s) :
    jump f d v (perm f d v s) = jump f d v s := rfl

@[simp] lemma dress_perm (v) : (dress f d v).perm = perm f d v := rfl

@[simp] lemma dress_aff (v s) : (dress f d v).aff s = AGL.shift (offset f d v s) := rfl

variable {m : e.Machine ℂ} (hm : f.Local m)

def Safe (m : e.Machine ℂ) (a : e.Inst) (t : e.Sector) : Prop :=
  MatchAt (dress f d a.dst) (dress f d a.src)
    (m.op a) ((m.nudge (w.P false) d).op a) t

lemma write (m : e.Machine ℂ) (t) : Safe f d m .write t := by
  unfold Safe
  rw [Machine.op, Machine.op]
  refine match_routed rfl ?_
  apply point_ext; intro z μ
  simp only [Inst.dst, Inst.src, dress_aff, Equiv.Perm.one_apply,
    ← mulVec_mulVec, reg_point, write_point, AGL.act_shift]
  rw [add_right_comm]
  rfl

include hm

lemma step (v i t) : Safe f d m (.step v i) t := by
  intro s
  simp only [Inst.src, Inst.dst, dress_aff, dress_perm, f.blk_step hm,
    f.blk_step (hm.nudge _ _), perm_snd, perm_fst]
  by_cases hu : f.U v i s.2 t.2 = 0
  · simp [hu]
  have hp := f.port_eq hu
  simp only [hp, Equiv.apply_eq_iff_eq]
  split
  case isFalse => simp
  rename_i hst
  rw [Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (_ • ·)
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, reg_point, registerPoint, AGL.act_shift, mulVec_add,
    ← gsmul]
  rw [offset_eq, offset_eq, hst, hp, Net.hop, mul_smul, mul_smul]
  simp

lemma perm_position (v s) :
    m.position v (perm f d v s) = m.position v s + reduce e.n (jump f d v s) := by
  simp only [Machine.position, hm.handle, perm_u, perm_snd, ← gsmul,
    smul_add, smul_inv_smul]

lemma scan_at (b i t)
    (he : ((m.position true (perm f d true t) m.r).val : ℤ) =
      (m.position true t m.r).val + jump f d true t m.r) :
    Safe f d m (.scan b i) t := by
  let πt := perm f d true t
  have hc : m.scanCarry b i πt = m.scanCarry b i t + jump f d true t m.r := by
    have hx : ((m.position true πt m.r).val : ℂ) =
        ((m.position true t m.r).val : ℂ) + jump f d true t m.r := by
      exact_mod_cast he
    rw [Machine.scanCarry, Machine.scanCarry, hx,
        show πt.1.guess = t.1.guess from rfl]
    abel
  have hr (x : e.B → ℂ) : (w.P true • x) m.r = x m.r := by
    rw [hm.r]; exact f.valid.reader x
  have hd : (e.n : ℂ) * offset f d true t m.r = -(jump f d true t m.r : ℂ) := by
    rw [offset, Pi.neg_apply, hr, mul_neg, cast_mul_frac]
  unfold Safe
  rw [Machine.op, Machine.op]
  refine match_routed rfl ?_
  change reg (AGL.shift (offset f d true t)) * m.scanMat b i t =
    m.scanMat b i πt * reg (AGL.shift (offset f d true t))
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, reg_point, Machine.scan_point, AGL.act_shift]
  rw [Pi.add_apply, mul_add, hd, hc]
  rw [add_add_add_comm _ (- _), neg_add_cancel, add_zero]

lemma scan (b i) :
    Mostly (exp (-R)) (Safe f d m (.scan b i)) := by
  have hv := mostly_val (perm f d true)
    (fun t => m.position true t m.r)
    (fun t => jump f d true t m.r)
    (fun t => congrFun (perm_position f d hm true t) m.r)
    (by simp)
    (δ := exp (-8 * R))
    (fun t => by simpa only [norm_frac] using bound_jump f d true t m.r)
  exact (hv.imp (scan_at f d hm b i)).mono (Real.exp_le_exp.mpr (by linarith [f.range_one]))

lemma pulse_tick (b t) :
    tick d (f.port false t.2) (m.pulsePerm b t).1 =
      tick d (f.port false t.2) t.1 +
      reduce e.n ((f.F false t.2)⁻¹ • signed b (d t.1.tag)) := by
  rw [tick, tick, Machine.pulsePerm_S, Machine.pulsePerm_tag, hm.handle, add_mulVec, smul_add, reduce_gsmul, reduce_signed, map_inv]
  rw [add_right_inj]
  rw [Net.port, mul_smul]
  cases b <;> simp only [signed_false, signed_true, neg_mulVec, ← gsmul, smul_neg, smul_inv_smul]

lemma pulse_at (b t)
    (he : jump f d false (m.pulsePerm b t) = jump f d false t + signed b (d t.1.tag)) :
    Safe f d m (.pulse b) t := by
  unfold Safe
  rw [Machine.op, Machine.op]
  simp only [Inst.src, Inst.dst]
  refine match_routed ?_ ?_
  · simp only [dress_perm]
    refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
    · rw [Machine.pulsePerm_u, perm_u, perm_u, he, Machine.pulsePerm_u]
      simp only [Machine.nudge, perm_snd, Machine.pulsePerm_j,
        show (perm f d false t).1.tag = t.1.tag from rfl, hm.handle, reduce_add, reduce_signed,
        ← gsmul, smul_add, smul_signed, signed_add]
      abel
    · rw [Machine.pulsePerm_S]
      change (m.pulsePerm b t).1.S = _
      rw [Machine.pulsePerm_S]
      rfl
  · apply point_ext
    intro z μ
    simp only [dress_aff, dress_perm, ← mulVec_mulVec, reg_point, shift_point, AGL.act_shift,
      Machine.nudge, show (perm f d false t).1.tag = t.1.tag from rfl]
    rw [offset, he, frac_add, frac_signed, smul_add, smul_signed, offset]
    apply congrArg (fun z => point z μ)
    cases b <;> simp only [signed_false, signed_true] <;> abel

lemma pulse (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) (b) :
    Mostly (exp (-R)) (Safe f d m (.pulse b)) := by
  have logb := f.log_le
  have hr := f.range_one
  refine Mostly.mono (Mostly.imp (mostly_sawVec (r := 10 * R) (by linarith)
    (s := -50 * R) (m.pulsePerm b)
    (fun t => tick d (f.port false t.2) t.1)
    (fun t => (f.F false t.2)⁻¹ • signed b (d t.1.tag))
    (fun t => pulse_tick f d hm b t)
    (fun t => rfl)
    ?_) ?_) (Real.exp_le_exp.mpr (by linarith))
  · intro t
    rw [frac_gsmul, frac_signed]
    exact (((hd _).signed b).gsmul (f.bounded false t.2).inv.complex).mono (by linarith)
  · intro t ht
    apply pulse_at f d hm
    rw [jump, ht, Machine.pulsePerm_j, smul_add, smul_inv_smul]
    rfl

lemma safe (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) (a : e.Inst) :
    Mostly (exp (-R)) (Safe f d m a) := by
  cases a with
  | step v i => exact mostly_all (by positivity) (step f d hm v i)
  | scan b i => exact scan f d hm b i
  | write => exact mostly_all (by positivity) (write f d m)
  | pulse b => exact pulse f d hm hd b

end ClockShift

lemma lowRank_of_match {K : Type} [Field K] {A B : e.FullMat K} {g h : e.Gauge K} {δ : ℝ}
    (hm : Mostly δ (MatchAt g h A B)) :
    LowRank (δ * Fintype.card e.Full) (twist g h A - B) := by
  obtain ⟨s, hs, hm⟩ := hm
  let bad : Finset e.Full := (s.map h.perm.toEmbedding) ×ˢ Finset.univ
  refine (LowRank.of_cols (· ∈ bad) ?_).mono ?_
  · rintro ⟨i, u⟩ ⟨j, v⟩ hj
    obtain ⟨t, rfl⟩ := h.perm.surjective j
    have ht : t ∉ s := fun ht => hj (Finset.mem_product.mpr
      ⟨Finset.mem_map.mpr ⟨t, ht, rfl⟩, Finset.mem_univ _⟩)
    exact sub_eq_zero.mpr (congrFun (congrFun ((hm t ht).twist_eq i) u) v)
  · rw [Fintype.card_coe, Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    unfold bad
    rw [Finset.card_product, Finset.card_map, Finset.card_univ, Nat.cast_mul]
    gcongr

/-- A two-sided bound on the affine changes in a gauge. -/
structure Gauge.Tame {K : Type} [NormedField K] (g : e.Gauge K) (r : ℝ) : Prop where
  linear (s) : GLBound r (g.aff s).lin
  offset (s) : VecSmall r (g.aff s).offset
  offsetInv (s) : VecSmall r (g.aff s)⁻¹.offset

namespace Gauge.Tame
variable {K : Type} [NormedField K] {g h : e.Gauge K} {r q : ℝ}

lemma mono (hg : g.Tame r) (hrq : r ≤ q) : g.Tame q where
  linear s := (hg.linear s).mono hrq
  offset s := (hg.offset s).mono hrq
  offsetInv s := (hg.offsetInv s).mono hrq

lemma inv (hg : g.Tame r) : g⁻¹.Tame r where
  linear s := (hg.linear _).inv
  offset s := hg.offsetInv _
  offsetInv s := by rw [Gauge.aff_inv, inv_inv]; exact hg.offset _

lemma of_linear (D : e.Sector → GL e.B K) (hb : ∀ s, GLBound r (D s))
    (ha : ∀ s, g.aff s = AGL.linear (D s)) : g.Tame r where
  linear s := by rw [ha]; exact hb s
  offset s := by rw [ha]; exact VecSmall.zero
  offsetInv s := by rw [ha, ← map_inv]; exact VecSmall.zero

lemma one : (1 : e.Gauge K).Tame 0 :=
  of_linear (fun _ => 1) (fun _ => GLBound.one) (fun _ => rfl)

lemma of_shift (hr : 0 ≤ r) (x : e.Sector → e.B → K) (hb : ∀ s, VecSmall r (x s))
    (ha : ∀ s, g.aff s = AGL.shift (x s)) : g.Tame r where
  linear s := by rw [ha]; exact GLBound.one.mono hr
  offset s := by rw [ha]; exact hb s
  offsetInv s := by rw [ha, ← AGL.shift_neg]; exact (hb s).neg

lemma mul (hg : g.Tame r) (hh : h.Tame q) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    (g*h).Tame (r + q + 2 * e.s) := by
  have logb := e.log_cardB
  have hs := e.one_le_s
  constructor
  · intro i
    exact ((hg.linear _).mul (hh.linear _)).mono (by linarith)
  · intro i
    exact (((hh.offset i).gsmul (hg.linear _)).add (hg.offset _)).mono (by
      rw [← max_add_add_right, max_le_iff]
      constructor <;> linarith)
  · intro i
    rw [Gauge.aff_mul, mul_inv_rev]
    exact (((hg.offsetInv _).gsmul (hh.linear _).inv).add (hh.offsetInv _)).mono (by
      rw [← max_add_add_right, max_le_iff]
      constructor <;> linarith)

end Gauge.Tame

/-- The clock argument. An exact change of samples costs very little rank
and a small gauge change on localized moves. -/
lemma tiny_nudge {m} {f : Net w R} (hm : f.Local m)
    {d} (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) :
    ∃ g : e.Dress ℂ, (∀ v, (g v).Tame 0) ∧
      ∀ a, LowRank (exp (-R) * Fintype.card e.Full)
        (worn g m.op a - (m.nudge (w.P false) d).op a) :=
  ⟨ClockShift.dress f d,
    fun v => Gauge.Tame.of_shift le_rfl _ (ClockShift.bound_offset f d v) (fun _ => rfl),
    fun a => lowRank_of_match (ClockShift.safe f d hm hd a)⟩

/-! ## Flat coordinates (for terminal play)

With localized moves and a given lift of each sample label, make a
different change of gauge using the net. Move blocks become scalar,
and the remaining blocks are described using frames, carries,
guesses, and the sum points.
-/

/-- A lift for every label. -/
structure Lifts (m : e.Machine ℂ) (R : ℝ) where
  x : e.SampleIdx → e.B → ℤ
  lifts : ∀ i, reduce e.n (x i) = m.tagLabel i
  bounded : ∀ i, VecSmall R (frac e.n (x i))

def Lifts.point {m : e.Machine ℂ} (l : Lifts m R) (P : GL e.B ℂ)
    (i : e.SampleIdx) : e.B → ℂ :=
  SumPoint P e.n (m.η i) (l.x i)

/-- Dependence of a flat pulse on the sum point. -/
def Tile.addend {r} (t : e.Tile r) (b : Bool) (W : e.B → ℂ) : e.B → ℂ :=
  (glCast ℂ t.frame)⁻¹ • signed b W + fun i => (t.carry i : ℂ)

/-- A finite palette of blocks after passing to the flat gauge. -/
def flatBlock (m : e.Machine ℂ) (P : GL e.B ℂ) {r} (t : e.Tile r) (W : e.B → ℂ) :
    e.Inst → Matrix e.MonIdx e.MonIdx ℂ
  | .step .. => 1
  | .write => writeMat ((P * glCast ℂ t.frame)⁻¹.val * m.ctl.pen)
  | .pulse b => shiftMat (t.addend b W)
  | .scan b a => readMat (m.scanM b a * (glCast ℂ t.frame).val)
      ((e.n * ((t.carry m.r : ℂ) - t.guess.val)) • m.ctl.speed b a)

namespace Net
variable (f : Net w R)

def liftPort (v : Bool) (s : e.Sector) : e.B → ℤ :=
  vals (f.port v s.2 • s.1.u)

/-- Gauge to flat coordinates. -/
def flat : e.Dress ℂ :=
  fun v => ⟨1, fun s => ⟨(f.chart v s.2)⁻¹, frac e.n (f.liftPort v s)⟩⟩

lemma act_flat (v s z) :
    ((f.flat v).aff s).act z = (f.chart v s.2)⁻¹ • z + frac e.n (f.liftPort v s) := rfl

lemma tame_flat (v) : (f.flat v).Tame (5 * R) := by
  have hr := f.range_one
  constructor
  · exact fun s => (f.bound_chart v s.2).inv.mono (by linarith)
  · exact fun _ => (vals_bound _).mono (by linarith)
  · intro s
    rw [AGL.offset_inv]
    exact ((vals_bound _).gsmul (f.bound_chart v s.2).inv.inv).neg.mono (by
      linarith [f.log_le])

lemma flat_worn (m : e.Machine ℂ) (a s t) :
    blk (worn f.flat m.op a) s t =
      reg ((f.flat a.dst).aff s) * blk (m.op a) s t * reg ((f.flat a.src).aff t)⁻¹ :=
  blk_twist (f.flat a.dst) (f.flat a.src) (m.op a) s t

lemma flat_eq (m : e.Machine ℂ) (a s t) {B}
    (h : reg ((f.flat a.dst).aff s) * blk (m.op a) s t =
      B * reg ((f.flat a.src).aff t)) :
    blk (worn f.flat m.op a) s t = B := by
  rw [flat_worn, h, mul_assoc, ← map_mul]; simp

lemma carried (v j) {x : e.B → ℤ} (hx : VecSmall (6 * R) (frac e.n x))
    (g : e.Carry) :
    ∃ τ : e.Tile (7 * R), τ.frame = f.F v j ∧ τ.carry = excess e.n x ∧ τ.guess = g := by
  have hr := f.range_one
  refine ⟨⟨f.F v j, excess e.n x, g, (f.bounded v j).mono (by linarith),
      (excess_bound hx).mono ?_⟩, rfl, rfl, rfl⟩
  rw [max_eq_right (by linarith : 0 ≤ 6 * R)]
  linarith

lemma blank (v j) :
    ∃ τ : e.Tile (7 * R), τ.frame = f.F v j := by
  obtain ⟨τ, hτ, -⟩ := f.carried v j (x := 0) (by rw [frac_zero]; exact VecSmall.zero)
    (Classical.ofNonempty)
  exact ⟨τ, hτ⟩

variable {m : e.Machine ℂ} (l : Lifts m R)

def Colored (a : e.Inst) : Prop :=
  ∀ s t, blk (m.op a) s t ≠ 0 → s.1.tag = t.1.tag ∧
    ∃ (τ : e.Tile (7 * R)) (c : ℂ), blk (worn f.flat m.op a) s t =
      c • flatBlock m (w.P false) τ (l.point (w.P false) t.1.tag) a

lemma colored_write : f.Colored l .write := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = t := by by_contra hn; simp [hn] at h
  subst s
  obtain ⟨τ, hτ⟩ := f.blank false t.2
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, Equiv.Perm.one_apply, ite_eq_left rfl, flatBlock, hτ, one_smul]
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, write_point, reg_point, act_flat, smul_add, Inst.dst, Inst.src]
  rw [add_right_comm]
  rfl

variable (hm : f.Local m)
include hm

lemma colored_step (v i) : f.Colored l (.step v i) := by
  intro s t h
  rw [f.blk_step hm] at h
  have hst : s.1 = t.1 := by by_contra hn; simp [hn] at h
  have hu : f.U v i s.2 t.2 ≠ 0 := by intro hn; simp [hn] at h
  obtain ⟨τ, -⟩ := f.blank v t.2
  refine ⟨by rw [hst], τ, f.U v i s.2 t.2, ?_⟩
  apply f.flat_eq
  rw [f.blk_step hm, ite_eq_left hst, flatBlock, Matrix.mul_smul, Matrix.smul_mul, one_mul]
  apply congrArg (f.U v i s.2 t.2 • ·)
  apply point_ext; intro z μ
  rw [← mulVec_mulVec, registerPoint, reg_point, reg_point, act_flat, act_flat, Inst.dst,
    Inst.src, ← gsmul, hop, mul_smul, inv_smul_smul, liftPort, liftPort, f.port_eq hu, hst]

lemma colored_scan (b a) : f.Colored l (.scan b a) := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = t := by by_contra hn; simp [hn] at h
  subst s
  let x := f.F true t.2 • f.liftPort true t
  have hx : VecSmall (6 * R) (frac e.n x) := by
    unfold x
    rw [frac_gsmul]
    exact ((vals_bound _).gsmul (f.bounded true t.2).complex).mono (by
      linarith [f.log_le, f.range_one])
  have hx' : reduce e.n x = m.position true t := by
    unfold x
    rw [reduce_gsmul, liftPort, reduce_vals, port, mul_smul, smul_inv_smul,
      Machine.position, hm.handle]
    rfl
  obtain ⟨τ, hτ, hc, hg⟩ := f.carried true t.2 hx (t.1.guess b a)
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, Equiv.Perm.one_apply, ite_eq_left rfl, flatBlock, hτ, hc, hg, one_smul]
  apply point_ext; intro z μ
  have hr (y : e.B → ℂ) : (w.P true • y) m.r = y m.r := by
    rw [hm.r]; exact f.valid.reader y
  have hz : glCast ℂ (f.F true t.2) • (((f.flat true).aff t).act z) =
      SumPoint (w.P true) e.n z x := by
    unfold x
    rw [act_flat, chart, mul_inv_rev, mul_smul, smul_add, smul_inv_smul, sumPoint_def,
      frac_gsmul]
  rw [Inst.dst, Inst.src, ← mulVec_mulVec, ← mulVec_mulVec, Machine.scan_point, reg_point,
    reg_point, read_point, ← mulVec_mulVec, ← gsmul, hz, Machine.scanM_mulVec,
    scan_read m b a hr hx', mul_add, add_smul]

lemma colored_pulse (b) : f.Colored l (.pulse b) := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = m.pulsePerm b t := by by_contra hn; simp [hn] at h
  subst s
  let x := f.liftPort false t + (f.F false t.2)⁻¹ • signed b (l.x t.1.tag)
  have hx : VecSmall (6 * R) (frac e.n x) := by
    unfold x
    rw [frac_add, frac_gsmul, frac_signed]
    exact ((vals_bound _).add (((l.bounded _).signed b).gsmul (f.bounded false t.2).inv.complex)).mono
      (by
        rw [← max_add_add_right]
        apply max_le <;> linarith [f.log_le, f.range_one])
  have hx' : f.liftPort false (m.pulsePerm b t) = vals (reduce e.n x) := by
    unfold x
    rw [reduce_add, reduce_gsmul, reduce_signed, l.lifts, map_inv,
      liftPort, liftPort, reduce_vals, Machine.pulsePerm_j, Machine.pulsePerm_u, hm.handle,
      smul_add, smul_signed, ← gsmul]
    rw [port, mul_smul, mul_smul, smul_inv_smul, smul_signed]
  obtain ⟨τ, hτ, hc, -⟩ := f.carried false t.2 hx (Classical.ofNonempty)
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, ite_eq_left rfl, flatBlock, one_smul]
  have he : (fun i => (τ.carry i : ℂ)) =
      frac e.n (f.liftPort false (m.pulsePerm b t)) - frac e.n x := by
    rw [hx', hc]
    exact funext (cast_excess x)
  apply point_ext; intro z μ
  rw [← mulVec_mulVec, ← mulVec_mulVec, shift_point, reg_point, reg_point, shift_point,
    Inst.dst, Inst.src, act_flat, act_flat, Machine.pulsePerm_j, Tile.addend, hτ, he]
  apply congrArg (fun z => point z μ)
  unfold x
  simp only [chart, Lifts.point, sumPoint_def, frac_add, frac_gsmul, frac_signed,
    signed_add, smul_add, smul_signed, mul_inv_rev, map_inv, mul_smul]
  abel

lemma flat_colored (a s t) (h : blk (worn f.flat m.op a) s t ≠ 0) :
    s.1.tag = t.1.tag ∧
    ∃ (τ : e.Tile (7 * R)) (c : ℂ), blk (worn f.flat m.op a) s t =
      c • flatBlock m (w.P false) τ (l.point (w.P false) t.1.tag) a := by
  have h0 : blk (m.op a) s t ≠ 0 := fun he => h (by rw [flat_worn, he, mul_zero, zero_mul])
  suffices f.Colored l a from this s t h0
  cases a with
  | write => exact f.colored_write l
  | step v i => exact f.colored_step l hm v i
  | scan b a => exact f.colored_scan l hm b a
  | pulse b => exact f.colored_pulse l hm b

end Net
end OAI.NumberTheory.Transcendence.Mobile.Layout

end
end
end
