import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part018Defs
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part108Sense

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Lift.Letters
section

/-!
# The column word and its reference action

A request has address (position, column) and an argument.
Use letters X (shear with those row arguments), Y (pulse at that
column), H (exciting translation from the drive), each with either
sign. For the reference comparison use exact motions for H as
well as X and Y; the commutator then gives a central step activating
the column. In the grid basis, up to controlled rank loss, it
is diagonal with the required phase.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

variable (P : Config)

set_option synthInstance.maxSize 1024 in
/-- Address (position, column) of a column request. -/
structure Addr where
  i : P.B.Island
  k : P.B.Slot
  c : P.B.Col

set_option synthInstance.maxSize 1024 in
instance : Finite P.Addr :=
  Finite.of_injective (fun d => (d.i, d.k, d.c)) (by rintro ⟨⟩ ⟨⟩; simp)

set_option synthInstance.maxSize 1024 in
abbrev Addr.Arg {P : Config} (d : P.Addr) := P.B.Arg d.i

variable (m : ℕ) (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)

set_option synthInstance.maxSize 1024 in
def pos := P.B.pos d.i d.k

set_option synthInstance.maxSize 1024 in
/-- Signed integer row arguments. -/
def coeff : P.B.Row → P.B.I d.i → ℤ :=
  signed b (fun r j => (a (r,d.c) j).val)

set_option synthInstance.maxSize 1024 in
def dirX := P.x d.i d.k (P.coeff d a b)

set_option synthInstance.maxSize 1024 in
/-- Y column insertion. -/
def insertY {R : Type*} [Zero R] (v : P.V → R) : P.L.YDir R :=
  .of fun j c => if c = d.c then v j else 0

set_option synthInstance.maxSize 1024 in
def dirY := signed b (P.insertY d P.e)
set_option synthInstance.maxSize 1024 in
def aim := P.insertY d P.w

set_option synthInstance.maxSize 1024 in
lemma coeff_lt (r j) : (P.coeff d a b r j).natAbs < P.B.U := by
  cases b <;> simp [coeff]

set_option synthInstance.maxSize 1024 in
lemma dirX_true : P.dirX d a true = -P.dirX d a false := P.x_neg _ _ _

set_option synthInstance.maxSize 1024 in
lemma dirY_true : P.dirY d true = -P.dirY d false := rfl

section
variable {R : Type*} [CommRing R]

set_option synthInstance.maxSize 1024 in
lemma cast_insertY (v) :
    (Matrix.map (P.insertY d v) (Int.castRingHom R)) = P.insertY d ((Int.castRingHom R ∘ v)) := by
  ext
  simp [insertY]

set_option synthInstance.maxSize 1024 in
lemma mul_insertY (A : Matrix P.V P.V R) (v) :
    A * P.insertY d v = P.insertY d (A *ᵥ v) := by
  ext j c
  by_cases h : c = d.c
  · simp [Matrix.mul_apply, insertY, h, mulVec, dotProduct]
  · simp [Matrix.mul_apply, insertY, h]

set_option synthInstance.maxSize 1024 in
lemma linear_dirY (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val * (Matrix.map (P.dirY d b) (Int.castRingHom R)) =
      (Matrix.map (P.dirY d b) (Int.castRingHom R)) := by
  cases b
  · rw [dirY, signed_false, cast_insertY, mul_insertY, linear_e]
  · rw [dirY, signed_true, Matrix.map_neg, Matrix.mul_neg, cast_insertY,
      mul_insertY, linear_e]
    simp

end

set_option synthInstance.maxSize 1024 in
lemma move_dirY :
    (P.move false).val * P.dirY d b = signed b (P.aim d) := by
  cases b <;> simp [dirY, aim] <;> rw [mul_insertY, move_e]

set_option synthInstance.maxSize 1024 in
lemma response_aim (r : P.B.Reads d.i) :
    P.response P.home d.i (P.coeff d a false) (P.aim d) r =
      Instructions.colPhase P.κ d.i d.c a r := by
  rw [response, Fintype.prod_prod_type, Fintype.prod_eq_single d.c]
  swap
  · intro c hc
    have hz : (P.aim d).col c = 0 := by ext; simp [aim, insertY, hc]
    simp [echo, hz, arg_zero, Function.comp_def]
  have hw : (P.aim d).col d.c = P.w := by ext; simp [aim, insertY]
  simp only [echo, hw, arg_w_mod, freq_home, Units.val_one, one_mul]
  have map_sum (s : Finset P.B.Row) (f : P.B.Row → P.Zn) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    induction s using Finset.induction_on <;> simp [*, AddChar.map_add_eq_mul]
  rw [Instructions.colPhase, Finset.mul_sum, map_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
  rw [dotProduct_smul]
  simp [dotProduct, coeff, mul_comm]

inductive Letter
  | X : Bool → Letter
  | Y : Bool → Letter
  | H : Bool → Letter

set_option synthInstance.maxSize 1024 in
instance : Finite Letter :=
  Finite.of_surjective (Sum.elim Letter.X (Sum.elim Letter.Y Letter.H)) (by
    rintro (_|_|_)
    · exact ⟨.inl _, rfl⟩
    · exact ⟨.inr (.inl _), rfl⟩
    · exact ⟨.inr (.inr _), rfl⟩)

set_option synthInstance.maxSize 1024 in
/-- Commutator word. -/
def word : List Letter :=
  [.X true, .H false, .Y true, .H true,
   .X false, .H false, .Y false, .H true]

set_option synthInstance.maxSize 1024 in
lemma word_length : word.length = 8 := rfl
set_option synthInstance.maxSize 1024 in
def play {M : Type*} [Monoid M] (g : Letter → M) := (word.map g).prod

set_option synthInstance.maxSize 1024 in
lemma play_eq {M : Type*} [Monoid M] (g : Letter → M) :
    play g = g (.X true) * (g (.H false) * g (.Y true) * g (.H true)) *
      (g (.X false) * (g (.H false) * g (.Y false) * g (.H true))) := by
  simp [play, word, mul_assoc]

set_option synthInstance.maxSize 1024 in
lemma play_count (r : ℝ) : (word.map (fun _ => r)).sum = 8 * r := by
  rw [List.map_const', word_length, List.sum_replicate]; simp

set_option synthInstance.maxSize 1024 in
abbrev GateMat (m : ℕ) (R : Type*) := Matrix (P.State m) (P.State m) R
set_option synthInstance.maxSize 1024 in
abbrev ModelMat (m : ℕ) := Matrix (P.Labels m) (P.Labels m) ℂ
set_option synthInstance.maxSize 1024 in
abbrev Decoder (m : ℕ) := Coord (P.Labels m) (P.State m) ℂ

set_option synthInstance.maxSize 1024 in
/-- Exact command family using a parameterized motion for H. -/
def cmd (motion : Bool → P.GateMat m ℂ) : Letter → P.GateMat m ℂ
  | .X b => (P.sys E σ).X (P.F m σ) (P.dirX d a b)
  | .Y b => (P.sys E σ).Y (P.F m σ) (P.dirY d b)
  | .H b => motion b

set_option synthInstance.maxSize 1024 in
def refMotion := (P.sys E 1).refH (P.move b) (P.jump m b)

set_option synthInstance.maxSize 1024 in
lemma excited :
    P.refMotion m E false * (P.sys E 1).Y (P.F m 1) (P.dirY d b) * P.refMotion m E true =
      (P.sys E 1).Y (P.F m 1) (signed b (P.aim d)) := by
  rw [refMotion, refMotion, move_true, jump_true,
    WeylSystem.refH_Y_inv _ _ _ _ _ (fun j => P.F_jump j false), move_dirY]

set_option synthInstance.maxSize 1024 in
lemma ref_exact :
    play (P.cmd m E 1 d a (P.refMotion m E)) =
      (P.sys E 1).Z (P.Spine m) (P.dirX d a false * P.aim d) := by
  rw [play_eq]
  simp only [cmd]
  rw [excited, excited, signed_true, signed_false, dirX_true, WeylSystem.commutator]

set_option synthInstance.maxSize 1024 in
/-- Reorder putative labels to the target `Labels` shape. -/
abbrev parade := reindex (P.relabel m) (P.relabel m) (α := ℂ)

set_option synthInstance.maxSize 1024 in
abbrev decoder
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) : P.Decoder m :=
  g.symm.reindex (P.relabel m) (.refl _)

set_option synthInstance.maxSize 1024 in
lemma decode
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) (A : P.GateMat m ℂ) :
    (P.decoder m g).change (P.decoder m g) A = P.parade m (g.symm.change g.symm A) :=
  g.symm.reindex_change g.symm (P.relabel m) (.refl _) (P.relabel m) (.refl _) A

set_option synthInstance.maxSize 1024 in
def refPlan : P.ModelMat m :=
  diagonal fun z => Instructions.colPhase P.κ d.i d.c a (P.B.reads P.pad d.i d.k z.1)

set_option synthInstance.maxSize 1024 in
lemma refPlan_eq :
    P.refPlan m d a =
      P.parade m (blockDiagonal fun _ =>
        P.diagResponse P.home d.i d.k (P.coeff d a false) (P.aim d)) := by
  ext x y
  obtain ⟨⟨u,s⟩, rfl⟩ := (P.relabel m).surjective x
  obtain ⟨⟨v,t⟩, rfl⟩ := (P.relabel m).surjective y
  simp only [refPlan, diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, parade,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, blockDiagonal_apply, diagResponse,
    response_aim]
  simp only [and_comm (a := u = v), ite_and]
  rfl

variable {E}

set_option synthInstance.maxSize 1024 in
def refDecoder (hE : P.Sep E) : P.Decoder m :=
  P.decoder m (Coord.blockDiagonal fun _ => P.sonde hE P.home)

set_option synthInstance.maxSize 1024 in
lemma ref_decodes (hE : P.Sep E) (h : P.Hits d.i d.k (P.coeff d a false) (P.aim d)) :
    RankErr P.fee
      ((P.refDecoder m hE).change (P.refDecoder m hE)
        (play (P.cmd m E 1 d a (P.refMotion m E))))
      (P.refPlan m d a) := by
  rw [ref_exact, refDecoder, decode, refPlan_eq]
  apply RankErr.reindex
  rw [blockDiagonal_symm, WeylSystem.Z, Coord.blockDiagonal_change]
  exact RankErr.blockDiagonal fun _ => P.sense hE P.home _ _ _ _ h

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

end
end
end
