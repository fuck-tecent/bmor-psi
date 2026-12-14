import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part111Drive

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Lift.Raw
section

/-!
# Arithmetic commands and positional scaling

The input to the arithmetic construction, besides the drive, is a
tap vector `u : T → qbar`. In X we use the row components of `u`
to shear. The exponent positional gauge then supplies the desired
exponential factor; any mismatch with the target link must be
accounted for by the accuracy estimates later.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
alias inverseMul := mul_inv_rev
open Matrix
open scoped Kronecker

variable (P : Config)

section Flat

variable (d : P.Addr)

set_option synthInstance.maxSize 1024 in
/-- Scalar grading parameter. -/
def signal := Complex.exp P.s.β ^ P.pos d

set_option synthInstance.maxSize 1024 in
def grad (m : ℕ) : Coord (P.State m) (P.State m) ℂ :=
  Instructions.flat P.s.β P.wt (P.pos d)

set_option synthInstance.maxSize 1024 in
def level : Matrix P.L.Reg P.L.Reg ℂ := P.L.book.scale (P.signal d) ⊗ₖ 1

variable {m : ℕ}

set_option synthInstance.maxSize 1024 in
lemma grad_mat :
    (P.grad d m).mat = blockDiagonal fun _ => P.level d := by
  ext ⟨⟨u,t⟩,s⟩ ⟨⟨v,t'⟩,s'⟩
  simp only [grad, Instructions.flat, level, Book.scale_eq, signal, diagonal_apply, wt,
    blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : s = s'
  · by_cases he : t = t' <;> simp [h, he]
  · simp [h]

set_option synthInstance.maxSize 1024 in
lemma level_hBlock (A) :
    P.level d * P.L.hBlock A = P.L.hBlock A * P.level d := by
  rw [level, hBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_H]

set_option synthInstance.maxSize 1024 in
lemma level_yBlock (v) :
    P.level d * P.L.yBlock v = P.L.yBlock v * P.level d := by
  rw [level, yBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_Y]

set_option synthInstance.maxSize 1024 in
lemma level_xBlock (p z r) :
    P.level d * P.L.xBlock p z r = P.L.xBlock p z (P.signal d • r) * P.level d := by
  rw [level, xBlock, xBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_X,
    kronecker_smul, Matrix.one_mul, Matrix.mul_one]

set_option synthInstance.maxSize 1024 in
lemma grad_wire (S : P.L.WeylSystem) (c a) :
    (P.grad d m).change (P.grad d m) (S.wire c a) = S.wire c a := by
  rw [Coord.change_eq_iff_comm, grad_mat]
  refine block_ext fun t s => ?_
  rw [blockAt_mul_blockDiagonal, blockAt_blockDiagonal_mul, WeylSystem.blockAt_wire]
  split_ifs
  · rw [Matrix.mul_smul, Matrix.smul_mul, WeylSystem.HB, level_hBlock]
  · rw [Matrix.zero_mul, Matrix.mul_zero]

set_option synthInstance.maxSize 1024 in
lemma grad_Y (S : P.L.WeylSystem) (F y) :
    (P.grad d m).change (P.grad d m) (S.Y F y) = S.Y F y := by
  rw [Coord.change_eq_iff_comm, grad_mat, WeylSystem.Y_eq, route_mul_blockDiagonal,
    blockDiagonal_mul_route, WeylSystem.YB, level_yBlock]

set_option synthInstance.maxSize 1024 in
lemma grad_X (p dx r) :
    (P.grad d m).change (P.grad d m) (P.L.rawX p dx r) =
      P.L.rawX p dx (P.signal d • r) := by
  rw [Coord.change_eq_iff_comm, grad_mat, rawX, rawX, route_mul_blockDiagonal,
    blockDiagonal_mul_route]
  simp_rw [level_xBlock]

end Flat

section Readout
variable {R S : Type*} [CommRing R] [CommRing S]

set_option synthInstance.maxSize 1024 in
def readX (u : P.T → R) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear R :=
  P.L.sense u * (Matrix.map (P.dirX d a b) (Int.castRingHom R))

set_option synthInstance.maxSize 1024 in
lemma map_readX (u d a b) (φ : R →+* S) :
    (P.readX u d a b).map φ = P.readX (φ ∘ u) d a b := by
  have es : (P.L.sense u).map φ = P.L.sense (φ ∘ u) := by
    ext; simp [Layout.sense, apply_ite φ]
  have ex : ((Matrix.map (P.dirX d a b) (Int.castRingHom R))).map φ = (Matrix.map (P.dirX d a b) (Int.castRingHom S)) := by ext; simp
  rw [readX, Matrix.map_mul, es, ex, readX]

set_option synthInstance.maxSize 1024 in
/-- Target in shear coordinates. -/
def target (E : P.B.W → ℂ) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear ℂ :=
  P.readX (P.link E) d a b * P.C⁻¹.val

end Readout

variable (m : ℕ)

set_option synthInstance.maxSize 1024 in
def incrX (d : P.Addr) (a : d.Arg) (b : Bool) (j : P.Spine m) :=
  (Matrix.map (P.dirX d a b) (Int.castRingHom P.Zn)) * (P.frame j.1).val

set_option synthInstance.maxSize 1024 in
def incrY (d : P.Addr) (b : Bool) (j : P.Spine m) :=
  P.L.dy (P.frame j.1) (P.dirY d b)

set_option synthInstance.maxSize 1024 in
def mechY (d : P.Addr) (b : Bool) : P.GateMat m qbar :=
  P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom qbar)))

variable (u : P.T → qbar)

set_option synthInstance.maxSize 1024 in
def mechX (d : P.Addr) (a : d.Arg) (b : Bool) : P.GateMat m qbar :=
  P.L.rawX P.padQ (P.incrX m d a b) (P.readX u d a b)

set_option synthInstance.maxSize 1024 in
def letter {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) : Letter → P.GateMat m qbar
  | .X b => P.mechX m u d a b
  | .Y b => P.mechY m d b
  | .H b => P.mech g b

set_option synthInstance.maxSize 1024 in
/-- Arithmetic column gate. -/
def raw {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) :=
  play (P.letter u g d a)

variable (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)

set_option synthInstance.maxSize 1024 in
lemma exact_X :
    (P.sys E σ).X (P.F m σ) (P.dirX d a b) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.target E d a b) := by
  rw [WeylSystem.X]
  simp_rw [dirX, sys_dx]
  rfl

set_option synthInstance.maxSize 1024 in
lemma exact_Y :
    (P.sys E σ).Y (P.F m σ) (P.dirY d b) =
      P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ))) := by
  have h (j : P.Spine m) : P.L.dy (P.F m σ j) (P.dirY d b) = P.incrY m d b j := by
    rw [F_eq, incrY, dy, dy, inverseMul, Units.val_mul, Matrix.mul_assoc]
    rw [← map_inv, gale, MonoidHom.comp_apply, MonoidHom.comp_apply, linear_dirY]
  rw [WeylSystem.Y, WeylSystem.liftY, sys]
  dsimp only
  rw [C, linear_dirY]
  simp_rw [h]

set_option synthInstance.maxSize 1024 in
lemma map_mechY :
    (P.mechY m d b).map (P.emb σ) = (P.sys E σ).Y (P.F m σ) (P.dirY d b) := by
  have h : ((Matrix.map (P.dirY d b) (Int.castRingHom qbar))).map (P.emb σ) = (Matrix.map (P.dirY d b) (Int.castRingHom ℂ)) := by ext; simp
  rw [exact_Y, mechY, map_rawY, h]

set_option synthInstance.maxSize 1024 in
abbrev taps := P.emb 1 ∘ u

set_option synthInstance.maxSize 1024 in
lemma map_mechX (h : P.emb σ ∘ u = P.taps u) :
    (P.mechX m u d a b).map (P.emb σ) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.readX (P.taps u) d a b) := by
  rw [mechX, map_rawX, map_readX, h]
  rw [funext (P.map_padQ σ)]

set_option synthInstance.maxSize 1024 in
lemma play_map {m} (g : P.Instrument m) :
    (P.raw u g d a).map (P.emb σ) =
      play (fun l => (P.letter u g d a l).map (P.emb σ)) := by
  rw [raw, play_eq, play_eq]
  simp only [Matrix.map_mul]

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

end
end
end
