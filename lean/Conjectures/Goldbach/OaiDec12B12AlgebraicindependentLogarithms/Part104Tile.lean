import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part100Weyl
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part103Carry

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Lift.Tile
section

/-!
# Localization gauge for the Heisenberg layout

At a place in which drive gates are localized, use a moving gauge.
If the frame has a tile coordinate `a` relative to center `b`, the
drive ideal acts on the polynomial register along a transition in
the same tile, by linear transport from a to a'. Thus one should
use a coordinate change depending on a. Also gauge away translations
and shears, using the lower finite registers to track them.

More precisely, express these registers in coordinates attached to b.
Take integer representatives `x` in the X register. In the Y register
split the coordinates into high and low parts (`hi`, `lo`), with low
an integer vector. Away from carries these data track X- and Y-moves
exactly. Our gauge, applied before the a-gauge, is
`YB(lo) XB(x,hi)` — with this order Y commands decode trivially,
and X commands have a residual *central* action.

The lemmas include an arbitrary further change of basis on the
register, to analyze that remaining central action.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Layout
alias mulInvRev := mul_inv_rev
open Matrix MatrixApprox Fintype

set_option synthInstance.maxSize 1024 in
structure Chart (L : Layout) (H : Type) where
  tile : H → GL L.V ℤ
  F : H → GL L.V L.Zn
  q : L.V → ℕ
  positive : ∀ i, 0 < q i
  upper : ∀ i, q i ≤ L.n

namespace Chart
variable {L : Layout} {H : Type} (C : L.Chart H) (S : L.WeylSystem)

set_option synthInstance.maxSize 1024 in
def center (h : H) :=
  GeneralLinearGroup.map (Int.castRingHom L.Zn) (C.tile h)⁻¹ * C.F h

set_option synthInstance.maxSize 1024 in
lemma center_val (h) :
    (C.center h).val = (Matrix.map (C.tile h)⁻¹.val (Int.castRingHom L.Zn)) * (C.F h).val := rfl

set_option synthInstance.maxSize 1024 in
lemma center_inv_val (h) :
    (C.center h)⁻¹.val = (C.F h)⁻¹.val * (Matrix.map (C.tile h).val (Int.castRingHom L.Zn)) := by
  rw [center, mulInvRev, map_inv, inv_inv]
  rfl

variable (s : L.Shell H)

set_option synthInstance.maxSize 1024 in
/-- Local Y coordinates. -/
def yLoc : L.YDir L.Zn := (C.center s.2).val * s.1.2

set_option synthInstance.maxSize 1024 in
/-- Integer low digit of local Y. -/
def lo : L.YDir ℤ :=
  .of fun i j => Carry.low (C.q i) (C.yLoc s i j)

set_option synthInstance.maxSize 1024 in
/-- Y after removing low digit. -/
def hi : L.YDir L.Zn := C.yLoc s - (Matrix.map (C.lo s) (Int.castRingHom L.Zn))

set_option synthInstance.maxSize 1024 in
/-- Local X coordinates. -/
def xLoc : L.XDir L.Zn := S.turn⁻¹.val * s.1.1 * (C.center s.2)⁻¹.val

set_option synthInstance.maxSize 1024 in
/-- Integer lift of local X. -/
def repX : L.XDir ℤ := (C.xLoc S s).map fun z => (z.val : ℤ)

set_option synthInstance.maxSize 1024 in
lemma lo_lt (i j) : (C.lo s i j).natAbs < C.q i := by
  have := Carry.low_lt (C.positive i) (C.yLoc s i j)
  have := Carry.low_nonneg (C.positive i) (C.yLoc s i j)
  rw [lo, of_apply]
  omega

set_option synthInstance.maxSize 1024 in
lemma hi_add_lo :
    C.hi s + (Matrix.map (C.lo s) (Int.castRingHom L.Zn)) = C.yLoc s := sub_add_cancel ..

set_option synthInstance.maxSize 1024 in
/-- First gauge at a shell state (actual register basis from local basis). -/
def here : Coord L.Reg L.Reg ℂ :=
  .ofRightInv
    (S.HB (C.tile s.2) * (S.YB (C.lo s) * S.XB (C.repX S s) (C.hi s)))
    (S.XB (-C.repX S s) (C.hi s) * (S.YB (-C.lo s) * S.HB (C.tile s.2)⁻¹)) (by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (S.XB _ _), WeylSystem.XB_mul, add_neg_cancel, WeylSystem.XB_zero, Matrix.one_mul,
        ← Matrix.mul_assoc (S.YB _), WeylSystem.YB_mul, add_neg_cancel, WeylSystem.YB_zero,
        Matrix.one_mul, WeylSystem.HB_mul, mul_inv_cancel, WeylSystem.HB_one])

set_option synthInstance.maxSize 1024 in
lemma here_mat :
    (C.here S s).mat =
      S.HB (C.tile s.2) * (S.YB (C.lo s) * S.XB (C.repX S s) (C.hi s)) := rfl

set_option synthInstance.maxSize 1024 in
lemma here_inv :
    (C.here S s).inv =
      S.XB (-C.repX S s) (C.hi s) * (S.YB (-C.lo s) * S.HB (C.tile s.2)⁻¹) := rfl

set_option synthInstance.maxSize 1024 in
/-- Linear transition attached to a tile edge. -/
def edge (j i : H) := C.tile j * (C.tile i)⁻¹

set_option synthInstance.maxSize 1024 in
private lemma undo {t : L.Shell H} {a b}
    (e : a * (C.here S s).mat = (C.here S t).mat * b) :
    (C.here S t).symm.change (C.here S s).symm a = b := by
  symm
  rw [← Coord.change_eq_iff, Coord.change_eq_iff_comm]
  exact e.symm

set_option synthInstance.maxSize 1024 in
lemma here_edge (t : L.Shell H) (hs : t.1 = s.1) (hc : C.center t.2 = C.center s.2) :
    (C.here S t).symm.change (C.here S s).symm (S.HB (C.edge t.2 s.2)) = 1 := by
  apply undo
  rw [here_mat, here_mat, ← Matrix.mul_assoc, WeylSystem.HB_mul, edge,
    inv_mul_cancel_right, Matrix.mul_one]
  simp only [hi, lo, yLoc, repX, xLoc, hs, hc]

variable (y : L.YDir ℤ)

set_option synthInstance.maxSize 1024 in
/-- Local increment of a Y-move. -/
def yStep (h : H) := (C.tile h)⁻¹.val * y

set_option synthInstance.maxSize 1024 in
lemma yLoc_permY :
    C.yLoc (L.permY C.F y s) = C.yLoc s + (Matrix.map (C.yStep y s.2) (Int.castRingHom L.Zn)) := by
  simp [yLoc, permY, dy, yStep, center_val, Matrix.mul_add, Matrix.map_mul,
    Matrix.mul_assoc, -Int.coe_castRingHom]

set_option synthInstance.maxSize 1024 in
abbrev GoodY (y : L.YDir ℤ) (s : L.Shell H) :=
  C.lo (L.permY C.F y s) = C.lo s + C.yStep y s.2

set_option synthInstance.maxSize 1024 in
lemma badY_count [Fintype H] {r : ℝ}
    (hr : ∀ h i j, 3 * |(C.yStep y h i j : ℝ)| ≤ r * C.q i) :
    (card {s // ¬ C.GoodY y s} : ℝ) ≤ card L.Axis * r * card (L.Shell H) := by
  refine Carry.many (L.permY C.F y) (fun s => (C.yLoc s).vec) (fun s => (C.yStep y s.2).vec)
    ?_ (fun _ => rfl) (fun i => C.q i.2) (fun _ => C.positive _) (fun _ => C.upper _)
    (fun _ _ => hr ..) ?_
  · intro s i
    rw [yLoc_permY]
    rfl
  · intro s hs
    exact Matrix.ext fun i j => hs (j,i)

set_option synthInstance.maxSize 1024 in
lemma here_Y (hs : C.GoodY y s) :
    (C.here S (L.permY C.F y s)).symm.change (C.here S s).symm (S.YB y) = 1 := by
  have hhi : C.hi (L.permY C.F y s) = C.hi s := by
    rw [hi, yLoc_permY, hs, Matrix.map_add, add_sub_add_right_eq_sub, hi]
    exact map_add _
  have e : S.YB y * S.HB (C.tile s.2) = S.HB (C.tile s.2) * S.YB (C.yStep y s.2) := by
    rw [WeylSystem.HB_YB, yStep, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  apply undo
  rw [here_mat, here_mat, hhi, hs, Matrix.mul_one, ← Matrix.mul_assoc, e, Matrix.mul_assoc,
    ← Matrix.mul_assoc (S.YB _), WeylSystem.YB_mul, add_comm]
  rfl

variable (x : L.XDir ℤ)

set_option synthInstance.maxSize 1024 in
/-- Local increment of an X-move. -/
def xStep (h : H) := x * (C.tile h).val

set_option synthInstance.maxSize 1024 in
lemma xLoc_permX :
    C.xLoc S (S.permX C.F x s) = C.xLoc S s + (Matrix.map (C.xStep x s.2) (Int.castRingHom L.Zn)) := by
  simp only [xLoc, center_inv_val]
  simp [WeylSystem.permX, WeylSystem.dx, xStep, Matrix.mul_add, Matrix.add_mul,
    Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

set_option synthInstance.maxSize 1024 in
abbrev GoodX (x : L.XDir ℤ) (s : L.Shell H) :=
  C.repX S (S.permX C.F x s) = C.repX S s + C.xStep x s.2

set_option synthInstance.maxSize 1024 in
lemma badX_count [Fintype H] {r : ℝ}
    (hr : ∀ h i j, 3 * |(C.xStep x h i j : ℝ)| ≤ r * L.n) :
    (card {s // ¬ C.GoodX S x s} : ℝ) ≤ card (L.V × L.Lens) * r * card (L.Shell H) := by
  refine Carry.many_full (S.permX C.F x) (fun s => (C.xLoc S s).vec)
    (fun s => (C.xStep x s.2).vec) ?_ (fun _ => rfl) (fun _ _ => hr ..) ?_
  · intro s i
    rw [xLoc_permX]
    rfl
  · intro s hs
    exact Matrix.ext fun i j => hs (j,i)

set_option synthInstance.maxSize 1024 in
/-- Central residual. -/
def kick (x : L.XDir ℤ) (s : L.Shell H) := C.xStep x s.2 * C.lo s

set_option synthInstance.maxSize 1024 in
lemma here_X (hs : C.GoodX S x s) :
    (C.here S (S.permX C.F x s)).symm.change (C.here S s).symm
      (S.XB x ((C.F s.2).val * s.1.2)) = S.ZB (C.kick x s) := by
  have e : (C.F s.2).val * s.1.2 =
      (Matrix.map (C.tile s.2).val (Int.castRingHom L.Zn)) * (C.hi s + (Matrix.map (C.lo s) (Int.castRingHom L.Zn))) := by
    rw [hi_add_lo, yLoc, center_val, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.map_mul, Units.mul_inv]
    simp
  apply undo
  rw [here_mat, here_mat, hs, e, ← Matrix.mul_assoc, WeylSystem.XB_HB, Matrix.mul_assoc,
    ← Matrix.mul_assoc (S.XB _ _), WeylSystem.XB_YB]
  simp only [Matrix.mul_assoc]
  rw [WeylSystem.ZB_XB, ← Matrix.mul_assoc (S.XB _ _), WeylSystem.XB_mul, add_comm]
  rw [← Matrix.mul_assoc x]
  rfl

variable [Fintype H] [DecidableEq H]
variable {M : Type} [Fintype M] [DecidableEq M] (g : Coord L.Reg M ℂ)

set_option synthInstance.maxSize 1024 in
/-- Combined gauge. -/
def basis : Coord (L.State H) (M × L.Shell H) ℂ :=
  Coord.blockDiagonal fun t => (C.here S t).comp g

set_option synthInstance.maxSize 1024 in
lemma decode_Y {r : ℝ} (hr : ∀ h i j, 3 * |(C.yStep y h i j : ℝ)| ≤ r * C.q i) :
    RankErr (card L.Axis * r)
      ((C.basis S g).symm.change (C.basis S g).symm (S.Y C.F y))
      (route (L.permY C.F y) (fun _ => 1)) := by
  rw [basis, blockDiagonal_symm, WeylSystem.Y_eq, blockDiagonal_change_route, ← add_zero (_ * r)]
  refine route_good _ _ (C.badY_count y hr) le_rfl (fun t ht => ?_)
  rw [Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change,
    C.here_Y S t y ht, Coord.change_one]
  exact RankErr.refl _

omit [DecidableEq M] in
set_option synthInstance.maxSize 1024 in
lemma decode_X {r e : ℝ} (hr : ∀ h i j, 3 * |(C.xStep x h i j : ℝ)| ≤ r * L.n)
    (he : 0 ≤ e) {w : L.Shell H → Matrix M M ℂ}
    (hw : ∀ s, RankErr e (g.symm.change g.symm (S.ZB (C.kick x s))) (w s)) :
    RankErr (card (L.V × L.Lens) * r + e)
      ((C.basis S g).symm.change (C.basis S g).symm (S.X C.F x))
      (route (S.permX C.F x) w) := by
  rw [basis, blockDiagonal_symm, WeylSystem.X_eq, blockDiagonal_change_route]
  refine route_good _ _ (C.badX_count S x hr) he (fun t ht => ?_)
  rw [Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change, C.here_X S t x ht]
  exact hw t

set_option synthInstance.maxSize 1024 in
lemma decode_wire (c : Matrix H H ℂ)
    (hc : ∀ j i, c j i ≠ 0 → C.center j = C.center i) :
    (C.basis S g).symm.change (C.basis S g).symm (S.wire c C.edge) =
      (.of fun (b,t) (a,s) => if t.1 = s.1 ∧ b = a then c t.2 s.2 else 0) := by
  refine block_ext fun t s => ?_
  rw [basis, blockDiagonal_symm, blockAt_blockDiagonal_change, WeylSystem.blockAt_wire]
  by_cases he : t.1 = s.1
  · rw [ite_eq_left he]
    by_cases h : c t.2 s.2 = 0
    · rw [h, zero_smul, Coord.change_zero]
      ext
      simp [h]
    · rw [Coord.change_smul, Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change,
        C.here_edge S s t he (hc _ _ h), Coord.change_one]
      ext
      simp [he, Matrix.one_apply]
  · rw [ite_eq_right he, Coord.change_zero]
    ext
    simp [he]

end Chart
end OAI.NumberTheory.Transcendence.Exponential.Lift.Layout

end
end
end
