import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part026Spec
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part102Grid
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part104Tile

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Lift.Config
section

/-!
# Fixed data of the lift

Carrier coordinates for the layout are all monomials up to the
seed degree, transported by symmetric powers of affine-linear
transformations. In particular we have an excitation: the shift
by the seed x, taking the zero-evaluation vector to an active vector.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Probe Drive PolyAction Layout
open Matrix

set_option synthInstance.maxSize 1024 in
structure Config where
  B : Board
  valid : B.Valid
  large : Real.exp 1000 ≤ B.b
  s : Seed B
  κ : (ZMod B.n)ˣ
  activates : s.Activates κ
  pad : B.Pad
  refPad : B.Reference pad
  saves : s.Saves pad
  A : ℕ
  Aeq : A = B.b ^ 5000
  A2 : 2 ≤ A
  cost : ℕ
  cost_le : cost ≤ B.b
  deck : Deck s.F s.ι B.n
  works : deck.Works s.V False 1 cost A
  /-- Power register degree bound. -/
  degree : ℕ
  degree_eq : degree = B.n ^ Fintype.card B.W * B.b ^ 50000

namespace Config

variable (P : Config)

set_option synthInstance.maxSize 1024 in
lemma Apos : 0 < P.A := Nat.zero_lt_of_lt P.A2

set_option synthInstance.maxSize 1024 in
def pages : ℕ := P.B.n ^ Fintype.card P.B.W

set_option synthInstance.maxSize 1024 in
instance : NeZero P.pages := ⟨pow_ne_zero _ (NeZero.ne _)⟩

set_option synthInstance.maxSize 1024 in
abbrev V := Mon P.s.ι P.s.d
set_option synthInstance.maxSize 1024 in
abbrev Key := (i : P.B.Island) × P.B.Slot × P.B.I i
set_option synthInstance.maxSize 1024 in
abbrev T := P.Key × P.V
set_option synthInstance.maxSize 1024 in
abbrev Pad := P.B.M → ZMod P.B.n

set_option synthInstance.maxSize 1024 in
abbrev L : Layout where
  n := P.B.n
  V := P.V
  T := P.T
  Row := P.B.Row
  Col := P.B.Col
  Pad := P.Pad
  d := P.degree
  m := P.pages

set_option synthInstance.maxSize 1024 in
abbrev Zn := ZMod P.B.n
set_option synthInstance.maxSize 1024 in
abbrev H := P.deck.H
set_option synthInstance.maxSize 1024 in
abbrev Spine (m : ℕ) := P.H × Fin m
set_option synthInstance.maxSize 1024 in
abbrev Aux := P.L.book.Lower × P.L.XY
set_option synthInstance.maxSize 1024 in
abbrev State (m : ℕ) := P.L.State (P.Spine m)
set_option synthInstance.maxSize 1024 in
abbrev Shell (m : ℕ) := P.L.Shell (P.Spine m)
set_option synthInstance.maxSize 1024 in
abbrev Model := P.L.Model P.B.Label
set_option synthInstance.maxSize 1024 in
abbrev Labels (m : ℕ) := P.B.Sig × P.Aux × P.Spine m

set_option synthInstance.maxSize 1024 in
def relabel (m : ℕ) : P.Model × P.Shell m ≃ P.Labels m where
  toFun := fun ((j,s),(xy,h)) => (s ∘ Prod.swap,(j,xy),h)
  invFun := fun (s,(j,xy),h) => ((j,s ∘ Prod.swap),(xy,h))
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 1024 in
/-- The exponent weight of a state. -/
def wt {m} (t : P.State m) := P.L.book.weight t.1.1

set_option synthInstance.maxSize 1024 in
def wtMax := Fintype.card P.L.Cell * P.pages

set_option synthInstance.maxSize 1024 in
lemma wt_le {m} (t : P.State m) : P.wt t ≤ P.wtMax := by
  rw [wt, Book.weight]
  split_ifs
  · exact P.L.book.wt_le _
  · exact Nat.zero_le _

set_option synthInstance.maxSize 1024 in
def dust := ((P.B.b : ℝ) ^ 30000)⁻¹
set_option synthInstance.maxSize 1024 in
def rate := (P.A : ℝ)⁻¹

set_option synthInstance.maxSize 1024 in
lemma dust_pos : 0 < P.dust := by
  have := NeZero.pos P.B.b
  unfold dust; positivity

set_option synthInstance.maxSize 1024 in
lemma rate_pos : 0 < P.rate := by
  have := P.Apos
  unfold rate; positivity

set_option synthInstance.maxSize 1024 in
/-- Truncation for the low part of Y. -/
def window := min P.B.n ⌈Real.exp ((P.B.b : ℝ) ^ 20)⌉₊

section Carrier

set_option synthInstance.maxSize 1024 in
abbrev Gal := GK P.s.F

set_option synthInstance.maxSize 1024 in
def C : GL P.V ℂ :=
  AGL.sym P.s.d (AGL.linear P.s.V.P)

set_option synthInstance.maxSize 1024 in
lemma C_val : P.C.val = affMat P.s.d P.s.V.P.val 0 := rfl

set_option synthInstance.maxSize 1024 in
def gale : P.Gal →* GL P.V P.Zn :=
  (AGL.sym P.s.d).comp (AGL.linear.comp (P.s.V.galMod P.B.n))

set_option synthInstance.maxSize 1024 in
lemma gale_inv_val (σ : P.Gal) :
    (P.gale σ)⁻¹.val = affMat P.s.d (P.s.V.galMod P.B.n σ)⁻¹.val 0 := by
  unfold gale
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_inv]
  rfl

set_option synthInstance.maxSize 1024 in
def e : P.V → ℤ := evalVec P.s.d 0
set_option synthInstance.maxSize 1024 in
def w : P.V → ℤ := evalVec P.s.d P.s.x

set_option synthInstance.maxSize 1024 in
lemma w_mod :
    (Int.castRingHom P.Zn) ∘ P.w = evalVec P.s.d (fun i => (P.s.x i : P.Zn)) :=
  funext fun _ => map_evalVec (Int.castRingHom P.Zn) _ _

set_option synthInstance.maxSize 1024 in
lemma linear_e {R : Type*} [CommRing R] (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val *ᵥ (Int.castRingHom R ∘ P.e) = Int.castRingHom R ∘ P.e := by
  have h : (Int.castRingHom R ∘ P.e) = evalVec P.s.d 0 := by
    ext j
    rw [Function.comp_apply, e, map_evalVec]
    simp; rfl
  rw [h, AGL.sym_mulVec_evalVec]
  simp [AGL.act]

set_option synthInstance.maxSize 1024 in
/-- Sign choice; false is forward. -/
def signed {α : Type*} [Neg α] (b : Bool) (x : α) :=
  if b then -x else x

set_option synthInstance.maxSize 1024 in
@[simp] lemma signed_false {α : Type*} [Neg α] (x : α) : signed false x = x := rfl
set_option synthInstance.maxSize 1024 in
@[simp] lemma signed_true {α : Type*} [Neg α] (x : α) : signed true x = -x := rfl

set_option synthInstance.maxSize 1024 in
def pulse (b : Bool) : Cube P.s.ι P.A :=
  ⟨signed b P.s.x, fun i => by
    have ha : P.B.b ≤ P.A :=
      (show ∀ x k : ℕ, k ≠ 0 → P.A = x ^ k → x ≤ P.A from
        fun x k hk h => (Nat.le_self_pow hk x).trans h.ge) _ 5000 (by decide) P.Aeq
    cases b <;> simpa using (P.s.x_le i).trans ha⟩

set_option synthInstance.maxSize 1024 in
def move (b : Bool) : GL P.V ℤ :=
  AGL.sym P.s.d (AGL.shift (P.pulse b).1)

set_option synthInstance.maxSize 1024 in
lemma move_true : P.move true = (P.move false)⁻¹ := by
  simp [move, pulse, AGL.shift_neg]

set_option synthInstance.maxSize 1024 in
lemma move_e : (P.move false).val *ᵥ P.e = P.w := by
  simp [move, pulse, e, AGL.sym_mulVec_evalVec, AGL.act, w]

set_option synthInstance.maxSize 1024 in
def jump (m : ℕ) (b : Bool) : Equiv.Perm (P.Spine m) :=
  Equiv.prodCongr (P.deck.move (P.pulse b).1) (.refl _)

set_option synthInstance.maxSize 1024 in
lemma jump_true (m : ℕ) : P.jump m true = (P.jump m false)⁻¹ := by
  have hz : P.deck.move 0 = 1 :=
    mul_left_cancel (by rw [← P.works.move_add 0 0, add_zero, mul_one])
  have hn : P.deck.move (-P.s.x) = (P.deck.move P.s.x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← P.works.move_add, neg_add_cancel, hz])
  simp only [jump, pulse, signed_true, signed_false, hn]
  rfl

set_option synthInstance.maxSize 1024 in
def frame (h : P.H) := AGL.sym P.s.d (P.deck.frame h)
set_option synthInstance.maxSize 1024 in
def tile (h : P.H) := AGL.sym P.s.d (P.deck.tile P.A h)

set_option synthInstance.maxSize 1024 in
lemma frame_gal (σ : P.Gal) (h : P.H) :
    P.frame (P.deck.gal σ h) = P.gale σ * P.frame h := by
  rw [frame, P.works.frame_gal, map_mul]
  rfl

set_option synthInstance.maxSize 1024 in
lemma frame_move (b : Bool) (h : P.H) :
    P.frame (P.deck.move (P.pulse b).1 h) =
      GeneralLinearGroup.map (Int.castRingHom P.Zn) (P.move b) * P.frame h := by
  rw [frame, P.works.frame_move, map_mul, move, AGL.map_sym, AGL.map_shift]
  rfl

set_option synthInstance.maxSize 1024 in
def baseChart : P.L.Chart P.H where
  tile := P.tile
  F := P.frame
  q := fun _ => P.window
  positive := fun _ => lt_min (NeZero.pos _) (by positivity)
  upper := fun _ => min_le_left ..

set_option synthInstance.maxSize 1024 in
def chart (m : ℕ) (σ : P.Gal) : P.L.Chart (P.Spine m) where
  tile j := P.tile (P.deck.gal σ j.1)
  F j := P.frame (P.deck.gal σ j.1)
  q := P.baseChart.q
  positive := P.baseChart.positive
  upper := P.baseChart.upper

set_option synthInstance.maxSize 1024 in
def F (m : ℕ) (σ : P.Gal) := (P.chart m σ).F

variable (σ : P.Gal) {m : ℕ} (j : P.Spine m)

set_option synthInstance.maxSize 1024 in
lemma F_eq :
    P.F m σ j = P.gale σ * P.frame j.1 := P.frame_gal ..

set_option synthInstance.maxSize 1024 in
lemma F_one :
    P.F m 1 j = P.frame j.1 := by simp [F_eq]

set_option synthInstance.maxSize 1024 in
lemma F_jump (b : Bool) :
    (P.F m 1 (P.jump m b j)).val = (Matrix.map (P.move b).val (Int.castRingHom P.Zn)) * (P.F m 1 j).val := by
  rw [F_one, F_one]
  change (P.frame (P.deck.move _ j.1)).val = _
  rw [frame_move]
  rfl

set_option synthInstance.maxSize 1024 in
lemma chart_center :
    (P.chart m σ).center j =
      AGL.sym P.s.d (P.deck.center P.A (P.deck.gal σ j.1)) := by
  simp only [chart, Chart.center, tile, frame, Deck.center, map_mul, map_inv, AGL.map_sym]

end Carrier
end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift

end
end
end
