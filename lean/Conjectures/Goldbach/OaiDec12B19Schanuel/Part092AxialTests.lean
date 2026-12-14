import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part021ThetaNorm
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part045CellGenerator
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part056Square
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part081Stabilization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

section
open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))
local instance : Alphabet (unitR : Type) := inferInstanceAs (Alphabet Unit)

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Model
section

/-!
# Transport to dyadic alphabets

Auxiliary construction used twice. Suppose we know how to model alphabets
and gates on them (all bijections allowed) in some ambient circuit world,
with explicit monoidal structure maps. Pull continuous wires back to get
wires on `Type` supported on alphabets. Distances are uniformly rescaled.

`Model` records the finite list of gate identities needed from the modeling.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DyadicLimit

open Circuit CAT

def shuttle {R : Type*} [GateSystem R] (A B : R) : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair A B))) B) (GateSystem.pair (((GateSystem.pair A B))) B)) :=
  (GateSystem.seq assocG (GateSystem.seq (GateSystem.par idG swapG) (invG assocG)))

structure Model (R : Type*) [GateSystem R] where
  c : ℝ
  pos : 0 < c
  obj : (X : Type) → [Alphabet X] → R
  map {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) : (GateSystem.Gate (obj X) (obj Y))
  zip (X Y : Type) [Alphabet X] [Alphabet Y] : (GateSystem.Gate (GateSystem.pair (obj X) (obj Y)) (obj (X × Y)))
  nil : (GateSystem.Gate unitR (obj Unit))
  map_id (X : Type) [Alphabet X] : map (Equiv.refl X) = idG
  map_symm {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) :
    map e.symm = invG (map e)
  map_trans {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z] (e : X ≃ Y) (f : Y ≃ Z) :
    map (e.trans f) = (GateSystem.seq (map e) (map f))
  map_par {X Y Z W : Type} [Alphabet X] [Alphabet Y] [Alphabet Z] [Alphabet W]
    (e : X ≃ Z) (f : Y ≃ W) :
    (GateSystem.seq (zip X Y) (map (e.prodCongr f))) = (GateSystem.seq (GateSystem.par (map e) (map f)) (zip Z W))
  map_swap (X Y : Type) [Alphabet X] [Alphabet Y] :
    (GateSystem.seq (zip X Y) (map (Equiv.prodComm X Y))) = (GateSystem.seq swapG (zip Y X))
  map_assoc (X Y Z : Type) [Alphabet X] [Alphabet Y] [Alphabet Z] :
    (GateSystem.seq (GateSystem.par (zip X Y) idG) (GateSystem.seq (zip (X × Y) Z) (map (Equiv.prodAssoc X Y Z)))) =
      (GateSystem.seq assocG (GateSystem.seq (GateSystem.par idG (zip Y Z)) (zip X (Y × Z))))
  map_left (X : Type) [Alphabet X] :
    (GateSystem.seq (GateSystem.par nil idG) (GateSystem.seq (zip Unit X) (map (Equiv.punitProd X)))) = leftG
  map_right (X : Type) [Alphabet X] :
    (GateSystem.seq (GateSystem.par idG nil) (GateSystem.seq (zip X Unit) (map (Equiv.prodPUnit X)))) = rightG
  map_shuttle (X Y : Type) [Alphabet X] [Alphabet Y] :
    (GateSystem.seq (GateSystem.par (zip X Y) idG) (GateSystem.seq (zip (X × Y) Y) (map (shuttle X Y)))) =
      (GateSystem.seq (shuttle (obj X) (obj Y)) (GateSystem.seq (GateSystem.par (zip X Y) idG) (zip (X × Y) Y)))

namespace Model

variable {R : Type*} [GateSystem R]

structure St (M : Model R) (E : R → Type*) (X : Type) where
  [ok : Alphabet X]
  val : E (M.obj X)

variable {M : Model R} {E : R → Type*} {X Y : Type}

theorem St.ext {a b : M.St E X} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

def valEquiv (M : Model R) (E : R → Type*) (X : Type) [Alphabet X] :
    M.St E X ≃ E (M.obj X) where
  toFun a := a.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

section
local instance [Wires E] : Wiring (M.St E) where
  run {_ Y} e a :=
    letI := a.ok
    letI : Alphabet Y := Alphabet.of_equiv e
    ⟨run (M.map e) a.val⟩
  pack a b :=
    letI := a.ok
    letI := b.ok
    ⟨run (M.zip ..) ((Wiring.pack a.val b.val))⟩
  vac := ⟨run M.nil vac⟩

variable [Wires E]

theorem val_run [Alphabet X] [Alphabet Y] (e : X ≃ Y) (a : M.St E X) :
    (run e a).val = run (M.map e) a.val := rfl

theorem val_pack [Alphabet X] [Alphabet Y] (a : M.St E X) (b : M.St E Y) :
    ((Wiring.pack a b)).val = run (M.zip X Y) ((Wiring.pack a.val b.val)) := rfl

instance : Wires (M.St E) where
  run_id {X} a := by
    let := a.ok
    apply St.ext
    rw [val_run, show (idG : (GateSystem.Gate X X)) = Equiv.refl X from rfl, map_id, run_id]
  run_inv {X Y} e a := by
    let := a.ok
    let : Alphabet Y := Alphabet.of_equiv e
    apply St.ext
    rw [val_run, val_run, show invG e = e.symm from rfl, map_symm, run_inv]
  run_inv' {X Y} e b := by
    let := b.ok
    let : Alphabet X := Alphabet.of_equiv e.symm
    apply St.ext
    rw [val_run, val_run, show invG e = e.symm from rfl, map_symm, run_inv']
  run_seq {X Y Z} e f a := by
    let := a.ok
    let : Alphabet Y := Alphabet.of_equiv e
    let : Alphabet Z := Alphabet.of_equiv f
    apply St.ext
    rw [val_run, val_run, val_run, show (GateSystem.seq e f) = e.trans f from rfl, map_trans, run_seq]
  run_par {X Y Z W} e f a b := by
    let := a.ok
    let := b.ok
    let : Alphabet Z := Alphabet.of_equiv e
    let : Alphabet W := Alphabet.of_equiv f
    apply St.ext
    rw [val_run, val_pack, val_pack, val_run, val_run, ← run_seq,
      show (GateSystem.par e f) = e.prodCongr f from rfl, map_par, run_seq, run_par]
  run_swap {X Y} a b := by
    let := a.ok
    let := b.ok
    apply St.ext
    rw [val_run, val_pack, val_pack, ← run_seq]
    rw [show (swapG : (GateSystem.Gate (GateSystem.pair X Y) _)) = Equiv.prodComm X Y from rfl, map_swap, run_seq, run_swap]
  run_assoc {X Y Z} a b c := by
    let := a.ok
    let := b.ok
    let := c.ok
    apply St.ext
    have := congrArg (fun g => run g ((Wiring.pack (((Wiring.pack a.val b.val))) c.val))) (M.map_assoc X Y Z)
    simp only [run_seq, run_par, run_id, run_assoc] at this
    exact this
  run_left {X} a := by
    let := a.ok
    apply St.ext
    have := congrArg (fun g => run g ((Wiring.pack vac a.val))) (M.map_left X)
    simp only [run_seq, run_par, run_id, run_left] at this
    exact this
  run_right {X} a := by
    let := a.ok
    apply St.ext
    have := congrArg (fun g => run g ((Wiring.pack a.val vac))) (M.map_right X)
    simp only [run_seq, run_par, run_id, run_right] at this
    exact this

end

variable [∀ A, MetricSpace (E A)]

instance : MetricSpace (M.St E X) where
  dist x y := M.c * dist x.val y.val
  dist_self _ := by rw [dist_self, mul_zero]
  dist_comm _ _ := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle x.val y.val z.val) M.pos.le
  eq_of_dist_eq_zero h := St.ext (dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left M.pos.ne'))

theorem dist_st (a b : M.St E X) : dist a b = M.c * dist a.val b.val := rfl

def uEquiv (M : Model R) (E : R → Type*) [∀ A, MetricSpace (E A)] (X : Type) [Alphabet X] :
    M.St E X ≃ᵤ E (M.obj X) where
  toEquiv := M.valEquiv E X
  uniformContinuous_toFun := by
    refine LipschitzWith.uniformContinuous (K := ⟨M.c⁻¹, inv_nonneg.mpr M.pos.le⟩)
      (LipschitzWith.of_dist_le_mul fun a b => ?_)
    change dist a.val b.val ≤ M.c⁻¹ * (M.c * dist a.val b.val)
    rw [inv_mul_cancel_left₀ M.pos.ne']
  uniformContinuous_invFun :=
    LipschitzWith.uniformContinuous (K := ⟨M.c, M.pos.le⟩)
      (LipschitzWith.of_dist_le_mul fun _ _ => le_rfl)

instance [∀ A, CompleteSpace (E A)] : CompleteSpace (M.St E X) := by
  cases isEmpty_or_nonempty (M.St E X)
  · infer_instance
  · let := (Classical.ofNonempty (α := M.St E X)).ok
    exact (M.uEquiv E X).completeSpace_iff.mpr inferInstance

instance [∀ A, Space (E A)] : Space (M.St E X) where
  segment a b t := by
    let := a.ok
    refine ⟨⟨chord a.val b.val t⟩, fun z => ?_⟩
    simp only [dist_st]
    linear_combination M.c ^ 2 * cn a.val b.val t z.val

instance [Wires E] [IsometricGates E] : IsometricGates (M.St E) where
  dist_run {_ Y} e a b := by
    let := a.ok
    let : Alphabet Y := Alphabet.of_equiv e
    rw [dist_st, dist_st, val_run, val_run, dist_run]
  dist_pack_right a b c := by
    let := a.ok
    let := c.ok
    rw [dist_st, dist_st, val_pack, val_pack, dist_run, dist_pack_right]

instance [Wires E] [IsometricGates E] [Nice E] : Nice (M.St E) where
  sq_pack a b c d := by
    let := a.ok
    let := c.ok
    rw [dist_st, dist_st, dist_st, val_pack, val_pack, dist_run, mul_pow, sq_pack]
    ring

instance [Wires E] [IsometricGates E] [Coherent R] [Saturated E] : Saturated (M.St E) where
  split {X Y} x y := by
    let := x.ok
    let := y.ok
    let : Alphabet X := Alphabet.of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_right ..)
    let u := run (invG (M.zip X Y)) x.val
    have hx : x.val = run (M.zip X Y) u := (run_inv' _ _).symm
    obtain ⟨z, hz⟩ := Saturated.split u y.val
    refine ⟨⟨z⟩, ?_⟩
    change _ ≤ dist _ (run (shuttle X Y) _)
    let C := (GateSystem.seq (GateSystem.par (M.zip X Y) idG) (M.zip (X × Y) Y))
    have hC : ((Wiring.pack x y)).val = run C ((Wiring.pack u y.val)) := by
      unfold C
      rw [val_pack, run_seq, run_par, run_id, ← hx]
      rfl
    have hg : (GateSystem.seq C (M.map (shuttle X Y))) = (GateSystem.seq (shuttle _ _) C) := by
      -- associativity at action level is enough; here we use coherent gates
      unfold C
      rw [Circuit.seq_assoc, map_shuttle]
    rw [dist_st, dist_st, val_pack, hx, dist_run, val_run, hC, ← run_seq, hg,
      run_seq _ C, dist_run]
    exact mul_le_mul_of_nonneg_left hz M.pos.le

def toLoop [Alphabet X] (u : C(Circle, M.St E X)) : C(Circle, E (M.obj X)) :=
  ⟨fun z => (u z).val, (M.uEquiv E X).continuous.comp u.continuous⟩

variable [∀ A, WSpace (E A)]
open MeasureTheory

def center (u : C(Circle, M.St E X)) : M.St E X :=
  letI := (u 1).ok
  ⟨wCenter (toLoop u)⟩

instance : WSpace (M.St E X) where
  wCenter := center
  wCenter_const x := by
    let := x.ok
    exact St.ext (wCenter_const x.val)
  dist_wCenter_le u v := by
    let := (u 1).ok
    simp only [dist_st, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (dist_wCenter_le (toLoop u) (toLoop v)) M.pos.le

theorem val_wCenter [Alphabet X] (u : C(Circle, M.St E X)) :
    (wCenter u).val = wCenter (toLoop u) := rfl

theorem wMap_val [Alphabet X] : WMap (M.valEquiv E X) where
  continuous := (M.uEquiv E X).continuous
  map u v h := by
    have hv : toLoop u = v := ContinuousMap.ext h
    rw [← hv]
    rfl

instance [∀ A, DiskSpace (E A)] : DiskSpace (M.St E X) where
  extend u := by
    let := (u 1).ok
    let : DiskSpace (M.St E X) := wMap_val.disk (M.valEquiv E X).injective
    exact DiskSpace.extend u

instance [Wires E] [IsometricGates E] [PreservesInterpolation E] : PreservesInterpolation (M.St E) where
  wMap_run {_ Y} e := by
    refine ⟨continuous_run _, fun u v h => ?_⟩
    let := (u 1).ok
    let : Alphabet Y := Alphabet.of_equiv e
    apply St.ext
    rw [val_run, val_wCenter, val_wCenter]
    exact (PreservesInterpolation.wMap_run (M.map e)).map _ _ (fun z => by
      change _ = (v z).val
      rw [← h, val_run]
      rfl)
  wMap_pack {X Y} := by
    refine ⟨continuous_pack, fun u v w h => ?_⟩
    let := (u 1).ok
    let := (v 1).ok
    let q : C(Circle, E ((GateSystem.pair (M.obj X) (M.obj Y)))) := ⟨_, continuous_pack.comp
      ((toLoop u).continuous.prodMk (toLoop v).continuous)⟩
    apply St.ext
    rw [val_pack, val_wCenter, val_wCenter, val_wCenter, PreservesInterpolation.wMap_pack.map _ _ q (fun _ => rfl)]
    exact (PreservesInterpolation.wMap_run (M.zip X Y)).map _ _ (fun z => by
      change _ = (w z).val
      rw [← h, val_pack]
      rfl)

end Model
end OAI.NumberTheory.Transcendence.Schanuel.DyadicLimit

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.FiniteStates
section

/-!
# Scenes at the finite level

Generator templates with assigned normalization and exact-pricing
certificates. Here, locations are in physical units (temperatures
times eps).

For mask-based convexity the interface is a Patch (affine locations
and scores), costing exactly zero cold volume after normalization,
which can be generated locally from signed GHZ states up to auxiliary
unit-normalized resources on the thermal wall.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Tensor Tensor.Flat Matrix

variable {X Y : Type}

/-- Finite generator + single score (in nats). -/
structure Tile (X : Type) where
  gen : Gen X
  pay : ℝ

namespace Tile

variable (t : Tile X) (u : Tile Y)

abbrev prod : Tile (X × Y) :=
  ⟨t.gen.prod u.gen, t.pay + u.pay⟩

abbrev rows (e : Y ≃ X) : Tile Y :=
  ⟨t.gen.rows _ e.injective, t.pay⟩

abbrev push [Fintype X] (M : Matrix Y X ℂ) (h : Surj M) : Tile Y :=
  ⟨t.gen.push M h, t.pay⟩

abbrev wing [Fintype X] (c : Config X) : Tile X :=
  t.push c.walsh (by
    classical
    intro v
    exact ⟨_, (mulVec_mulVec v c.walsh c.walsh).trans (by simp)⟩)

abbrev shift (s : ℝ) : Tile X := ⟨t.gen, t.pay + s⟩

/-- Readonly radius shorthand. -/
def rad : ℝ := t.gen.portLayout.rad

variable (X) [Fintype X] [Nonempty X]

abbrev wire (y : ℝ) : Tile X :=
  ⟨.wire y X, 0⟩

open Classical in
abbrev showGen (m : PortLayout) (f : X → m.port) (hf : Function.Injective f) : Gen X where
  portLayout := m
  mat := Matrix.of fun x p => if p = f x then 1 else 0
  surj v := ⟨Function.extend f v 0, by
    ext x; simp [mulVec, dotProduct, hf.extend_apply]⟩

omit [Fintype X] [Nonempty X] in
theorem showGen_mat (m : PortLayout) (f : X → m.port) (hf : Function.Injective f)
    [DecidableEq m.port] (x : X) (p : m.port) :
    (showGen X m f hf).mat x p = if p = f x then 1 else 0 := by
  simp [showGen]

/-- Normalized tile for `a ≤ b`. -/
abbrev curtain (a b : ℝ) : Tile X where
  gen := showGen X ((PortLayout.atom a X).prod (PortLayout.atom b X))
    (fun x => (x,x)) (fun _ _ h => congrArg Prod.fst h)
  pay := -((b - a) / 2 * Real.log (Fintype.card X))

theorem curtain_mat [DecidableEq X] (a b : ℝ) (x : X) (p : X × X) :
    (curtain X a b).gen.mat x p = if p = (x,x) then 1 else 0 := by
  simp [curtain, showGen]

variable {X}

/-- Plane coordinate, including backwards intervals. -/
def signed (c : Config X) (a b : ℝ) : Tile X :=
  if a ≤ b then curtain X a b else (curtain X b a).wing c

/-- Triple-crossing chart on the side u≤v (and a≤b). -/
abbrev west (c : Config X) (a b u v : ℝ) : Tile (X × X) :=
  (signed c a u).prod (signed c b v)

/-- Triple-crossing chart on the side v≤u (and a≤b). -/
abbrev east (c : Config X) (a b u v : ℝ) : Tile (X × X) :=
  ((signed c a v).prod (signed c b u)).rows c.shear

end Tile

/-- Segment endpoints for physical locations and scores. -/
abbrev Legs := ℝ × ℝ

def mix (s : ℝ) (x : Legs) : ℝ := (1-s) * x.1 + s * x.2

/-- A family for interpolation of normalized tiles. -/
structure Patch (X : Type) where
  port : Type
  [fintype : Fintype port]
  [nonempty : Nonempty port]
  net : Layout Legs port
  mat : Matrix X port ℂ
  surj : Surj mat
  pay : Legs

instance fieldsch19530p0 : OAI.schProjectionType (@Patch.fintype) := @Patch.fintype
instance fieldsch19530p1 : OAI.schProjectionType (@Patch.nonempty) := @Patch.nonempty

abbrev Patch.tile (p : Patch X) (s : ℝ) : Tile X :=
  ⟨⟨{port := p.port, net := p.net.map (mix s)}, p.mat, p.surj⟩, mix s p.pay⟩

namespace Tile
open Filter Topology

/-- Profile-correct price in the far hub limit. -/
def Balanced [Fintype X] (t : Tile X) (v : Profile) : Prop :=
  ∀ s : Side, Tendsto (fun h =>
    (Real.log (v.ρ (t.gen.portLayout.scene (s.hub h) X) (ThermalPrice.vec t.gen.mat)) -
      h * Real.log (Fintype.card X)) + t.pay) atTop (𝓝 0)

/-- Rational up to a unit phase. -/
def Uniform (t : Tile X) : Prop :=
  ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x p, σ (t.gen.mat x p) = z * t.gen.mat x p

/-- `p` can be made from `t` by right-multiplying its matrix by a free
transformation (e.g. local). -/
def Made (p t : Tile X) : Prop :=
  p.pay = t.pay ∧
  ∃ E : Matrix t.gen.portLayout.port p.gen.portLayout.port ℂ,
    TP (t.gen.portLayout.bank.prod p.gen.portLayout.bank) (ThermalPrice.vec E) 0 ∧
    t.gen.mat * E = p.gen.mat

/-- Unit-sized auxiliary input beside a tile. -/
abbrev beside (t : Tile X) (u : Tile Unit) : Tile X :=
  (t.prod u).rows (Equiv.prodPUnit X).symm

/-- A proxy for `t`, of equal normalized cost zero (on the nose,
before eps tends to zero). The needed resources and transformation
are included. -/
structure Covers [Fintype X] (v : Profile) (R : ℝ) (p t : Tile X) : Prop where
  tight : p.Balanced v
  uniform : p.Uniform
  rad : p.rad ≤ R
  made : ∃ u : Tile Unit, u.Balanced v ∧ u.Uniform ∧ u.rad ≤ R ∧ p.Made (t.beside u)

end Tile

def BoundedLegs (R : ℝ) (x : Legs) : Prop :=
  |x.1| ≤ R ∧ |x.2| ≤ R

/-- Interface for mask constructions. Bounded coordinates, physical units.
The east and west charts use the *same* patch, even at ties. -/
structure RotationTree (v : Profile) : Prop where
  signed {X : Type} [Fintype X] [Nonempty X] (c : Config X)
    {R} {a b} (ha : BoundedLegs R a) (hb : BoundedLegs R b) :
    ∃ p : Patch X, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tile.Covers v R (p.tile s) (Tile.signed c (mix s a) (mix s b))

  across {X : Type} [Fintype X] [Nonempty X] (c : Config X)
    {R} {a b x y} (ha : BoundedLegs R a) (hb : BoundedLegs R b)
    (hx : BoundedLegs R x) (hy : BoundedLegs R y)
    (hab : a ≤ b) :
    ∃ p : Patch (X × X), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (mix s x ≤ mix s y →
        Tile.Covers v R (p.tile s) (Tile.west c (mix s a) (mix s b) (mix s x) (mix s y))) ∧
      (mix s y ≤ mix s x →
        Tile.Covers v R (p.tile s) (Tile.east c (mix s a) (mix s b) (mix s x) (mix s y)))

end GHZ

end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Concentration
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Places Tensor Tensor.Flat Filter Topology

variable {v : Profile}

/-- From countably many asymptotic tests in mean, deduce existence of
high-mass sets of samples giving convergence on every test separately. -/
def JointConcentration (v : Profile) (p : Law → Prop) {κ : Type*} (f : κ → (t : ℝ) → Sample v t → ℝ) :=
  ∃ good : (t : ℝ) → Set (Sample v t),
    (∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] 0, ∀ μ : Law, p μ → ∀ b : JointMean μ v t,
      1 - δ ≤ b.arch ((good t).indicator (fun _ => 1))) ∧
    (∀ k : κ, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] 0, ∀ s ∈ good t, |f k t s| < δ)

/-- Convergence to zero in clipped mean along temperature sequences. -/
def Soft (v : Profile) (p : Law → Prop) (f : (t : ℝ) → Sample v t → ℝ) :=
  ∀ (t : ℕ → ℝ), (∀ i, 0 < t i) → Tendsto t (hyperfilter ℕ) (𝓝 0) →
    ∀ μ : ℕ → Law, (∀ i, p (μ i)) →
      ∀ b : ∀ i, JointMean (μ i) v (t i),
        Tendsto (fun i => (b i).arch fun s => min 1 |f (t i) s|) (hyperfilter ℕ) (𝓝 0)

variable {p : Law → Prop} {κ : Type*} {f : κ → (t : ℝ) → Sample v t → ℝ}

/-- Finite families of soft tests have uniformly small expected total clipped error. -/
private lemma total (hf : ∀ k, Soft v p (f k)) (A : Finset κ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ μ : Law, p μ → ∀ b : JointMean μ v t,
      b.arch (fun s => ∑ k ∈ A, min 1 |f k t s|) ≤ δ := by
  by_contra! h
  obtain ⟨t, ht, hh⟩ := exists_seq_forall_of_frequently h
  choose μ hμ b hb using hh
  have ht' := (ht.mono_left Nat.hyperfilter_le_atTop).mono_right nhdsWithin_le_nhds
  have he : Tendsto (fun i => (b i).arch fun s => ∑ k ∈ A, min 1 |f k (t i) s|)
      (hyperfilter ℕ) (𝓝 0) := by
    simp_rw [mean_sum]
    simpa using tendsto_finsetSum A fun k _ =>
      hf k t (fun i => (b i).tpos) ht' μ hμ b
  exact hδ.not_ge <| ge_of_tendsto' he fun i => (hb i).le

/-- Markov's inequality for the bath mean (form for a high mass conclusion). -/
lemma markov {μ : Law} {t : ℝ} (b : JointMean μ v t) {g : Sample v t → ℝ}
    (lg : SampleLogBounded g) (ng : ∀ s, 0 ≤ g s)
    {r δ : ℝ} (hr : 0 < r) (hg : b.arch g ≤ δ * r) :
    1 - δ ≤ b.arch ({s | g s < r}.indicator (fun _ => 1)) := by
  let A := {s | g s < r}
  have l := (SampleLogBounded.const (v := v) (t := t) 1).indicator A
  have : 1 - δ ≤ b.arch (fun s => 1 - g s / r) := by
    rw [mean_sub, mean_div_const, b.const, sub_le_sub_iff_left, div_le_iff₀ hr]
    exact hg
  refine this.trans <| b.mono ((SampleLogBounded.const 1).sub (lg.div_const _)) l fun s => ?_
  by_cases h : g s < r
  · rw [Set.indicator_of_mem (show s ∈ A from h)]
    exact sub_le_self _ (div_nonneg (ng _) hr.le)
  · rw [Set.indicator_of_notMem (show s ∉ A from h), sub_nonpos]
    exact (one_le_div hr).mpr (not_lt.mp h)

-- As in CAT.UL.diagonal; ordinary rather than ultra filter.
private lemma slow {P : ℕ → ℝ → Prop} (h : ∀ n, ∀ᶠ t in 𝓝[>] 0, P n t) :
    ∃ d : ℝ → ℕ, Tendsto d (𝓝[>] 0) atTop ∧ ∀ᶠ t in 𝓝[>] 0, P (d t) t := by
  classical
  have hl : Tendsto (fun t : ℝ => ⌊t⁻¹⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  refine ⟨fun t => Nat.findGreatest (fun n => P n t) ⌊t⁻¹⌋₊,
    tendsto_atTop.2 fun n => ?_, ?_⟩
  · filter_upwards [hl.eventually (eventually_ge_atTop n), h n] with t ht hp
    exact Nat.le_findGreatest ht hp
  · filter_upwards [h 0] with t hp
    exact Nat.findGreatest_spec (P := fun n => P n t) (Nat.zero_le _) hp

theorem jointConcentration [Countable κ] (hf : ∀ k, Soft v p (f k)) : JointConcentration v p f := by
  obtain ⟨A, hA⟩ := exists_seq_tendsto (atTop : Filter (Finset κ))
  obtain ⟨r, _, hr, hr'⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  obtain ⟨d, hd, hp⟩ := slow fun n => total hf (A n) (mul_pos (hr n).1 (hr n).1)
  refine ⟨fun t => {s | ∑ k ∈ A (d t), min 1 |f k t s| < r (d t)}, ?_, ?_⟩
  · intro δ hδ
    filter_upwards [hp, (hr'.comp hd).eventually (gt_mem_nhds hδ)] with t ht lt μ hμ b
    apply le_trans (sub_le_sub_left lt.le _)
    refine markov b ?_ ?_ (hr (d t)).1 (ht μ hμ b)
    · refine LogBoundedOn.sum _ fun k _ => SampleLogBounded.bdd 1 fun s => ?_
      rw [abs_of_nonneg (by positivity)]
      exact min_le_left _ _
    · intro s
      exact Finset.sum_nonneg fun k _ => by positivity
  · intro k δ hδ
    filter_upwards [(hA.comp hd).eventually (eventually_finset_mem_atTop k),
      (hr'.comp hd).eventually (gt_mem_nhds hδ)] with t hk lt s hs
    have h : min 1 |f k t s| < r (d t) :=
      lt_of_le_of_lt (Finset.single_le_sum
        (f := fun k => min 1 |f k t s|) (fun _ _ => by positivity) hk) hs
    exact ((min_lt_iff.mp h).resolve_left (hr _).2.asymm).trans lt

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseMatrix
section

/-!
# Local drawings

Lightweight symbol/proofs for specifying tensors and local
restriction kernels via updates of (unnormalized!) expectations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

/-- Read the tensor as a weight against a test function. -/
def read [Fintype X] (t f : X → ℂ) : ℂ := ∑ x, t x * f x

lemma read_at [Fintype X] (t : X → ℂ) (a : X) [DecidableEq X] :
    read t (fun x => if x = a then 1 else 0) = t a := by
  simp [read]

lemma read_ext [Fintype X] {t u : X → ℂ} (h : ∀ f, read t f = read u f) : t = u :=
  funext fun a => by rw [← read_at t a, ← read_at u a, h]

lemma read_mul [Fintype X] (t : X → ℂ) (c : ℂ) (f : X → ℂ) :
    read t (fun x => c * f x) = c * read t f := by
  simp_rw [read, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma read_pair [Fintype X] [Fintype Y] (t : X → ℂ) (u : Y → ℂ) (f : X × Y → ℂ) :
    read (tmul t u) f = read t (fun x => read u (fun y => f (x, y))) := by
  simp [read, Fintype.sum_prod_type, tmul, Finset.mul_sum, mul_assoc]

/-- Emit one tensor-coordinate per hidden label. -/
def draw [Fintype X] (p : X → Y) (w : X → ℂ) (y : Y) : ℂ :=
  ∑ x, if p x = y then w x else 0

lemma read_draw [Fintype X] [Fintype Y] (p : X → Y) (w : X → ℂ) (f : Y → ℂ) :
    read (draw p w) f = ∑ x, w x * f (p x) := by
  simp_rw [read, draw, Finset.sum_mul]
  rw [Finset.sum_comm]; simp

lemma read_emit [Fintype X] [Fintype Y] (p : X → Y) (f : Y → ℂ) :
    read (draw p 1) f = ∑ x, f (p x) := by simp [read_draw]

lemma draw_at [Fintype X] {p : X → Y} (h : Function.Injective p) (w : X → ℂ) (x : X) :
    draw p w (p x) = w x := by simp [draw, h.eq_iff]

lemma draw_one_ne [Fintype X] [Nonempty X] [Fintype Y] (p : X → Y) : draw p 1 ≠ 0 := by
  intro h
  have e := read_emit p 1
  rw [h] at e
  simpa [read] using e.symm

lemma draw_alg [Fintype X] (p : X → Y) {w : X → ℂ} (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hw : ∀ x, σ (w x) = w x) (y) :
    σ (draw p w y) = draw p w y := by
  simp [draw, apply_ite σ, hw]

section
variable {S : Type} {L : Layout S X} {M : Layout S Y}
variable [Fintype X] [Fintype Y]

lemma route_kernel {p : X → Y} {a : X → ℂ} (hp : L.Local M p)
    (ha : L.Pure a) :
    ∃ k : X × Y → ℂ, (L.prod M).Pure k ∧
      ∀ (t : X → ℂ) (u : Y → ℂ),
        (∀ f, read t (fun x => a x * f (p x)) = read u f) →
        ∀ y, ∑ x, t x * k (x,y) = u y := by
  refine ⟨_, (ha.pull (L.local_fst M)).mul <|
    Layout.pure_eq (hp.comp (L.local_fst M)) (L.local_snd M), ?_⟩
  intro t u h y
  exact (h (fun z => if z = y then 1 else 0)).trans (read_at u y)

lemma route (t : X → ℂ) (u : Y → ℂ) (p : X → Y) (a : X → ℂ)
    (hp : L.Local M p) (ha : L.Pure a)
    (h : ∀ f, read t (fun x => a x * f (p x)) = read u f) :
    L.Res t M u := by
  obtain ⟨k, hk, hk'⟩ := route_kernel hp ha
  exact (funext (hk' _ _ h)) ▸ Layout.res_kernel t hk

lemma send (p : X → Y) {t : X → ℂ} {u : Y → ℂ}
    (hp : L.Local M p)
    (h : ∀ f, read t (fun x => f (p x)) = read u f) :
    L.Res t M u :=
  route t u p _ hp (L.pure_const 1) fun f => by simpa using h f

end

lemma read_prod (t : Tile X) (u : Tile Y) (xy : X × Y) (f) :
    read ((t.prod u).gen.mat xy) f =
      read (t.gen.mat xy.1) (fun i => read (u.gen.mat xy.2) (fun j => f (i,j))) :=
  read_pair ..

lemma read_rows (t : Tile X) (e : Y ≃ X) (y : Y) (f) :
    read ((t.rows e).gen.mat y) f = read (t.gen.mat (e y)) f := rfl

lemma read_beside (t : Tile X) (u : Tile Unit) (x : X) (f) :
    read ((t.beside u).gen.mat x) f =
      read (t.gen.mat x) (fun i => read (u.gen.mat ()) (fun j => f (i,j))) :=
  read_pair ..

lemma read_vec [Fintype X] [Fintype Y] (A : Matrix X Y ℂ) (f) :
    read (ThermalPrice.vec A) f = ∑ x, read (A x) (fun y => f (x,y)) := by
  simp [read, ThermalPrice.vec, Fintype.sum_prod_type]

/-- Pairing produce the second tile by local processing of the first. -/
def Prints (t u : Tile X) : Prop :=
  t.pay = u.pay ∧
  ∃ (p : t.gen.portLayout.port → u.gen.portLayout.port) (a : t.gen.portLayout.port → ℂ),
    t.gen.portLayout.net.Local u.gen.portLayout.net p ∧
    t.gen.portLayout.net.Pure a ∧
    ∀ x f, read (t.gen.mat x) (fun i => a i * f (p i)) = read (u.gen.mat x) f

variable {t u v : Tile X}

lemma Prints.of (p : t.gen.portLayout.port → u.gen.portLayout.port)
    (pay : t.pay = u.pay) (hp : t.gen.portLayout.net.Local u.gen.portLayout.net p)
    (h : ∀ x f, read (t.gen.mat x) (fun i => f (p i)) = read (u.gen.mat x) f) :
    Prints t u :=
  ⟨pay, p, (fun _ => 1), hp, Layout.pure_const .., fun x f => by simpa using h x f⟩

lemma Prints.trans (h : Prints t u) (k : Prints u v) : Prints t v := by
  obtain ⟨e,p,a,hp,ha,H⟩ := h
  obtain ⟨e',q,b,hq,hb,J⟩ := k
  refine ⟨e.trans e', _, _, hq.comp hp, ha.mul (hb.pull hp), fun x f => ?_⟩
  rw [← J, ← H]
  simp [mul_assoc]

lemma Prints.rows (h : Prints t u) (e : Y ≃ X) : Prints (t.rows e) (u.rows e) := by
  obtain ⟨h,p,a,hp,ha,H⟩ := h
  exact ⟨h,p,a,hp,ha,fun y => H _⟩

lemma Prints.prod (h : Prints t u) {t' u' : Tile Y} (k : Prints t' u') :
    Prints (t.prod t') (u.prod u') := by
  obtain ⟨e,p,a,hp,ha,H⟩ := h
  obtain ⟨e',q,b,hq,hb,J⟩ := k
  refine ⟨congrArg₂ (· + ·) e e', _, _,
    (hp.comp (Layout.local_fst _ _)).prod (hq.comp (Layout.local_snd _ _)), ha.tmul hb,
    fun x f => ?_⟩
  rw [read_prod, read_prod, ← H]
  simp_rw [← J]
  simp [tmul, mul_assoc, read_mul]

lemma Prints.zip (t : Tile X) (t' : Tile Y) (w w' : Tile Unit) :
    Prints ((t.prod t').beside (w.beside w')) ((t.beside w).prod (t'.beside w')) := by
  let e := Equiv.prodProdProdComm t.gen.portLayout.port t'.gen.portLayout.port
    w.gen.portLayout.port w'.gen.portLayout.port
  apply Prints.of e (add_add_add_comm ..)
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩
  · intro x f
    unfold read
    refine Fintype.sum_equiv e _ _ fun z => congrArg₂ _ (mul_mul_mul_comm ..) rfl

lemma Prints.made (h : Prints t u) : u.Made t := by
  obtain ⟨e,p,a,hp,ha,H⟩ := h
  obtain ⟨k,hk,E⟩ := route_kernel (hp.map wall) (ha.map wall)
  exact ⟨e.symm, Matrix.of fun i j => k (i,j), hk.tp, by
    ext x y; exact E _ _ (H x) y⟩

lemma Prints.res (h : Prints t u) (z : Plane) [Fintype X] :
    (t.gen.portLayout.scene z X).Res (ThermalPrice.vec t.gen.mat)
      (u.gen.portLayout.scene z X) (ThermalPrice.vec u.gen.mat) := by
  obtain ⟨_,p,a,hp,ha,H⟩ := h
  refine route _ _ _ _ ((Layout.local_fst _ _).prod ((hp.map wall).comp
    (Layout.local_snd _ _))) ((ha.map wall).pull (Layout.local_snd _ _)) ?_
  intro f
  rw [read_vec, read_vec]
  exact Finset.sum_congr rfl fun x _ => H x (fun y => f (x,y))

section
variable (c : Config X)

def dark : X := c.encode.symm (fun _ => false)

@[simp]
lemma phase_dark (x : X) : c.phase x (dark c) = 1 := by
  simp [Config.phase, dark]

lemma phase_alg (x y : X) (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (c.phase x y) = c.phase x y := by
  rcases c.phase_sign x y with h | h <;> simp [h]

@[simp] lemma xor_xor' (x y : X) : c.xor (c.xor x y) y = x := by
  rw [c.xor_comm, c.xor_comm x, c.xor_xor]

def xorPerm (x : X) : Equiv.Perm X :=
  ⟨c.xor x, c.xor x, c.xor_xor x, c.xor_xor x⟩

variable [Fintype X] [Nonempty X]

def phaseMat : Matrix X X ℂ := Matrix.of c.phase

lemma phase_surj : Surj (phaseMat c) := by
  let B : Matrix X X ℂ := Matrix.of fun x y => c.phase y x / Fintype.card X
  have e : phaseMat c * B = 1 := by
    ext x y
    simp only [phaseMat, B, Matrix.mul_apply, Matrix.of_apply, ← mul_div_assoc,
      ← Finset.sum_div, c.autocorrelation, Matrix.one_apply]
    split <;> simp
  intro v
  exact ⟨_, (Matrix.mulVec_mulVec v (phaseMat c) B).trans (by simp [e])⟩

lemma phase_sub_surj [Fintype Y] {A : Matrix X Y ℂ}
    (p : X → Y) (h : ∀ x i, A x (p i) = c.phase x i) :
    Surj A := by
  intro v
  obtain ⟨w, rfl⟩ := phase_surj c v
  refine ⟨draw p w, funext fun x => ?_⟩
  calc
    _ = read (draw p w) (A x) := Finset.sum_congr rfl fun _ _ => mul_comm ..
    _ = _ := by
      simp_rw [read_draw, h]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..

end

lemma surj_unit [Fintype X] {v : X → ℂ} (h : v ≠ 0) :
    Surj (Matrix.of (fun _ : Unit => v)) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  change v x ≠ 0 at hx
  intro g
  exact ⟨fun y => if y = x then g () / v x else 0, funext fun ⟨⟩ => by
    simp [Matrix.mulVec, dotProduct, mul_div_cancel₀ _ hx]⟩

lemma fixed_uniform {t : Tile X}
    (h : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) x i, σ (t.gen.mat x i) = t.gen.mat x i) : t.Uniform :=
  fun σ => ⟨1, norm_one, by simp [h]⟩

lemma beside_uniform {t : Tile X} (h : t.Uniform) {w : Tile Unit}
    (k : w.Uniform) : (t.beside w).Uniform := by
  intro σ
  obtain ⟨a,ha,e⟩ := h σ
  obtain ⟨b,hb,e'⟩ := k σ
  refine ⟨a*b, by simp [ha,hb], fun x p => ?_⟩
  change σ (_ * _) = _
  rw [map_mul, e, e']
  exact mul_mul_mul_comm ..

variable [Fintype X] [Nonempty X]

lemma read_curtain (a b : ℝ) (x : X) (f) :
    read ((Tile.curtain X a b).gen.mat x) f = f (x,x) := by
  unfold read
  simp

lemma read_curtain_wing (a b : ℝ) (c : Config X) (x : X) (f) :
    read (((Tile.curtain X a b).wing c).gen.mat x) f =
      ∑ z, (c.phase x z / Real.sqrt (Fintype.card X)) * f (z,z) := by
  unfold read
  change ∑ i, (c.walsh * (Tile.curtain X a b).gen.mat) x i * f i = _
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [c.walsh_apply]

lemma small_atom {r R : ℝ} (h : |r| ≤ R) : (PortLayout.atom r X).rad ≤ R :=
  (PortLayout.rad_atom_le ..).trans h

lemma small_prod {R : ℝ} {m n : PortLayout} (h : m.rad ≤ R) (k : n.rad ≤ R) :
    (m.prod n).rad ≤ R :=
  (PortLayout.rad_prod_le ..).trans (max_le h k)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.LimitActions
section

/-!
# Raw old registers

Raw wires on Type, by modeling alphabets as old registers and using ancient
states there. The health condition is being parallel to the anchor line.
We also supply the limit API and lifting of W-symmetries preserving templates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT DyadicLimit Filter Topology

variable (B : Broadcast)

def oldModel : Model B.Reg where
  c := 1
  pos := zero_lt_one
  obj := B.old
  map := B.oldPerm
  zip := B.oldZip
  nil := ⟨Equiv.refl _, fun _ => Subsingleton.elim (α := B Unit) ..⟩
  map_id _ := rfl
  map_symm _ := rfl
  map_trans _ _ := rfl
  map_par _ _ := rfl
  map_swap _ _ := rfl
  map_assoc _ _ _ := rfl
  map_left _ := rfl
  map_right _ := rfl
  map_shuttle _ _ := rfl

def Raw := B.oldModel.St B.Late

namespace Raw

variable {B} {X Y : Type}

instance : MetricSpace (B.Raw X) := inferInstanceAs (MetricSpace ((Model.St (oldModel B) (Late B)) X))
instance : Space (B.Raw X) := inferInstanceAs (Space ((Model.St (oldModel B) (Late B)) X))
instance : CompleteSpace (B.Raw X) := inferInstanceAs (CompleteSpace ((Model.St (oldModel B) (Late B)) X))
instance : WSpace (B.Raw X) := inferInstanceAs (WSpace ((Model.St (oldModel B) (Late B)) X))
instance : DiskSpace (B.Raw X) := inferInstanceAs (DiskSpace ((Model.St (oldModel B) (Late B)) X))
instance : Wires B.Raw := inferInstanceAs (Wires ((Model.St (oldModel B) (Late B))))
instance : IsometricGates B.Raw := inferInstanceAs (IsometricGates ((Model.St (oldModel B) (Late B))))
instance : Nice B.Raw := inferInstanceAs (Nice ((Model.St (oldModel B) (Late B))))
instance : Saturated B.Raw := inferInstanceAs (Saturated ((Model.St (oldModel B) (Late B))))
instance : PreservesInterpolation B.Raw := inferInstanceAs (PreservesInterpolation ((Model.St (oldModel B) (Late B))))

theorem alphabet (x : B.Raw X) : Alphabet X := x.ok

section
variable [Alphabet X]

def late : B.Raw X ≃ B.Late (B.old X) :=
  B.oldModel.valEquiv B.Late X

theorem dist_late (x y : B.Raw X) : dist (late x) (late y) = dist x y :=
  (one_mul _).symm

theorem isometry_late : Isometry (late (B := B) (X := X)) :=
  Isometry.of_dist_eq dist_late

theorem wMap_late : WMap (late (B := B) (X := X)) :=
  Model.wMap_val (M := B.oldModel) (E := B.Late)

theorem isometry_late_symm : Isometry (late (B := B) (X := X)).symm := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← dist_late, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem wMap_late_symm : WMap (late (B := B) (X := X)).symm where
  continuous := isometry_late_symm.continuous
  map u v h := by
    apply late.injective
    rw [Equiv.apply_symm_apply]
    exact (wMap_late.map v u (fun z => by rw [← h, Equiv.apply_symm_apply])).symm

variable [Alphabet Y]

theorem late_run (e : X ≃ Y) (x : B.Raw X) :
    late (run e x) = run (B.oldPerm e) (late x) := rfl

theorem late_pack (x : B.Raw X) (y : B.Raw Y) :
    late ((Wiring.pack x y)) = run (B.oldZip X Y) ((Wiring.pack (late x) (late y))) := rfl

end

instance [Alphabet X] : Nonempty (B.Raw X) :=
  Nonempty.map late.symm inferInstance

instance [Subsingleton X] : Subsingleton (B.Raw X) :=
  ⟨fun x y =>
    letI := x.alphabet
    letI : Subsingleton (B.old X).X := ‹Subsingleton X›
    late.injective (Subsingleton.elim ..)⟩

/-! ## Raw limits -/

def Lim (b : ℕ → B X) (x : B.Raw X) : Prop :=
  letI := x.alphabet
  Late.Lim b (late x)

theorem lim_def [Alphabet X] (b : ℕ → B X) (x : B.Raw X) :
    Lim b x ↔ Late.Lim b (late x) := Iff.rfl

def rep (x : B.Raw X) : ℕ → B X :=
  letI := x.alphabet
  (late x).rep

theorem lim_rep (x : B.Raw X) : Lim x.rep x :=
  letI := x.alphabet
  (late x).lim_rep

variable {x y : B.Raw X} {b c : ℕ → B X}

theorem exists_lim [Alphabet X] (h : UL.Near (hyperfilter ℕ) b (fun n => B.ghz X (-n) 0)) :
    ∃ x : B.Raw X, Lim b x := by
  obtain ⟨a, ha⟩ := Late.exists_of_near (B.old X) h
  exact ⟨late.symm a, ha⟩

theorem Lim.unique (hx : Lim b x) (hy : Lim b y) : x = y :=
  letI := x.alphabet
  late.injective (Late.Lim.unique hx hy)

theorem Lim.congr (hx : Lim b x) (h : ∀ᶠ n in ((hyperfilter ℕ : Filter ℕ)), b n = c n) : Lim c x :=
  Late.Lim.congr hx h

theorem Lim.eq (hx : Lim b x) (hy : Lim c y) (h : ∀ n, b n = c n) : x = y :=
  (hx.congr (Eventually.of_forall h)).unique hy

theorem Lim.dist (hx : Lim b x) (hy : Lim c y) :
    Tendsto (fun n => dist (b n) (c n)) ((hyperfilter ℕ : Filter ℕ)) (𝓝 (dist x y)) := by
  let := x.alphabet
  rw [← dist_late]
  exact Late.Lim.dist hx hy

theorem Lim.run (hx : Lim b x) (e : X ≃ Y) :
    Lim (fun n => run e (b n)) (run e x) :=
  letI := x.alphabet
  letI : Alphabet Y := Alphabet.of_equiv e
  Late.Lim.run hx (B.oldPerm e)

theorem Lim.pack (hx : Lim b x) {c : ℕ → B Y} {y : B.Raw Y} (hy : Lim c y) :
    Lim (fun n => (Wiring.pack (b n) (c n))) ((Wiring.pack x y)) :=
  letI := x.alphabet
  letI := y.alphabet
  ((Late.Lim.pack hx hy).run (B.oldZip X Y)).congr (Eventually.of_forall fun _ => run_id _)

/-! ## Anchor and health -/

section
variable (B X Y) [Alphabet X] [Alphabet Y]

def axis : CAT.Line (B.Raw X) :=
  (B.ancLine X).map isometry_late_symm

theorem late_axis (t : ℝ) : late (axis B X t) = B.anc X t := rfl

theorem axis_speed : (axis B X).speed = √(width X) := rfl

theorem lim_axis (t : ℝ) : Lim (fun n => B.ghz X (-n) t) (axis B X t) := B.lim_anc X t

theorem axis_prod : axis B (X × Y) = (axis B X).pack (axis B Y) :=
  CAT.Line.ext fun t => late.injective (B.anc_prod X Y t)

variable {X Y}

theorem run_axis (e : X ≃ Y) (t : ℝ) : run e (axis B X t) = axis B Y t :=
  late.injective (B.run_anc e t)

end

def Healthy (x : B.Raw X) : Prop :=
  letI := x.alphabet
  x ∈ (axis B X).parallel

theorem healthy_axis (B : Broadcast) (X : Type) [Alphabet X] (t : ℝ) :
    Healthy (axis B X t) :=
  (axis B X).mem_parallel t

theorem closed_healthy : IsClosed {x : B.Raw X | Healthy x} := by
  cases isEmpty_or_nonempty (B.Raw X)
  · exact isClosed_discrete _
  · let := (Classical.ofNonempty (α := B.Raw X)).alphabet
    exact (axis B X).isClosed_parallel

theorem geo_healthy : Geoconvex {x : B.Raw X | Healthy x} := by
  intro x hx y hy
  let := x.alphabet
  exact (axis B X).geoconvex_parallel hx hy

theorem wet_healthy : WClosed {x : B.Raw X | Healthy x} := fun u hu =>
  letI := (u 1).alphabet
  (axis B X).wClosed_parallel u hu

theorem healthy_pack (x : B.Raw X) (y : B.Raw Y) :
    Healthy ((Wiring.pack x y)) ↔ Healthy x ∧ Healthy y := by
  let := x.alphabet
  let := y.alphabet
  change _ ∈ (axis B (X × Y)).parallel ↔ _
  rw [axis_prod]
  exact CAT.Line.mem_parallel_pack ..

theorem healthy_map [Alphabet X] [Alphabet Y] {f : B.Raw X → B.Raw Y} (hi : Isometry f)
    (ha : ∀ t, f (axis B X t) = axis B Y t) (x : B.Raw X) :
    Healthy (f x) ↔ Healthy x := by
  have h : (axis B X).map hi = axis B Y := CAT.Line.ext ha
  change f x ∈ (axis B Y).parallel ↔ _
  rw [← h]
  exact CAT.Line.map_mem_parallel ..

theorem healthy_run (e : X ≃ Y) (x : B.Raw X) : Healthy (run e x) ↔ Healthy x :=
  letI := x.alphabet
  letI : Alphabet Y := Alphabet.of_equiv e
  healthy_map (X := X) (Y := Y) (B := B) (f := run e) (isometry_run (X := B.Raw) e)
    (run_axis B e) x

end Raw

/-! ## Isometric actions on broadcast registers -/

structure IsometricAction (X : Type) where
  push : B X → B X
  isometry : Isometry push
  wet : WMap push
  fixed [Alphabet X] {a b : ℝ} (h : a ≤ b) : push (B.ghz X a b) = B.ghz X a b

variable {B} {X : Type}

open Raw

namespace IsometricAction

/-- To construct a button we may work on actual alphabets. -/
def extend (f : ∀ [Alphabet X], B.IsometricAction X) : B.IsometricAction X where
  push x :=
    letI := B.alphabet x
    f.push x
  isometry :=
    Isometry.of_dist_eq fun x y =>
      letI := B.alphabet x
      f.isometry.dist_eq x y
  wet := by
    cases isEmpty_or_nonempty (B X)
    · exact ⟨continuous_of_discreteTopology, fun u => isEmptyElim (u 1)⟩
    · let : Alphabet X := B.alphabet Classical.ofNonempty
      exact f.wet
  fixed h := f.fixed h

variable (p : B.IsometricAction X)

theorem exists_press :
    ∃ g : B.Raw X → B.Raw X, Isometry g ∧ WMap g ∧
      ∀ ⦃b x⦄, Lim b x → Lim (fun n => p.push (b n)) (g x) := by
  cases isEmpty_or_nonempty (B.Raw X)
  · exact ⟨id, isometry_id, ⟨continuous_id, fun u => isEmptyElim (u 1)⟩, fun _ x => isEmptyElim x⟩
  let := (Classical.ofNonempty (α := B.Raw X)).alphabet
  have hb : (fun n => p.push ((B.old X).base n)) = (B.old X).base :=
    funext fun n => p.fixed (neg_nonpos.mpr <| Nat.cast_nonneg n)
  obtain ⟨g, gi, gw, gl⟩ := Late.lift (B.old X) (B.old X) (fun _ => p.push)
    (fun _ => p.isometry) (fun _ => p.wet) (by rw [hb]; exact UL.Near.refl _)
  exact ⟨late.symm ∘ g ∘ late, isometry_late_symm.comp (gi.comp isometry_late),
    wMap_late_symm.comp (gw.comp wMap_late), fun _ _ h => gl h⟩

def press : B.Raw X → B.Raw X := p.exists_press.choose

theorem isometry_press : Isometry p.press := p.exists_press.choose_spec.1

theorem wet_press : WMap p.press := p.exists_press.choose_spec.2.1

end IsometricAction

theorem Raw.Lim.press {b : ℕ → B X} {x : B.Raw X} (hx : Lim b x) (p : B.IsometricAction X) :
    Lim (fun n => p.push (b n)) (p.press x) :=
  p.exists_press.choose_spec.2.2 hx

theorem IsometricAction.fixed_axis (p : B.IsometricAction X) [Alphabet X] (t : ℝ) :
    p.press (axis B X t) = axis B X t :=
  (((lim_axis B X t).press p).congr
    ((eventually_bottom t).mono fun _ => p.fixed)).unique (lim_axis B X t)

theorem IsometricAction.healthy_press (p : B.IsometricAction X) (x : B.Raw X) :
    Healthy (p.press x) ↔ Healthy x :=
  letI := x.alphabet
  healthy_map p.isometry_press p.fixed_axis x

end OAI.NumberTheory.Transcendence.Schanuel.Broadcast

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Replicas
section

/-!
# Replica actions

ReplicaSwap n exchanges a replica bit with the outer copy bit, on a register doubled.
Turn n flips that replica bit on the first factor, on a product register.
This file spells out the abstract compatibility requirements on such actions, with
a view to implementing exactly two consequences:
* Turning one bit preserves the condition that folding bits going to infinity
  approximately fix the tensor square.
* On such states, approximate invariance under turns in the tail detects exact
  invariance of the tensor square under swapping a factor.

All requirements are made on the broadcast registry, then lifted to the
ancient registry (Raw wires).
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT Raw Filter

/-- Swap the first components of the two copies. -/
def switch (X Y : Type) : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair X Y))) (GateSystem.pair X Y)) (GateSystem.pair (((GateSystem.pair X Y))) (GateSystem.pair X Y))) where
  toFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  invFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor product of paired states. -/
def join {X Y Z W : Type} {S : Type → Type*} [Wires S] (x : S (X × Y)) (z : S (Z × W)) :
    S ((X × Z) × (Y × W)) :=
  run (Equiv.prodProdProdComm ..) ((Wiring.pack x z))

structure ReplicaSwap (B : Broadcast) where
  /-- ReplicaSwap replica. -/
  fan {X : Type} (n : ℕ) : B.IsometricAction (X × X)
  /-- Flip first factor at replica. -/
  turn {X Y : Type} (n : ℕ) : B.IsometricAction (X × Y)
  fan_run {X Y : Type} (e : (GateSystem.Gate X Y)) (x : B (X × X)) (n : ℕ) :
    (fan n).push (run ((GateSystem.par e e)) x) = run ((GateSystem.par e e)) ((fan n).push x)
  fan_join {X Y : Type} (x : B (X × X)) (y : B (Y × Y)) (n : ℕ) :
    (fan n).push (join x y) = join ((fan n).push x) ((fan n).push y)
  turn_join {X Y Z W : Type} (x : B (X × Y)) (z : B (Z × W)) (n : ℕ) :
    (turn n).push (join x z) = join ((turn n).push x) ((turn n).push z)
  switch_fan {X Y : Type} (x : B (X × Y)) (n : ℕ) :
    run (switch X Y) ((fan n).push ((Wiring.pack x x))) =
      (fan n).push ((Wiring.pack ((turn n).push x) ((turn n).push x)))
  /-- Turning at another bit preserves the fan defect. -/
  fan_turn {X Y : Type} (x : B (X × Y)) {m n : ℕ} (h : m ≠ n) :
    dist ((fan n).push ((Wiring.pack ((turn m).push x) ((turn m).push x))))
        ((Wiring.pack ((turn m).push x) ((turn m).push x))) =
      dist ((fan n).push ((Wiring.pack x x))) ((Wiring.pack x x))

namespace ReplicaSwap

variable {B : Broadcast} (D : B.ReplicaSwap) {X Y Z W : Type}

theorem press_run (e : (GateSystem.Gate X Y)) (x : B.Raw (X × X)) (n : ℕ) :
    (D.fan n).press (run ((GateSystem.par e e)) x) = run ((GateSystem.par e e)) ((D.fan n).press x) :=
  ((x.lim_rep.run _).press _).eq ((x.lim_rep.press _).run _) (fun _ => D.fan_run ..)

theorem press_join (x : B.Raw (X × X)) (y : B.Raw (Y × Y)) (n : ℕ) :
    (D.fan n).press (join x y) = join ((D.fan n).press x) ((D.fan n).press y) :=
  (((x.lim_rep.pack y.lim_rep).run _).press _).eq
    (((x.lim_rep.press _).pack (y.lim_rep.press _)).run _)
    (fun _ => D.fan_join ..)

theorem turn_press_join (x : B.Raw (X × Y)) (z : B.Raw (Z × W)) (n : ℕ) :
    (D.turn n).press (join x z) = join ((D.turn n).press x) ((D.turn n).press z) :=
  (((x.lim_rep.pack z.lim_rep).run _).press _).eq
    (((x.lim_rep.press _).pack (z.lim_rep.press _)).run _)
    (fun _ => D.turn_join ..)

theorem switch_press (x : B.Raw (X × Y)) (n : ℕ) :
    run (switch X Y) ((D.fan n).press ((Wiring.pack x x))) =
      (D.fan n).press ((Wiring.pack ((D.turn n).press x) ((D.turn n).press x))) :=
  (((x.lim_rep.pack x.lim_rep).press _).run _).eq
    (((x.lim_rep.press _).pack (x.lim_rep.press _)).press _)
    (fun _ => D.switch_fan ..)

theorem press_turn (x : B.Raw (X × Y)) {m n : ℕ} (h : m ≠ n) :
    dist ((D.fan n).press ((Wiring.pack ((D.turn m).press x) ((D.turn m).press x))))
        ((Wiring.pack ((D.turn m).press x) ((D.turn m).press x))) =
      dist ((D.fan n).press ((Wiring.pack x x))) ((Wiring.pack x x)) := by
  have h₁ := x.lim_rep.pack x.lim_rep
  have h₂ := (x.lim_rep.press (D.turn m)).pack (x.lim_rep.press (D.turn m))
  exact tendsto_nhds_unique
    (((h₂.press (D.fan n)).dist h₂).congr fun _ => D.fan_turn _ h)
    ((h₁.press (D.fan n)).dist h₁)

/-! ## Replica condition -/

open Topology

/-- Stability under folding the replica bits far out. -/
def Stable (x : B.Raw X) : Prop :=
  Tendsto (fun n => (D.fan n).press ((Wiring.pack x x))) atTop (𝓝 ((Wiring.pack x x)))

theorem stable_axis (X : Type) [Alphabet X] (t : ℝ) : D.Stable (axis B X t) := by
  rw [Stable, ← CAT.Line.pack_apply, ← axis_prod]
  exact tendsto_const_nhds.congr fun n => ((D.fan n).fixed_axis t).symm

variable {D}

theorem Stable.act (e : (GateSystem.Gate X Y)) {x : B.Raw X} (hx : D.Stable x) :
    D.Stable (run e x) := by
  rw [Stable, ← run_par e e]
  exact (((continuous_run (X := B.Raw) ((GateSystem.par e e))).tendsto _).comp hx).congr
    (fun _ => (D.press_run ..).symm)

theorem Stable.turn {x : B.Raw (X × Y)} (hx : D.Stable x) (m : ℕ) :
    D.Stable ((D.turn m).press x) := by
  rw [Stable, tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop m] with n hn
  exact (D.press_turn x hn.ne).symm

section Pairing

variable {R : Type*} [GateSystem R] {S : R → Type*}
  [Wires S]

private theorem run_weave {A B C D : R} (a : S A) (b : S B) (c : S C) (d : S D) :
    run weaveG ((Wiring.pack (((Wiring.pack a b))) (((Wiring.pack c d))))) = (Wiring.pack (((Wiring.pack a c))) (((Wiring.pack b d)))) := by
  simp only [weaveG, wakeG, run_seq, run_assoc, run_inv_assoc, run_par, run_id, run_swap]

private theorem run_cross {A B : R} (a : S A) (b : S B) :
    run crossG ((Wiring.pack (((Wiring.pack a b))) (((Wiring.pack a b))))) = (Wiring.pack (((Wiring.pack a b))) (((Wiring.pack a b)))) := by
  rw [crossG, run_seq, run_par, run_swap, run_id, run_seq, run_weave, run_par, run_swap, run_id]

variable [∀ X, MetricSpace (S X)] [IsometricGates S] [Nice S]

theorem pair_embed (A B : R) : IsEmbedding (fun p : S A × S B => (Wiring.pack p.1 p.2)) := by
  refine AntilipschitzWith.isEmbedding (K := 1) ?_ continuous_pack
  refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
  rw [Prod.dist_eq, NNReal.coe_one, one_mul]
  refine max_le ?_ ?_
  · rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem pair_tendsto {A B : R} {ι : Type*} {f : ι → S A} {g : ι → S B} {l : Filter ι}
    {a : S A} {b : S B} :
    Tendsto (fun i => (Wiring.pack (f i) (g i))) l (𝓝 ((Wiring.pack a b))) ↔
      Tendsto f l (𝓝 a) ∧ Tendsto g l (𝓝 b) := by
  change Tendsto ((fun p : S A × S B => (Wiring.pack p.1 p.2)) ∘ fun i => (f i, g i)) l
    (𝓝 ((Wiring.pack ((a, b).1) ((a, b).2)))) ↔ _
  rw [← (pair_embed A B).tendsto_nhds_iff]
  exact ⟨fun h => ⟨h.fst_nhds, h.snd_nhds⟩, fun h => h.1.prodMk_nhds h.2⟩

end Pairing

theorem join_pack {S : Type → Type*} [Wires S] (x : S X) (y : S Y) (z : S Z) (w : S W) :
    join ((Wiring.pack x y)) ((Wiring.pack z w)) = (Wiring.pack (((Wiring.pack x z))) (((Wiring.pack y w)))) := run_weave x y z w

variable (D)

theorem stable_pack (x : B.Raw X) (y : B.Raw Y) :
    D.Stable ((Wiring.pack x y)) ↔ D.Stable x ∧ D.Stable y := by
  rw [Stable, ← join_pack]
  simp only [D.press_join (Wiring.pack x x) (Wiring.pack y y)]
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [join, dist_run]
  rw [← tendsto_iff_dist_tendsto_zero, pair_tendsto]
  rfl

/-! ## Closure -/

theorem fan_equi : Equicontinuous (fun n => (D.fan (X := X) n).press) :=
  (LipschitzWith.uniformEquicontinuous _ 1
    (fun n => (D.fan n).isometry_press.lipschitzWith)).equicontinuous

theorem stable_closed : IsClosed {x : B.Raw X | D.Stable x} :=
  ((D.fan_equi (X := X)).isClosed_setOfPred_tendsto (l := atTop) continuous_id).preimage
    ((continuous_pack (X := B.Raw) (A := X) (B := X)).comp (continuous_id.prodMk continuous_id))

theorem stable_geo : Geoconvex {x : B.Raw X | D.Stable x} := by
  simp only [Geoconvex, Set.mem_ofPred_eq, Stable]
  intro x hx y hy t
  rw [← chord_pack]
  exact (CAT.tendsto_chord hx hy tendsto_const_nhds).congr
    (fun n => ((D.fan n).isometry_press.map_chord _ _ _).symm)

private theorem wet_fixed {ι : Type*} {l : Filter ι} {S : Type*} [MetricSpace S] [WSpace S]
    {f : ι → S → S} (hw : ∀ i, WMap (f i)) (hc : Equicontinuous f) :
    WClosed {x : S | Tendsto (fun i => f i x) l (𝓝 x)} := by
  intro u hu
  let v (i : ι) : C(Circle, S) := ⟨_, (hw i).continuous.comp u.continuous⟩
  have hv : Equicontinuous (fun i z => v i z) := fun z U h =>
    (u.continuous.tendsto z).eventually (hc (u z) U h)
  have ht : Tendsto v l (𝓝 u) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (UniformFun.tendsto_iff_tendstoUniformly.mp ((hv.tendsto_uniformFun_iff_pi l u).mpr
        (tendsto_pi_nhds.mpr hu)))
  exact ((continuous_wCenter.tendsto u).comp ht).congr
    (fun i => ((hw i).map u (v i) (fun _ => rfl)).symm)

theorem stable_wet : WClosed {x : B.Raw X | D.Stable x} := by
  intro u hu
  let v : C(Circle, B.Raw (X × X)) := ⟨_, continuous_pack.comp
    (u.continuous.prodMk u.continuous)⟩
  change D.Stable (wCenter u)
  rw [Stable, PreservesInterpolation.wMap_pack.map u u v (fun _ => rfl)]
  exact wet_fixed (l := atTop) (fun n => (D.fan n).wet_press) D.fan_equi v hu

/-! ## Splitting detector -/

theorem switch_iff (x : B.Raw (X × Y)) :
    run (switch X Y) ((Wiring.pack x x)) = (Wiring.pack x x) ↔ ∃ a : B.Raw X, ∃ b : B.Raw Y, x = (Wiring.pack a b) := by
  have hc : switch X Y = (GateSystem.seq swapG crossG) := rfl
  rw [hc, run_seq, run_swap]
  let := x.alphabet
  let : Alphabet X := Alphabet.of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_right ..)
  let : Alphabet Y := Alphabet.of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_left ..)
  refine ⟨Saturated.split_of_cross (X := B.Raw) (A := X) (B := Y) x, ?_⟩
  rintro ⟨a, b, rfl⟩
  exact run_cross a b

variable {D}

/-- On replica-stable states, convergence to turn invariance detects products. -/
theorem Stable.detect {x : B.Raw (X × Y)} (hx : D.Stable x) :
    Tendsto (fun n => (D.turn n).press x) atTop (𝓝 x) ↔
      ∃ a : B.Raw X, ∃ b : B.Raw Y, x = (Wiring.pack a b) := by
  let y n := (D.turn n).press x
  have h : Tendsto (fun n => dist ((Wiring.pack (y n) (y n))) ((Wiring.pack x x))) atTop
      (𝓝 (dist (run (switch X Y) ((Wiring.pack x x))) ((Wiring.pack x x)))) := by
    unfold Stable at hx
    refine (((continuous_run (X := B.Raw) (switch X Y)).tendsto _ |>.comp hx).dist hx).congr
      fun n => ?_
    rw [Function.comp_apply, switch_press, (D.fan n).isometry_press.dist_eq]
  rw [← switch_iff, ← dist_eq_zero]
  have hp : Tendsto (fun n => (Wiring.pack (y n) (y n))) atTop (𝓝 ((Wiring.pack x x))) ↔ Tendsto y atTop (𝓝 x) :=
    pair_tendsto.trans ⟨And.left, fun h => ⟨h, h⟩⟩
  rw [← hp, tendsto_iff_dist_tendsto_zero]
  exact ⟨tendsto_nhds_unique h, fun e => e ▸ h⟩

end ReplicaSwap
end OAI.NumberTheory.Transcendence.Schanuel.Broadcast

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Models
section

/-!
# Stage for comparing temperatures

We consider the *same* tiles over many environments, even reindexing
along a colder inner ultrafilter. This module sets up the common data.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

namespace Tile

open Matrix

variable {X : Type} (a : Tile X)

def factor (t : ℝ) : ℂ := Real.exp (a.pay / t)

lemma factor_ne (t : ℝ) : a.factor t ≠ 0 := by simp [factor]

/-- Tile loaded with payment, at temperature t. -/
abbrev player (t : ℝ) : Gen X where
  portLayout := a.gen.portLayout
  mat := a.factor t • a.gen.mat
  surj v := by
    obtain ⟨u, hu⟩ := a.gen.surj ((a.factor t)⁻¹ • v)
    exact ⟨u, by rw [smul_mulVec, hu, smul_inv_smul₀ (a.factor_ne t)]⟩

lemma player_apply (t : ℝ) (x : X) (p : a.gen.portLayout.port) :
    (a.player t).mat x p = a.factor t * a.gen.mat x p := rfl

/-- Uniform arithmetic, norm and price control. -/
structure Gem [Fintype X] (a : Tile X) : Prop where
  uniform : a.Uniform
  eu : ThermalPrice.eu (ThermalPrice.vec a.gen.mat) ^ 2 = Fintype.card X
  vol (b : VolumeData) : a.gen.vol b + a.pay = 0

end Tile

/-- Common pace data (scale and ultrafilter) and hub side. -/
structure Season (ι : Type) extends Pace ι where
  side : ι → Side

variable {ι : Type}

abbrev Season.thermalScale (s : Season ι) : ThermalScale ι where
  U := s.U
  eps := s.eps
  eps_pos := s.eps_pos
  eps_lim := s.eps_zero
  temp := s.eps
  temp_pos := s.eps_pos
  temp_le _ := le_rfl

/-- A family of thermal prices, possibly at lower temperature
and/or after reindexing. -/
structure Model (s : Season ι) where
  κ : Type
  W : Env κ
  ix : κ → ι
  eps (j) : W.eps j = s.eps (ix j)
  side (j) : W.side j = s.side (ix j)
  follows : Tendsto ix W.U s.U

namespace Season
variable (s : Season ι)

/-- Model at full temperature and without change of index. -/
abbrev live (p : ∀ i, ThermalPrice.Thermal (s.eps i)) : Model s where
  κ := ι
  W := {
    toPace := s.toPace
    t := s.eps
    price := p
    side := s.side
    t_le := fun _ => le_rfl }
  ix := id
  eps _ := rfl
  side _ := rfl
  follows := tendsto_id

end Season

variable {s : Season ι}

namespace Model
variable (m : Model s)

/-- Reindex a register. -/
abbrev post (X : ThermalReg s.thermalScale) : ThermalReg m.W.thermalScale where
  idx j := X (m.ix j)

theorem mild {f : ι → ℝ} (h : s.Mild f) : m.W.Mild (fun j => f (m.ix j)) := by
  intro r hr c hc
  simp_rw [m.eps]
  exact m.follows.eventually (h r hr c hc)

theorem mild_div {f : ι → ℝ} (h : s.Mild (fun i => f i / s.eps i)) :
    m.W.Mild (fun j => f (m.ix j) / m.W.eps j) := by
  simp_rw [m.eps]
  exact m.mild h

theorem hasRate {X : ThermalReg s.thermalScale} {c : ℝ} (h : X.HasRate c) : (m.post X).HasRate c := by
  change Tendsto (fun j => m.W.eps j ^ 2 * Real.log _) _ _
  simp_rw [m.eps]
  exact Tendsto.comp (g := fun i => s.eps i ^ 2 * Real.log (X.dim i)) h m.follows

theorem warm {X : ThermalReg s.thermalScale} (h : X.Warm) : (m.post X).Warm :=
  (m.hasRate h.hasRate).warm fun _ => h.dyadic _

theorem post_rate {X : ThermalReg s.thermalScale} (h : X.Warm) : (m.post X).rate = X.rate :=
  (m.hasRate h.hasRate).rate

end Model

/-- Tile family obeying radius bound. -/
structure Series (s : Season ι) (X : ThermalReg s.thermalScale) where
  tile : ∀ i, Tile (X i)
  rad : s.Mild (fun i => (tile i).rad / s.eps i)

variable {X Y : ThermalReg s.thermalScale}

namespace Series
variable (a : Series s X)

lemma ext' {a b : Series s X} (h : ∀ i, a.tile i = b.tile i) : a = b := by
  cases a; cases b; congr; exact funext h

abbrev rep (m : Model s) : Rep m.W (m.post X).bulk (m.post X) :=
  .ofGen _ (fun j => (a.tile (m.ix j)).player (m.W.t j))
    (by simpa [div_self ((m.post X).dim_pos _).ne'] using m.W.mild_const 1)
    (m.mild_div a.rad)

def lat (m : Model s) : Floor m.W (m.post X) := (a.rep m).lat

abbrev relabel (e : ∀ i, X i ≃ Y i) : Series s Y :=
  ⟨fun i => (a.tile i).rows (e i).symm, a.rad⟩

abbrev wing (c : ∀ i, Config (X i)) : Series s X :=
  ⟨fun i => (a.tile i).wing (c i), a.rad⟩

abbrev prod (b : Series s Y) : Series s ((GateSystem.pair X Y)) :=
  ⟨fun i => (a.tile i).prod (b.tile i), by
    refine (a.rad.max b.rad).of_le (fun i => ?_)
    rw [max_div_div_right (s.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PortLayout.rad_prod_le ..) (s.eps_pos i).le⟩

abbrev wire (X : ThermalReg s.thermalScale) (a : ℝ) : Series s X :=
  ⟨fun i => Tile.wire (X i) (a * s.eps i), by
    refine (s.mild_const |a|).of_le (fun i => (div_le_iff₀ (s.eps_pos i)).mpr ?_)
    apply (PortLayout.rad_atom_le ..).trans
    rw [abs_mul, abs_of_pos (s.eps_pos i)]⟩

abbrev signed (c : ∀ i, Config (X i)) (a b : ℝ) : Series s X :=
  ⟨fun i => Tile.signed (c i) (a * s.eps i) (b * s.eps i), by
    refine (s.mild_const (max |a| |b|)).of_le (fun i => (div_le_iff₀ (s.eps_pos i)).mpr ?_)
    rw [max_mul_of_nonneg _ _ (s.eps_pos i).le]
    unfold Tile.signed
    split
    · apply (PortLayout.rad_prod_le ..).trans
      apply max_le_max
      · apply (PortLayout.rad_atom_le ..).trans; rw [abs_mul, abs_of_pos (s.eps_pos i)]
      · apply (PortLayout.rad_atom_le ..).trans; rw [abs_mul, abs_of_pos (s.eps_pos i)]
    · rw [max_comm]
      apply (PortLayout.rad_prod_le ..).trans
      apply max_le_max
      · apply (PortLayout.rad_atom_le ..).trans; rw [abs_mul, abs_of_pos (s.eps_pos i)]
      · apply (PortLayout.rad_atom_le ..).trans; rw [abs_mul, abs_of_pos (s.eps_pos i)]⟩

end Series

open ShiftedLattice
section
variable [Sound]

/-- Qualification: signed templates land in the metric component.
This is checked first in cold models (via interpolation between
wires), then in warm models by contraction of calls. -/
structure Model.OK (m : Model s) : Prop where
  signed {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) (a b : ℝ) :
    Same (origin m.W (m.post X)) ((Series.signed c a b).lat m)

structure Series.Safe (a : Series s X) : Prop where
  gem (i) : (a.tile i).Gem
  same (m : Model s) (hm : m.OK) : Same (origin m.W (m.post X)) (a.lat m)

/-- Tile families of good arithmetic behavior,
landing in the metric component in every qualified model. -/
structure Figure (s : Season ι) (X : ThermalReg s.thermalScale) extends Series s X where
  safe : toSeries.Safe

namespace Figure

variable (a : Figure s X)

lemma gem (i) : (a.tile i).Gem := a.safe.gem i

open Classical in
/-- Realization as a point of the space. Default value if not a
qualified model. -/
def pt (m : Model s) : Presentation.Space m.W (m.post X) :=
  if hm : m.OK then ⟨a.lat m, a.safe.same m hm⟩ else spaceO _ _

theorem val_pt (m : Model s) (hm : m.OK) : (a.pt m).val = a.lat m := by
  rw [pt, dite_eq_left hm]

lemma ext' {a b : Figure s X} (h : ∀ i, a.tile i = b.tile i) : a = b := by
  cases a; cases b; congr; exact Series.ext' h

end Figure

structure FramesAt (s : Season ι) : Prop where
  relabel {X Y : ThermalReg s.thermalScale} (a : Figure s X) (e : ∀ i, X i ≃ (Y : ThermalReg s.thermalScale) i) :
    (a.relabel e).Safe
  prod {X Y : ThermalReg s.thermalScale} (a : Figure s X) (b : Figure s Y) : (a.prod b.toSeries).Safe
  wing {X : ThermalReg s.thermalScale} (a : Figure s X) (c : ∀ i, Config (X i)) : (a.wing c).Safe
  wire {X : ThermalReg s.thermalScale} (hX : X.Warm) (a : ℝ) : (Series.wire X a).Safe
  signed {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) (a b : ℝ) :
    (Series.signed c a b).Safe

end

/-- Closure laws for figures. -/
class Frames : Prop where
  holds [Sound] {ι : Type} (s : Season ι) : FramesAt s

variable [Sound] [Frames]

namespace Figure

abbrev relabel (a : Figure s X) (e : ∀ i, X i ≃ Y i) : Figure s Y :=
  ⟨_, (Frames.holds s).relabel a e⟩

abbrev prod (a : Figure s X) (b : Figure s Y) : Figure s ((GateSystem.pair X Y)) :=
  ⟨_, (Frames.holds s).prod a b⟩

abbrev wing (a : Figure s X) (c : ∀ i, Config (X i)) : Figure s X :=
  ⟨_, (Frames.holds s).wing a c⟩

abbrev wire (hX : X.Warm) (a : ℝ) : Figure s X :=
  ⟨_, (Frames.holds s).wire hX a⟩

abbrev signed (hX : X.Warm) (c : ∀ i, Config (X i)) (a b : ℝ) : Figure s X :=
  ⟨_, (Frames.holds s).signed hX c a b⟩

abbrev west (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b u v : ℝ) : Figure s ((GateSystem.pair X X)) :=
  (signed hX c a u).prod (signed hX c b v)

abbrev east (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b u v : ℝ) : Figure s ((GateSystem.pair X X)) :=
  (west hX c a b v u).relabel (fun i => (c i).shear)

end Figure

end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.StableCore
section

/-!
# The classical core

With replica actions and readings, we construct a `StateSpace` with a `Transmission`.
Compatibility requirements wrapped in `Broadcast.Design`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT Raw Filter Topology

variable {B : Broadcast} {X Y Z W : Type}

namespace ReplicaSwap

variable (D : B.ReplicaSwap)

/-! ## The healthy stable core -/

def Good (x : B.Raw X) := Healthy x ∧ D.Stable x

theorem good_axis (X : Type) [Alphabet X] (t : ℝ) : D.Good (axis B X t) :=
  ⟨healthy_axis .., D.stable_axis ..⟩

theorem good_pack (x : B.Raw X) (y : B.Raw Y) : D.Good ((Wiring.pack x y)) ↔ D.Good x ∧ D.Good y := by
  rw [Good, healthy_pack, stable_pack]
  exact and_and_and_comm

def core : Subfamily B.Raw where
  carrier _ := {x | D.Good x}
  pack_mem hx hy := (D.good_pack ..).mpr ⟨hx, hy⟩
  run_mem e x h := ⟨(healthy_run e x).mpr h.1, h.2.act e⟩
  vac_mem :=
    (show vac (X := B.Raw) = axis B Unit 0 from @Subsingleton.elim (B.Raw Unit) _ _ _).symm ▸ D.good_axis Unit 0

instance : D.core.Round where
  closed _ := closed_healthy.inter D.stable_closed
  geo _ := geo_healthy.inter D.stable_geo
  wet _ u h := ⟨wet_healthy u (fun z => (h z).1), D.stable_wet u (fun z => (h z).2)⟩

def root (X : Type) [Alphabet X] (t : ℝ) : D.core.obj X :=
  ⟨axis B X t, D.good_axis X t⟩

theorem rooted [Alphabet X] (l : CAT.Line (D.core.obj X))
    (h : ∀ t, l t = D.root X t) (x : D.core.obj X) : x ∈ l.parallel := by
  have hl : l.map Subfamily.isometry_val = axis B X :=
    CAT.Line.ext fun t => congrArg (fun y => y.1) (h t)
  rw [← l.map_mem_parallel Subfamily.isometry_val, hl]
  exact x.2.1

def rotate (n : ℕ) (x : D.core.obj (X × Y)) : D.core.obj (X × Y) :=
  ⟨(D.turn n).press x.1, ((D.turn n).healthy_press _).mpr x.2.1, x.2.2.turn n⟩

theorem isometry_rotate (n : ℕ) : Isometry (D.rotate (X := X) (Y := Y) n) :=
  Isometry.of_dist_eq fun x y => (D.turn n).isometry_press.dist_eq x.1 y.1

theorem wet_rotate (n : ℕ) : WMap (D.rotate (X := X) (Y := Y) n) :=
  ⟨(D.isometry_rotate n).continuous, fun u v h =>
    Subtype.ext ((D.turn n).wet_press.map (Subfamily.loopMap u) (Subfamily.loopMap v)
      (fun z => congrArg (fun y => y.1) (h z)))⟩

theorem detect (x : D.core.obj (X × Y)) :
    Tendsto (fun n => D.rotate n x) atTop (𝓝 x) ↔
      ∃ a : D.core.obj X, ∃ b : D.core.obj Y, x = (Wiring.pack a b) := by
  rw [Subfamily.isometry_val.isEmbedding.tendsto_nhds_iff]
  refine x.2.2.detect.trans ?_
  constructor
  · rintro ⟨a, b, h⟩
    have hg : D.Good ((Wiring.pack a b)) := h ▸ x.2
    obtain ⟨ha, hb⟩ := (D.good_pack ..).mp hg
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext h⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a.1, b.1, rfl⟩

end ReplicaSwap

variable {ι : Type} {w : Presentation.ThermalScale ι}

/-- Ingredients of a state space with transmission. -/
structure Design (E : ThermalSystem w) (P : Pattern w) (B : Broadcast) where
  fold : B.ReplicaSwap
  link : Link E P B
  readout : Readout E P
  /-- Replica acts trivially on paired readings. -/
  fixed {X Y : Type} [Alphabet X] (f : X → Y) (n : ℕ)
      {b t : ℝ} (hb : b ≤ 0) (ht : 0 ≤ t) :
    (fold.fan n).push (link.early.symm (readout.read (Prod.map f f) b 0 t)) =
      link.early.symm (readout.read (Prod.map f f) b 0 t)
  /-- Turn is by a localized block gate. -/
  gate (X : Type) [Alphabet X] (n : ℕ) :
    ∃ g : (GateSystem.Gate (P.block X) (P.block X)),
      ∀ (Y : Type) [Alphabet Y] (x : B (X × Y)),
        link.act ((GateSystem.seq (invG (P.zip X Y)) (GateSystem.seq (GateSystem.par g idG) (P.zip X Y)))) x = (fold.turn n).push x

namespace Design

variable {E : ThermalSystem w} {P : Pattern w} (D : Design E P B)

/-! ## Readings in raw wires -/

section
variable [Alphabet X] {t : ℝ}

def arc (f : X → Y) (t : ℝ) (n : ℕ) : B X :=
  D.link.early.symm (D.readout.read f (-n) 0 t)

theorem arc_law {f : X → Y} {g : X → Z} (h : Refines f g) {s : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (n : ℕ) :
    dist (D.arc f s n) (D.arc g t n) ^ 2 =
      (s - t) ^ 2 * shannon g + s ^ 2 * (shannon f - shannon g) := by
  have h₀ : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
  rw [← D.link.dist_early_sq, arc, arc, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    D.readout.dist_read_read_sq h h₀ hs h₀ ht]
  ring

theorem arc_zero (f : X → Y) (n : ℕ) : D.arc f 0 n = B.ghz X (-n) 0 := by
  have h₀ : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
  rw [arc, D.readout.read_diag f h₀, ← D.link.early_ghz X h₀, Equiv.symm_apply_apply]

theorem exists_point (f : X → Y) (t : ℝ) :
    ∃ x, 0 ≤ t → Lim (D.arc f t) x := by
  by_cases ht : 0 ≤ t
  · suffices ∃ x, Lim (D.arc f t) x by exact ⟨this.choose, fun _ => this.choose_spec⟩
    refine Raw.exists_lim ⟨√(t ^ 2 * shannon f),
      Eventually.of_forall fun n => Real.le_sqrt_of_sq_le ?_⟩
    dsimp only
    rw [← D.arc_zero f, D.arc_law (.refl f) ht le_rfl]
    exact le_of_eq (by ring)
  · exact ⟨axis B X 0, fun h => (ht h).elim⟩

def point (f : X → Y) (t : ℝ) : B.Raw X := (D.exists_point f t).choose

theorem lim_point (f : X → Y) (ht : 0 ≤ t) : Lim (D.arc f t) (D.point f t) :=
  (D.exists_point f t).choose_spec ht

theorem point_law {f : X → Y} {g : X → Z} (h : Refines f g) {s : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    dist (D.point f s) (D.point g t) ^ 2 =
      (s - t) ^ 2 * shannon g + s ^ 2 * (shannon f - shannon g) :=
  tendsto_nhds_unique (((D.lim_point f hs).dist (D.lim_point g ht)).pow 2)
    (tendsto_const_nhds.congr fun n => (D.arc_law h hs ht n).symm)

theorem point_zero (f : X → Y) : D.point f 0 = axis B X 0 :=
  (D.lim_point f le_rfl).eq (lim_axis ..) (D.arc_zero f)

theorem point_pair [Alphabet Z] (f : X → Y) (g : Z → W) (ht : 0 ≤ t) :
    D.point (Prod.map f g) t = (Wiring.pack (D.point f t) (D.point g t)) := by
  refine (D.lim_point _ ht).eq ((D.lim_point _ ht).pack (D.lim_point _ ht)) fun n => ?_
  apply D.link.early.injective
  simp only [Link.early_pack, arc, Equiv.apply_symm_apply]
  exact D.readout.read_pair _ _ (neg_nonpos.mpr (Nat.cast_nonneg n)) ht

theorem run_point [Alphabet Y] (e : X ≃ Y) (f : X → Z) (ht : 0 ≤ t) :
    run e (D.point f t) = D.point (f ∘ e.symm) t := by
  refine ((D.lim_point _ ht).run e).eq (D.lim_point _ ht) fun n => ?_
  apply D.link.early.injective
  simp only [Link.early_run, arc, Equiv.apply_symm_apply]
  exact D.readout.run_read _ _ (neg_nonpos.mpr (Nat.cast_nonneg n)) ht

theorem dist_point_axis (f : X → Y) (ht : 0 ≤ t) (s : ℝ) :
    dist (D.point f t) (axis B X s) ^ 2 =
      (t - s) ^ 2 * shannon f + (0 - s) ^ 2 * (width X - shannon f) := by
  refine tendsto_nhds_unique (((D.lim_point _ ht).dist (lim_axis ..)).pow 2)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_bottom s] with n hs
  rw [← D.link.dist_early_sq, D.link.early_ghz X hs, arc, Equiv.apply_symm_apply]
  exact (D.readout.dist_read_ghz_sq _ (neg_nonpos.mpr (Nat.cast_nonneg n)) ht hs).symm

theorem point_id (ht : 0 ≤ t) : D.point (@id X) t = axis B X t := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, D.dist_point_axis _ ht, shannon_id]
  ring

open scoped NNReal in
theorem healthy_point (f : X → Y) (ht : 0 ≤ t) : Healthy (D.point f t) := by
  refine tendsto_nhds_unique
    (((axis B X).pos.tendsto_sq (D.point f t)).add ((axis B X).neg.tendsto_sq (D.point f t))) ?_
  have hs : Tendsto (fun s : ℝ≥0 => (s : ℝ)) atTop atTop := NNReal.map_coe_atTop.le
  refine (tendsto_const_nhds (x := t ^ 2 * shannon f) |>.div_atTop hs).congr fun s => ?_
  rw [CAT.Line.pos_apply, CAT.Line.neg_apply, D.dist_point_axis _ ht, D.dist_point_axis _ ht,
    CAT.Line.pos_speed, CAT.Line.neg_speed, axis_speed, mul_pow, Real.sq_sqrt (width_nonneg _)]
  ring

theorem stable_point (f : X → Y) (ht : 0 ≤ t) : D.fold.Stable (D.point f t) := by
  rw [ReplicaSwap.Stable, ← D.point_pair f f ht]
  refine tendsto_const_nhds.congr fun n => Eq.symm ?_
  have h := D.lim_point (Prod.map f f) ht
  exact (h.press _).eq h (fun m => D.fixed f n (neg_nonpos.mpr (Nat.cast_nonneg m)) ht)

/-! ## Assembly -/

def reading (f : X → Y) (t : ℝ) : D.fold.core.obj X :=
  ⟨D.point f (max 0 t), D.healthy_point f (le_max_left ..), D.stable_point f (le_max_left ..)⟩

theorem val_reading (f : X → Y) (ht : 0 ≤ t) : (D.reading f t).1 = D.point f t := by
  change D.point f (max 0 t) = _
  rw [max_eq_right ht]

end

def arena : StateSpace where
  S := D.fold.core.obj
  alphabet x := x.1.alphabet
  anchor := D.fold.root
  dist_anchor_sq X _ s t := by
    change dist (axis B X s) (axis B X t) ^ 2 = _
    rw [CAT.Line.dist_eq, axis_speed, mul_pow, Real.sq_sqrt (width_nonneg _), Real.dist_eq, sq_abs]
  anchor_prod X Y _ _ t := Subtype.ext (congrArg (fun l : CAT.Line _ => l t) (axis_prod B X Y))
  run_anchor e t := Subtype.ext (run_axis B e t)
  healthy := D.fold.rooted
  read := D.reading
  dist_read_sq f _ _ hs ht := by
    rw [← Subfamily.isometry_val.dist_eq, D.val_reading _ hs, D.val_reading _ ht,
      D.point_law (.refl f) hs ht]
    ring
  read_zero f := Subtype.ext ((D.val_reading f le_rfl).trans (D.point_zero f))
  read_id _ _ _ ht := Subtype.ext ((D.val_reading _ ht).trans (D.point_id ht))
  read_pair f g _ ht := Subtype.ext (by
    rw [Subfamily.val_pack, D.val_reading _ ht, D.val_reading _ ht, D.val_reading _ ht,
      D.point_pair f g ht])
  run_read e f _ ht := Subtype.ext (by
    rw [Subfamily.val_run, D.val_reading _ ht, D.val_reading _ ht, D.run_point e f ht])
  dist_read_of_refines h _ ht := by
    rw [← Subfamily.isometry_val.dist_eq, D.val_reading _ ht, D.val_reading _ ht,
      D.point_law h ht ht]
    ring
  flipPair := D.fold.rotate
  isometry_flipPair := D.fold.isometry_rotate
  wMap_flipPair := D.fold.wet_rotate
  flipPair_pack n x z := Subtype.ext (D.fold.turn_press_join x.1 z.1 n)
  tendsto_flipPair_iff := D.fold.detect

def transmission : Transmission E P B D.arena where
  toLink := D.link
  put x := late x.1
  isometry_put := isometry_late.comp Subfamily.isometry_val
  wMap_put := wMap_late.comp Subfamily.wMap_val
  put_pack x y := late_pack x.1 y.1
  put_run e x := late_run e x.1
  put_anchor X _ t := late_axis B X t
  lim_flipPair X _ n := by
    obtain ⟨g, hg⟩ := D.gate X n
    refine ⟨g, fun Y _ x _ h => ?_⟩
    have hx : Lim _ x.1 := h
    exact (hx.press (D.fold.turn n)).congr (Eventually.of_forall fun _ => (hg Y _).symm)

end Design
end OAI.NumberTheory.Transcendence.Schanuel.Broadcast

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.BlockActions
section

/-!
# Broadcasting to full blocks

We construct a Broadcast and Link by pulling back from the thermal engine
along the full-block model, given the readout for the displacement bound.
We then construct actions on the broadcast states by permuting blocks;
permutations can be specified on **words** (functions on the site set),
and there is no requirement that they come from an alphabet permutation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Presentation DyadicLimit

variable {ι : Type} {w : ThermalScale ι}

namespace Pattern

variable (P : Pattern w)

/-- Block unit. -/
def zipEmpty : (GateSystem.Gate unitR (P.block Unit)) :=
  MatrixIso.perm fun _ =>
    { toFun := fun _ _ => ()
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def model : Model (ThermalReg w) where
  c := √(Real.log P.k)
  pos := Real.sqrt_pos_of_pos P.log_pos
  obj := P.block
  map := P.embed
  zip := P.zip
  nil := P.zipEmpty
  map_id _ _ := by refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.leaf _ _ _) MatrixIso.perm_idG ?_; intros; rfl
  map_symm _ := by refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.stepInv
      (MatrixIso.PermTrace.leaf _ _ _)) ?_; intros; rfl
  map_trans _ _ := by refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.leaf _ _ _)) ?_; intros; rfl
  map_par _ _ := by refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _)
      (MatrixIso.PermTrace.leaf _ _ _)) (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepPar
      (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.leaf _ _ _)) (MatrixIso.PermTrace.leaf _ _ _)) ?_; intros; rfl
  map_swap _ _ _ _ := by refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _)
      (MatrixIso.PermTrace.leaf _ _ _)) (MatrixIso.PermTrace.stepSeq MatrixIso.perm_swapG
      (MatrixIso.PermTrace.leaf _ _ _)) ?_; intros; rfl
  map_assoc _ _ _ _ _ _ := by refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepPar
      (MatrixIso.PermTrace.leaf _ _ _) MatrixIso.perm_idG) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.leaf _ _ _))) (MatrixIso.PermTrace.stepSeq
      MatrixIso.perm_assocG (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepPar MatrixIso.perm_idG
      (MatrixIso.PermTrace.leaf _ _ _)) (MatrixIso.PermTrace.leaf _ _ _))) ?_; intros; rfl
  map_left _ _ := by refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepPar
      (MatrixIso.PermTrace.leaf _ _ _) MatrixIso.perm_idG) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.leaf _ _ _))) MatrixIso.perm_leftG ?_; intros; rfl
  map_right _ _ := by refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepPar
      MatrixIso.perm_idG (MatrixIso.PermTrace.leaf _ _ _)) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.leaf _ _ _))) MatrixIso.perm_rightG ?_; intros; rfl
  map_shuttle _ _ _ _ := by refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepPar
      (MatrixIso.PermTrace.leaf _ _ _) MatrixIso.perm_idG) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.leaf _ _ _))) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.stepSeq MatrixIso.perm_assocG (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.stepPar MatrixIso.perm_idG MatrixIso.perm_swapG) (MatrixIso.PermTrace.stepInv
      MatrixIso.perm_assocG))) (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepPar
      (MatrixIso.PermTrace.leaf _ _ _) MatrixIso.perm_idG) (MatrixIso.PermTrace.leaf _ _ _))) ?_; intros; rfl

theorem control (E : ThermalSystem w) {X Y : Type} [Alphabet X] [Alphabet Y]
    (f : X → Equiv.Perm Y) {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    run (P.embed (byKey f)) (run (P.zip X Y) ((Wiring.pack (P.ghz E X a b) (P.ghz E Y c d)))) =
      run (P.zip X Y) ((Wiring.pack (P.ghz E X a b) (P.ghz E Y c d))) := by
  let e i := (P.zipEquiv X Y i).trans
    ((P.embedEquiv (byKey f) i).trans (P.zipEquiv X Y i).symm)
  have h : (GateSystem.seq (P.zip X Y) (P.embed (byKey f))) = (GateSystem.seq (MatrixIso.perm e) (P.zip X Y)) := by
    refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _)
        (MatrixIso.PermTrace.leaf _ _ _)) (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _)
        (MatrixIso.PermTrace.leaf _ _ _)) ?_
    intros
    rfl
  rw [← run_seq, h, run_seq]
  exact congrArg _ (E.ghz_ctrl e (fun _ _ => rfl) (P.warm_block X) (P.warm_block Y)
    (P.kmul hac) (P.kmul hcd) (P.kmul hdb))

theorem model_dist (E : ThermalSystem w) {X : Type} (x y : P.model.St E.state X) :
    dist x y ^ 2 = dist x.val y.val ^ 2 * Real.log P.k := by
  rw [Model.dist_st, mul_comm, mul_pow]
  exact congrArg _ (Real.sq_sqrt P.log_pos.le)

def broadcast (E : ThermalSystem w) (R : Readout E P) : Broadcast where
  S := P.model.St E.state
  alphabet x := x.ok
  ghz X _ a b := ⟨P.ghz E X a b⟩
  dist_ghz_sq X _ _ _ _ _ hab hcd :=
    (P.model_dist E ..).trans (P.dist_ghz_sq E X hab hcd)
  ghz_prod X Y _ _ _ _ h := Model.St.ext (P.ghz_prod E X Y h)
  run_ghz e _ _ h := Model.St.ext (P.run_embed_ghz E e h)
  run_byKey_ghz f _ _ _ _ hac hcd hdb := Model.St.ext (P.control E f hac hcd hdb)
  dist_run_split_sq_le e _ _ _ hab hbc :=
    (P.model_dist E ..).trans_le (R.dist_run_split_sq_le e hab hbc)

def link (E : ThermalSystem w) (R : Readout E P) : Broadcast.Link E P (P.broadcast E R) where
  early := P.model.valEquiv E.state _
  dist_early _ _ := mul_comm _ _
  wMap_early := Model.wMap_val
  early_pack _ _ := rfl
  early_run _ _ := rfl
  early_ghz _ _ _ _ _ := rfl

/-! ## Word permutations -/

abbrev Shuffles (X : Type) :=
  ∀ i, Equiv.Perm (P.Sites i → X)

variable {P} {X Y : Type}

def parShuffles (f : P.Shuffles X) (g : P.Shuffles Y) : P.Shuffles (X × Y) := fun i =>
  let z : (P.Sites i → X × Y) ≃ (P.Sites i → X) × (P.Sites i → Y) :=
    Equiv.arrowProdEquivProdArrow ..
  z.trans (((f i).prodCongr (g i)).trans z.symm)

theorem parShuffles_apply (f : P.Shuffles X) (g : P.Shuffles Y)
    (i : ι) (z : P.Sites i → X × Y) (j : P.Sites i) :
    parShuffles f g i z j = (f i (Prod.fst ∘ z) j, g i (Prod.snd ∘ z) j) := rfl

def door [Alphabet X] (f : P.Shuffles X) : (GateSystem.Gate (P.block X) (P.block X)) :=
  MatrixIso.perm f

theorem door_par [Alphabet X] [Alphabet Y] (f : P.Shuffles X) (g : P.Shuffles Y) :
    door (parShuffles f g) = (GateSystem.seq (invG (P.zip X Y)) (GateSystem.seq (GateSystem.par (door f) (door g)) (P.zip X Y))) := by
  refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.stepInv (MatrixIso.PermTrace.leaf _ _ _)) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.stepPar (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.leaf _ _ _))
      (MatrixIso.PermTrace.leaf _ _ _))) ?_
  intros
  rfl

theorem door_refl (P : Pattern w) (X : Type) [Alphabet X] :
    door (P := P) (X := X) (fun _ => Equiv.refl _) = idG := by
  refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.leaf _ _ _) MatrixIso.perm_idG ?_
  intros
  rfl

def uniformShuffle (P : Pattern w) (e : X ≃ X) : P.Shuffles X := fun i =>
  Equiv.arrowCongr (Equiv.refl (P.Sites i)) e

theorem door_uniform [Alphabet X] (e : X ≃ X) :
    door (P.uniformShuffle e) = P.embed e := rfl

end Pattern

namespace Broadcast.Link

open Pattern Filter

variable {E : ThermalSystem w} {P : Pattern w} {B : Broadcast} (L : Link E P B)
  {X Y Z W : Type}

def button (f : P.Shuffles X) : B.IsometricAction X :=
  IsometricAction.extend fun [Alphabet X] => {
    push := L.act (door f)
    isometry := L.isometry_act _
    wet := L.wMap_act _
    fixed h := L.early.injective (by
      rw [early_act, L.early_ghz X h]
      exact P.run_perm_ghz E _ h)
  }

theorem push_def [Alphabet X] (f : P.Shuffles X) (x : B X) :
    (L.button f).push x = L.act (door f) x := rfl

theorem push_uniform (e : X ≃ X) (x : B X) :
    (L.button (P.uniformShuffle e)).push x = run e x := by
  let := B.alphabet x
  rw [push_def, door_uniform, act_embed]

theorem push_par (f : P.Shuffles X) (g : P.Shuffles Y) (x : B X) (y : B Y) :
    (L.button (parShuffles f g)).push ((Wiring.pack x y)) = (Wiring.pack ((L.button f).push x) ((L.button g).push y)) := by
  let := B.alphabet x
  let := B.alphabet y
  rw [push_def, push_def, push_def, door_par, act_par]

theorem push_run (f : P.Shuffles X) (g : P.Shuffles Y) (e : X ≃ Y)
    (h : ∀ i z, g i (e ∘ z) = e ∘ f i z) (x : B X) :
    (L.button g).push (run e x) = run e ((L.button f).push x) := by
  let := B.alphabet x
  let : Alphabet Y := Alphabet.of_equiv e
  have he : (GateSystem.seq (P.embed e) (door g)) = (GateSystem.seq (door f) (P.embed e)) := by
    refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _)
        (MatrixIso.PermTrace.leaf _ _ _)) (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _)
        (MatrixIso.PermTrace.leaf _ _ _)) ?_
    exact h
  rw [push_def, push_def, ← L.act_embed, ← L.act_embed, ← act_seq, he, act_seq]

theorem push_join (f : P.Shuffles (X × Y)) (g : P.Shuffles (Z × W))
    (u : P.Shuffles ((X × Z) × (Y × W)))
    (h : ∀ i z, u i (Equiv.prodProdProdComm X Y Z W ∘ z) =
      Equiv.prodProdProdComm X Y Z W ∘ parShuffles f g i z)
    (x : B (X × Y)) (y : B (Z × W)) :
    (L.button u).push (join x y) = join ((L.button f).push x) ((L.button g).push y) := by
  rw [join, L.push_run _ _ _ h, push_par, join]

theorem push_commutation (f g u v : P.Shuffles X)
    (h : ∀ᶠ i in (w.U : Filter ι), ∀ z, f i (g i z) = u i (v i z)) (x : B X) :
    (L.button f).push ((L.button g).push x) = (L.button u).push ((L.button v).push x) := by
  let := B.alphabet x
  apply L.early.injective
  simp only [push_def, ← act_seq, early_act]
  apply E.run_congr
  unfold door
  erw [MatrixIso.perm_seq, MatrixIso.perm_seq]
  filter_upwards [h] with i hi
  exact congrArg _ (Equiv.ext hi :
    ((g i).trans (f i) : P.block X i ≃ P.block X i) = (v i).trans (u i))

theorem fixed_read (R : Readout E P) [Alphabet X] (f : P.Shuffles X) (g : X → Y)
    (h : ∀ i z z', g ∘ z = g ∘ z' → g ∘ f i z = g ∘ f i z')
    {b t : ℝ} (hb : b ≤ 0) (ht : 0 ≤ t) :
    (L.button f).push (L.early.symm (R.read g b 0 t)) = L.early.symm (R.read g b 0 t) := by
  apply L.early.injective
  rw [push_def, early_act, Equiv.apply_symm_apply]
  exact R.invariant g f (fun i z z' hz => congrFun (h i z z' (funext hz))) hb ht

end Broadcast.Link
end OAI.NumberTheory.Transcendence.Schanuel

/-!
# Replicas as site bits

This supplies the replica operations of ReplicaSwap by actual permutations of the
sites. The outer copy index (Bool) and a site bit can be exchanged. This
is the fan. Turn just toggles a site bit (on one factor). The operations are
globally defined (identity for a bit out of range), satisfy the naturality
and product laws everywhere, and the switch and commutation identities
pointwise eventually for each relevant bit index.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Filter

variable {ι : Type} {w : Presentation.ThermalScale ι}

namespace DyadicLimit.SiteBits

open Pattern Broadcast

variable (P : Pattern w)

/-! ## Index permutations -/

def coord (i : ι) : P.Sites i ≃ (Fin (P.bits i) → Bool) :=
  Fintype.equivOfCardEq (by simp)

def toggled (n : ℕ) (i : ι) (j : P.Sites i) : P.Sites i :=
  if h : n < P.bits i then
    (coord P i).symm (Function.update (coord P i j) ⟨n, h⟩ (!(coord P i j ⟨n, h⟩)))
  else j

def spun (n : ℕ) (i : ι) (p : P.Sites i × Bool) : P.Sites i × Bool :=
  if h : n < P.bits i then
    ((coord P i).symm (Function.update (coord P i p.1) ⟨n, h⟩ p.2), coord P i p.1 ⟨n, h⟩)
  else p

lemma toggled_twice (n : ℕ) (i : ι) : Function.Involutive (toggled P n i) := by
  intro j
  by_cases h : n < P.bits i <;> simp [toggled, h, Function.update_idem]

lemma spun_twice (n : ℕ) (i : ι) : Function.Involutive (spun P n i) := by
  intro j
  by_cases h : n < P.bits i <;> simp [spun, h, Function.update_idem]

def step (n : ℕ) (i : ι) (p : P.Sites i × Bool) : P.Sites i × Bool :=
  (toggled P n i p.1, p.2)

lemma spun_not {n : ℕ} {i : ι} (h : n < P.bits i) (p : P.Sites i × Bool) :
    spun P n i (p.1, !p.2) = step P n i (spun P n i p) := by
  simp [step, spun, toggled, h, Function.update_idem]

lemma step_spun {m n : ℕ} {i : ι} (h : m ≠ n) (hm : m < P.bits i) (hn : n < P.bits i)
    (p : P.Sites i × Bool) :
    step P m i (spun P n i p) = spun P n i (step P m i p) := by
  have h' : (⟨m, hm⟩ : Fin (P.bits i)) ≠ ⟨n, hn⟩ := fun e => h (congrArg Fin.val e)
  simp only [step, spun, toggled, dite_eq_left hm, dite_eq_left hn, Equiv.apply_symm_apply,
    Function.update_of_ne h', Function.update_of_ne h'.symm, Function.update_comm h']

/-! ## Permutations of words -/

variable {P} {X Y : Type}

/-- View a paired word as recording the content of each cell. -/
def cell {S : Type} : (S → X × X) ≃ (S × Bool → X) :=
  (Equiv.arrowCongr (Equiv.refl S) (Equiv.boolArrowEquivProd X).symm).trans (Equiv.curry ..).symm

def fan (P : Pattern w) (n : ℕ) : P.Shuffles (X × X) := fun i =>
  cell.trans ((Equiv.arrowCongr (spun_twice P n i).toPerm (Equiv.refl X)).trans cell.symm)

def flip (P : Pattern w) (n : ℕ) : P.Shuffles X := fun i =>
  Equiv.arrowCongr (toggled_twice P n i).toPerm (Equiv.refl X)

def turn (P : Pattern w) (n : ℕ) : P.Shuffles (X × Y) :=
  parShuffles (flip P n) (fun _ => Equiv.refl _)

def double (P : Pattern w) (n : ℕ) : P.Shuffles ((X × Y) × (X × Y)) :=
  parShuffles (turn P n) (turn P n)

lemma cell_fan (n : ℕ) (i : ι) (z : P.Sites i → X × X) (p : P.Sites i × Bool) :
    cell (fan P n i z) p = cell z (spun P n i p) := by
  rw [fan, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

lemma cell_double (n : ℕ) (i : ι) (z : P.Sites i → (X × Y) × (X × Y))
    (p : P.Sites i × Bool) :
    cell (double P n i z) p = ((cell z (step P n i p)).1, (cell z p).2) := by
  rcases p with ⟨_, _|_⟩ <;> rfl

lemma cell_switch (i : ι) (z : P.Sites i → (X × Y) × (X × Y)) (p : P.Sites i × Bool) :
    cell (P.uniformShuffle (switch X Y) i z) p = ((cell z (p.1, !p.2)).1, (cell z p).2) := by
  rcases p with ⟨_, _|_⟩ <;> rfl

lemma cell_map {S : Type} (f : X → Y) (z : S → X × X) (p : S × Bool) :
    cell (Prod.map f f ∘ z) p = f (cell z p) := by
  rcases p with ⟨_, _|_⟩ <;> rfl

lemma fan_map (n : ℕ) (f : X → Y) (i : ι) (z : P.Sites i → X × X) :
    fan P n i (Prod.map f f ∘ z) = Prod.map f f ∘ fan P n i z := by
  apply cell.injective
  funext p
  rw [cell_fan, cell_map, cell_map, cell_fan]

lemma fan_weave (n : ℕ) (i : ι) (z : P.Sites i → (X × X) × (Y × Y)) :
    fan P n i (Equiv.prodProdProdComm X X Y Y ∘ z) =
      Equiv.prodProdProdComm X X Y Y ∘ parShuffles (fan P n) (fan P n) i z := by
  have h₁ := fan_map n Prod.fst i (Equiv.prodProdProdComm X X Y Y ∘ z)
  have h₂ := fan_map n Prod.snd i (Equiv.prodProdProdComm X X Y Y ∘ z)
  funext j
  exact (Equiv.prodProdProdComm X Y X Y).injective
    (Prod.ext (congrFun h₁.symm j) (congrFun h₂.symm j))

variable (P)

lemma fan_switch (n : ℕ) :
    ∀ᶠ i in (w.U : Filter ι), ∀ z : P.Sites i → (X × Y) × (X × Y),
      P.uniformShuffle (switch X Y) i (fan P n i z) = fan P n i (double P n i z) := by
  filter_upwards [P.tendsto_bits.eventually (eventually_gt_atTop n)] with i hn z
  apply cell.injective
  funext p
  rw [cell_switch, cell_fan, cell_fan, cell_fan, cell_double, spun_not P hn]

lemma fan_double {m n : ℕ} (h : m ≠ n) :
    ∀ᶠ i in (w.U : Filter ι), ∀ z : P.Sites i → (X × Y) × (X × Y),
      fan P n i (double P m i z) = double P m i (fan P n i z) := by
  filter_upwards [P.tendsto_bits.eventually (eventually_gt_atTop m),
    P.tendsto_bits.eventually (eventually_gt_atTop n)] with i hm hn z
  apply cell.injective
  funext p
  rw [cell_fan, cell_double, cell_double, cell_fan, cell_fan, step_spun P h hm hn]

/-! ## Assembly -/

variable {P} {E : ThermalSystem w} {B : Broadcast}

def fold (L : Link E P B) : B.ReplicaSwap where
  fan n := L.button (fan P n)
  turn n := L.button (turn P n)
  fan_run {X Y} e x n :=
    L.push_run (fan P n) (fan P n) (Equiv.prodCongr (show X ≃ Y from e) e)
      (fan_map (P := P) n (show X ≃ Y from e)) x
  fan_join x y n := L.push_join (fan P n) (fan P n) (fan P n) (fan_weave n) x y
  turn_join x z n := L.push_join (turn P n) (turn P n) (turn P n) (fun _ _ => rfl) x z
  switch_fan x n := by
    rw [← L.push_uniform, ← L.push_par]
    exact L.push_commutation _ _ _ _ (fan_switch P n) _
  fan_turn {_ _} x {m n} h := by
    rw [← L.push_par, ← double, L.push_commutation _ _ _ _ (fan_double P h)]
    exact (L.button _).isometry.dist_eq _ _

def design (L : Link E P B) (R : Readout E P) : Design E P B where
  fold := fold L
  link := L
  readout := R
  fixed f n _ _ hb ht := L.fixed_read R _ _ (fun i z z' h => by
    rw [← fan_map n f, ← fan_map n f, h]) hb ht
  gate X _ n := by
    refine ⟨door (flip P n), fun Y _ x => ?_⟩
    change _ = (L.button (turn P n)).push x
    rw [L.push_def, turn, door_par, door_refl]

end DyadicLimit.SiteBits

theorem TransmissionLaw.of_estimates (h : ReadoutLaw) : TransmissionLaw where
  exists_tr E P := by
    obtain ⟨R⟩ := h E P
    exact ⟨_, _, ⟨(DyadicLimit.SiteBits.design (P.link E R) R).transmission⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric
section

/-!
# Templates: geometry specification

Interface of the CAT and metric-geometry step (cold geometry based
on straightness; warming preserving the metric templates).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open ShiftedLattice Figure

variable {ι : Type} {s : Season ι}

section
variable [Sound] [Frames] [HasCellAction]

/-- Basic laws of the arithmetic figures in a model. -/
class Basic (m : Model s) : Prop where
  vol_pt {X : ThermalReg s.thermalScale} (p : Figure s X) : vol (p.pt m) = 0

  call_prod_right {X Y : ThermalReg s.thermalScale} (p p' : Figure s X) (q : Figure s Y) :
    call ((p.prod q).pt m) ((p'.prod q).pt m) = call (p.pt m) (p'.pt m)

  call_prod_left {X Y : ThermalReg s.thermalScale} (p : Figure s X) (q q' : Figure s Y) :
    call ((p.prod q).pt m) ((p.prod q').pt m) = call (q.pt m) (q'.pt m)

  call_relabel {X Y : ThermalReg s.thermalScale} (p q : Figure s X) (e : ∀ i, X i ≃ Y i) :
    call ((p.relabel e).pt m) ((q.relabel e).pt m) = call (p.pt m) (q.pt m)

  call_wing {X : ThermalReg s.thermalScale} (p q : Figure s X) (c : ∀ i, Config (X i)) :
    call ((p.wing c).pt m) ((q.wing c).pt m) = call (p.pt m) (q.pt m)

  pt_relabel_refl {X : ThermalReg s.thermalScale} (p : Figure s X) :
    (p.relabel (Y := X) (fun _ => .refl _)).pt m = p.pt m

  pt_relabel_trans {X Y Z : ThermalReg s.thermalScale} (p : Figure s X)
    (e : ∀ i, X i ≃ Y i) (f : ∀ i, Y i ≃ Z i) :
    ((p.relabel e).relabel f).pt m = (p.relabel (fun i => (e i).trans (f i))).pt m

  pt_relabel_prod {X X' Y Y' : ThermalReg s.thermalScale} (p : Figure s X) (q : Figure s Y)
    (e : ∀ i, X i ≃ X' i) (f : ∀ i, Y i ≃ Y' i) :
    ((p.prod q).relabel (fun i => (e i).prodCongr (f i))).pt m =
      ((p.relabel e).prod (q.relabel f)).pt m

  pt_swap {X Y : ThermalReg s.thermalScale} (p : Figure s X) (q : Figure s Y) :
    ((p.prod q).relabel (fun _ => .prodComm ..)).pt m = (q.prod p).pt m

  pt_assoc {X Y Z : ThermalReg s.thermalScale} (p : Figure s X) (q : Figure s Y) (r : Figure s Z) :
    (((p.prod q).prod r).relabel (fun _ => .prodAssoc ..)).pt m = (p.prod (q.prod r)).pt m

  pt_unit_right {X : ThermalReg s.thermalScale} (p : Figure s X) :
    ((p.prod (Figure.wire ThermalReg.warm_unit 0)).relabel (fun _ => .prodPUnit ..)).pt m = p.pt m

  pt_signed_le {X : ThermalReg s.thermalScale} (hX : X.Warm) (c d : ∀ i, Config (X i))
    {a b : ℝ} (h : a ≤ b) :
    (signed hX c a b).pt m = (signed hX d a b).pt m

  pt_wing_signed {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b : ℝ) :
    ((signed hX c a b).wing c).pt m = (signed hX c b a).pt m

  pt_relabel_signed {X Y : ThermalReg s.thermalScale} (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))
    (e : ∀ i, X i ≃ Y i) {a b : ℝ} (h : a ≤ b) :
    ((signed hX c a b).relabel e).pt m = (signed hY d a b).pt m

  exists_signed_relabel {X Y : ThermalReg s.thermalScale} (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i)) (h : ∀ i, (c i).n = (d i).n) :
    ∃ e, ∀ a b, ((signed hX c a b).relabel e).pt m = (signed hY d a b).pt m

  pt_prod_signed {X Y : ThermalReg s.thermalScale} (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i)) (a b : ℝ) :
    ((signed hX c a b).prod (signed hY d a b)).pt m =
      (signed (hX.pair hY) (fun i => (c i).prod (d i)) a b).pt m

  pt_signed_diag {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) (a : ℝ) :
    (signed hX c a a).pt m = (Figure.wire hX a).pt m

  pt_signed_zero {X : ThermalReg s.thermalScale} (hX : X.Warm) (h : X.rate = 0)
    (c : ∀ i, Config (X i)) (a b : ℝ) :
    (signed hX c a b).pt m = spaceO _ _

  call_signed_decay {X : ThermalReg s.thermalScale} (hX : X.Warm)
    (c : ∀ i, Config (X i)) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    call (spaceO _ _) ((signed hX c a b).pt m) t ≤
      let d := Real.sqrt (X.rate / 2 * (a^2 + b^2))
      2 * d * Real.exp (-t / d)

  pt_wire_zero {X : ThermalReg s.thermalScale} (hX : X.Warm) :
    (Figure.wire hX 0).pt m = spaceO _ _

  small_wire {X : ThermalReg s.thermalScale} (hX : X.Warm) (a : ℝ) :
    ((Figure.wire hX a).pt m).val.Small

  pt_cell_prod {X Y : ThermalReg s.thermalScale} {p : Figure s X} {q : Figure s Y}
    {x : Cell m.W (m.post X)} {y : Cell m.W (m.post Y)}
    (hx : p.pt m = x.point) (hy : q.pt m = y.point) :
    (p.prod q).pt m = ((Wiring.pack x y)).point

  pt_cell_relabel {X Y : ThermalReg s.thermalScale} {p : Figure s X} {x : Cell m.W (m.post X)}
    (hx : p.pt m = x.point) (e : ∀ i, X i ≃ Y i) :
    (p.relabel e).pt m = (run (MatrixIso.perm (fun j => e (m.ix j)) : (GateSystem.Gate (m.post X) (m.post Y))) x).point

  pt_cell_wing {X : ThermalReg s.thermalScale} {p : Figure s X} {x : Cell m.W (m.post X)}
    (hx : p.pt m = x.point) (c : ∀ i, Config (X i)) :
    (p.wing c).pt m = (run (GHZ.wing (m.post X) (fun j => c (m.ix j))) x).point

  pt_cell_prod_wing {X Y : ThermalReg s.thermalScale} {p : Figure s X} {q : Figure s Y}
    {x : Cell m.W (m.post ((GateSystem.pair X Y)))} (hx : (p.prod q).pt m = x.point)
    (c : ∀ i, Config (Y i)) :
    (p.prod (q.wing c)).pt m =
      (run ((GateSystem.par ((idG : (GateSystem.Gate (m.post X) (m.post X)))) (GHZ.wing (m.post Y) (fun j => c (m.ix j))))) x).point

section
variable {A B : Type*} [Lattice A] [Lattice B] [Book A] [Book B]
  [MetricSpace A] [MetricSpace B] [Priced A] [Priced B] {a a' : A} {b b' : B}

omit [Sound] [Frames] [HasCellAction] in
lemma dist_le_of_call (h : call a a' ≤ call b b') (h' : call a' a ≤ call b' b) :
    dist a a' ≤ dist b b' := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [Priced.dist_sq, Priced.dist_sq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact MeasureTheory.integral_mono
    ((integrable_call ..).integrable.add (integrable_call ..))
    ((integrable_call ..).integrable.add (integrable_call ..))
    (fun t => add_le_add (h t) (h' t))

omit [Sound] [Frames] [HasCellAction] in
lemma dist_eq_of_call (h : call a a' = call b b') (h' : call a' a = call b' b) :
    dist a a' = dist b b' :=
  le_antisymm (dist_le_of_call h.le h'.le) (dist_le_of_call h.ge h'.ge)
end

namespace Basic
variable {X Y : ThermalReg s.thermalScale} {m : Model s} [Basic m]

lemma dist_prod_right (p p' : Figure s X) (q : Figure s Y) :
    dist ((p.prod q).pt m) ((p'.prod q).pt m) = dist (p.pt m) (p'.pt m) :=
  dist_eq_of_call (call_prod_right ..) (call_prod_right ..)

lemma dist_prod_left (p : Figure s X) (q q' : Figure s Y) :
    dist ((p.prod q).pt m) ((p.prod q').pt m) = dist (q.pt m) (q'.pt m) :=
  dist_eq_of_call (call_prod_left ..) (call_prod_left ..)

lemma dist_relabel (p q : Figure s X) (e : ∀ i, X i ≃ Y i) :
    dist ((p.relabel e).pt m) ((q.relabel e).pt m) = dist (p.pt m) (q.pt m) :=
  dist_eq_of_call (call_relabel ..) (call_relabel ..)

lemma dist_wing (p q : Figure s X) (c : ∀ i, Config (X i)) :
    dist ((p.wing c).pt m) ((q.wing c).pt m) = dist (p.pt m) (q.pt m) :=
  dist_eq_of_call (call_wing ..) (call_wing ..)

lemma prod_congr {p p' : Figure s X} {q q' : Figure s Y}
    (ha : p.pt m = p'.pt m) (hb : q.pt m = q'.pt m) :
    (p.prod q).pt m = (p'.prod q').pt m := by
  trans (p'.prod q).pt m
  · rw [← dist_eq_zero, dist_prod_right, ha, dist_self]
  · rw [← dist_eq_zero, dist_prod_left, hb, dist_self]

lemma relabel_congr {p q : Figure s X} (h : p.pt m = q.pt m) (e : ∀ i, X i ≃ Y i) :
    (p.relabel e).pt m = (q.relabel e).pt m := by
  rw [← dist_eq_zero, dist_relabel, h, dist_self]

end Basic
end

open scoped unitInterval

/-- Chord symbol on real coordinates. -/
def ray (x y : ℝ) (p : I) := (1-(p:ℝ)) * x + p * y

section
variable [Sound] [Frames]

/-- Two-register chart (for a ≤ b). -/
def Figure.chart {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b u v : ℝ) : Figure s ((GateSystem.pair X X)) :=
  if u ≤ v then west hX c a b u v else east hX c a b u v

variable (m : Model s)

/-- Distance comparison for all figures. -/
def DistanceContracts (n : Model s) : Prop :=
  ∀ {X} (p q : Figure s X), dist (p.pt n) (q.pt n) ≤ dist (p.pt m) (q.pt m)

def WireMetric : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (a b : ℝ),
    dist ((Figure.wire hX a).pt m) ((Figure.wire hX b).pt m) ^ 2 =
      X.rate * (a - b) ^ 2

def Axial : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b b' : ℝ),
    dist ((signed hX c a b).pt m) ((signed hX c a b').pt m) ^ 2 =
      X.rate / 2 * (b - b') ^ 2

/-- A control instance. -/
def Control : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (e : ∀ i, (X i × X i) ≃ (X i × X i)),
    (∀ i p, (e i p).2 = p.2) →
    ((west hX c 0 0 0 1).relabel e).pt m = (west hX c 0 0 0 1).pt m

structure Tie : Prop where
  tie {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    {a b : ℝ} (h : a ≤ b) (u : ℝ) :
    (west hX c a b u u).pt m = (east hX c a b u u).pt m

/-- Lines in charts give chords. -/
structure Straight : Prop extends Tie m where
  chord_signed {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b a' b' : ℝ) (p : I) :
    CAT.chord ((signed hX c a b).pt m) ((signed hX c a' b').pt m) p =
      (signed hX c (ray a a' p) (ray b b' p)).pt m

  chord_chart {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') (u v u' v' : ℝ) (p : I) :
    CAT.chord ((chart hX c a b u v).pt m) ((chart hX c a' b' u' v').pt m) p =
      (chart hX c (ray a a' p) (ray b b' p) (ray u u' p) (ray v v' p)).pt m

/-- Single plane metric. -/
structure Surface : Prop where
  dist_signed_sq {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b a' b' : ℝ) :
    dist ((signed hX c a b).pt m) ((signed hX c a' b').pt m) ^ 2 =
      X.rate / 2 * ((a - a') ^ 2 + (b - b') ^ 2)

variable [HasCellAction]

/-- Membership and centering, in this model. -/
def Core {X : ThermalReg s.thermalScale} (p : Figure s X) : Prop :=
  ∃ x : Cell m.W (m.post X), p.pt m = x.point ∧ Balanced (cellO _ _) x

/-- The template metric conclusions. -/
structure Ridge : Prop extends Straight m, Surface m where
  dist_chart_sq {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') (u v u' v' : ℝ) :
    dist ((chart hX c a b u v).pt m) ((chart hX c a' b' u' v').pt m) ^ 2 =
      X.rate / 2 * ((a - a') ^ 2 + (b - b') ^ 2 + (u - u') ^ 2 + (v - v') ^ 2)

  signed_core {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b : ℝ) : Core m (signed hX c a b)

end

/-- Cold geometry and its warming step. -/
class MetricLaw : Prop where
  cold [Sound] [Frames] [HasCellAction]
    {ι : Type} {s : Season ι} {m : Model s} [Basic m] :
    Straight m → WireMetric m → Ridge m

  warm [Sound] [Frames] [HasCellAction]
    {ι : Type} {s : Season ι} {m n : Model s} [Basic m] [Basic n] :
    Ridge m → DistanceContracts m n → Axial n → Control n → Ridge n

end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Probes
section

/-!
# Probe agreement to width selection

The arithmetic input is a system of cold models, with exact ridge
geometry, contracting to each model formed from thermal samples.
The probes measure absolute discrepancies between model call prices,
testing pairs of signed tiles in one axial direction. Asymptotic
agreement *in mean* is amplified to a high-mass selection with full
axial agreement in the limit.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor Tensor.Flat Places ShiftedLattice Figure

variable {ι : Type} {s : Season ι} {v : Profile}

/-- Family of samples at full temperature. -/
abbrev Batch (s : Season ι) (v : Profile) : Type _ := ∀ i, Sample v (s.eps i)

/-- Live model for a batch of samples. -/
def Season.warm (s : Season ι) (a : Batch s v) : Model s :=
  s.live fun i => (a i).P

section
variable [Sound] [Frames] [HasCellAction]

structure Gauge (v : Profile) where
  cold {ι : Type} (s : Season ι) : Model s
  basic_cold {ι : Type} (s : Season ι) : Basic (cold s)
  ridge {ι : Type} (s : Season ι) : Ridge (cold s)
  basic_warm {ι : Type} (s : Season ι) (a : Batch s v) : Basic (s.warm a)
  contracts {ι : Type} (s : Season ι) (a : Batch s v) : DistanceContracts (cold s) (s.warm a)

  /-- Signed error in call prices, for two tiles in an axial direction. -/
  error {t : ℝ} (u : Sample v t) (side : Side) {X : Type} [Fintype X] [Nonempty X]
    (c : Config X) (x y y' r : ℝ) : ℝ

  detects {ι : Type} (s : Season ι) (a : Batch s v) {X : ThermalReg s.thermalScale} (hX : X.Warm)
    (c : ∀ i, Config (X i)) (x y y' r : ℝ) :
    let f := signed hX c x y
    let g := signed hX c x y'
    Tendsto (fun i => error (a i) (s.side i) (c i) x y y' r) s.U (𝓝 (
      call (f.pt (cold s)) (g.pt (cold s)) r -
      call (f.pt (s.warm a)) (g.pt (s.warm a)) r))

  agrees {ι : Type} (s : Season ι) {μ : ι → Law} (b : ∀ i, JointMean (μ i) v (s.eps i))
    {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) (x y y' r : ℝ) :
    Tendsto (fun i => (b i).arch fun u => min 1 |error u (s.side i) (c i) x y y' r|) s.U (𝓝 0)

structure Pick (v : Profile) where
  good (t : ℝ) : Set (Sample v t)
  mass {μ : Law} {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ b : JointMean μ v t, 1 - δ ≤ b.arch ((good t).indicator (fun _ => 1))
  axial {ι : Type} (s : Season ι) (a : Batch s v)
    (ha : ∀ᶠ i in (s.U : Filter ι), a i ∈ good (s.eps i)) :
    Axial (s.warm a)

end

def TestWidths : Prop :=
  ∀ [Sound] [Frames] [HasCellAction] {v : Profile}, Gauge v → Nonempty (Pick v)

end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Density
section

/-!
# Extending the axial metric from dense tests in temperature and rate

All signed intervals are contractions in their two real parameters.
Their distance, at fixed endpoints, also has a modulus of continuity
in the rate: add the excess bits and use contraction and triangle
inequality. This allows testing the axial metric countably.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Presentation Filter Topology Figure

variable [Sound] [Frames] {ι : Type} {s : Season ι} {X Y : ThermalReg s.thermalScale}

def plane (m : Model s) (hX : X.Warm) (c : ∀ i, Config (X i)) (p : ℝ × ℝ) :
    Space m.W (m.post X) :=
  (signed hX c p.1 p.2).pt m

def len (m : Model s) (hX : X.Warm) (c : ∀ i, Config (X i)) (p q : ℝ × ℝ) :=
  dist (plane m hX c p) (plane m hX c q)

/-- Flat model distance. -/
def model (r : ℝ) (p q : ℝ × ℝ) :=
  Real.sqrt (r / 2 * ((p.1 - q.1)^2 + (p.2 - q.2)^2))

variable {m n : Model s}

lemma len_eq_model (hm : Surface m)
    (hX : X.Warm) (c : ∀ i, Config (X i)) (p q : ℝ × ℝ) :
    len m hX c p q = model X.rate p q := by
  rw [model, ← hm.dist_signed_sq hX c, Real.sqrt_sq dist_nonneg]
  rfl

/-- All distance functions bounded by their model. -/
def Bound (m : Model s) : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) (p q : ℝ × ℝ),
    len m hX c p q ≤ model X.rate p q

lemma bound (hm : Surface m) (hn : DistanceContracts m n) : Bound n := by
  intro X hX c p q
  rw [← len_eq_model hm hX c]
  exact hn _ _

lemma Bound.continuous_plane (hm : Bound m) (hX : X.Warm) (c : ∀ i, Config (X i)) :
    Continuous (plane m hX c) := by
  rw [continuous_iff_continuousAt]
  intro q
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => hm hX c p q) ?_
  have h : Continuous (fun p => model X.rate p q) := by unfold model; fun_prop
  simpa [model] using h.tendsto q

variable [HasCellAction] [Basic m]

lemma len_eq (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))
    (h : ∀ i, (c i).n = (d i).n) (p q : ℝ × ℝ) :
    len m hX c p q = len m hY d p q := by
  obtain ⟨_, e⟩ := Basic.exists_signed_relabel (m := m) hX hY c d h
  unfold len plane
  rw [← e, ← e q.1, Basic.dist_relabel]

lemma Bound.tensor (hm : Bound m) (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))
    (p q : ℝ × ℝ) :
    dist (len m (hX.pair hY) (fun i => (c i).prod (d i)) p q) (len m hX c p q)
      ≤ model Y.rate p q := by
  apply le_trans _ (hm hY d p q)
  unfold len plane
  rw [Real.dist_eq, ← Basic.pt_prod_signed hX hY, ← Basic.pt_prod_signed hX hY]
  rw [← Basic.dist_prod_right (signed hX c _ _) _ (signed hY d q.1 q.2)]
  exact (abs_dist_sub_le ..).trans (Basic.dist_prod_left ..).le

lemma Bound.modulus (hm : Bound m) (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))
    (p q : ℝ × ℝ) :
    dist (len m hX c p q) (len m hY d p q)
      ≤ model (max (Y.rate - X.rate) 0) p q + model (max (X.rate - Y.rate) 0) p q := by
  obtain ⟨E, F, e, f, hE, hF, rE, rF, sizes⟩ := common hX hY c d
  rw [← rE, ← rF]
  refine (dist_triangle ..).trans <| add_le_add
    ((dist_comm _ _).le.trans (hm.tensor hX hE c e p q)) ?_
  rw [len_eq _ (hY.pair hF) _ (fun i => (d i).prod (f i)) sizes]
  exact hm.tensor hY hF d f p q

/-- Canonical register at a rational rate (clamped to ≥0). -/
abbrev standard (s : Season ι) (r : ℚ) : ThermalReg s.thermalScale :=
  post s.thermalScale fun i => tally (max (r : ℝ) 0) (s.eps i)

abbrev std (s : Season ι) (r : ℚ) (i : ι) : Config (standard s r i) := Config.bits _

omit [Sound] [Frames] [HasCellAction] in
lemma warm (s : Season ι) (r : ℚ) : (standard s r).Warm :=
  (rate_tally _ (le_max_right _ _)).warm

omit [Sound] [Frames] [HasCellAction] in
lemma rate_standard (s : Season ι) (r : ℚ) : (standard s r).rate = max (r : ℝ) 0 :=
  (rate_tally _ (le_max_right _ _)).hasRate.rate

lemma Bound.extend_width (hm : Bound m) (p q : ℝ × ℝ)
    (h : ∀ r : ℚ, len m (warm s r) (std s r) p q = model (standard s r).rate p q)
    (hX : X.Warm) (c : ∀ i, Config (X i)) :
    len m hX c p q = model X.rate p q := by
  have aux (r : ℝ) :
      dist (len m hX c p q) (model (max r 0) p q)
        ≤ model (max (max r 0 - X.rate) 0) p q + model (max (X.rate - max r 0) 0) p q := by
    induction r using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
    | hp =>
      unfold model
      exact isClosed_le (by fun_prop) (by fun_prop)
    | ih r =>
      rw [← rate_standard s r, ← h]
      exact hm.modulus _ _ _ _ _ _
  simpa [max_eq_left hX.nonneg, model] using aux X.rate

theorem Bound.axial (hm : Bound m)
    (h : ∀ r x y y' : ℚ, len m (warm s r) (std s r) (x, y) (x, y') =
      model (standard s r).rate (x, y) (x, y')) :
    Axial m := by
  intro X hX c
  refine Rat.denseRange_cast.induction_on₃ ?_ (fun x y y' => ?_)
  · have hp := hm.continuous_plane hX c
    apply isClosed_eq _ (by fun_prop)
    change Continuous (fun p : ℝ × ℝ × ℝ => len m hX c (p.1, p.2.1) (p.1, p.2.2) ^ 2)
    unfold len
    fun_prop
  · change len m hX c (x, y) (x, y') ^ 2 = _
    rw [hm.extend_width _ _ (fun r => h r x y y')]
    have hr := hX.nonneg
    rw [model, Real.sq_sqrt (by positivity)]
    simp

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.GaugeExistence
section

/-!
GaugeExistence hypothesis for template selection.
-/

section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

open Presentation Places Tensor Tensor.Flat

/-- For tight conic profiles admitting a source, there is a gauge
(cold models and arithmetic probe agreement), and all the batches of
warm samples give qualified models. -/
def GaugeExistence : Prop :=
  ∀ [Sound] [Frames] [HasCellAction] {v : Profile}, v.Tight → PeriodRelations.Score.Conic v →
    (∃ μ, Source v μ) → Nonempty (Gauge v) ∧
      (∀ {ι : Type} (s : Season ι) (a : Batch s v), (s.warm a).OK)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.AxialTests
section

/-!
# Testing axial agreement with high probability

Applies simultaneous concentration to gauge errors at the countably
many standard axial probes. Extends axial metric by continuity in
temperatures and widths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

namespace Width

open Places Tensor Tensor.Flat Filter Topology
open Presentation ShiftedLattice Figure

variable [Sound] [Frames] [HasCellAction] {v : Profile}

theorem pick (g : Gauge v) : Nonempty (Pick v) := by
  let f : Side × ℚ × ℚ × ℚ × ℚ × ℚ → (t : ℝ) → Sample v t → ℝ :=
    fun (side, r, x, y, y', k) t a =>
      g.error a side (Config.bits (tally (max (r : ℝ) 0) t)) x y y' k
  let : Finite Side :=
    Finite.of_surjective (fun b : Bool => if b then Side.east else Side.west)
      (by rintro (_|_); exact ⟨true, rfl⟩; exact ⟨false, rfl⟩)
  have hf : ∀ j, Soft v (fun _ => True) (f j) := by
    rintro ⟨side, r, x, y, y', k⟩ t ht ht0 μ _ b
    let s : Season ℕ := ⟨⟨_, t, ht, ht0⟩, fun _ => side⟩
    exact g.agrees s b (warm s r) (std s r) x y y' k
  obtain ⟨good, mass, ok⟩ := jointConcentration hf
  refine ⟨⟨good, fun {μ} {δ} hd => (mass δ hd).mono fun _ h => h μ trivial, ?_⟩⟩
  intro ι s a ha
  have := g.basic_warm s a
  have h := (g.ridge s).toSurface
  apply Bound.axial (bound h (g.contracts s a))
  intro r x
  let z (y : ℚ) := signed (warm s r) (std s r) x y
  have calls (y y' : ℚ) :
      call ((z y).pt (g.cold s)) ((z y').pt (g.cold s)) =
        call ((z y).pt (s.warm a)) ((z y').pt (s.warm a)) := by
    refine Rat.denseRange_cast.equalizer (continuous_call ..) (continuous_call ..)
      (funext fun k => ?_)
    refine sub_eq_zero.mp <| tendsto_nhds_unique
      (g.detects s a (warm s r) (std s r) x y y' k) ?_
    rw [Metric.tendsto_nhds]
    intro δ hd
    have he : Tendsto s.eps s.U (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨s.eps_zero, .of_forall s.eps_pos⟩
    filter_upwards [he.eventually (eventually_all.mpr fun side =>
      ok (side, r, x, y, y', k) δ hd), ha] with i hok hi
    rw [Real.dist_eq, sub_zero]
    exact hok (s.side i) (a i) hi
  intro y y'
  rw [← len_eq_model h (warm s r) (std s r)]
  exact (dist_eq_of_call (calls y y') (calls y' y)).symm

end Width

theorem TestWidths.of_estimates : TestWidths := fun g => Width.pick g

end OAI.NumberTheory.Transcendence.Schanuel.GHZ

end
end
end

end
