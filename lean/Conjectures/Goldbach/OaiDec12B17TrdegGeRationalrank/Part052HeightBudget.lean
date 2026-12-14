import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part109Transport
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part005SmallDivisors
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part010RadixEnumeration
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part024DiskExcursions
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part026PowerBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part028CalibratedStageProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part036PolylogShape

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.Basic
section

/-!
# Coordinate paths on a torus

The active coordinate set starts empty and gains each coordinate in order.
Afterward the path removes a distinguished coordinate `V` and, on the arc,
removes `W` as well. Inactive coordinates are set to zero in logarithmic
coordinates and to one in multiplicative coordinates.

Products of the assigned monoid elements describe transport along the path.
A change of coordinates at each active set telescopes in the path product.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths

open Finset

/-- A coordinate activation or one of the two distinguished removals. -/
inductive PathStep (Q : Type)
  | log (q : Q) (m : Finset Q)
  | v
  | w
  deriving DecidableEq, Fintype

variable {Q : Type}

/-- The unique coordinate that a step can change. -/
def PathStep.dir (V W : Q) : PathStep Q → Q
  | .log q _ => q
  | .v => V
  | .w => W

/-- Select the supplied value on each removal step and use zero on coordinate activations. -/
def PathStep.selectExceptional {A : Type*} [Zero A] (a b : A) : PathStep Q → A
  | .log _ _ => 0
  | .v => a
  | .w => b

/-- The second distinguished removal is available only on the arc. -/
def PathStep.Allowed (arc : Bool) (e : PathStep Q) : Prop := e = .w → arc = true

variable [DecidableEq Q] {A : Type*}

/-- Restrict additive coordinates to the active set by extending by zero. -/
def mask [Zero A] (m : Finset Q) (x : Q → A) (q : Q) : A :=
  if q ∈ m then x q else 0

/-- Restrict multiplicative coordinates to the active set by extending by one. -/
def maskOne [One A] (m : Finset Q) (x : Q → A) (q : Q) : A :=
  if q ∈ m then x q else 1

variable {G H : Type*} [Monoid G] [Monoid H]

/-- The ordered product for the activation of the coordinates in the list. -/
def coordinateProduct (g : PathStep Q → G) : List Q → G
  | [] => 1
  | q :: qs => g (.log q qs.toFinset) * coordinateProduct g qs

variable [Fintype Q] (V W : Q)

/-- The product through the removal of `V`, before the optional removal of `W`. -/
def prefixProduct (g : PathStep Q → G) : G :=
  g .v * coordinateProduct g univ.toList

def PathStep.src : PathStep Q → Finset Q
  | .log _ m => m
  | .v => univ
  | .w => univ.erase V

def PathStep.dst : PathStep Q → Finset Q
  | .log q m => insert q m
  | .v => univ.erase V
  | .w => (univ.erase V).erase W

lemma PathStep.mem_src_iff_mem_dst (e : PathStep Q) {q : Q} (h : q ≠ e.dir V W) :
    q ∈ e.src V ↔ q ∈ e.dst V W := by
  cases e <;> dsimp [dir] at h <;> simp [src, dst, h]

lemma PathStep.mask_eq [Zero A] (e : PathStep Q) (x : Q → A) {q : Q} (h : q ≠ e.dir V W) :
    mask (e.src V) x q = mask (e.dst V W) x q := by
  simp only [mask, e.mem_src_iff_mem_dst V W h]

lemma prefixProduct_mem (p : G → Prop) (one : p 1) (mul : ∀ a b, p a → p b → p (a * b))
    (g : PathStep Q → G) (ok : ∀ e, e ≠ .w → p (g e)) : p (prefixProduct g) := by
  suffices h : ∀ l, p (coordinateProduct g l) from mul _ _ (ok _ (by simp)) (h _)
  intro l
  induction l with
  | nil => exact one
  | cons q qs ih => exact mul _ _ (ok _ (by simp)) ih

lemma map_prefixProduct (f : G → H) (one : f 1 = 1) (mul : ∀ a b, f (a * b) = f a * f b)
    (g : PathStep Q → G) :
    f (prefixProduct g) = prefixProduct (fun e => f (g e)) := by
  unfold prefixProduct
  rw [mul]
  congr 1
  generalize (univ : Finset Q).toList = l
  induction l with
  | nil => exact one
  | cons q qs ih => rw [coordinateProduct, coordinateProduct, mul, ih]

lemma telescope_prefixProduct (g h : PathStep Q → G) (r : Finset Q → G)
    (rel : ∀ e, e ≠ .w → h e * r (e.src V) = r (e.dst V W) * g e) :
    prefixProduct h * r ∅ = r (univ.erase V) * prefixProduct g := by
  have step (l : List Q) :
      coordinateProduct h l * r ∅ = r l.toFinset * coordinateProduct g l := by
    induction l with
    | nil => simp [coordinateProduct]
    | cons q qs ih =>
      rw [coordinateProduct, coordinateProduct, mul_assoc, ih, ← mul_assoc, List.toFinset_cons]
      change h _ * r ((PathStep.log q qs.toFinset).src V) * _ = _
      rw [rel _ (by simp), mul_assoc]
      rfl
  unfold prefixProduct
  rw [mul_assoc, step, ← mul_assoc, toList_toFinset]
  change h _ * r (PathStep.v.src V) * _ = _
  rw [rel _ (by simp), mul_assoc]
  rfl

end OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.EndomorphismGroup
section

/-!
# The group of matrix endomorphisms

A presentation isomorphism from a register to itself is a family of
invertible matrices. Composition gives these isomorphisms a group structure,
and evaluation at an index is a homomorphism to the general linear group.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation Matrix

variable {ι : Type} {w : ThermalScale ι} {X : ThermalReg w}

scoped instance : Group ((GateSystem.Gate X X)) where
  mul g h := (GateSystem.seq h g)
  one := idG
  inv := invG
  mul_assoc g h j := (Circuit.seq_assoc j h g).symm
  one_mul := seq_id
  mul_one := id_seq
  inv_mul_cancel := self_seq_inv

lemma one_eq_idG : (1 : (GateSystem.Gate X X)) = idG := rfl
lemma mul_eq_seq (g h : (GateSystem.Gate X X)) : g * h = (GateSystem.seq h g) := rfl
lemma inv_eq_invG (g : (GateSystem.Gate X X)) : g⁻¹ = invG g := rfl

def evalGL (i : ι) : ((GateSystem.Gate X X)) →* GL (X i) ℂ where
  toFun g := ⟨g.mat i, g.back i, g.forward i, g.backward i⟩
  map_one' := rfl
  map_mul' _ _ := rfl

end OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.CoordinateHeights
section

/-!
# Heights of torus coordinates

A coordinatewise schedule bounds logarithmic heights of the unspecialized
torus inputs. The schedule records separately the bounds for the integer
coordinate and the denominator coordinate.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open Filter OAI.NumberTheory.Transcendence.Schanuel.Places

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

def premium (a : ℝ) : ThetaLimit n → ℝ
  | .j => 8 * a
  | .c => 1 - a / 2
  | _ => 0

/-- Raw arithmetic centers, leaving ramp off. -/
def Preset.raw (A : Preset B) (i : I) : ThetaLimit n → ℂ
  | .x j => P.b i j
  | .t => tc
  | .u => 1
  | .j => A.J i
  | .c => (B.D i : ℂ)⁻¹
  | .b | .v | .w => 2

/-- Envelope at a place. `r` pays for forwards coeffs and `b` for penalties.
This lets us say log^+(x) = 0 at a special p-adic place (r=0), while still
budgeting for log^+(1/x). -/
structure Envelope (A : Preset B) (i : I) (N : ℕ) (v : Place) (r b : ℝ) : Prop where
  nonneg : 0 ≤ r
  le : r ≤ b
  a : v.a ≤ r
  logN : |v.log N| ≤ r
  coeff (j h) : v.log ((B.X i j).coeff h) ≤ h * r
  upper (q) : v.log (A.raw i q) ≤ r * C.k i ^ premium C.a q
  lower (q) : -v.log (A.raw i q) ≤ b * C.k i ^ premium C.a q

lemma Base.tc_ne (B : Base P) : tc ≠ 0 := by
  obtain ⟨i, hi⟩ := P.hits.exists
  have h : 0 < (P.μ i).mass (P.bag i 0) :=
    (Real.rpow_pos_of_pos (C.k_pos i) _).trans_le (hi 0)
  have hne : (P.bag i 0).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he] at h
    simp [ProductFormula.Law.mass, mean_zero] at h
  obtain ⟨σ, hσ⟩ := hne
  exact fun h0 => B.t_ne (by rw [← hσ.1, h0, map_zero])

lemma Preset.raw_ne (A : Preset B) (i : I) (q : ThetaLimit n) : A.raw i q ≠ 0 := by
  cases q with
  | x j => exact P.b_ne i j
  | t => exact B.tc_ne
  | u => exact one_ne_zero
  | j => exact Nat.cast_ne_zero.mpr (A.J_pos i).ne'
  | c => exact inv_ne_zero (Nat.cast_ne_zero.mpr (B.D_pos i).ne')
  | b | v | w => exact two_ne_zero

variable {A : Preset B}

lemma Envelope.mono {i : I} {N : ℕ} {v : Place} {r b r' b' : ℝ}
    (h : Envelope A i N v r b) (hr : r ≤ r') (hb : b ≤ b') (hle : r' ≤ b') :
    Envelope A i N v r' b' := by
  have hk := C.k_pos i
  exact ⟨h.nonneg.trans hr, hle, h.a.trans hr, h.logN.trans hr,
    fun _ _ => (h.coeff ..).trans (by gcongr),
    fun _ => (h.upper _).trans (by gcongr),
    fun _ => (h.lower _).trans (by gcongr)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.PermutationRepresentations
section

/-!
# Permutation representations for torus paths

A family of permutation representations of the auxiliary general linear
groups acts on a family of register products. The action on the factor that
records the mode of the Fourier frame is trivial. Endomorphisms of the
resulting registers supply the transports for individual path steps.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation Matrix
open OAI.NumberTheory.Transcendence.Schanuel.Calibration

/-- Positive dimensions for the Fourier mode registers at each pair of indices. -/
structure WidthProfile where
  width : ℕ → ℕ → ℕ
  [ne (m b) : NeZero (width m b)]

instance fieldbpd155p0 : OAI.projectionType (@WidthProfile.ne) := @WidthProfile.ne

abbrev WidthProfile.rack (w : WidthProfile) : Rack :=
  fun m => Window.rack (w.width m)

open Filter in
/-- An eventual upper bound on the scaled width of the Fourier mode register. -/
def WidthProfile.ScaleBounded {p : ℕ} [Fact p.Prime] (w : WidthProfile)
    (j : CalibrationProblem p) : Prop :=
  ∀ᶠ m in j.d.U, ∀ᶠ b in cloud, j.plan.t m b * w.width m b ≤ 2 / j.plan.K m ^ 5

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p}

/-- Permutation representations of the auxiliary general linear groups. -/
structure PermutationRepresentation (s : MeasurementStage j) (L : ℕ)
    (sh : Polylogarithm.Shape) where
  X : Rack
  act (m b : ℕ) : GL sh.Wire (MatrixModels.R L (s.bits m)) →* Equiv.Perm (X m b)

namespace PermutationRepresentation
variable {s : MeasurementStage j} {L : ℕ} {sh : Polylogarithm.Shape}
  (v : PermutationRepresentation s L sh) (w : WidthProfile)

abbrev productRack : Rack := w.rack.prod v.X

abbrev register (m) := (v.productRack w).post j.plan m
abbrev endomorphisms (i : s.f.I) := (GateSystem.Gate (v.register w (s.f.n i)) (v.register w (s.f.n i)))

def prodAction (m b) :
    GL sh.Wire (MatrixModels.R L (s.bits m)) →* Equiv.Perm (v.productRack w m b) where
  toFun g := (Equiv.refl _).prodCongr (v.act m b g)
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def toEndomorphisms (i) : GL sh.Wire (MatrixModels.R L (s.band i)) →* v.endomorphisms w i where
  toFun g := MatrixIso.perm (fun b => v.prodAction w (s.f.n i) b g)
  map_one' := by simp only [map_one]; exact MatrixIso.perm_idG.symm
  map_mul' g h := by
    simp only [map_mul, mul_eq_seq]
    exact (MatrixIso.perm_seq ..).symm

lemma toEndomorphisms_eq_perm (i g) :
    v.toEndomorphisms w i g = MatrixIso.perm (fun b => v.prodAction w (s.f.n i) b g) := rfl

lemma toEndomorphisms_eq_parallel (i g) :
    v.toEndomorphisms w i g = (GateSystem.par ((idG : (GateSystem.Gate (w.rack.post j.plan (s.f.n i)) _)))
      (MatrixIso.perm (fun b => v.act (s.f.n i) b g))) := by
  rw [MatrixIso.perm_idG, MatrixIso.perm_par]
  rfl

end PermutationRepresentation

variable {s : MeasurementStage j} {L : ℕ} {sh : Polylogarithm.Shape}

/-- A family of matrix endomorphisms indexed by the steps of a torus path. -/
structure TransportFamily (v : PermutationRepresentation s L sh) (w : WidthProfile) where
  leg (arc : Bool) (i : s.f.I) : PathStep sh.Q → v.endomorphisms w i

namespace TransportFamily

variable {v : PermutationRepresentation s L sh} {w : WidthProfile} (g : TransportFamily v w)

/-- Transport through the removal of `V`. -/
def prefixTransport (arc : Bool) (i : s.f.I) : v.endomorphisms w i :=
  TorusPaths.prefixProduct (g.leg arc i)

/-- Transport for the removal of `W` on the arc. -/
def last (i : s.f.I) : v.endomorphisms w i :=
  g.leg true i .w

/-- Total transport, including the removal of `W` on the arc. -/
def total (arc : Bool) (i : s.f.I) : v.endomorphisms w i :=
  if arc then g.last i * g.prefixTransport arc i else g.prefixTransport arc i

end TransportFamily

end OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusMarking
section

/-!
# Root markings of torus coordinates

Each coordinate has a chosen root. The choices at the two local
specializations yield a root-of-unity shift in the Kummer packet
coordinates.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open PolyAction OAI.NumberTheory.Transcendence.Schanuel.Places

/-- Eyes on an arithmetic shot, including two specialization variables. -/
structure Shot where
  place : Place
  v : Place
  σ : ℂ →+* ℂ
  map_a : v.a = place.a
  map_abv (x) : v.abv (σ x) = place.abv x
  normal : v.a = 1 → v = .arch 1
  u : ℂ
  y : ℂ

def Shot.h (S : Shot) (k a : ℝ) : ℝ :=
  if S.v.a = 0 then k ^ a else 1

lemma Shot.h_pos (S : Shot) {k : ℝ} (hk : 0 < k) (a : ℝ) :
    0 < S.h k a := by
  unfold h
  split <;> positivity

/-- Refined cost cap on good tests. -/
def cap (k a : ℝ) : ℝ := k ^ (a / 10000)

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

structure Marks (A : Preset B) (i : I) (N : ℕ) where
  ζ : ℂ
  ζ_prim : IsPrimitiveRoot ζ N
  r : ThetaLimit n → ℂ
  r_pow (q) : r q ^ N = A.raw i q

def Base.rise (B : Base P) (i : I) (N : ℕ) (S : Shot) (j : Coord n) : ℂ :=
  (B.X i j).eval₂ S.σ (S.y ^ N) - 1

namespace Marks
variable {A : Preset B} {i : I} {N : ℕ}
variable (M : Marks A i N)

lemma r_ne [NeZero N] (q) : M.r q ≠ 0 := by
  intro h
  apply A.raw_ne i q
  rw [← M.r_pow, h, zero_pow (NeZero.ne _)]

/-- Common specialization uses global roots for x and t.
ArithmeticArcs specialization uses the arc interpolation and y. -/
def root (arc : Bool) (S : Shot) : ThetaLimit n → ℂ
  | .u => S.u
  | .t => if arc then S.y else S.σ (M.r .t)
  | .x j => if arc then Radicals.branchRoot N S.v.abv (B.rise i N S j) else S.σ (M.r (.x j))
  | .j => S.σ (M.r .j)
  | .c => S.σ (M.r .c)
  | .b => S.σ (M.r .b)
  | .v => S.σ (M.r .v)
  | .w => S.σ (M.r .w)

structure Good (arc : Bool) (S : Shot) (s : ℝ) : Prop where
  tame : Radicals.Tame N S.v.abv
  envelope : Envelope A i N S.place (S.v.a * cap (C.k i) C.a) (cap (C.k i) C.a)
  radius_u : S.v.abv S.u = Real.exp (-(C.k i ^ s) / N / S.h (C.k i) C.a)
  radius_y : S.v.abv S.y = Real.exp (Real.log ‖t‖ * C.k i ^ C.a / N / S.h (C.k i) C.a)
  branch (j) : Radicals.Branch N S.v.abv (B.rise i N S j) (M.root true S (.x j))
  ne (q) : M.root arc S q ≠ 0
  decay (U) (hU : ThetaLimit.u ∈ U) (m) (fits : Fits arc (C.k i) C.a m) :
    S.v.abv (monoEval m (TorusPaths.maskOne U (M.root arc S)) ^ N) ≤
      Real.exp (-(C.k i ^ s / 2 / S.h (C.k i) C.a * m .u))

lemma Good.small {M : Marks A i N} {arc S s} (h : M.Good arc S s)
    (U) (hU : ThetaLimit.u ∈ U) (m) (fits : Fits arc (C.k i) C.a m) (pos : 0 < m .u) :
    S.v.abv (monoEval m (TorusPaths.maskOne U (M.root arc S))) < 1 := by
  have hs := h.decay U hU m fits
  rw [map_pow] at hs
  by_contra! h'
  have hk := C.k_pos i
  have hy := S.h_pos hk C.a
  have ht : Real.exp (-(C.k i ^ s / 2 / S.h (C.k i) C.a * m .u)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  exact (hs.trans_lt ht).not_ge (one_le_pow₀ h')

end Marks
end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.HeightBudget
section

/-!
# Simultaneous height bounds at all places

A product-formula mean bounds the average expenditure needed for the raw
torus coordinates. The scaled logarithmic bounds grow slower than the
prescribed powers.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Places.Law
open Meromorphic.Build Polynomial Real

lemma exists_height_upper_bound {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ C : ℝ, ∀ μ : Law, μ.h x ≤ C := by
  obtain ⟨Q, hQ, ev⟩ := hx.isIntegral
  have h : Managed.Full (fun _ => x) := by
    apply Managed.roots (fun _ => algebraMap ℚ ℂ) (fun q => Managed.ratCast q) hQ
    intro i
    exact (eval_map _ _).trans ev
  obtain ⟨C, -, bd⟩ := (Managed.full_iff _).mp h
  exact ⟨C, fun μ => by simpa using bd 0 μ⟩

lemma h_natCast_le (μ : Law) (n : ℕ) : μ.h n ≤ log n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  rw [← one_mul (log _), ← μ.mean_a, ← mean_mul_const]
  have h : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  refine μ.h_le (LogBoundedOn.a.mul_const _) (fun v => mul_nonneg v.a_nonneg h) ?_
  intro v
  simpa using v.int_le n

lemma mean_abs_log (μ : Law) (x : ℂ) :
    μ.mean (fun v => |v.log x|) = 2 * μ.h x := by
  have e (v : Place) : |v.log x| = 2 * max (v.log x) 0 - v.log x := by
    rcases le_total 0 (v.log x) with h|h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp_rw [e]
  rw [mean_sub, mean_log, mean_const_mul, h, sub_zero]

end OAI.NumberTheory.Transcendence.Schanuel.Places.Law

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel.Places Filter

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

variable (A : Preset B)

lemma Preset.height_raw (q) :
    C.Rate (fun i => (P.μ i).toLaw.h (A.raw i q)) (premium C.a q) := by
  have two : C.Sub (fun i => (P.μ i).toLaw.h 2) :=
    (C.sub_const (Real.log 2)).of_le (.of_forall fun i =>
      ⟨(P.μ i).toLaw.h_nonneg _, by simpa using (P.μ i).toLaw.h_natCast_le 2⟩)
  cases q with
  | x j => exact P.b_height _
  | t =>
    obtain ⟨K, h⟩ := Law.exists_height_upper_bound B.tc_alg
    exact (C.sub_const K).of_le (.of_forall fun i =>
      ⟨(P.μ i).toLaw.h_nonneg _, h _⟩)
  | u => simpa [raw, premium] using (C.sub_const (0:ℝ))
  | j =>
    exact A.J_log.of_le (.of_forall fun i =>
      ⟨(P.μ i).toLaw.h_nonneg _, (P.μ i).toLaw.h_natCast_le _⟩)
  | c =>
    exact B.D_log.of_le (.of_forall fun i =>
      ⟨(P.μ i).toLaw.h_nonneg _,
        ((P.μ i).toLaw.h_inv _).le.trans ((P.μ i).toLaw.h_natCast_le _)⟩)
  | b | v | w => exact two

lemma Preset.budget (N : I → ℕ) (hN : C.Sub (fun i => Real.log (N i))) :
    ∃ R : I → Place → ℝ, C.Sub (fun i => (P.μ i).toLaw.mean (R i)) ∧
      ∀ᶠ i in C.U, Light (R i) ∧ ∀ v, Envelope A i (N i) v (R i v) (R i v) := by
  obtain ⟨β, bs, hb⟩ := B.budget
  let fee i (v : Place) q := |v.log (A.raw i q)| / C.k i ^ premium C.a q
  refine ⟨fun i v => β i v + v.a + |v.log (N i)| + ∑ q, fee i v q, ?_, ?_⟩
  · simp_rw [mean_add, Law.mean_a, Law.mean_abs_log, mean_sum, fee,
      mean_div_const, Law.mean_abs_log]
    have nn : C.Sub (fun i => (P.μ i).toLaw.h (N i)) :=
      hN.of_le (.of_forall fun i =>
        ⟨(P.μ i).toLaw.h_nonneg _, (P.μ i).toLaw.h_natCast_le _⟩)
    apply ((bs.add (C.sub_const 1)).add (nn.const_mul 2)).add
    apply GrowthScale.rate_sum
    intro q _
    simpa only [sub_self] using
      ((A.height_raw q).const_mul 2).div (C.rpow_powerLowerBound (premium C.a q))
  filter_upwards [hb] with i hi
  refine ⟨((hi.1.add .a).add (.abs (.log _))).add
    (.sum _ fun _ _ => .div_const (.abs (.log _)) _), ?_⟩
  intro v
  have b := (hi.2 v).1
  have a := v.a_nonneg
  have n := abs_nonneg (v.log (N i))
  have fn q : 0 ≤ fee i v q := div_nonneg (abs_nonneg _) (C.kpow_pos ..).le
  have sn : 0 ≤ ∑ q, fee i v q := Finset.sum_nonneg fun _ _ => fn _
  have cost q :
      |v.log (A.raw i q)| ≤ (β i v + v.a + |v.log (N i)| + ∑ q, fee i v q)
        * C.k i ^ premium C.a q :=
    (div_le_iff₀ (C.kpow_pos ..)).mp <|
      le_add_of_nonneg_of_le (by positivity) (Finset.single_le_sum
        (f := fee i v) (fun _ _ => fn _) (Finset.mem_univ q))
  exact ⟨by positivity, le_rfl, by linarith, by linarith,
    fun j h => ((hi.2 v).2 j h).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)),
    fun q => (le_abs_self _).trans (cost q), fun q => (neg_le_abs _).trans (cost q)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end
