import Mathlib.LinearAlgebra.Matrix.Permutation
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part006Precise
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part072Arc
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part073Phase
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part075MaskCost

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Gauges
section

/-!
# Exchange gauges

Each position determines a gauge on the joint clocks. It depends on
the chart (high or low). We establish how it's transported, for
simple commands (the exact moves), loop commands (each move as in
the gate model, possibly noisy), and the final central
displacements.

We work at a fixed stage of the asymptotic parameters and allow
an arbitrary integral choice of outer covectors `η`. Their
selection along with concrete charts and jumps will happen in
the final application to projected comparisons.

Paper 6 §i19–21.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Matrix hiding ext map
open Bridge NumberField Pace Filter

/-! ## Clock representation -/

namespace Position

variable {I C d : Type} [Fintype I] [Fintype C] [Fintype d]
variable [DecidableEq I] [DecidableEq C] [DecidableEq d]
variable {R S : Type*} [CommRing R] [CommRing S]
variable (p : Panel d C R) (k : Clock I C d) (η : Matrix d I R)

/-- On joint clocks, slice-wise pullback with fixed outer covectors. -/
def act : Matrix k.Idx k.Idx R :=
  k.aff (p.L I) (p.drift η)

theorem act_mul {p : Panel d C R} (hp : p.Admissible) (q : Panel d C R) :
    (p * q).act k η = p.act k η * q.act k η := by
  unfold act
  rw [Clock.aff_mul k q.L_upper, L_mul q hp, drift_mul q hp]

@[simp] theorem act_one : (1 : Panel d C R).act k η = 1 := by simp [act]

theorem map_act (f : R →+* S) :
    (p.act k η).map f = (map f p).act k (η.map f) := by
  unfold act
  rw [Clock.aff_map, map_L, map_drift]

theorem act_yStep (g : GL d R) :
    (yStep C g).act k η = k.yLift (fun _ => g.valᵀ) := by
  rw [act, L_yStep, drift_yStep]
  rfl

theorem act_central (x : Matrix d C R) :
    (central x).act k η = k.shift ((central x).drift η) := by
  rw [Clock.shift_eq, act, L_central]

def gauge (hp : p.Admissible) : Clock.Gauge I C d R :=
  Clock.Gauge.ofAffine (v := p.drift η) (w := p⁻¹.drift η)
    p.L_upper p⁻¹.L_upper
    (by rw [← L_mul p hp.inv, inv_mul_cancel, L_one])
    (by rw [← drift_mul p hp.inv, inv_mul_cancel, drift_one])

theorem gauge_g (hp : p.Admissible) : (p.gauge η hp).g k = p.act k η := rfl

end Position

/-! ## Gauges at position labels -/

open Arith Position
open Seed (Cells)

abbrev Emb := qbar →+* ℂ
abbrev inclusion : Emb := algebraMap qbar ℂ
abbrev IntPoly (L : ℕ) := MvPolynomial (Vars L) ℤ

variable {K d : Type} [Field K] [Fintype d] [DecidableEq d]

/-- Exchange setup. -/
structure Stage (A : Arm K d) (L U V H : ℕ) [NeZero V] where
  i : RootI K
  v : InfinitePlace K
  T : Atlas (tier A.grade) (Cells L) U V H
  outer : Matrix d (Samples L) (IntPoly L)

namespace Stage

variable {A : Arm K d} {L U V H : ℕ} [NeZero V]
variable (S : Stage A L U V H) (σ : Emb) (a : Label d (Cells L) V)

def η : Matrix d (Samples L) (Poly L) :=
  S.outer.map (MvPolynomial.map (Int.castRingHom ℂ))

/-- Change of modular frame, high to low. -/
def orient : GL d (ZMod V) := (A.orient_unit S.v σ V).unit

@[simp] theorem orient_inclusion : S.orient inclusion = 1 := Units.ext (A.orient_high ..)

def Nice (t : ℕ) (a : Label d (Cells L) V) : Prop :=
  S.T.Good t (transport (S.orient σ) a)

variable {S σ a} in
theorem nice_mono {s t : ℕ} (h : s ≤ t) (ha : S.Nice σ t a) :
    S.Nice σ s a := Interior.mono ha h

/-- Integral tile in a given frame. -/
def lift : Panel d (Cells L) ℤ :=
  tile S.T.tiling (transport (S.orient σ) a)

theorem admissible_lift : (S.lift σ a).Admissible := admissible_tile ..

include S in
theorem horizon : 1 ≤ H := le_trans (by decide) S.T.two_le

theorem nice_inclusion_pack [NeZero U] (c : S.T.Coarse)
    (j : Carrier d (Cells L) U) {t : ℕ} (ht : t < H) :
    S.Nice inclusion t (S.T.pack c j) := by
  simpa only [Nice, orient_inclusion, transport_one] using S.T.pack_good c j ht

/-- Interiority is abundant even after changing modular frame. -/
theorem rare_not_nice {M : ℕ} (h : M * Fintype.card (Cells L) ≤ H) :
    Rare M (fun a => ¬ S.Nice σ H a) :=
  (S.T.rare_not_good h).equiv (transport (S.orient σ)).toEquiv

variable [NumberField K]

def place : InfinitePlace K := S.i.move S.v σ

@[simp] theorem place_inclusion : S.place inclusion = S.v :=
  RootI.move_algebraMap ..

def frame : GL d ℂ := (A.cmp.unit (S.place σ)).unit

/-- de Rham position for integral position in this chart. -/
def dR : Panel d (Cells L) ℤ →* Panel d (Cells L) (Poly L) :=
  (Position.map MvPolynomial.C).comp
    ((transport (S.frame σ)).toMonoidHom.comp (Position.map (Int.castRingHom ℂ)))

variable (p : Panel d (Cells L) ℤ)

theorem dR_apply :
    S.dR σ p = Position.map MvPolynomial.C
      (transport (S.frame σ) (Position.map (Int.castRingHom ℂ) p)) := rfl

variable {p} in
theorem admissible_dR (hp : p.Admissible) : (S.dR σ p).Admissible :=
  ((hp.map _).transport (S.frame σ)).map _

variable (k : StageClock L d)

/-- Clock image. -/
def image : Matrix k.Idx k.Idx (Poly L) :=
  (S.dR σ p).act k S.η

variable {p} in
theorem image_mul (hp : p.Admissible) (q : Panel d (Cells L) ℤ) :
    S.image σ (p * q) k = S.image σ p k * S.image σ q k := by
  unfold image
  rw [map_mul, act_mul _ _ (S.admissible_dR σ hp)]

/-- Our gauge at each label. -/
def gauge : StageGauge L d :=
  (S.dR σ (S.lift σ a)).gauge S.η (S.admissible_dR σ (S.admissible_lift σ a))

theorem gauge_g : (S.gauge σ a).g k = S.image σ (S.lift σ a) k := rfl

def Bounded (p : Pace L) : Prop :=
  ∀ a, GaugeBound p (aMask p d) (S.gauge inclusion a) ∧
       GaugeBound p (cMask p d) (S.gauge inclusion a)

theorem eventually_bounded : ∀ᶠ p in fast L, S.Bounded p := by
  unfold Bounded
  rw [eventually_all]
  intro a
  let g := S.dR inclusion (S.lift inclusion a)
  have hg : g.Admissible := S.admissible_dR inclusion (S.admissible_lift inclusion a)
  have h (k : Pace L → StageClock L d) (hk : LightMask k) :
      ∀ᶠ p in fast L, GaugeBound p (k p) (S.gauge inclusion a) :=
    hk.gaugeBound g.L_upper g⁻¹.L_upper
      (by rw [← L_mul g hg.inv, inv_mul_cancel, L_one])
      (by rw [← drift_mul g hg.inv, inv_mul_cancel, drift_one])
  exact (h _ (light_aMask L d)).and (h _ (light_cMask L d))

/-! ## Step rule -/

/-- A move `a → b` accompanied by a linear operator is paid for
by the gauge increment and transports interiority. -/
def Traverses (a b : Label d (Cells L) V) {k : StageClock L d}
    (M : Matrix k.Idx k.Idx (Poly L)) : Prop :=
  ∀ t, S.Nice σ (t + 1) a →
    S.Nice σ t b ∧ M * (S.gauge σ a).g k = (S.gauge σ b).g k

theorem traverses_one : S.Traverses σ a a (k := k) 1 :=
  fun t ha => ⟨nice_mono (Nat.le_succ t) ha, one_mul _⟩

variable {S σ a p} in
theorem traverses_step {b : Label d (Cells L) V}
    (hp : p.Small (tier A.grade) U H)
    (he : transport (S.orient σ) b = reduce V p * transport (S.orient σ) a) :
    S.Traverses σ a b (S.image σ p k) := by
  intro t ha
  obtain ⟨htile, hb⟩ := step S.T.adequate hp ha
  rw [← he] at htile hb
  change S.lift σ b = p * S.lift σ a at htile
  refine ⟨hb, ?_⟩
  rw [gauge_g, gauge_g, htile, image_mul _ _ _ (admissible_upper _ hp.upper)]

/-! ## Simple steps

We implement the simple commands by their direct action,
without changing frame. -/

def direct : Matrix k.Idx k.Idx (IntPoly L) :=
  (Position.map (Int.castRingHom _) p).act k S.outer

private theorem map_int {R W : Type*} [CommRing R] [CommRing W] (f : R →+* W) :
    Position.map f (Position.map (Int.castRingHom _) p) = Position.map (Int.castRingHom _) p := by
  apply Position.ext <;> ext <;> simp

omit [NumberField K] in
theorem map_direct :
    (S.direct p k).map (MvPolynomial.map (Int.castRingHom ℂ)) =
      (Position.map (Int.castRingHom _) p).act k S.η := by
  rw [direct, map_act, map_int]
  rfl

variable (cmd : Simple A) (x : Phase d (Cells L))

theorem dR_simple :
    S.dR σ (cmd.step x) = Position.map (Int.castRingHom _) (cmd.step x) := by
  rw [dR_apply]
  have hs := cmd.stable (S.frame σ) (fun _ h => A.fixed h (S.place σ)) x
  rw [hs]
  exact map_int _ _

variable {x} in
theorem traverses_simple (hb : cmd.bound ≤ H) (hx : ∀ i c, (x i c).natAbs ≤ U) :
    S.Traverses σ a (reduce V (cmd.step x) * a)
      ((S.direct (cmd.step x) k).map (MvPolynomial.map (Int.castRingHom ℂ))) := by
  rw [map_direct, ← S.dR_simple σ]
  refine traverses_step k (cmd.small hb hx) ?_
  rw [map_mul, reduce, cmd.stable _ (fun _ h => A.orient_fixed h S.v σ V)]

section
open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

def SmallBound (p : Pace L) : Prop :=
  ∀ q : Panel d (Cells L) ℤ, q.Small (tier A.grade) U H →
    ‖(S.direct q (aMask p d)).map (MvPolynomial.map (Int.castRingHom ℂ))‖ ≤ Real.exp p.light

omit [NumberField K] in
theorem eventually_smallBound : ∀ᶠ p in fast L, S.SmallBound p := by
  let s := {q : Panel d (Cells L) ℤ | q.Small (tier A.grade) U H}
  have : s.Finite := by
    let up {n : ℕ} {x : ℤ} (h : x.natAbs ≤ n) : ↥(Set.Icc (-(n : ℤ)) (n : ℤ)) :=
      ⟨x, by rw [Set.mem_Icc]; omega⟩
    refine Finite.of_injective (fun q : s =>
      ((fun i j => up (q.property.lin i j)), fun i c => up (q.property.off i c))) ?_
    intro q r e
    exact Subtype.ext (Position.ext
      (Units.ext (Matrix.ext fun i j => congrArg (fun z => (z.1 i j).val) e))
      (Matrix.ext fun i c => congrArg (fun z => (z.2 i c).val) e))
  unfold SmallBound
  refine (eventually_all_finite this).mpr (fun q _ => ?_)
  simp_rw [map_direct]
  exact ((light_aMask L d).aff _ _).bound_one

end

/-! ## Loop steps -/

theorem image_loop (p : Pace L) (g : GL d ℤ) :
    S.image σ (yStep (Cells L) g) (aMask p d) =
      (Loop.action A (S.place σ) p g).map MvPolynomial.C := by
  rw [image, dR_apply, map_yStep, transport_yStep, map_yStep, act_yStep,
    Loop.action, Clock.yLift_map]
  congr 1
  have e : Loop.dR A (S.place σ) g =
      (S.frame σ * GeneralLinearGroup.map (Int.castRingHom ℂ) g * (S.frame σ)⁻¹).val := by
    simp [Loop.dR, frame]
  rw [e]
  rfl

omit [NumberField K] in
theorem orient_step (g : GL d ℤ) :
    S.orient σ * Loop.step A S.v V σ g * (S.orient σ)⁻¹ = Loop.reduce V g := by
  unfold orient Loop.step; group

variable (p' : Pace L)

theorem traverses_loop {g : GL d ℤ} (hg : Loop.Allowed A H g) :
    S.Traverses σ a (yStep _ (Loop.step A S.v V σ g) * a)
      ((Loop.action A (S.place σ) p' g).map MvPolynomial.C) := by
  rw [← S.image_loop σ]
  refine traverses_step _ (small_yStep S.horizon hg.1 hg.2) ?_
  rw [map_mul, transport_yStep, S.orient_step, reduce, map_yStep]
  rfl

theorem traverses_loop_high {g : GL d ℤ} (hg : Loop.Allowed A H g) :
    S.Traverses inclusion a (yStep _ (Loop.reduce V g) * a)
      ((Loop.action A S.v p' g).map MvPolynomial.C) := by
  simpa only [place_inclusion, inclusion, Loop.step_high] using S.traverses_loop inclusion a p' hg

/-! ## Final displacement

An output label followed by a central displacement, used instead of
the original label, effectively inserts a scalar-clock shift.

For formulas it is convenient to work with the **negative** of the
label displacement. That is: the original label is obtained from
the new one by a central shift `x`. -/

/-- Vector of the effective scalar shift, in terms of a central
displacement of the lift. -/
def displacement (x : Matrix d (Cells L) ℤ) :
    Clock.Alphabet (Samples L) (Cells L) d → Poly L :=
  let y := (A.cmp.mat (S.place σ) * x.map (Int.castRingHom ℂ)).map MvPolynomial.C
  fun z => fromRows (yᵀ * S.η) (0 : Matrix d (Samples L) (Poly L)) z.1 z.2

theorem image_central (x : Matrix d (Cells L) ℤ) :
    S.image σ (central x) k = k.shift (S.displacement σ x) := by
  rw [image, dR_apply, map_central, transport_central, map_central, act_central, drift_central]
  rfl

variable {S σ a} {b : Label d (Cells L) V} {z : Matrix d (Cells L) ℤ}

theorem shift_of_lift (h : S.lift σ a = central z * S.lift σ b) :
    (S.gauge σ a).g k =
      (S.gauge σ b).g k * k.shift (S.displacement σ z) := by
  rw [gauge_g, gauge_g, h, ← (S.admissible_lift σ b).central_comm,
    S.image_mul σ k (S.admissible_lift σ b), image_central]

/-- High shift. The displacement is small, so lifts exactly
on packed labels (which are interior). -/
theorem shift_high (h : a = reduce V (central z) * b)
    (hb : S.Nice inclusion 1 b) (hz : ∀ i c, (z i c).natAbs ≤ U) :
    (S.gauge inclusion a).g k =
      (S.gauge inclusion b).g k * k.shift (S.displacement inclusion z) := by
  have hs := small_central (b := A.grade) S.horizon
    (fun i c => (hz i c).trans (Nat.le_mul_of_pos_right _ S.horizon))
  apply shift_of_lift
  simp only [Nice, orient_inclusion, transport_one] at hb
  simp only [h, lift, orient_inclusion, transport_one]
  exact (step (t := 0) S.T.adequate hs hb).1

variable (S σ)

/-- Low shift. After reorienting, displacement is still central
but need not be small. It lifts to some bounded central shift,
which can depend on the label. No interiority requirement here. -/
theorem shift_low (h : a = reduce V (central z) * b) :
    ∃ y : Matrix d (Cells L) ℤ, (∀ i c, (y i c).natAbs ≤ V) ∧
      (S.gauge σ a).g k =
        (S.gauge σ b).g k * k.shift (S.displacement σ y) := by
  let x := (S.orient σ).val * z.map (Int.castRingHom _)
  obtain ⟨y, hy, he⟩ := central_tile S.T.tiling (fun i => S.T.full _ rfl)
    x (transport (S.orient σ) b)
  refine ⟨y, hy, shift_of_lift _ ?_⟩
  rw [lift, h, map_mul, reduce, map_central, transport_central]
  exact he

end Stage
end OAI.NumberTheory.Transcendence.CurvePeriods.Swap

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Protocol
section

/-!
# Protocol invariant for composing exchange commands

We track an arithmetic matrix for executing each word, along with
nearby model matrices at high (preferred embedding) and low (each
embedding in play). All on a joint mask × slot register. Between
gauge frames:

* The high model must act on slots alone, by some scalar matrix
  close to the intended permutation.
* At low the regular part of the model is to be a filtered operator
  blockwise; the rest must factor through a small dimension.

These residual conditions only hold from input slots interior for
the number of steps involved, at the chart in question.

We budget heights, norms, errors, filtration and rank so the
invariant composes cleanly with costs that are additive in the word
length.

Paper 6 §i21–22.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Arith Bridge NumberField Pace
open Real (exp)
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

open Matrix (Precise permMatrixHom)
open MvPolynomial (C)

variable {L : ℕ}

/-! ## Costs -/

section
variable (p : Pace L)

def precision : ℝ := (lam L)⁻¹ ^ 3 * p.N
def faultPrecision : ℝ := 5 * M p
def expense : ℝ := Loop.cost p + 2 + p.light

theorem precision_nonneg : 0 ≤ precision p := by unfold precision lam; positivity
theorem light_nonneg : 0 ≤ p.light := by unfold light; positivity
theorem cost_nonneg : 0 ≤ Loop.cost p := by unfold Loop.cost lam; positivity
theorem light_le_expense : p.light ≤ expense p :=
  le_add_of_nonneg_left (add_nonneg (cost_nonneg p) (by norm_num))
theorem expense_nonneg : 0 ≤ expense p := (light_nonneg p).trans (light_le_expense p)

/-- Added filtration budget. -/
def addition (n : ℕ) : Samples L → ℕ :=
  n • (Loop.allowance p + Loop.allowance p)

theorem addition_add (m n : ℕ) : addition p (m + n) = addition p m + addition p n := add_smul ..

theorem addition_one : addition p 1 = Loop.allowance p + Loop.allowance p := one_smul ..

def thin (L : ℕ) (ι : Type) [Fintype ι] : ℝ :=
  exp (-200 * R L) * Fintype.card ι

end

/-! ## Slot frame -/

/-- Gauge frames and interiority for a slot type `r`. -/
structure Frames (L : ℕ) (d r : Type) [Fintype d] [DecidableEq d] where
  G : Emb → r → StageGauge L d
  Nice : Emb → ℕ → r → Prop

abbrev Block (p : Pace L) (d : Type) :=
  Matrix (aMask p d).Idx (aMask p d).Idx (Poly L)

variable {d r : Type} [Fintype d] [DecidableEq d]

namespace Frames

variable (F : Frames L d r) {p : Pace L} (σ : Emb)

/-- Residual operator between gauge frames. -/
def resid (x y : r) (A : Block p d) : Block p d :=
  (F.G σ x).back _ * A * (F.G σ y).g _

theorem of_resid (x y : r) (A : Block p d) :
    (F.G σ x).g _ * F.resid σ x y A * (F.G σ y).back _ = A := by
  rw [resid, ← mul_assoc, ← mul_assoc, Clock.Gauge.g_back, one_mul,
    mul_assoc, Clock.Gauge.g_back, mul_one]

theorem resid_zero (x y : r) : F.resid σ x y (0 : Block p d) = 0 := by
  simp [resid]

theorem resid_add (x y : r) (A B : Block p d) :
    F.resid σ x y (A + B) = F.resid σ x y A + F.resid σ x y B := by
  simp [resid, mul_add, add_mul]

theorem resid_smul (x y : r) (c : Poly L) (A : Block p d) :
    F.resid σ x y (c • A) = c • F.resid σ x y A := by
  simp [resid]

theorem resid_mul (x y z : r) (A B : Block p d) :
    F.resid σ x z (A * B) = F.resid σ x y A * F.resid σ y z B := by
  simp only [resid, mul_assoc]
  rw [← mul_assoc ((F.G σ y).g _), Clock.Gauge.g_back, one_mul]

/-- Carries the gauge forward exactly. -/
def Transit (n : ℕ) (x y : r) (A : Block p d) : Prop :=
  ∀ t, F.Nice σ (t + n) y →
    F.Nice σ t x ∧ A * (F.G σ y).g _ = (F.G σ x).g _

variable (p)

/-- High model block: residual action is a given scalar. -/
def High (n : ℕ) (x y : r) (A : Block p d) (a : ℂ) : Prop :=
  ∀ t, F.Nice inclusion (t + n) y →
    F.resid inclusion x y A = (C a : Poly L) • 1 ∧ (¬ F.Nice inclusion t x → a = 0)

/-- Low regular model block: residual action is filtered. -/
def Low (n : ℕ) (x y : r) (A : Block p d) : Prop :=
  ∀ t, F.Nice σ (t + n) y →
    Clock.Filtered (addition p n) (F.resid σ x y A) ∧ (¬ F.Nice σ t x → A = 0)

variable {F p σ} {m n : ℕ} {x y z : r} {A B : Block p d} {a b : ℂ}

namespace High

theorem zero : F.High p n x y 0 0 := by
  intro t _
  simp [resid_zero]

theorem add (h : F.High p n x y A a) (h' : F.High p n x y B b) :
    F.High p n x y (A + B) (a + b) := by
  intro t hy
  rw [resid_add, (h t hy).1, (h' t hy).1, map_add, add_smul]
  exact ⟨rfl, fun hn => by rw [(h t hy).2 hn, (h' t hy).2 hn, add_zero]⟩

theorem smul (h : F.High p n x y A a) (c : ℂ) :
    F.High p n x y ((C c : Poly L) • A) (c * a) := by
  intro t hy
  rw [resid_smul, (h t hy).1, map_mul, mul_smul]
  exact ⟨rfl, fun hn => by rw [(h t hy).2 hn, mul_zero]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Block p d} {g : ι → ℂ}
    (h : ∀ i, F.High p n x y (f i) (g i)) :
    F.High p n x y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

theorem mul (h : F.High p m x y A a) (h' : F.High p n y z B b) :
    F.High p (m + n) x z (A * B) (a * b) := by
  intro t hz
  rw [← add_assoc] at hz
  obtain ⟨he', hb⟩ := h' _ hz
  rw [resid_mul _ _ _ y, he']
  by_cases hy : F.Nice inclusion (t + m) y
  · obtain ⟨he, ha⟩ := h t hy
    refine ⟨?_, fun hn => by rw [ha hn, zero_mul]⟩
    rw [he, smul_mul_assoc, one_mul, map_mul, mul_smul]
  · rw [hb hy]
    simp

end High

namespace Low

theorem zero : F.Low p σ n x y 0 := by
  intro t _
  rw [resid_zero]
  exact ⟨.zero, fun _ => rfl⟩

theorem add (h : F.Low p σ n x y A) (h' : F.Low p σ n x y B) :
    F.Low p σ n x y (A + B) := by
  intro t hy
  rw [resid_add]
  exact ⟨(h t hy).1.add (h' t hy).1,
    fun hn => by rw [(h t hy).2 hn, (h' t hy).2 hn, add_zero]⟩

theorem smul (h : F.Low p σ n x y A) (c : Poly L) :
    F.Low p σ n x y (c • A) := by
  intro t hy
  rw [resid_smul]
  exact ⟨(h t hy).1.smul c, fun hn => by rw [(h t hy).2 hn, smul_zero]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Block p d}
    (h : ∀ i, F.Low p σ n x y (f i)) :
    F.Low p σ n x y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

theorem mul (h : F.Low p σ m x y A) (h' : F.Low p σ n y z B) :
    F.Low p σ (m + n) x z (A * B) := by
  intro t hz
  rw [← add_assoc] at hz
  by_cases hy : F.Nice σ (t + m) y
  · rw [resid_mul _ _ _ y, addition_add]
    exact ⟨(h t hy).1.mul (h' _ hz).1, fun hn => by rw [(h t hy).2 hn, zero_mul]⟩
  · rw [(h' _ hz).2 hy, mul_zero, resid_zero]
    exact ⟨.zero, fun _ => rfl⟩

end Low

namespace Transit

theorem eq_one (h : F.Transit σ n x y A) {t : ℕ} (hy : F.Nice σ (t + n) y) :
    F.resid σ x y A = 1 := by
  rw [resid, mul_assoc, (h t hy).2, Clock.Gauge.back_g]

theorem high (h : F.Transit inclusion n x y A) :
    F.High p n x y A 1 := by
  intro t hy
  rw [map_one, one_smul]
  exact ⟨h.eq_one hy, fun hn => (hn (h t hy).1).elim⟩

theorem low (h : F.Transit σ n x y A) :
    F.Low p σ n x y A := by
  intro t hy
  rw [h.eq_one hy]
  exact ⟨.one, fun hn => (hn (h t hy).1).elim⟩

/-- Low, allowing local noise before and after a loop command. -/
theorem sandwich (h : F.Transit σ 1 x y A)
    {P Q : Block p d}
    (hP : Clock.Filtered (Loop.allowance p) P) (hQ : Clock.Filtered (Loop.allowance p) Q) :
    F.Low p σ 1 x y (P * A * Q) := by
  intro t hy
  refine ⟨?_, fun hn => (hn (h t hy).1).elim⟩
  rw [resid_mul _ _ _ y, resid_mul _ _ _ x, h.eq_one hy, mul_one, addition_one]
  exact ((F.G σ x).back_conj hP).mul ((F.G σ y).back_conj hQ)

end Transit
end Frames

/-! ## The protocol invariant -/

abbrev Index (p : Pace L) (d r : Type) := (aMask p d).Idx × r

variable [Fintype r] [DecidableEq r]

theorem target_apply (f : Equiv.Perm r) (x y : r) :
    permMatrixHom f x y = if x = f y then (1 : ℂ) else 0 := by
  simp [Equiv.symm_apply_eq]

theorem target_norm (f : Equiv.Perm r) :
    ‖(permMatrixHom f : Matrix r r ℂ)‖ ≤ exp 0 := by
  have e : permMatrixHom f = (1 : Matrix r r ℂ).submatrix id f :=
    Matrix.ext fun x y => by rw [target_apply, Matrix.submatrix_apply, Matrix.one_apply]; rfl
  rw [e, Real.exp_zero]
  exact (Matrix.opNorm_submatrix_le _ _ f.injective).trans Matrix.opNorm_one_le

namespace Frames

variable (F : Frames L d r) (p : Pace L)

/-- Data:
* arithmetic approximation
* high model and its residual scalar
* at each low, full model and its regular part. -/
def Works (n : ℕ) (f : Equiv.Perm r) : Prop :=
  ∃ (A : Matrix (Index p d r) (Index p d r) (ArithPoly L)), ∃ H X,
    GateHeight (n * expense p) A ∧
    Precise (precision p) (n * expense p) (A.map (MvPolynomial.map inclusion)) H ∧
    Precise (faultPrecision p) (n * 2) (permMatrixHom f) X ∧
    (∀ x y, F.High p n x y (cut H x y) (X x y)) ∧
    ∀ σ, RootI.Good σ →
      ∃ D B, Precise (precision p) (n * expense p) (A.map (MvPolynomial.map σ)) D ∧
        Factors (n * thin L (Index p d r)) (D - B) ∧
        (∀ x y, F.Low p σ n x y (cut B x y))

variable {F p} {m n : ℕ} {f g : Equiv.Perm r}

theorem Works.mul (h : F.Works p m f) (h' : F.Works p n g) :
    F.Works p (m + n) (f * g) := by
  obtain ⟨A, H, X, hA, hH, hX, hhigh, hlow⟩ := h
  obtain ⟨A', H', X', hA', hH', hX', hhigh', hlow'⟩ := h'
  unfold Works
  simp only [map_mul, Nat.cast_add, add_mul]
  refine ⟨A * A', H * H', X * X', hA.mul hA', ?_, hX.mul hX', ?_, ?_⟩
  · rw [Matrix.map_mul]
    exact hH.mul hH'
  · intro x y
    rw [cut_mul, Matrix.mul_apply]
    exact High.sum _ (fun z => (hhigh x z).mul (hhigh' z y))
  · intro σ hσ
    obtain ⟨D, B, hD, hB, hl⟩ := hlow σ hσ
    obtain ⟨D', B', hD', hB', hl'⟩ := hlow' σ hσ
    rw [Matrix.map_mul]
    refine ⟨D * D', B * B', hD.mul hD', ?_, ?_⟩
    · rw [← sub_add_sub_cancel _ (B * D'), ← sub_mul, ← mul_sub]
      exact (hB.mul_right _).add (hB'.mul_left _)
    · intro x y
      rw [cut_mul]
      exact Low.sum _ (fun z => (hl x z).mul (hl' z y))

/-! ## Exact moves -/

/-- Exact implementation by integral-polynomial blocks. -/
theorem works_of_exact
    (W : r → Matrix (aMask p d).Idx (aMask p d).Idx (IntPoly L))
    (hb : ∀ y, ‖(W y).map (MvPolynomial.map (Int.castRingHom ℂ))‖ ≤ exp (n * expense p))
    (ht : ∀ σ y, F.Transit σ n (f y) y ((W y).map (MvPolynomial.map (Int.castRingHom ℂ)))) :
    F.Works p n f := by
  let w y := (W y).map (MvPolynomial.map (Int.castRingHom qbar))
  let A : Matrix (Index p d r) (Index p d r) (ArithPoly L) :=
    (Matrix.blockDiagonal w).submatrix (Prod.map id f.symm) id
  have map_w (σ : Emb) (y : r) :
      (w y).map (MvPolynomial.map σ) = (W y).map (MvPolynomial.map (Int.castRingHom ℂ)) :=
    Matrix.ext fun i j => (MvPolynomial.map_map _ σ (W y i j)).trans
      (congrArg (fun t => MvPolynomial.map t (W y i j)) (Subsingleton.elim _ _))
  have hd : Den (n * expense p) 1 :=
    Den.one.mono (mul_nonneg (by positivity) (expense_nonneg p))
  have hA : Budget (n * expense p) 1 A := by
    refine (Budget.blockDiagonal hd (fun y => ⟨hd, ?_, ?_⟩)).submatrix _ Function.injective_id
    · refine clears_one.mpr (fun i j => mem_ints.mpr fun e => ?_)
      change IsIntegral ℤ (MvPolynomial.coeff e
        (MvPolynomial.map (Int.castRingHom qbar) (W y i j)))
      rw [MvPolynomial.coeff_map_apply]
      exact isIntegral_intCast _
    · intro σ
      rw [map_w]
      exact hb y
  have he (σ : Emb) (x y : r) :
      cut (A.map (MvPolynomial.map σ)) x y =
        if x = f y then (W y).map (MvPolynomial.map (Int.castRingHom ℂ)) else 0 := by
    change (cut (Matrix.blockDiagonal w) (f.symm x) y).map (MvPolynomial.map σ) = _
    simp only [cut_blockDiagonal, Equiv.symm_apply_eq]
    split
    · subst x; rw [Equiv.symm_apply_apply, map_w]
    · exact Matrix.map_zero _ (map_zero _)
  refine ⟨A, _, permMatrixHom f, hA.height, .refl (hA.house _),
    (Precise.refl (target_norm f)).mono (by positivity), ?_, ?_⟩
  · intro x y
    rw [he, target_apply]
    split
    · subst x; exact (ht inclusion y).high
    · exact .zero
  · intro σ _
    refine ⟨A.map (MvPolynomial.map σ), A.map (MvPolynomial.map σ), .refl (hA.house _), ?_, ?_⟩
    · rw [sub_self]
      exact Factors.zero.mono (by unfold thin; positivity)
    · intro x y
      rw [he]
      split
      · subst x; exact (ht σ y).low
      · exact .zero

theorem works_of_trivial (h : ∀ σ y, F.Transit (p := p) σ n (f y) y 1) :
    F.Works p n f := by
  refine works_of_exact (fun _ => 1) ?_ ?_
  · intro _
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.opNorm_one_le.trans (Real.one_le_exp
      (mul_nonneg (by positivity) (expense_nonneg p)))
  · intro σ y
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact h σ y

theorem Works.one : F.Works p 0 1 :=
  works_of_trivial (fun _ _ _ h => ⟨h, one_mul _⟩)

end Frames

/-! ## Loop gates -/

namespace Frames

open Matrix

variable {K : Type} [Field K]
variable {A : Arm K d} {v : InfinitePlace K} {p : Pace L}
variable {V h : ℕ} {f : GL d (ZMod V) →* Equiv.Perm r}
variable {F : Frames L d (r × Buffer p)} {x y : r × Buffer p}
variable {N : Matrix (aMask p d).Idx (aMask p d).Idx ℂ}

private theorem vacuum (g : GL d ℤ) :
    Loop.action A v p g 0 0 = 1 := by
  simp [Loop.action, Clock.yLift, Clock.aff_apply, PolyAction.monoEval]

omit [Fintype r] [DecidableEq r] in
theorem high_loop (hN : N ∈ Loop.highSpace A v p f h x.1 y.1)
    (ht : ∀ g, Loop.Allowed A h g → x.1 = f (Loop.reduce V g) y.1 →
      F.Transit inclusion 1 x y ((Loop.action A v p g).map C)) :
    F.High p 1 x y (N.map C) (N 0 0) := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨g, hg, hx, rfl⟩ := hN
    rw [vacuum]
    exact (ht g hg hx).high
  | zero =>
    rw [Matrix.map_zero _ (map_zero _)]
    exact .zero
  | add _ _ _ _ ih ih' =>
    rw [Matrix.map_add _ (map_add _)]
    exact ih.add ih'
  | smul c _ _ ih =>
    rw [Matrix.map_smul' _ _ _ (map_mul _)]
    exact ih.smul c

private theorem vacuum_target (g : GL d ℤ) :
    (Loop.target A v p f g).submatrix (0, ·) (0, ·) =
      permMatrixHom ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))) := by
  apply Matrix.ext
  intro x y
  rw [target_apply]
  by_cases he : x.2 = y.2 <;> simp [Loop.target, vacuum, Matrix.one_apply, Prod.ext_iff, he]

variable [NumberField K] [NeZero V] {i : RootI K}

omit [Fintype r] [DecidableEq r] in
theorem low_loop {σ : Emb} (hN : N ∈ Loop.lowSpace i A v p f h σ x.1 y.1)
    (ht : ∀ g, Loop.Allowed A h g → x.1 = f (Loop.step A v V σ g) y.1 →
      F.Transit σ 1 x y ((Loop.action A (i.move v σ) p g).map C)) :
    F.Low p σ 1 x y (N.map C) := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨g, hg, hx, P, Q, hP, hQ, rfl⟩ := hN
    rw [Matrix.map_mul, Matrix.map_mul]
    exact (ht g hg hx).sandwich (hP.map _) (hQ.map _)
  | zero =>
    rw [Matrix.map_zero _ (map_zero _)]
    exact .zero
  | add _ _ _ _ ih ih' =>
    rw [Matrix.map_add _ (map_add _)]
    exact ih.add ih'
  | smul c _ _ ih =>
    rw [Matrix.map_smul' _ _ _ (map_mul _)]
    exact ih.smul _

variable {g : GL d ℤ} (a : Loop.Gate i A v p f g h)

private theorem fault :
    Precise (faultPrecision p) 2
      (permMatrixHom ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))))
      (a.model.submatrix (0, ·) (0, ·)) := by
  rw [← zero_add (2 : ℝ)]
  refine Precise.of_error (by unfold faultPrecision; positivity) (target_norm _) ?_
  rw [← vacuum_target (A := A) (v := v), norm_sub_rev, zero_sub, faultPrecision, ← neg_mul]
  exact (opNorm_submatrix_le (a.model - Loop.target A v p f g) _ (Prod.mk_right_injective _)).trans a.fault

private theorem spread (σ : Emb) :
    (a.mat.map C).map (MvPolynomial.map (σ := Vars L) σ) =
      (a.mat.map σ).map C :=
  Matrix.ext fun _ _ => MvPolynomial.map_C ..

private theorem height : GateHeight (expense p) (a.mat.map (C (σ := Vars L))) := by
  have : Loop.cost p ≤ expense p :=
    le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
      (le_add_of_nonneg_right (light_nonneg _))
  obtain ⟨D, hd, he⟩ := a.clears
  refine GateHeight.mono ⟨D, hd, ?_, ?_⟩ this
  · intro x y
    rw [map_apply, ← map_mul, C_mem_ints]
    exact he x y
  · intro σ
    rw [spread]
    exact (opNorm_map_le _ _ (fun _ => (MvPolynomial.norm_C _).le)).trans (a.house _)

private theorem precise {σ : Emb} {D} (he : ‖a.mat.map σ - D‖ ≤ Loop.noise p) :
    Precise (precision p) (expense p)
      ((a.mat.map C).map (MvPolynomial.map (σ := Vars L) σ)) (D.map C) := by
  rw [spread]
  refine ((Precise.of_error (precision_nonneg p) (a.house σ) ?_).mono
    (le_add_of_nonneg_right (light_nonneg p))).map _ (fun _ => (MvPolynomial.norm_C _).le)
  exact he.trans (Real.exp_le_exp.mpr (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (cost_nonneg p)))

include a in
/-- Use a loop gate. On the sheet part we have a modular action; each
step allowed in the model is expected to transport the frames exactly. -/
theorem works_of_gate
    (high : ∀ x y : r × Buffer p, ∀ u, Loop.Allowed A h u →
      x.1 = f (Loop.reduce V u) y.1 →
      F.Transit inclusion 1 x y ((Loop.action A v p u).map C))
    (low : ∀ σ, ∀ x y : r × Buffer p, ∀ u, Loop.Allowed A h u →
      x.1 = f (Loop.step A v V σ u) y.1 →
      F.Transit σ 1 x y ((Loop.action A (i.move v σ) p u).map C)) :
    F.Works p 1 ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))) := by
  unfold Works
  simp only [Nat.cast_one, one_mul]
  refine ⟨_, _, _, height a, precise a a.precise, fault a, ?_, ?_⟩
  · intro x y
    exact high_loop (a.high x y) (high x y)
  · intro σ hσ
    obtain ⟨P, B, hP, hB, he⟩ := a.low σ hσ
    refine ⟨_, P.map C, precise a he, ?_, fun x y => low_loop (hP x y) (low σ x y)⟩
    rw [Matrix.map_add _ (map_add _), add_sub_cancel_left]
    exact hB.map C

end Frames

/-! ## Availability for the phase program -/

variable {K : Type} [Field K] [NumberField K]
variable {A : Arm K d} {v : InfinitePlace K}

open Filter

namespace Cmd

def Ready (i : RootI K) (p : Pace L) (H : ℕ) : Cmd A v → Prop
  | .plain cmd => cmd.bound ≤ H
  | .loop g _ =>
    ∀ {V : ℕ} [NeZero V], 2 ≤ V → V ≤ Pace.K L (depth L) →
      ∀ {S : Type} [Fintype S] [DecidableEq S] (f : GL d (ZMod V) →* Equiv.Perm S),
        (∀ s, Function.Injective (fun z => f z s)) →
          Nonempty (Loop.Gate i A v p f g H)

variable {i : RootI K} (hl : A.Lifted Loop.GatePrimitives i)

include hl

theorem eventually_ready (cmd : Cmd A v) :
    ∃ c : ℕ, ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ H, 2 ^ (c * R L) ≤ H → cmd.Ready i p H := by
  cases cmd with
  | plain cmd =>
    refine ⟨cmd.bound, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL
    refine Eventually.of_forall fun p H hH => le_trans ?_ hH
    exact le_trans (Nat.le_mul_of_pos_right _ (by unfold R; positivity))
      (Nat.lt_two_pow_self.le)
  | loop g hg =>
    obtain ⟨c, hc⟩ := Loop.available_of_lifted hl hg
    refine ⟨c, ?_⟩
    filter_upwards [hc] with L hL
    filter_upwards [hL] with p hp
    intro H hH V _ hv hv' S _ _ f hf
    exact (hp hv hv' f hf).map fun a => a.mono hH

theorem eventually_list_ready (l : List (Cmd A v)) :
    ∃ c : ℕ, ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ H, 2 ^ (c * R L) ≤ H →
      ∀ cmd ∈ l, Ready i p H cmd := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons cmd l ih =>
    obtain ⟨c, hc⟩ := eventually_ready hl cmd
    obtain ⟨e, he⟩ := ih
    refine ⟨max c e, ?_⟩
    filter_upwards [hc, he] with L hc he
    filter_upwards [hc, he] with p hc he
    intro H hH cmd' hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hc H (le_trans (by gcongr; simp) hH)
    · exact he H (le_trans (by gcongr; simp) hH) _ hm

end Cmd

/-! ## Executing the swap -/

open Seed (Cells)

abbrev Ambient (p : Pace L) (d : Type) [Fintype d] [DecidableEq d] (U V : ℕ) :=
  Sheet d (Cells L) U V × Buffer p

namespace Stage

variable {U V H : ℕ} [NeZero V]
variable (S : Stage A L U V H)

def frames (p : Pace L) : Frames L d (Ambient p d U V) where
  G σ x := S.gauge σ x.1.1
  Nice σ n x := S.Nice σ n x.1.1

variable {S} {p : Pace L}

theorem transit_of_traverses {σ : Emb} {x y : Ambient p d U V} {B : Block p d}
    (h : S.Traverses σ y.1.1 x.1.1 B) :
    (S.frames p).Transit σ 1 x y B :=
  fun t hy => h t hy

variable [NeZero U]

theorem works_swap (hv : 2 ≤ V) (hv' : V ≤ Pace.K L (depth L))
    (hb : S.SmallBound p)
    (hr : ∀ cmd ∈ Cmd.program A S.v, Cmd.Ready S.i p H cmd) :
    (S.frames p).Works p (length A S.v) (swap S.T) := by
  refine induction_swap A S.v S.T _ .one (fun h h' => h.mul h') ?_ ?_
  · exact Frames.works_of_trivial (fun σ y =>
      transit_of_traverses (S.traverses_one σ y.1.1 _))
  intro cmd hcmd x hx
  have hc := hr cmd hcmd
  cases cmd with
  | plain cmd =>
    refine Frames.works_of_exact (fun y => S.direct (cmd.step (x y.1.2)) _) ?_ ?_
    · intro y
      rw [Nat.cast_one, one_mul]
      exact (hb _ (cmd.small hc (hx _))).trans (Real.exp_le_exp.mpr (light_le_expense _))
    · intro σ y
      exact transit_of_traverses (S.traverses_simple σ y.1.1 _ cmd hc (hx y.1.2))
  | loop g hg =>
    obtain ⟨a⟩ := hc hv hv' (sheetAction (C := Cells L) (U := U)) sheetAction_free
    simp only [Cmd.step, controlled_loop]
    refine Frames.works_of_gate a ?_ ?_
    · intro s t u hu he
      apply transit_of_traverses
      rw [he]
      exact S.traverses_loop_high _ p hu
    · intro σ s t u hu he
      apply transit_of_traverses
      rw [he]
      exact S.traverses_loop σ _ p hu

end Stage
end OAI.NumberTheory.Transcendence.CurvePeriods.Swap

end
end
end
