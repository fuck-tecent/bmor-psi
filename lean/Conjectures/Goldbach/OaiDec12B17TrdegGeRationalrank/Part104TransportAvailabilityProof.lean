import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part036PolylogShape
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part052HeightBudget
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part066JetRealization
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part082MarkingComparison
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part088SimultaneousMarkings
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part099PathComposition

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.PathTransport
section

/-!
# Archimedean and finite-place transport along a torus path

The archimedean comparison records the initial and final marking
corrections. At a finite place the arc realization factors through the
common realization, a permutation, and a final adapted operator.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice TorusPaths Filter
variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}

namespace SimultaneousMarking
variable (l : SimultaneousMarking A s u) (r : PolylogEncodingShape P.h P.sel)
variable (v : PermutationRepresentation s L r.shape) (w : WidthProfile)

/-- Correction for polylog frame at end of trip. -/
def offset (arc : Bool) (i : s.f.I) : ThetaLimit n → MatrixModels.R L (s.band i) :=
  let U := Finset.univ.erase ThetaLimit.v
  mask (if arc then U.erase ThetaLimit.w else U) (l.shade arc i)

lemma offset_x (i j) : l.offset true i (.x j) = 0 := by
  unfold offset mask
  simp [shade_x]

/-- Final marking relabel. -/
def final (arc : Bool) (i : s.f.I) :=
  r.shape.twist (l.χ i) (l.offset arc i)

/-- Common → arc relabel on loc side (before W). -/
def switch (α : (P.job d).P) (i : s.f.I) :=
  r.shape.trans (l.shift α i)

/-- Switching as a permitted command. -/
def flip (α : (P.job d).P) : MetricComparison.PairedOperator s.f (v.productRack w) :=
  MetricComparison.PairedOperator.perm _ _ (fun i b => v.prodAction w (s.f.n i) b (l.switch r α i))

lemma flip_arch (α i) :
    (l.flip r v w α).arch i = v.toEndomorphisms w i (l.switch r α i) := rfl

lemma flip_ok (α) : (l.charge α).permit.arc.ok (l.flip r v w α) := by
  obtain ⟨δ,hδ⟩ := l.adapt α
  refine (l.charge α).permit_arc_perm (fun m b tok =>
    v.prodAction w m b (r.shape.trans (δ m tok.1))) ?_
  exact hδ.mono fun i hi => hi.mono fun b hb =>
    congrArg (fun x => v.prodAction w (s.f.n i) b (r.shape.trans x)) hb.symm

end SimultaneousMarking

structure PathTransport (l : SimultaneousMarking A s u) (r : PolylogEncodingShape P.h P.sel)
    {v : PermutationRepresentation s L r.shape} {w : WidthProfile} (g : TransportFamily v w) (α : (P.job d).P) where
  total : Bool → MetricComparison.PairedOperator s.f (v.productRack w)
  last : MetricComparison.PairedOperator s.f (v.productRack w)
  common_ok : (l.charge α).permit.same.ok (total false)
  arc_ok : (l.charge α).permit.arc.ok (total true)
  last_ok : (l.charge α).permit.arc.ok last
  arch (arc : Bool) (i) : (total arc).arch i =
    v.toEndomorphisms w i (l.final r arc i) * g.total arc i * (v.toEndomorphisms w i (r.shape.scale (l.χ i)⁻¹))⁻¹
  last_arch (i) : ∃ c : MatrixModels.R L (s.band i),
    last.arch i =
      v.toEndomorphisms w i (l.final r true i) * g.last i *
      v.toEndomorphisms w i (r.shape.trans (Pi.single ThetaLimit.w c)) * (v.toEndomorphisms w i (l.final r true i))⁻¹
  loc : (total true).EventuallyEqLocal (last * l.flip r v w α * total false)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.FrameCost
section

/-!
# Cost bounds for marked transport

The cost interface supplies bounded local realizations of the finite
Fourier transport operators.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice TorusPaths Filter

section
variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}

variable [Fact L.Prime]

def SimultaneousMarking.port (l : SimultaneousMarking A s u) (r : PolylogEncodingShape P.h P.sel)
    (v : PermutationRepresentation s L r.shape) (w : WidthProfile)
    (c : ℕ → r.shape.Code) (e : PathStep (ThetaLimit n)) (arc : Bool)
    (S : Shot) (m b : ℕ) : Matrix.GeneralLinearGroup (v.productRack w m b) ℂ :=
  (l.mark m).port arc S r (c m) e (w.width m b) (v.act m b)

end

/--
Commands given by the arithmetic ports have low-cost Laurent recipes.

At `arc=false` (common case) we can submit the gates for either pricing test;
arc needs the arc test.
-/
def FrameCost : Prop :=
  ∀ [HasFullValueGroup] [StateSpace.Facts] {p n L : ℕ} [Fact p.Prime] [Fact L.Prime], L ≠ p →
  ∀ {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
    {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}
    (l : SimultaneousMarking A s u) (r : PolylogEncodingShape P.h P.sel)
    (v : PermutationRepresentation s L r.shape) (w : WidthProfile), w.ScaleBounded (P.job d) →
  ∀ (α : (P.job d).P) (c : ℕ → r.shape.Code)
    (e : PathStep (ThetaLimit n)) (arc test : Bool), arc ≤ test →
    (∀ᶠ m in D.U, Fueled r (c m) e arc (D.clock.k m) D.clock.a) →
    ∀ g : MetricComparison.PairedOperator s.f (v.productRack w),
      (∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
        evalGL b (g.arch i) =
          l.port r v w c e arc (l.screen.shot i b) (s.f.n i) b ∧
        g.loc i b =
          l.port r v w c e arc ((l.charge α).shot test i b) (s.f.n i) b) →
      ((l.charge α).scope test).ok g

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TransportAvailability
section

/-!
# Transport along a coded torus path

A choice of code for each leg determines the corresponding path comparison.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice TorusPaths Calibration

section
variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

def TwoStageEncoding.leg {r : PolylogEncodingShape P.h P.sel} (g : TwoStageEncoding B r) (i : I) (e : PathStep (ThetaLimit n)) :
    r.shape.Code :=
  e.selectExceptional (g.code i false) (g.code i true)

end

def Calibration.HasPathTransport : Prop :=
  ∀ [HasFullValueGroup] [StateSpace.Facts] {p n L : ℕ} [Fact p.Prime] [Fact L.Prime], L ≠ p →
  ∀ {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet D.clock z t tc L} {B : Base P} {r : PolylogEncodingShape P.h P.sel}
    (g : TwoStageEncoding B r)
    {d : ℕ} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p} (l : SimultaneousMarking g.preset s u)
    {v : PermutationRepresentation s L r.shape} {w : WidthProfile} (y : TransportFamily v w),
    w.ScaleBounded (P.job d) → y.MatchesFrames ThetaLimit.v ThetaLimit.w g.leg l.logs →
      ∀ α, Nonempty (PathTransport l r y α)

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TransportTelescoping
section

/-!
# Telescoping arithmetic transport along torus legs

Interior marking changes cancel in the product of legwise transports,
leaving the final archimedean and finite-place comparisons.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice TorusPaths Filter
variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}

namespace SimultaneousMarking

variable (l : SimultaneousMarking A s u) (r : PolylogEncodingShape P.h P.sel)
variable {v : PermutationRepresentation s L r.shape} {w : WidthProfile} (g : TransportFamily v w) (α : (P.job d).P)

variable (v w) in
def label (arc : Bool) (i) (U) :=
  v.toEndomorphisms w i (r.shape.twist (l.χ i) (mask U (l.shade arc i)))

variable (v w) in
lemma label_empty (arc i) :
    l.label r v w arc i ∅ = v.toEndomorphisms w i (r.shape.scale (l.χ i)⁻¹) := by
  unfold label
  rw [show mask ∅ (l.shade arc i) = 0 from funext fun _ => by simp [mask],
    Polylogarithm.Shape.twist, Polylogarithm.Shape.trans_zero, mul_one]

def ride (arc : Bool) (i) (e : PathStep (ThetaLimit n)) : v.endomorphisms w i :=
  l.label r v w arc i (e.dst .v .w) * g.leg arc i e *
    (l.label r v w arc i (e.src .v))⁻¹

variable (v w)
def swift (i : s.f.I) (b : ℕ) (U) :=
  evalGL b (v.toEndomorphisms w i (r.shape.trans (mask U (l.shift α i))))

lemma swift_empty (i b) : l.swift r v w α i b ∅ = 1 := by
  unfold swift
  rw [show mask ∅ (l.shift α i) = 0 from funext fun _ => by simp [mask],
    Polylogarithm.Shape.trans_zero, map_one, map_one]

lemma swift_end (i b) : l.swift r v w α i b ((Finset.univ.erase (ThetaLimit.v (n := n)))) = (l.flip r v w α).loc i b := by
  unfold swift
  have : mask ((Finset.univ.erase (ThetaLimit.v (n := n)))) (l.shift α i) = l.shift α i := by
    funext q
    by_cases h : q = .v
    · simp [h, mask, l.shift_support _ _ .v (by simp)]
    · simp [mask, h]
  rw [this]
  rfl

variable {v w}

lemma label_last (i) :
    l.label r v w true i ((Finset.univ.erase (ThetaLimit.v (n := n)))) =
      v.toEndomorphisms w i (l.final r true i) *
      v.toEndomorphisms w i (r.shape.trans (Pi.single ThetaLimit.w (l.shade true i .w))) := by
  have h : mask ((Finset.univ.erase (ThetaLimit.v (n := n)))) (l.shade true i) =
      l.offset true i + Pi.single ThetaLimit.w (l.shade true i .w) := by
    funext q
    by_cases h : q = .w <;> simp [mask, offset, h]
  unfold label final
  rw [h, ← map_mul, Polylogarithm.Shape.twist, Polylogarithm.Shape.trans_add, ← mul_assoc]
  rfl

lemma passage
    (c : Bool → PathStep (ThetaLimit n) → MetricComparison.PairedOperator s.f (v.productRack w))
    (ok : ∀ arc e, PathStep.Allowed arc e →
      (if arc then (l.charge α).permit.arc else (l.charge α).permit.same).ok (c arc e))
    (arch : ∀ arc e i, (c arc e).arch i = l.ride r g arc i e)
    (loc : ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, ∀ e, e ≠ .w →
      (c true e).loc i b * l.swift r v w α i b (e.src .v) =
      l.swift r v w α i b (e.dst .v .w) * (c false e).loc i b) :
    Nonempty (PathTransport l r g α) := by
  have okv (arc : Bool) :
      (if arc then (l.charge α).permit.arc else (l.charge α).permit.same).ok (prefixProduct (c arc)) :=
    let scope := if arc then (l.charge α).permit.arc else (l.charge α).permit.same
    prefixProduct_mem scope.ok scope.one (fun _ _ => scope.mul) _ (fun _ h => ok _ _ (fun h' => absurd h' h))
  have okl : (l.charge α).permit.arc.ok (c true .w) := ok _ _ (fun _ => rfl)
  refine ⟨⟨fun arc => if arc then c true .w * prefixProduct (c arc) else prefixProduct (c arc),
    c true .w, okv false, (l.charge α).permit.arc.mul okl (okv true), okl, ?_, ?_, ?_⟩⟩
  · intro arc i
    refine eq_mul_inv_iff_mul_eq.mpr ?_
    have ha : (prefixProduct (c arc)).arch i * v.toEndomorphisms w i (r.shape.scale (l.χ i)⁻¹) =
        l.label r v w arc i ((Finset.univ.erase (ThetaLimit.v (n := n)))) * g.prefixTransport arc i := by
      rewrite [← label_empty l r v w arc,
        map_prefixProduct (fun t : MetricComparison.PairedOperator s.f (v.productRack w) => t.arch i) rfl (fun _ _ => rfl)]
      refine telescope_prefixProduct (Q := ThetaLimit n) .v .w (g.leg arc i) (fun e => (c arc e).arch i)
        (l.label r v w arc i) (fun e _ => ?_)
      rw [arch, ride, inv_mul_cancel_right]
    cases arc
    · exact ha
    · change (c true .w).arch i * (prefixProduct (c true)).arch i * _ =
        v.toEndomorphisms w i (l.final r true i) * (g.last i * g.prefixTransport true i)
      rewrite [mul_assoc, ha, arch, ride, ← mul_assoc, PathStep.src, inv_mul_cancel_right, mul_assoc]
      rfl
  · intro i
    use -l.shade true i .w
    rw [arch, ride, PathStep.src, l.label_last,
      mul_inv_rev, ← mul_assoc,
      Pi.single_neg, Polylogarithm.Shape.trans_neg, map_inv]
    rfl
  · filter_upwards [loc] with i hi
    filter_upwards [hi] with b hb
    have hl : (prefixProduct (c true)).loc i b = (l.flip r v w α).loc i b * (prefixProduct (c false)).loc i b := by
      rewrite [← swift_end, ← mul_one ((prefixProduct (c true)).loc i b), ← swift_empty l r v w α i b]
      rewrite [map_prefixProduct (fun t : MetricComparison.PairedOperator s.f (v.productRack w) => t.loc i b) rfl (fun _ _ => rfl)]
      rewrite [map_prefixProduct (fun t : MetricComparison.PairedOperator s.f (v.productRack w) => t.loc i b) rfl (fun _ _ => rfl)]
      exact telescope_prefixProduct (Q := ThetaLimit n) .v .w (fun e => (c false e).loc i b) (fun e => (c true e).loc i b)
        (l.swift r v w α i b) hb
    simp only [↓reduceIte, Bool.false_eq_true, MetricComparison.PairedOperator.loc_mul, mul_assoc, hl]

end SimultaneousMarking
end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.PathComparison
section

/-!
# Realizing a torus path by arithmetic transport

The local cost estimates and exact archimedean formulas combine along a
finite sequence of marked torus legs.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice TorusPaths Filter
variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}

variable [Fact L.Prime]

namespace SimultaneousMarking

variable (l : SimultaneousMarking A s u) (r : PolylogEncodingShape P.h P.sel)
variable (v : PermutationRepresentation s L r.shape) (w : WidthProfile)

lemma port_eq_arc (c e α) {arc test : Bool} (h : arc ≤ test) (i b) :
    l.port r v w c e arc ((l.charge α).shot test i b) (s.f.n i) b =
    l.port r v w c e arc ((l.charge α).shot true i b) (s.f.n i) b := by
  cases test
  · obtain rfl : arc = false := by cases arc; rfl; exact absurd h (by decide)
    have hr : (l.mark (s.f.n i)).root false ((l.charge α).shot false i b) =
        (l.mark (s.f.n i)).root false ((l.charge α).shot true i b) := by
      funext q; cases q <;> rfl
    unfold port Marks.port Marks.stay
    rw [hr]
    rfl
  · rfl

variable {v w}

/-- The arithmetic step with prescribed arch ride. -/
def stroke (c : ℕ → PathStep (ThetaLimit n) → r.shape.Code) (g : TransportFamily v w) (α : (P.job d).P)
    (arc : Bool) (e : PathStep (ThetaLimit n)) : MetricComparison.PairedOperator s.f (v.productRack w) where
  arch i := l.ride r g arc i e
  loc i b := l.port r v w (fun m => c m e) e arc ((l.charge α).shot true i b) (s.f.n i) b

omit [HasFullValueGroup] [Fact L.Prime] in
lemma eval_turn_eq_mode (v : PermutationRepresentation s L r.shape) (w : WidthProfile) (i b g) :
    evalGL b (v.toEndomorphisms w i g) = OAI.LinearAlgebra.Matrix.permuteJets (w.width (s.f.n i) b) (v.act (s.f.n i) b g) := by
  rw [v.toEndomorphisms_eq_parallel]
  apply Units.ext
  rfl

lemma outing (cost : FrameCost) (ne : L ≠ p) (thin : w.ScaleBounded (P.job d))
    (c : ℕ → PathStep (ThetaLimit n) → r.shape.Code)
    (fuel : ∀ᶠ m in D.U, ∀ arc e, PathStep.Allowed arc e → Fueled r (c m e) e arc (D.clock.k m) D.clock.a)
    (g : TransportFamily v w) (match_geo : g.MatchesFrames ThetaLimit.v ThetaLimit.w c l.logs)
    (α : (P.job d).P) :
    Nonempty (PathTransport l r g α) := by
  have fuel' := s.f.tendsto.eventually fuel
  refine l.passage r g α (l.stroke r c g α) ?_ (fun _ _ _ => rfl) ?_
  · intro arc e he
    have hs (test) (hle : arc ≤ test) :
        ((l.charge α).scope test).ok (l.stroke r c g α arc e) := by
      refine cost ne l r v w thin α (fun m => c m e) e arc test hle
        (fuel.mono fun _ hi => hi _ _ he) _ ?_
      filter_upwards [fuel', l.arch_good, l.phase, l.arch_mark, match_geo arc e he] with i fi gi pi mi hi
      filter_upwards [gi, pi, mi, hi] with b gb pb mb hb
      refine ⟨?_, (l.port_eq_arc r v w (fun m => c m e) e α hle i b).symm⟩
      change evalGL b (l.ride r g arc i e) = _
      unfold ride label
      rewrite [map_mul, map_mul, map_inv, hb, eval_turn_eq_mode, eval_turn_eq_mode]
      exact ((gb arc).arch (w.width (s.f.n i) b) (v.act (s.f.n i) b)
        (r := r) (c := c (s.f.n i) e) (e := e) (fi arc e he) (fun _ => rfl)
        (l.logs arc i b) (l.χ i) (l.shade arc i) pb (mb arc)).symm
    cases arc
    · exact ⟨hs false le_rfl, hs true (by decide)⟩
    · exact hs true le_rfl
  · filter_upwards [fuel', l.loc_good α, l.loc_mark α] with i fi gi mi
    filter_upwards [gi, mi] with b gb mb
    intro e he
    unfold swift
    rewrite [eval_turn_eq_mode, eval_turn_eq_mode]
    exact Marks.Good.loc (w.width (s.f.n i) b) (v.act (s.f.n i) b)
      (r := r) (c := c (s.f.n i) e) (e := e)
      (fun arc => gb arc true)
      (fun arc => fi arc e (fun h => absurd h he)) (l.shift α i) mb

end SimultaneousMarking

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TransportAvailabilityProof
section

/-!
# Existence of transport along coded paths

The exponent admissibility conditions of the program ensure the
existence of all necessary legwise arithmetic transports.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open TorusPaths

section

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

private lemma fueled {r : PolylogEncodingShape P.h P.sel} (g : TwoStageEncoding B r) (i : I)
    (arc) (e) (h : PathStep.Allowed arc e) :
    Fueled r (g.leg i e) e arc (C.k i) C.a := by
  intro m hm
  have hs := (r.shape.mem_active.mp hm).1
  cases e with
  | log => simp [TwoStageEncoding.leg, PathStep.selectExceptional] at hs
  | v =>
    change m ∈ r.shape.support (g.code i false) at hs
    refine ⟨?_, g.pos hs, by simp [PathStep.src], by simp [PathStep.dst]⟩
    cases arc
    · exact g.fits hs
    · exact (g.fits hs).arc (C.one_lt_k i).le (C.a_lt.le.trans (by norm_num))
  | w =>
    obtain rfl := h rfl
    change m ∈ r.shape.support (g.code i true) at hs
    refine ⟨g.fits hs, g.pos hs, by simp [PathStep.src], by simp [PathStep.dst]⟩

end

theorem HasPathTransport.of_frameCost (cost : FrameCost) : HasPathTransport := by
  intro _ _ p n L _ _ ne D z t tc P B r g d s u l v w y thin matches_geo α
  exact l.outing r cost ne thin g.leg (.of_forall (fueled g)) y matches_geo α

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
