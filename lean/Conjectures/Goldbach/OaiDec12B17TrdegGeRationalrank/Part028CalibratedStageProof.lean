import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part056Square
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part090System
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part097RecordBounds
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part118Existence
import Mathlib.Analysis.Real.Cardinality
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part016CalibrationGrid

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage
section

/-!
# Parameters for flag measurements

Fix a state-space model with its archimedean flag measurement, selected scales,
degree cutoff, and bandwidth. Adapted from the complex Schanuel measurement
system in `Schanuel.Specialization.MeasurementSystem`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

namespace CalibrationProblem
variable (j : CalibrationProblem p)

/-- Induced scale. Same as `j.d.clock.along f.n f.tendsto`, using
`plan.K` for good reduction behavior with the StateSpace and ThermalSystem APIs. -/
abbrev zoom (f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales j.plan) : GrowthScale f.I where
  U := f.V
  k i := j.plan.K (f.n i)
  k_large _ := j.plan.two_le_K _
  grows := f.K_grows
  a := j.d.a
  a_pos := j.d.a_pos
  a_lt := j.d.a_lt

abbrev ramp (f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales j.plan) : MovingFlags.LogScale f.V :=
  ⟨(j.zoom f).k, (j.zoom f).grows⟩

abbrev special (f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales j.plan) (s : ℝ) (hs : s ∈ j.d.clock.interval) :
    MovingFlags.LogScale f.V where
  height i := (j.waist s hs).S (f.n i)
  grows := (j.waist s hs).S_grows.comp f.tendsto

end CalibrationProblem

variable [StateSpace.Facts]

/-- The archimedean stage: has a measurement device at the given depth. -/
structure MeasurementStage (j : CalibrationProblem p) where
  f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales j.plan
  A : f.I → StateSpace
  /-- Depth exponent. -/
  s : ℝ
  s_mem : s ∈ j.d.clock.interval
  /-- Maximum profile weight/degree. -/
  N : ℕ
  /-- Measurement radius (times the tick gives the half-bandwidth). -/
  R : ℕ
  R_big : 2 * N + 1 ≤ R
  m : MovingFlags.Measurement (⟨f.scale, A⟩ : Growth.ScaledFamily f.I) (j.ramp f) (j.special f s s_mem)
    N R j.d.clock.activity

namespace MeasurementStage
variable {j : CalibrationProblem p} (s : MeasurementStage j)

abbrev w := j.waist s.s s.s_mem
abbrev clock := j.zoom s.f
abbrev batch : Growth.ScaledFamily s.f.I := ⟨s.f.scale, s.A⟩
abbrev K := j.ramp s.f
abbrev S := j.special s.f s.s s.s_mem

lemma S_eq (i : s.f.I) : s.S.height i = s.clock.k i ^ s.s := rfl

/-- Prescribed bit width. -/
abbrev bits (n : ℕ) : ℕ := WeightCut.band s.R (j.plan.K n)

/-- Bit width at the stage refinement (the measuring screen). -/
abbrev band (i : s.f.I) : ℕ := s.bits (s.f.n i)

lemma band_eq : s.band = MovingFlags.screen s.K s.R := rfl

lemma bits_tendsto :
    Tendsto (fun n => (s.bits n : ℝ) * Real.log 2 / Real.log (j.plan.K n))
      j.plan.U (𝓝 (2 * (s.R : ℝ))) :=
  (WeightCut.band_tendsto s.R).comp j.plan.K_grows

lemma weight_tendsto : Tendsto s.batch.weight s.f.V (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp s.f.K_grows)

lemma width_tendsto :
    Tendsto (fun i => s.batch.weight i * s.band i)
      s.f.V (𝓝 (2 * s.R / Real.log 2)) := by
  refine ((s.bits_tendsto.comp s.f.tendsto).div_const _).congr fun i => ?_
  dsimp only [Function.comp_apply]
  rw [div_right_comm, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', div_eq_inv_mul]

/-- Scaled width of ComplexDigits wires. -/
lemma bus_tendsto (L : Type) [Finite L] :
    Tendsto (fun i => s.batch.weight i * width (ComplexDigits (s.band i) L))
      s.f.V (𝓝 (Nat.card L * (4 * (s.R : ℝ)))) := by
  have h := (s.bits_tendsto.comp s.f.tendsto).const_mul 2
  rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h
  refine (h.const_mul (Nat.card L : ℝ)).congr fun i => ?_
  rw [ComplexDigits.width_eq]
  change _ * (2 * (_ * _ / Real.log _)) = (Real.log _)⁻¹ * _
  dsimp only [band]
  ring

lemma bus_bdd (L : Type) [Finite L] :
    ∃ c : ℝ, ∀ᶠ i in s.f.V, s.batch.weight i * width (ComplexDigits (s.band i) L) ≤ c := by
  obtain ⟨c, hc⟩ := exists_gt (Nat.card L * (4 * (s.R : ℝ)))
  exact ⟨c, (s.bus_tendsto L).eventually (ge_mem_nhds hc)⟩

/-- Word register at the calibration plan.
This version uses the caller's ComplexDigits instances. -/
abbrev words (L : Type) [Fintype L] [DecidableEq L] : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Rack :=
  OAI.NumberTheory.Transcendence.Schanuel.Calibration.bandRack (fun n => ComplexDigits (s.bits n) L)

lemma sized_words (L : Type) [Fintype L] [DecidableEq L] : j.plan.Sized (s.words L) :=
  j.plan.sized_bandRack_of_block _ (s.f.sized_block _ (s.bus_bdd L))

lemma warm_words (L : Type) [Fintype L] [DecidableEq L] (n : ℕ) :
    ((s.words L).post j.plan n).Warm :=
  j.plan.warm_bandRack _ n

end MeasurementStage
end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementData
section

/-!
# Thermal and transmission data

Auxiliary data for a measurement stage, including the paired state family and
broadcasts that transmit recentered flags at the single archimedean slot.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p}

/-- MeasurementData equipment. -/
structure MeasurementData (s : MeasurementStage j) where
  E : Pairing.StateFamily s.f
  [kit (i v) : (E i v).Kit]
  B : s.f.I → Broadcast
  T : ∀ i, Transmission (E i ()) (j.plan.pattern (s.f.n i)) (B i) (s.A i)
  H : Pairing.ClosedPairs s.f s.w E

instance fieldbpd153p0 : OAI.projectionType (@MeasurementData.kit) := @MeasurementData.kit

variable {s : MeasurementStage j}

abbrev MeasurementData.engine (b : MeasurementData s) (i : s.f.I) := b.E i ()

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.CalibratedStage
section

/-!
# Existence of a calibrated measurement stage

The measurement has activity at least a/48 for each fixed band, independently of its width.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Pairing

/-- Carry additional requirements, such as comparison tests, on the calibration. -/
abbrev MeasurementStage.Rider {p : ℕ} [Fact p.Prime] (j : CalibrationProblem p) :=
  ∀ (f : SelectedScales j.plan) (E : StateFamily f) (w : Waist j.plan), ClosedPairs f w E → Prop

/-- From admissible pairs at every waist, obtain a measurement stage satisfying
the same calibration requirements. -/
def CalibratedStageExistence : Prop :=
  ∀ [StateSpace.Facts] {p : ℕ} [Fact p.Prime] (j : CalibrationProblem p) (r : MeasurementStage.Rider j),
    (∃ (f : SelectedScales j.plan) (E : StateFamily f),
      (∀ i v, Nonempty (E i v).Kit) ∧ ∀ w, ∃ H, r f E w H) →
    ∀ N R₀ : ℕ, ∃ (s : MeasurementStage j) (b : MeasurementData s), s.N = N ∧ R₀ ≤ s.R ∧ r s.f b.E s.w b.H

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.CalibratedStageProof
section

/-!
# Constructing a calibrated measurement stage

The active-filtration theorem and the measurement theorem of complex Schanuel produce the required measurements.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Pairing MovingFlags Filter

theorem CalibratedStageExistence.of_filtration
    [TransmissionLaw] (grid : GridData.FiltrationExists) [MeasurementExistence] : CalibratedStageExistence := by
  intro _ p _ j r h N R₀
  obtain ⟨f, E, kit, admissiblePair⟩ := h
  let : ∀ i v, (E i v).Kit := fun i v => (kit i v).some
  choose B A tr using fun i => TransmissionLaw.exists_tr (E i ()) (j.plan.pattern (f.n i))
  let M := Specialization.mantle f (fun i _ => A i) ()
  let β := 1 - j.d.a / 16
  have bpos : 0 < β := by unfold β; linarith only [j.d.a_lt]
  have bhi : β < 1 := by unfold β; linarith only [j.d.a_pos]
  have sig : Nonempty (ActiveFiltration M β j.d.clock.activity) := by
    have act : j.d.clock.activity = (1 - β) / 3 := by
      change j.d.a / 48 = _
      unfold β
      ring
    rw [act]
    refine grid M (Specialization.mantle_shallow ..) ?_ β bpos bhi
    exact fun i => ⟨⟨ℕ, j.plan.sky _, rfl, E i (), inferInstance,
      j.plan.pattern _, rfl, B i, (tr i).some⟩⟩
  obtain ⟨bad, count, fire⟩ := MeasurementExistence.measure sig.some bhi N
  have fresh : ¬ Set.Ioo (1 - j.d.a / 4) (1 - j.d.a / 8) ⊆ bad := by
    intro sub
    have := Cardinal.Real.Ioo_countable_iff.mp (count.mono sub)
    linarith only [this, j.d.a_pos]
  obtain ⟨x, ⟨lo, hi⟩, hx⟩ := Set.not_subset.mp fresh
  have xpos : 0 < x := by linarith only [lo, j.d.a_lt]
  have xhi : x < β := by unfold β; linarith only [hi, j.d.a_pos]
  obtain ⟨R, big, ⟨m⟩⟩ := ((eventually_ge_atTop (max R₀ (2 * N + 1))).and
    (fire x xpos xhi hx)).exists
  -- Choose admissible pairs for the selected waist.
  let s : MeasurementStage j := ⟨f, A, x, ⟨lo.le, hi.le⟩, N, R, max_le_iff.mp big |>.2, m⟩
  obtain ⟨H, hH⟩ := admissiblePair s.w
  exact ⟨s, ⟨E, B, fun i => (tr i).some, H⟩, rfl, max_le_iff.mp big |>.1, hH⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
