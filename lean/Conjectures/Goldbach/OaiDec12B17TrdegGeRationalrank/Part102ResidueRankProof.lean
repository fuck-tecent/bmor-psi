import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part041TangentDimension
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part066JetRealization
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part071DenominatorBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part074ConcentratedShifts
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part078JacobianSpecialization
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part084MeasurementComparison
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part090ResidueCoordinates
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part092Obstruction
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part097TraceBounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ResidueRankStatement
section

/-!
# Statement of the residue rank estimates

From the approximation data, contact equations, and controlled arc, construct an
encoding whose residue realizations meet every filtered rank test.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open OAI.NumberTheory.Transcendence.Schanuel Calibration

def ResidueRankEstimates : Prop :=
  ∀ [StateSpace.Facts] {p n L : ℕ} [Fact p.Prime] {D : IntegralScale}
    {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    (P : Packet D.clock z t tc L)
    (T : BoundedJacobianSystem D.clock P.h P.b)
    (d R : ℕ) (hd : 0 < d) (hdR : d < R)
    (H : ArithmeticArcs.ControlledArc R P T.f),
    let r := P.filteredTests T.w d R hd hdR
    ∃ g : TwoStageEncoding H.base r.encodingShape,
      ∀ (s : MeasurementStage (P.job d)) (F : Sprite g.preset s) (E : ℕ),
        r.ResidueTraceRankBounds s.K s.S (fun arc => (g.profile E F arc).act.coor)

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankObstructionSetup
section

/-!
# Realization of the rank obstruction

The calibrated comparison supplies a stage and its measurement inequality for the prescribed rank tests.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis ModelComparison Calibration Tensor.Flat ThermalPrice OAI.NumberTheory.Transcendence.Schanuel.Growth

def RankObstructionSetup : Prop :=
  ∀ [StateSpace.Facts] [HasFullValueGroup] {p n L : ℕ} [Fact p.Prime] [Fact L.Prime], L ≠ p →
    ∀ {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
      (P : Packet D.clock z t tc L)
      (u : LocalPriceExtension p) (v : Profile),
      v.Tight → Score.Conic v → (∀ m, PlaceComparison.HasLocalCouplings u v (P.μ m)) →
      ∀ {B : Calibration.Base P} (w d R : ℕ) (hd : 0 < d) (hdR : d < R),
      let r := P.filteredTests w d R hd hdR
      ∀ g : TwoStageEncoding B r.encodingShape,
      ∃ s, ∃ c : BalancedMeasurement g s, r.Feasible (r.measurements s L c.toMeasuredPair.profile)

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.RankRealization
section

/-!
# Realization of residue rank data

Use the encoding to construct a program whose flags have the prescribed jet
realizations at the chosen archimedean points.
-/

noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open OAI.NumberTheory.Transcendence.Schanuel LocalJets Calibration Encoding Filter MvPolynomial
open scoped OAI.RingTheory.JetNorm

variable {p n L : ℕ} [Fact p.Prime] {D : IntegralScale}
variable {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L}
variable {T : BoundedJacobianSystem D.clock P.h P.b}
variable {d R : ℕ} (hd : 0 < d) (hdR : d < R)
variable (H : ArithmeticArcs.ControlledArc R P T.f)

private def pages (i : ℕ) : InterpolationInput (P.filteredTests T.w d R hd hdR) where
  f := T.f i
  g := H.g
  path := H.Xbar i
  divide := H.Q i

private lemma economy : InterpolationInput.ScoreSystem D.clock H.D0 (pages hd hdR H) where
  f j := ⟨T.degree j, T.size j⟩
  g := D.clock.polynomialBounds_const H.g le_rfl
  path j := ⟨⟨(H.cost_Xbar j).degree, (H.cost_Xbar j).norm⟩, (H.cost_Xbar j).clears⟩
  divide j := ⟨⟨(H.cost_Q j).degree, (H.cost_Q j).norm⟩, (H.cost_Q j).clears⟩

private lemma cost : JetPolynomialFamilyBounds H.base ((P.filteredTests T.w d R hd hdR)).encodingShape (fun i => (pages hd hdR H i).jetPolynomials) := by
  intro o k
  have e : H.base.D = H.D0 ^ (R + 1) := funext H.denom
  rw [e]
  exact (economy hd hdR H).jetPolynomialBounds o k

variable [StateSpace.Facts]
variable {s : MeasurementStage (P.job d)}

private def venue {A : Preset H.base} (F : Sprite A s) : DiagramScale (P.filteredTests T.w d R hd hdR) s.clock where
  page i := pages hd hdR H (s.f.n i)
  torusCenters := F.torusCenters
  economy := ⟨_, (economy hd hdR H).along s.f.tendsto⟩
  x := common_x F
  t := common_t F
  t_rate := t_rate F
  ℓ_rate arc := ℓ_rate F arc true arc
  root i := by
    change aeval (fun _ => F.σ i tc) H.g = 0
    let φ := (F.σ i).toAlgHom.restrictScalars ℤ
    calc
      _ = φ (aeval (fun _ => tc) H.g) := (comp_aeval_apply _ φ H.g).symm
      _ = 0 := by rw [H.root, map_zero]
  near := by
    have hx : ∀ᶠ i in s.clock.U, ∀ j,
        ‖F.σ i (P.b (s.f.n i) j)‖ ≤ Real.exp (s.clock.k i ^ (s.clock.a / 100)) :=
      eventually_all.mpr (fun j => (common_x F j).rate.norm_le
        (div_pos s.clock.a_pos (by norm_num)))
    have hy := y_le F (Real.exp ‖tatePeriod‖)
      (show 2 * s.clock.a / 3 < s.clock.a by linarith only [s.clock.a_pos])
      (by linarith only [s.clock.a_pos])
    have h := H.arch (A := ParameterJet (P.filteredTests T.w d R hd hdR) ℂ) Jet.constant Jet.norm_constant_le
    filter_upwards [s.f.tendsto.eventually h, hx, hy] with i hi xi yi
    let t₀ := centeredParameterJet (P.filteredTests T.w d R hd hdR) (F.y i)
    have ht : ‖t₀‖ ≤ Real.exp (-(s.clock.k i ^ (2 * s.clock.a / 3))) :=
      (Jet.norm_expCoordinate_le _ tatePeriod (fun _ => F.y i) ()).trans yi
    obtain ⟨W, hW, hn⟩ := hi (F.σ i) xi t₀ ht
    have e : Jet.constant t₀ = F.y i := Jet.constant_expCoordinate ..
    rw [e] at hn
    exact ⟨⟨W, hW⟩, hn⟩

theorem exists_program_residueRealization (coder : JetRealization) :
    ∃ g : TwoStageEncoding H.base ((P.filteredTests T.w d R hd hdR)).encodingShape,
      ∀ (s : MeasurementStage (P.job d)) (F : Sprite g.preset s),
        ∃ (v : DiagramScale (P.filteredTests T.w d R hd hdR) s.clock) (S : ResidueRealization v s.s),
          (∀ a, ContactJetData.Maps (moderatePlace s.S) (v.contactJetData false) a → Jet.HasTangentCorankBound (P.h - 1) a.G) ∧
          ∀ E arc, (g.profile E F arc).act.coor = S.coor arc := by
  obtain ⟨g, hg⟩ := coder _ _ _ (cost hd hdR H)
  refine ⟨g, ?_⟩
  intro s F
  let S : ResidueRealization (venue hd hdR H F) s.s :=
    { mem := s.s_mem
      L := fun arc i => ((P.filteredTests T.w d R hd hdR)).shape.lifts (g.code (s.f.n i) arc) ((F.torusCenters i).ℓ arc true arc)
      low := fun _ _ => ((P.filteredTests T.w d R hd hdR)).shape.low_lifts _ _
      effect := fun arc => by
        filter_upwards [s.f.tendsto.eventually hg, F.exists_regularSplit] with i hi bi
        exact hi s.s s.s_mem (F.σ i) (F.u i) (F.y i) bi arc }
  refine ⟨_, S, ?_, fun _ _ => rfl⟩
  intro a ha
  exact T.specialize_jets F _ a.G ha.G

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Contradiction
section

/-!
# The scaled-counterexample obstruction

Choose a scale and degree range, construct an arithmetic arc for a small
scaled tuple, and combine its contact estimate with the rank obstruction.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open PeriodRelations Schanuel Schanuel.MovingFlags

/-- The contact and residue-rank estimates exclude every scaled counterexample. -/
theorem NoScaledCounterexample.of_rank_obstruction
    [StateSpace.Facts] [ArithmeticArcs.HasControlledArcs]
    (packets : Kummer.Packets)
    (heat : PlaceComparison.GlobalCouplingExistence)
    (spacing : RankBounds.ExistsSeparatedDegrees)
    (write : RankEstimates.ResidueRankEstimates)
    (rigged : RankObstructionSetup)
    (obstruction : RankBounds.Obstruction) :
    NoScaledCounterexample := by
  intro p n hp z hard
  -- A scale and degree range can be chosen before scaling the tuple.
  obtain ⟨D, _, e, supply⟩ := packets z hard 1 zero_lt_one
  obtain ⟨d, R, hd, hdR, spaced⟩ := spacing D.clock.activity_pos n
  -- Scale the tuple so that it lies on an arithmetic arc with a common parameter.
  have hz : Counterexample p n z := by simpa using hard 0
  obtain ⟨j, tc, ht, hook⟩ :=
    ArithmeticArcs.HasControlledArcs.exists_controlledArc z hz.alg R (hd.trans hdR) e
  -- Choose an auxiliary prime and produce the coupled contact data.
  obtain ⟨L, hbig, hL⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact L.Prime := ⟨hL⟩
  have hLp := (show p < L from hbig).ne'
  obtain ⟨nu, u, v, tight, conic, adj⟩ := heat p
  obtain ⟨P, source, ⟨T⟩⟩ := supply j L hL hLp tc ht _ adj
  have hle : P.h ≤ n := by simpa using Fintype.card_le_of_injective P.sel P.sel_inj
  -- Use the arc contact estimate to obtain residue-rank constraints.
  obtain ⟨H⟩ := hook D.clock L P T.f T.degree T.size T.vanish
  obtain ⟨g, ready⟩ := write P T d R hd hdR H
  -- The resulting constraints contradict the separated-degree rank obstruction.
  let r := P.filteredTests T.w d R hd hdR
  obtain ⟨s, c, feasible⟩ :=
    rigged hLp P u v tight conic source T.w d R hd hdR g
  exact obstruction r s L P.h_pos hle spaced c.E
    (fun arc => linearGerm s.f.V (g.nominal c.sprite arc))
    c.large c.tame (ready s c.sprite c.E) feasible

end OAI.NumberTheory.Transcendence.PadicSchanuel

end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ResidueRankProof
section

/-!
# Rank estimates for residue realizations

Combine the field-level rank estimates with the reduction of the model over
the active and dormant residue fields.
-/

noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LocalJets FilteredTestSystem

variable {r : FilteredTestSystem} {I : Type} {c : GrowthScale I} {v : DiagramScale r c}
variable {s : ℝ} (S : ResidueRealization v s) {ρ : LogScale c.U}

private lemma ready (hρ : ∀ i, ρ.height i = c.k i ^ s)
    (hn : ∀ a, ContactJetData.Maps (moderatePlace ρ) (v.contactJetData false) a → Jet.HasTangentCorankBound (r.h - 1) a.G) :
    r.ResidueTraceRankBounds c.ramp ρ S.coor := by
  intro arc
  refine ⟨?_, ?_, ?_⟩
  · -- active at main scale
    have hr := ResidueScale.top S.mem
    obtain ⟨a, ha⟩ := v.reduce hr arc
    obtain ⟨h, A, hm, -, hplan, -⟩ := S.active hr ha
    rw [hm.eval_eq]
    cases arc
    · exact hplan.flare (v.τ_ne ha) _ (v.m_eq ha)
    · obtain ⟨w, hw⟩ := v.matching hr ha
      exact hplan.arc (v.τ_ne ha) hw.story_graph
  · -- dormant
    obtain ⟨ℓ, hm⟩ := S.dormant hρ arc
    rw [hm.eval_eq]
    exact JetRankData.traceBounds_zeroLifts ℓ arc
  · -- active at window scale; here we need narrowness
    rintro rfl
    have hr := ResidueScale.bottom S.mem hρ
    obtain ⟨a, ha⟩ := v.reduce hr false
    obtain ⟨h, A, hm, -, hplan, hA⟩ := S.active hr ha
    rw [hm.eval_eq]
    have hreg : (a.jetRankData false).Regular a.τ a.x a.t :=
      ⟨fun _ => rfl, rfl, v.x_ne hr ha, v.t_ne hr ha, hn a ha⟩
    exact hplan.window (v.τ_ne ha) hA _ hreg

theorem ResidueRankEstimates.of_jetRealization (coder : Encoding.JetRealization) : ResidueRankEstimates := by
  intro inst p n L prime D z t tc P T d R hd hdR H r
  obtain ⟨g, hg⟩ := exists_program_residueRealization hd hdR H coder
  refine ⟨g, ?_⟩
  intro s F E
  obtain ⟨v, S, hn, hm⟩ := hg s F
  rw [funext (hm E)]
  exact ready S s.S_eq hn

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates

end
end
