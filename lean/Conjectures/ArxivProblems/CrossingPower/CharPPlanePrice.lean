import Conjectures.ArxivProblems.CrossingPower.Defs
import Conjectures.ArxivProblems.CrossingPower.FpCrossingRule
import Conjectures.ArxivProblems.CrossingPower.FpPatchRule
import Conjectures.ArxivProblems.CrossingPower.FpCompression
import Conjectures.ArxivProblems.CrossingPower.FpPhaseA
import Conjectures.ArxivProblems.CrossingPower.FpPhaseB
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalHostSimulate
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalSeparatorMeso
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SchanuelTensorPriceMask
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SchanuelCube

/-!
# Universal Planar Euclidean Tensor Log-Price over All Fields (`CharPPlanePrice`)

Wires the full characteristic-p diagonalization chain:
`crossing_of_no_nonTree_proved` -> `crossing_to_patch_proved` ->
`patch_to_compression_proved` -> `(compression_to_phaseA_proved, compression_to_phaseB_proved)` ->
`host_mod_diagonal` + `diagonal_impossible` -> `exists_nonTree` -> `plane_charP`,
and combines it with the existing characteristic-zero assembly `plane_charZero`
to prove the unconditional universal theorem `plane_all_fields`.
-/

noncomputable section
open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace CharPTensorPrice

variable {p : ℕ} [Fact p.Prime]

/-- The modular diagonal bridge is proved without a zero-count premise. -/
theorem host_mod_diagonal {s : Diagonal.Scale} (A : Diagonal.Soup s)
    (hs : A.SmallB) (hf : A.FastB) :
    ∃ x, ((Diagonal.Host.verifier s).pinCounts x 0 : ZMod p) =
      1 + (A.pinCounts x 0 : ZMod p) := by
  rcases hf with ⟨d⟩
  obtain ⟨J⟩ := Diagonal.Host.Sim.exists_session (A := A) ⟨hs, d⟩
  refine ⟨J.input, ?_⟩
  have hz : (Diagonal.Host.verifier s).pinCounts J.input 0 =
      1 + A.pinCounts J.input 0 := by
    rw [Diagonal.Host.verifier_count, J.score_pinCounts]
    simp
  simpa only [Int.cast_add, Int.cast_one] using
    congrArg (fun z : ℤ => (z : ZMod p)) hz

/-- All compression assumptions are explicit in this implication. -/
theorem diagonal_impossible (ha : FpPhaseA p) (hb : FpPhaseB p) : False := by
  obtain ⟨ta, ha⟩ := ha
  obtain ⟨tb, hb⟩ := hb
  obtain ⟨s, hs⟩ := Diagonal.Scale.exists_large (max ta tb)
  obtain ⟨A, hAs, hAf, hAz, hA⟩ :=
    ha s ((le_max_left _ _).trans hs) (Diagonal.Host.verifier s)
      (Diagonal.Host.verifier_fast s)
  obtain ⟨B, hBs, hBf, _, hB⟩ :=
    hb s ((le_max_right _ _).trans hs) A hAs hAf hAz
  obtain ⟨x, hx⟩ := host_mod_diagonal (p := p) B hBs hBf
  have he : ((Diagonal.Host.verifier s).pinCounts x 0 : ZMod p) =
      (B.pinCounts x 0 : ZMod p) := (hA x).trans (hB x)
  rw [he] at hx
  have ho : (1 : ZMod p) = 0 := by linear_combination -hx
  exact one_ne_zero ho

/-- Complete end-to-end implication from `FpCrossingRule p` to `FpPhaseA p ∧ FpPhaseB p`. -/
theorem phases_of_crossing (h : FpCrossingRule p) : FpPhaseA p ∧ FpPhaseB p := by
  have hpatch : FpPatchRule p := crossing_to_patch_proved h
  have hcomp : FpHasCompression p := patch_to_compression_proved hpatch
  exact ⟨compression_to_phaseA_proved hcomp, compression_to_phaseB_proved hcomp⟩

/-- Every prime field `ZMod p` admits a non-tree 4-site tensor log-price. -/
theorem exists_nonTree :
    ∃ q : Price (ZMod p) (Fin 4), WireGeometry.NonTree q.d := by
  by_contra! h
  obtain ⟨ha, hb⟩ := phases_of_crossing (crossing_of_no_nonTree_proved h)
  exact diagonal_impossible ha hb

/-- Planar Euclidean tensor log-price over any field of prime characteristic `p`. -/
theorem plane_charP (F : Type) [Field F] [CharP F p]
    (hnt : ∃ u : Price (ZMod p) (Fin 4), WireGeometry.NonTree u.d) :
    ∃ q : Price F Tensor.Plane, q.d = dist := by
  obtain ⟨u, hu⟩ := hnt
  let _ : Schanuel.Cube.Geodesic.Geometry (ZMod p) := Crossing.geometry (ZMod p)
  obtain ⟨v, hv⟩ := Schanuel.Cube.Geodesic.plane u hu
  obtain ⟨q, hq⟩ := extend_field (ZMod.castHom (show p ∣ p from dvd_rfl) F) v
  exact ⟨q, (extended_d _ v q hq).trans hv⟩

/-- Characteristic-zero planar Euclidean tensor log-price assembly over any `[CharZero F]`. -/
theorem plane_charZero (F : Type) [Field F] [CharZero F] :
    ∃ q : Price F Tensor.Plane, q.d = dist := by
  have hpanels := @Diagonal.HasPanelCert.assemblyStep Diagonal.HasNames.assemblyStep
  have hcomp := @Diagonal.PatchImpliesCompression.assemblyStep hpanels
    Diagonal.HasOpenLift.assemblyStep Diagonal.SparseGenus.assemblyStep
    Diagonal.HasSeparator.assemblyStep
  have hmeso := @Diagonal.HasMeso.assemblyStep Diagonal.Graded.Numeric.assemblyStep
  have hphaseA := @Diagonal.CompressionImpliesPhaseA.assemblyStep
    Diagonal.SparseGenus.assemblyStep hmeso
  have hnc : Diagonal.NoCrossing :=
    Diagonal.NoCrossing.assemblyStep Diagonal.Host.assemblyStep
      Diagonal.CrossingImpliesPatch.assemblyStep hcomp hphaseA Diagonal.Recut.assemblyStep
  have hblock : Tensor.BlockObstruction :=
    @Tensor.Tropical.assemblyStepBlock WireGeometry.PriceGeometry.assemblyStep
      WireGeometry.MetricResults.assemblyStep hnc
  exact @Schanuel.TensorPrice.plane Arith.TransferLaws.assemblyStep
    (@Tensor.RobustPrice.assemblyStep hblock) WireGeometry.PriceGeometry.assemblyStep F _ _

/-- Unconditional planar Euclidean tensor log-price over every field `F`. -/
theorem plane_all_fields (F : Type) [Field F] :
    ∃ q : Price F Tensor.Plane, q.d = dist := by
  obtain ⟨p, hp⟩ := CharP.exists F
  let _ : CharP F p := hp
  rcases CharP.char_is_prime_or_zero F p with hprime | rfl
  · let _ : Fact p.Prime := ⟨hprime⟩
    exact plane_charP F (exists_nonTree (p := p))
  · let _ : CharZero F := CharP.charP_to_charZero F
    exact plane_charZero F

end CharPTensorPrice
