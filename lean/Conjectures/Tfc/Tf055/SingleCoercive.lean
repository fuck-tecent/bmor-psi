import Conjectures.Tfc.Tf055.SingleCoerceSeq
import Conjectures.Tfc.Tf055.SingleUnbounded

-- Conjectures.Tfc.Tf055.Coercive
section UnitConjecturesTfcTf055Coercive
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}
open Dot042 (Domain dot mixed testPair)
open scoped BoundedContinuousFunction
variable {ι : Type} [TopologicalSpace ι]

theorem coercive (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    {E : Readout N ι} {U : Submodule ℝ (Bundle ι)}
    (hf : Champion p t f) (hE : GoodRead E) (hU : Faithful E U)
    (hl : ∀ w ∈ U, Lin p t f E w) :
    (∃ C : ℝ,∀ w ∈ U,‖w.1‖ ≤ C*‖w.2‖) ∨
    (∃ C : ℝ,∀ w ∈ U,‖w.1‖ ≤ C*‖(w.1.1,w.1.2.1,w.2.2)‖) := by
  by_cases h : ∃ h, Model p t f h
  · left
    by_contra bad
    obtain ⟨w,iw,nw,tw⟩ := unboundedSeq (U:=U)
      (LinearMap.snd ℝ (State ι) (ℝ × Rem ι)) bad
    exact coerceSeq hn hp hu ht hf hE hU (fun i=>hl _ (iw i)) iw nw tw.snd_nhds
      (.inl ⟨h,tw.fst_nhds⟩)
  right
  by_contra bad
  let L : Bundle ι →ₗ[ℝ] ℝ × ℝ × Rem ι :=
    { toFun := fun w => (w.1.1,w.1.2.1,w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨w,iw,nw,tw⟩ := unboundedSeq (U:=U) L bad
  exact coerceSeq hn hp hu ht hf hE hU (fun i=>hl _ (iw i)) iw nw tw.snd_nhds.snd_nhds
    (.inr ⟨h,tw.fst_nhds⟩)
end TF55
end
end UnitConjecturesTfcTf055Coercive
