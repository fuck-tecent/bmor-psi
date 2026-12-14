import Conjectures.Tfc.Tf055.PackLinTimes

-- Conjectures.Tfc.Tf055.LinSpan
section UnitConjecturesTfcTf055LinSpan
open TfcTf000 Tf051Proof

namespace TF55
variable {N : ℕ} {p t : ℝ} {f : Profile N}
variable {ι : Type} [TopologicalSpace ι] {E : Readout N ι}

theorem linSpan (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hE : GoodRead E) {s : Set (Bundle ι)}
    (hs : ∀ w ∈ s, Lin p t f E w) :
    ∀ w ∈ Submodule.span ℝ s, Lin p t f E w := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw => exact hs w hw
  | zero => exact linZero hf E (forcedZero hn hp hu ht hf E)
  | add _ _ _ _ a b =>
    exact linAdd hn hp hu ht hf hE a b (forcedAdd hn hp hu ht hf hE a b)
  | smul a _ _ h =>
    exact linTimes h a (forcedSmul hn hp hu ht hf hE h a)

end TF55
end UnitConjecturesTfcTf055LinSpan
