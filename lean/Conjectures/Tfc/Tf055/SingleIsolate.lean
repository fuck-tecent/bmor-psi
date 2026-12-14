import Conjectures.Tfc.Tf055.SingleReadSeq
import Conjectures.Tfc.Tf055.SinglePairCmp
import Conjectures.Tfc.Tf055.SingleCoercive
import Conjectures.Tfc.Tf055.SingleLinActual
import Conjectures.Tfc.Tf055.SingleLinSpan
import Conjectures.Tfc.Tf055.SingleAnalyticSpan
import Conjectures.Tfc.Tf055.SingleFlatLimit
import Conjectures.Tfc.Tf055.SingleReadRem
import Conjectures.Tfc.Tf055.PackReduce

-- Conjectures.Tfc.Tf055.Isolate
section UnitConjecturesTfcTf055Isolate
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}
open Dot042 (Domain dot mixed testPair)
open scoped BoundedContinuousFunction
variable {ι : Type} [TopologicalSpace ι]

set_option maxHeartbeats 900000 in
theorem intervalOfBad (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hbad : ¬ ChartUnique p t f) : IntervalWinners p t f := by
  obtain ⟨u,g,I,top,disc,E,z,A,B,tp,hg,hne,hE,hz,ha,hb,hx,faith,tw,ts⟩ :=
    readSeq hn hp hu ht hf hbad
  obtain ⟨R,hr,r0,dr,ok⟩ := readRem p t f ha hb hx
  let a (b : Bool) (i : ℕ) : State I := (u i-t,J (u i) (g b i)-J t f,z b i)
  let s (b : Bool) (i : ℕ) := entropy (g b i)-entropy f
  let W (i : Bool × ℕ) : Bundle I := (a i.1 i.2,s i.1 i.2,R (a i.1 i.2))
  let D : Set (Bundle I) := Set.range W ∩ {w | Lin p t f E w}
  let U := Submodule.span ℝ D
  have hU : Faithful E U := by
    intro w hw
    exact faith W (fun _=>rfl) w ((Submodule.span_mono
      (show D ⊆ Set.range W from inter_subset_left)) hw)
  have hl : ∀ w ∈ U,Lin p t f E w :=
    linSpan hn hp hu ht hf hE (fun _ h => h.2)
  have ev (b : Bool) : ∀ᶠ i in atTop, W (b,i) ∈ U := by
    filter_upwards [(tw b).eventually ok] with i hi
    obtain ⟨bd,h1,h2,h3,h4⟩ := hi
    refine Submodule.subset_span (s:=D) ⟨⟨(b,i),rfl⟩,?_⟩
    exact linActual hn hp hu ht (tp i) hf (hg b i) E (W (b,i)) rfl rfl rfl (hz b i)
      (Eventually.of_forall fun x => (hE _ x).trans bd.le) h1 h2 h3 h4
  have c := coercive hn hp hu ht hf hE hU hl
  obtain ⟨O,om,oo⟩ := eventually_iff_exists_mem.mp ok
  obtain ⟨V,hv,vz,vs⟩ := analyticSpan U hr r0 dr (tw false) (tw true) (ts false)
    (ts true) (by
      filter_upwards [ev false,ev true] with i ef et
      exact ⟨ef,et,pairCmp hn hp hu ht hf (tp i) (hg false i) (hg true i)
        (hne i) (hz false i) (hz true i)⟩) c om
  filter_upwards [vs] with r hr'
  obtain ⟨x,hw,h0,hj,xo⟩ := hr'
  obtain ⟨bd,h1,h2,h3,h4⟩ := oo x xo
  rw [h0,hj] at h4
  exact flatLimit hn hp hu ht hf hE (fun w h=>hl w (hv h)) vz hw bd h1 h2 h3 h4

theorem isolate (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) : ChartUnique p t f :=
  reduce hn hp hu ht (fun _ hg => or_iff_not_imp_left.mpr
    (intervalOfBad hn hp hu ht hg)) hf

end TF55
end
end UnitConjecturesTfcTf055Isolate
