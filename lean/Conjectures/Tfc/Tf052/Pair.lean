import Conjectures.Tfc.Tf052.Compact
import Conjectures.Tfc.Tf052.Prior45Finish

noncomputable section
open MeasureTheory Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
open Tf042Selection.Selection033 (maxer maxer_iff)
namespace TF52

theorem pair {N : ℕ} {p : ℝ} {t : ℕ → ℝ} {f g : ℕ → Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2)
    (ht : ∀ i,0 ≤ t i) (tt : Tendsto t atTop (𝓝 0))
    (hf : ∀ i,Champion p (t i) (f i)) (hg : ∀ i,Champion p (t i) (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : Profile N, maxer (Dot042.offset N) (2/p) u ∧
      TF45.Strong (f ∘ φ) u ∧ TF45.Strong (g ∘ φ) u ∧
      Tendsto (fun i=>J (t (φ i)) (f (φ i))) atTop (𝓝 (criticalForm u)) := by
  obtain ⟨φ,hφ,u,hmu,hfu,hpu,tj⟩ := compact hn hp hu ht tt hf
  obtain ⟨ψ,hψ,v,hmv,hgv,hpv,_⟩ := compact (f:=g ∘ φ) hn hp hu
    (fun i=>ht (φ i)) (tt.comp hφ.tendsto_atTop) (fun i=>hg (φ i))
  have hn1 : 1 ≤ N := by omega
  obtain ⟨wu,cu⟩ := (maxer_iff hn1 hp _).mp hmu
  obtain ⟨wv,cv⟩ := (maxer_iff hn1 hp _).mp hmv
  have he := TF45.finish N hn1 p hp hu wu wv cu cv
  have hl := wu.1.memLp_two
  have hm := wu.1.moment_two
  refine ⟨φ ∘ ψ,hφ.comp hψ,u,hmu,⟨hl,hm,hfu.comp hψ.tendsto_atTop,?_⟩,
    ⟨hl,hm,?_,?_⟩,tj.comp hψ.tendsto_atTop⟩
  · filter_upwards [hpu] with x hx
    exact hx.comp hψ.tendsto_atTop
  · apply hgv.congr
    intro i
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [Pi.sub_apply,Function.comp_apply,hx]
  filter_upwards [hpv,he] with x hx hex
  rw [hex]
  exact hx

end TF52
