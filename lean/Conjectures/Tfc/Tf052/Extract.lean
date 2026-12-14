import Conjectures.Tfc.Tf052.Direction
import Conjectures.Tfc.Tf052.Exclude
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof TF45
namespace TF52
variable {N : ℕ} {m p t A K : ℝ} {f g R : Profile N}

open Tf042Selection.Selection033 Dot042

variable {f g d : ℕ → Profile N} {u h : Profile N} {t s : ℕ → ℝ}


theorem reject (hn : 1 ≤ N) (hm : 1 < 2/p) (hu : 2/p < 2)
    (hf : ∀ i,Champion p (t i) (f i)) (hg : ∀ i,Champion p (t i) (g i))
    (hmax : maxer (offset N) (2/p) u) (sf : Strong f u) (sg : Strong g u)
    (hd : ∀ i, Domain (2/p) (d i)) (nd : ∀ i, massL2 (d i)=1)
    (hs : ∀ i,0<s i) (he : ∀ i x,s i*d i x=f i x-g i x)
    (hr : ∀ i, ∃ F : ℝ → ℝ, ∀ᵐ x ∂volume, d i x = F ‖x‖)
    {W : ℕ → Profile N} {l : ℕ → ℝ} {C c : ℝ} (hc : 0<c)
    (hl : Tendsto l atTop (𝓝 (lam N (2/p)*(2/p-1)*C-(criticalForm u-lam N (2/p)))))
    (hw : ∀ᵐ x ∂volume,Tendsto (fun i=>W i x) atTop
      (𝓝 (lam N (2/p)*(2/p-1)*(u x^(2/p-2)+C))))
    (ht : ∀ᶠ i in atTop, (∀ᵐ x ∂volume,c*(1+‖x‖)^((N:ℝ)*(2-2/p)/(2/p)) ≤ W i x) ∧
      Test 0 (l i) (W i) (d i)) : False := by
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hy := div_pos (mul_pos hn0 (sub_pos.mpr hu)) (zero_lt_one.trans hm)
  obtain ⟨ψ,hψ,ht'⟩ := extraction_of_frequently_atTop ht.frequently
  obtain ⟨φ,hφ,v,hv,hnr,hi,hle⟩ :=
    recover (W:=W ∘ ψ) (h:=d ∘ ψ) (V:=fun x=>lam N (2/p)*(2/p-1)*(u x^(2/p-2)+C))
      hn hy hc tendsto_const_nhds (hl.comp hψ.tendsto_atTop) (fun i => (ht' i).1)
      (hw.mono fun _ hx => hx.comp hψ.tendsto_atTop) (fun i => (ht' i).2)
  have hh := hψ.comp hφ
  refine exclude hn hm hu hmax hv.mem hv.unit (radial hv (fun i => hr _)) ?_ hnr hi hle
  exact orth (s:=s ∘ ψ ∘ φ) (restrictStrong sf hh) (restrictStrong sg hh) hv
    (fun i => (hf _).l2) (fun i => (hg _).l2) (fun i => (hd _).l2)
    (fun i => (hf _).unit) (fun i => (hg _).unit) (fun i => nd _) (fun i => hs _) (fun i => he _)
end TF52
