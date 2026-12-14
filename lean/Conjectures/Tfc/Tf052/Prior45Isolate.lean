import Conjectures.Tfc.Tf052.Prior45Degenerate
import Conjectures.Tfc.Tf052.Prior45Trial
import Conjectures.Tfc.Tf052.Prior45Rigid
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

open Dot042 Tf042Selection.Selection033

set_option maxHeartbeats 900000 in
theorem anti (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (u : ℕ → Profile N)
    (hg : ∀ i, maxer (offset N) m (u i)) (hne : ∀ i, ¬ f =ᵐ[volume] u i)
    (ht : Tendsto (fun i => massL2 (u i-f)) atTop (𝓝 0)) : False := by
  obtain ⟨_,hS,hs,_⟩ := noPlateau hn hm hu hf
  have hp : ∀ᵐ x ∂volume, 0 < f x := hS.mono fun x hx => hs x hx
  obtain ⟨g,dg,ng,rg,fg,wg,eg,htest,he⟩ := degenerate hn hm hu hf hp u hg hne ht
  have hm0 := zero_lt_one.trans hm
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have df := (domain_max hn hm0 hu hf).2
  have nf : massL2 f = 1 := hf.1.2.2.2
  have hl : 0 < lam N m := div_pos hm0 (mul_pos hn0 (sub_pos.mpr hu))
  let δ := lam N m*(2-m)/2
  have hd : 0 < δ := half_pos (mul_pos hl (sub_pos.mpr hu))
  have ef : (∫ x, jac m f x*f x^2) = criticalForm f-2*δ := by
    rw [jacSelf hn hm hu hf hp]
    unfold δ
    ring
  have hy : 0 < (N:ℝ)*(2-m)/m := div_pos (mul_pos hn0 (sub_pos.mpr hu)) hm0
  obtain ⟨V,c,C,hc,_,hv,hw,hwt⟩ := weights hn hm hu hf.2.1 hf.1.2.2.1 hp
    (criticalForm f-lam N m) (lam N m*(m-1)) (mul_pos hl (sub_pos.mpr hm))
  obtain ⟨α,_,ha,ta⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have ha' : ∀ i, 0 < α i := ha
  obtain ⟨F,_,hF⟩ := hf.2.1
  apply noMode hn hm hu hf
  refine gap (V:=V) (C:=C) hn hy hc hd df.l2 dg.l2 nf ng ⟨F,hF⟩ rg fg
    (hessianBound hn hm hu hf hp) ta ha' (fun i => .of_forall fun x =>
      (hv i).2.2 _ (norm_nonneg x)) (hw.mono fun _ hx => hx.2) (hwt α ha' ta) ?_
  intro ε ep de
  have lb (i) (r : ℝ) (hr : 0 ≤ r) : -C ≤ V i r := by
    apply le_trans _ ((hv i).2.2 _ hr)
    ·
      have : 0 ≤ c*(1+r)^((N:ℝ)*(2-m)/m) := by positivity
      linarith
  exact trial (V:=V) (α:=α) hn hm hu df dg nf ng fg he (jacSelfInt hn hm hu hf) wg
    (jacCross hn hm hu hf dg fg htest) ef eg (fun i => (hv i).1) lb
    (hw.mono fun _ hx => hx.1) (tendsto_nhdsWithin_iff.mpr ⟨ta,.of_forall ha⟩) ep de
end TF45
