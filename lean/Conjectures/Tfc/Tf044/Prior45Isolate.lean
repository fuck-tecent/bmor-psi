import Conjectures.Tfc.Tf044.Prior45Tangent
import Conjectures.Tfc.Tf044.Prior45Plateau
import Conjectures.Tfc.Tf044.Prior45Low
import Conjectures.Tfc.Tf044.Prior45Gap
import Conjectures.Tfc.Tf044.Prior45Isolated
import Conjectures.Tfc.Tf044.Prior45Weight
import Conjectures.Tfc.Tf044.Prior45Trial

-- Adapted from Goldbach Proofs Tf045.Rigid (Apache-2.0).
section Prior45Rigid
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 Dot042

namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

theorem noMode (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (h : HasMode f (jac m f)) : False := by
  obtain ⟨w,hw,h1,ho,hd,hnear,hi,he⟩ := h
  obtain ⟨_,hs,hp,_⟩ := noPlateau hn hm hu hf
  obtain ⟨hw',hl,ht⟩ := tangent hn hm hu hf (hs.mono hp) hw hnear hi hd
  obtain ⟨hg,hf'⟩ := domain_max hn (zero_lt_one.trans hm) hu hf
  have hz := oneZero hn hm hu hf (h:=w) (hf'.l2.integrable_mul hw)
    (test_int hm hf' hw' hg.1.nonnegative) hd (ht (le_antisymm hl he)).1 ho
  have hzero : (fun x => |w x|^2) =ᵐ[volume] 0 := by
    filter_upwards [hz] with x hx
    simp [hx]
  unfold massL2 lebesgue at h1
  rw [integral_congr_ae hzero] at h1
  simp at h1

theorem jacCross (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : Domain m g) (hd : dot f g = 0)
    (ht : testPair m f g = 0) : (∫ x, jac m f x*f x*g x) = 0 := by
  obtain ⟨hg',hf'⟩ := domain_max hn (zero_lt_one.trans hm) hu hf
  have hi : Integrable (fun x => f x*g x) volume := hf'.l2.integrable_mul hg.l2
  have hj := test_int hm hf' hg hg'.1.nonnegative
  obtain ⟨_,hs,hp,_⟩ := noPlateau hn hm hu hf
  calc
    _ = ∫ x, (criticalForm f-lam N m)*(f x*g x) +
        lam N m*(m-1)*(f x^(m-1)*g x) := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [show f x^(m-1) = f x^(m-2)*f x by
        rw [← Real.rpow_add_one (hp x hx).ne',show m-2+1=m-1 by ring]]
      unfold jac
      ring
    _ = 0 := by
      unfold dot at hd
      unfold testPair at ht
      rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
        integral_const_mul,hd,ht,mul_zero,mul_zero,add_zero]

theorem jacSelfInt (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) : Integrable (fun x => jac m f x*f x^2) volume := by
  obtain ⟨_,hs,hp,_⟩ := noPlateau hn hm hu hf
  have hm0 := zero_lt_one.trans hm
  have hf' := (domain_max hn hm0 hu hf).2
  apply jacInt hf'.l2
  apply (finite_power_integrable hm0 hf'.lm).congr
  filter_upwards [hs] with x hx
  have he := hp x hx
  simp only [absPow,abs_of_pos he,rpow_sub he,rpow_two,div_mul_cancel₀ _ (sq_pos_of_pos he).ne']

end TF45
end Prior45Rigid

-- Adapted from Goldbach Proofs Tf045.Degenerate (Apache-2.0).
section Prior45Degenerate
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

open Dot042 Tf042Selection.Selection033

theorem degenerate (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hp : ∀ᵐ x ∂volume, 0 < f x)
    (u : ℕ → Profile N) (hg : ∀ i, maxer (offset N) m (u i))
    (hne : ∀ i, ¬ f =ᵐ[volume] u i)
    (ht : Tendsto (fun i => massL2 (u i-f)) atTop (𝓝 0)) :
    ∃ g : Profile N, Domain m g ∧ massL2 g = 1 ∧
      (∃ F : ℝ → ℝ, ∀ᵐ x ∂volume, g x = F ‖x‖) ∧ dot f g = 0 ∧
      Integrable (fun x => jac m f x*g x^2) volume ∧
      (∫ x, jac m f x*g x^2) = criticalForm g ∧ testPair m f g = 0 ∧ mixed f g = 0 := by
  obtain ⟨g,hg,ng,rg,hnear,hi,hd,hl⟩ := collision hn hm hu hf hg hne ht
  have wi := jacInt hg hi
  obtain ⟨dg,hle,he⟩ := tangent hn hm hu hf hp hg hnear wi hd
  have eq : (∫ x, jac m f x*g x^2) = criticalForm g := by
    refine le_antisymm ?_ hle
    rw [jacExpand hg hi,ng,mul_one]
    exact hl
  exact ⟨g,dg,ng,rg,hd,wi,eq,he eq.symm⟩

theorem hessianBound (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hp : ∀ᵐ x ∂volume, 0 < f x) :
    NonnegOn f (jac m f) := by
  intro h hh _ hd hn' hi
  exact (tangent hn hm hu hf hp hh hn' hi hd).2.1
end TF45
end
end Prior45Degenerate

-- Adapted from Goldbach Proofs Tf045.Isolate (Apache-2.0).
section Prior45Isolate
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
end
end Prior45Isolate
