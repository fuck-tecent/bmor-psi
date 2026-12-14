import Conjectures.Tfc.Tf055.PackForceMoments
import Conjectures.Tfc.Tf055.PackNoModel
import Conjectures.Tfc.Tf055.PackLinTimes

-- Conjectures.Tfc.Tf055.CoerceSeq
section UnitConjecturesTfcTf055CoerceSeq
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}
open Dot042 (Domain dot mixed testPair)
open scoped BoundedContinuousFunction
variable {ι : Type} [TopologicalSpace ι]

variable {E : Readout N ι} {U : Submodule ℝ (Bundle ι)}
variable {w : ℕ → Bundle ι}

set_option maxHeartbeats 700000 in
theorem coerceSeq (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hE : GoodRead E) (hU : Faithful E U)
    (hw : ∀ i,Lin p t f E (w i)) (iw : ∀ i,w i ∈ U) (nw : ∀ i,‖(w i).1‖=1)
    (hr : Tendsto (fun i=>(w i).2.2) atTop (𝓝 0))
    (hc : ((∃ h,Model p t f h) ∧ Tendsto (fun i=>(w i).2.1) atTop (𝓝 0)) ∨
      ((¬∃ h,Model p t f h) ∧ Tendsto (fun i=>(w i).1.1) atTop (𝓝 0))) : False := by
  let d i := delta f E (w i)
  let ε i := ‖(w i).2.2.2.2.2‖
  have te : Tendsto ε atTop (𝓝 0) := by
    simpa using hr.snd_nhds.snd_nhds.snd_nhds.norm
  have hb (i) : ∀ᵐ x ∂volume, |d i x| ≤ 1*f x := by
    filter_upwards [hf.nn] with x hx
    change |f x * E _ x| ≤ _
    rw [abs_mul,abs_of_nonneg hx,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hE _ _).trans ((norm_snd_le _).trans
      ((norm_snd_le _).trans (nw i).le))) hx
  have he (i) : ∀ᵐ x ∂volume, |E (w i).2.2.2.2.2 x| ≤ ε i :=
    Eventually.of_forall (hE _)
  have ta : Tendsto (fun i=>(w i).1.1) atTop (𝓝 0) := by
    rcases hc with ⟨⟨h,hh⟩,_⟩|h
    · obtain ⟨K,_,hk⟩ := forceTau hn hp hu ht hf hh
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun i=>norm_nonneg _) (fun i => (Real.norm_eq_abs _).trans_le
        (hk (hw i).dom (hb i) (hw i).eq (he i))) (by simpa using te.const_mul K)
    exact h.2
  obtain ⟨to',tp,tm⟩ := dataLimits hp hu ht hf hE hw hr
  have tj : Tendsto (fun i=>(w i).1.2.1) atTop (𝓝 0) := by
    let A i := t*dot f (d i)+coef N p t*(2/p-2)*testPair (2/p) f (d i)
    have a : Tendsto A atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using
        (to'.const_mul t).add (tp.const_mul (coef N p t*(2/p-2)))
    have e : Tendsto (fun i=>A i+(w i).1.2.1+(w i).1.1*entropy f) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun i=>norm_nonneg _) (fun i=>(Real.norm_eq_abs _).trans_le
        (forceF hn hp hu ht hf (hw i).dom (hb i) (hw i).eq (he i))) te
    have h := (e.sub (ta.mul_const (entropy f))).sub a
    simp only [zero_mul,sub_zero,add_sub_cancel_right,add_sub_cancel_left] at h
    exact h
  have hd := fun i => (hw i).dom
  have hq := fun i => (hw i).eq
  have hm := fun i => (hw i).meas.2.2.2
  have td : Tendsto (fun i=>massL2 (d i)) atTop (𝓝 0) := by
    by_contra bad
    obtain ⟨h,hh,hz⟩ := forceMode hn hp hu ht hf (fun i=>(hw i).rad)
      hd hb hq he hm ta tj te to' bad
    exact S.nonzeroMoment hn hp hu ht hf hh (hz (tm (hc.resolve_right
      (fun a=>a.1 ⟨h,hh⟩)).2))
  have hsmall := forceSmall hn hp hu ht hf hd hb hq he hm ta tj te td (1/2) (by norm_num)
  obtain ⟨i,hi,ai,ji⟩ := (hsmall.and ((ta.norm.eventually_lt_const
    (by norm_num : ‖(0:ℝ)‖ < 1)).and (tj.norm.eventually_lt_const
    (by norm_num : ‖(0:ℝ)‖ < 1)))).exists
  obtain ⟨b,B,bp,_,h⟩ := twoSided hn hp hu ht |J t f|
  have zi : ‖(w i).1.2.2‖ ≤ 1/2 := by
    apply hU _ (iw i) _ (by norm_num)
    filter_upwards [hi,h t f ⟨by linarith,by linarith,hf,le_rfl⟩] with x hx fx
    have fp := (mul_pos bp (wt_pos _ x)).trans_le fx.1
    unfold delta at hx
    rw [abs_mul,abs_of_pos fp,mul_comm] at hx
    exact le_of_mul_le_mul_right hx fp
  apply (nw i).not_lt
  rw [Prod.norm_def,Prod.norm_def]
  exact max_lt ai (max_lt ji (zi.trans_lt (by norm_num)))
end TF55
end
end UnitConjecturesTfcTf055CoerceSeq
