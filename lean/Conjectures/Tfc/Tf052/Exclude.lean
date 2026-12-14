import Conjectures.Tfc.Tf052.Prior45Finish

-- Adapted from TF045.anti and TF045.degenerate in the Goldbach Proofs repository.
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Dot042 Tf042Selection.Selection033 TF45

namespace TF52

set_option maxHeartbeats 900000 in
theorem exclude {N : ℕ} {m : ℝ} {f h : Profile N} (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hh : MemLp h 2 volume) (h1 : massL2 h = 1)
    (hr : ∃ F : ℝ → ℝ, ∀ᵐ x ∂volume, h x = F ‖x‖) (hd : dot f h = 0)
    (hnear : FiniteNearForm h) {C : ℝ}
    (hi : Integrable (fun x => (lam N m*(m-1)*(f x^(m-2)+C))*h x^2) volume)
    (hl : (∫ x, (lam N m*(m-1)*(f x^(m-2)+C))*h x^2) ≤
      lam N m*(m-1)*C-(criticalForm f-lam N m)+criticalForm h) : False := by
  obtain ⟨_,hS,hs,_⟩ := noPlateau hn hm hu hf
  have hp : ∀ᵐ x ∂volume, 0 < f x := hS.mono fun x hx => hs x hx
  let A := criticalForm f - lam N m - lam N m*(m-1)*C
  have expand : (fun x => jac m f x*h x^2) = (fun x => A*h x^2 +
      (lam N m*(m-1)*(f x^(m-2)+C))*h x^2) := by
    funext x
    unfold A jac
    ring
  have wg : Integrable (fun x => jac m f x*h x^2) volume := by
    rw [expand]
    exact (hh.integrable_sq.const_mul A).add hi
  obtain ⟨dg,hle,hnull⟩ := tangent hn hm hu hf hp hh hnear wg hd
  have eg : (∫ x, jac m f x*h x^2) = criticalForm h := by
    refine le_antisymm ?_ hle
    have hsquare : (∫ x, h x^2) = 1 := by simpa only [massL2,sq_abs,lebesgue] using h1
    rw [expand,integral_add (hh.integrable_sq.const_mul A) hi,integral_const_mul,hsquare,mul_one]
    unfold A
    linarith
  obtain ⟨htest,he⟩ := hnull eg.symm
  have hm0 := zero_lt_one.trans hm
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have df := (domain_max hn hm0 hu hf).2
  have nf : massL2 f = 1 := hf.1.2.2.2
  have hl : 0 < lam N m := div_pos hm0 (mul_pos hn0 (sub_pos.mpr hu))
  let δ := lam N m*(2-m)/2
  have hδ : 0 < δ := half_pos (mul_pos hl (sub_pos.mpr hu))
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
  refine gap (V:=V) (C:=C) hn hy hc hδ df.l2 dg.l2 nf h1 ⟨F,hF⟩ hr hd
    (hessianBound hn hm hu hf hp) ta ha' (fun i => .of_forall fun x =>
      (hv i).2.2 _ (norm_nonneg x)) (hw.mono fun _ hx => hx.2) (hwt α ha' ta) ?_
  intro ε ep de
  have lb (i) (r : ℝ) (hr : 0 ≤ r) : -C ≤ V i r := by
    apply le_trans _ ((hv i).2.2 _ hr)
    ·
      have : 0 ≤ c*(1+r)^((N:ℝ)*(2-m)/m) := by positivity
      linarith
  exact trial (V:=V) (α:=α) hn hm hu df dg nf h1 hd he (jacSelfInt hn hm hu hf) wg
    (jacCross hn hm hu hf dg hd htest) ef eg (fun i => (hv i).1) lb
    (hw.mono fun _ hx => hx.1) (tendsto_nhdsWithin_iff.mpr ⟨ta,.of_forall ha⟩) ep de
end TF52
