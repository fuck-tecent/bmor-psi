import Conjectures.Tfc.Tf044.Prior45Finish

open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Dot042 Tf042Selection.Selection033 TF45
noncomputable section
namespace TF44

def excess {N : ℕ} (m:ℝ) (f h: Profile N) := (∫ x,jac m f x*h x^2)-criticalForm h

variable {N : ℕ} {m : ℝ} {f h : Profile N}

/- Adapted from the TF045.anti proof in Goldbach Proofs (Apache 2.0),
   using the normalized null-vector argument of TF053.Reject. -/
set_option maxHeartbeats 900000 in
private theorem exclude (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hp : ∀ᵐ x ∂volume, 0 < f x)
    (hh : MemLp h 2 volume) (h1 : massL2 h = 1)
    (hr : ∃ F : ℝ → ℝ, ∀ᵐ x ∂volume, h x = F ‖x‖) (hd : dot f h = 0)
    (hnear : FiniteNearForm h) (wg : Integrable (fun x => jac m f x*h x^2) volume)
    (eg : (∫ x, jac m f x*h x^2) = criticalForm h) : False := by
  obtain ⟨dg,_,hnull⟩ := tangent hn hm hu hf hp hh hnear wg hd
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

private lemma orthogonal (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hp : ∀ᵐ x ∂volume, 0 < f x)
    (hh : MemLp h 2 volume) (hk : ∀ b:ℝ, let d:=fun x=>h x+b*f x;
        FiniteNearForm d ∧ Integrable (fun x=>jac m f x*d x^2) volume ∧
        excess m f d = b^2*excess m f f) : dot f h = 0 := by
  let b := -dot f h
  let d : Profile N := fun x=>h x+b*f x
  have hm0 := zero_lt_one.trans hm
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hL : 0 < lam N m := div_pos hm0 (mul_pos hn0 (sub_pos.mpr hu))
  have hneg : excess m f f < 0 := by
    unfold excess
    rw [jacSelf hn hm hu hf hp]
    linarith [mul_pos hL (sub_pos.mpr hu)]
  have hl : MemLp f 2 volume := (domain_max hn hm0 hu hf).2.l2
  have hd : MemLp d 2 volume := hh.add (hl.const_mul b)
  have hff : (∫ x,f x^2) = 1 := by
    simpa only [massL2,sq_abs,lebesgue] using (show massL2 f = 1 from hf.1.2.2.2)
  have hdot : dot f d = 0 := by
    have hx : (fun x=>f x*d x) = (fun x=>f x*h x+b*f x^2) := by funext x;unfold d;ring
    rw [dot,hx,integral_add (show Integrable (fun x => f x*h x) volume from hl.integrable_mul hh) (hl.integrable_sq.const_mul b),
      integral_const_mul,hff,mul_one]
    exact add_neg_cancel _
  obtain ⟨hna,hi,he⟩ := hk b
  have hnneg : 0 ≤ excess m f d := sub_nonneg.mpr (tangent hn hm hu hf hp hd hna hi hdot).2.1
  by_contra he'
  exact (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (neg_ne_zero.mpr he')) hneg).not_ge (hnneg.trans_eq he)

theorem negative (hn:1 ≤ N) (hm:1 < m) (hu:m < 2) (hf:maxer (offset N) m f)
    (hh:MemLp h 2 volume) (hr:∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h x=F ‖x‖)
    (hk:∀ b:ℝ, let d:=fun x=>h x+b*f x;
        FiniteNearForm d ∧ Integrable (fun x=>jac m f x*d x^2) volume ∧
        excess m f d = b^2*excess m f f) : h =ᵐ[volume] 0 := by
  obtain ⟨_,hS,hs,_⟩ := noPlateau hn hm hu hf
  have hp : ∀ᵐ x ∂volume, 0 < f x := hS.mono fun x hx => hs x hx
  have hd := orthogonal hn hm hu hf hp hh hk
  have h0 := hk 0
  simp only [zero_mul,add_zero,zero_pow (by decide : 2≠0)] at h0
  obtain ⟨hnear,hi,he⟩ := h0
  have dg := (tangent hn hm hu hf hp hh hnear hi hd).1
  by_contra hne
  have hz : 0 < massL2 h := by
    refine lt_of_le_of_ne (massL2_nonneg _) ?_
    intro eq
    have hzero := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg |h x|)
      (sq_int dg.l2)).mp eq.symm
    apply hne
    filter_upwards [hzero] with x hx
    exact abs_eq_zero.mp (sq_eq_zero_iff.mp hx)
  let c := (Real.sqrt (massL2 h))⁻¹
  let g := P2Mass.amplitude c h
  have dh : Domain m g := dg.scale c
  have h1 : massL2 g = 1 := by
    unfold g c
    rw [P2Mass.massL2_amplitude,inv_pow,Real.sq_sqrt hz.le,inv_mul_cancel₀ hz.ne']
  have hx : (fun x=>jac m f x*g x^2) = (fun x=>c^2*(jac m f x*h x^2)) := by
    funext x
    unfold g P2Mass.amplitude
    ring
  apply exclude hn hm hu hf hp dh.l2 h1 _ _ dh.near
  · rw [hx]
    exact hi.const_mul _
  · change (∫ x,jac m f x*g x^2) = criticalForm (fun x=>c*h x)
    rw [hx,integral_const_mul,energy_scale hn (zero_lt_one.trans hm) hu dg c]
    exact congrArg (c^2*·) (sub_eq_zero.mp he)
  · obtain ⟨F,hF⟩ := hr
    exact ⟨fun r=>c*F r,hF.mono fun x hfx => congrArg (c*·) hfx⟩
  · unfold dot g P2Mass.amplitude
    simp_rw [mul_left_comm (f _) c,integral_const_mul]
    exact mul_eq_zero_of_right c hd

end TF44
