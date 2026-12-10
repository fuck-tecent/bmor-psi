import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Upstream.AlpogeRouteRatiosRegularizedZetaInverseEnvelope.Disk
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Upstream.AlpogeRouteRatiosPoleSubtractedZetaEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Upstream.AlpogeRouteRatiosAnchoredInverseLEnvelope.Euler

/- Adapted from Goldbach-Proofs/goldbach-proofs, revision e2cca9593b78168ebcf790f9d0c976cf1b43b1fe,
lean/Conjectures/Goldbach/AlpogeRouteRatiosRegularizedZetaInverseEnvelope.lean, git blob 49d9a46d0f1912715da0b50ad8de886944d8dd0a.
Original declarations: halfplane_nonzero, Conjectures.Goldbach.AlpogeRouteRatiosRegularizedZetaInverseEnvelope. -/

/- Uses the public pole-subtracted zeta envelope and AnchoredInverse.anchor (commit 3ad4dd2b) only on Re s = 2. -/

open Complex Metric Set
open RegularizedModelCoarseSource.PoleInverse

private lemma halfplane_nonzero (rh : RiemannHypothesis) {z : ℂ} (hz : 1/2<z.re) (hne : z ≠ 1) :
    riemannZeta z ≠ 0 := by
  intro hzero
  have hh := rh z hzero (by
    rintro ⟨n,rfl⟩
    simp at hz
    linarith [Nat.cast_nonneg (α:=ℝ) n]) hne
  linarith

theorem RegularizedModelCoarseSource.AlpogeRouteRatiosRegularizedZetaInverseEnvelope : (by
  exact
    let g : ℂ → ℂ := fun s => if s=1 then 1 else (s-1)*riemannZeta s
    RiemannHypothesis → ∀ s : ℂ, 3/4 ≤ s.re → s.re ≤ 2 →
      let inv := if s=1 then 0 else (riemannZeta s)⁻¹
      ‖inv‖ ≤ (6 : ℝ)*120^14*(2+|s.im|)^14) := by
  intro g rh s hs hs' val
  let B : ℝ := 2+|s.im|
  have hB : 2 ≤ B := by dsimp [B]; linarith [abs_nonneg s.im]
  have hB0 : 0 < B := by linarith
  by_cases hs1 : s=1
  · simp only [val,ite_eq_left hs1,norm_zero]
    positivity
  have hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re} ∧
      ∀ z : ℂ, 0 < z.re → ‖g z‖ ≤ ‖z‖ + ‖z‖*‖z-1‖/z.re :=
    RegularizedModelCoarseSource.AlpogeRouteRatiosPoleSubtractedZetaEnvelope
  let c : ℂ := 2+(s.im:ℂ)*I
  have hcr : c.re=2 := by simp [c]
  have hci : c.im=s.im := by simp [c]
  have hc1 : c ≠ 1 := by intro h; rw [h] at hcr; norm_num at hcr
  have hcn : ‖c‖ ≤ B := by
    have h := Complex.norm_le_abs_re_add_abs_im c
    simpa [hcr,hci,B] using h
  let f : ℂ → ℂ := fun w => g (w+c)
  have hleft (w : ℂ) (hw : w ∈ ball 0 (23/16)) : 1/2 < (w+c).re := by
    rw [Complex.add_re,hcr]
    have hh := mem_ball_zero_iff.mp hw
    linarith [Complex.abs_re_le_norm w,neg_abs_le w.re]
  have hf : AnalyticOnNhd ℂ f (ball 0 (23/16)) := by
    intro w hw
    have hin : AnalyticAt ℂ (fun u : ℂ => u+c) w := by fun_prop
    exact (hg.1 (w+c) (by change 0 < (w+c).re; linarith [hleft w hw])).comp (f:=fun u : ℂ => u+c) (x:=w) hin
  have hn (w : ℂ) (hw : w ∈ ball 0 (23/16)) : f w ≠ 0 := by
    dsimp only [f,g]
    split_ifs with h
    · exact one_ne_zero
    · exact mul_ne_zero (sub_ne_zero.mpr h) (halfplane_nonzero rh (hleft w hw) h)
  have hu (w : ℂ) (hw : w ∈ ball 0 (23/16)) : ‖f w‖ ≤ 20*B^2 := by
    have hR := hleft w hw
    have hR0 : 0 < (w+c).re := by linarith
    apply (hg.2 (w+c) hR0).trans
    have h1 : ‖w+c‖ ≤ 2*B := by linarith [norm_add_le w c,mem_ball_zero_iff.mp hw]
    have h2 : ‖w+c-1‖ ≤ 3*B := by
      have h := norm_sub_le (w+c) (1:ℂ)
      rw [norm_one] at h
      linarith
    have hprod := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hr : ‖w+c‖*‖w+c-1‖/(w+c).re ≤ 2*(‖w+c‖*‖w+c-1‖) := by
      apply (div_le_iff₀ hR0).2
      nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg (w+c)) (norm_nonneg (w+c-1))) (show 0 ≤ 2*(w+c).re-1 by linarith)]
    nlinarith only [h1,hprod,hr,mul_nonneg hB0.le (show 0 ≤ B-2 by linarith)]
  have hzc : 1/2 ≤ ‖riemannZeta c‖ := by
    have h := RegularizedModelCoarseSource.AnchoredInverse.anchor (1:DirichletCharacter ℂ 1) (s:=c) (by rw [hcr]; norm_num)
    rw [DirichletCharacter.LFunction_modOne_eq,hcr,norm_inv] at h
    have hi := (le_max_right _ _).trans h
    have hpos : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by rw [hcr]; norm_num))
    rw [← one_div, div_le_iff₀ hpos] at hi
    linarith
  have hshift : B/3 ≤ ‖c-1‖ := by
    have h1 := Complex.re_le_norm (c-1)
    have h2 := Complex.abs_im_le_norm (c-1)
    simp only [Complex.sub_re,hcr,Complex.one_re,Complex.sub_im,hci,Complex.one_im,sub_zero] at h1 h2
    dsimp [B]; linarith
  have hc : B/6 ≤ ‖f 0‖ := by
    simp only [f,zero_add,g,ite_eq_right hc1,norm_mul]
    linarith only [mul_le_mul hshift hzc (by norm_num : (0:ℝ) ≤ 1/2) (norm_nonneg _)]
  have hsdis : ‖s-c‖ ≤ 5/4 := by
    have h := Complex.norm_le_abs_re_add_abs_im (s-c)
    simp only [Complex.sub_re,hcr,Complex.sub_im,hci,sub_self,abs_zero,add_zero,
      abs_of_nonpos (by linarith : s.re-2 ≤ 0)] at h
    linarith
  have hh := disk_lower hB hf hn hu hc hsdis
  have hfinal := hc.trans hh
  simp only [f,sub_add_cancel,g,ite_eq_right hs1,norm_mul] at hfinal
  have hsBound : ‖s-1‖ ≤ B := by
    have h := Complex.norm_le_abs_re_add_abs_im (s-1)
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at h
    have hReal : |s.re-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    dsimp only [B]; linarith
  have step : B*(1/6) ≤ B*(‖riemannZeta s‖*(120*B)^14) := by
    calc
      _ = B/6 := by ring
      _ ≤ _ := hfinal
      _ ≤ (B*‖riemannZeta s‖)*(120*B)^14 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsBound (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hh' := le_of_mul_le_mul_left step hB0
  rw [mul_pow] at hh'
  simp only [val,ite_eq_right hs1,norm_inv]
  rw [← one_div,div_le_iff₀ (norm_pos_iff.mpr (halfplane_nonzero rh (by linarith) hs1))]
  change 1 ≤ 6*120^14*B^14*‖riemannZeta s‖
  linarith only [hh']
