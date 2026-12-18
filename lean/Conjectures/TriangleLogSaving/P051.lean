import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Filter Topology

theorem Conjectures.TriangleLogSaving.P051 :
∀ (θ : ℝ) (H : ℂ → ℂ),
  0 < θ → θ < 1 / 2 →
  let Ω : Set ℂ := {s : ℂ | θ < s.re}
  DifferentiableOn ℂ H Ω →
  (∀ s ∈ Ω, H s ≠ 0) →
  H 1 = 1 →
  ∃ L : ℂ → ℂ,
    DifferentiableOn ℂ L Ω ∧
    L 1 = 0 ∧
    (∀ s ∈ Ω, Complex.exp (L s) = H s) ∧
    (∀ s ∈ Ω, deriv L s = deriv H s / H s) := by
  intro θ H _ ht Ω hd hn h1
  have ho : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (1 : ℂ) ∈ Ω := by
    change θ < (1 : ℂ).re
    rw [Complex.one_re]
    exact ht.trans (by norm_num)
  have hc : Convex ℝ Ω := convex_halfSpace_re_gt θ
  let _ : ContractibleSpace Ω := hc.contractibleSpace ⟨1, hmem⟩
  have hs : IsSimplyConnected Ω := by unfold IsSimplyConnected; infer_instance
  obtain ⟨F, hF, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs ho hd.continuousOn
    (by rintro ⟨z, hz, eq⟩; exact hn z hz eq)
  let L := fun z => F z - F 1
  have hex : ∀ z ∈ Ω, Complex.exp (L z) = H z := by
    intro z hz
    unfold L
    rw [Complex.exp_sub, show Complex.exp (F z) = H z from he hz,
      show Complex.exp (F 1) = H 1 from he hmem, h1, div_one]
  have hder : ∀ z ∈ Ω, HasDerivAt L (deriv H z / H z) z := by
    intro z hz
    have hnz := hn z hz
    have hdq := ((hd.differentiableAt (ho.mem_nhds hz)).hasDerivAt.div_const (H z)).clog
      (by simp [div_self hnz])
    simp only [div_self hnz, div_one] at hdq
    apply (hdq.add_const (L z)).congr_of_eventuallyEq
    have hl : ContinuousAt L z :=
      (hF.continuousAt (ho.mem_nhds hz)).sub continuousAt_const
    have hi : ContinuousAt (fun w => (L w - L z).im) z :=
      Complex.continuous_im.continuousAt.comp (hl.sub continuousAt_const)
    have hi' := hi (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi)
      (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
    filter_upwards [ho.mem_nhds hz, hi'] with w hw hb
    change L w = Complex.log (H w / H z) + L z
    rw [← hex w hw, ← hex z hz, ← Complex.exp_sub, Complex.log_exp hb.1 hb.2.le,
      sub_add_cancel]
  exact ⟨L, fun z hz => (hder z hz).differentiableAt.differentiableWithinAt,
    sub_self _, hex, fun z hz => (hder z hz).deriv⟩

