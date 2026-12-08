import Conjectures.Goldbach.GmUnsmoothPsiAp
import Mathlib
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools

noncomputable section
namespace PrimePowerAP.FourPole

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux

-- Analytic estimates adapted from Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19.
/-! ### Part 1: Even-entire Hadamard zero-sum inequality -/

private lemma remove_prescribed_disk_zeros (f : ℂ → ℂ) (c : ℂ) (r R : ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hc : f c ≠ 0) (Z : Finset ℂ)
    (hZ : ∀ z : ℂ, z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧
      (∀ z ∈ closedBall c r, g z ≠ 0) ∧
      ∀ w, f w = (∏ z ∈ Z, (w - z) ^ analyticOrderNatAt f z) * g w := by
  classical
  have hR := hr.trans hrR
  have hcenter : c ∈ closedBall c R := by simpa using hR
  have hfinite := (hf.exists_analyticOrderAt_ne_top_iff_forall (isConnected_closedBall hR)).mp
    ⟨⟨c, hcenter⟩, by rw [(hf c hcenter).analyticOrderAt_eq_zero.mpr hc]; simp⟩
  let m (z : ℂ) := analyticOrderNatAt f z
  let P (w : ℂ) := ∏ z ∈ Z, (w - z) ^ m z
  let Q (z w : ℂ) := ∏ a ∈ Z.erase z, (w - a) ^ m a
  have hsplit {z : ℂ} (hz : z ∈ Z) (w : ℂ) : P w = (w - z) ^ m z * Q z w :=
    (Z.mul_prod_erase (fun a => (w - a) ^ m a) hz).symm
  have hprod {F : Finset ℂ} {w : ℂ} (hw : w ∉ F) :
      (∏ a ∈ F, (w - a) ^ m a) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hw (he ▸ ha)))
  have hprodAn (F : Finset ℂ) (w : ℂ) : AnalyticAt ℂ (fun b => ∏ a ∈ F, (b - a) ^ m a) w := by
    fun_prop
  have hlocal (z : ℂ) (hz : z ∈ Z) :
      ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
        ∀ᶠ w in 𝓝 z, f w = (w - z) ^ m z * u w := by
    have hzR := closedBall_subset_closedBall hrR ((hZ z).mp hz).1
    exact (hf z hzR).analyticOrderAt_ne_top.mp (hfinite ⟨z, hzR⟩)
  choose u hu hune hfac using hlocal
  let g (w : ℂ) := if hw : w ∈ Z then u w hw w / Q w w else f w / P w
  refine ⟨g, ?_, ?_, ?_⟩
  · intro z hzR
    by_cases hz : z ∈ Z
    · have hQ : Q z z ≠ 0 := hprod (Finset.notMem_erase _ _)
      apply ((hu z hz).div (hprodAn (Z.erase z) z) hQ).congr
      have havoid : ∀ᶠ w in 𝓝 z, w ∉ Z.erase z :=
        (Z.erase z).isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase _ _)
      filter_upwards [havoid, hfac z hz] with w hw hfw
      change u z hz w / Q z w = g w
      by_cases hwz : w = z
      · subst w
        simp [g, hz]
      · have hwZ : w ∉ Z := fun h => hw (Finset.mem_erase.mpr ⟨hwz, h⟩)
        have hpow := pow_ne_zero (m z) (sub_ne_zero.mpr hwz)
        simp only [g, dite_eq_right hwZ, hfw, hsplit hz w]
        field_simp
    · apply ((hf z hzR).div (hprodAn Z z) (hprod hz)).congr
      filter_upwards [Z.isClosed.isOpen_compl.mem_nhds (show z ∉ Z from hz)] with w hw
      change w ∉ Z at hw
      simp [g, hw, P]
  · intro z hzr
    by_cases hz : z ∈ Z
    · simp only [g, dite_eq_left hz]
      exact div_ne_zero (hune z hz) (hprod (Finset.notMem_erase _ _))
    · simp only [g, dite_eq_right hz]
      exact div_ne_zero (fun he => hz ((hZ z).mpr ⟨hzr, he⟩)) (hprod hz)
  · intro w
    change f w = P w * g w
    by_cases hw : w ∈ Z
    · have h := (hfac w hw).self_of_nhds
      rw [h, hsplit hw w]
      simp only [g, dite_eq_left hw]
      have hQ : Q w w ≠ 0 := hprod (Finset.notMem_erase _ _)
      field_simp
    · simp only [g, dite_eq_right hw]
      have hP : P w ≠ 0 := hprod hw
      field_simp

private lemma remove_disk_zeros (f : ℂ → ℂ) (c : ℂ) (r R : ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    ∃ (Z : Finset ℂ) (g : ℂ → ℂ), (∀ z : ℂ, z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0) ∧
      AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ closedBall c r, g z ≠ 0) ∧
      ∀ w, f w = (∏ z ∈ Z, (w - z) ^ analyticOrderNatAt f z) * g w := by
  classical
  have hrAn : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR)
  have hd := hrAn.preimage_zero_mem_codiscreteWithin hc (mem_closedBall_self hr)
    (isConnected_closedBall hr)
  have hfinite : {z ∈ closedBall c r | f z = 0}.Finite :=
    ((isCompact_closedBall c r).finite_sdiff_of_mem_codiscreteWithin hd).subset
      (fun z hz => ⟨hz.1, by simp [hz.2]⟩)
  let Z := hfinite.toFinset
  have hZ (z : ℂ) : z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0 := hfinite.mem_toFinset
  obtain ⟨g, han, hnz, hfac⟩ := remove_prescribed_disk_zeros f c r R hr hrR hf hc Z hZ
  exact ⟨Z, g, hZ, han, hnz, hfac⟩

private lemma logDeriv_oscillation_on_disk {g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hd : DifferentiableOn ℂ g (ball 0 R)) (hn : ∀ w ∈ ball (0 : ℂ) R, g w ≠ 0)
    (hb : ∀ w ∈ ball (0 : ℂ) R, ‖g w‖ ≤ ‖g 0‖ * Real.exp M) {z : ℂ} (hz : ‖z‖ < R / 2) :
    ‖logDeriv g z - logDeriv g 0‖ ≤ 96 * ‖z‖ * (M / R ^ 2) := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hh : DifferentiableOn ℂ (logDeriv g) (ball 0 R) := (hd.deriv isOpen_ball).div hd hn
  obtain ⟨u, hu0, hu⟩ := hh.isExactOn_ball.with_val_at (0 : ℂ) 0
  have hud : DifferentiableOn ℂ u (ball 0 R) := fun w hw =>
    (hu w hw).differentiableAt.differentiableWithinAt
  have heud : DifferentiableOn ℂ (fun w => Complex.exp (u w)) (ball 0 R) := fun w hw =>
    (hu w hw).cexp.differentiableAt.differentiableWithinAt
  obtain ⟨k, _, heq⟩ := (logDeriv_eqOn_iff hd heud isOpen_ball (convex_ball _ _).isPreconnected
    (fun w _ => Complex.exp_ne_zero _) hn).mp (by
      intro w hw
      rw [logDeriv_apply (fun w => Complex.exp (u w)), (hu w hw).cexp.deriv]
      field_simp)
  have hk : g 0 = k := by simpa [hu0] using heq h0
  have hre (w : ℂ) (hw : w ∈ ball 0 R) : (u w).re ≤ M := by
    apply Real.exp_le_exp.mp
    have h := hb w hw
    rw [show g w = g 0 * Complex.exp (u w) by simpa [hk] using heq hw,
      norm_mul, Complex.norm_exp] at h
    exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hn 0 h0))).mp h
  have hder (w : ℂ) (hw : w ∈ ball (0 : ℂ) (R / 2)) : ‖logDeriv g w‖ ≤ 24 * M / R := by
    have hw' := mem_ball_zero_iff.mp hw
    have geo (v : ℂ) (hv : v ∈ closedBall w (R / 4)) : ‖v‖ ≤ 3 * R / 4 := by
      have hh : ‖v - w‖ ≤ R / 4 := by simpa only [mem_closedBall, dist_eq_norm] using hv
      linarith [norm_le_norm_sub_add v w]
    have inc : closedBall w (R / 4) ⊆ ball (0 : ℂ) R :=
      fun v hv => mem_ball_zero_iff.mpr (by linarith [geo v hv])
    have hC (v : ℂ) (hv : v ∈ sphere w (R / 4)) : ‖u v‖ ≤ 6 * M := by
      have hv' := sphere_subset_closedBall hv
      have hvr := geo v hv'
      apply (Complex.borelCaratheodory_zero hM hud (fun v hv => hre v hv) hR (inc hv') hu0).trans
      apply (div_le_iff₀ (by linarith)).2
      nlinarith only [mul_le_mul_of_nonneg_left hvr hM.le]
    rw [← (hu w (mem_ball_zero_iff.mpr (by linarith))).deriv]
    apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < R / 4)
      (hud.diffContOnCl_ball inc) hC).trans_eq
    ring
  have hmap : MapsTo (logDeriv g) (ball 0 (R / 2)) (closedBall (logDeriv g 0) (48 * M / R)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    calc
      _ ≤ ‖logDeriv g w‖ + ‖logDeriv g 0‖ := norm_sub_le ..
      _ ≤ 24 * M / R + 24 * M / R := add_le_add (hder w hw) (hder 0 (mem_ball_self (by positivity)))
      _ = _ := by ring
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (hh.mono (ball_subset_ball (by linarith : R / 2 ≤ R))) hmap (mem_ball_zero_iff.mpr hz)
  rw [dist_eq_norm, dist_zero_right] at hs
  exact hs.trans_eq (by ring)

private lemma quotient_relative_growth {f g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (Z : Finset ℂ) (m : ℂ → ℕ) (hZ : ∀ ρ ∈ Z, ‖ρ‖ ≤ R)
    (hfac : ∀ w, f w = (∏ ρ ∈ Z, (w - ρ) ^ (m ρ)) * g w)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 (2 * R)))
    (hb : ∀ w ∈ sphere (0 : ℂ) (2 * R), ‖f w‖ ≤ ‖f 0‖ * Real.exp M) :
    ∀ w ∈ ball (0 : ℂ) R, ‖g w‖ ≤ ‖g 0‖ * Real.exp M := by
  let P (w : ℂ) := ∏ ρ ∈ Z, (w - ρ) ^ (m ρ)
  have hboundary (w : ℂ) (hw : w ∈ sphere 0 (2 * R)) : ‖g w‖ ≤ ‖g 0‖ * Real.exp M := by
    have hnw : ‖w‖ = 2 * R := by simpa only [mem_sphere, dist_zero_right] using hw
    have hcmp : ‖P 0‖ ≤ ‖P w‖ := by
      simp only [P, norm_prod, norm_pow, zero_sub, norm_neg]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro ρ hr
      apply pow_le_pow_left₀ (norm_nonneg _)
      linarith [norm_le_norm_sub_add w ρ, hZ ρ hr]
    have hpos : 0 < ‖P w‖ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
      pow_ne_zero _ (sub_ne_zero.mpr (fun he => by have hh := hZ ρ hρ; rw [← he] at hh; linarith)))
    have h := hb w hw
    rw [hfac w, hfac 0, norm_mul, norm_mul] at h
    change ‖P w‖ * ‖g w‖ ≤ ‖P 0‖ * ‖g 0‖ * Real.exp M at h
    apply (mul_le_mul_iff_right₀ hpos).mp
    exact h.trans (by rw [← mul_assoc]; gcongr)
  intro w hw
  have hd : DiffContOnCl ℂ g (ball 0 (2 * R)) :=
    hg.differentiableOn.diffContOnCl_ball Set.Subset.rfl
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
    (fun v hv => hboundary v (by rwa [frontier_ball (0 : ℂ) (by positivity : 2 * R ≠ 0)] at hv))
  exact subset_closure (ball_subset_ball (by linarith : R ≤ 2 * R) hw)

private lemma logDeriv_finite_factorization {f g : ℂ → ℂ} (Z : Finset ℂ) (m : ℂ → ℕ)
    (hfac : ∀ w, f w = (∏ ρ ∈ Z, (w - ρ) ^ (m ρ)) * g w)
    {w : ℂ} (hw : w ∉ Z) (hgd : DifferentiableAt ℂ g w) (hgn : g w ≠ 0) :
    logDeriv f w = (∑ ρ ∈ Z, (m ρ : ℂ) / (w - ρ)) + logDeriv g w := by
  let P (w : ℂ) := ∏ ρ ∈ Z, (w - ρ) ^ (m ρ)
  have hn (ρ : ℂ) (hr : ρ ∈ Z) : w - ρ ≠ 0 := sub_ne_zero.mpr (fun he => hw (he ▸ hr))
  have hz : P w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hn ρ hρ)
  have hd : DifferentiableAt ℂ P w := by dsimp [P]; fun_prop
  have heq : f = fun w => P w * g w := funext hfac
  rw [heq, logDeriv_fun_mul w hz hgn hd hgd]
  congr 1
  rw [show logDeriv P w = _ from logDeriv_fun_prod (f := fun ρ (v : ℂ) => (v - ρ) ^ (m ρ))
    (fun ρ hρ => pow_ne_zero _ (hn ρ hρ)) (fun _ _ => by fun_prop)]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [logDeriv_fun_pow (f := fun v : ℂ => v - ρ) (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]

private lemma imaginary_axis_zeros_logDeriv_disk {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h₀ : f 0 ≠ 0) (heven : ∀ w, f (-w) = f w) (haxis : ∀ w, f w = 0 → w.re = 0)
    {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hb : ∀ w ∈ sphere (0 : ℂ) (2 * R), ‖f w‖ ≤ ‖f 0‖ * Real.exp M)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ‖ρ‖ ≤ R ∧ f ρ = 0)
    {z : ℂ} (hz : 0 < z.re) (hzR : ‖z‖ < R / 2) :
    (∑ ρ ∈ S, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) ≤
      (logDeriv f z).re + 96 * ‖z‖ * (M / R ^ 2) := by
  obtain ⟨Z, g, hZ, hg, hgn, hfac⟩ := remove_disk_zeros f 0 R (2 * R) hR.le (by linarith)
    (fun w _ => hf.analyticAt w) h₀
  let m := analyticOrderNatAt f
  have hroot (ρ : ℂ) (hρ : ρ ∈ Z) := (hZ ρ).1 hρ
  have hax (ρ : ℂ) (hρ : ρ ∈ Z) := haxis ρ (hroot ρ hρ).2
  have hle (ρ : ℂ) (hρ : ρ ∈ Z) := mem_closedBall_zero_iff.mp (hroot ρ hρ).1
  have hzr : z ∈ ball 0 R := mem_ball_zero_iff.mpr (by linarith)
  have hzr' := ball_subset_closedBall hzr
  have hinc : closedBall (0 : ℂ) R ⊆ closedBall 0 (2 * R) := closedBall_subset_closedBall (by linarith)
  have hzZ : z ∉ Z := fun h => hz.ne' (hax z h)
  have h0Z : (0 : ℂ) ∉ Z := fun h => h₀ (hroot 0 h).2
  have hsum := logDeriv_finite_factorization Z m hfac hzZ
    (hg z (hinc hzr')).differentiableAt (hgn z hzr')
  have hsum₀ := logDeriv_finite_factorization Z m hfac h0Z
    (hg 0 (mem_closedBall_self (by linarith))).differentiableAt (hgn 0 (mem_closedBall_self hR.le))
  have hld : logDeriv f 0 = 0 := by
    have hf' := deriv_comp_neg f (0 : ℂ)
    rw [show (fun w => f (-w)) = f from funext heven, neg_zero] at hf'
    simp only [logDeriv_apply]
    have h : deriv f 0 = 0 := by linear_combination (norm := ring_nf) (1 / 2 : ℂ) * hf'
    rw [h, zero_div]
  have hc : (logDeriv g 0).re = 0 := by
    have H := congrArg Complex.re hsum₀
    rw [hld, zero_re, add_re, Complex.re_sum] at H
    have hh : (∑ ρ ∈ Z, ((m ρ : ℂ) / (0 - ρ)).re) = 0 := by
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp [Complex.div_re, hax ρ hρ]
    linarith
  have hosc := logDeriv_oscillation_on_disk hR hM
    (hg.differentiableOn.mono (Set.Subset.trans ball_subset_closedBall hinc))
    (fun w hw => hgn w (ball_subset_closedBall hw))
    (quotient_relative_growth hR Z m hle hfac hg hb) hzR
  have hreal := (Complex.abs_re_le_norm (logDeriv g z - logDeriv g 0)).trans hosc
  rw [sub_re, hc, sub_zero] at hreal
  have hsub : S ⊆ Z := fun ρ hρ => (hZ ρ).2 ⟨mem_closedBall_zero_iff.mpr (hS ρ hρ).1, (hS ρ hρ).2⟩
  have hnonnegative (ρ : ℂ) (hρ : ρ ∈ Z) : 0 ≤ ((m ρ : ℂ) / (z - ρ)).re := by
    simp only [Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero,
      sub_re, hax ρ hρ, sub_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hz.le) (Complex.normSq_nonneg _)
  have hcmp := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ρ => ((m ρ : ℂ) / (z - ρ)).re)
    hsub (fun ρ hρ _ => hnonnegative ρ hρ)
  have hrealSum := congrArg Complex.re hsum
  rw [add_re, Complex.re_sum] at hrealSum
  change (∑ ρ ∈ S, ((m ρ : ℂ) / (z - ρ)).re) ≤ _
  linarith only [hcmp, (abs_le.mp hreal).1, hrealSum]

private lemma even_entire_zero_sum_le_logDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf₀ : f 0 ≠ 0) (heven : ∀ w, f (-w) = f w) (haxis : ∀ w, f w = 0 → w.re = 0)
    (L : ℝ → ℝ) (hbound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ Real.exp (L R))
    (hsmall : Tendsto (fun R : ℝ => L R / R ^ 2) atTop (𝓝 0))
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, f ρ = 0) {z : ℂ} (hz : 0 < z.re) :
    (∑ ρ ∈ S, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) ≤ (logDeriv f z).re := by
  let c := Real.log ‖f 0‖
  let M (R : ℝ) := L R - c + 1
  have hpos := norm_pos_iff.mpr hf₀
  have ec : Real.exp c = ‖f 0‖ := Real.exp_log hpos
  have hSbound : ∀ᶠ R : ℝ in atTop, ∀ ρ ∈ S, 2 * ‖ρ‖ ≤ R :=
    S.eventually_all.mpr (fun ρ _ => eventually_ge_atTop _)
  have hrem : Tendsto (fun R : ℝ => 96 * ‖z‖ * (M R / (R / 2) ^ 2)) atTop (𝓝 0) := by
    have hdec : Tendsto (fun R : ℝ => (1 - c) * (R⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.pow 2).const_mul (1 - c)
    have H := (hsmall.add hdec).const_mul (384 * ‖z‖)
    apply Tendsto.congr' _ (by simpa only [zero_add, mul_zero] using H)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp only [M]
    field_simp [hR.ne']
    ring
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa only [add_zero] using hrem.const_add (logDeriv f z).re)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (4 * ‖z‖), hSbound] with R hR hzR hSR
  have hRp : 0 < R := by linarith
  have hc : c ≤ L R := by
    apply Real.exp_le_exp.mp
    rw [ec]
    exact hbound R hR 0 (by simpa using hRp.le)
  apply imaginary_axis_zeros_logDeriv_disk hf hf₀ heven haxis (R := R / 2) (M := M R)
    (by linarith) (by dsimp [M]; linarith) _ S (fun ρ hρ => ⟨by linarith [hSR ρ hρ], hS ρ hρ⟩) hz
    (by linarith)
  intro w hw
  have hn : ‖w‖ = R := by simpa [mem_sphere, show 2 * (R / 2) = R by ring] using hw
  apply (hbound R hR w hn.le).trans
  rw [← ec, ← Real.exp_add, Real.exp_le_exp]
  dsimp only [M]
  linarith

private lemma even_entire_zero_sum_le_logDeriv_any {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ z₀, f z₀ ≠ 0) (heven : ∀ w, f (-w) = f w) (haxis : ∀ w, f w = 0 → w.re = 0)
    (L : ℝ → ℝ) (hbound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ Real.exp (L R))
    (hsmall : Tendsto (fun R : ℝ => L R / R ^ 2) atTop (𝓝 0))
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, f ρ = 0) {z : ℂ} (hz : 0 < z.re) :
    (∑ ρ ∈ S, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) ≤ (logDeriv f z).re := by
  classical
  have hfan : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  obtain ⟨z₀, hz₀⟩ := hne
  have hfin : analyticOrderAt f 0 ≠ ⊤ := by
    have h := (hfan.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp
      ⟨⟨z₀, mem_univ _⟩, by rw [(hf.analyticAt z₀).analyticOrderAt_eq_zero.mpr hz₀]; simp⟩
    exact h ⟨0, mem_univ _⟩
  let k := analyticOrderNatAt f 0
  obtain ⟨u, hu, hu0, hfac0⟩ := (hf.analyticAt 0).analyticOrderAt_ne_top.mp hfin
  have hfac0' : ∀ᶠ w in 𝓝 (0 : ℂ), f w = w ^ k * u w :=
    hfac0.mono fun w hw => by simpa only [sub_zero, smul_eq_mul, k] using hw
  let g (w : ℂ) : ℂ := if w = 0 then u 0 else f w / w ^ k
  have hgf : ∀ w : ℂ, f w = w ^ k * g w := by
    intro w
    by_cases hw : w = 0
    · subst hw
      have h0 := hfac0'.self_of_nhds
      simp [g, h0]
    · simp only [g, ite_eq_right hw]
      exact (mul_div_cancel₀ _ (pow_ne_zero k hw)).symm
  have hgu : ∀ᶠ w in 𝓝 (0 : ℂ), g w = u w := by
    filter_upwards [hfac0'] with w hw
    by_cases h0 : w = 0
    · subst h0; simp [g]
    · simp only [g, ite_eq_right h0, hw, mul_div_cancel_left₀ _ (pow_ne_zero k h0)]
  have hgd : Differentiable ℂ g := by
    intro w
    by_cases hw : w = 0
    · subst hw
      exact (hu.congr (hgu.mono fun _ h => h.symm)).differentiableAt
    · have hne_nhds : ∀ᶠ v in 𝓝 w, v ≠ 0 := isOpen_ne.mem_nhds hw
      have hloc : g =ᶠ[𝓝 w] fun v => f v / v ^ k := by
        filter_upwards [hne_nhds] with v hv; simp [g, hv]
      exact (((hf w).div ((differentiableAt_id).pow k) (pow_ne_zero k hw)).congr_of_eventuallyEq hloc)
  have hg0 : g 0 ≠ 0 := by simpa [g] using hu0
  have hneg_pow : ((-1 : ℂ) ^ k) = 1 := by
    have hcont : ContinuousAt u 0 := hu.continuousAt
    have hneg_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), f (-w) = (-w) ^ k * u (-w) :=
      (continuous_neg.continuousAt (x := (0 : ℂ))).eventually (by simpa only [neg_zero] using hfac0')
    have hconst : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ((-1 : ℂ) ^ k) * u (-w) = u w := by
      filter_upwards [nhdsWithin_le_nhds hfac0', nhdsWithin_le_nhds hneg_nhds,
        self_mem_nhdsWithin] with w h1 h2 hne0
      have h3 : (-w) ^ k * u (-w) = w ^ k * u w := by rw [← h2, heven, h1]
      have h4 : (-w) ^ k = (-1 : ℂ) ^ k * w ^ k := by rw [← mul_pow]; ring_nf
      rw [h4, mul_assoc] at h3
      have h5 : w ^ k * ((-1 : ℂ) ^ k * u (-w)) = w ^ k * u w := by linear_combination h3
      exact mul_left_cancel₀ (pow_ne_zero k hne0) h5
    have ht1 : Tendsto (fun w : ℂ => ((-1 : ℂ) ^ k) * u (-w)) (𝓝[≠] (0 : ℂ)) (𝓝 (((-1 : ℂ) ^ k) * u 0)) := by
      have hcn : Tendsto (fun w : ℂ => u (-w)) (𝓝[≠] (0 : ℂ)) (𝓝 (u 0)) :=
        (hcont.tendsto.comp (by simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto)).mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul hcn
    have ht2 : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 (u 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have heq : ((-1 : ℂ) ^ k) * u 0 = u 0 := tendsto_nhds_unique (ht1.congr' hconst) ht2
    have heq' : ((-1 : ℂ) ^ k) * u 0 = 1 * u 0 := by simpa using heq
    exact mul_right_cancel₀ hu0 heq'
  have hgeven : ∀ w : ℂ, g (-w) = g w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [g]
    · have hnw : -w ≠ 0 := neg_ne_zero.mpr hw
      simp only [g, ite_eq_right hnw, ite_eq_right hw, heven]
      have hpow : (-w) ^ k = w ^ k := by
        calc (-w) ^ k = ((-1 : ℂ) * w) ^ k := by ring_nf
          _ = (-1 : ℂ) ^ k * w ^ k := mul_pow _ _ _
          _ = w ^ k := by rw [hneg_pow, one_mul]
      rw [hpow]
  have hgaxis : ∀ w : ℂ, g w = 0 → w.re = 0 := by
    intro w hw
    exact haxis w (by rw [hgf w, hw, mul_zero])
  have hcomp : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ closedBall (0 : ℂ) 1, ‖g w‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hgd.continuous.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun w hw => (hC w hw).trans (le_max_left _ _)⟩
  obtain ⟨Cg, hCg0, hCg⟩ := hcomp
  let Lg (R : ℝ) : ℝ := max (L R) (Real.log (Cg + 1))
  have hgbound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R → ‖g w‖ ≤ Real.exp (Lg R) := by
    intro R hR w hw
    by_cases hw1 : ‖w‖ ≤ 1
    · have h1 : ‖g w‖ ≤ Cg := hCg w (mem_closedBall_zero_iff.mpr hw1)
      have h2 : Cg ≤ Cg + 1 := by linarith
      have h3 : Cg + 1 = Real.exp (Real.log (Cg + 1)) := (Real.exp_log (by linarith)).symm
      exact (h1.trans h2).trans (h3.le.trans (Real.exp_le_exp.mpr (le_max_right _ _)))
    · have hw1' : 1 < ‖w‖ := lt_of_not_ge hw1
      have hw0 : w ≠ 0 := fun h => by simp [h] at hw1'; linarith
      have hpow1 : (1 : ℝ) ≤ ‖w‖ ^ k := one_le_pow₀ hw1'.le
      have hgw : ‖g w‖ ≤ ‖f w‖ := by
        simp only [g, ite_eq_right hw0, norm_div, norm_pow]
        exact div_le_self (norm_nonneg _) hpow1
      exact hgw.trans ((hbound R hR w hw).trans (Real.exp_le_exp.mpr (le_max_left _ _)))
  have hgsmall : Tendsto (fun R : ℝ => Lg R / R ^ 2) atTop (𝓝 0) := by
    have hconst : Tendsto (fun R : ℝ => Real.log (Cg + 1) / R ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.pow 2).const_mul (Real.log (Cg + 1))
    have hmax : Tendsto (fun R : ℝ => max (L R / R ^ 2) (Real.log (Cg + 1) / R ^ 2)) atTop (𝓝 (max 0 0)) :=
      hsmall.max hconst
    rw [max_self] at hmax
    refine hmax.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp [Lg]
    rcases le_total (L R) (Real.log (Cg + 1)) with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (sq_nonneg R))]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (sq_nonneg R))]
  let S' := S.erase 0
  have hS' : ∀ ρ ∈ S', g ρ = 0 := by
    intro ρ hρ
    have hne0 : ρ ≠ 0 := (Finset.mem_erase.mp hρ).1
    have hf0 : f ρ = 0 := hS ρ (Finset.mem_erase.mp hρ).2
    simp [g, hne0, hf0]
  have hmain := even_entire_zero_sum_le_logDeriv hgd hg0 hgeven hgaxis Lg hgbound hgsmall S' hS' hz
  have hord_eq : ∀ ρ ∈ S', analyticOrderNatAt g ρ = analyticOrderNatAt f ρ := by
    intro ρ hρ
    have hne0 : ρ ≠ 0 := (Finset.mem_erase.mp hρ).1
    have hpow_ne : ρ ^ k ≠ 0 := pow_ne_zero k hne0
    have hpow_an : AnalyticAt ℂ (fun w : ℂ => w ^ k) ρ := (analyticAt_id).pow k
    have hpow_ord : analyticOrderAt (fun w : ℂ => w ^ k) ρ = 0 :=
      hpow_an.analyticOrderAt_eq_zero.mpr hpow_ne
    have hmul := analyticOrderAt_mul hpow_an (hgd.analyticAt ρ)
    have hfeq : (fun w : ℂ => w ^ k) * g = f := funext (fun w => (hgf w).symm)
    rw [hfeq, hpow_ord, zero_add] at hmul
    simp only [analyticOrderNatAt, hmul]
  have hsum_S' : (∑ ρ ∈ S', ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) =
      (∑ ρ ∈ S', ((analyticOrderNatAt g ρ : ℂ) / (z - ρ)).re) :=
    Finset.sum_congr rfl fun ρ hρ => by rw [hord_eq ρ hρ]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hfz : f z ≠ 0 := fun h => hz.ne' (haxis z h)
  have hgz : g z ≠ 0 := fun h => hfz (by rw [hgf z, h, mul_zero])
  have hld : logDeriv f z = (k : ℂ) / z + logDeriv g z := by
    have hfeq : f = fun w => w ^ k * g w := funext hgf
    rw [hfeq, logDeriv_fun_mul (f := fun w : ℂ => w ^ k) (g := g) z (pow_ne_zero k hz0) hgz
      ((differentiableAt_id).pow k) (hgd z),
      logDeriv_fun_pow (f := fun w : ℂ => w) differentiableAt_id]
    simp [logDeriv_apply, div_eq_mul_inv]
  have hld_re : (logDeriv f z).re = ((k : ℂ) / z).re + (logDeriv g z).re := by
    rw [hld, Complex.add_re]
  have hk_nn : 0 ≤ ((k : ℂ) / z).re := by
    simp only [Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hz.le) (Complex.normSq_nonneg _)
  by_cases h0S : (0 : ℂ) ∈ S
  · have hsplit := Finset.add_sum_erase S (fun ρ => ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) h0S
    rw [← hsplit, sub_zero]
    change ((k : ℂ) / z).re + ∑ ρ ∈ S', ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re ≤ (logDeriv f z).re
    linarith only [hmain, hsum_S', hld_re]
  · have hS'_eq : S' = S := Finset.erase_eq_of_notMem h0S
    rw [← hS'_eq]
    linarith only [hmain, hsum_S', hld_re, hk_nn]

/-! ### Part 2: Gamma growth and Hadamard bounds for primitive L-functions and zeta -/

private lemma norm_Gamma_le_exp_RlogR {w : ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hw_re : 1 ≤ w.re) (hw_n : ‖w‖ ≤ R) :
    ‖Complex.Gamma w‖ ≤ Real.exp (R * Real.log (R + 1)) := by
  have hw0 : 0 < w.re := by linarith
  have hnorm : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
    rw [Complex.Gamma_eq_integral hw0]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    rw [Real.Gamma_eq_integral hw0]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
  let n : ℕ := ⌊R⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor hR
  have hre_le_R : w.re ≤ R := (Complex.re_le_norm w).trans hw_n
  have hre_le_n1 : w.re ≤ (n : ℝ) + 1 := hre_le_R.trans (Nat.lt_floor_add_one R).le
  have hconv : Real.Gamma w.re ≤ max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) := by
    let t : ℝ := (w.re - 1) / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hn_pos.le
    have ht1 : t ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    let a₁ : ℝ := 1 - t
    have ha₁ : 0 ≤ a₁ := by dsimp [a₁]; linarith
    have hpt : a₁ • (1 : ℝ) + t • ((n : ℝ) + 1) = w.re := by
      simp only [smul_eq_mul, a₁, t]; field_simp [hn_pos.ne']; ring
    have hc := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show ((n : ℝ) + 1) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
      ha₁ ht0 (show a₁ + t = 1 by dsimp [a₁]; ring)
    rw [hpt] at hc
    simp only [smul_eq_mul, a₁] at hc
    calc Real.Gamma w.re
        ≤ (1 - t) * Real.Gamma 1 + t * Real.Gamma ((n : ℝ) + 1) := hc
      _ ≤ (1 - t) * max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) +
            t * max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) := by ring
  have hgn : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have hfac_ge1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hmax : max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) = (n.factorial : ℝ) := by
    rw [Real.Gamma_one, hgn]; exact max_eq_right hfac_ge1
  have hfac_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hn_le_R : (n : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hpow_le : (n : ℝ) ^ n ≤ Real.exp (R * Real.log (R + 1)) := by
    have h1 : (n : ℝ) ^ n ≤ (R + 1) ^ n :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) n
    have h2 : (R + 1) ^ n = Real.exp ((n : ℝ) * Real.log (R + 1)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
    have h3 : (n : ℝ) * Real.log (R + 1) ≤ R * Real.log (R + 1) :=
      mul_le_mul_of_nonneg_right hn_le_R (Real.log_nonneg (by linarith))
    exact h1.trans (h2.le.trans (Real.exp_le_exp.mpr h3))
  exact hnorm.trans (hconv.trans (hmax.le.trans (hfac_pow.trans hpow_le)))

private lemma tendsto_log_div_sq (C A B : ℝ) :
    Tendsto (fun R : ℝ => (C + A * R * Real.log (R + B)) / R ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => C / R ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.pow 2).const_mul C
  have h2 : Tendsto (fun R : ℝ => A * (Real.log (R + B) / R)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hshift : Tendsto (fun R : ℝ => R + B) atTop atTop :=
      tendsto_atTop_add_const_right _ B tendsto_id
    have hlogB : Tendsto (fun R : ℝ => Real.log (R + B) / (R + B)) atTop (𝓝 0) :=
      hlog.comp hshift
    have hratio : Tendsto (fun R : ℝ => (R + B) / R) atTop (𝓝 1) := by
      have hB : Tendsto (fun R : ℝ => B / R) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_inv_atTop_zero.const_mul B).congr fun R => (div_eq_mul_inv B R).symm
      have h0 : Tendsto (fun R : ℝ => 1 + B / R) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hB
      rw [add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp [hR.ne']
    have hmul := (hlogB.mul hratio).const_mul A
    rw [zero_mul, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-B))] with R hR
    have hRB : R + B ≠ 0 := by linarith [le_max_right (0 : ℝ) (-B)]
    have hR0 : R ≠ 0 := by linarith [le_max_left (0 : ℝ) (-B)]
    field_simp [hRB, hR0]
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  field_simp [hR.ne']

private lemma norm_zeta_real_le_two {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖riemannZeta (σ : ℂ)‖ ≤ ‖riemannZeta (2 : ℂ)‖ := by
  have h1 : 1 < ((σ : ℂ)).re := by simp; linarith
  have h2 : 1 < ((2 : ℂ)).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_cpow h1, zeta_eq_tsum_one_div_nat_cpow h2]
  have hpos2 : ∀ n : ℕ, 0 ≤ (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (2 : ℝ))⁻¹) := by
    intro n; split_ifs <;> positivity
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hsum_σ : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ (σ : ℂ)‖) := by
    have h := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ))
    refine h.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn
      simp [hσc, Real.zero_rpow (by linarith : σ ≠ 0)]
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [norm_div, norm_one, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.ofReal_re, one_div]
  have hsum_2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hval2 : (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (2 : ℂ)) =
      ((∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext n
    by_cases hn : n = 0
    · subst hn; simp
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [one_div, h2c, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le, ← Complex.ofReal_inv]
  rw [hval2, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun n => by positivity)]
  refine (norm_tsum_le_tsum_norm hsum_σ).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hsum_σ hsum_2
  by_cases hn : n = 0
  · subst hn
    simp [hσc]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [norm_div, norm_one, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.ofReal_re, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn0 2) (Real.rpow_le_rpow_of_exponent_le hn1 hσ)

private lemma norm_completedLFunction_right_half_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ1 : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ R →
      ‖DirichletCharacter.completedLFunction χ (1 / 2 + z)‖ ≤
        Real.exp (C + 2 * R * Real.log (R + 3)) := by
  obtain ⟨Cs, hCs⟩ := Conjectures.Goldbach.GmDirichletZeroCountAux.GammaRatioAllT.norm_completedLFunction_strip_bounded
    χ (show (1 / 2 : ℝ) ≤ 2 by norm_num)
  have hcomp : IsCompact (closedBall (0 : ℂ) 3) := isCompact_closedBall 0 3
  have hcont : Continuous (fun z : ℂ => DirichletCharacter.completedLFunction χ (1 / 2 + z)) :=
    (DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp (continuous_const.add continuous_id)
  obtain ⟨Cc, hCc⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  let M : ℝ := max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) + 1
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hMpos : 0 < M := by linarith
  refine ⟨Real.log M, Real.log_nonneg hM1, fun R hR z hzre hzR => ?_⟩
  by_cases hre2 : z.re ≤ 3 / 2
  · by_cases him1 : |z.im| ≤ 1
    · have hball : z ∈ closedBall (0 : ℂ) 3 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 ≤ 3 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have h1 : z.re * z.re ≤ (3 / 2) ^ 2 := by nlinarith
          have h2 : z.im * z.im ≤ 1 := by
            have := sq_le_sq.mpr (show |z.im| ≤ |1| by simpa using him1)
            nlinarith
          nlinarith
        nlinarith [norm_nonneg z]
      have hb : ‖DirichletCharacter.completedLFunction χ (1 / 2 + z)‖ ≤ Cc := hCc z hball
      have hCcM : Cc ≤ M := by
        have : Cc ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        linarith
      have hexp : M ≤ Real.exp (Real.log M + 2 * R * Real.log (R + 3)) := by
        rw [Real.exp_add, Real.exp_log hMpos]
        exact le_mul_of_one_le_right hMpos.le (Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
      exact hb.trans (hCcM.trans hexp)
    · have him1' : 1 ≤ |(1 / 2 + z).im| := by
        have : (1 / 2 + z).im = z.im := by simp
        rw [this]; linarith
      have hs1 : (1 / 2 : ℝ) ≤ (1 / 2 + z).re := by simp; linarith
      have hs2 : (1 / 2 + z).re ≤ 2 := by simp; linarith
      have hb : ‖DirichletCharacter.completedLFunction χ (1 / 2 + z)‖ ≤ Cs := hCs (1 / 2 + z) hs1 hs2 him1'
      have hCsM : Cs ≤ M := by
        have : Cs ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have hexp : M ≤ Real.exp (Real.log M + 2 * R * Real.log (R + 3)) := by
        rw [Real.exp_add, Real.exp_log hMpos]
        exact le_mul_of_one_le_right hMpos.le (Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
      exact hb.trans (hCsM.trans hexp)
  · set s : ℂ := 1 / 2 + z
    have hs_re : 2 ≤ s.re := by simp [s]; linarith
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re; linarith
    have hγne : χ.gammaFactor s ≠ 0 := by
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hfac : DirichletCharacter.completedLFunction χ s = χ.LFunction s * χ.gammaFactor s :=
      ((eq_div_iff hγne).mp (χ.LFunction_eq_completed_div_gammaFactor s (.inl hs0))).symm
    rw [hfac, norm_mul]
    have hL : ‖χ.LFunction s‖ ≤ ‖riemannZeta (2 : ℂ)‖ :=
      (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.norm_LFunction_le_zeta χ (by linarith)).trans
        (norm_zeta_real_le_two hs_re)
    have hLM : ‖χ.LFunction s‖ ≤ M := by
      have : ‖riemannZeta (2 : ℂ)‖ ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hG : ‖χ.gammaFactor s‖ ≤ Real.exp (2 * R * Real.log (R + 3)) := by
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hG_gen : ∀ u : ℂ, 2 ≤ u.re → ‖u‖ ≤ R + 2 →
          ‖Complex.Gammaℝ u‖ ≤ Real.exp (2 * R * Real.log (R + 3)) := by
        intro u hu_re hu_n
        rw [Complex.Gammaℝ_def, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        have hpi_le : Real.pi ^ ((-u / 2).re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hpi1 (by simp; linarith)
        have hu2_re : 1 ≤ (u / 2).re := by simp; linarith
        have hu2_n' : ‖u / 2‖ ≤ (R + 2) / 2 := by rw [norm_div, Complex.norm_ofNat]; linarith
        have h1 : ‖Complex.Gamma (u / 2)‖ ≤ Real.exp (((R + 2) / 2) * Real.log ((R + 2) / 2 + 1)) :=
          norm_Gamma_le_exp_RlogR (R := (R + 2) / 2) (by linarith) hu2_re hu2_n'
        have hlog_le : Real.log ((R + 2) / 2 + 1) ≤ Real.log (R + 3) :=
          Real.log_le_log (by linarith) (by linarith)
        have hmul : ((R + 2) / 2) * Real.log ((R + 2) / 2 + 1) ≤ 2 * R * Real.log (R + 3) :=
          mul_le_mul (by linarith) hlog_le (Real.log_nonneg (by linarith)) (by linarith)
        exact (mul_le_of_le_one_left (norm_nonneg _) hpi_le).trans (h1.trans (Real.exp_le_exp.mpr hmul))
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · refine hG_gen s hs_re ?_
        calc ‖s‖ = ‖(1 / 2 : ℂ) + z‖ := rfl
          _ ≤ ‖(1 / 2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 1 / 2 + R := by norm_num; linarith
          _ ≤ R + 2 := by linarith
      · refine hG_gen (s + 1) (by simp; linarith) ?_
        calc ‖s + 1‖ = ‖(3 / 2 : ℂ) + z‖ := by congr 1; dsimp [s]; ring
          _ ≤ ‖(3 / 2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 3 / 2 + R := by norm_num; linarith
          _ ≤ R + 2 := by linarith
    calc ‖χ.LFunction s‖ * ‖χ.gammaFactor s‖
        ≤ M * Real.exp (2 * R * Real.log (R + 3)) := mul_le_mul hLM hG (norm_nonneg _) hMpos.le
      _ = Real.exp (Real.log M + 2 * R * Real.log (R + 3)) := by rw [Real.exp_add, Real.exp_log hMpos]

private lemma differentiableAt_gammaFactor_aux {q : ℕ} (χ : DirichletCharacter ℂ q) {z : ℂ}
    (hΓ : χ.gammaFactor z ≠ 0) : DifferentiableAt ℂ χ.gammaFactor z := by
  rcases χ.even_or_odd with he | ho
  · rw [funext he.gammaFactor_def] at hΓ ⊢
    have h := (differentiable_Gammaℝ_inv z).inv (inv_ne_zero hΓ)
    change DifferentiableAt ℂ (fun w => ((Complex.Gammaℝ w)⁻¹)⁻¹) z at h
    simpa only [inv_inv] using h
  · rw [funext ho.gammaFactor_def] at hΓ ⊢
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gammaℝ (w + 1))⁻¹) z := by
      have h0 : DifferentiableAt ℂ ((fun s : ℂ => s.Gammaℝ⁻¹) ∘ (fun w : ℂ => w + 1)) z :=
        DifferentiableAt.comp z (differentiable_Gammaℝ_inv (z + 1)) (differentiableAt_id.add_const (1 : ℂ))
      exact h0
    have h := h1.inv (inv_ne_zero hΓ)
    change DifferentiableAt ℂ (fun w => ((Complex.Gammaℝ (w + 1))⁻¹)⁻¹) z at h
    simpa only [inv_inv] using h

private lemma analyticOrderAt_comp_affine {f : ℂ → ℂ} {c b z : ℂ} (hc : c ≠ 0)
    (hf : AnalyticAt ℂ f (c * z + b)) :
    analyticOrderAt (fun w : ℂ => f (c * w + b)) z = analyticOrderAt f (c * z + b) := by
  let φ : ℂ → ℂ := fun w => c * w + b
  have hφ_an : AnalyticAt ℂ φ z := (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hf' : AnalyticAt ℂ f (φ z) := hf
  have hcomp_an : AnalyticAt ℂ (fun w => f (φ w)) z := hf'.comp hφ_an
  have hcont : ContinuousAt φ z := hφ_an.continuousAt
  by_cases htop : analyticOrderAt f (c * z + b) = ⊤
  · rw [htop]
    have h0 : f =ᶠ[𝓝 (φ z)] 0 := analyticOrderAt_eq_top.mp htop
    have h0' : (fun w : ℂ => f (φ w)) =ᶠ[𝓝 z] 0 := hcont.eventually h0
    exact analyticOrderAt_eq_top.mpr h0'
  · obtain ⟨g, hg, hg0, hfac⟩ := hf.analyticOrderAt_ne_top.mp htop
    set n := analyticOrderNatAt f (c * z + b)
    have hn_eq : (n : ENat) = analyticOrderAt f (c * z + b) := ENat.natCast_toNat htop
    rw [← hn_eq]
    have hpull : (fun w : ℂ => f (φ w)) =ᶠ[𝓝 z]
        fun w : ℂ => (w - z) ^ n • (c ^ n * g (φ w)) := by
      filter_upwards [hcont.eventually hfac] with w hw
      have hsub : φ w - (c * z + b) = c * (w - z) := by dsimp [φ]; ring
      change f (φ w) = (φ w - (c * z + b)) ^ n • g (φ w) at hw
      rw [hw, smul_eq_mul, smul_eq_mul, hsub, mul_pow]
      ring
    have hg' : AnalyticAt ℂ g (φ z) := hg
    have hg'_an : AnalyticAt ℂ (fun w : ℂ => c ^ n * g (φ w)) z :=
      analyticAt_const.mul (hg'.comp hφ_an)
    have hg'_ne : c ^ n * g (φ z) ≠ 0 := mul_ne_zero (pow_ne_zero n hc) hg0
    exact (hcomp_an.analyticOrderAt_eq_natCast (n := n)).mpr ⟨fun w => c ^ n * g (φ w), hg'_an, hg'_ne, hpull⟩

lemma hadamard_primitive_dirichlet (hGRH : GRHHyp) {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {a : ℝ} (ha : 1 / 2 < a)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Z, 0 < s.re ∧ s.re < 1 ∧ χ.LFunction s = 0) :
    ∑ s ∈ Z, (analyticOrderNatAt χ.LFunction s : ℝ) * (a / (a ^ 2 + s.im ^ 2)) ≤
      (1 / 2) * Real.log ((q : ℝ) / Real.pi) +
      (1 / 2) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re +
      (logDeriv χ.LFunction ((1 / 2 + a : ℝ) : ℂ)).re := by
  classical
  have hχ1 : χ ≠ 1 := by
    intro h; have hq1 : q = 1 := by simpa [h, DirichletCharacter.conductor_one] using hχ.symm
    omega
  have hχ1' : χ⁻¹ ≠ 1 := fun h => hχ1 (by simpa using congrArg Inv.inv h)
  have hχinv : χ⁻¹.IsPrimitive := hχ.inv
  have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Λ₁ (z : ℂ) : ℂ := DirichletCharacter.completedLFunction χ (1 / 2 + z)
  let Λ₂ (z : ℂ) : ℂ := DirichletCharacter.completedLFunction χ⁻¹ (1 / 2 + z)
  let F (z : ℂ) : ℂ := (q : ℂ) ^ z * Λ₁ z * Λ₂ z
  have hΛ₁d : Differentiable ℂ Λ₁ :=
    (DirichletCharacter.differentiable_completedLFunction hχ1).comp (differentiable_id.const_add _)
  have hΛ₂d : Differentiable ℂ Λ₂ :=
    (DirichletCharacter.differentiable_completedLFunction hχ1').comp (differentiable_id.const_add _)
  have hFd : Differentiable ℂ F :=
    (((differentiable_id.const_cpow (.inl hq0)).mul hΛ₁d).mul hΛ₂d)
  have hfe1 : ∀ w : ℂ, Λ₁ w = (q : ℂ) ^ (-w) * DirichletCharacter.rootNumber χ * Λ₂ (-w) := by
    intro w
    have h := hχ.completedLFunction_one_sub (1 / 2 - w)
    have h1 : (1 : ℂ) - (1 / 2 - w) = 1 / 2 + w := by ring
    have h2 : (1 / 2 : ℂ) - w - 1 / 2 = -w := by ring
    have h3 : (1 / 2 : ℂ) + (-w) = 1 / 2 - w := by ring
    dsimp [Λ₁, Λ₂]
    rw [← h1, h, h2, h3]
  have hfe2 : ∀ w : ℂ, Λ₂ w = (q : ℂ) ^ (-w) * DirichletCharacter.rootNumber χ⁻¹ * Λ₁ (-w) := by
    intro w
    have h := hχinv.completedLFunction_one_sub (1 / 2 - w)
    have h1 : (1 : ℂ) - (1 / 2 - w) = 1 / 2 + w := by ring
    have h2 : (1 / 2 : ℂ) - w - 1 / 2 = -w := by ring
    have h3 : (1 / 2 : ℂ) + (-w) = 1 / 2 - w := by ring
    dsimp [Λ₁, Λ₂]
    rw [inv_inv] at h
    rw [← h1, h, h2, h3]
  have hΛ₁_2 : Λ₁ 2 ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by norm_num)
  have hΛ₂_2 : Λ₂ 2 ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inl hχ1') (by norm_num)
  have hroot_mul : DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹ = 1 := by
    have h1 := hfe1 2
    have h2 := hfe2 (-2)
    rw [neg_neg] at h2
    rw [h2] at h1
    have hqpow : (q : ℂ) ^ (-2 : ℂ) * (q : ℂ) ^ (2 : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hq0]; simp
    have h3 : (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹) * Λ₁ 2 = 1 * Λ₁ 2 := by
      calc (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹) * Λ₁ 2
          = ((q : ℂ) ^ (-2 : ℂ) * (q : ℂ) ^ (2 : ℂ)) *
              (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹) * Λ₁ 2 := by
                rw [hqpow, one_mul]
        _ = (q : ℂ) ^ (-2 : ℂ) * DirichletCharacter.rootNumber χ *
              ((q : ℂ) ^ (-(-2 : ℂ)) * DirichletCharacter.rootNumber χ⁻¹ * Λ₁ 2) := by
                rw [neg_neg]; ring
        _ = Λ₁ 2 := h1.symm
        _ = 1 * Λ₁ 2 := (one_mul _).symm
    exact mul_right_cancel₀ hΛ₁_2 h3
  have hFeven : ∀ w : ℂ, F (-w) = F w := by
    intro w
    dsimp [F]
    rw [hfe1 (-w), hfe2 (-w), neg_neg]
    have hqmul : (q : ℂ) ^ (-w) * (q : ℂ) ^ w * (q : ℂ) ^ w = (q : ℂ) ^ w := by
      rw [← Complex.cpow_add _ _ hq0, neg_add_cancel, Complex.cpow_zero, one_mul]
    calc (q : ℂ) ^ (-w) * ((q : ℂ) ^ w * DirichletCharacter.rootNumber χ * Λ₂ w) *
            ((q : ℂ) ^ w * DirichletCharacter.rootNumber χ⁻¹ * Λ₁ w)
        = ((q : ℂ) ^ (-w) * (q : ℂ) ^ w * (q : ℂ) ^ w) *
            (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹) * Λ₁ w * Λ₂ w := by ring
      _ = (q : ℂ) ^ w * Λ₁ w * Λ₂ w := by rw [hqmul, hroot_mul, mul_one]
  have hFne : ∃ z₀ : ℂ, F z₀ ≠ 0 :=
    ⟨2, mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hq0)) hΛ₁_2) hΛ₂_2⟩
  have haxis_char : ∀ {ψ : DirichletCharacter ℂ q}, ψ.IsPrimitive → ψ ≠ 1 →
      ∀ w : ℂ, DirichletCharacter.completedLFunction ψ (1 / 2 + w) = 0 → w.re = 0 := by
    intro ψ hψ hψ1 w hw
    have hlt1 : (1 / 2 + w).re < 1 := by
      by_contra h
      exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re ψ (.inl hψ1) (not_lt.mp h) hw
    have hgt0 : 0 < (1 / 2 + w).re := by
      by_contra h
      exact Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero
        hψ hψ1 (not_lt.mp h) hw
    have hγne : ψ.gammaFactor (1 / 2 + w) ≠ 0 := by
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos hgt0
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by
          have h1 : (1 / 2 + w + 1).re = (1 / 2 + w).re + 1 := by simp
          linarith [hgt0, h1])
    have hs0 : (1 / 2 : ℂ) + w ≠ 0 := fun h => by rw [h] at hgt0; simp at hgt0
    have hL0 : ψ.LFunction (1 / 2 + w) = 0 := by
      rw [ψ.LFunction_eq_completed_div_gammaFactor _ (.inl hs0), hw, zero_div]
    have hre := zero_re_eq_half hGRH ψ hψ hgt0 hlt1 hL0
    have hre' : (1 / 2 + w).re = 1 / 2 + w.re := by simp
    linarith only [hre, hre']
  have hFaxis : ∀ w : ℂ, F w = 0 → w.re = 0 := by
    intro w hw
    dsimp [F] at hw
    have hqne : (q : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq0)
    rcases mul_eq_zero.mp hw with h12 | h2
    · rcases mul_eq_zero.mp h12 with hq0' | h1
      · exact absurd hq0' hqne
      · exact haxis_char hχ hχ1 w h1
    · exact haxis_char hχinv hχ1' w h2
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_completedLFunction_right_half_le χ hχ1
  obtain ⟨C₂, hC₂0, hC₂⟩ := norm_completedLFunction_right_half_le χ⁻¹ hχ1'
  let LF (R : ℝ) : ℝ := (C₁ + C₂) + (4 + Real.log (q : ℝ)) * R * Real.log (R + 3)
  have hFbound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R → ‖F w‖ ≤ Real.exp (LF R) := by
    intro R hR w hw
    have hlog3 : 1 ≤ Real.log (R + 3) := by
      have h1 : Real.exp 1 ≤ R + 3 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (R + 3) := Real.log_le_log (Real.exp_pos 1) h1
    have hpos_half : ∀ v : ℂ, 0 ≤ v.re → ‖v‖ ≤ R → ‖F v‖ ≤ Real.exp (LF R) := by
      intro v hvre hvR
      dsimp [F, Λ₁, Λ₂]
      rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hq0R]
      have hq_le : (q : ℝ) ^ v.re ≤ Real.exp (Real.log (q : ℝ) * R * Real.log (R + 3)) := by
        rw [Real.rpow_def_of_pos hq0R]
        apply Real.exp_le_exp.mpr
        have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
        have hv_le : v.re ≤ R := (Complex.re_le_norm v).trans hvR
        calc Real.log (q : ℝ) * v.re ≤ Real.log (q : ℝ) * R := mul_le_mul_of_nonneg_left hv_le hqlog
          _ ≤ Real.log (q : ℝ) * R * Real.log (R + 3) := le_mul_of_one_le_right (by positivity) hlog3
      have h1 := hC₁ R hR v hvre hvR
      have h2 := hC₂ R hR v hvre hvR
      calc (q : ℝ) ^ v.re * ‖DirichletCharacter.completedLFunction χ (1 / 2 + v)‖ *
              ‖DirichletCharacter.completedLFunction χ⁻¹ (1 / 2 + v)‖
          ≤ Real.exp (Real.log (q : ℝ) * R * Real.log (R + 3)) *
              Real.exp (C₁ + 2 * R * Real.log (R + 3)) *
              Real.exp (C₂ + 2 * R * Real.log (R + 3)) := by gcongr
        _ = Real.exp (LF R) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [LF]; ring
    rcases le_total 0 w.re with hge | hle
    · exact hpos_half w hge hw
    · rw [← hFeven w]
      exact hpos_half (-w) (by simp; linarith) (by simpa using hw)
  have hFsmall : Tendsto (fun R : ℝ => LF R / R ^ 2) atTop (𝓝 0) :=
    tendsto_log_div_sq (C₁ + C₂) (4 + Real.log (q : ℝ)) 3
  let S₁ : Finset ℂ := Z.image (fun s => s - 1 / 2)
  let S₂ : Finset ℂ := Z.image (fun s => 1 / 2 - s)
  let S : Finset ℂ := S₁ ∪ S₂
  have hS : ∀ ρ ∈ S, F ρ = 0 := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h1 | h2
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h1
      have hsZ := hZ s hs
      have hs0 : s ≠ 0 := fun h => by rw [h] at hsZ; simp at hsZ
      have hγne : χ.gammaFactor s ≠ 0 := by
        rw [DirichletCharacter.gammaFactor]
        split_ifs
        · exact Complex.Gammaℝ_ne_zero_of_re_pos hsZ.1
        · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hsZ.1])
      have hΛ0 : Λ₁ (s - 1 / 2) = 0 := by
        dsimp [Λ₁]
        rw [show (1 / 2 : ℂ) + (s - 1 / 2) = s by ring]
        have h := χ.LFunction_eq_completed_div_gammaFactor s (.inl hs0)
        rw [hsZ.2.2] at h
        exact (div_eq_zero_iff.mp h.symm).resolve_right hγne
      dsimp [F]; rw [hΛ0, mul_zero, zero_mul]
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2
      have hsZ := hZ s hs
      have hs0 : s ≠ 0 := fun h => by rw [h] at hsZ; simp at hsZ
      have hγne : χ.gammaFactor s ≠ 0 := by
        rw [DirichletCharacter.gammaFactor]
        split_ifs
        · exact Complex.Gammaℝ_ne_zero_of_re_pos hsZ.1
        · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hsZ.1])
      have hΛ₁0 : Λ₁ (s - 1 / 2) = 0 := by
        dsimp [Λ₁]
        rw [show (1 / 2 : ℂ) + (s - 1 / 2) = s by ring]
        have h := χ.LFunction_eq_completed_div_gammaFactor s (.inl hs0)
        rw [hsZ.2.2] at h
        exact (div_eq_zero_iff.mp h.symm).resolve_right hγne
      have hΛ₂0 : Λ₂ (1 / 2 - s) = 0 := by
        rw [hfe2 (1 / 2 - s), show -(1 / 2 - s) = s - 1 / 2 by ring, hΛ₁0, mul_zero]
      dsimp [F]; rw [hΛ₂0, mul_zero]
  have hmain := even_entire_zero_sum_le_logDeriv_any hFd hFne hFeven hFaxis LF hFbound hFsmall S hS
    (z := (a : ℂ)) (by simp; linarith)
  have hord_F : ∀ ρ ∈ S, analyticOrderNatAt F ρ = analyticOrderNatAt Λ₁ ρ + analyticOrderNatAt Λ₂ ρ := by
    intro ρ _
    have hq_an : AnalyticAt ℂ (fun w : ℂ => (q : ℂ) ^ w) ρ :=
      (differentiable_id.const_cpow (.inl hq0)).analyticAt ρ
    have hq_ord : analyticOrderAt (fun w : ℂ => (q : ℂ) ^ w) ρ = 0 :=
      hq_an.analyticOrderAt_eq_zero.mpr (Complex.cpow_ne_zero_iff.mpr (.inl hq0))
    have hΛ₁_an : AnalyticOnNhd ℂ Λ₁ Set.univ := fun w _ => hΛ₁d.analyticAt w
    have hΛ₂_an : AnalyticOnNhd ℂ Λ₂ Set.univ := fun w _ => hΛ₂d.analyticAt w
    have hΛ₁_fin : analyticOrderAt Λ₁ ρ ≠ ⊤ := by
      have h := (hΛ₁_an.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp
        ⟨⟨2, mem_univ _⟩, by rw [(hΛ₁d.analyticAt 2).analyticOrderAt_eq_zero.mpr hΛ₁_2]; simp⟩
      exact h ⟨ρ, mem_univ _⟩
    have hΛ₂_fin : analyticOrderAt Λ₂ ρ ≠ ⊤ := by
      have h := (hΛ₂_an.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp
        ⟨⟨2, mem_univ _⟩, by rw [(hΛ₂d.analyticAt 2).analyticOrderAt_eq_zero.mpr hΛ₂_2]; simp⟩
      exact h ⟨ρ, mem_univ _⟩
    have hm1 := analyticOrderAt_mul (hq_an.mul (hΛ₁d.analyticAt ρ)) (hΛ₂d.analyticAt ρ)
    have hm2 := analyticOrderAt_mul hq_an (hΛ₁d.analyticAt ρ)
    have hFeq : ((fun w : ℂ => (q : ℂ) ^ w) * Λ₁) * Λ₂ = F := by ext w; rfl
    rw [hFeq, hm2, hq_ord, zero_add] at hm1
    have hn1 := ENat.natCast_toNat hΛ₁_fin
    have hn2 := ENat.natCast_toNat hΛ₂_fin
    have hF_fin : analyticOrderAt F ρ ≠ ⊤ := by rw [hm1]; exact WithTop.add_ne_top.mpr ⟨hΛ₁_fin, hΛ₂_fin⟩
    have hcoe : ((analyticOrderNatAt F ρ : ℕ) : ENat) = ((analyticOrderNatAt Λ₁ ρ + analyticOrderNatAt Λ₂ ρ : ℕ) : ENat) := by
      simp only [analyticOrderNatAt, Nat.cast_add, hn1, hn2]
      rw [ENat.natCast_toNat hF_fin, hm1]
    exact Nat.cast_injective hcoe
  have hterm_eq : ∀ ρ ∈ S, ((analyticOrderNatAt F ρ : ℂ) / ((a : ℂ) - ρ)).re =
      (analyticOrderNatAt Λ₁ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) +
      (analyticOrderNatAt Λ₂ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) := by
    intro ρ hρ
    have hax : ρ.re = 0 := hFaxis ρ (hS ρ hρ)
    rw [hord_F ρ hρ, Nat.cast_add]
    simp only [Complex.div_re, Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, add_zero,
      zero_mul, zero_div, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, hax, sub_zero, zero_sub, Complex.normSq_apply]
    ring
  have hsum_split : (∑ ρ ∈ S, ((analyticOrderNatAt F ρ : ℂ) / ((a : ℂ) - ρ)).re) =
      (∑ ρ ∈ S, (analyticOrderNatAt Λ₁ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2))) +
      (∑ ρ ∈ S, (analyticOrderNatAt Λ₂ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm_eq
  have hsub1 : ∑ ρ ∈ S₁, (analyticOrderNatAt Λ₁ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) ≤
      ∑ ρ ∈ S, (analyticOrderNatAt Λ₁ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => by positivity
  have hsub2 : ∑ ρ ∈ S₂, (analyticOrderNatAt Λ₂ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) ≤
      ∑ ρ ∈ S, (analyticOrderNatAt Λ₂ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ => by positivity
  have hord_Λ₁ : ∀ s ∈ Z, analyticOrderNatAt Λ₁ (s - 1 / 2) = analyticOrderNatAt χ.LFunction s := by
    intro s hs
    have hsZ := hZ s hs
    have hs0 : s ≠ 0 := fun h => by rw [h] at hsZ; simp at hsZ
    have hγne : χ.gammaFactor s ≠ 0 := by
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos hsZ.1
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hsZ.1])
    have hγan : AnalyticAt ℂ χ.gammaFactor s := by
      have hd : DifferentiableOn ℂ χ.gammaFactor {w : ℂ | 0 < w.re} := by
        intro w hw
        have hne : χ.gammaFactor w ≠ 0 := by
          rw [DirichletCharacter.gammaFactor]
          split_ifs
          · exact Complex.Gammaℝ_ne_zero_of_re_pos hw
          · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [Set.mem_ofPred.mp hw])
        exact (differentiableAt_gammaFactor_aux χ hne).differentiableWithinAt
      exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsZ.1)
    have hγord : analyticOrderAt χ.gammaFactor s = 0 := hγan.analyticOrderAt_eq_zero.mpr hγne
    have hLan : AnalyticAt ℂ χ.LFunction s := (DirichletCharacter.differentiable_LFunction hχ1).analyticAt s
    have hloc : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 s] fun w => χ.LFunction w * χ.gammaFactor w := by
      filter_upwards [isOpen_ne.mem_nhds hs0, hγan.continuousAt.eventually_ne hγne] with w hw0 hwγ
      exact ((eq_div_iff hwγ).mp (χ.LFunction_eq_completed_div_gammaFactor w (.inl hw0))).symm
    have hord_comp : analyticOrderAt (DirichletCharacter.completedLFunction χ) s = analyticOrderAt χ.LFunction s := by
      rw [analyticOrderAt_congr hloc, show (fun w => χ.LFunction w * χ.gammaFactor w) = χ.LFunction * χ.gammaFactor from rfl,
        analyticOrderAt_mul hLan hγan, hγord, add_zero]
    have hshift : analyticOrderAt Λ₁ (s - 1 / 2) = analyticOrderAt (DirichletCharacter.completedLFunction χ) s := by
      have h1 := analyticOrderAt_comp_affine (f := DirichletCharacter.completedLFunction χ)
        (c := 1) (b := 1 / 2) (z := s - 1 / 2) one_ne_zero
        ((DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt _)
      have heq1 : (fun w : ℂ => DirichletCharacter.completedLFunction χ (1 * w + 1 / 2)) = Λ₁ := by
        ext w; dsimp [Λ₁]; ring_nf
      rw [heq1, show (1 : ℂ) * (s - 1 / 2) + 1 / 2 = s by ring] at h1
      exact h1
    simp only [analyticOrderNatAt, hshift, hord_comp]
  have hord_Λ₂ : ∀ s ∈ Z, analyticOrderNatAt Λ₂ (1 / 2 - s) = analyticOrderNatAt χ.LFunction s := by
    intro s hs
    let c (w : ℂ) : ℂ := (q : ℂ) ^ (-w) * DirichletCharacter.rootNumber χ⁻¹
    have hcan : AnalyticAt ℂ c (1 / 2 - s) :=
      (((differentiable_id.neg).const_cpow (.inl hq0)).mul_const _).analyticAt _
    have hcne : c (1 / 2 - s) ≠ 0 := by
      refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hq0)) ?_
      intro h0
      rw [h0, mul_zero] at hroot_mul
      exact zero_ne_one hroot_mul
    have hcord : analyticOrderAt c (1 / 2 - s) = 0 := hcan.analyticOrderAt_eq_zero.mpr hcne
    have hfe_eq : Λ₂ = c * (fun w => Λ₁ (-w)) := funext hfe2
    have hneg_an : AnalyticAt ℂ (fun w => Λ₁ (-w)) (1 / 2 - s) :=
      (hΛ₁d.analyticAt _).comp (differentiable_neg.analyticAt _)
    have hneg_ord : analyticOrderAt (fun w => Λ₁ (-w)) (1 / 2 - s) = analyticOrderAt Λ₁ (s - 1 / 2) := by
      have h1 := analyticOrderAt_comp_affine (f := Λ₁) (c := -1) (b := 0) (z := 1 / 2 - s)
        (by norm_num) (hΛ₁d.analyticAt _)
      have heq1 : (fun w : ℂ => Λ₁ ((-1 : ℂ) * w + 0)) = fun w => Λ₁ (-w) := by ext w; ring_nf
      rw [heq1, show (-1 : ℂ) * (1 / 2 - s) + 0 = s - 1 / 2 by ring] at h1
      exact h1
    have hord_eq : analyticOrderAt Λ₂ (1 / 2 - s) = analyticOrderAt Λ₁ (s - 1 / 2) := by
      rw [hfe_eq, analyticOrderAt_mul hcan hneg_an, hcord, zero_add, hneg_ord]
    simp only [analyticOrderNatAt, hord_eq]
    exact hord_Λ₁ s hs
  have hS1_eq : ∑ ρ ∈ S₁, (analyticOrderNatAt Λ₁ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) =
      ∑ s ∈ Z, (analyticOrderNatAt χ.LFunction s : ℝ) * (a / (a ^ 2 + s.im ^ 2)) := by
    rw [Finset.sum_image (fun x _ y _ h => sub_left_injective h)]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hord_Λ₁ s hs]
    have him : (s - 1 / 2).im = s.im := by simp
    rw [him]
  have hS2_eq : ∑ ρ ∈ S₂, (analyticOrderNatAt Λ₂ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) =
      ∑ s ∈ Z, (analyticOrderNatAt χ.LFunction s : ℝ) * (a / (a ^ 2 + s.im ^ 2)) := by
    rw [Finset.sum_image (fun x _ y _ h => sub_right_injective h)]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hord_Λ₂ s hs]
    have him : (1 / 2 - s).im = -s.im := by simp
    rw [him, neg_sq]
  -- Now evaluate (logDeriv F a).re
  set σ : ℝ := 1 / 2 + a
  have hσ1 : 1 < σ := by dsimp [σ]; linarith
  have hσc : (1 / 2 : ℂ) + (a : ℂ) = (σ : ℂ) := by dsimp [σ]; push_cast; ring
  have hΛ₁a : Λ₁ (a : ℂ) ≠ 0 := by
    dsimp [Λ₁]; rw [hσc]
    exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; linarith)
  have hΛ₂a : Λ₂ (a : ℂ) ≠ 0 := by
    dsimp [Λ₂]; rw [hσc]
    exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inl hχ1') (by simp; linarith)
  have hqpow_ne : (q : ℂ) ^ (a : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq0)
  have hldF : logDeriv F (a : ℂ) = Complex.log (q : ℂ) +
      logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ) +
      logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (σ : ℂ) := by
    have h1 := logDeriv_fun_mul (f := fun w => (q : ℂ) ^ w * Λ₁ w) (g := Λ₂) (a : ℂ)
      (mul_ne_zero hqpow_ne hΛ₁a) hΛ₂a ((differentiable_id.const_cpow (.inl hq0) |>.mul hΛ₁d) _) (hΛ₂d _)
    have h2 := logDeriv_fun_mul (f := fun w => (q : ℂ) ^ w) (g := Λ₁) (a : ℂ)
      hqpow_ne hΛ₁a ((differentiable_id.const_cpow (.inl hq0)) _) (hΛ₁d _)
    have h3 : logDeriv (fun w : ℂ => (q : ℂ) ^ w) (a : ℂ) = Complex.log (q : ℂ) := by
      have hd : HasDerivAt (fun w : ℂ => (q : ℂ) ^ w) ((q : ℂ) ^ (a : ℂ) * Complex.log (q : ℂ)) (a : ℂ) := by
        simpa using (hasDerivAt_id (a : ℂ)).const_cpow (.inl hq0)
      rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ hqpow_ne]
    have h4 : logDeriv Λ₁ (a : ℂ) = logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ) := by
      have hc := logDeriv_fun_comp (f := DirichletCharacter.completedLFunction χ)
        (g := fun w : ℂ => (1 / 2 : ℂ) + w) (x := (a : ℂ))
        ((DirichletCharacter.differentiable_completedLFunction hχ1) _) (differentiableAt_id.const_add _)
      have hd1 : deriv (fun w : ℂ => (1 / 2 : ℂ) + w) (a : ℂ) = 1 := ((hasDerivAt_id (a : ℂ)).const_add _).deriv
      change logDeriv (fun x => DirichletCharacter.completedLFunction χ (1 / 2 + x)) (a : ℂ) = _
      rw [hc, hd1, mul_one, hσc]
    have h5 : logDeriv Λ₂ (a : ℂ) = logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (σ : ℂ) := by
      have hc := logDeriv_fun_comp (f := DirichletCharacter.completedLFunction χ⁻¹)
        (g := fun w : ℂ => (1 / 2 : ℂ) + w) (x := (a : ℂ))
        ((DirichletCharacter.differentiable_completedLFunction hχ1') _) (differentiableAt_id.const_add _)
      have hd1 : deriv (fun w : ℂ => (1 / 2 : ℂ) + w) (a : ℂ) = 1 := ((hasDerivAt_id (a : ℂ)).const_add _).deriv
      change logDeriv (fun x => DirichletCharacter.completedLFunction χ⁻¹ (1 / 2 + x)) (a : ℂ) = _
      rw [hc, hd1, mul_one, hσc]
    change logDeriv (fun w => (q : ℂ) ^ w * Λ₁ w * Λ₂ w) (a : ℂ) = _
    rw [h1, h2, h3, h4, h5]
  have hconj : (logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (σ : ℂ)).re =
      (logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ)).re := by
    have h := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.logDeriv_completedLFunction_conj
      χ hχ1 (σ : ℂ)
    rw [Complex.conj_ofReal] at h
    have hre := congrArg Complex.re h
    simpa [Complex.conj_re] using hre.symm
  have hLσ : χ.LFunction (σ : ℂ) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inl hχ1) (by simp; linarith)
  have hγσ : χ.gammaFactor (σ : ℂ) ≠ 0 := by
    rw [DirichletCharacter.gammaFactor]
    split_ifs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hldΛ : logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ) =
      logDeriv χ.LFunction (σ : ℂ) + logDeriv χ.gammaFactor (σ : ℂ) := by
    have hγd := differentiableAt_gammaFactor_aux χ hγσ
    have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hloc : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 (σ : ℂ)] fun w => χ.LFunction w * χ.gammaFactor w := by
      filter_upwards [isOpen_ne.mem_nhds hσ0, hγd.continuousAt.eventually_ne hγσ] with w hw0 hwγ
      exact ((eq_div_iff hwγ).mp (χ.LFunction_eq_completed_div_gammaFactor w (.inl hw0))).symm
    rw [(logDeriv_congr_nhds hloc).eq_of_nhds,
      logDeriv_fun_mul (σ : ℂ) hLσ hγσ ((DirichletCharacter.differentiable_LFunction hχ1) _) hγd]
  have hldγ := GoldbachR581.logDeriv_gammaFactor_eq_digamma hγσ
  have hdig_arg : (((σ : ℂ) + if χ.Even then (0 : ℂ) else 1) / 2) =
      (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ) := by
    split_ifs <;> simp [σ]
  have hldF_re : (logDeriv F (a : ℂ)).re =
      Real.log ((q : ℝ) / Real.pi) +
      (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re +
      2 * (logDeriv χ.LFunction (σ : ℂ)).re := by
    rw [hldF, Complex.add_re, Complex.add_re, hconj, hldΛ, Complex.add_re, hldγ, hdig_arg]
    rw [← Complex.ofReal_natCast, Complex.log_ofReal_re,
      show ((Real.pi : ℂ)) = ((Real.pi : ℝ) : ℂ) from rfl,
      Real.log_div hq0R.ne' Real.pi_pos.ne']
    have hpi_re : (Complex.log (Real.pi : ℂ)).re = Real.log Real.pi := by
      simpa using Complex.log_ofReal_re Real.pi
    have h2re : ((-Complex.log (Real.pi : ℂ) +
        Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)) / 2).re =
        (-Real.log Real.pi +
          (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re) / 2 := by
      simp [hpi_re]
    rw [h2re]
    ring
  linarith only [hmain, hsum_split, hsub1, hsub2, hS1_eq, hS2_eq, hldF_re]

private def xiEntire (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

private lemma xiEntire_eq_mul {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiEntire s = s * (s - 1) * completedRiemannZeta s := by
  dsimp [xiEntire]
  rw [completedRiemannZeta_eq]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]
  ring

private lemma differentiable_xiEntire : Differentiable ℂ xiEntire :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

private lemma norm_xiEntire_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R →
      ‖xiEntire (1 / 2 + w)‖ ≤ Real.exp (C + 4 * R * Real.log (R + 3)) := by
  have hFeven : ∀ w : ℂ, xiEntire (1 / 2 + (-w)) = xiEntire (1 / 2 + w) := by
    intro w; dsimp [xiEntire]
    have h1 : (1 / 2 : ℂ) + -w = 1 - (1 / 2 + w) := by ring
    rw [h1, completedRiemannZeta₀_one_sub]; ring
  obtain ⟨Cs, hCs⟩ := Conjectures.Goldbach.GmDirichletZeroCountAux.GammaRatioAllT.norm_completedLFunction_strip_bounded
    (1 : DirichletCharacter ℂ 1) (show (1 / 2 : ℝ) ≤ 2 by norm_num)
  have hFd : Differentiable ℂ (fun z : ℂ => xiEntire (1 / 2 + z)) :=
    differentiable_xiEntire.comp (differentiable_id.const_add _)
  obtain ⟨Cc, hCc⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn hFd.continuous.continuousOn
  let M : ℝ := max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) + 1
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hMpos : 0 < M := by linarith
  refine ⟨Real.log M, Real.log_nonneg hM1, fun R hR w hw => ?_⟩
  have hpoly_le : ∀ v : ℂ, ‖v‖ ≤ R → ‖((1 / 2 : ℂ) + v) * (((1 / 2 : ℂ) + v) - 1)‖ ≤
      Real.exp (2 * R * Real.log (R + 3)) := by
    intro v hv
    have h1 : ‖(1 / 2 : ℂ) + v‖ ≤ R + 3 := by
      calc ‖(1 / 2 : ℂ) + v‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖v‖ := norm_add_le _ _
        _ ≤ 1 / 2 + R := by norm_num; linarith
        _ ≤ R + 3 := by linarith
    have h2 : ‖((1 / 2 : ℂ) + v) - 1‖ ≤ R + 3 := by
      calc ‖((1 / 2 : ℂ) + v) - 1‖ = ‖v - (1 / 2 : ℂ)‖ := by congr 1; ring
        _ ≤ ‖v‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
        _ ≤ R + 1 / 2 := by norm_num; linarith
        _ ≤ R + 3 := by linarith
    rw [norm_mul]
    calc ‖(1 / 2 : ℂ) + v‖ * ‖((1 / 2 : ℂ) + v) - 1‖
        ≤ (R + 3) * (R + 3) := mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
      _ = Real.exp (2 * Real.log (R + 3)) := by
          rw [show (2 : ℝ) * Real.log (R + 3) = Real.log (R + 3) + Real.log (R + 3) by ring,
            Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp (2 * R * Real.log (R + 3)) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ R + 3 by linarith)])
  have hpos_half : ∀ v : ℂ, 0 ≤ v.re → ‖v‖ ≤ R →
      ‖xiEntire (1 / 2 + v)‖ ≤ Real.exp (Real.log M + 4 * R * Real.log (R + 3)) := by
    intro v hvre hvR
    by_cases hre2 : v.re ≤ 3 / 2
    · by_cases him1 : |v.im| ≤ 1
      · have hball : v ∈ closedBall (0 : ℂ) 3 := by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖v‖ ^ 2 ≤ 3 ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            have h1 : v.re * v.re ≤ (3 / 2) ^ 2 := by nlinarith
            have h2 : v.im * v.im ≤ 1 := by
              have := sq_le_sq.mpr (show |v.im| ≤ |1| by simpa using him1)
              nlinarith
            nlinarith
          nlinarith [norm_nonneg v]
        have hCcM : Cc ≤ M := by
          have : Cc ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
            le_trans (le_max_right _ _) (le_max_left _ _)
          linarith
        have hexp : M ≤ Real.exp (Real.log M + 4 * R * Real.log (R + 3)) := by
          rw [Real.exp_add, Real.exp_log hMpos]
          exact le_mul_of_one_le_right hMpos.le (Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
        exact (hCc v hball).trans (hCcM.trans hexp)
      · have him1' : 1 ≤ |(1 / 2 + v).im| := by simp; linarith
        have hs0 : (1 / 2 : ℂ) + v ≠ 0 := fun h => by rw [h] at him1'; simp at him1'; linarith
        have hs1 : (1 / 2 : ℂ) + v ≠ 1 := fun h => by rw [h] at him1'; simp at him1'; linarith
        rw [xiEntire_eq_mul hs0 hs1, norm_mul]
        have hcomp_eq : completedRiemannZeta (1 / 2 + v) =
            DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) (1 / 2 + v) := by
          have hΓ : Complex.Gammaℝ (1 / 2 + v) ≠ 0 :=
            Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
          have h1 : (1 : DirichletCharacter ℂ 1).LFunction (1 / 2 + v) = riemannZeta (1 / 2 + v) := by
            rw [DirichletCharacter.LFunction_modOne_eq]
          rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (.inl hs0),
            riemannZeta_def_of_ne_zero hs0] at h1
          have hγ1 : (1 : DirichletCharacter ℂ 1).gammaFactor (1 / 2 + v) = Complex.Gammaℝ (1 / 2 + v) := by
            rw [DirichletCharacter.gammaFactor, ite_eq_left (by simp [DirichletCharacter.Even])]
          rw [hγ1] at h1
          exact (div_left_inj₀ hΓ).mp h1.symm
        rw [hcomp_eq]
        have hCsb := hCs (1 / 2 + v) (by simp; linarith) (by simp; linarith) him1'
        have hCsM : Cs ≤ M := by
          have : Cs ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
            le_trans (le_max_left _ _) (le_max_left _ _)
          linarith
        have hp := hpoly_le v hvR
        calc ‖((1 / 2 : ℂ) + v) * (((1 / 2 : ℂ) + v) - 1)‖ *
                ‖DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) (1 / 2 + v)‖
            ≤ Real.exp (2 * R * Real.log (R + 3)) * M :=
              mul_le_mul hp (hCsb.trans hCsM) (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp (2 * R * Real.log (R + 3)) * (M * Real.exp (2 * R * Real.log (R + 3))) := by
              gcongr; exact le_mul_of_one_le_right hMpos.le
                (Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
          _ = Real.exp (Real.log M + 4 * R * Real.log (R + 3)) := by
              rw [Real.exp_add, Real.exp_log hMpos,
                show 4 * R * Real.log (R + 3) = 2 * R * Real.log (R + 3) + 2 * R * Real.log (R + 3) by ring,
                Real.exp_add]; ring
    · set s : ℂ := 1 / 2 + v
      have hs_re : 2 ≤ s.re := by simp [s]; linarith
      have hs0 : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re; linarith
      have hs1 : s ≠ 1 := fun h => by rw [h] at hs_re; norm_num at hs_re
      rw [xiEntire_eq_mul hs0 hs1]
      have hΛeq : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
        have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
        exact ((eq_div_iff hΓ).mp (riemannZeta_def_of_ne_zero hs0)).symm
      rw [hΛeq, norm_mul (s * (s - 1)), norm_mul (riemannZeta s)]
      have hζb : ‖riemannZeta s‖ ≤ M := by
        have h1 : ‖riemannZeta s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
          have := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.norm_LFunction_le_zeta
            (1 : DirichletCharacter ℂ 1) (by linarith : 1 < s.re)
          rwa [DirichletCharacter.LFunction_modOne_eq] at this
        have h2 : ‖riemannZeta (s.re : ℂ)‖ ≤ ‖riemannZeta (2 : ℂ)‖ := norm_zeta_real_le_two hs_re
        have h3 : ‖riemannZeta (2 : ℂ)‖ ≤ M := by
          have : ‖riemannZeta (2 : ℂ)‖ ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        exact h1.trans (h2.trans h3)
      have hΓb : ‖Complex.Gammaℝ s‖ ≤ Real.exp (2 * R * Real.log (R + 3)) := by
        have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        have hpi_le : Real.pi ^ ((-s / 2).re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hpi1 (by simp; linarith)
        have hs2_n : ‖s / 2‖ ≤ (R + 2) / 2 := by
          rw [norm_div, Complex.norm_ofNat]
          have : ‖s‖ ≤ R + 2 := by
            calc ‖s‖ = ‖(1 / 2 : ℂ) + v‖ := rfl
              _ ≤ ‖(1 / 2 : ℂ)‖ + ‖v‖ := norm_add_le _ _
              _ ≤ 1 / 2 + R := by norm_num; linarith
              _ ≤ R + 2 := by linarith
          linarith
        have h1 := norm_Gamma_le_exp_RlogR (R := (R + 2) / 2) (by linarith) (by simp; linarith) hs2_n
        have hlog_le : Real.log ((R + 2) / 2 + 1) ≤ Real.log (R + 3) :=
          Real.log_le_log (by linarith) (by linarith)
        have hmul : ((R + 2) / 2) * Real.log ((R + 2) / 2 + 1) ≤ 2 * R * Real.log (R + 3) :=
          mul_le_mul (by linarith) hlog_le (Real.log_nonneg (by linarith)) (by linarith)
        exact (mul_le_of_le_one_left (norm_nonneg _) hpi_le).trans (h1.trans (Real.exp_le_exp.mpr hmul))
      have hp := hpoly_le v hvR
      calc ‖s * (s - 1)‖ * (‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖)
          ≤ Real.exp (2 * R * Real.log (R + 3)) * (M * Real.exp (2 * R * Real.log (R + 3))) :=
            mul_le_mul hp (mul_le_mul hζb hΓb (norm_nonneg _) hMpos.le) (by positivity) (Real.exp_pos _).le
        _ = Real.exp (Real.log M + 4 * R * Real.log (R + 3)) := by
            rw [Real.exp_add, Real.exp_log hMpos,
              show 4 * R * Real.log (R + 3) = 2 * R * Real.log (R + 3) + 2 * R * Real.log (R + 3) by ring,
              Real.exp_add]; ring
  rcases le_total 0 w.re with hge | hle
  · exact hpos_half w hge hw
  · rw [← hFeven w]
    exact hpos_half (-w) (by simp; linarith) (by simpa using hw)

lemma hadamard_riemannZeta (hGRH : GRHHyp) {a : ℝ} (ha : 1 / 2 < a)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Z, 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0) :
    ∑ s ∈ Z, (analyticOrderNatAt riemannZeta s : ℝ) * (a / (a ^ 2 + s.im ^ 2)) ≤
      1 / (a - 1 / 2) + 1 / (a + 1 / 2) - (1 / 2) * Real.log Real.pi +
      (1 / 2) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
      (logDeriv riemannZeta ((1 / 2 + a : ℝ) : ℂ)).re := by
  classical
  let F (z : ℂ) : ℂ := xiEntire (1 / 2 + z)
  have hFd : Differentiable ℂ F := differentiable_xiEntire.comp (differentiable_id.const_add _)
  have hFeven : ∀ w : ℂ, F (-w) = F w := by
    intro w; dsimp [F, xiEntire]
    have h1 : (1 / 2 : ℂ) + -w = 1 - (1 / 2 + w) := by ring
    rw [h1, completedRiemannZeta₀_one_sub]; ring
  have hFne : ∃ z₀ : ℂ, F z₀ ≠ 0 := by
    refine ⟨2, ?_⟩
    dsimp [F]
    have hs0 : (1 / 2 : ℂ) + 2 ≠ 0 := by norm_num
    have hs1 : (1 / 2 : ℂ) + 2 ≠ 1 := by norm_num
    rw [xiEntire_eq_mul hs0 hs1]
    have hζ : riemannZeta ((1 / 2 : ℂ) + 2) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    have hΛ : completedRiemannZeta ((1 / 2 : ℂ) + 2) ≠ 0 := by
      intro h0
      rw [riemannZeta_def_of_ne_zero hs0, h0, zero_div] at hζ
      exact hζ rfl
    exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hΛ
  have hFaxis : ∀ w : ℂ, F w = 0 → w.re = 0 := by
    intro w hw
    have hre_lt : (1 / 2 + w).re < 1 := by
      by_contra h
      have hge1 : 1 ≤ (1 / 2 + w).re := not_lt.mp h
      by_cases hs1 : (1 / 2 : ℂ) + w = 1
      · dsimp [F, xiEntire] at hw; rw [hs1] at hw; norm_num at hw
      · have hs0 : (1 / 2 : ℂ) + w ≠ 0 := fun h0 => by rw [h0] at hge1; norm_num at hge1
        dsimp [F] at hw; rw [xiEntire_eq_mul hs0 hs1] at hw
        have hΛ0 : completedRiemannZeta (1 / 2 + w) = 0 :=
          (mul_eq_zero.mp hw).resolve_left (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
        exact riemannZeta_ne_zero_of_one_le_re hge1 (by rw [riemannZeta_def_of_ne_zero hs0, hΛ0, zero_div])
    have hre_gt : 0 < (1 / 2 + w).re := by
      by_contra h
      have hle0 : (1 / 2 + w).re ≤ 0 := not_lt.mp h
      have hge1 : 1 ≤ (1 / 2 + (-w)).re := by simp at hle0 ⊢; linarith
      have hw' : F (-w) = 0 := by rw [hFeven, hw]
      by_cases hs1 : (1 / 2 : ℂ) + -w = 1
      · dsimp [F, xiEntire] at hw'; rw [hs1] at hw'; norm_num at hw'
      · have hs0 : (1 / 2 : ℂ) + -w ≠ 0 := fun h0 => by rw [h0] at hge1; norm_num at hge1
        dsimp [F] at hw'; rw [xiEntire_eq_mul hs0 hs1] at hw'
        have hΛ0 : completedRiemannZeta (1 / 2 + -w) = 0 :=
          (mul_eq_zero.mp hw').resolve_left (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
        exact riemannZeta_ne_zero_of_one_le_re hge1 (by rw [riemannZeta_def_of_ne_zero hs0, hΛ0, zero_div])
    have hs0 : (1 / 2 : ℂ) + w ≠ 0 := fun h => by rw [h] at hre_gt; simp at hre_gt
    have hs1 : (1 / 2 : ℂ) + w ≠ 1 := fun h => by rw [h] at hre_lt; simp at hre_lt
    dsimp [F] at hw; rw [xiEntire_eq_mul hs0 hs1] at hw
    have hΛ0 : completedRiemannZeta (1 / 2 + w) = 0 :=
      (mul_eq_zero.mp hw).resolve_left (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
    have hL0 : (1 : DirichletCharacter ℂ 1).LFunction (1 / 2 + w) = 0 := by
      rw [DirichletCharacter.LFunction_modOne_eq, riemannZeta_def_of_ne_zero hs0, hΛ0, zero_div]
    have hre := zero_re_eq_half hGRH (1 : DirichletCharacter ℂ 1)
      DirichletCharacter.isPrimitive_one_level_one hre_gt hre_lt hL0
    have hre' : (1 / 2 + w).re = 1 / 2 + w.re := by simp
    linarith only [hre, hre']
  obtain ⟨C, _, hC⟩ := norm_xiEntire_bound
  let LF (R : ℝ) : ℝ := C + 4 * R * Real.log (R + 3)
  have hFsmall : Tendsto (fun R : ℝ => LF R / R ^ 2) atTop (𝓝 0) := tendsto_log_div_sq C 4 3
  let S : Finset ℂ := Z.image (fun s => s - 1 / 2)
  have hS : ∀ ρ ∈ S, F ρ = 0 := by
    intro ρ hρ
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hρ
    have hsZ := hZ s hs
    have hs0 : s ≠ 0 := fun h => by rw [h] at hsZ; simp at hsZ
    have hs1 : s ≠ 1 := fun h => by rw [h] at hsZ; simp at hsZ
    dsimp [F]
    rw [show (1 / 2 : ℂ) + (s - 1 / 2) = s by ring, xiEntire_eq_mul hs0 hs1]
    have hΛ0 : completedRiemannZeta s = 0 := by
      have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsZ.1
      have h := riemannZeta_def_of_ne_zero hs0
      rw [hsZ.2.2] at h
      exact (div_eq_zero_iff.mp h.symm).resolve_right hΓ
    rw [hΛ0, mul_zero]
  have hmain := even_entire_zero_sum_le_logDeriv_any hFd hFne hFeven hFaxis LF hC hFsmall S hS
    (z := (a : ℂ)) (by simp; linarith)
  have hord_F : ∀ s ∈ Z, analyticOrderNatAt F (s - 1 / 2) = analyticOrderNatAt riemannZeta s := by
    intro s hs
    have hsZ := hZ s hs
    have hs0 : s ≠ 0 := fun h => by rw [h] at hsZ; simp at hsZ
    have hs1 : s ≠ 1 := fun h => by rw [h] at hsZ; simp at hsZ
    have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsZ.1
    have hΓan : AnalyticAt ℂ Complex.Gammaℝ s := by
      have hd : DifferentiableOn ℂ Complex.Gammaℝ {w : ℂ | 0 < w.re} := fun w hw => by
        have hne := Complex.Gammaℝ_ne_zero_of_re_pos hw
        have h1 := (differentiable_Gammaℝ_inv w).inv (inv_ne_zero hne)
        change DifferentiableAt ℂ (fun u => ((Complex.Gammaℝ u)⁻¹)⁻¹) w at h1
        simpa only [inv_inv] using h1.differentiableWithinAt
      exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsZ.1)
    have hζd : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} := fun w hw =>
      (differentiableAt_riemannZeta hw).differentiableWithinAt
    have hζan : AnalyticAt ℂ riemannZeta s := hζd.analyticAt (isOpen_ne.mem_nhds hs1)
    let fac : ℂ → ℂ := fun w => w * (w - 1) * Complex.Gammaℝ w
    have hpoly_an : AnalyticAt ℂ (fun w : ℂ => w * (w - 1)) s :=
      (differentiable_id.mul (differentiable_id.sub (differentiable_const (1 : ℂ)))).analyticAt s
    have hfac_an : AnalyticAt ℂ fac s := hpoly_an.mul hΓan
    have hfac_ne : fac s ≠ 0 := mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hΓne
    have hfac_ord : analyticOrderAt fac s = 0 := hfac_an.analyticOrderAt_eq_zero.mpr hfac_ne
    have hloc : xiEntire =ᶠ[𝓝 s] fun w => fac w * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hs0, isOpen_ne.mem_nhds hs1,
        hΓan.continuousAt.eventually_ne hΓne] with w hw0 hw1 hwΓ
      rw [xiEntire_eq_mul hw0 hw1]
      have hΛ : completedRiemannZeta w = riemannZeta w * Complex.Gammaℝ w :=
        ((eq_div_iff hwΓ).mp (riemannZeta_def_of_ne_zero hw0)).symm
      rw [hΛ]; dsimp [fac]; ring
    have hxi_ord : analyticOrderAt xiEntire s = analyticOrderAt riemannZeta s := by
      rw [analyticOrderAt_congr hloc, show (fun w => fac w * riemannZeta w) = fac * riemannZeta from rfl,
        analyticOrderAt_mul hfac_an hζan, hfac_ord, zero_add]
    have hshift : analyticOrderAt F (s - 1 / 2) = analyticOrderAt xiEntire s := by
      have h1 := analyticOrderAt_comp_affine (f := xiEntire) (c := 1) (b := 1 / 2) (z := s - 1 / 2)
        one_ne_zero (differentiable_xiEntire.analyticAt _)
      have heq1 : (fun w : ℂ => xiEntire (1 * w + 1 / 2)) = F := by ext w; dsimp [F]; ring_nf
      rw [heq1, show (1 : ℂ) * (s - 1 / 2) + 1 / 2 = s by ring] at h1
      exact h1
    simp only [analyticOrderNatAt, hshift, hxi_ord]
  have hsum_eq : ∑ ρ ∈ S, ((analyticOrderNatAt F ρ : ℂ) / ((a : ℂ) - ρ)).re =
      ∑ s ∈ Z, (analyticOrderNatAt riemannZeta s : ℝ) * (a / (a ^ 2 + s.im ^ 2)) := by
    rw [Finset.sum_image (fun x _ y _ h => sub_left_injective h)]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hax : (s - 1 / 2).re = 0 := hFaxis (s - 1 / 2) (hS _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
    rw [hord_F s hs]
    simp only [Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hax, sub_zero, zero_sub,
      Complex.normSq_apply]
    have him : ((1 / 2 : ℂ)).im = 0 := by norm_num
    rw [him]
    ring
  set σ : ℝ := 1 / 2 + a
  have hσ1 : 1 < σ := by dsimp [σ]; linarith
  have hσc : (1 / 2 : ℂ) + (a : ℂ) = (σ : ℂ) := by dsimp [σ]; push_cast; ring
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hσ1c : (σ : ℂ) ≠ 1 := by
    intro h
    have h1 : σ = 1 := by exact_mod_cast h
    linarith
  have hΓσ : Complex.Gammaℝ (σ : ℂ) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hζσ : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hldF : logDeriv F (a : ℂ) = 1 / (σ : ℂ) + 1 / ((σ : ℂ) - 1) +
      logDeriv Complex.Gammaℝ (σ : ℂ) + logDeriv riemannZeta (σ : ℂ) := by
    have hcomp : logDeriv F (a : ℂ) = logDeriv xiEntire (σ : ℂ) := by
      have hc := logDeriv_fun_comp (f := xiEntire) (g := fun w : ℂ => (1 / 2 : ℂ) + w) (x := (a : ℂ))
        (differentiable_xiEntire _) (differentiableAt_id.const_add _)
      have hd1 : deriv (fun w : ℂ => (1 / 2 : ℂ) + w) (a : ℂ) = 1 := ((hasDerivAt_id (a : ℂ)).const_add _).deriv
      change logDeriv (fun x => xiEntire (1 / 2 + x)) (a : ℂ) = _
      rw [hc, hd1, mul_one, hσc]
    have hΓd : DifferentiableAt ℂ Complex.Gammaℝ (σ : ℂ) := by
      have h1 := (differentiable_Gammaℝ_inv (σ : ℂ)).inv (inv_ne_zero hΓσ)
      change DifferentiableAt ℂ (fun u => ((Complex.Gammaℝ u)⁻¹)⁻¹) (σ : ℂ) at h1
      simpa only [inv_inv] using h1
    have hζd : DifferentiableAt ℂ riemannZeta (σ : ℂ) := differentiableAt_riemannZeta hσ1c
    have hloc : xiEntire =ᶠ[𝓝 (σ : ℂ)] fun w => w * (w - 1) * Complex.Gammaℝ w * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hσ0, isOpen_ne.mem_nhds hσ1c,
        hΓd.continuousAt.eventually_ne hΓσ] with w hw0 hw1 hwΓ
      rw [xiEntire_eq_mul hw0 hw1]
      have hΛ : completedRiemannZeta w = riemannZeta w * Complex.Gammaℝ w :=
        ((eq_div_iff hwΓ).mp (riemannZeta_def_of_ne_zero hw0)).symm
      rw [hΛ]; ring
    rw [hcomp, (logDeriv_congr_nhds hloc).eq_of_nhds]
    have h1 := logDeriv_fun_mul (f := fun w => w * (w - 1) * Complex.Gammaℝ w) (g := riemannZeta) (σ : ℂ)
      (mul_ne_zero (mul_ne_zero hσ0 (sub_ne_zero.mpr hσ1c)) hΓσ) hζσ
      (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hΓd)) hζd
    have h2 := logDeriv_fun_mul (f := fun w => w * (w - 1)) (g := Complex.Gammaℝ) (σ : ℂ)
      (mul_ne_zero hσ0 (sub_ne_zero.mpr hσ1c)) hΓσ
      (differentiableAt_id.mul (differentiableAt_id.sub_const 1)) hΓd
    have h3 := logDeriv_fun_mul (f := fun w : ℂ => w) (g := fun w : ℂ => w - 1) (σ : ℂ)
      hσ0 (sub_ne_zero.mpr hσ1c) differentiableAt_id (differentiableAt_id.sub_const 1)
    rw [h1, h2, h3]
    simp [logDeriv_apply]
  have hldΓ : logDeriv Complex.Gammaℝ (σ : ℂ) = (-Complex.log (Real.pi : ℂ) + Complex.digamma ((σ : ℂ) / 2)) / 2 := by
    have hγ1 : (1 : DirichletCharacter ℂ 1).gammaFactor = Complex.Gammaℝ := by
      ext w; rw [DirichletCharacter.gammaFactor, ite_eq_left (by simp [DirichletCharacter.Even])]
    have h := GoldbachR581.logDeriv_gammaFactor_eq_digamma (χ := (1 : DirichletCharacter ℂ 1))
      (z := (σ : ℂ)) (by rw [hγ1]; exact hΓσ)
    simpa [hγ1, DirichletCharacter.Even] using h
  have hldF_re : (logDeriv F (a : ℂ)).re =
      1 / (a - 1 / 2) + 1 / (a + 1 / 2) - (1 / 2) * Real.log Real.pi +
      (1 / 2) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
      (logDeriv riemannZeta (σ : ℂ)).re := by
    rw [hldF, hldΓ]
    have hpi_re : (Complex.log (Real.pi : ℂ)).re = Real.log Real.pi := by
      simpa using Complex.log_ofReal_re Real.pi
    have h1r : (1 / (σ : ℂ)).re = 1 / (a + 1 / 2) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]; dsimp [σ]; ring
    have h2r : (1 / ((σ : ℂ) - 1)).re = 1 / (a - 1 / 2) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
      dsimp [σ]; ring_nf
    have h3r : ((-Complex.log (Real.pi : ℂ) + Complex.digamma ((σ : ℂ) / 2)) / 2).re =
        -(1 / 2) * Real.log Real.pi + (1 / 2) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re := by
      have harg : (σ : ℂ) / 2 = (((1 / 2 + a) / 2 : ℝ) : ℂ) := by dsimp [σ]; push_cast; ring
      rw [harg]
      simp [hpi_re]; ring
    simp only [Complex.add_re, h1r, h2r, h3r]
    ring
  linarith only [hmain, hsum_eq, hldF_re]

end PrimePowerAP.FourPole
end

namespace PrimePowerAP.CommonBands
open FineGeometry SharedBand

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34144k5 : Cache ((collect FineGeometry.Nine.source 5 34144).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34144k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 34144)) eb34144k5.val (endValue FineGeometry.Nine.source 5 34144)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34144k5 := input (q:=9) (k:=5) (t:=34144) (by decide) FineGeometry.Nine.source eb34144k5 vb34144k5 (by decide +kernel)
private noncomputable abbrev originalhb34144k5 := coarsen b34144k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34144k5 : Cache (originalhb34144k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34144k5 : Cache (originalhb34144k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34144k5 := memo originalhb34144k5 ehb34144k5 vhb34144k5
private noncomputable abbrev originalub34144k5 := coarsen hb34144k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34144k5 : Cache (originalub34144k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34144k5 : Cache (originalub34144k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34144k5 := memo originalub34144k5 eub34144k5 vub34144k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34176k5 : Cache ((collect FineGeometry.Nine.source 5 34176).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34176k5 : Cache (flagWord (8+5) (wordWidth 9 (endValue FineGeometry.Nine.source 5 34176)) eb34176k5.val (endValue FineGeometry.Nine.source 5 34176)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34176k5 := input (q:=9) (k:=5) (t:=34176) (by decide) FineGeometry.Nine.source eb34176k5 vb34176k5 (by decide +kernel)
private noncomputable abbrev originalhb34176k5 := coarsen b34176k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34176k5 : Cache (originalhb34176k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34176k5 : Cache (originalhb34176k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34176k5 := memo originalhb34176k5 ehb34176k5 vhb34176k5
private noncomputable abbrev originalub34176k5 := coarsen hb34176k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34176k5 : Cache (originalub34176k5.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34176k5 : Cache (originalub34176k5.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34176k5 := memo originalub34176k5 eub34176k5 vub34176k5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34208k4 : Cache ((collect FineGeometry.Nine.source 4 34208).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34208k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34208)) eb34208k4.val (endValue FineGeometry.Nine.source 4 34208)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34208k4 := input (q:=9) (k:=4) (t:=34208) (by decide) FineGeometry.Nine.source eb34208k4 vb34208k4 (by decide +kernel)
private noncomputable abbrev originalhb34208k4 := coarsen b34208k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34208k4 : Cache (originalhb34208k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34208k4 : Cache (originalhb34208k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34208k4 := memo originalhb34208k4 ehb34208k4 vhb34208k4
private noncomputable abbrev originalub34208k4 := coarsen hb34208k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34208k4 : Cache (originalub34208k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34208k4 : Cache (originalub34208k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34208k4 := memo originalub34208k4 eub34208k4 vub34208k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34224k4 : Cache ((collect FineGeometry.Nine.source 4 34224).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34224k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34224)) eb34224k4.val (endValue FineGeometry.Nine.source 4 34224)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34224k4 := input (q:=9) (k:=4) (t:=34224) (by decide) FineGeometry.Nine.source eb34224k4 vb34224k4 (by decide +kernel)
private noncomputable abbrev originalhb34224k4 := coarsen b34224k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34224k4 : Cache (originalhb34224k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34224k4 : Cache (originalhb34224k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34224k4 := memo originalhb34224k4 ehb34224k4 vhb34224k4
private noncomputable abbrev originalub34224k4 := coarsen hb34224k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34224k4 : Cache (originalub34224k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34224k4 : Cache (originalub34224k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34224k4 := memo originalub34224k4 eub34224k4 vub34224k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34240k4 : Cache ((collect FineGeometry.Nine.source 4 34240).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34240k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34240)) eb34240k4.val (endValue FineGeometry.Nine.source 4 34240)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34240k4 := input (q:=9) (k:=4) (t:=34240) (by decide) FineGeometry.Nine.source eb34240k4 vb34240k4 (by decide +kernel)
private noncomputable abbrev originalhb34240k4 := coarsen b34240k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34240k4 : Cache (originalhb34240k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34240k4 : Cache (originalhb34240k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34240k4 := memo originalhb34240k4 ehb34240k4 vhb34240k4
private noncomputable abbrev originalub34240k4 := coarsen hb34240k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34240k4 : Cache (originalub34240k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34240k4 : Cache (originalub34240k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34240k4 := memo originalub34240k4 eub34240k4 vub34240k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34256k4 : Cache ((collect FineGeometry.Nine.source 4 34256).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34256k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34256)) eb34256k4.val (endValue FineGeometry.Nine.source 4 34256)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34256k4 := input (q:=9) (k:=4) (t:=34256) (by decide) FineGeometry.Nine.source eb34256k4 vb34256k4 (by decide +kernel)
private noncomputable abbrev originalhb34256k4 := coarsen b34256k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34256k4 : Cache (originalhb34256k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34256k4 : Cache (originalhb34256k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34256k4 := memo originalhb34256k4 ehb34256k4 vhb34256k4
private noncomputable abbrev originalub34256k4 := coarsen hb34256k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34256k4 : Cache (originalub34256k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34256k4 : Cache (originalub34256k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34256k4 := memo originalub34256k4 eub34256k4 vub34256k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34272k4 : Cache ((collect FineGeometry.Nine.source 4 34272).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34272k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34272)) eb34272k4.val (endValue FineGeometry.Nine.source 4 34272)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34272k4 := input (q:=9) (k:=4) (t:=34272) (by decide) FineGeometry.Nine.source eb34272k4 vb34272k4 (by decide +kernel)
private noncomputable abbrev originalhb34272k4 := coarsen b34272k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34272k4 : Cache (originalhb34272k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34272k4 : Cache (originalhb34272k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34272k4 := memo originalhb34272k4 ehb34272k4 vhb34272k4
private noncomputable abbrev originalub34272k4 := coarsen hb34272k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34272k4 : Cache (originalub34272k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34272k4 : Cache (originalub34272k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34272k4 := memo originalub34272k4 eub34272k4 vub34272k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34288k4 : Cache ((collect FineGeometry.Nine.source 4 34288).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34288k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34288)) eb34288k4.val (endValue FineGeometry.Nine.source 4 34288)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34288k4 := input (q:=9) (k:=4) (t:=34288) (by decide) FineGeometry.Nine.source eb34288k4 vb34288k4 (by decide +kernel)
private noncomputable abbrev originalhb34288k4 := coarsen b34288k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34288k4 : Cache (originalhb34288k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34288k4 : Cache (originalhb34288k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34288k4 := memo originalhb34288k4 ehb34288k4 vhb34288k4
private noncomputable abbrev originalub34288k4 := coarsen hb34288k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34288k4 : Cache (originalub34288k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34288k4 : Cache (originalub34288k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34288k4 := memo originalub34288k4 eub34288k4 vub34288k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34304k4 : Cache ((collect FineGeometry.Nine.source 4 34304).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34304k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34304)) eb34304k4.val (endValue FineGeometry.Nine.source 4 34304)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34304k4 := input (q:=9) (k:=4) (t:=34304) (by decide) FineGeometry.Nine.source eb34304k4 vb34304k4 (by decide +kernel)
private noncomputable abbrev originalhb34304k4 := coarsen b34304k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34304k4 : Cache (originalhb34304k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34304k4 : Cache (originalhb34304k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34304k4 := memo originalhb34304k4 ehb34304k4 vhb34304k4
private noncomputable abbrev originalub34304k4 := coarsen hb34304k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34304k4 : Cache (originalub34304k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34304k4 : Cache (originalub34304k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34304k4 := memo originalub34304k4 eub34304k4 vub34304k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34320k4 : Cache ((collect FineGeometry.Nine.source 4 34320).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34320k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34320)) eb34320k4.val (endValue FineGeometry.Nine.source 4 34320)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34320k4 := input (q:=9) (k:=4) (t:=34320) (by decide) FineGeometry.Nine.source eb34320k4 vb34320k4 (by decide +kernel)
private noncomputable abbrev originalhb34320k4 := coarsen b34320k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34320k4 : Cache (originalhb34320k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34320k4 : Cache (originalhb34320k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34320k4 := memo originalhb34320k4 ehb34320k4 vhb34320k4
private noncomputable abbrev originalub34320k4 := coarsen hb34320k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34320k4 : Cache (originalub34320k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34320k4 : Cache (originalub34320k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34320k4 := memo originalub34320k4 eub34320k4 vub34320k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34336k4 : Cache ((collect FineGeometry.Nine.source 4 34336).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34336k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34336)) eb34336k4.val (endValue FineGeometry.Nine.source 4 34336)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34336k4 := input (q:=9) (k:=4) (t:=34336) (by decide) FineGeometry.Nine.source eb34336k4 vb34336k4 (by decide +kernel)
private noncomputable abbrev originalhb34336k4 := coarsen b34336k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34336k4 : Cache (originalhb34336k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34336k4 : Cache (originalhb34336k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34336k4 := memo originalhb34336k4 ehb34336k4 vhb34336k4
private noncomputable abbrev originalub34336k4 := coarsen hb34336k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34336k4 : Cache (originalub34336k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34336k4 : Cache (originalub34336k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34336k4 := memo originalub34336k4 eub34336k4 vub34336k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34352k4 : Cache ((collect FineGeometry.Nine.source 4 34352).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34352k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34352)) eb34352k4.val (endValue FineGeometry.Nine.source 4 34352)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34352k4 := input (q:=9) (k:=4) (t:=34352) (by decide) FineGeometry.Nine.source eb34352k4 vb34352k4 (by decide +kernel)
private noncomputable abbrev originalhb34352k4 := coarsen b34352k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34352k4 : Cache (originalhb34352k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34352k4 : Cache (originalhb34352k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34352k4 := memo originalhb34352k4 ehb34352k4 vhb34352k4
private noncomputable abbrev originalub34352k4 := coarsen hb34352k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34352k4 : Cache (originalub34352k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34352k4 : Cache (originalub34352k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34352k4 := memo originalub34352k4 eub34352k4 vub34352k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34368k4 : Cache ((collect FineGeometry.Nine.source 4 34368).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34368k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34368)) eb34368k4.val (endValue FineGeometry.Nine.source 4 34368)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34368k4 := input (q:=9) (k:=4) (t:=34368) (by decide) FineGeometry.Nine.source eb34368k4 vb34368k4 (by decide +kernel)
private noncomputable abbrev originalhb34368k4 := coarsen b34368k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34368k4 : Cache (originalhb34368k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34368k4 : Cache (originalhb34368k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34368k4 := memo originalhb34368k4 ehb34368k4 vhb34368k4
private noncomputable abbrev originalub34368k4 := coarsen hb34368k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34368k4 : Cache (originalub34368k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34368k4 : Cache (originalub34368k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34368k4 := memo originalub34368k4 eub34368k4 vub34368k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34384k4 : Cache ((collect FineGeometry.Nine.source 4 34384).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34384k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34384)) eb34384k4.val (endValue FineGeometry.Nine.source 4 34384)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34384k4 := input (q:=9) (k:=4) (t:=34384) (by decide) FineGeometry.Nine.source eb34384k4 vb34384k4 (by decide +kernel)
private noncomputable abbrev originalhb34384k4 := coarsen b34384k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34384k4 : Cache (originalhb34384k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34384k4 : Cache (originalhb34384k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34384k4 := memo originalhb34384k4 ehb34384k4 vhb34384k4
private noncomputable abbrev originalub34384k4 := coarsen hb34384k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34384k4 : Cache (originalub34384k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34384k4 : Cache (originalub34384k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34384k4 := memo originalub34384k4 eub34384k4 vub34384k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34400k4 : Cache ((collect FineGeometry.Nine.source 4 34400).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34400k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34400)) eb34400k4.val (endValue FineGeometry.Nine.source 4 34400)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34400k4 := input (q:=9) (k:=4) (t:=34400) (by decide) FineGeometry.Nine.source eb34400k4 vb34400k4 (by decide +kernel)
private noncomputable abbrev originalhb34400k4 := coarsen b34400k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34400k4 : Cache (originalhb34400k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34400k4 : Cache (originalhb34400k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34400k4 := memo originalhb34400k4 ehb34400k4 vhb34400k4
private noncomputable abbrev originalub34400k4 := coarsen hb34400k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34400k4 : Cache (originalub34400k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34400k4 : Cache (originalub34400k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34400k4 := memo originalub34400k4 eub34400k4 vub34400k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34416k4 : Cache ((collect FineGeometry.Nine.source 4 34416).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34416k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34416)) eb34416k4.val (endValue FineGeometry.Nine.source 4 34416)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34416k4 := input (q:=9) (k:=4) (t:=34416) (by decide) FineGeometry.Nine.source eb34416k4 vb34416k4 (by decide +kernel)
private noncomputable abbrev originalhb34416k4 := coarsen b34416k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34416k4 : Cache (originalhb34416k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34416k4 : Cache (originalhb34416k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34416k4 := memo originalhb34416k4 ehb34416k4 vhb34416k4
private noncomputable abbrev originalub34416k4 := coarsen hb34416k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34416k4 : Cache (originalub34416k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34416k4 : Cache (originalub34416k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34416k4 := memo originalub34416k4 eub34416k4 vub34416k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34432k4 : Cache ((collect FineGeometry.Nine.source 4 34432).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34432k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34432)) eb34432k4.val (endValue FineGeometry.Nine.source 4 34432)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34432k4 := input (q:=9) (k:=4) (t:=34432) (by decide) FineGeometry.Nine.source eb34432k4 vb34432k4 (by decide +kernel)
private noncomputable abbrev originalhb34432k4 := coarsen b34432k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34432k4 : Cache (originalhb34432k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34432k4 : Cache (originalhb34432k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34432k4 := memo originalhb34432k4 ehb34432k4 vhb34432k4
private noncomputable abbrev originalub34432k4 := coarsen hb34432k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34432k4 : Cache (originalub34432k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34432k4 : Cache (originalub34432k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34432k4 := memo originalub34432k4 eub34432k4 vub34432k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34448k4 : Cache ((collect FineGeometry.Nine.source 4 34448).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34448k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34448)) eb34448k4.val (endValue FineGeometry.Nine.source 4 34448)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34448k4 := input (q:=9) (k:=4) (t:=34448) (by decide) FineGeometry.Nine.source eb34448k4 vb34448k4 (by decide +kernel)
private noncomputable abbrev originalhb34448k4 := coarsen b34448k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34448k4 : Cache (originalhb34448k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34448k4 : Cache (originalhb34448k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34448k4 := memo originalhb34448k4 ehb34448k4 vhb34448k4
private noncomputable abbrev originalub34448k4 := coarsen hb34448k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34448k4 : Cache (originalub34448k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34448k4 : Cache (originalub34448k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34448k4 := memo originalub34448k4 eub34448k4 vub34448k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34464k4 : Cache ((collect FineGeometry.Nine.source 4 34464).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34464k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34464)) eb34464k4.val (endValue FineGeometry.Nine.source 4 34464)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34464k4 := input (q:=9) (k:=4) (t:=34464) (by decide) FineGeometry.Nine.source eb34464k4 vb34464k4 (by decide +kernel)
private noncomputable abbrev originalhb34464k4 := coarsen b34464k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34464k4 : Cache (originalhb34464k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34464k4 : Cache (originalhb34464k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34464k4 := memo originalhb34464k4 ehb34464k4 vhb34464k4
private noncomputable abbrev originalub34464k4 := coarsen hb34464k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34464k4 : Cache (originalub34464k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34464k4 : Cache (originalub34464k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34464k4 := memo originalub34464k4 eub34464k4 vub34464k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34480k4 : Cache ((collect FineGeometry.Nine.source 4 34480).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34480k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34480)) eb34480k4.val (endValue FineGeometry.Nine.source 4 34480)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34480k4 := input (q:=9) (k:=4) (t:=34480) (by decide) FineGeometry.Nine.source eb34480k4 vb34480k4 (by decide +kernel)
private noncomputable abbrev originalhb34480k4 := coarsen b34480k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34480k4 : Cache (originalhb34480k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34480k4 : Cache (originalhb34480k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34480k4 := memo originalhb34480k4 ehb34480k4 vhb34480k4
private noncomputable abbrev originalub34480k4 := coarsen hb34480k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34480k4 : Cache (originalub34480k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34480k4 : Cache (originalub34480k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34480k4 := memo originalub34480k4 eub34480k4 vub34480k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34496k4 : Cache ((collect FineGeometry.Nine.source 4 34496).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34496k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34496)) eb34496k4.val (endValue FineGeometry.Nine.source 4 34496)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34496k4 := input (q:=9) (k:=4) (t:=34496) (by decide) FineGeometry.Nine.source eb34496k4 vb34496k4 (by decide +kernel)
private noncomputable abbrev originalhb34496k4 := coarsen b34496k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34496k4 : Cache (originalhb34496k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34496k4 : Cache (originalhb34496k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34496k4 := memo originalhb34496k4 ehb34496k4 vhb34496k4
private noncomputable abbrev originalub34496k4 := coarsen hb34496k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34496k4 : Cache (originalub34496k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34496k4 : Cache (originalub34496k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34496k4 := memo originalub34496k4 eub34496k4 vub34496k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34512k4 : Cache ((collect FineGeometry.Nine.source 4 34512).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34512k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34512)) eb34512k4.val (endValue FineGeometry.Nine.source 4 34512)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34512k4 := input (q:=9) (k:=4) (t:=34512) (by decide) FineGeometry.Nine.source eb34512k4 vb34512k4 (by decide +kernel)
private noncomputable abbrev originalhb34512k4 := coarsen b34512k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34512k4 : Cache (originalhb34512k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34512k4 : Cache (originalhb34512k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34512k4 := memo originalhb34512k4 ehb34512k4 vhb34512k4
private noncomputable abbrev originalub34512k4 := coarsen hb34512k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34512k4 : Cache (originalub34512k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34512k4 : Cache (originalub34512k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34512k4 := memo originalub34512k4 eub34512k4 vub34512k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34528k4 : Cache ((collect FineGeometry.Nine.source 4 34528).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34528k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34528)) eb34528k4.val (endValue FineGeometry.Nine.source 4 34528)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34528k4 := input (q:=9) (k:=4) (t:=34528) (by decide) FineGeometry.Nine.source eb34528k4 vb34528k4 (by decide +kernel)
private noncomputable abbrev originalhb34528k4 := coarsen b34528k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34528k4 : Cache (originalhb34528k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34528k4 : Cache (originalhb34528k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34528k4 := memo originalhb34528k4 ehb34528k4 vhb34528k4
private noncomputable abbrev originalub34528k4 := coarsen hb34528k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34528k4 : Cache (originalub34528k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34528k4 : Cache (originalub34528k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34528k4 := memo originalub34528k4 eub34528k4 vub34528k4
end PrimePowerAP.CommonBands
