import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HomCauchy
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.TangentCont
import Conjectures.Goldbach.DualsmaleUnivalentKoebeAndSmaleBounds.Koebe
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF1
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.TractCore
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

theorem koebe_quarter_general {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hinj : InjOn f (Metric.ball z₀ R)) :
    Metric.ball (f z₀) (R * ‖deriv f z₀‖ / 4) ⊆ f '' Metric.ball z₀ R := by
  have hd_ne : deriv f z₀ ≠ 0 := deriv_ne_zero_of_injOn Metric.isOpen_ball hf hinj z₀ (Metric.mem_ball_self hR)
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  let g : ℂ → ℂ := fun ζ => (f (z₀ + (R : ℂ) * ζ) - f z₀) / ((R : ℂ) * deriv f z₀)
  have hmaps : MapsTo (fun ζ : ℂ => z₀ + (R : ℂ) * ζ) (Metric.ball 0 1) (Metric.ball z₀ R) := fun ζ hζ => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hR)]
    have : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    nlinarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    ((hf.comp ((differentiableOn_const z₀).add ((differentiableOn_const (R : ℂ)).mul differentiableOn_id))
      hmaps).sub (differentiableOn_const _)).div_const _
  have hg_inj : InjOn g (Metric.ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have h1 := div_left_inj' (mul_ne_zero hRc hd_ne) |>.mp heq
    have h2 : f (z₀ + (R : ℂ) * ζ₁) = f (z₀ + (R : ℂ) * ζ₂) := sub_left_inj.mp h1
    have h3 := hinj (hmaps hζ₁) (hmaps hζ₂) h2
    exact mul_left_cancel₀ hRc (add_left_cancel h3)
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : deriv g 0 = 1 := by
    have hf_at : HasDerivAt f (deriv f z₀) (z₀ + (R : ℂ) * 0) := by
      simpa using (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).hasDerivAt
    have hlin : HasDerivAt (fun ζ : ℂ => z₀ + (R : ℂ) * ζ) (R : ℂ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (R : ℂ)).const_add z₀
    have hcomp : HasDerivAt (fun ζ => f (z₀ + (R : ℂ) * ζ)) (deriv f z₀ * (R : ℂ)) 0 := by
      simpa [Function.comp_def] using hf_at.comp (0 : ℂ) hlin
    have h1 := (hcomp.sub_const (f z₀)).div_const ((R : ℂ) * deriv f z₀)
    dsimp only [g]; rw [h1.deriv, mul_comm, div_self (mul_ne_zero hRc hd_ne)]
  intro w hw
  have hscaled : (w - f z₀) / ((R : ℂ) * deriv f z₀) ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hR)]
    have hlt : ‖w - f z₀‖ < R * ‖deriv f z₀‖ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hpos : 0 < R * ‖deriv f z₀‖ := mul_pos hR (norm_pos_iff.mpr hd_ne)
    rw [div_lt_iff₀ hpos]; linarith
  obtain ⟨ζ, hζ_ball, hgζ⟩ := DUKSB.koebe_quarter (hg_diff.analyticOnNhd Metric.isOpen_ball) hg_inj hg0 hg'0 hscaled
  refine ⟨z₀ + (R : ℂ) * ζ, hmaps hζ_ball, ?_⟩
  dsimp [g] at hgζ
  have h1 := (div_left_inj' (mul_ne_zero hRc hd_ne)).mp hgζ
  exact sub_left_inj.mp h1

lemma exists_regular_level_in_Ioo {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    (A : ℂ) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, ∀ c ∈ criticalPoints P, ‖P.eval c - A‖ ≠ r := by
  have hfin : ((fun c : ℂ => ‖P.eval c - A‖) '' criticalPoints P).Finite :=
    ((dualSmaleD_attained d hd P hP.1 0 (by rw [hP.2.2]; exact one_ne_zero)).1).image _
  have hun : ¬ (Set.Ioo a b).Countable := by
    intro hc
    have hcard : Cardinal.mk (Set.Ioo a b) = Cardinal.continuum := Cardinal.mk_Ioo_real hab
    have hle := Cardinal.mk_le_aleph0_iff.mpr hc
    rw [hcard] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  by_contra hall; push_neg at hall
  have hsub : Set.Ioo a b ⊆ (fun c : ℂ => ‖P.eval c - A‖) '' criticalPoints P := fun r hr =>
    let ⟨c, hc, hrc⟩ := hall r hr; ⟨c, hc, hrc⟩
  exact hun (hfin.countable.mono hsub)

lemma IsSubharmonicPhase.const_mul {w : ℂ → ℝ} {z₀ : ℂ} {R α : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hα : 0 < α) :
    IsSubharmonicPhase (fun z => α * w z) z₀ R where
  nonneg z hz := mul_nonneg hα.le (hw.nonneg z hz)
  continuousOn := continuousOn_const.mul hw.continuousOn
  grad_bounded r hr0 hrR := by
    obtain ⟨L, hL0, hL⟩ := hw.grad_bounded r hr0 hrR
    refine ⟨α * L, by positivity, fun z hz hpos => ?_⟩
    have hwpos : 0 < w z := (mul_pos_iff_of_pos_left hα).mp hpos
    have hwd : DifferentiableAt ℝ w z :=
      (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt
        (hw.isOpen_pos.mem_nhds ⟨closedBall_subset_ball hrR hz, hwpos⟩)
    have hpx : partialX (fun u => α * w u) z = α * partialX w z := by
      unfold partialX; rw [fderiv_const_mul hwd]; simp
    have hpy : partialY (fun u => α * w u) z = α * partialY w z := by
      unfold partialY; rw [fderiv_const_mul hwd]; simp
    have hgsq : gradSqReal (fun u => α * w u) z = α ^ 2 * gradSqReal w z := by
      unfold gradSqReal; rw [hpx, hpy]; ring
    rw [hgsq, mul_pow]
    exact mul_le_mul_of_nonneg_left (hL z hz hwpos) (sq_nonneg α)
  contDiffOn_pos := by
    have hpos_eq : {z ∈ Metric.ball z₀ R | 0 < α * w z} = {z ∈ Metric.ball z₀ R | 0 < w z} := by
      ext z; simp [mul_pos_iff_of_pos_left hα]
    rw [hpos_eq]
    exact contDiffOn_const.mul hw.contDiffOn_pos
  laplacian_nonneg_pos z hz hpos := by
    have hwpos : 0 < w z := (mul_pos_iff_of_pos_left hα).mp hpos
    have hopen : IsOpen {u ∈ Metric.ball z₀ R | 0 < w u} := hw.isOpen_pos
    have hpx_ev : partialX (fun u => α * w u) =ᶠ[𝓝 z] fun u => α * partialX w u := by
      filter_upwards [hopen.mem_nhds ⟨hz, hwpos⟩] with u hu
      have hwd : DifferentiableAt ℝ w u :=
        (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hu)
      unfold partialX; rw [fderiv_const_mul hwd]; simp
    have hpy_ev : partialY (fun u => α * w u) =ᶠ[𝓝 z] fun u => α * partialY w u := by
      filter_upwards [hopen.mem_nhds ⟨hz, hwpos⟩] with u hu
      have hwd : DifferentiableAt ℝ w u :=
        (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hu)
      unfold partialY; rw [fderiv_const_mul hwd]; simp
    have hwdx : DifferentiableAt ℝ (partialX w) z := by
      have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ w) z :=
        (hw.contDiffOn_pos.contDiffAt (hopen.mem_nhds ⟨hz, hwpos⟩)).fderiv_right (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z hcd1).differentiableAt (by norm_num)
    have hwdy : DifferentiableAt ℝ (partialY w) z := by
      have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ w) z :=
        (hw.contDiffOn_pos.contDiffAt (hopen.mem_nhds ⟨hz, hwpos⟩)).fderiv_right (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z hcd1).differentiableAt (by norm_num)
    have hlap : laplacianReal (fun u => α * w u) z = α * laplacianReal w z := by
      unfold laplacianReal
      change fderiv ℝ (partialX (fun u => α * w u)) z 1 + fderiv ℝ (partialY (fun u => α * w u)) z Complex.I =
        α * (fderiv ℝ (partialX w) z 1 + fderiv ℝ (partialY w) z Complex.I)
      rw [hpx_ev.fderiv_eq, hpy_ev.fderiv_eq, fderiv_const_mul hwdx, fderiv_const_mul hwdy]
      simp [mul_add]
    rw [hlap]
    exact mul_nonneg hα.le (hw.laplacian_nonneg_pos z hz hwpos)

lemma IsSubharmonicPhase.comp_mul_real {w : ℂ → ℝ} {z₀ : ℂ} {R s : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hs : 0 < s) :
    IsSubharmonicPhase (fun z => w ((s : ℂ) * z)) (z₀ / (s : ℂ)) (R / s) := by
  have hs_cne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hmaps : MapsTo (fun z : ℂ => (s : ℂ) * z) (Metric.ball (z₀ / (s : ℂ)) (R / s)) (Metric.ball z₀ R) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hsub : (s : ℂ) * z - z₀ = (s : ℂ) * (z - z₀ / (s : ℂ)) := by field_simp [hs_cne]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact (lt_div_iff₀' hs).mp hz
  have hmaps_cb : ∀ r, 0 < r → r < R / s →
      MapsTo (fun z : ℂ => (s : ℂ) * z) (Metric.closedBall (z₀ / (s : ℂ)) r) (Metric.closedBall z₀ (s * r)) := fun r _ _ z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have hsub : (s : ℂ) * z - z₀ = (s : ℂ) * (z - z₀ / (s : ℂ)) := by field_simp [hs_cne]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hz hs.le
  have hopen_pos : IsOpen {z ∈ Metric.ball (z₀ / (s : ℂ)) (R / s) | 0 < w ((s : ℂ) * z)} := by
    have h1 : IsOpen (Metric.ball (z₀ / (s : ℂ)) (R / s) ∩ (fun z => w ((s : ℂ) * z)) ⁻¹' Set.Ioi 0) :=
      ((hw.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps).isOpen_inter_preimage
        isOpen_ball isOpen_Ioi)
    convert h1 using 1; ext z; simp
  have hpx_eq : ∀ z, DifferentiableAt ℝ w ((s : ℂ) * z) →
      partialX (fun u => w ((s : ℂ) * u)) z = s * partialX w ((s : ℂ) * z) ∧
      partialY (fun u => w ((s : ℂ) * u)) z = s * partialY w ((s : ℂ) * z) := by
    intro z hwd
    let L : ℂ →L[ℝ] ℂ := s • ContinuousLinearMap.id ℝ ℂ
    have hL : HasFDerivAt (fun u : ℂ => (s : ℂ) * u) L z := by
      have h1 := L.hasFDerivAt (x := z)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp [L, Complex.real_smul]
    have hcomp := hwd.hasFDerivAt.comp z hL
    constructor
    · unfold partialX
      simpa [Function.comp_def, L, map_smul, smul_eq_mul] using congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) hcomp.fderiv
    · unfold partialY
      simpa [Function.comp_def, L, map_smul, smul_eq_mul] using congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) hcomp.fderiv
  refine
    { nonneg := fun z hz => hw.nonneg _ (hmaps hz)
      continuousOn := hw.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps
      grad_bounded := fun r hr0 hrR => by
        obtain ⟨L, hL0, hL⟩ := hw.grad_bounded (s * r) (by positivity) ((lt_div_iff₀' hs).mp hrR)
        refine ⟨s * L, by positivity, fun z hz hpos => ?_⟩
        have hwd : DifferentiableAt ℝ w ((s : ℂ) * z) :=
          (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt
            (hw.isOpen_pos.mem_nhds ⟨hmaps (closedBall_subset_ball hrR hz), hpos⟩)
        obtain ⟨hpx, hpy⟩ := hpx_eq z hwd
        have hgsq : gradSqReal (fun u => w ((s : ℂ) * u)) z = s ^ 2 * gradSqReal w ((s : ℂ) * z) := by
          unfold gradSqReal; rw [hpx, hpy]; ring
        rw [hgsq, mul_pow]
        exact mul_le_mul_of_nonneg_left (hL _ (hmaps_cb r hr0 hrR hz) hpos) (sq_nonneg s)
      contDiffOn_pos := by
        have hmul_cd : ContDiff ℝ 2 (fun z : ℂ => (s : ℂ) * z) :=
          contDiff_const.mul contDiff_id
        exact hw.contDiffOn_pos.comp hmul_cd.contDiffOn (fun z hz => ⟨hmaps hz.1, hz.2⟩)
      laplacian_nonneg_pos := fun z hz hpos => by
        have hpx_ev : partialX (fun u => w ((s : ℂ) * u)) =ᶠ[𝓝 z] fun u => s * partialX w ((s : ℂ) * u) := by
          filter_upwards [hopen_pos.mem_nhds ⟨hz, hpos⟩] with u hu
          have hwd : DifferentiableAt ℝ w ((s : ℂ) * u) :=
            (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt
              (hw.isOpen_pos.mem_nhds ⟨hmaps hu.1, hu.2⟩)
          exact (hpx_eq u hwd).1
        have hpy_ev : partialY (fun u => w ((s : ℂ) * u)) =ᶠ[𝓝 z] fun u => s * partialY w ((s : ℂ) * u) := by
          filter_upwards [hopen_pos.mem_nhds ⟨hz, hpos⟩] with u hu
          have hwd : DifferentiableAt ℝ w ((s : ℂ) * u) :=
            (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt
              (hw.isOpen_pos.mem_nhds ⟨hmaps hu.1, hu.2⟩)
          exact (hpx_eq u hwd).2
        have hwdx : DifferentiableAt ℝ (partialX w) ((s : ℂ) * z) := by
          have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ w) ((s : ℂ) * z) :=
            (hw.contDiffOn_pos.contDiffAt (hw.isOpen_pos.mem_nhds ⟨hmaps hz, hpos⟩)).fderiv_right (by norm_num)
          exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp ((s : ℂ) * z) hcd1).differentiableAt (by norm_num)
        have hwdy : DifferentiableAt ℝ (partialY w) ((s : ℂ) * z) := by
          have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ w) ((s : ℂ) * z) :=
            (hw.contDiffOn_pos.contDiffAt (hw.isOpen_pos.mem_nhds ⟨hmaps hz, hpos⟩)).fderiv_right (by norm_num)
          exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp ((s : ℂ) * z) hcd1).differentiableAt (by norm_num)
        have hmul_c : DifferentiableAt ℝ (fun u : ℂ => (s : ℂ) * u) z :=
          ((s • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := z)).congr_of_eventuallyEq
            (Eventually.of_forall fun u => by simp [Complex.real_smul]) |>.differentiableAt
        have hlap : laplacianReal (fun u => w ((s : ℂ) * u)) z = s ^ 2 * laplacianReal w ((s : ℂ) * z) := by
          unfold laplacianReal
          change fderiv ℝ (partialX (fun u => w ((s : ℂ) * u))) z 1 + fderiv ℝ (partialY (fun u => w ((s : ℂ) * u))) z Complex.I =
            s ^ 2 * (fderiv ℝ (partialX w) ((s : ℂ) * z) 1 + fderiv ℝ (partialY w) ((s : ℂ) * z) Complex.I)
          have hdx_comp : DifferentiableAt ℝ (fun u => partialX w ((s : ℂ) * u)) z := hwdx.comp z hmul_c
          have hdy_comp : DifferentiableAt ℝ (fun u => partialY w ((s : ℂ) * u)) z := hwdy.comp z hmul_c
          rw [hpx_ev.fderiv_eq, hpy_ev.fderiv_eq,
            fderiv_const_mul hdx_comp, fderiv_const_mul hdy_comp]
          simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
          have hx2 : fderiv ℝ (fun u => partialX w ((s : ℂ) * u)) z 1 = s * fderiv ℝ (partialX w) ((s : ℂ) * z) 1 := by
            let L : ℂ →L[ℝ] ℂ := s • ContinuousLinearMap.id ℝ ℂ
            have hL : HasFDerivAt (fun u : ℂ => (s : ℂ) * u) L z :=
              (L.hasFDerivAt (x := z)).congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [L, Complex.real_smul])
            have h1 := hwdx.hasFDerivAt.comp z hL
            simpa [Function.comp_def, L, map_smul, smul_eq_mul] using congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) h1.fderiv
          have hy2 : fderiv ℝ (fun u => partialY w ((s : ℂ) * u)) z Complex.I = s * fderiv ℝ (partialY w) ((s : ℂ) * z) Complex.I := by
            let L : ℂ →L[ℝ] ℂ := s • ContinuousLinearMap.id ℝ ℂ
            have hL : HasFDerivAt (fun u : ℂ => (s : ℂ) * u) L z :=
              (L.hasFDerivAt (x := z)).congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [L, Complex.real_smul])
            have h1 := hwdy.hasFDerivAt.comp z hL
            simpa [Function.comp_def, L, map_smul, smul_eq_mul] using congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) h1.fderiv
          rw [hx2, hy2]; ring
        rw [hlap]
        exact mul_nonneg (sq_nonneg s) (hw.laplacian_nonneg_pos _ (hmaps hz) hpos) }

set_option maxHeartbeats 3200000 in
theorem greenSum_isSubharmonicPhase
    {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {A p₀ : ℂ} {r : ℝ} (hr : 0 < r) (hp₀ : P.eval p₀ ∈ Metric.ball A r)
    (hreg : ∀ c ∈ criticalPoints P, ‖P.eval c - A‖ ≠ r)
    {ξ : ℂ → ℂ}
    (hξ_diff : DifferentiableOn ℂ ξ (connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀))
    (hξ_bij : BijOn ξ (connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀) rightHalfPlane)
    (K : Multiset ℂ) (hK_sub : ∀ c ∈ K, c ∈ connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (hK_disj : ∀ c ∈ K, c ∉ Metric.ball z₀ R) :
    let U := connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀
    let u : ℂ → ℝ := fun z =>
      if z ∈ U then (K.map (fun c => -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).sum else 0
    IsSubharmonicPhase u z₀ R ∧
    (∀ b ∈ frontier U ∩ Metric.ball z₀ R, ∃ (δ₀ : ℝ) (h₂ : ℂ → ℝ), 0 < δ₀ ∧
      Metric.ball b δ₀ ⊆ Metric.ball z₀ R ∧
      ContDiffOn ℝ 2 h₂ (Metric.ball b δ₀) ∧ h₂ b = 0 ∧
      (∀ z ∈ Metric.ball b δ₀, u z = max (h₂ z) 0) ∧
      (‖A‖ = 1 → P.eval b = ((1 - r : ℝ) : ℂ) * A →
        Tendsto (fun z => ((((r : ℂ) * A) / (P.eval z - P.eval b)) - (1 / 2 : ℂ)) / ξ z) (𝓝[U] b) (𝓝 1) →
        gradSqReal h₂ b = (((K.map (fun c => 2 * (ξ c).re)).sum) * (‖P.derivative.eval b‖ / r)) ^ 2)) := by
  intro U u
  have hU_open : IsOpen U := (isOpen_ball.preimage P.continuous).connectedComponentIn
  have hU_noHoles : HasNoHoles U := by
    convert hasNoHoles_polySublevel_component P A r (by rw [hP.1]; omega) (by simpa [mem_ball, dist_eq_norm] using hp₀) using 2
    ext z; simp [mem_ball, dist_eq_norm]

  have hterm_pos : ∀ z ∈ U, ∀ c ∈ K, z ≠ c →
      0 < -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖ := by
    intro z hz c hc hne
    have hcU : c ∈ U := hK_sub c hc
    have hz_re : 0 < (ξ z).re := hξ_bij.mapsTo hz
    have hc_re : 0 < (ξ c).re := hξ_bij.mapsTo hcU
    have hden_ne : ξ z + star (ξ c) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hnum_ne : ξ z - ξ c ≠ 0 := sub_ne_zero.mpr fun h0 => hne (hξ_bij.injOn hz hcU h0)
    have hlt1 : ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
      have hsq : ‖ξ z + star (ξ c)‖ ^ 2 - ‖ξ z - ξ c‖ ^ 2 = 4 * (ξ z).re * (ξ c).re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      nlinarith [norm_nonneg (ξ z + star (ξ c)), norm_nonneg (ξ z - ξ c)]
    exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (div_ne_zero hnum_ne hden_ne)) hlt1)
  have hu_nn : ∀ z ∈ Metric.ball z₀ R, 0 ≤ u z := fun z hz => by
    dsimp [u]; split_ifs with hzU
    · exact Multiset.sum_nonneg fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨c, hc, rfl⟩
        exact (hterm_pos z hzU c hc fun hEq => hK_disj c hc (hEq ▸ hz)).le
    · exact le_rfl

  have hbdry_ext : ∀ b ∈ frontier U ∩ Metric.ball z₀ R, ∃ (δ₀ : ℝ) (h₂ : ℂ → ℝ), 0 < δ₀ ∧
      Metric.ball b δ₀ ⊆ Metric.ball z₀ R ∧
      ContDiffOn ℝ 2 h₂ (Metric.ball b δ₀) ∧ h₂ b = 0 ∧
      (∀ z ∈ Metric.ball b δ₀, u z = max (h₂ z) 0) ∧
      (‖A‖ = 1 → P.eval b = ((1 - r : ℝ) : ℂ) * A →
        Tendsto (fun z => ((((r : ℂ) * A) / (P.eval z - P.eval b)) - (1 / 2 : ℂ)) / ξ z) (𝓝[U] b) (𝓝 1) →
        gradSqReal h₂ b = (((K.map (fun c => 2 * (ξ c).re)).sum) * (‖P.derivative.eval b‖ / r)) ^ 2) := by
    intro b ⟨hb_fr, hb_B⟩
    have hb_notU : b ∉ U := by rw [frontier, hU_open.interior_eq] at hb_fr; exact hb_fr.2
    have hb_norm : ‖P.eval b - A‖ = r := by
      have hle : ‖P.eval b - A‖ ≤ r := by
        have hcl : P.eval b ∈ closure (Metric.ball A r) :=
          closure_mono (Set.image_subset_iff.mpr (connectedComponentIn_subset _ _))
            (image_closure_subset_closure_image P.continuous ⟨b, hb_fr.1, rfl⟩)
        simpa [mem_closedBall, dist_eq_norm] using closure_ball_subset_closedBall hcl
      rcases lt_or_eq_of_le hle with hlt | heq
      · exfalso

        obtain ⟨ρ, hρ, hbr⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage P.continuous) b
          (by simpa [mem_preimage, mem_ball, dist_eq_norm] using hlt)
        obtain ⟨y, hyU, hyb⟩ := Metric.mem_closure_iff.mp hb_fr.1 ρ hρ
        have heq_cc : U = connectedComponentIn (P.eval ⁻¹' Metric.ball A r) y := connectedComponentIn_eq hyU
        exact hb_notU (heq_cc ▸ (convex_ball b ρ).isPreconnected.subset_connectedComponentIn (by rw [mem_ball, dist_comm]; exact hyb) hbr (mem_ball_self hρ))
      · exact heq
    have hP'b_ne : P.derivative.eval b ≠ 0 := fun h0 => hreg b h0 hb_norm

    by_cases hK0 : K = 0
    · obtain ⟨δ₀, hδ₀, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_ball b hb_B
      refine ⟨δ₀, fun _ => 0, hδ₀, hball_sub, contDiffOn_const, rfl, fun z _ => by simp [u, hK0], fun _ _ _ => ?_⟩
      simp [hK0, gradSqReal, partialX, partialY]
    ·
      set v_b : ℂ := P.eval b - A
      have hvb_norm : ‖v_b‖ = r := hb_norm
      have hvb_ne : v_b ≠ 0 := norm_ne_zero_iff.mp (by rw [hvb_norm]; exact hr.ne')
      have hsdP : HasStrictDerivAt (fun z => P.eval z) (P.derivative.eval b) b := P.hasStrictDerivAt b
      let hsfP := hsdP.hasStrictFDerivAt_equiv hP'b_ne
      let eP := hsfP.toOpenPartialHomeomorph (fun z => P.eval z)
      have hb_src : b ∈ eP.source := hsfP.mem_toOpenPartialHomeomorph_source
      have hPb_tgt : P.eval b ∈ eP.target := eP.map_source hb_src

      have hmap_cont : ContinuousAt (fun w : ℂ => A + v_b * Complex.exp (-w)) 0 := by fun_prop
      have hmap_0 : A + v_b * Complex.exp (-(0 : ℂ)) = P.eval b := by simp [v_b]
      have hsymm_cont : ContinuousAt (fun w : ℂ => eP.symm (A + v_b * Complex.exp (-w))) 0 :=
        ContinuousAt.comp (f := fun w : ℂ => A + v_b * Complex.exp (-w)) (g := eP.symm)
          (by rw [hmap_0]; exact eP.continuousOn_symm.continuousAt (eP.open_target.mem_nhds hPb_tgt)) hmap_cont
      have hsymm_0 : eP.symm (A + v_b * Complex.exp (-(0 : ℂ))) = b := by rw [hmap_0]; exact eP.left_inv hb_src
      obtain ⟨r1, hr1, hbr1⟩ := Metric.isOpen_iff.mp eP.open_target (P.eval b) hPb_tgt
      obtain ⟨r2, hr2, hbr2⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter eP.open_source) b ⟨hb_B, hb_src⟩
      obtain ⟨η1, hη1, hη1_sub⟩ := Metric.continuousAt_iff.mp hmap_cont r1 hr1
      obtain ⟨η2, hη2, hη2_sub⟩ := Metric.continuousAt_iff.mp hsymm_cont r2 hr2
      set η : ℝ := min (min (η1 / 2) (η2 / 2)) (1 / 2)
      have hη_pos : 0 < η := lt_min (lt_min (half_pos hη1) (half_pos hη2)) (by norm_num)
      let loc : ℂ → ℂ := fun w => eP.symm (A + v_b * Complex.exp (-w))
      have hloc_maps_tgt : MapsTo (fun w : ℂ => A + v_b * Complex.exp (-w)) (Metric.closedBall 0 η) eP.target := fun w hw =>
        hbr1 (by
          rw [mem_ball, ← hmap_0]; exact hη1_sub (lt_of_le_of_lt (mem_closedBall.mp hw)
            (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hη1))))
      have hloc_maps_B : MapsTo loc (Metric.closedBall 0 η) (Metric.ball z₀ R ∩ eP.source) := fun w hw =>
        hbr2 (by
          rw [mem_ball, ← hsymm_0]; exact hη2_sub (lt_of_le_of_lt (mem_closedBall.mp hw)
            (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hη2))))
      have hloc_P : ∀ w ∈ Metric.closedBall (0 : ℂ) η, P.eval (loc w) = A + v_b * Complex.exp (-w) := fun w hw =>
        eP.right_inv (hloc_maps_tgt hw)
      have hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 η) := by
        intro w hw
        have hw_tgt : A + v_b * Complex.exp (-w) ∈ eP.target := hloc_maps_tgt (ball_subset_closedBall hw)
        have hu_src : loc w ∈ eP.source := eP.map_target hw_tgt
        have hP'u_ne : P.derivative.eval (loc w) ≠ 0 :=
          deriv_ne_zero_of_injOn eP.open_source P.differentiable.differentiableOn eP.injOn (loc w) hu_src |> fun h => by
            rwa [(P.hasDerivAt (loc w)).deriv] at h
        have hsdu : HasStrictDerivAt (fun z => P.eval z) (P.derivative.eval (loc w)) (loc w) := P.hasStrictDerivAt (loc w)
        let hsfu := hsdu.hasStrictFDerivAt_equiv hP'u_ne
        let eu := hsfu.toOpenPartialHomeomorph (fun z => P.eval z)
        have hev : eP.symm =ᶠ[𝓝 (A + v_b * Complex.exp (-w))] eu.symm := by
          have hc := eP.continuousOn_symm.continuousAt (eP.open_target.mem_nhds hw_tgt)
          filter_upwards [eu.open_target.mem_nhds (by rw [← hloc_P w (ball_subset_closedBall hw)]; exact eu.map_source hsfu.mem_toOpenPartialHomeomorph_source),
            eP.open_target.mem_nhds hw_tgt,
            hc.tendsto.eventually (eu.open_source.mem_nhds hsfu.mem_toOpenPartialHomeomorph_source)] with v hv_eu hv_eP hv_src
          exact eu.injOn hv_src (eu.map_target hv_eu) ((eP.right_inv hv_eP).trans (eu.right_inv hv_eu).symm)
        have hsymm_d : DifferentiableAt ℂ eP.symm (A + v_b * Complex.exp (-w)) := by
          have h1 := hsdu.to_localInverse hP'u_ne
          rw [hloc_P w (ball_subset_closedBall hw)] at h1
          exact (h1.hasDerivAt.congr_of_eventuallyEq hev).differentiableAt
        have hmap_d : DifferentiableAt ℂ (fun x : ℂ => A + v_b * Complex.exp (-x)) w :=
          (differentiableAt_const A).add ((differentiableAt_const v_b).mul (differentiableAt_id.neg.cexp))
        exact (hsymm_d.comp w hmap_d).differentiableWithinAt

      have hloc_in_U : ∀ w ∈ Metric.closedBall (0 : ℂ) η, 0 < w.re → loc w ∈ U := by

        have hloc_open : IsOpen (loc '' Metric.ball 0 η) := by
          have hloc_inj : InjOn loc (Metric.ball 0 η) := fun w₁ hw₁ w₂ hw₂ heq => by
            have h1 := congrArg P.eval heq
            rw [hloc_P w₁ (ball_subset_closedBall hw₁), hloc_P w₂ (ball_subset_closedBall hw₂)] at h1
            have h2 : Complex.exp (-w₁) = Complex.exp (-w₂) := mul_left_cancel₀ hvb_ne (add_left_cancel h1)
            have h3 : Complex.exp (w₂ - w₁) = 1 := by
              rw [show w₂ - w₁ = -w₁ + w₂ by ring, Complex.exp_add, h2, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
            obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h3
            have hnorm_diff : ‖w₂ - w₁‖ < 1 := by
              have hlt1 : ‖w₁‖ < 1 / 2 := lt_of_lt_of_le (mem_ball_zero_iff.mp hw₁) (min_le_right _ _)
              have hlt2 : ‖w₂‖ < 1 / 2 := lt_of_lt_of_le (mem_ball_zero_iff.mp hw₂) (min_le_right _ _)
              calc ‖w₂ - w₁‖ ≤ ‖w₂‖ + ‖w₁‖ := norm_sub_le _ _
                _ < 1 := by linarith
            rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hnorm_diff
            have hk0 : k = 0 := by
              by_contra hne
              have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
              have hpi := Real.pi_gt_three
              nlinarith
            rw [hk0] at hk; simp at hk
            exact (sub_eq_zero.mp hk).symm
          rw [Metric.isOpen_iff]; rintro _ ⟨w, hw, rfl⟩
          obtain ⟨r', hr', hb'⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
          have hd_ne := deriv_ne_zero_of_injOn isOpen_ball hloc_diff hloc_inj w hw
          exact ⟨r' * ‖deriv loc w‖ / 4, by positivity,
            (koebe_quarter_general hr' (hloc_diff.mono hb') (hloc_inj.mono hb')).trans (image_mono hb')⟩
        obtain ⟨ρ_b, hρb, hbr_b⟩ := Metric.isOpen_iff.mp hloc_open b ⟨0, mem_ball_self hη_pos, hsymm_0⟩
        obtain ⟨y, hyU, hy_dist⟩ := Metric.mem_closure_iff.mp hb_fr.1 ρ_b hρb
        obtain ⟨w_y, hwy_B, hloc_wy⟩ := hbr_b (by rw [mem_ball, dist_comm]; exact hy_dist)
        have hwy_re : 0 < w_y.re := by
          have hPy : ‖P.eval y - A‖ < r := by simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset (P.eval ⁻¹' Metric.ball A r) p₀ hyU
          rw [← hloc_wy, hloc_P w_y (ball_subset_closedBall hwy_B), add_sub_cancel_left, norm_mul, hvb_norm,
            Complex.norm_exp, Complex.neg_re] at hPy
          have hlt1 : Real.exp (-w_y.re) < 1 := by nlinarith
          linarith [Real.exp_lt_one_iff.mp hlt1]
        have hhalf_pre : loc '' (Metric.closedBall 0 η ∩ {w : ℂ | 0 < w.re}) ⊆ P.eval ⁻¹' Metric.ball A r := by
          rintro _ ⟨w, ⟨hwcb, hwre⟩, rfl⟩
          rw [mem_preimage, mem_ball, dist_eq_norm]
          rw [hloc_P w hwcb, add_sub_cancel_left, norm_mul, hvb_norm, Complex.norm_exp, Complex.neg_re]
          have hlt1 : Real.exp (-w.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith [show 0 < w.re from hwre])
          nlinarith
        have hhalf_conn : IsPreconnected (loc '' (Metric.closedBall 0 η ∩ {w : ℂ | 0 < w.re})) :=
          ((convex_closedBall (0 : ℂ) η).inter (convex_halfSpace_re_gt 0)).isPreconnected.image loc
            ((eP.continuousOn_symm.comp (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp continuous_neg))).continuousOn
              hloc_maps_tgt).mono Set.inter_subset_left)
        have heq_cc : U = connectedComponentIn (P.eval ⁻¹' Metric.ball A r) y := connectedComponentIn_eq hyU
        intro w hw hre
        rw [heq_cc]
        exact hhalf_conn.subset_connectedComponentIn ⟨w_y, ⟨ball_subset_closedBall hwy_B, hwy_re⟩, hloc_wy⟩ hhalf_pre ⟨w, ⟨hw, hre⟩, rfl⟩
      have hloc_out_U : ∀ w ∈ Metric.closedBall (0 : ℂ) η, w.re ≤ 0 → loc w ∉ U := fun w hw hre hmem => by
        have hlt : ‖P.eval (loc w) - A‖ < r := by simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset (P.eval ⁻¹' Metric.ball A r) p₀ hmem
        rw [hloc_P w hw, add_sub_cancel_left, norm_mul, hvb_norm, Complex.norm_exp, Complex.neg_re] at hlt
        have hge1 : 1 ≤ Real.exp (-w.re) := Real.one_le_exp (by linarith)
        nlinarith

      have hbdry_zero : ∀ y : ℝ, |y| ≤ η →
          Tendsto (fun w => u (loc w)) (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] ((y : ℂ) * Complex.I)) (𝓝 0) := by
        intro y hy
        have hy_cb : (y : ℂ) * Complex.I ∈ Metric.closedBall (0 : ℂ) η := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy

        have hterm0 : ∀ c ∈ K,
            Tendsto (fun w => -Real.log ‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖)
              (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] ((y : ℂ) * Complex.I)) (𝓝 0) := by
          intro c hc
          have hcU : c ∈ U := hK_sub c hc

          suffices Tendsto (fun w => ‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖)
              (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] ((y : ℂ) * Complex.I)) (𝓝 1) by
            simpa [Function.comp_def, Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp this).neg
          rw [Metric.tendsto_nhds]; intro ε hε; by_contra hnot; rw [Filter.not_eventually] at hnot
          have hex : ∀ n : ℕ, ∃ w ∈ Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re},
              dist w ((y : ℂ) * Complex.I) < 1 / ((n : ℝ) + 1) ∧
              ε ≤ |‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖ - 1| := fun n => by
            obtain ⟨w, ⟨hw1, hw2⟩, hbad⟩ := Filter.frequently_iff.mp hnot
              (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ((y : ℂ) * Complex.I) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
            push_neg at hbad
            exact ⟨w, hw1, by simpa [mem_ball] using hw2, by simpa [Real.dist_eq] using hbad⟩
          choose w hw_dom hw_dist hw_bad using hex

          let ζ : ℕ → ℂ := fun n => (ξ (loc (w n)) - ξ c) / (ξ (loc (w n)) + star (ξ c))
          have hζ_cb : ∀ n, ζ n ∈ Metric.closedBall (0 : ℂ) (1 - min ε (1 / 2)) := fun n => by
            have hlt1 : ‖ζ n‖ < 1 := by
              have h1 := hterm_pos (loc (w n)) (hloc_in_U _ (hw_dom n).1 (hw_dom n).2) c hc
                (fun hEq => hK_disj c hc (hEq ▸ (hloc_maps_B (hw_dom n).1).1))
              have hpos : 0 < ‖ζ n‖ := norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr fun h0 =>
                hK_disj c hc ((hξ_bij.injOn (hloc_in_U _ (hw_dom n).1 (hw_dom n).2) hcU h0) ▸ (hloc_maps_B (hw_dom n).1).1))
                (fun h0 => by have := congrArg Complex.re h0; simp at this; linarith [show 0 < (ξ (loc (w n))).re from hξ_bij.mapsTo (hloc_in_U _ (hw_dom n).1 (hw_dom n).2), show 0 < (ξ c).re from hξ_bij.mapsTo hcU]))
              exact (Real.log_neg_iff hpos).mp (by linarith)
            have hge := hw_bad n; rw [abs_of_neg (by linarith)] at hge
            rw [mem_closedBall_zero_iff]; linarith [min_le_left ε (1 / 2)]
          obtain ⟨ζ₀, hζ₀_cb, τ, hτ, hζ_lim⟩ := (isCompact_closedBall (0 : ℂ) (1 - min ε (1 / 2))).tendsto_subseq hζ_cb
          have hζ₀_lt1 : ‖ζ₀‖ < 1 := by have := mem_closedBall_zero_iff.mp hζ₀_cb; linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)]

          have h1mζ₀ : 1 - ζ₀ ≠ 0 := fun h0 => by rw [(sub_eq_zero.mp h0).symm, norm_one] at hζ₀_lt1; exact lt_irrefl 1 hζ₀_lt1
          set W₀ : ℂ := (ξ c + ζ₀ * star (ξ c)) / (1 - ζ₀)
          have hW₀_rhp : W₀ ∈ rightHalfPlane := by
            change 0 < W₀.re
            have hrew : W₀ =
                ((ξ c).re : ℂ) * ((1 + ζ₀) / (1 - ζ₀)) + ((ξ c).im : ℂ) * Complex.I := by
              dsimp [W₀]; field_simp [h1mζ₀]
              apply Complex.ext <;> simp [Complex.star_def] <;> ring
            rw [hrew, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
              cayley_poisson_re_eq (by simp : ‖(1 : ℂ)‖ = 1) h1mζ₀]
            have hnum : 0 < 1 - ‖ζ₀‖ ^ 2 := by nlinarith [norm_nonneg ζ₀]
            have hre_c : 0 < (ξ c).re := hξ_bij.mapsTo hcU
            have hden : 0 < ‖1 - ζ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1mζ₀)
            positivity
          obtain ⟨z_lim, hz_lim_U, hξ_zlim⟩ := hξ_bij.surjOn hW₀_rhp

          have hdξ_ne : deriv ξ z_lim ≠ 0 := deriv_ne_zero_of_injOn hU_open hξ_diff hξ_bij.injOn z_lim hz_lim_U
          have hsdξ : HasStrictDerivAt ξ (deriv ξ z_lim) z_lim := (hξ_diff.analyticAt (hU_open.mem_nhds hz_lim_U)).hasStrictDerivAt
          let hsfξ := hsdξ.hasStrictFDerivAt_equiv hdξ_ne
          let eξ := hsfξ.toOpenPartialHomeomorph ξ
          have hz_src : z_lim ∈ eξ.source := hsfξ.mem_toOpenPartialHomeomorph_source
          have hW₀_tgt : W₀ ∈ eξ.target := hξ_zlim ▸ eξ.map_source hz_src
          have hξw_lim : Tendsto (fun n => ξ (loc (w (τ n)))) atTop (𝓝 W₀) := by
            have hinv_lim : Tendsto (fun n => (ξ c + ζ (τ n) * star (ξ c)) / (1 - ζ (τ n))) atTop (𝓝 W₀) :=
              (tendsto_const_nhds.add (hζ_lim.mul tendsto_const_nhds)).div (tendsto_const_nhds.sub hζ_lim) h1mζ₀
            refine hinv_lim.congr fun n => ?_
            have hden_ne : ξ (loc (w (τ n))) + star (ξ c) ≠ 0 := fun h0 => by
              have := congrArg Complex.re h0; simp at this
              linarith [show 0 < (ξ (loc (w (τ n)))).re from hξ_bij.mapsTo (hloc_in_U _ (hw_dom (τ n)).1 (hw_dom (τ n)).2),
                show 0 < (ξ c).re from hξ_bij.mapsTo hcU]
            have h1m_ne : 1 - ζ (τ n) ≠ 0 := fun h0 => by
              have : ζ (τ n) = 1 := (sub_eq_zero.mp h0).symm
              have h1 := mem_closedBall_zero_iff.mp (hζ_cb (τ n))
              rw [this, norm_one] at h1; linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)]
            dsimp [ζ] at h1m_ne ⊢
            rw [div_eq_iff h1m_ne]
            have hden_ne' : ξ (loc (w (τ n))) + (starRingEnd ℂ) (ξ c) ≠ 0 := hden_ne
            field_simp [hden_ne']; ring
          have hloc_to_zlim : Tendsto (fun n => loc (w (τ n))) atTop (𝓝 z_lim) := by
            have h1 := (eξ.continuousOn_symm.continuousAt (eξ.open_target.mem_nhds hW₀_tgt)).tendsto.comp hξw_lim
            have hleft : eξ.symm W₀ = z_lim := by rw [← hξ_zlim]; exact eξ.left_inv hz_src
            rw [hleft] at h1

            have hev_U : ∀ᶠ n in atTop, eξ.symm (ξ (loc (w (τ n)))) ∈ U :=
              h1.eventually (hU_open.mem_nhds hz_lim_U)
            refine h1.congr' ?_
            filter_upwards [hξw_lim.eventually (eξ.open_target.mem_nhds hW₀_tgt), hev_U] with n hn_tgt hn_U
            exact hξ_bij.injOn hn_U (hloc_in_U _ (hw_dom (τ n)).1 (hw_dom (τ n)).2) (eξ.right_inv hn_tgt)
          have hw_lim : Tendsto (fun n => w (τ n)) atTop (𝓝 ((y : ℂ) * Complex.I)) := by
            rw [Metric.tendsto_atTop]; intro ρ hρ
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt hρ
            exact ⟨N, fun n hn => (hw_dist (τ n)).trans (lt_of_le_of_lt
              (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_trans hn (hτ.id_le n)) 1)) hN)⟩
          have hloc_to_iy : Tendsto (fun n => loc (w (τ n))) atTop (𝓝 (loc ((y : ℂ) * Complex.I))) := by
            have h_inner : ContinuousAt (fun w : ℂ => A + v_b * Complex.exp (-w)) ((y : ℂ) * Complex.I) := by fun_prop
            exact (ContinuousAt.comp (f := fun w : ℂ => A + v_b * Complex.exp (-w)) (g := eP.symm)
              (eP.continuousOn_symm.continuousAt (eP.open_target.mem_nhds (hloc_maps_tgt hy_cb))) h_inner).tendsto.comp hw_lim
          have heq_z : loc ((y : ℂ) * Complex.I) = z_lim := tendsto_nhds_unique hloc_to_iy hloc_to_zlim
          exact hloc_out_U ((y : ℂ) * Complex.I) hy_cb (by simp) (heq_z ▸ hz_lim_U)

        obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
        have hsum0 : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
            Tendsto (fun w => (l.map (fun c => -Real.log ‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖)).sum)
              (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] ((y : ℂ) * Complex.I)) (𝓝 0) := by
          intro l hl
          induction l with
          | nil => simp [tendsto_const_nhds]
          | cons c cs ih =>
            simpa using (hterm0 c (hl c List.mem_cons_self)).add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc')))
        have htot := hsum0 lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)
        refine htot.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        dsimp [u]; rw [if_pos (hloc_in_U w hw.1 hw.2), ← hlK]; rfl

      let h_loc : ℂ → ℝ := fun w => if 0 < w.re then u (loc w) else 0
      have hh_harm : InnerProductSpace.HarmonicOnNhd h_loc (Metric.ball 0 η ∩ {w : ℂ | 0 < w.re}) := by
        intro w hw
        have hopen : IsOpen (Metric.ball (0 : ℂ) η ∩ {x : ℂ | 0 < x.re}) := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
        have hev : h_loc =ᶠ[𝓝 w] fun x => (K.map (fun c => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)).sum :=
          Filter.eventually_of_mem (hopen.mem_nhds hw) (fun x hx => by
            have hxre : 0 < x.re := hx.2
            dsimp [h_loc, u]; rw [if_pos hxre, if_pos (hloc_in_U x (ball_subset_closedBall hx.1) hxre)])
        obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
        have hsum_harm : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
            InnerProductSpace.HarmonicAt (fun x => (l.map (fun c => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)).sum) w := by
          intro l hl
          induction l with
          | nil => simpa using (InnerProductSpace.harmonicAt_const (c := (0 : ℝ)) (x := w))
          | cons c cs ih =>
            have hcK := hl c List.mem_cons_self
            have hcU : c ∈ U := hK_sub c hcK
            have hφ_an : AnalyticAt ℂ (fun x => (ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))) w := by
              have hξl : AnalyticAt ℂ (fun x => ξ (loc x)) w :=
                (hξ_diff.analyticAt (hU_open.mem_nhds (hloc_in_U w (ball_subset_closedBall hw.1) hw.2))).comp
                  (hloc_diff.analyticAt (isOpen_ball.mem_nhds hw.1))
              refine (hξl.sub analyticAt_const).div (hξl.add analyticAt_const) (fun h0 => by
                have := congrArg Complex.re h0; simp at this
                linarith [show 0 < (ξ (loc w)).re from hξ_bij.mapsTo (hloc_in_U w (ball_subset_closedBall hw.1) hw.2),
                  show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
            have hφ_nz : (ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c)) ≠ 0 :=
              div_ne_zero (sub_ne_zero.mpr fun h0 =>
                hK_disj c hcK ((hξ_bij.injOn (hloc_in_U w (ball_subset_closedBall hw.1) hw.2) hcU h0) ▸ (hloc_maps_B (ball_subset_closedBall hw.1)).1))
                (fun h0 => by
                  have := congrArg Complex.re h0; simp at this
                  linarith [show 0 < (ξ (loc w)).re from hξ_bij.mapsTo (hloc_in_U w (ball_subset_closedBall hw.1) hw.2),
                    show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
            have h1 := (hφ_an.harmonicAt_log_norm hφ_nz).neg
            convert h1.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))) using 1; ext x; simp
        have h1 := hsum_harm lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)
        exact (InnerProductSpace.harmonicAt_congr_nhds (hev.mono fun x hx => by rw [hx, ← hlK]; rfl)).mpr h1
      have hh_cont : ContinuousOn h_loc (Metric.closedBall 0 η ∩ {w : ℂ | 0 ≤ w.re}) := by
        intro w hw
        rcases eq_or_lt_of_le (show 0 ≤ w.re from hw.2) with hre0 | hre_pos
        · have hw_im : w = ((w.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [← hre0]
          have hy_le : |w.im| ≤ η := (Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.mp hw.1)
          have hlim := hbdry_zero w.im hy_le
          rw [← hw_im] at hlim
          have hhw : h_loc w = 0 := by dsimp [h_loc]; rw [if_neg (by linarith)]
          rw [ContinuousWithinAt, hhw, Metric.tendsto_nhds]; intro ε hε
          obtain ⟨r', hr', hb'⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hlim ε hε)
          rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]; refine ⟨r', hr', fun x ⟨hx_r, hx_dom⟩ => ?_⟩
          by_cases hxre : 0 < x.re
          · simpa [h_loc, if_pos hxre] using hb' ⟨hx_r, hx_dom.1, hxre⟩
          · simp [h_loc, if_neg hxre, hε]
        · have hloc_c : ContinuousAt loc w := by
            have h_in : ContinuousAt (fun x : ℂ => A + v_b * Complex.exp (-x)) w := by fun_prop
            exact ContinuousAt.comp (f := fun x : ℂ => A + v_b * Complex.exp (-x)) (g := eP.symm)
              (eP.continuousOn_symm.continuousAt (eP.open_target.mem_nhds (hloc_maps_tgt hw.1))) h_in
          have hev : h_loc =ᶠ[𝓝 w] fun x => (K.map (fun c => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)).sum := by
            filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_re).mem_nhds hre_pos,
              hloc_c.tendsto.eventually (hU_open.mem_nhds (hloc_in_U w hw.1 hre_pos))] with x hxre hxU
            have hxU' : loc x ∈ U := hxU
            dsimp [h_loc, u]; rw [if_pos hxre, if_pos hxU']
          obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
          have hsum_c : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
              ContinuousAt (fun x => (l.map (fun c => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)).sum) w := by
            intro l hl
            induction l with
            | nil => simp [continuousAt_const]
            | cons c cs ih =>
              have hcK := hl c List.mem_cons_self
              have hcU : c ∈ U := hK_sub c hcK
              have hξ_c : ContinuousAt (fun x => ξ (loc x)) w :=
                (hξ_diff.continuousOn.continuousAt (hU_open.mem_nhds (hloc_in_U w hw.1 hre_pos))).comp hloc_c
              have hφ_c : ContinuousAt (fun x => (ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))) w :=
                (hξ_c.sub continuousAt_const).div (hξ_c.add continuousAt_const) (fun h0 => by
                  have := congrArg Complex.re h0; simp at this
                  linarith [show 0 < (ξ (loc w)).re from hξ_bij.mapsTo (hloc_in_U w hw.1 hre_pos), show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
              have hφ_nz : (ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c)) ≠ 0 :=
                div_ne_zero (sub_ne_zero.mpr fun h0 =>
                  hK_disj c hcK ((hξ_bij.injOn (hloc_in_U w hw.1 hre_pos) hcU h0) ▸ (hloc_maps_B hw.1).1))
                  (fun h0 => by
                    have := congrArg Complex.re h0; simp at this
                    linarith [show 0 < (ξ (loc w)).re from hξ_bij.mapsTo (hloc_in_U w hw.1 hre_pos), show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
              have h1 : ContinuousAt (fun x => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖) w :=
                (ContinuousAt.comp (g := Real.log)
                  (f := fun x => ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)
                  (Real.continuousAt_log (norm_ne_zero_iff.mpr hφ_nz)) hφ_c.norm).neg
              convert h1.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))) using 1; ext x; simp
          have hc_w := hsum_c lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)
          have hev' : (fun x => (lK.map (fun c => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)).sum) =ᶠ[𝓝 w] h_loc :=
            hev.mono fun x hx => by rw [hx, ← hlK]; rfl
          exact (hc_w.congr hev').continuousWithinAt
      have hh_pos : ∀ w ∈ Metric.closedBall (0 : ℂ) η, 0 < w.re → 0 < h_loc w := fun w hw hre => by
        dsimp [h_loc, u]; rw [if_pos hre, if_pos (hloc_in_U w hw hre)]
        obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hK0
        obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hc₀
        rw [hM', Multiset.map_cons, Multiset.sum_cons]
        have h1 := hterm_pos (loc w) (hloc_in_U w hw hre) c₀ hc₀ (fun hEq => hK_disj c₀ hc₀ (hEq ▸ (hloc_maps_B hw).1))
        have h2 : 0 ≤ (M'.map (fun c => -Real.log ‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖)).sum :=
          Multiset.sum_nonneg fun y hy => by
            rcases Multiset.mem_map.mp hy with ⟨c, hcM, rfl⟩
            exact (hterm_pos (loc w) (hloc_in_U w hw hre) c (by rw [hM']; exact Multiset.mem_cons_of_mem hcM)
              (fun hEq => hK_disj c (by rw [hM']; exact Multiset.mem_cons_of_mem hcM) (hEq ▸ (hloc_maps_B hw).1))).le
        exact add_pos_of_pos_of_nonneg h1 h2
      obtain ⟨F_ref, α_ref, hα_pos, hF_diff, hF0, hdF0, hF_re⟩ :=
        odd_reflection_holomorphic_extension hη_pos hh_harm hh_cont hh_pos (fun y _ => by dsimp [h_loc]; simp)

      have hF_odd_re : ∀ w ∈ Metric.ball (0 : ℂ) η, w.re < 0 → (F_ref w).re < 0 := by
        let G : ℂ → ℂ := fun w => -star (F_ref (-star w))
        have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 η) := by
          intro w hw
          have hw' : -star w ∈ Metric.ball (0 : ℂ) η := by simpa [mem_ball_zero_iff] using hw
          have hFd := (hF_diff.differentiableAt (isOpen_ball.mem_nhds hw')).hasDerivAt
          have hGd : HasDerivAt G (star (deriv F_ref (-star w))) w := by
            rw [hasDerivAt_iff_tendsto_slope_zero]
            have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hFd
            have hmap : Tendsto (fun t : ℂ => -star t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
              tendsto_nhdsWithin_iff.mpr ⟨by simpa [Function.comp_def] using (show Continuous (fun t : ℂ => -star t) by fun_prop).tendsto 0 |>.mono_left nhdsWithin_le_nhds,
                Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => neg_ne_zero.mpr (by simpa using ht)⟩
            have h2 := (Complex.conjCLE.continuous.tendsto _).comp (h1.comp hmap)
            refine h2.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            simp only [Function.comp_apply, slope_def_field, G, Complex.conjCLE_apply, star_def]
            have hsub : -star (w + t) = -star w + -star t := by simp; ring
            rw [show -(starRingEnd ℂ) (w + t) = -(starRingEnd ℂ) w + -(starRingEnd ℂ) t by simp; ring]
            have hconj_div : (starRingEnd ℂ) ((F_ref (-(starRingEnd ℂ) w + -(starRingEnd ℂ) t) - F_ref (-(starRingEnd ℂ) w)) / (-(starRingEnd ℂ) t)) =
                (-(starRingEnd ℂ) (F_ref (-(starRingEnd ℂ) w + -(starRingEnd ℂ) t)) - -(starRingEnd ℂ) (F_ref (-(starRingEnd ℂ) w))) / t := by
              rw [map_div₀, map_sub, map_neg, Complex.conj_conj]
              have ht_ne : t ≠ 0 := ht; field_simp [ht_ne]; ring
            simpa [div_eq_inv_mul] using hconj_div
          exact hGd.differentiableAt.differentiableWithinAt

        have hF_im_axis : ∀ y : ℝ, |y| < η → (F_ref ((y : ℂ) * Complex.I)).re = 0 := fun y hy => by
          have hy_B : (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
          have hline : Tendsto (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 ((y : ℂ) * Complex.I)) := by
            simpa using ((show Continuous (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
          have h1 : Tendsto (fun t : ℝ => (F_ref ((t : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] (0 : ℝ))
              (𝓝 (F_ref ((y : ℂ) * Complex.I)).re) :=
            (Complex.continuous_re.continuousAt.comp (hF_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hy_B))).tendsto.comp hline
          have h2 : Tendsto (fun t : ℝ => (F_ref ((t : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hmap : Tendsto (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
                (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] ((y : ℂ) * Complex.I)) := by
              rw [tendsto_nhdsWithin_iff]; refine ⟨hline, ?_⟩
              filter_upwards [Ioo_mem_nhdsGT (show 0 < η - |y| by linarith)] with t ht
              refine ⟨by rw [mem_closedBall_zero_iff]; exact (norm_add_le _ _).trans (by
                rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith [ht.2]),
                by simp [ht.1]⟩
            refine ((hbdry_zero y hy.le).comp hmap).congr' ?_
            filter_upwards [Ioo_mem_nhdsGT (show 0 < η - |y| by linarith)] with t ht
            have htB : (t : ℂ) + (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η := by
              rw [mem_ball_zero_iff]; exact lt_of_le_of_lt (norm_add_le _ _) (by
                rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith [ht.2])
            have hre_pos : 0 < ((t : ℂ) + (y : ℂ) * Complex.I).re := by simp [ht.1]
            simp only [Function.comp_apply, hF_re _ htB hre_pos, h_loc, if_pos hre_pos]
          exact tendsto_nhds_unique h1 h2
        have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F_ref w = G w := by
          rw [Filter.frequently_iff]; intro S hS
          obtain ⟨r', hr', hb'⟩ := Metric.mem_nhdsWithin_iff.mp hS
          let y : ℝ := min (r' / 2) (η / 2)
          have hy0 : 0 < y := lt_min (half_pos hr') (half_pos hη_pos)
          have hy_lt : |y| < η := by rw [abs_of_pos hy0]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
          refine ⟨(y : ℂ) * Complex.I, hb' ⟨by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le, Complex.norm_I, mul_one]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr'),
            mul_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne') Complex.I_ne_zero⟩, ?_⟩
          have hneg : -(starRingEnd ℂ) ((y : ℂ) * Complex.I) = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp
          dsimp [G]; rw [hneg]
          apply Complex.ext
          · simp [hF_im_axis y hy_lt]
          · simp
        have hEq := (hF_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
          (hG_diff.analyticOnNhd isOpen_ball) (convex_ball 0 η).isPreconnected (mem_ball_self hη_pos) hfreq
        intro w hw hre
        have h1 := congrArg Complex.re (hEq hw)
        dsimp [G] at h1
        have hw' : -star w ∈ Metric.ball (0 : ℂ) η := by simpa [mem_ball_zero_iff] using hw
        have hre' : 0 < (-star w).re := by simp [hre]
        have h2 := hF_re _ hw' hre'
        have h3 := hh_pos (-star w) (ball_subset_closedBall hw') hre'
        simp only [Complex.star_def] at h2 h3
        rw [h1, h2]; linarith

      obtain ⟨δ₁, hδ₁, hball_sub_R⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter eP.open_source) b ⟨hb_B, hb_src⟩

      have hratio_c : ContinuousAt (fun z : ℂ => -Complex.log ((P.eval z - A) / v_b)) b := by
        have h1 : ContinuousAt (fun z : ℂ => (P.eval z - A) / v_b) b :=
          (P.continuous.continuousAt.sub continuousAt_const).div_const v_b
        have h1b : (P.eval b - A) / v_b = 1 := div_self hvb_ne
        exact (Complex.hasDerivAt_log (by rw [h1b]; simp)).continuousAt.comp h1 |>.neg
      have hratio_0 : -Complex.log ((P.eval b - A) / v_b) = 0 := by rw [div_self hvb_ne, Complex.log_one, neg_zero]
      obtain ⟨δ₂, hδ₂, hball_η⟩ := Metric.continuousAt_iff.mp hratio_c η hη_pos
      have hslit_c : ContinuousAt (fun z : ℂ => (P.eval z - A) / v_b) b :=
        (P.continuous.continuousAt.sub continuousAt_const).div_const v_b
      obtain ⟨δ₃, hδ₃, hball_slit⟩ := Metric.continuousAt_iff.mp hslit_c (1 / 2) (by norm_num)
      set δ₀ : ℝ := min (min δ₁ δ₂) δ₃
      have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₁ hδ₂) hδ₃
      let wOf : ℂ → ℂ := fun z => -Complex.log ((P.eval z - A) / v_b)
      have hwOf_maps : MapsTo wOf (Metric.ball b δ₀) (Metric.ball 0 η) := fun z hz => by
        rw [mem_ball_zero_iff, ← dist_zero_right, ← hratio_0]
        exact hball_η (lt_of_lt_of_le (mem_ball.mp hz) ((min_le_left _ _).trans (min_le_right _ _)))
      have hwOf_diff : DifferentiableOn ℂ wOf (Metric.ball b δ₀) := fun z hz => by
        have h1 : ‖(P.eval z - A) / v_b - 1‖ < 1 / 2 := by
          have := hball_slit (lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _))
          rwa [div_self hvb_ne, dist_eq_norm] at this
        have hre_pos : 0 < ((P.eval z - A) / v_b).re := by
          have habs := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) h1)).1
          simp only [Complex.sub_re, Complex.one_re] at habs; linarith
        have hlog_d : DifferentiableAt ℂ Complex.log ((P.eval z - A) / v_b) :=
          (Complex.hasDerivAt_log (Or.inl hre_pos)).differentiableAt
        exact (hlog_d.comp z (((P.differentiableAt (x := z)).sub (differentiableAt_const A)).div_const v_b)).neg.differentiableWithinAt
      have hloc_wOf : ∀ z ∈ Metric.ball b δ₀, loc (wOf z) = z := fun z hz => by
        have hz_src : z ∈ eP.source := (hball_sub_R (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)).2
        have hwB : wOf z ∈ Metric.ball (0 : ℂ) η := hwOf_maps hz
        have hloc_src : loc (wOf z) ∈ eP.source := (hloc_maps_B (ball_subset_closedBall hwB)).2
        have h1 : ‖(P.eval z - A) / v_b - 1‖ < 1 / 2 := by
          have := hball_slit (lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _))
          rwa [div_self hvb_ne, dist_eq_norm] at this
        have hnz : (P.eval z - A) / v_b ≠ 0 := fun h0 => by rw [h0, zero_sub, norm_neg, norm_one] at h1; linarith
        have hPeq : P.eval (loc (wOf z)) = P.eval z := by
          rw [hloc_P _ (ball_subset_closedBall hwB)]; dsimp [wOf]; rw [neg_neg, Complex.exp_log hnz, mul_div_cancel₀ _ hvb_ne, add_sub_cancel]
        exact eP.injOn hloc_src hz_src hPeq
      let H₂ : ℂ → ℂ := fun z => F_ref (wOf z)
      have hH₂_diff : DifferentiableOn ℂ H₂ (Metric.ball b δ₀) := hF_diff.comp hwOf_diff hwOf_maps
      let h₂ : ℂ → ℝ := fun z => (H₂ z).re
      refine ⟨δ₀, h₂, hδ₀, (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans (hball_sub_R.trans Set.inter_subset_left),
        (re_holomorphic_grad_and_laplacian isOpen_ball hH₂_diff).1, by simp [h₂, H₂, wOf, hratio_0, hF0], fun z hz => ?_, ?_⟩
      · have hwB := hwOf_maps hz
        have hzw : z = loc (wOf z) := (hloc_wOf z hz).symm
        by_cases hre : 0 < (wOf z).re
        · have hzU : z ∈ U := hzw ▸ hloc_in_U _ (ball_subset_closedBall hwB) hre
          have hval : h₂ z = u z := by
            dsimp [h₂, H₂]; rw [hF_re _ hwB hre]; dsimp [h_loc]; rw [if_pos hre, ← hzw]
          rw [hval, max_eq_left (hu_nn z ((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans (hball_sub_R.trans Set.inter_subset_left) hz))]
        · push_neg at hre
          have hz_notU : z ∉ U := hzw ▸ hloc_out_U _ (ball_subset_closedBall hwB) hre
          have hu0 : u z = 0 := by dsimp [u]; rw [if_neg hz_notU]
          have hh2_le0 : h₂ z ≤ 0 := by
            rcases lt_or_eq_of_le hre with hlt | heq
            · exact (hF_odd_re _ hwB hlt).le
            · have hw_im : wOf z = (((wOf z).im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [heq]

              have hline_w : Tendsto (fun t : ℝ => (t : ℂ) + wOf z) (𝓝[>] (0 : ℝ)) (𝓝 (wOf z)) := by
                simpa using ((show Continuous (fun t : ℝ => (t : ℂ) + wOf z) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
              have hlim : Tendsto (fun t : ℝ => (F_ref ((t : ℂ) + wOf z)).re) (𝓝[>] (0 : ℝ)) (𝓝 (F_ref (wOf z)).re) :=
                (Complex.continuous_re.continuousAt.comp (hF_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hwB))).tendsto.comp hline_w
              have hlim0 : Tendsto (fun t : ℝ => (F_ref ((t : ℂ) + wOf z)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
                have hy_lt : |(wOf z).im| < η := by
                  have h1 := mem_ball_zero_iff.mp hwB; rw [hw_im, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at h1; exact h1
                have hmap : Tendsto (fun t : ℝ => (t : ℂ) + wOf z) (𝓝[>] (0 : ℝ))
                    (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] (((wOf z).im : ℝ) * Complex.I)) := by
                  rw [tendsto_nhdsWithin_iff]; refine ⟨by rwa [← hw_im], ?_⟩
                  filter_upwards [Ioo_mem_nhdsGT (show 0 < η - |(wOf z).im| by linarith)] with t ht
                  refine ⟨by rw [mem_closedBall_zero_iff, hw_im]; exact (norm_add_le _ _).trans (by
                    rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith [ht.2]),
                    by simp [heq, ht.1]⟩
                refine ((hbdry_zero (wOf z).im hy_lt.le).comp hmap).congr' ?_
                filter_upwards [Ioo_mem_nhdsGT (show 0 < η - |(wOf z).im| by linarith)] with t ht
                have htB : (t : ℂ) + wOf z ∈ Metric.ball (0 : ℂ) η := by
                  rw [mem_ball_zero_iff, hw_im]; exact lt_of_le_of_lt (norm_add_le _ _) (by
                    rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith [ht.2])
                have hre_p : 0 < ((t : ℂ) + wOf z).re := by simp [heq, ht.1]
                simp only [Function.comp_apply, hF_re _ htB hre_p, h_loc, if_pos hre_p]
              dsimp [h₂, H₂]; rw [tendsto_nhds_unique hlim hlim0]
          rw [hu0, max_eq_right hh2_le0]
      ·
        intro hA1 hPb_eq hξ_asymp
        have hgsq_H2 := ((re_holomorphic_grad_and_laplacian isOpen_ball hH₂_diff).2 b (mem_ball_self hδ₀)).2.2.1

        have hdwOf : HasDerivAt wOf (-P.derivative.eval b / v_b) b := by
          have h1 : HasDerivAt (fun z : ℂ => (P.eval z - A) / v_b) (P.derivative.eval b / v_b) b :=
            ((P.hasDerivAt b).sub_const A).div_const v_b
          have h2 : HasDerivAt Complex.log 1 ((P.eval b - A) / v_b) := by
            rw [div_self hvb_ne]; simpa using Complex.hasDerivAt_log (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))
          have h3 := (h2.comp b h1).neg
          change HasDerivAt (fun z => -Complex.log ((P.eval z - A) / v_b)) (-(1 * (P.derivative.eval b / v_b))) b at h3
          rw [one_mul, ← neg_div] at h3; exact h3
        have hH2_d : HasDerivAt H₂ ((α_ref : ℂ) * (-P.derivative.eval b / v_b)) b := by
          have hFd : HasDerivAt F_ref (α_ref : ℂ) 0 := by
            rw [← hdF0]; exact (hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hη_pos))).hasDerivAt
          have hFd' : HasDerivAt F_ref (α_ref : ℂ) (wOf b) := by simpa [wOf, hratio_0] using hFd
          exact hFd'.comp b hdwOf

        have hα_eq : α_ref = (K.map (fun c => 2 * (ξ c).re)).sum := by
          have hvb_eq : v_b = -(r : ℂ) * A := by dsimp [v_b]; rw [hPb_eq]; push_cast; ring
          have hW_rhp : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), 0 < (ξ (loc (t : ℂ))).re := by
            filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
            exact hξ_bij.mapsTo (hloc_in_U (t : ℂ) (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2.le) (by simp [ht.1]))
          have hW_asymp : Tendsto (fun t : ℝ => (t : ℂ) * ξ (loc (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
            have hloc_tend : Tendsto (fun t : ℝ => loc (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[U] b) := by
              rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
              · have hc : ContinuousAt (fun t : ℝ => loc (t : ℂ)) 0 :=
                  ContinuousAt.comp (f := fun t : ℝ => (t : ℂ)) (g := loc)
                    (hloc_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hη_pos)))
                    Complex.continuous_ofReal.continuousAt
                have hloc0 : loc 0 = b := hsymm_0
                have ht0 : Tendsto (fun t : ℝ => loc (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (loc 0)) :=
                  hc.tendsto.mono_left nhdsWithin_le_nhds
                rwa [hloc0] at ht0
              · filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
                exact hloc_in_U (t : ℂ) (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2.le) (by simp [ht.1])
            have hrat := hξ_asymp.comp hloc_tend
            have hlim_exp : Tendsto (fun t : ℝ => (t : ℂ) * (1 / (1 - Complex.exp (-(t : ℂ))) - (1 / 2 : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
              have hslope : Tendsto (fun t : ℝ => (1 - Complex.exp (-(t : ℂ))) / (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
                have hd_exp : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ))) (-1 : ℂ) 0 := by
                  have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ)) (-1 : ℂ) 0 := by
                    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
                    exact h0.neg
                  simpa using h1.cexp
                have hd : HasDerivAt (fun t : ℝ => 1 - Complex.exp (-(t : ℂ))) (1 : ℂ) 0 := by
                  have h0 := hd_exp.const_sub (1 : ℂ); rw [neg_neg] at h0; exact h0
                have h2 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun t ht => ne_of_gt ht))
                refine h2.congr' ?_
                filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field, div_eq_inv_mul, Complex.real_smul]
              have h1 := (hslope.inv₀ one_ne_zero).sub (by simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul (tendsto_const_nhds (x := (1 / 2 : ℂ))))
              rw [inv_one, sub_zero] at h1
              refine h1.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
              have h1me_ne : 1 - Complex.exp (-(t : ℂ)) ≠ 0 := fun h0 => by
                have hn := congrArg norm (sub_eq_zero.mp h0).symm
                rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one] at hn
                linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp ht))]
              field_simp [ht_ne, h1me_ne]
            have hdiv := hlim_exp.div hrat one_ne_zero
            rw [div_one] at hdiv
            refine hdiv.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
            have htcb : (t : ℂ) ∈ Metric.closedBall (0 : ℂ) η := by
              rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2.le
            have hsub_P : P.eval (loc (t : ℂ)) - P.eval b = (r : ℂ) * A * (1 - Complex.exp (-(t : ℂ))) := by
              rw [hloc_P (t : ℂ) htcb, hvb_eq, hPb_eq]; push_cast; ring
            have h1me_ne : 1 - Complex.exp (-(t : ℂ)) ≠ 0 := fun h0 => by
              have hn := congrArg norm (sub_eq_zero.mp h0).symm
              rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one] at hn
              linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1)]
            have hrA_ne : (r : ℂ) * A ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (norm_ne_zero_iff.mp (by rw [hA1]; exact one_ne_zero))
            have hquot : ((r : ℂ) * A) / (P.eval (loc (t : ℂ)) - P.eval b) = 1 / (1 - Complex.exp (-(t : ℂ))) := by
              rw [hsub_P, div_mul_eq_div_div, div_self hrA_ne]
            have hξ_ne : ξ (loc (t : ℂ)) ≠ 0 := fun h0 => by
              have := hξ_bij.mapsTo (hloc_in_U (t : ℂ) htcb (by simp [ht.1])); rw [h0] at this
              exact lt_irrefl 0 (by simpa [rightHalfPlane] using this)
            have hfac_ne : (1 / (1 - Complex.exp (-(t : ℂ))) - (1 / 2 : ℂ)) ≠ 0 := fun h0 => by
              have h1 : 1 / (1 - Complex.exp (-(t : ℂ))) = (1 / 2 : ℂ) := sub_eq_zero.mp h0
              have h2 : 1 - Complex.exp (-(t : ℂ)) = 2 := by have := (div_eq_iff h1me_ne).mp h1; linear_combination -2 * this
              have h3 : Complex.exp (-(t : ℂ)) = -1 := by linear_combination -h2
              have h4 := congrArg Complex.re h3; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h4
              linarith [Real.exp_pos (-t)]
            change ((t : ℂ) * (1 / (1 - Complex.exp (-(t : ℂ))) - 1 / 2)) / ((((r : ℂ) * A) / (P.eval (loc (t : ℂ)) - P.eval b) - 1 / 2) / ξ (loc (t : ℂ))) =
              (t : ℂ) * ξ (loc (t : ℂ))
            rw [hquot, div_div_eq_mul_div, mul_assoc, mul_comm (1 / (1 - Complex.exp (-(t : ℂ))) - 1 / 2) (ξ (loc (t : ℂ))),
              ← mul_assoc, mul_div_cancel_right₀ _ hfac_ne]

          have hlim1 : Tendsto (fun t : ℝ => (F_ref (t : ℂ)).re / t) (𝓝[>] (0 : ℝ)) (𝓝 α_ref) := by
            have hd : HasDerivAt (fun t : ℝ => (F_ref (t : ℂ)).re) α_ref 0 := by
              have hFd : HasDerivAt F_ref (α_ref : ℂ) 0 := by
                rw [← hdF0]; exact (hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hη_pos))).hasDerivAt
              simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hFd.comp_ofReal
            have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun t ht => ne_of_gt ht))
            refine h1.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field, hF0, div_eq_inv_mul]
          obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
          have hsum_lim : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
              Tendsto (fun t : ℝ => (l.map (fun c => -Real.log ‖(ξ (loc (t : ℂ)) - ξ c) / (ξ (loc (t : ℂ)) + star (ξ c))‖)).sum / t)
                (𝓝[>] (0 : ℝ)) (𝓝 (l.map (fun c => 2 * (ξ c).re)).sum) := by
            intro l hl
            induction l with
            | nil => simp [tendsto_const_nhds]
            | cons c cs ih =>
              have h1 := tendsto_rhp_green_div_t (hξ_bij.mapsTo (hK_sub c (hl c List.mem_cons_self))) hW_rhp hW_asymp
              simpa [add_div] using h1.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc')))
          have hlim2 := hsum_lim lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)
          have hlim2' : Tendsto (fun t : ℝ => (F_ref (t : ℂ)).re / t) (𝓝[>] (0 : ℝ)) (𝓝 (K.map (fun c => 2 * (ξ c).re)).sum) := by
            rw [show (lK.map (fun c => 2 * (ξ c).re)).sum = (K.map (fun c => 2 * (ξ c).re)).sum by rw [← hlK]; rfl] at hlim2
            refine hlim2.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
            have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) η := by
              rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
            rw [hF_re (t : ℂ) htB (by simp [ht.1])]; dsimp [h_loc, u]
            rw [if_pos (by simp [ht.1]), if_pos (hloc_in_U (t : ℂ) (ball_subset_closedBall htB) (by simp [ht.1])), ← hlK]; rfl
          exact tendsto_nhds_unique hlim1 hlim2'
        rw [hgsq_H2, hH2_d.deriv, norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
          hvb_norm, hα_eq]

  refine ⟨?_, hbdry_ext⟩

  have hu_cont : ContinuousOn u (Metric.ball z₀ R) := by
    intro z hz
    by_cases hzU : z ∈ U
    · have hev : u =ᶠ[𝓝 z] fun x => (K.map (fun c => -Real.log ‖(ξ x - ξ c) / (ξ x + star (ξ c))‖)).sum :=
        Filter.eventually_of_mem (hU_open.mem_nhds hzU) (fun x hx => by dsimp [u]; rw [if_pos hx])
      obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
      have hsc : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
          ContinuousAt (fun x => (l.map (fun c => -Real.log ‖(ξ x - ξ c) / (ξ x + star (ξ c))‖)).sum) z := by
        intro l hl
        induction l with
        | nil => simp [continuousAt_const]
        | cons c cs ih =>
          have hcK := hl c List.mem_cons_self
          have hcU := hK_sub c hcK
          have hξc := hξ_diff.continuousOn.continuousAt (hU_open.mem_nhds hzU)
          have hφc : ContinuousAt (fun x => (ξ x - ξ c) / (ξ x + star (ξ c))) z :=
            (hξc.sub continuousAt_const).div (hξc.add continuousAt_const) (fun h0 => by
              have := congrArg Complex.re h0; simp at this
              linarith [show 0 < (ξ z).re from hξ_bij.mapsTo hzU, show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
          have hφnz : (ξ z - ξ c) / (ξ z + star (ξ c)) ≠ 0 :=
            div_ne_zero (sub_ne_zero.mpr fun h0 => hK_disj c hcK ((hξ_bij.injOn hzU hcU h0) ▸ hz)) (fun h0 => by
              have := congrArg Complex.re h0; simp at this
              linarith [show 0 < (ξ z).re from hξ_bij.mapsTo hzU, show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
          have hterm_c : ContinuousAt (fun x => -Real.log ‖(ξ x - ξ c) / (ξ x + star (ξ c))‖) z :=
            (ContinuousAt.comp (g := Real.log) (f := fun x => ‖(ξ x - ξ c) / (ξ x + star (ξ c))‖)
              (Real.continuousAt_log (norm_ne_zero_iff.mpr hφnz)) hφc.norm).neg
          convert hterm_c.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))) using 1; ext x; simp
      have hev' : (fun x => (lK.map (fun c => -Real.log ‖(ξ x - ξ c) / (ξ x + star (ξ c))‖)).sum) =ᶠ[𝓝 z] u :=
        hev.mono fun x hx => by rw [hx, ← hlK]; rfl
      exact ((hsc lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)).congr hev').continuousWithinAt
    · by_cases hzcl : z ∈ closure U
      · obtain ⟨δ₀, h₂, hδ₀, _, hcd, _, hmax, _⟩ := hbdry_ext z ⟨⟨hzcl, by rwa [hU_open.interior_eq]⟩, hz⟩
        have hc : ContinuousAt (fun x => max (h₂ x) 0) z :=
          ((hcd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀))).max continuousAt_const)
        have hev' : (fun x => max (h₂ x) 0) =ᶠ[𝓝 z] u :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ₀)) fun x hx => (hmax x hx).symm
        exact (hc.congr hev').continuousWithinAt
      · have hev : u =ᶠ[𝓝 z] fun _ => 0 :=
          Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hzcl) (fun x hx => by dsimp [u]; rw [if_neg (fun hU => hx (subset_closure hU))])
        exact ((continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℝ)) z).congr hev.symm).continuousWithinAt

  have hpos_sub_U : ∀ z ∈ Metric.ball z₀ R, 0 < u z → z ∈ U := fun z _ hpos => by
    by_contra hnot; dsimp [u] at hpos; rw [if_neg hnot] at hpos; exact lt_irrefl 0 hpos

  have hloc_hol : ∀ z ∈ U ∩ Metric.ball z₀ R, ∃ ρ > 0, Metric.ball z ρ ⊆ U ∩ Metric.ball z₀ R ∧
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball z ρ) ∧ ∀ w ∈ Metric.ball z ρ, u w = (H w).re := by
    intro z ⟨hzU, hzB⟩
    obtain ⟨ρ, hρ, hbr⟩ := Metric.isOpen_iff.mp (hU_open.inter isOpen_ball) z ⟨hzU, hzB⟩
    have hex_c : ∀ c ∈ K, ∃ Lc : ℂ → ℂ, DifferentiableOn ℂ Lc (Metric.ball z ρ) ∧
        ∀ w ∈ Metric.ball z ρ, (Lc w).re = -Real.log ‖(ξ w - ξ c) / (ξ w + star (ξ c))‖ := by
      intro c hc
      have hcU := hK_sub c hc
      let φc : ℂ → ℂ := fun w => (ξ w - ξ c) / (ξ w + star (ξ c))
      have hden : ∀ w ∈ Metric.ball z ρ, ξ w + star (ξ c) ≠ 0 := fun w hw h0 => by
        have := congrArg Complex.re h0; simp at this
        linarith [show 0 < (ξ w).re from hξ_bij.mapsTo (hbr hw).1, show 0 < (ξ c).re from hξ_bij.mapsTo hcU]
      have hnz : ∀ w ∈ Metric.ball z ρ, φc w ≠ 0 := fun w hw =>
        div_ne_zero (sub_ne_zero.mpr fun h0 => hK_disj c hc ((hξ_bij.injOn (hbr hw).1 hcU h0) ▸ (hbr hw).2)) (hden w hw)
      have hφd : DifferentiableOn ℂ φc (Metric.ball z ρ) :=
        ((hξ_diff.mono (hbr.trans Set.inter_subset_left)).sub (differentiableOn_const _)).div
          ((hξ_diff.mono (hbr.trans Set.inter_subset_left)).add (differentiableOn_const _)) hden
      obtain ⟨L0, hL0d, _, hL0e⟩ := exists_holomorphic_log_on_ball hρ (mem_ball_self hρ) hφd hnz (Complex.exp_log (hnz z (mem_ball_self hρ)))
      refine ⟨fun w => -L0 w, hL0d.neg, fun w hw => ?_⟩
      have h1 := congrArg norm (hL0e w hw); rw [Complex.norm_exp] at h1; rw [Complex.neg_re, ← h1, Real.log_exp]
    obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
    let L_of : ℂ → ℂ → ℂ := fun c w => if hc : c ∈ K then (hex_c c hc).choose w else 0
    refine ⟨ρ, hρ, hbr, fun w => (lK.map (fun c => L_of c w)).sum, ?_, fun w hw => ?_⟩
    · have hd : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) → DifferentiableOn ℂ (fun w => (l.map (fun c => L_of c w)).sum) (Metric.ball z ρ) := by
        intro l hl; induction l with
        | nil => simpa using differentiableOn_const (0 : ℂ)
        | cons c cs ih =>
          have hcK := hl c List.mem_cons_self
          have h1 : DifferentiableOn ℂ (L_of c) (Metric.ball z ρ) := by dsimp [L_of]; simp only [dif_pos hcK]; exact (hex_c c hcK).choose_spec.1
          have hsum_d : DifferentiableOn ℂ (fun w => L_of c w + (cs.map (fun c => L_of c w)).sum) (Metric.ball z ρ) :=
            h1.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc')))
          simpa only [List.map_cons, List.sum_cons] using hsum_d
      exact hd lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)
    · have hre : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
          ((l.map (fun c => L_of c w)).sum).re = (l.map (fun c => -Real.log ‖(ξ w - ξ c) / (ξ w + star (ξ c))‖)).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons c cs ih =>
          have hcK := hl c List.mem_cons_self
          simp only [List.map_cons, List.sum_cons, Complex.add_re, ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))]
          congr 1; dsimp [L_of]; rw [dif_pos hcK]; exact (hex_c c hcK).choose_spec.2 w hw
      rw [hre lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)]
      dsimp [u]; rw [if_pos (hbr hw).1, ← hlK]; rfl
  refine
    { nonneg := hu_nn
      continuousOn := hu_cont
      grad_bounded := fun r' hr'0 hr'R => by

        have hloc_bd : ∀ z ∈ Metric.closedBall z₀ r', ∃ ρ > 0, ∃ L : ℝ, 0 ≤ L ∧
            ∀ w ∈ Metric.ball z ρ, 0 < u w → gradSqReal u w ≤ L ^ 2 := by
          intro z hz
          have hzB : z ∈ Metric.ball z₀ R := closedBall_subset_ball hr'R hz
          by_cases hzU : z ∈ U
          · obtain ⟨ρ, hρ, _, H, hHd, hHre⟩ := hloc_hol z ⟨hzU, hzB⟩
            obtain ⟨L, hL⟩ := (isCompact_closedBall z (ρ / 2)).exists_bound_of_continuousOn
              ((hHd.analyticOnNhd isOpen_ball).deriv.continuousOn.mono (closedBall_subset_ball (half_lt_self hρ)))
            refine ⟨ρ / 2, half_pos hρ, max L 0, le_max_right _ _, fun w hw _ => ?_⟩
            have hev : u =ᶠ[𝓝 w] fun x => (H x).re :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.ball_subset_ball (half_lt_self hρ).le hw)) hHre
            have hgsq : gradSqReal u w = gradSqReal (fun x => (H x).re) w := by
              simp [gradSqReal, partialX, partialY, hev.fderiv_eq]
            rw [hgsq, ((re_holomorphic_grad_and_laplacian isOpen_ball hHd).2 w (Metric.ball_subset_ball (half_lt_self hρ).le hw)).2.2.1]
            exact pow_le_pow_left₀ (norm_nonneg _) ((hL w (ball_subset_closedBall hw)).trans (le_max_left L 0)) 2
          · by_cases hzcl : z ∈ closure U
            · obtain ⟨δ₀, h₂, hδ₀, _, hcd, _, hmax, _⟩ := hbdry_ext z ⟨⟨hzcl, by rwa [hU_open.interior_eq]⟩, hzB⟩
              have hcont_fd : ContinuousOn (fderiv ℝ h₂) (Metric.closedBall z (δ₀ / 2)) :=
                (hcd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono (closedBall_subset_ball (half_lt_self hδ₀))
              obtain ⟨L1, hL1⟩ := (isCompact_closedBall z (δ₀ / 2)).exists_bound_of_continuousOn
                (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hcont_fd))
              obtain ⟨L2, hL2⟩ := (isCompact_closedBall z (δ₀ / 2)).exists_bound_of_continuousOn
                (((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hcont_fd))
              let L : ℝ := max L1 0 + max L2 0
              refine ⟨δ₀ / 2, half_pos hδ₀, L, by dsimp [L]; positivity, fun w hw hwpos => ?_⟩
              have hw_b : w ∈ Metric.ball z δ₀ := Metric.ball_subset_ball (half_lt_self hδ₀).le hw
              have hh2_pos : 0 < h₂ w := by rw [hmax w hw_b] at hwpos; exact lt_max_iff.mp hwpos |>.resolve_right (lt_irrefl 0)
              have hopen_p : IsOpen (Metric.ball z δ₀ ∩ h₂ ⁻¹' Set.Ioi 0) :=
                hcd.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Ioi
              have hev : u =ᶠ[𝓝 w] h₂ := Filter.eventually_of_mem (hopen_p.mem_nhds ⟨hw_b, hh2_pos⟩)
                (fun x hx => by rw [hmax x hx.1, max_eq_left (Set.mem_Ioi.mp hx.2).le])
              have hgsq : gradSqReal u w = gradSqReal h₂ w := by simp [gradSqReal, partialX, partialY, hev.fderiv_eq]
              rw [hgsq]; unfold gradSqReal partialX partialY
              have h1 : |fderiv ℝ h₂ w 1| ≤ max L1 0 := (hL1 w (ball_subset_closedBall hw)).trans (le_max_left _ _)
              have h2 : |fderiv ℝ h₂ w Complex.I| ≤ max L2 0 := (hL2 w (ball_subset_closedBall hw)).trans (le_max_left _ _)
              have h1sq : (fderiv ℝ h₂ w 1) ^ 2 ≤ (max L1 0) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              have h2sq : (fderiv ℝ h₂ w Complex.I) ^ 2 ≤ (max L2 0) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
              dsimp [L]; nlinarith [le_max_right L1 0, le_max_right L2 0]
            · obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hzcl
              refine ⟨ρ, hρ, 0, le_rfl, fun w hw hwpos => ?_⟩
              have : w ∉ U := fun hU => hb hw (subset_closure hU)
              dsimp [u] at hwpos; rw [if_neg this] at hwpos; exact absurd hwpos (lt_irrefl 0)
        choose ρ_z hρz L_z hLz0 hLz using fun z : Metric.closedBall z₀ r' => hloc_bd z.1 z.2
        have hcov : Metric.closedBall z₀ r' ⊆ ⋃ z : Metric.closedBall z₀ r', Metric.ball z.1 (ρ_z z) :=
          fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hρz ⟨z, hz⟩)⟩
        obtain ⟨F, hF⟩ := (isCompact_closedBall z₀ r').elim_finite_subcover
          (fun z : Metric.closedBall z₀ r' => Metric.ball z.1 (ρ_z z)) (fun _ => isOpen_ball) hcov
        let L_max : ℝ := F.sup' (by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have := hF (mem_closedBall_self hr'0.le); simp [hempty] at this) L_z
        refine ⟨L_max, ?_, fun w hw hwpos => ?_⟩
        · obtain ⟨z, hzF⟩ := (by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have := hF (mem_closedBall_self hr'0.le); simp [hempty] at this : F.Nonempty)
          exact le_trans (hLz0 z) (Finset.le_sup' L_z hzF)
        · rcases mem_iUnion₂.mp (hF hw) with ⟨z, hzF, hwz⟩
          exact (hLz z w hwz hwpos).trans (pow_le_pow_left₀ (hLz0 z) (Finset.le_sup' L_z hzF) 2)
      contDiffOn_pos := by
        intro z ⟨hzB, hzpos⟩
        obtain ⟨ρ, hρ, hbr, H, hHd, hHre⟩ := hloc_hol z ⟨hpos_sub_U z hzB hzpos, hzB⟩
        have hcd := (re_holomorphic_grad_and_laplacian isOpen_ball hHd).1
        exact ((hcd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) hHre)).contDiffWithinAt
      laplacian_nonneg_pos := fun z hzB hzpos => by
        obtain ⟨ρ, hρ, _, H, hHd, hHre⟩ := hloc_hol z ⟨hpos_sub_U z hzB hzpos, hzB⟩
        have hpx_ev : partialX u =ᶠ[𝓝 z] partialX (fun x => (H x).re) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) (fun w hw => by
            have hev : u =ᶠ[𝓝 w] fun x => (H x).re := Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hHre
            simp [partialX, hev.fderiv_eq])
        have hpy_ev : partialY u =ᶠ[𝓝 z] partialY (fun x => (H x).re) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) (fun w hw => by
            have hev : u =ᶠ[𝓝 w] fun x => (H x).re := Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hHre
            simp [partialY, hev.fderiv_eq])
        have hlap : laplacianReal u z = laplacianReal (fun x => (H x).re) z := by
          simp [laplacianReal, partialX, partialY, hpx_ev.fderiv_eq, hpy_ev.fderiv_eq]
        rw [hlap, ((re_holomorphic_grad_and_laplacian isOpen_ball hHd).2 z (mem_ball_self hρ)).2.2.2] }

end DualSmale.Step5a
end
