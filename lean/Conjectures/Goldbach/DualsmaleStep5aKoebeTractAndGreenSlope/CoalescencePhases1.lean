import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF4
import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.CoalescenceCores
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

def coalescenceH (P_poly : ℂ[X]) (w e : ℂ) (t T : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℝ :=
  if z ∈ φ '' Metric.ball (0 : ℂ) 1 then
    let ξ : ℂ := (P_poly.eval z - w) / (t : ℂ)
    max (((e + ξ) / (e - ξ)).re - T) 0
  else 0

lemma closure_sheet_avoids_target_on_ball {P_poly : ℂ[X]} {w v e z_i : ℂ} {t R : ℝ}
    (ht : 0 < t) (hR : 0 < R) (he : ‖e‖ = 1) (hv : v = w + (t : ℂ) * e)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ ξ) = w + (t : ℂ) * ξ)
    (hend : Tendsto (fun s : ℝ => φ ((s : ℂ) * e)) (𝓝[<] 1) (𝓝 z_i))
    (hzi_far : 8 * R ≤ ‖z_i‖)
    (hnocrit : ∀ c ∈ Metric.ball (0 : ℂ) (2 * R), P_poly.derivative.eval c = 0 → P_poly.eval c ≠ v)
    {z : ℂ} (hz_cl : z ∈ closure (φ '' Metric.ball (0 : ℂ) 1))
    (hz_ball : z ∈ Metric.ball (0 : ℂ) (2 * R)) :
    P_poly.eval z ≠ v := by
  intro hPz
  have hP'_ne : P_poly.derivative.eval z ≠ 0 := fun h0 => hnocrit z hz_ball h0 hPz
  have hsd : HasStrictDerivAt (fun u : ℂ => P_poly.eval u) (P_poly.derivative.eval z) z :=
    P_poly.hasStrictDerivAt z
  let hsf := hsd.hasStrictFDerivAt_equiv hP'_ne
  let loc := hsf.toOpenPartialHomeomorph (fun u => P_poly.eval u)
  have hz_src : z ∈ loc.source := hsf.mem_toOpenPartialHomeomorph_source
  have hv_tgt : v ∈ loc.target := by rw [← hPz]; exact loc.map_source hz_src
  obtain ⟨ε, hε, hball_tgt⟩ := Metric.isOpen_iff.mp loc.open_target v hv_tgt

  let W : Set ℂ := loc.source ∩ (fun u => P_poly.eval u) ⁻¹' Metric.ball v ε
  have hW_open : IsOpen W := loc.open_source.inter (isOpen_ball.preimage P_poly.continuous)
  have hz_W : z ∈ W := ⟨hz_src, by simp [hPz, mem_ball_self hε]⟩
  obtain ⟨z', ⟨hz'_src, hz'_Pball⟩, ⟨ξ', hξ', rfl⟩⟩ := mem_closure_iff.mp hz_cl W hW_open hz_W

  let D : Set ℂ := Metric.ball w t ∩ Metric.ball v ε
  have hD_open : IsOpen D := isOpen_ball.inter isOpen_ball
  have hD_conn : IsPreconnected D := ((convex_ball w t).inter (convex_ball v ε)).isPreconnected
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let ψ : ℂ → ℂ := fun u => φ ((u - w) / (t : ℂ))
  have hD_maps_ball : MapsTo (fun u : ℂ => (u - w) / (t : ℂ)) D (Metric.ball 0 1) := by
    intro u hu
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_lt_one ht]
    simpa [mem_ball, dist_eq_norm] using hu.1
  have hψ_cont : ContinuousOn ψ D :=
    hφ.continuousOn.comp (((continuous_id.sub continuous_const).div_const (t : ℂ)).continuousOn) hD_maps_ball
  have hsymm_cont : ContinuousOn loc.symm D :=
    loc.continuousOn_symm.mono (fun u hu => hball_tgt hu.2)
  let u₀ : ℂ := w + (t : ℂ) * ξ'
  have hu₀_D : u₀ ∈ D := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]; dsimp [u₀]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have h1 : ‖ξ'‖ < 1 := mem_ball_zero_iff.mp hξ'
      nlinarith
    · simpa [u₀, ← hinv ξ' hξ'] using hz'_Pball
  have heq₀ : ψ u₀ = loc.symm u₀ := by
    have hψu : ψ u₀ = φ ξ' := by dsimp [ψ, u₀]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ht_ne]
    have hlu : loc.symm u₀ = φ ξ' := by
      have : u₀ = loc (φ ξ') := (hinv ξ' hξ').symm
      rw [this]; exact loc.left_inv hz'_src
    exact hψu.trans hlu.symm

  have hψ_P : ∀ u ∈ D, P_poly.eval (ψ u) = u := fun u hu => by
    dsimp [ψ]; rw [hinv _ (hD_maps_ball hu), mul_div_cancel₀ _ ht_ne, add_sub_cancel]
  have hopen_eq : IsOpen (D ∩ {u | ψ u = loc.symm u}) := by
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨huD, hueq⟩
    have hlu_src : loc.symm u ∈ loc.source := loc.map_target (hball_tgt huD.2)
    have hψ_ev : ∀ᶠ x in 𝓝 u, ψ x ∈ loc.source :=
      (hψ_cont.continuousAt (hD_open.mem_nhds huD)).tendsto.eventually
        (by rw [hueq]; exact loc.open_source.mem_nhds hlu_src)
    filter_upwards [hD_open.mem_nhds huD, hψ_ev] with x hxD hxψ_src
    refine ⟨hxD, ?_⟩
    have h1 : loc (ψ x) = x := hψ_P x hxD
    have h2 : loc.symm (loc (ψ x)) = ψ x := loc.left_inv hxψ_src
    rw [h1] at h2; exact h2.symm
  have hopen_ne : IsOpen (D ∩ {u | ψ u ≠ loc.symm u}) := by
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨huD, hune⟩
    have hcont : ContinuousAt (fun x => ψ x - loc.symm x) u :=
      (hψ_cont.continuousAt (hD_open.mem_nhds huD)).sub (hsymm_cont.continuousAt (hD_open.mem_nhds huD))
    filter_upwards [hD_open.mem_nhds huD, hcont.eventually_ne (sub_ne_zero.mpr hune)] with x hxD hxne
    exact ⟨hxD, sub_ne_zero.mp hxne⟩
  have heq_D : ∀ u ∈ D, ψ u = loc.symm u := by
    intro u hu
    by_contra hne
    have hcov : D ⊆ (D ∩ {x | ψ x = loc.symm x}) ∪ (D ∩ {x | ψ x ≠ loc.symm x}) :=
      fun x hx => by by_cases h : ψ x = loc.symm x <;> simp [hx, h]
    obtain ⟨x, _, ⟨_, hx1⟩, ⟨_, hx2⟩⟩ :=
      hD_conn _ _ hopen_eq hopen_ne hcov ⟨u₀, hu₀_D, hu₀_D, heq₀⟩ ⟨u, hu, hu, hne⟩
    exact hx2 hx1

  have hlim_z : Tendsto (fun s : ℝ => φ ((s : ℂ) * e)) (𝓝[<] 1) (𝓝 z) := by
    have hlin : Tendsto (fun s : ℝ => w + (t : ℂ) * ((s : ℂ) * e)) (𝓝[<] 1) (𝓝 v) := by
      have hc : Continuous (fun s : ℝ => w + (t : ℂ) * ((s : ℂ) * e)) := by fun_prop
      have ht1 : Tendsto (fun s : ℝ => w + (t : ℂ) * ((s : ℂ) * e)) (𝓝[<] (1 : ℝ)) (𝓝 (w + (t : ℂ) * (((1 : ℝ) : ℂ) * e))) :=
        (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      rw [Complex.ofReal_one, one_mul, ← hv] at ht1
      exact ht1
    have hloc_z : loc.symm v = z := by rw [← hPz]; exact loc.left_inv hz_src
    have hsymm_t : Tendsto loc.symm (𝓝 v) (𝓝 z) := by
      rw [← hloc_z]; exact (loc.continuousOn_symm.continuousAt (loc.open_target.mem_nhds hv_tgt)).tendsto
    have hlim_symm : Tendsto (fun s : ℝ => loc.symm (w + (t : ℂ) * ((s : ℂ) * e))) (𝓝[<] 1) (𝓝 z) :=
      hsymm_t.comp hlin
    refine hlim_symm.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - ε / t) < 1 from max_lt zero_lt_one (by linarith [div_pos hε ht]))] with s hs
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs.1
    have hs1 : s < 1 := hs.2
    have h1ms : 1 - s < ε / t := by linarith [lt_of_le_of_lt (le_max_right _ _) hs.1]
    have hu_D : w + (t : ℂ) * ((s : ℂ) * e) ∈ D := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le,
          Real.norm_of_nonneg hs0.le, he, mul_one]
        nlinarith
      · rw [mem_ball, dist_eq_norm, hv]
        have hsub : w + (t : ℂ) * ((s : ℂ) * e) - (w + (t : ℂ) * e) = -((t : ℂ) * (((1 - s : ℝ) : ℂ) * e)) := by
          push_cast; ring
        rw [hsub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by linarith), he, mul_one]
        exact (lt_div_iff₀ ht).mp h1ms |> fun h => by linarith
    have heq := heq_D _ hu_D
    dsimp [ψ] at heq
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ht_ne] at heq
    exact heq.symm
  have hz_eq : z = z_i := tendsto_nhds_unique hlim_z hend
  have hz_lt : ‖z‖ < 2 * R := mem_ball_zero_iff.mp hz_ball
  rw [hz_eq] at hz_lt
  linarith

theorem isSubharmonicPhase_coalescenceH {P_poly : ℂ[X]} {w v e z_i : ℂ} {t R T : ℝ}
    (ht : 0 < t) (hR : 0 < R) (hT : 0 < T) (he : ‖e‖ = 1) (hv : v = w + (t : ℂ) * e)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hinj : InjOn φ (Metric.ball 0 1))
    (hinv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ ξ) = w + (t : ℂ) * ξ)
    (hend : Tendsto (fun s : ℝ => φ ((s : ℂ) * e)) (𝓝[<] 1) (𝓝 z_i))
    (hzi_far : 8 * R ≤ ‖z_i‖)
    (hnocrit : ∀ c ∈ Metric.ball (0 : ℂ) (2 * R), P_poly.derivative.eval c = 0 → P_poly.eval c ≠ v) :
    IsSubharmonicPhase (coalescenceH P_poly w e t T φ) 0 (2 * R) := by
  let U : Set ℂ := φ '' Metric.ball (0 : ℂ) 1
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'

  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨ξ, hξ, rfl⟩
    have hdφ : deriv φ ξ ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hφ hinj ξ hξ
    have hsd : HasStrictDerivAt φ (deriv φ ξ) ξ :=
      (hφ.analyticAt (isOpen_ball.mem_nhds hξ)).hasStrictDerivAt
    let hsf := hsd.hasStrictFDerivAt_equiv hdφ
    let loc := hsf.toOpenPartialHomeomorph φ
    have hξ_src : ξ ∈ loc.source := hsf.mem_toOpenPartialHomeomorph_source
    have hsub_open : IsOpen (loc.source ∩ Metric.ball (0 : ℂ) 1) := loc.open_source.inter isOpen_ball
    have himg_open : IsOpen (loc '' (loc.source ∩ Metric.ball (0 : ℂ) 1)) :=
      loc.isOpen_image_of_subset_source hsub_open Set.inter_subset_left
    have hmem : φ ξ ∈ loc '' (loc.source ∩ Metric.ball (0 : ℂ) 1) := ⟨ξ, ⟨hξ_src, hξ⟩, rfl⟩
    exact Filter.mem_of_superset (himg_open.mem_nhds hmem) (fun y ⟨u, hu, huy⟩ => ⟨u, hu.2, huy⟩)

  have hzero_outside : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), z ∉ U →
      ∀ᶠ y in 𝓝 z, coalescenceH P_poly w e t T φ y = 0 := by
    intro z hzB hzU
    by_cases hcl : z ∈ closure U
    ·
      have hPz_ne_v : P_poly.eval z ≠ v :=
        closure_sheet_avoids_target_on_ball ht hR he hv hφ hinv hend hzi_far hnocrit hcl hzB
      have hnorm_ge : t ≤ ‖P_poly.eval z - w‖ := by
        by_contra hlt; push_neg at hlt
        set ξ : ℂ := (P_poly.eval z - w) / (t : ℂ)
        have hξB : ξ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]; dsimp [ξ]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_lt_one ht]; exact hlt

        rw [mem_closure_iff_seq_limit] at hcl
        rcases hcl with ⟨u, huU, hulim⟩
        choose ξs hξs hu_eq using fun n => huU n
        have hξ_lim : Tendsto ξs atTop (𝓝 ξ) := by
          have h1 : Tendsto (fun n => (P_poly.eval (u n) - w) / (t : ℂ)) atTop (𝓝 ξ) :=
            (((P_poly.continuous.tendsto z).comp hulim).sub tendsto_const_nhds).div_const (t : ℂ)
          refine h1.congr fun n => ?_
          rw [← hu_eq n, hinv _ (hξs n), add_sub_cancel_left, mul_div_cancel_left₀ _ ht_ne]
        have hφ_lim : Tendsto (fun n => φ (ξs n)) atTop (𝓝 (φ ξ)) :=
          (hφ.continuousOn.continuousAt (isOpen_ball.mem_nhds hξB)).tendsto.comp hξ_lim
        have hφ_lim' : Tendsto u atTop (𝓝 (φ ξ)) := hφ_lim.congr hu_eq
        have hz_eq : z = φ ξ := tendsto_nhds_unique hulim hφ_lim'
        exact hzU ⟨ξ, hξB, hz_eq.symm⟩
      have hnorm_le : ‖P_poly.eval z - w‖ ≤ t := by
        rw [mem_closure_iff_seq_limit] at hcl
        rcases hcl with ⟨u, huU, hulim⟩
        have hlim : Tendsto (fun n => ‖P_poly.eval (u n) - w‖) atTop (𝓝 ‖P_poly.eval z - w‖) :=
          ((continuous_norm.comp (P_poly.continuous.sub continuous_const)).tendsto z).comp hulim
        refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
        rcases huU n with ⟨ξ, hξ, hφξ⟩
        rw [← hφξ, hinv ξ hξ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ; nlinarith
      have hnorm_eq : ‖P_poly.eval z - w‖ = t := le_antisymm hnorm_le hnorm_ge
      set ξz : ℂ := (P_poly.eval z - w) / (t : ℂ)
      have hξz_norm : ‖ξz‖ = 1 := by
        dsimp [ξz]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, hnorm_eq, div_self ht.ne']
      have he_ne_ξz : e - ξz ≠ 0 := by
        intro h0; apply hPz_ne_v
        have h1 : ξz = e := (sub_eq_zero.mp h0).symm
        dsimp [ξz] at h1
        have h2 : P_poly.eval z - w = (t : ℂ) * e := by
          have := (div_eq_iff ht_ne).mp h1; linear_combination this
        rw [hv]; linear_combination h2

      let G : ℂ → ℝ := fun y =>
        let ξ := (P_poly.eval y - w) / (t : ℂ)
        ((e + ξ) / (e - ξ)).re
      have hGz : G z = 0 := by
        dsimp [G]; change ((e + ξz) / (e - ξz)).re = 0
        rw [cayley_poisson_re_eq he he_ne_ξz, hξz_norm]; simp
      have hG_cont : ContinuousAt G z := by
        have hξc : ContinuousAt (fun y => (P_poly.eval y - w) / (t : ℂ)) z :=
          ((P_poly.continuous.continuousAt).sub continuousAt_const).div_const (t : ℂ)
        exact Complex.continuous_re.continuousAt.comp
          ((continuousAt_const.add hξc).div (continuousAt_const.sub hξc) he_ne_ξz)
      filter_upwards [hG_cont.tendsto.eventually (Iio_mem_nhds (hGz.symm ▸ hT))] with y hy
      dsimp [coalescenceH]
      split_ifs with hyU
      · exact max_eq_right (by linarith)
      · rfl
    ·
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
      dsimp [coalescenceH]
      rw [if_neg (fun hyU => hy (subset_closure hyU))]

  let K : ℂ → ℂ := fun z =>
    let ξ := (P_poly.eval z - w) / (t : ℂ)
    (e + ξ) / (e - ξ) - (T : ℂ)
  have hK_den : ∀ z ∈ U, e - (P_poly.eval z - w) / (t : ℂ) ≠ 0 := by
    rintro z ⟨ξ, hξ, rfl⟩
    rw [hinv ξ hξ, add_sub_cancel_left, mul_div_cancel_left₀ _ ht_ne]
    intro h0; have : ξ = e := (sub_eq_zero.mp h0).symm
    have h1 : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
    rw [this, he] at h1; exact lt_irrefl 1 h1
  have hK_diff : DifferentiableOn ℂ K U := by
    have hξd : DifferentiableOn ℂ (fun z => (P_poly.eval z - w) / (t : ℂ)) U :=
      ((P_poly.differentiable.differentiableOn).sub (differentiableOn_const w)).div_const (t : ℂ)
    exact (((differentiableOn_const e).add hξd).div ((differentiableOn_const e).sub hξd) hK_den).sub
      (differentiableOn_const (T : ℂ))
  have hH_on_U : ∀ z ∈ U, coalescenceH P_poly w e t T φ z = max (K z).re 0 := fun z hz => by
    dsimp [coalescenceH, K]; rw [if_pos hz]

  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z _; dsimp [coalescenceH]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  · intro z hz
    by_cases hzU : z ∈ U
    · have hcont_at : ContinuousAt (fun y => max (K y).re 0) z :=
        (Complex.continuous_re.continuousAt.comp (hK_diff.continuousOn.continuousAt (hU_open.mem_nhds hzU))).max continuousAt_const
      exact (hcont_at.congr (Filter.eventually_of_mem (hU_open.mem_nhds hzU) (fun y hy => (hH_on_U y hy).symm))).continuousWithinAt
    · exact ((continuousAt_const (y := (0 : ℝ))).congr
        ((hzero_outside z hz hzU).mono fun y hy => hy.symm)).continuousWithinAt
  ·
    intro r hr0 hr2R
    let S : Set ℂ := closure {z ∈ Metric.ball (0 : ℂ) (2 * R) | 0 < coalescenceH P_poly w e t T φ z} ∩
      Metric.closedBall (0 : ℂ) r
    have hS_comp : IsCompact S := (isCompact_closedBall 0 r).of_isClosed_subset
      (isClosed_closure.inter isClosed_closedBall) Set.inter_subset_right
    have hS_sub_U : S ⊆ U := by
      rintro z ⟨hzcl, hzcb⟩
      by_contra hzU
      have h0ev := hzero_outside z (closedBall_subset_ball hr2R hzcb) hzU
      obtain ⟨u, hu_0, hu_pos⟩ := Filter.frequently_iff.mp
        (mem_closure_iff_frequently.mp hzcl) h0ev

      have hu_0' : coalescenceH P_poly w e t T φ u = 0 := hu_0
      linarith [hu_pos.2]
    by_cases hSne : S.Nonempty
    · obtain ⟨zM, _, hzM⟩ := hS_comp.exists_isMaxOn hSne
        (continuous_norm.comp_continuousOn ((hK_diff.analyticOnNhd hU_open).deriv.continuousOn.mono hS_sub_U))
      refine ⟨‖deriv K zM‖, norm_nonneg _, fun z hzcb hzpos => ?_⟩
      have hzS : z ∈ S := ⟨subset_closure ⟨closedBall_subset_ball hr2R hzcb, hzpos⟩, hzcb⟩
      have hzU : z ∈ U := hS_sub_U hzS

      have hKpos : 0 < (K z).re := by rw [hH_on_U z hzU] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
      have hev_eq : coalescenceH P_poly w e t T φ =ᶠ[𝓝 z] fun y => (K y).re := by
        have hpos_ev := (Complex.continuous_re.continuousAt.comp
          (hK_diff.continuousOn.continuousAt (hU_open.mem_nhds hzU))).tendsto.eventually (Ioi_mem_nhds hKpos)
        filter_upwards [hU_open.mem_nhds hzU, hpos_ev] with y hyU hypos
        dsimp only [Function.comp_def] at hypos
        rw [hH_on_U y hyU, max_eq_left hypos.le]
      have hgrad_eq : gradSqReal (coalescenceH P_poly w e t T φ) z = gradSqReal (fun y => (K y).re) z := by
        unfold gradSqReal partialX partialY
        rw [hev_eq.fderiv_eq]
      rw [hgrad_eq, ((re_holomorphic_grad_and_laplacian hU_open hK_diff).2 z hzU).2.2.1]
      exact pow_le_pow_left₀ (norm_nonneg _) (hzM hzS) 2
    · refine ⟨0, le_rfl, fun z hzcb hzpos => ?_⟩
      exfalso; exact hSne ⟨z, subset_closure ⟨closedBall_subset_ball hr2R hzcb, hzpos⟩, hzcb⟩
  ·
    intro z ⟨hzB, hzpos⟩
    have hzU : z ∈ U := by
      by_contra hnot; dsimp [coalescenceH] at hzpos; rw [if_neg hnot] at hzpos; exact lt_irrefl 0 hzpos
    have hKpos : 0 < (K z).re := by rw [hH_on_U z hzU] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
    have hev_eq : coalescenceH P_poly w e t T φ =ᶠ[𝓝 z] fun y => (K y).re := by
      have hpos_ev := (Complex.continuous_re.continuousAt.comp
        (hK_diff.continuousOn.continuousAt (hU_open.mem_nhds hzU))).tendsto.eventually (Ioi_mem_nhds hKpos)
      filter_upwards [hU_open.mem_nhds hzU, hpos_ev] with y hyU hypos
      dsimp only [Function.comp_def] at hypos
      rw [hH_on_U y hyU, max_eq_left hypos.le]
    have hcd : ContDiffAt ℝ 2 (fun y => (K y).re) z :=
      Complex.reCLM.contDiff.contDiffAt.comp z
        (((hK_diff.analyticAt (hU_open.mem_nhds hzU)).contDiffAt.restrict_scalars ℝ).of_le le_top)
    exact (hcd.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  ·
    intro z hzB hzpos
    have hzU : z ∈ U := by
      by_contra hnot; dsimp [coalescenceH] at hzpos; rw [if_neg hnot] at hzpos; exact lt_irrefl 0 hzpos
    have hKpos : 0 < (K z).re := by rw [hH_on_U z hzU] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
    have hev_eq : coalescenceH P_poly w e t T φ =ᶠ[𝓝 z] fun y => (K y).re := by
      have hpos_ev := (Complex.continuous_re.continuousAt.comp
        (hK_diff.continuousOn.continuousAt (hU_open.mem_nhds hzU))).tendsto.eventually (Ioi_mem_nhds hKpos)
      filter_upwards [hU_open.mem_nhds hzU, hpos_ev] with y hyU hypos
      dsimp only [Function.comp_def] at hypos
      rw [hH_on_U y hyU, max_eq_left hypos.le]
    have hlap_eq : laplacianReal (coalescenceH P_poly w e t T φ) z = laplacianReal (fun y => (K y).re) z := by
      unfold laplacianReal partialX partialY
      have hev_fx : (fun u => fderiv ℝ (coalescenceH P_poly w e t T φ) u 1) =ᶠ[𝓝 z]
          fun u => fderiv ℝ (fun y => (K y).re) u 1 :=
        (hev_eq.eventuallyEq_nhds).mono fun u hu => by dsimp only; rw [hu.fderiv_eq]
      have hev_fy : (fun u => fderiv ℝ (coalescenceH P_poly w e t T φ) u Complex.I) =ᶠ[𝓝 z]
          fun u => fderiv ℝ (fun y => (K y).re) u Complex.I :=
        (hev_eq.eventuallyEq_nhds).mono fun u hu => by dsimp only; rw [hu.fderiv_eq]
      rw [hev_fx.fderiv_eq, hev_fy.fderiv_eq]
    rw [hlap_eq, ((re_holomorphic_grad_and_laplacian hU_open hK_diff).2 z hzU).2.2.2]

def switchingPhaseN (P_poly : ℂ[X]) (v : ℂ) (h M : ℝ) (z : ℂ) : ℝ :=
  let Q : ℂ := P_poly.derivative.eval z
  let X : ℂ := P_poly.eval z - z * Q
  let Z : ℂ := Q / (h : ℂ)
  let u : ℝ := -Real.log ‖Z‖
  let S : ℝ :=
    Real.exp ((X - v).re / (5 * M)) + Real.exp (-(X - v).re / (5 * M)) +
    Real.exp ((X - v).im / (5 * M)) + Real.exp (-(X - v).im / (5 * M))
  if ‖Z‖ < 1 then max (u - (u + 1 - ‖Z‖) / 32 * S) 0 else 0

private lemma laplacianReal_mul {U : Set ℂ} (hU : IsOpen U) {A B : ℂ → ℝ}
    (hA : ContDiffOn ℝ 2 A U) (hB : ContDiffOn ℝ 2 B U) {z : ℂ} (hz : z ∈ U) :
    laplacianReal (fun w => A w * B w) z =
      laplacianReal A z * B z +
      2 * (partialX A z * partialX B z + partialY A z * partialY B z) +
      A z * laplacianReal B z := by
  have h_dir : ∀ v : ℂ,
      (fun w => fderiv ℝ (fun x => A x * B x) w v) =ᶠ[𝓝 z]
        fun w => fderiv ℝ A w v * B w + A w * fderiv ℝ B w v := fun v => by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hAd := (hA.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hBd := (hB.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num) |>.hasFDerivAt
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hAd.mul hBd).fderiv
    simpa [Pi.mul_def, mul_comm, add_comm] using this
  have h2_dir : ∀ v : ℂ,
      fderiv ℝ (fun w => fderiv ℝ (fun x => A x * B x) w v) z v =
        fderiv ℝ (fun w => fderiv ℝ A w v) z v * B z +
        2 * (fderiv ℝ A z v * fderiv ℝ B z v) +
        A z * fderiv ℝ (fun w => fderiv ℝ B w v) z v := fun v => by
    rw [(h_dir v).fderiv_eq]
    have hA1 : ContDiffAt ℝ 1 (fun w => fderiv ℝ A w v) z :=
      ((hA.contDiffAt (hU.mem_nhds hz)).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hB1 : ContDiffAt ℝ 1 (fun w => fderiv ℝ B w v) z :=
      ((hB.contDiffAt (hU.mem_nhds hz)).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hAd := (hA.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hBd := (hB.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hA1d := (hA1.differentiableAt (by norm_num)).hasFDerivAt
    have hB1d := (hB1.differentiableAt (by norm_num)).hasFDerivAt
    have hsum : HasFDerivAt (fun w => fderiv ℝ A w v * B w + A w * fderiv ℝ B w v) _ z :=
      (hA1d.mul hBd).add (hAd.mul hB1d)
    rw [hsum.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  unfold laplacianReal partialX partialY
  linarith [h2_dir 1, h2_dir Complex.I]

private lemma exp_re_holo_grad_laplacian {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) :
    ContDiffOn ℝ 2 (fun z => Real.exp ((g z).re)) U ∧
    ∀ z ∈ U,
      partialX (fun w => Real.exp ((g w).re)) z = Real.exp ((g z).re) * (deriv g z).re ∧
      partialY (fun w => Real.exp ((g w).re)) z = Real.exp ((g z).re) * (-(deriv g z).im) ∧
      laplacianReal (fun w => Real.exp ((g w).re)) z = Real.exp ((g z).re) * ‖deriv g z‖ ^ 2 := by
  have hgre_cd : ContDiffOn ℝ 2 (fun z => (g z).re) U := fun z hz =>
    (Complex.reCLM.contDiff.contDiffAt.comp z
      (((hg.analyticAt (hU.mem_nhds hz)).contDiffAt.restrict_scalars ℝ).of_le le_top)).contDiffWithinAt
  have hA_cd : ContDiffOn ℝ 2 (fun z => Real.exp ((g z).re)) U :=
    Real.contDiff_exp.comp_contDiffOn hgre_cd
  refine ⟨hA_cd, fun z hz => ?_⟩
  have h1 : ∀ w ∈ U, partialX (fun x => Real.exp ((g x).re)) w = Real.exp ((g w).re) * (deriv g w).re ∧
      partialY (fun x => Real.exp ((g x).re)) w = Real.exp ((g w).re) * (-(deriv g w).im) := fun w hw => by
    have hgd := ((hgre_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := (Real.hasDerivAt_exp ((g w).re)).comp_hasFDerivAt w hgd
    have hre := (re_holomorphic_grad_and_laplacian hU hg).2 w hw
    constructor
    · change fderiv ℝ (Real.exp ∘ fun x => (g x).re) w 1 = _
      rw [hcomp.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      have h1 := hre.1; unfold partialX at h1; rw [h1]
    · change fderiv ℝ (Real.exp ∘ fun x => (g x).re) w Complex.I = _
      rw [hcomp.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      have h2 := hre.2.1; unfold partialY at h2; rw [h2]
  have hpx_eq : partialX (fun x => Real.exp ((g x).re)) =ᶠ[𝓝 z] fun w => Real.exp ((g w).re) * (deriv g w).re :=
    Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (h1 w hw).1)
  have hpy_eq : partialY (fun x => Real.exp ((g x).re)) =ᶠ[𝓝 z] fun w => Real.exp ((g w).re) * (-(deriv g w).im) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (h1 w hw).2)
  have hdg : DifferentiableOn ℂ (deriv g) U := (hg.analyticOnNhd hU).deriv.differentiableOn
  have hdg_re := (re_holomorphic_grad_and_laplacian hU hdg).2 z hz
  have hdg_im_neg : partialY (fun w => -(deriv g w).im) z = -(deriv (deriv g) z).re := by

    have hIH : DifferentiableOn ℂ (fun w => Complex.I * deriv g w) U := (differentiableOn_const _).mul hdg
    have hcongr : (fun w => -(deriv g w).im) = fun w => (Complex.I * deriv g w).re := by ext w; simp
    rw [hcongr, ((re_holomorphic_grad_and_laplacian hU hIH).2 z hz).2.1]
    have hd : deriv (fun w => Complex.I * deriv g w) z = Complex.I * deriv (deriv g) z :=
      (((hdg.differentiableAt (hU.mem_nhds hz)).hasDerivAt).const_mul Complex.I).deriv
    rw [hd]; simp
  have hA_d := ((hA_cd.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hre_d : HasFDerivAt (fun w => (deriv g w).re) (fderiv ℝ (fun w => (deriv g w).re) z) z :=
    (Complex.reCLM.differentiable.differentiableAt.comp z
      ((hdg.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ)).hasFDerivAt
  have him_d : HasFDerivAt (fun w => -(deriv g w).im) (fderiv ℝ (fun w => -(deriv g w).im) z) z :=
    ((Complex.imCLM.differentiable.differentiableAt.comp z
      ((hdg.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ)).neg).hasFDerivAt
  have hxx : partialX (partialX (fun x => Real.exp ((g x).re))) z =
      Real.exp ((g z).re) * (deriv g z).re ^ 2 + Real.exp ((g z).re) * (deriv (deriv g) z).re := by
    change fderiv ℝ (partialX (fun x => Real.exp ((g x).re))) z 1 = _
    have hprod : HasFDerivAt (fun w => Real.exp ((g w).re) * (deriv g w).re) _ z := hA_d.mul hre_d
    rw [hpx_eq.fderiv_eq, hprod.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hpxz := (h1 z hz).1; unfold partialX at hpxz
    have hdx := hdg_re.1; unfold partialX at hdx
    rw [hpxz, hdx]; ring
  have hyy : partialY (partialY (fun x => Real.exp ((g x).re))) z =
      Real.exp ((g z).re) * (deriv g z).im ^ 2 - Real.exp ((g z).re) * (deriv (deriv g) z).re := by
    change fderiv ℝ (partialY (fun x => Real.exp ((g x).re))) z Complex.I = _
    have hprod : HasFDerivAt (fun w => Real.exp ((g w).re) * (-(deriv g w).im)) _ z := hA_d.mul him_d
    rw [hpy_eq.fderiv_eq, hprod.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hpyz := (h1 z hz).2; unfold partialY at hpyz
    unfold partialY at hdg_im_neg
    rw [hpyz, hdg_im_neg]; ring
  refine ⟨(h1 z hz).1, (h1 z hz).2, ?_⟩
  unfold laplacianReal
  rw [hxx, hyy]
  have hnsq : (deriv g z).re ^ 2 + (deriv g z).im ^ 2 = ‖deriv g z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  linear_combination Real.exp ((g z).re) * hnsq

private lemma switchingPsi_norm_holo_grad_laplacian {U : Set ℂ} (hU : IsOpen U) {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z U) (hZnz : ∀ z ∈ U, Z z ≠ 0) :
    ContDiffOn ℝ 2 (fun z => -Real.log ‖Z z‖) U ∧
    ContDiffOn ℝ 2 (fun z => switchingPsi ‖Z z‖) U ∧
    ∀ z ∈ U,
      laplacianReal (fun w => -Real.log ‖Z w‖) z = 0 ∧
      gradSqReal (fun w => switchingPsi ‖Z w‖) z = ((1 + ‖Z z‖) / ‖Z z‖) ^ 2 * ‖deriv Z z‖ ^ 2 ∧
      laplacianReal (fun w => switchingPsi ‖Z w‖) z = -(‖deriv Z z‖ ^ 2 / ‖Z z‖) := by
  let H : ℂ → ℂ := fun w => deriv Z w / Z w
  have hH_diff : DifferentiableOn ℂ H U := (hZ.analyticOnNhd hU).deriv.differentiableOn.div hZ hZnz
  have hZ_cd : ContDiffOn ℝ 2 Z U := fun z hz =>
    (((hZ.analyticAt (hU.mem_nhds hz)).contDiffAt.restrict_scalars ℝ).of_le le_top).contDiffWithinAt
  have hnsq_cd : ContDiffOn ℝ 2 (fun w => ‖Z w‖ ^ 2) U := by
    have heq : (fun w => ‖Z w‖ ^ 2) = fun w => (Z w).re ^ 2 + (Z w).im ^ 2 := by
      ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp_contDiffOn hZ_cd).pow 2).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hZ_cd).pow 2)
  have hnorm_cd : ContDiffOn ℝ 2 (fun w => ‖Z w‖) U := by
    have heq : (fun w => ‖Z w‖) = fun w => Real.sqrt (‖Z w‖ ^ 2) := by
      ext w; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    exact hnsq_cd.sqrt (fun w hw => (sq_pos_of_pos (norm_pos_iff.mpr (hZnz w hw))).ne')
  have hlog_cd : ContDiffOn ℝ 2 (fun w => Real.log ‖Z w‖) U :=
    hnorm_cd.log (fun w hw => (norm_pos_iff.mpr (hZnz w hw)).ne')
  have hPsi_cd : ContDiffOn ℝ 2 (fun w => switchingPsi ‖Z w‖) U :=
    (hlog_cd.neg.add contDiffOn_const).sub hnorm_cd

  have hlog_p : ∀ w ∈ U,
      partialX (fun x => Real.log ‖Z x‖) w = (H w).re ∧
      partialY (fun x => Real.log ‖Z x‖) w = -(H w).im := by
    intro w hw
    have hZpos : 0 < ‖Z w‖ := norm_pos_iff.mpr (hZnz w hw)
    have hre := (re_holomorphic_grad_and_laplacian hU hZ).2 w hw
    have hIZ : DifferentiableOn ℂ (fun x => -Complex.I * Z x) U := (differentiableOn_const _).mul hZ
    have him_eq : (fun x => (Z x).im) = fun x => (-Complex.I * Z x).re := by ext x; simp
    have him_x : partialX (fun x => (Z x).im) w = (deriv Z w).im := by
      rw [him_eq, ((re_holomorphic_grad_and_laplacian hU hIZ).2 w hw).1]
      have hd : deriv (fun x => -Complex.I * Z x) w = -Complex.I * deriv Z w :=
        (((hZ.differentiableAt (hU.mem_nhds hw)).hasDerivAt).const_mul (-Complex.I)).deriv
      rw [hd]; simp
    have him_y : partialY (fun x => (Z x).im) w = (deriv Z w).re := by
      rw [him_eq, ((re_holomorphic_grad_and_laplacian hU hIZ).2 w hw).2.1]
      have hd : deriv (fun x => -Complex.I * Z x) w = -Complex.I * deriv Z w :=
        (((hZ.differentiableAt (hU.mem_nhds hw)).hasDerivAt).const_mul (-Complex.I)).deriv
      rw [hd]; simp

    have hrew : (fun x => Real.log ‖Z x‖) = fun x => (1 / 2 : ℝ) * Real.log ((Z x).re ^ 2 + (Z x).im ^ 2) := by
      ext x
      have hsq : (Z x).re ^ 2 + (Z x).im ^ 2 = ‖Z x‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq, Real.log_pow]; push_cast; ring
    have hu_d : HasFDerivAt (fun x => (Z x).re) (fderiv ℝ (fun x => (Z x).re) w) w :=
      (Complex.reCLM.differentiable.differentiableAt.comp w
        ((hZ.differentiableAt (hU.mem_nhds hw)).restrictScalars ℝ)).hasFDerivAt
    have hv_d : HasFDerivAt (fun x => (Z x).im) (fderiv ℝ (fun x => (Z x).im) w) w :=
      (Complex.imCLM.differentiable.differentiableAt.comp w
        ((hZ.differentiableAt (hU.mem_nhds hw)).restrictScalars ℝ)).hasFDerivAt
    have hnsq_d := (hu_d.pow 2).add (hv_d.pow 2)
    have hnsq_ne : (Z w).re ^ 2 + (Z w).im ^ 2 ≠ 0 := by
      have : (Z w).re ^ 2 + (Z w).im ^ 2 = ‖Z w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]; positivity
    have hfd : HasFDerivAt (fun x => (1 / 2 : ℝ) * Real.log ((Z x).re ^ 2 + (Z x).im ^ 2)) _ w :=
      ((Real.hasDerivAt_log hnsq_ne).comp_hasFDerivAt w hnsq_d).const_mul (1 / 2 : ℝ)
    have hnsq_eq : (Z w).re ^ 2 + (Z w).im ^ 2 = Complex.normSq (Z w) := by rw [Complex.normSq_apply]; ring
    constructor
    · unfold partialX; rw [hrew, hfd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, pow_one]
      have hux : fderiv ℝ (fun x => (Z x).re) w 1 = (deriv Z w).re := hre.1
      have hvx : fderiv ℝ (fun x => (Z x).im) w 1 = (deriv Z w).im := him_x
      rw [hux, hvx, hnsq_eq]
      dsimp [H]; rw [Complex.div_re]; simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]; ring
    · unfold partialY; rw [hrew, hfd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, pow_one]
      have huy : fderiv ℝ (fun x => (Z x).re) w Complex.I = -(deriv Z w).im := hre.2.1
      have hvy : fderiv ℝ (fun x => (Z x).im) w Complex.I = (deriv Z w).re := him_y
      rw [huy, hvy, hnsq_eq]
      dsimp [H]; rw [Complex.div_im]; simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]; ring

  have hnorm_p : ∀ w ∈ U,
      partialX (fun x => ‖Z x‖) w = ‖Z w‖ * (H w).re ∧
      partialY (fun x => ‖Z x‖) w = ‖Z w‖ * (-(H w).im) := by
    intro w hw
    have hZpos : 0 < ‖Z w‖ := norm_pos_iff.mpr (hZnz w hw)
    have hrew : (fun x => ‖Z x‖) =ᶠ[𝓝 w] fun x => Real.exp (Real.log ‖Z x‖) :=
      Filter.eventually_of_mem (hU.mem_nhds hw) (fun x hx => (Real.exp_log (norm_pos_iff.mpr (hZnz x hx))).symm)
    have hld := ((hlog_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
    have hfd := (Real.hasDerivAt_exp (Real.log ‖Z w‖)).comp_hasFDerivAt w hld
    rw [Real.exp_log hZpos] at hfd
    constructor
    · unfold partialX; rw [hrew.fderiv_eq]; change fderiv ℝ (Real.exp ∘ fun x => Real.log ‖Z x‖) w 1 = _
      rw [hfd.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      have h1 := (hlog_p w hw).1; unfold partialX at h1; rw [h1]
    · unfold partialY; rw [hrew.fderiv_eq]; change fderiv ℝ (Real.exp ∘ fun x => Real.log ‖Z x‖) w Complex.I = _
      rw [hfd.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      have h2 := (hlog_p w hw).2; unfold partialY at h2; rw [h2]
  refine ⟨hlog_cd.neg, hPsi_cd, fun z hz => ?_⟩
  have hZpos : 0 < ‖Z z‖ := norm_pos_iff.mpr (hZnz z hz)
  have hH_re := (re_holomorphic_grad_and_laplacian hU hH_diff).2 z hz
  have hH_im_neg : partialY (fun w => -(H w).im) z = -(deriv H z).re := by
    have hIH : DifferentiableOn ℂ (fun w => Complex.I * H w) U := (differentiableOn_const _).mul hH_diff
    have hcongr : (fun w => -(H w).im) = fun w => (Complex.I * H w).re := by ext w; simp
    rw [hcongr, ((re_holomorphic_grad_and_laplacian hU hIH).2 z hz).2.1]
    have hd : deriv (fun w => Complex.I * H w) z = Complex.I * deriv H z :=
      (((hH_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt).const_mul Complex.I).deriv
    rw [hd]; simp
  have hlap_log : laplacianReal (fun w => Real.log ‖Z w‖) z = 0 := by
    unfold laplacianReal partialX partialY
    have hev_x : (fun w => fderiv ℝ (fun x => Real.log ‖Z x‖) w 1) =ᶠ[𝓝 z] fun w => (H w).re :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hlog_p w hw).1)
    have hev_y : (fun w => fderiv ℝ (fun x => Real.log ‖Z x‖) w Complex.I) =ᶠ[𝓝 z] fun w => -(H w).im :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hlog_p w hw).2)
    rw [hev_x.fderiv_eq, hev_y.fderiv_eq]
    have hx := hH_re.1; unfold partialX at hx
    unfold partialY at hH_im_neg
    linarith
  have hlap_neg_log : laplacianReal (fun w => -Real.log ‖Z w‖) z = 0 := by
    have hev_x : (fun w => partialX (fun x => -Real.log ‖Z x‖) w) =ᶠ[𝓝 z] fun w => -partialX (fun x => Real.log ‖Z x‖) w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by
        have hd : HasFDerivAt (fun x => -Real.log ‖Z x‖) (-fderiv ℝ (fun x => Real.log ‖Z x‖) w) w :=
          (((hlog_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt).neg
        dsimp only; unfold partialX; rw [hd.fderiv]; simp
    have hev_y : (fun w => partialY (fun x => -Real.log ‖Z x‖) w) =ᶠ[𝓝 z] fun w => -partialY (fun x => Real.log ‖Z x‖) w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by
        have hd : HasFDerivAt (fun x => -Real.log ‖Z x‖) (-fderiv ℝ (fun x => Real.log ‖Z x‖) w) w :=
          (((hlog_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt).neg
        dsimp only; unfold partialY; rw [hd.fderiv]; simp
    have hpx1 : HasFDerivAt (fun w => -partialX (fun x => Real.log ‖Z x‖) w) _ z :=
      ((((hlog_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero).hasFDerivAt.neg
    have hpy1 : HasFDerivAt (fun w => -partialY (fun x => Real.log ‖Z x‖) w) _ z :=
      ((((hlog_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero).hasFDerivAt.neg
    change fderiv ℝ (fun w => partialX (fun x => -Real.log ‖Z x‖) w) z 1 +
        fderiv ℝ (fun w => partialY (fun x => -Real.log ‖Z x‖) w) z Complex.I = 0
    rw [hev_x.fderiv_eq, hev_y.fderiv_eq, hpx1.fderiv, hpy1.fderiv]
    simp only [ContinuousLinearMap.neg_apply]
    unfold laplacianReal partialX partialY at hlap_log
    linarith
  have hlap_norm : laplacianReal (fun w => ‖Z w‖) z = ‖deriv Z z‖ ^ 2 / ‖Z z‖ := by
    have hnd := ((hnorm_cd.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    have hHre_d : HasFDerivAt (fun w => (H w).re) (fderiv ℝ (fun w => (H w).re) z) z :=
      (Complex.reCLM.differentiable.differentiableAt.comp z
        ((hH_diff.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ)).hasFDerivAt
    have hHim_d : HasFDerivAt (fun w => -(H w).im) (fderiv ℝ (fun w => -(H w).im) z) z :=
      ((Complex.imCLM.differentiable.differentiableAt.comp z
        ((hH_diff.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ)).neg).hasFDerivAt
    have hev_x : (fun w => partialX (fun x => ‖Z x‖) w) =ᶠ[𝓝 z] fun w => ‖Z w‖ * (H w).re :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hnorm_p w hw).1)
    have hev_y : (fun w => partialY (fun x => ‖Z x‖) w) =ᶠ[𝓝 z] fun w => ‖Z w‖ * (-(H w).im) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hnorm_p w hw).2)
    have hprod_x : HasFDerivAt (fun w => ‖Z w‖ * (H w).re) _ z := hnd.mul hHre_d
    have hprod_y : HasFDerivAt (fun w => ‖Z w‖ * (-(H w).im)) _ z := hnd.mul hHim_d
    change fderiv ℝ (fun w => partialX (fun x => ‖Z x‖) w) z 1 +
        fderiv ℝ (fun w => partialY (fun x => ‖Z x‖) w) z Complex.I = _
    rw [hev_x.fderiv_eq, hev_y.fderiv_eq, hprod_x.fderiv, hprod_y.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hnx := (hnorm_p z hz).1; unfold partialX at hnx
    have hny := (hnorm_p z hz).2; unfold partialY at hny
    have hx := hH_re.1; unfold partialX at hx
    unfold partialY at hH_im_neg
    rw [hnx, hny, hx, hH_im_neg]
    have hHnsq : (H z).re ^ 2 + (H z).im ^ 2 = ‖deriv Z z‖ ^ 2 / ‖Z z‖ ^ 2 := by
      calc (H z).re ^ 2 + (H z).im ^ 2 = Complex.normSq (H z) := by rw [Complex.normSq_apply]; ring
        _ = ‖H z‖ ^ 2 := Complex.normSq_eq_norm_sq _
        _ = ‖deriv Z z‖ ^ 2 / ‖Z z‖ ^ 2 := by simp [H, norm_div, div_pow]
    have hstep : ‖Z z‖ * ((H z).re ^ 2 + (H z).im ^ 2) = ‖deriv Z z‖ ^ 2 / ‖Z z‖ := by
      rw [hHnsq]; field_simp [hZpos.ne']
    linarith

  have hPsi_p : ∀ w ∈ U,
      partialX (fun x => switchingPsi ‖Z x‖) w = -(1 + ‖Z w‖) * (H w).re ∧
      partialY (fun x => switchingPsi ‖Z x‖) w = (1 + ‖Z w‖) * (H w).im := fun w hw => by
    have hld := ((hlog_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
    have hnd := ((hnorm_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
    have hfd : HasFDerivAt (fun x => -Real.log ‖Z x‖ + 1 - ‖Z x‖) _ w :=
      (hld.neg.add (hasFDerivAt_const (1 : ℝ) w)).sub hnd
    constructor
    · unfold switchingPsi partialX; rw [hfd.fderiv]; simp only [ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply, add_zero]
      have h1 := (hlog_p w hw).1; have h2 := (hnorm_p w hw).1; unfold partialX at h1 h2
      rw [h1, h2]; ring
    · unfold switchingPsi partialY; rw [hfd.fderiv]; simp only [ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply, add_zero]
      have h1 := (hlog_p w hw).2; have h2 := (hnorm_p w hw).2; unfold partialY at h1 h2
      rw [h1, h2]; ring
  refine ⟨hlap_neg_log, ?_, ?_⟩
  · unfold gradSqReal; rw [(hPsi_p z hz).1, (hPsi_p z hz).2]
    have hHnsq : (H z).re ^ 2 + (H z).im ^ 2 = ‖deriv Z z‖ ^ 2 / ‖Z z‖ ^ 2 := by
      calc (H z).re ^ 2 + (H z).im ^ 2 = Complex.normSq (H z) := by rw [Complex.normSq_apply]; ring
        _ = ‖H z‖ ^ 2 := Complex.normSq_eq_norm_sq _
        _ = ‖deriv Z z‖ ^ 2 / ‖Z z‖ ^ 2 := by simp [H, norm_div, div_pow]
    have : (-(1 + ‖Z z‖) * (H z).re) ^ 2 + ((1 + ‖Z z‖) * (H z).im) ^ 2 =
        (1 + ‖Z z‖) ^ 2 * ((H z).re ^ 2 + (H z).im ^ 2) := by ring
    rw [this, hHnsq, div_pow]; ring
  ·
    have hpx_ev : partialX (fun x => switchingPsi ‖Z x‖) =ᶠ[𝓝 z]
        fun w => -partialX (fun x => Real.log ‖Z x‖) w - partialX (fun x => ‖Z x‖) w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by
        dsimp only; rw [(hPsi_p w hw).1, (hlog_p w hw).1, (hnorm_p w hw).1]; ring
    have hpy_ev : partialY (fun x => switchingPsi ‖Z x‖) =ᶠ[𝓝 z]
        fun w => -partialY (fun x => Real.log ‖Z x‖) w - partialY (fun x => ‖Z x‖) w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by
        dsimp only; rw [(hPsi_p w hw).2, (hlog_p w hw).2, (hnorm_p w hw).2]; ring
    have hdlx : HasFDerivAt (partialX (fun x => Real.log ‖Z x‖)) _ z :=
      ((((hlog_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℂ)))).differentiableAt one_ne_zero).hasFDerivAt
    have hdly : HasFDerivAt (partialY (fun x => Real.log ‖Z x‖)) _ z :=
      ((((hlog_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := Complex.I))).differentiableAt one_ne_zero).hasFDerivAt
    have hdnx : HasFDerivAt (partialX (fun x => ‖Z x‖)) _ z :=
      ((((hnorm_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℂ)))).differentiableAt one_ne_zero).hasFDerivAt
    have hdny : HasFDerivAt (partialY (fun x => ‖Z x‖)) _ z :=
      ((((hnorm_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := Complex.I))).differentiableAt one_ne_zero).hasFDerivAt
    have hdx : HasFDerivAt (fun w => -partialX (fun x => Real.log ‖Z x‖) w - partialX (fun x => ‖Z x‖) w) _ z := hdlx.neg.sub hdnx
    have hdy : HasFDerivAt (fun w => -partialY (fun x => Real.log ‖Z x‖) w - partialY (fun x => ‖Z x‖) w) _ z := hdly.neg.sub hdny
    change fderiv ℝ (partialX (fun x => switchingPsi ‖Z x‖)) z 1 +
        fderiv ℝ (partialY (fun x => switchingPsi ‖Z x‖)) z Complex.I = _
    rw [hpx_ev.fderiv_eq, hpy_ev.fderiv_eq, hdx.fderiv, hdy.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
    unfold laplacianReal partialX partialY at hlap_log hlap_norm
    linarith

theorem isSubharmonicPhase_switchingN {P_poly : ℂ[X]} {v : ℂ} {h M S₀ : ℝ}
    (hh : 0 < h) (hM : 0 < M) (hS₀ : 0 < S₀) (hbound : h * S₀ ≤ M)
    (hcrit_sep : ∀ c ∈ Metric.ball (0 : ℂ) S₀, P_poly.derivative.eval c = 0 →
      (5 * Real.sqrt 2 * Real.log 32 + 1) * M < ‖P_poly.eval c - v‖) :
    IsSubharmonicPhase (switchingPhaseN P_poly v h M) 0 S₀ := by
  let Z : ℂ → ℂ := fun z => P_poly.derivative.eval z / (h : ℂ)
  let X : ℂ → ℂ := fun z => P_poly.eval z - z * P_poly.derivative.eval z
  let Sfn : ℂ → ℝ := fun z =>
    Real.exp ((X z - v).re / (5 * M)) + Real.exp (-(X z - v).re / (5 * M)) +
    Real.exp ((X z - v).im / (5 * M)) + Real.exp (-(X z - v).im / (5 * M))
  let Fraw : ℂ → ℝ := fun z => -Real.log ‖Z z‖ - (switchingPsi ‖Z z‖) / 32 * Sfn z

  have hzero_near_crit : ∀ c ∈ Metric.ball (0 : ℂ) S₀, P_poly.derivative.eval c = 0 →
      ∀ᶠ z in 𝓝 c, switchingPhaseN P_poly v h M z = 0 := by
    intro c hcB hcQ
    have hgt := hcrit_sep c hcB hcQ
    have hcont : ContinuousAt (fun z => ‖P_poly.eval z - v‖) c :=
      continuous_norm.continuousAt.comp ((P_poly.continuous.continuousAt).sub continuousAt_const)
    filter_upwards [isOpen_ball.mem_nhds hcB, hcont.tendsto.eventually (Ioi_mem_nhds hgt)] with z hzB hzgt
    by_contra hne
    have hpos : 0 < switchingPhaseN P_poly v h M z :=
      lt_of_le_of_ne (by dsimp [switchingPhaseN]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]) (Ne.symm hne)
    have hzh : ‖z‖ * h ≤ M := by
      have hzS : ‖z‖ < S₀ := mem_ball_zero_iff.mp hzB; nlinarith
    have hbd := (switching_phase_N_bounds hh hM hzh (rfl : X z = P_poly.eval z - z * P_poly.derivative.eval z)).1 hpos
    linarith [hbd.2.2]

  have hFraw_eq : ∀ z, ‖Z z‖ < 1 → switchingPhaseN P_poly v h M z = max (Fraw z) 0 := fun z hZ1 => by
    dsimp [switchingPhaseN, Fraw, switchingPsi, Z, X, Sfn]; rw [if_pos hZ1]

  have hcont_N : ContinuousOn (switchingPhaseN P_poly v h M) (Metric.ball 0 S₀) := by
    intro z hzB
    by_cases hQz : P_poly.derivative.eval z = 0
    · exact ((continuousAt_const (y := (0 : ℝ))).congr
        ((hzero_near_crit z hzB hQz).mono fun y hy => hy.symm)).continuousWithinAt
    · have hZnz : Z z ≠ 0 := div_ne_zero hQz (Complex.ofReal_ne_zero.mpr hh.ne')
      have hZc : ContinuousAt Z z := P_poly.derivative.continuous.continuousAt.div_const _
      have hXc : ContinuousAt X z :=
        P_poly.continuous.continuousAt.sub (continuousAt_id.mul P_poly.derivative.continuous.continuousAt)
      have hSc : ContinuousAt Sfn z := (by dsimp [Sfn, X]; fun_prop : Continuous Sfn).continuousAt
      have hFraw_c : ContinuousAt Fraw z := by
        have hnc : ContinuousAt (fun y => ‖Z y‖) z := continuous_norm.continuousAt.comp hZc
        have hlc : ContinuousAt (fun y => Real.log ‖Z y‖) z :=
          ContinuousAt.log hnc (norm_pos_iff.mpr hZnz).ne'
        exact hlc.neg.sub ((((hlc.neg.add continuousAt_const).sub hnc).div_const 32).mul hSc)
      by_cases hZlt : ‖Z z‖ < 1
      · have hev : switchingPhaseN P_poly v h M =ᶠ[𝓝 z] fun y => max (Fraw y) 0 :=
          ((continuous_norm.continuousAt.comp hZc).tendsto.eventually (Iio_mem_nhds hZlt)).mono
            fun y hy => hFraw_eq y hy
        exact (ContinuousAt.congr (hFraw_c.max continuousAt_const) hev.symm).continuousWithinAt
      · by_cases hZgt : 1 < ‖Z z‖
        · have hev : switchingPhaseN P_poly v h M =ᶠ[𝓝 z] fun _ => 0 :=
            ((continuous_norm.continuousAt.comp hZc).tendsto.eventually (Ioi_mem_nhds hZgt)).mono
              fun y hy => by dsimp only [Function.comp_def] at hy; dsimp [switchingPhaseN]; rw [if_neg (not_lt.mpr hy.le)]
          exact (ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) hev.symm).continuousWithinAt
        ·
          have hZ1 : ‖Z z‖ = 1 := le_antisymm (not_lt.mp hZgt) (not_lt.mp hZlt)
          have hF0 : Fraw z = 0 := by simp [Fraw, switchingPsi, hZ1]
          have hN0 : switchingPhaseN P_poly v h M z = 0 := by
            dsimp [switchingPhaseN]; rw [if_neg (by rw [hZ1]; exact lt_irrefl 1)]
          have hsq : Tendsto (switchingPhaseN P_poly v h M) (𝓝 z) (𝓝 0) :=
            squeeze_zero (g := fun y => max (Fraw y) 0)
              (fun y => by dsimp [switchingPhaseN]; split_ifs <;> [exact le_max_right _ _; exact le_rfl])
              (fun y => by
                by_cases hy : ‖Z y‖ < 1
                · rw [hFraw_eq y hy]
                · dsimp [switchingPhaseN]; rw [if_neg hy]; exact le_max_right _ _)
              (by
                have h1 : Tendsto (fun y => max (Fraw y) (0 : ℝ)) (𝓝 z) (𝓝 (max (Fraw z) 0)) :=
                  hFraw_c.max (continuousAt_const (y := (0 : ℝ)))
                simpa [hF0] using h1)
          have hca : ContinuousAt (switchingPhaseN P_poly v h M) z := by rw [ContinuousAt, hN0]; exact hsq
          exact hca.continuousWithinAt

  let U₀ : Set ℂ := {z ∈ Metric.ball (0 : ℂ) S₀ | P_poly.derivative.eval z ≠ 0}
  have hU₀_open : IsOpen U₀ := isOpen_ball.inter (isOpen_ne.preimage P_poly.derivative.continuous)
  have hZ_diff : DifferentiableOn ℂ Z U₀ := (P_poly.derivative.differentiable.div_const _).differentiableOn
  have hZ_nz : ∀ z ∈ U₀, Z z ≠ 0 := fun z hz => div_ne_zero hz.2 (Complex.ofReal_ne_zero.mpr hh.ne')
  have hX_diff : Differentiable ℂ X := P_poly.differentiable.sub (differentiable_id.mul P_poly.derivative.differentiable)
  have hPsi_props := switchingPsi_norm_holo_grad_laplacian hU₀_open hZ_diff hZ_nz

  let gτ : ℂ → ℂ → ℂ := fun τ z => τ * (X z - v) / ((5 * M : ℝ) : ℂ)
  have hgτ_diff : ∀ τ : ℂ, DifferentiableOn ℂ (gτ τ) U₀ := fun τ =>
    (((differentiable_const τ).mul (hX_diff.sub (differentiable_const v))).div_const _).differentiableOn
  have hgτ_deriv_norm : ∀ τ : ℂ, ‖τ‖ = 1 → ∀ z ∈ U₀, ‖deriv (gτ τ) z‖ ≤ ‖deriv Z z‖ / 5 := by
    intro τ hτ z hz

    have hXd : HasDerivAt X (-z * P_poly.derivative.derivative.eval z) z := by
      have h1 := P_poly.hasDerivAt z
      have h2 := (hasDerivAt_id z).mul (P_poly.derivative.hasDerivAt z)
      exact (h1.sub h2).congr_deriv (by dsimp only [id]; ring)
    have hgd : HasDerivAt (gτ τ) (τ * (-z * P_poly.derivative.derivative.eval z) / ((5 * M : ℝ) : ℂ)) z :=
      ((hXd.sub_const v).const_mul τ).div_const ((5 * M : ℝ) : ℂ)
    have hZd : HasDerivAt Z (P_poly.derivative.derivative.eval z / (h : ℂ)) z :=
      (P_poly.derivative.hasDerivAt z).div_const (h : ℂ)
    rw [hgd.deriv, hZd.deriv, norm_div, norm_mul, norm_mul, norm_neg, hτ, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_div, Complex.norm_real,
      Real.norm_of_nonneg hh.le]
    have hzS : ‖z‖ < S₀ := mem_ball_zero_iff.mp hz.1
    have hzh : ‖z‖ * h ≤ M := by nlinarith
    have hmul : ‖z‖ * ‖P_poly.derivative.derivative.eval z‖ / (5 * M) ≤
        (‖P_poly.derivative.derivative.eval z‖ / h) / 5 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg (P_poly.derivative.derivative.eval z)]
    exact hmul

  have hterm_lap : ∀ τ : ℂ, ‖τ‖ = 1 →
      ContDiffOn ℝ 2 (fun z => Real.exp ((gτ τ z).re) * switchingPsi ‖Z z‖) U₀ ∧
      ∀ z ∈ U₀, ‖Z z‖ ≤ 1 →
        laplacianReal (fun w => Real.exp ((gτ τ w).re) * switchingPsi ‖Z w‖) z ≤ 0 := by
    intro τ hτ
    have hexp := exp_re_holo_grad_laplacian hU₀_open (hgτ_diff τ)
    refine ⟨hexp.1.mul hPsi_props.2.1, fun z hz hZ1 => ?_⟩
    rw [laplacianReal_mul hU₀_open hexp.1 hPsi_props.2.1 hz]
    obtain ⟨hAx, hAy, hAlap⟩ := hexp.2 z hz
    obtain ⟨_, hBgrad, hBlap⟩ := hPsi_props.2.2 z hz
    have hA_pos : 0 < Real.exp ((gτ τ z).re) := Real.exp_pos _
    have hZ_pos : 0 < ‖Z z‖ := norm_pos_iff.mpr (hZ_nz z hz)
    have hPsi_bd := switchingPsi_subharmonic_bounds hZ_pos hZ1
    have hdg_le := hgτ_deriv_norm τ hτ z hz

    have hcs : partialX (fun w => Real.exp ((gτ τ w).re)) z * partialX (fun w => switchingPsi ‖Z w‖) z +
        partialY (fun w => Real.exp ((gτ τ w).re)) z * partialY (fun w => switchingPsi ‖Z w‖) z ≤
        Real.exp ((gτ τ z).re) * (‖deriv Z z‖ / 5) * (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖) := by
      set ax := partialX (fun w => Real.exp ((gτ τ w).re)) z
      set ay := partialY (fun w => Real.exp ((gτ τ w).re)) z
      set bx := partialX (fun w => switchingPsi ‖Z w‖) z
      set by_ := partialY (fun w => switchingPsi ‖Z w‖) z
      have hA2 : ax ^ 2 + ay ^ 2 = (Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖) ^ 2 := by
        rw [hAx, hAy]
        have hnsq : (deriv (gτ τ) z).re ^ 2 + (deriv (gτ τ) z).im ^ 2 = ‖deriv (gτ τ) z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        linear_combination Real.exp ((gτ τ z).re) ^ 2 * hnsq
      have hB2 : bx ^ 2 + by_ ^ 2 = (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖) ^ 2 := by
        dsimp [bx, by_]; change gradSqReal (fun w => switchingPsi ‖Z w‖) z = _
        rw [hBgrad]; ring
      have hsq : (ax * bx + ay * by_) ^ 2 ≤ (ax ^ 2 + ay ^ 2) * (bx ^ 2 + by_ ^ 2) := by
        nlinarith [sq_nonneg (ax * by_ - ay * bx)]
      rw [hA2, hB2, ← mul_pow] at hsq
      have hle1 : ax * bx + ay * by_ ≤
          Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖ * (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖) := by
        have hrhs_nn : 0 ≤ Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖ * (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖) := by positivity
        nlinarith [sq_nonneg (ax * bx + ay * by_ -
          Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖ * (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖))]
      exact hle1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdg_le hA_pos.le) (by positivity))
    have hdg2 : ‖deriv (gτ τ) z‖ ^ 2 ≤ ‖deriv Z z‖ ^ 2 / 25 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hdg_le 2; linarith
    rw [hAlap, hBlap]
    have hcomb : Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖ ^ 2 * switchingPsi ‖Z z‖ +
        2 * (partialX (fun w => Real.exp ((gτ τ w).re)) z * partialX (fun w => switchingPsi ‖Z w‖) z +
             partialY (fun w => Real.exp ((gτ τ w).re)) z * partialY (fun w => switchingPsi ‖Z w‖) z) +
        Real.exp ((gτ τ z).re) * -(‖deriv Z z‖ ^ 2 / ‖Z z‖) ≤
        (Real.exp ((gτ τ z).re) * ‖deriv Z z‖ ^ 2 / ‖Z z‖) *
          (-1 + 2 * (1 + ‖Z z‖) / 5 + ‖Z z‖ * switchingPsi ‖Z z‖ / 25) := by
      have ht1 : Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖ ^ 2 * switchingPsi ‖Z z‖ ≤
          Real.exp ((gτ τ z).re) * (‖deriv Z z‖ ^ 2 / 25) * switchingPsi ‖Z z‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdg2 hA_pos.le) hPsi_bd.1
      have hrew : (Real.exp ((gτ τ z).re) * ‖deriv Z z‖ ^ 2 / ‖Z z‖) *
            (-1 + 2 * (1 + ‖Z z‖) / 5 + ‖Z z‖ * switchingPsi ‖Z z‖ / 25) =
          Real.exp ((gτ τ z).re) * (‖deriv Z z‖ ^ 2 / 25) * switchingPsi ‖Z z‖ +
          2 * (Real.exp ((gτ τ z).re) * (‖deriv Z z‖ / 5) * (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖)) +
          Real.exp ((gτ τ z).re) * -(‖deriv Z z‖ ^ 2 / ‖Z z‖) := by
        field_simp [hZ_pos.ne']; ring
      linarith
    exact hcomb.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hPsi_bd.2.2)

  have hFraw_decomp : ∀ z, Fraw z = -Real.log ‖Z z‖ +
      ((-1 / 32 : ℝ) * (Real.exp ((gτ 1 z).re) * switchingPsi ‖Z z‖) +
       (-1 / 32 : ℝ) * (Real.exp ((gτ (-1) z).re) * switchingPsi ‖Z z‖) +
       (-1 / 32 : ℝ) * (Real.exp ((gτ (-Complex.I) z).re) * switchingPsi ‖Z z‖) +
       (-1 / 32 : ℝ) * (Real.exp ((gτ Complex.I z).re) * switchingPsi ‖Z z‖)) := fun z => by
    have h1 : (gτ 1 z).re = (X z - v).re / (5 * M) := by dsimp [gτ]; rw [Complex.div_ofReal_re]; simp
    have h2 : (gτ (-1) z).re = -(X z - v).re / (5 * M) := by dsimp [gτ]; rw [Complex.div_ofReal_re]; simp
    have h3 : (gτ (-Complex.I) z).re = (X z - v).im / (5 * M) := by dsimp [gτ]; rw [Complex.div_ofReal_re]; simp
    have h4 : (gτ Complex.I z).re = -(X z - v).im / (5 * M) := by dsimp [gτ]; rw [Complex.div_ofReal_re]; simp
    rw [h1, h2, h3, h4]
    change -Real.log ‖Z z‖ - switchingPsi ‖Z z‖ / 32 *
        (Real.exp ((X z - v).re / (5 * M)) + Real.exp (-(X z - v).re / (5 * M)) +
         Real.exp ((X z - v).im / (5 * M)) + Real.exp (-(X z - v).im / (5 * M))) = _
    ring
  have hFraw_cd : ContDiffOn ℝ 2 Fraw U₀ := by
    rw [show Fraw = fun z => -Real.log ‖Z z‖ +
        ((-1 / 32 : ℝ) * (Real.exp ((gτ 1 z).re) * switchingPsi ‖Z z‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ (-1) z).re) * switchingPsi ‖Z z‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ (-Complex.I) z).re) * switchingPsi ‖Z z‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ Complex.I z).re) * switchingPsi ‖Z z‖)) from funext hFraw_decomp]
    exact hPsi_props.1.add
      ((((contDiffOn_const.mul (hterm_lap 1 (by simp)).1).add
        (contDiffOn_const.mul (hterm_lap (-1) (by simp)).1)).add
        (contDiffOn_const.mul (hterm_lap (-Complex.I) (by simp)).1)).add
        (contDiffOn_const.mul (hterm_lap Complex.I (by simp)).1))

  refine ⟨?_, hcont_N, ?_, ?_, ?_⟩
  · intro z _; dsimp [switchingPhaseN]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  ·
    intro r hr0 hrS₀
    let S : Set ℂ := closure {z ∈ Metric.ball (0 : ℂ) S₀ | 0 < switchingPhaseN P_poly v h M z} ∩
      Metric.closedBall (0 : ℂ) r
    have hS_comp : IsCompact S := (isCompact_closedBall 0 r).of_isClosed_subset
      (isClosed_closure.inter isClosed_closedBall) Set.inter_subset_right
    have hS_sub_U₀ : S ⊆ U₀ := by
      rintro z ⟨hzcl, hzcb⟩
      refine ⟨closedBall_subset_ball hrS₀ hzcb, fun hQz => ?_⟩
      obtain ⟨u, hu_0, hu_pos⟩ := Filter.frequently_iff.mp
        (mem_closure_iff_frequently.mp hzcl) (hzero_near_crit z (closedBall_subset_ball hrS₀ hzcb) hQz)
      have hu_0' : switchingPhaseN P_poly v h M u = 0 := hu_0
      linarith [hu_pos.2]
    by_cases hSne : S.Nonempty
    · have hgrad_cont : ContinuousOn (fun z => gradSqReal Fraw z) U₀ := by
        have hf_cont : ContinuousOn (fderiv ℝ Fraw) U₀ :=
          hFraw_cd.continuousOn_fderiv_of_isOpen hU₀_open (by norm_num)
        exact ((hf_cont.clm_apply continuousOn_const).pow 2).add ((hf_cont.clm_apply continuousOn_const).pow 2)
      obtain ⟨zM, _, hzM⟩ := hS_comp.exists_isMaxOn hSne (hgrad_cont.mono hS_sub_U₀)
      refine ⟨Real.sqrt (gradSqReal Fraw zM), Real.sqrt_nonneg _, fun z hzcb hzpos => ?_⟩
      have hzS : z ∈ S := ⟨subset_closure ⟨closedBall_subset_ball hrS₀ hzcb, hzpos⟩, hzcb⟩
      have hzU₀ : z ∈ U₀ := hS_sub_U₀ hzS
      have hZlt1 : ‖Z z‖ < 1 := by
        by_contra hge; dsimp [switchingPhaseN] at hzpos; rw [if_neg hge] at hzpos; exact lt_irrefl 0 hzpos
      have hFpos : 0 < Fraw z := by
        rw [hFraw_eq z hZlt1] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
      have hev_eq : switchingPhaseN P_poly v h M =ᶠ[𝓝 z] Fraw := by
        have hZev := ((continuous_norm.continuousAt.comp
          (hZ_diff.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀))).tendsto.eventually (Iio_mem_nhds hZlt1))
        have hFev := ((hFraw_cd.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀)).tendsto.eventually (Ioi_mem_nhds hFpos))
        filter_upwards [hZev, hFev] with y hyZ hyF
        rw [hFraw_eq y hyZ, max_eq_left hyF.le]
      have hgeq : gradSqReal (switchingPhaseN P_poly v h M) z = gradSqReal Fraw z := by
        unfold gradSqReal partialX partialY; rw [hev_eq.fderiv_eq]
      rw [hgeq, Real.sq_sqrt (gradSqReal_nonneg Fraw zM)]
      exact hzM hzS
    · refine ⟨0, le_rfl, fun z hzcb hzpos => ?_⟩
      exfalso; exact hSne ⟨z, subset_closure ⟨closedBall_subset_ball hrS₀ hzcb, hzpos⟩, hzcb⟩
  ·
    intro z ⟨hzB, hzpos⟩
    have hZlt1 : ‖Z z‖ < 1 := by
      by_contra hge; dsimp [switchingPhaseN] at hzpos; rw [if_neg hge] at hzpos; exact lt_irrefl 0 hzpos
    have hzU₀ : z ∈ U₀ := ⟨hzB, fun hQz => by
      have h0 := (hzero_near_crit z hzB hQz).self_of_nhds; linarith⟩
    have hFpos : 0 < Fraw z := by
      rw [hFraw_eq z hZlt1] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
    have hev_eq : switchingPhaseN P_poly v h M =ᶠ[𝓝 z] Fraw := by
      have hZev := ((continuous_norm.continuousAt.comp
        (hZ_diff.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀))).tendsto.eventually (Iio_mem_nhds hZlt1))
      have hFev := ((hFraw_cd.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀)).tendsto.eventually (Ioi_mem_nhds hFpos))
      filter_upwards [hZev, hFev] with y hyZ hyF
      rw [hFraw_eq y hyZ, max_eq_left hyF.le]
    exact ((hFraw_cd.contDiffAt (hU₀_open.mem_nhds hzU₀)).congr_of_eventuallyEq hev_eq).contDiffWithinAt
  ·
    intro z hzB hzpos
    have hZlt1 : ‖Z z‖ < 1 := by
      by_contra hge; dsimp [switchingPhaseN] at hzpos; rw [if_neg hge] at hzpos; exact lt_irrefl 0 hzpos
    have hzU₀ : z ∈ U₀ := ⟨hzB, fun hQz => by
      have h0 := (hzero_near_crit z hzB hQz).self_of_nhds; linarith⟩
    have hFpos : 0 < Fraw z := by
      rw [hFraw_eq z hZlt1] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
    have hev_eq : switchingPhaseN P_poly v h M =ᶠ[𝓝 z] Fraw := by
      have hZev := ((continuous_norm.continuousAt.comp
        (hZ_diff.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀))).tendsto.eventually (Iio_mem_nhds hZlt1))
      have hFev := ((hFraw_cd.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀)).tendsto.eventually (Ioi_mem_nhds hFpos))
      filter_upwards [hZev, hFev] with y hyZ hyF
      rw [hFraw_eq y hyZ, max_eq_left hyF.le]
    have hlap_eq : laplacianReal (switchingPhaseN P_poly v h M) z = laplacianReal Fraw z := by
      unfold laplacianReal partialX partialY
      have hx : (fun w => fderiv ℝ (switchingPhaseN P_poly v h M) w 1) =ᶠ[𝓝 z] fun w => fderiv ℝ Fraw w 1 :=
        (hev_eq.eventuallyEq_nhds).mono fun w hw => by dsimp only; rw [hw.fderiv_eq]
      have hy : (fun w => fderiv ℝ (switchingPhaseN P_poly v h M) w Complex.I) =ᶠ[𝓝 z] fun w => fderiv ℝ Fraw w Complex.I :=
        (hev_eq.eventuallyEq_nhds).mono fun w hw => by dsimp only; rw [hw.fderiv_eq]
      rw [hx.fderiv_eq, hy.fderiv_eq]
    rw [hlap_eq]

    have hlap_add : ∀ {f₁ f₂ : ℂ → ℝ}, ContDiffOn ℝ 2 f₁ U₀ → ContDiffOn ℝ 2 f₂ U₀ →
        laplacianReal (fun w => f₁ w + f₂ w) z = laplacianReal f₁ z + laplacianReal f₂ z := fun {f₁ f₂} hf₁ hf₂ => by
      have hx : partialX (fun w => f₁ w + f₂ w) =ᶠ[𝓝 z] fun w => partialX f₁ w + partialX f₂ w :=
        Filter.eventually_of_mem (hU₀_open.mem_nhds hzU₀) fun w hw => by
          have d1 := ((hf₁.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          have d2 := ((hf₂.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          unfold partialX; change fderiv ℝ (f₁ + f₂) w 1 = _; rw [(d1.add d2).fderiv]; rfl
      have hy : partialY (fun w => f₁ w + f₂ w) =ᶠ[𝓝 z] fun w => partialY f₁ w + partialY f₂ w :=
        Filter.eventually_of_mem (hU₀_open.mem_nhds hzU₀) fun w hw => by
          have d1 := ((hf₁.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          have d2 := ((hf₂.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          unfold partialY; change fderiv ℝ (f₁ + f₂) w Complex.I = _; rw [(d1.add d2).fderiv]; rfl
      have d1x : HasFDerivAt (partialX f₁) _ z :=
        ((((hf₁.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℂ)))).differentiableAt one_ne_zero).hasFDerivAt
      have d2x : HasFDerivAt (partialX f₂) _ z :=
        ((((hf₂.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℂ)))).differentiableAt one_ne_zero).hasFDerivAt
      have d1y : HasFDerivAt (partialY f₁) _ z :=
        ((((hf₁.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := Complex.I))).differentiableAt one_ne_zero).hasFDerivAt
      have d2y : HasFDerivAt (partialY f₂) _ z :=
        ((((hf₂.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := Complex.I))).differentiableAt one_ne_zero).hasFDerivAt
      have dx : HasFDerivAt (fun w => partialX f₁ w + partialX f₂ w) _ z := d1x.add d2x
      have dy : HasFDerivAt (fun w => partialY f₁ w + partialY f₂ w) _ z := d1y.add d2y
      change fderiv ℝ (partialX (fun w => f₁ w + f₂ w)) z 1 +
          fderiv ℝ (partialY (fun w => f₁ w + f₂ w)) z Complex.I = _
      rw [hx.fderiv_eq, hy.fderiv_eq, dx.fderiv, dy.fderiv]
      simp only [ContinuousLinearMap.add_apply]; unfold laplacianReal partialX partialY; ring
    have hlap_smul : ∀ (c : ℝ) {f₁ : ℂ → ℝ}, ContDiffOn ℝ 2 f₁ U₀ →
        laplacianReal (fun w => c * f₁ w) z = c * laplacianReal f₁ z := fun c {f₁} hf₁ => by
      have hx : partialX (fun w => c * f₁ w) =ᶠ[𝓝 z] fun w => c * partialX f₁ w :=
        Filter.eventually_of_mem (hU₀_open.mem_nhds hzU₀) fun w hw => by
          have d1 := ((hf₁.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          unfold partialX; rw [(d1.const_mul c).fderiv]; rfl
      have hy : partialY (fun w => c * f₁ w) =ᶠ[𝓝 z] fun w => c * partialY f₁ w :=
        Filter.eventually_of_mem (hU₀_open.mem_nhds hzU₀) fun w hw => by
          have d1 := ((hf₁.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          unfold partialY; rw [(d1.const_mul c).fderiv]; rfl
      have d1x : HasFDerivAt (partialX f₁) _ z :=
        ((((hf₁.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℂ)))).differentiableAt one_ne_zero).hasFDerivAt
      have d1y : HasFDerivAt (partialY f₁) _ z :=
        ((((hf₁.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := Complex.I))).differentiableAt one_ne_zero).hasFDerivAt
      have dx : HasFDerivAt (fun w => c * partialX f₁ w) _ z := d1x.const_mul c
      have dy : HasFDerivAt (fun w => c * partialY f₁ w) _ z := d1y.const_mul c
      change fderiv ℝ (partialX (fun w => c * f₁ w)) z 1 +
          fderiv ℝ (partialY (fun w => c * f₁ w)) z Complex.I = _
      rw [hx.fderiv_eq, hy.fderiv_eq, dx.fderiv, dy.fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]; unfold laplacianReal partialX partialY; ring
    have hT1 := hterm_lap 1 (by simp)
    have hT2 := hterm_lap (-1) (by simp)
    have hT3 := hterm_lap (-Complex.I) (by simp)
    have hT4 := hterm_lap Complex.I (by simp)
    rw [show Fraw = fun w => -Real.log ‖Z w‖ +
        ((-1 / 32 : ℝ) * (Real.exp ((gτ 1 w).re) * switchingPsi ‖Z w‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ (-1) w).re) * switchingPsi ‖Z w‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ (-Complex.I) w).re) * switchingPsi ‖Z w‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ Complex.I w).re) * switchingPsi ‖Z w‖)) from funext hFraw_decomp,
      hlap_add hPsi_props.1 ((((contDiffOn_const.mul hT1.1).add (contDiffOn_const.mul hT2.1)).add
        (contDiffOn_const.mul hT3.1)).add (contDiffOn_const.mul hT4.1)),
      hlap_add (((contDiffOn_const.mul hT1.1).add (contDiffOn_const.mul hT2.1)).add (contDiffOn_const.mul hT3.1))
        (contDiffOn_const.mul hT4.1),
      hlap_add ((contDiffOn_const.mul hT1.1).add (contDiffOn_const.mul hT2.1)) (contDiffOn_const.mul hT3.1),
      hlap_add (contDiffOn_const.mul hT1.1) (contDiffOn_const.mul hT2.1),
      hlap_smul _ hT1.1, hlap_smul _ hT2.1, hlap_smul _ hT3.1, hlap_smul _ hT4.1,
      (hPsi_props.2.2 z hzU₀).1]
    linarith [hT1.2 z hzU₀ hZlt1.le, hT2.2 z hzU₀ hZlt1.le, hT3.2 z hzU₀ hZlt1.le, hT4.2 z hzU₀ hZlt1.le]

end DualSmale.Step5a
end
