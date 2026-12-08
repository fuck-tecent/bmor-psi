import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Curvature

open scoped BigOperators Topology
open MeasureTheory Filter Set Finset Polynomial DualSmale GoldbachFirsthit

namespace GoldbachGrunsky
noncomputable section

/- The component and layer constructions below adapt the verified upstream TangentCnt
and FirstHit proofs by Dave Goel, copyright 2026, Apache License 2.0. They retain the
identification of the critical multiset with the disk factors to transfer the
multiplicity bound before constructing the radial product estimate. -/
section
open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Classical

private def HitBounds {m : ℕ} (P : ℂ[X]) (d : ℕ) (σ : ℝ) (u : Fin m → ℝ) : Prop :=
  ((∀ c ∈ criticalCopies P, 4 ≤ (criticalCopies P).count c) → (∏ j, u j) ≤ σ^(4/5:ℝ)) ∧
  ((10:ℝ)^75 ≤ d → 1/30 ≤ (1-Real.sqrt σ)/(1+Real.sqrt σ) →
    (1-Real.sqrt σ)/(1+Real.sqrt σ) ≤ 7/25 → (∀ j, 1-(u j)^2 ≤ 15488/d) →
    4*(996/1000)*((1-Real.sqrt σ)/(1+Real.sqrt σ)) ≤ (259/250)*(-Real.log (∏ j, u j)))

set_option maxHeartbeats 1200000 in
private lemma component_hit_bounds {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {c₁ zstar : ℂ} (hc₁_D : P.eval c₁ ∈ D) (hc₁_crit : P.derivative.eval c₁ = 0)
    (hV_noHoles : HasNoHoles (connectedComponentIn (P.eval ⁻¹' D) c₁))
    (hV_ne_univ : connectedComponentIn (P.eval ⁻¹' D) c₁ ≠ Set.univ)
    (hzstar_V : zstar ∈ connectedComponentIn (P.eval ⁻¹' D) c₁)
    {μ μ_inv : ℂ → ℂ}
    (hμ_diff : DifferentiableOn ℂ μ D)
    (hμ_bij : BijOn μ D (Metric.ball 0 1))
    (hμ_inv_cont : ContinuousOn μ_inv (Metric.ball 0 1))
    (hμ_inv_mem : ∀ w ∈ Metric.ball (0 : ℂ) 1, μ_inv w ∈ D)
    (hμ_left : ∀ z ∈ D, μ_inv (μ z) = z)
    (hμ_zstar : μ (P.eval zstar) = 0)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {γ₀ : ℝ → ℂ}
    (hγ₀_cont : ContinuousOn γ₀ (Ico 0 1))
    (hγ₀_V : ∀ τ ∈ Ico (0 : ℝ) 1, γ₀ τ ∈ connectedComponentIn (P.eval ⁻¹' D) c₁)
    (hγ₀_0 : γ₀ 0 = zstar)
    (hγ₀_val : ∀ τ ∈ Ico (0 : ℝ) 1, μ (P.eval (γ₀ τ)) = (τ : ℂ) * (σ : ℂ))
    (hγ₀_lim : Tendsto γ₀ (𝓝[<] 1) (𝓝 c₁))
    {ξ : ℂ → ℂ}
    (hξ_diff : DifferentiableOn ℂ ξ (connectedComponentIn (P.eval ⁻¹' D) c₁))
    (hξ_rhp : ∀ z ∈ connectedComponentIn (P.eval ⁻¹' D) c₁, 0 < (ξ z).re) :
    let V := connectedComponentIn (P.eval ⁻¹' D) c₁
    ∃ (m : ℕ) (pts : Fin m → ℂ) (u : Fin m → ℝ),
      ((List.ofFn pts : List ℂ) : Multiset ℂ) = (criticalCopies P).filter (fun c => c ∈ V) ∧
      (∀ j, 0 ≤ u j) ∧
      (∀ j, |(ξ zstar).re - (ξ (pts j)).re| / ((ξ zstar).re + (ξ (pts j)).re) ≤ u j) ∧
      (∀ j, u j < 1) ∧ HitBounds P d σ u := by
  intro V
  have hV_open : IsOpen V := hV_noHoles.1
  have hc₁_V : c₁ ∈ V := mem_connectedComponentIn hc₁_D
  -- Step 1: Riemann map `φ_V : V ≃ 𝔻` with `φ_V zstar = 0` (`ψ_V 0 = zstar`)
  obtain ⟨φ_V, ψ_V, hφ_diff, hψ_diff, hφ_bij, hψ_bij, hψφ, hφψ, hφ0, _, _⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hV_noHoles) hV_ne_univ hzstar_V
  have hψ0 : ψ_V 0 = zstar := by calc ψ_V 0 = ψ_V (φ_V zstar) := by rw [hφ0]
    _ = zstar := hψφ zstar hzstar_V
  -- Step 2: `B := μ ∘ P ∘ ψ_V : 𝔻 → 𝔻` is a proper holomorphic self-map of `𝔻`, hence a finite Blaschke product!
  let B : ℂ → ℂ := fun ζ => μ (P.eval (ψ_V ζ))
  have hB_diff : DifferentiableOn ℂ B (Metric.ball 0 1) := by
    intro ζ hζ
    have hψ_at : DifferentiableAt ℂ ψ_V ζ := hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)
    have hP_at : DifferentiableAt ℂ (fun z => P.eval z) (ψ_V ζ) := P.differentiableAt
    have hPz_D : P.eval (ψ_V ζ) ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₁ (hψ_bij.mapsTo hζ)
    have hμ_at : DifferentiableAt ℂ μ (P.eval (ψ_V ζ)) := hμ_diff.differentiableAt (hD_open.mem_nhds hPz_D)
    exact ((hμ_at.comp (ψ_V ζ) hP_at).comp ζ hψ_at).differentiableWithinAt
  have hB_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖B ζ‖ < 1 := fun ζ hζ =>
    mem_ball_zero_iff.mp (hμ_bij.mapsTo (connectedComponentIn_subset (P.eval ⁻¹' D) c₁ (hψ_bij.mapsTo hζ)))
  have hB_prop := proper_of_component_riemann_map hd hP hD_open hD_bdd hc₁_D
    hφ_diff hψ_bij hφψ hμ_bij hμ_inv_cont hμ_inv_mem hμ_left
  obtain ⟨k, lam, a, hlam, ha_lt, hB_blaschke⟩ :=
    proper_holomorphic_disk_is_blaschke hB_diff hB_maps hB_prop
  have hB0 : B 0 = 0 := by dsimp [B]; rw [hψ0, hμ_zstar]
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hkeq
    have h1 := hB_blaschke 0 (Metric.mem_ball_self zero_lt_one)
    rw [hB0] at h1
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
    have h2 := congrArg norm h1
    rw [norm_zero, hlam] at h2
    norm_num at h2
  have hS_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  let B_bl : ℂ → ℂ := fun ζ => lam * ∏ j : Fin k, (ζ - a j) / (1 - star (a j) * ζ)
  have hB_eq_bl : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, B ζ = B_bl ζ := fun ζ hζ => by
    simpa [B_bl, mobiusDisk] using hB_blaschke ζ hζ
  -- Step 3: Apply `lemma_2_3_blaschke_critical_product` along `γ := φ_V ∘ γ₀` to `φ_V c₁`!
  let γ : ℝ → ℂ := fun τ => φ_V (γ₀ τ)
  have hγ_cont : ContinuousOn γ (Ico 0 1) := hφ_diff.continuousOn.comp hγ₀_cont hγ₀_V
  have hγ_ball : ∀ τ ∈ Ico (0 : ℝ) 1, γ τ ∈ Metric.ball (0 : ℂ) 1 := fun τ hτ =>
    hφ_bij.mapsTo (hγ₀_V τ hτ)
  have hγ0 : γ 0 = 0 := by dsimp [γ]; rw [hγ₀_0, hφ0]
  have hγ_val : ∀ τ ∈ Ico (0 : ℝ) 1, B_bl (γ τ) = (τ : ℂ) * (σ : ℂ) := by
    intro τ hτ
    rw [← hB_eq_bl (γ τ) (hγ_ball τ hτ)]
    dsimp [B, γ]
    rw [hψφ _ (hγ₀_V τ hτ), hγ₀_val τ hτ]
  have hc₁_ball : φ_V c₁ ∈ Metric.ball (0 : ℂ) 1 := hφ_bij.mapsTo hc₁_V
  have hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 (φ_V c₁)) :=
    (hφ_diff.differentiableAt (hV_open.mem_nhds hc₁_V)).continuousAt.tendsto.comp hγ₀_lim
  have hB_deriv_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      deriv B_bl ζ = deriv μ (P.eval (ψ_V ζ)) * P.derivative.eval (ψ_V ζ) * deriv ψ_V ζ := by
    intro ζ hζ
    have hev : B_bl =ᶠ[𝓝 ζ] B :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hζ) (fun w hw => (hB_eq_bl w hw).symm)
    rw [hev.deriv_eq]
    have hψ_at : HasDerivAt ψ_V (deriv ψ_V ζ) ζ :=
      (hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hP_at : HasDerivAt (fun z => P.eval z) (P.derivative.eval (ψ_V ζ)) (ψ_V ζ) :=
      P.hasDerivAt (ψ_V ζ)
    have hPz_D : P.eval (ψ_V ζ) ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₁ (hψ_bij.mapsTo hζ)
    have hμ_at : HasDerivAt μ (deriv μ (P.eval (ψ_V ζ))) (P.eval (ψ_V ζ)) :=
      (hμ_diff.differentiableAt (hD_open.mem_nhds hPz_D)).hasDerivAt
    have hcomp := (hμ_at.comp (ψ_V ζ) hP_at).comp ζ hψ_at
    simpa [B, Function.comp_def, mul_assoc] using hcomp.deriv
  have hc₁_B_crit : deriv B_bl (φ_V c₁) = 0 := by
    rw [hB_deriv_eq (φ_V c₁) hc₁_ball, hψφ c₁ hc₁_V, hc₁_crit, mul_zero, zero_mul]
  obtain ⟨m, u_c, q, hu_lt, hq_diff, hq_ne, hfac, hzeros, hbase, _⟩ :=
    lemma_2_3_blaschke_critical_product Finset.univ hS_ne lam hlam a (fun j _ => ha_lt j)
      (by change B_bl 0 = 0; rw [← hB_eq_bl 0 (Metric.mem_ball_self zero_lt_one), hB0])
      σ hσ0 hσ1 γ hγ_cont hγ_ball hγ0 hγ_val (φ_V c₁) hc₁_ball hγ_lim hc₁_B_crit
  -- Step 4: Map critical copies `pts j := ψ_V (u_c j)` and verify exact multiset equality!
  let pts : Fin m → ℂ := fun j => ψ_V (u_c j)
  let u_rad : Fin m → ℝ := fun j => ‖u_c j‖
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0; have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
  have hmultiset : ((List.ofFn pts : List ℂ) : Multiset ℂ) = (criticalCopies P).filter (fun c => c ∈ V) := by
    ext c
    by_cases hcV : c ∈ V
    · rw [Multiset.count_filter_of_pos hcV]
      set ζ : ℂ := φ_V c
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := hφ_bij.mapsTo hcV
      have hψζ : ψ_V ζ = c := hψφ c hcV
      have hcnt_pts : ((List.ofFn pts : List ℂ) : Multiset ℂ).count c =
          ((List.ofFn u_c : List ℂ) : Multiset ℂ).count ζ := by
        have h1 : ∀ j : Fin m, pts j = c ↔ u_c j = ζ := fun j => by
          constructor
          · intro heq; exact hψ_bij.injOn (mem_ball_zero_iff.mpr (hu_lt j)) hζ_ball (heq.trans hψζ.symm)
          · intro heq; dsimp [pts]; rw [heq, hψζ]
        rw [multiset_count_ofFn, multiset_count_ofFn]
        congr 1; ext j; simp [h1 j]
      rw [hcnt_pts]
      -- Compare `analyticOrderAt (deriv B_bl) ζ` two ways!
      have hord1 : analyticOrderAt (deriv B_bl) ζ =
          ((((List.ofFn u_c : List ℂ) : Multiset ℂ).count ζ : ℕ) : ℕ∞) := by
        have hev : deriv B_bl =ᶠ[𝓝 ζ] fun z => (∏ j : Fin m, (z - u_c j) / (1 - star (u_c j) * z)) * q z :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hζ_ball) (fun w hw => hfac w hw)
        rw [analyticOrderAt_congr hev]
        exact analyticOrderAt_blaschke_crit_fac hu_lt hq_diff hq_ne hζ_ball
      have hord2 : analyticOrderAt (deriv B_bl) ζ = (((criticalCopies P).count c : ℕ) : ℕ∞) := by
        have hev : deriv B_bl =ᶠ[𝓝 ζ]
            fun w => (deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) * P.derivative.eval (ψ_V w) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hζ_ball] with w hw
          rw [hB_deriv_eq w hw]; ring
        rw [analyticOrderAt_congr hev]
        have hψ_an : AnalyticAt ℂ ψ_V ζ := hψ_diff.analyticAt (Metric.isOpen_ball.mem_nhds hζ_ball)
        have hψ'_an : AnalyticAt ℂ (deriv ψ_V) ζ := hψ_an.deriv
        have hψ'_ne : deriv ψ_V ζ ≠ 0 := deriv_ne_zero_of_injOn Metric.isOpen_ball hψ_diff hψ_bij.injOn ζ hζ_ball
        have hPc_D : P.eval c ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₁ hcV
        have hμ'_an : AnalyticAt ℂ (fun w => deriv μ (P.eval (ψ_V w))) ζ := by
          have h1 : AnalyticAt ℂ (deriv μ) (P.eval c) :=
            (hμ_diff.analyticAt (hD_open.mem_nhds hPc_D)).deriv
          have h2 : AnalyticAt ℂ (fun w => P.eval (ψ_V w)) ζ :=
            AnalyticAt.comp (g := fun y => P.eval y) (f := ψ_V)
              (by rw [hψζ]; exact (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) c (Set.mem_univ c)) hψ_an
          exact AnalyticAt.comp (g := deriv μ) (f := fun w => P.eval (ψ_V w)) (by rw [hψζ]; exact h1) h2
        have hμ'_ne : deriv μ (P.eval (ψ_V ζ)) ≠ 0 := by
          rw [hψζ]; exact deriv_ne_zero_of_injOn hD_open hμ_diff hμ_bij.injOn (P.eval c) hPc_D
        have hfac_an : AnalyticAt ℂ (fun w => deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) ζ :=
          hμ'_an.mul hψ'_an
        have hfac_ord : analyticOrderAt (fun w => deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) ζ = 0 :=
          hfac_an.analyticOrderAt_eq_zero.mpr (mul_ne_zero hμ'_ne hψ'_ne)
        have hP'_an : AnalyticAt ℂ (fun w => P.derivative.eval (ψ_V w)) ζ :=
          AnalyticAt.comp (g := fun y => P.derivative.eval y) (f := ψ_V)
            (by rw [hψζ]; exact (P.derivative.differentiable.differentiableOn.analyticOnNhd isOpen_univ) c (Set.mem_univ c)) hψ_an
        change analyticOrderAt ((fun w => deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) * (fun w => P.derivative.eval (ψ_V w))) ζ = _
        rw [analyticOrderAt_mul hfac_an hP'_an, hfac_ord, zero_add,
          analyticOrderAt_poly_comp_bihol hP'_ne hψ_an hψ'_ne, hψζ]
        rfl
      have hcast : ((((List.ofFn u_c : List ℂ) : Multiset ℂ).count ζ : ℕ) : ℕ∞) =
          (((criticalCopies P).count c : ℕ) : ℕ∞) := hord1.symm.trans hord2
      exact Nat.cast_injective hcast
    · rw [Multiset.count_filter_of_neg hcV]
      refine Multiset.count_eq_zero.mpr fun hmem => ?_
      rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hmem) with ⟨j, rfl⟩
      exact hcV (hψ_bij.mapsTo (mem_ball_zero_iff.mpr (hu_lt j)))
  -- Step 5: Schwarz–Pick for `ξ ∘ ψ_V : 𝔻 → ℍ`
  have hsp : ∀ j : Fin m, |(ξ zstar).re - (ξ (pts j)).re| / ((ξ zstar).re + (ξ (pts j)).re) ≤ u_rad j := by
    intro j
    have hcomp_diff : DifferentiableOn ℂ (fun ζ => ξ (ψ_V ζ)) (Metric.ball 0 1) :=
      hξ_diff.comp hψ_diff hψ_bij.mapsTo
    have hcomp_rhp : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (ξ (ψ_V ζ)).re :=
      fun ζ hζ => hξ_rhp (ψ_V ζ) (hψ_bij.mapsTo hζ)
    have h1 := schwarz_pick_disk_to_rhp hcomp_diff hcomp_rhp (mem_ball_zero_iff.mpr (hu_lt j))
    simpa [hψ0, pts, u_rad] using h1
  refine ⟨m,pts,u_rad,hmultiset,fun j => norm_nonneg _,hsp,hu_lt,?_,?_⟩
  · intro hM
    have hrep (j : Fin m) : 4 ≤ (Finset.univ.filter (fun i => u_c i = u_c j)).card := by
      have hjV : pts j ∈ V := hψ_bij.mapsTo (mem_ball_zero_iff.mpr (hu_lt j))
      have hjmem : pts j ∈ ((List.ofFn pts : List ℂ) : Multiset ℂ) := by simp [List.mem_ofFn]
      rw [hmultiset] at hjmem
      have H := hM _ (Multiset.mem_filter.mp hjmem).1
      have hcnt := congrArg (fun s : Multiset ℂ => s.count (pts j)) hmultiset
      rw [Multiset.count_filter_of_pos hjV, multiset_count_ofFn] at hcnt
      have hsite (i : Fin m) : pts i = pts j ↔ u_c i = u_c j :=
        ⟨fun he => hψ_bij.injOn (mem_ball_zero_iff.mpr (hu_lt i)) (mem_ball_zero_iff.mpr (hu_lt j)) he,
          fun he => congrArg ψ_V he⟩
      rw [← hcnt] at H
      simpa only [hsite] using H
    have hprod_le := ramified_blaschke_product a lam hlam ha_lt u_c hu_lt hrep B_bl
      (fun _ => rfl) (fun w hw => by
        rw [← hB_eq_bl w (mem_ball_zero_iff.mpr hw)]
        exact hB_maps w (mem_ball_zero_iff.mpr hw))
      q hq_diff hq_ne hfac hS_ne hσ0 hσ1 γ hγ_cont hγ_ball hγ0 hγ_val
      (φ_V c₁) hc₁_ball hγ_lim hc₁_B_crit
    exact hprod_le
  · intro hd' hlo hhi hcollar
    exact effective_first_hit_gain a lam hlam ha_lt u_c hu_lt hd' hcollar q hq_diff hq_ne hS_ne hσ0 hσ1
      hlo hhi hbase γ hγ_cont hγ_ball hγ0 (φ_V c₁) hc₁_ball hγ_lim
      ((hzeros _ hc₁_ball).mp hc₁_B_crit) hγ_val hfac


set_option maxHeartbeats 1200000 in
private lemma section2_hit_heights {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {f : ℂ → ℂ} {ρ : ℝ} {v c₁ : ℂ}
    (hinv : IsFirstInverseBranch P f ρ) (hsing : IsFirstSingularTarget P f ρ v c₁)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    let r : ℝ := Real.sqrt h
    let s : ℝ := ratPosS r
    let t : ℝ := ratPosLowerT r
    let w : ℝ := ratPosW r
    let σ : ℝ := ratPosSigma r
    ∃ (m : ℕ) (pts : Fin m → ℂ) (X : ℝ) (u : Fin m → ℝ) (x : ℂ → ℝ),
      ((List.ofFn pts : List ℂ) : Multiset ℂ) ≤
        (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h) ∧
      0 < X ∧ comparisonJReal t w ≤ X ∧
      (∀ j, 0 < x (pts j)) ∧ (∀ j, 0 ≤ u j) ∧
      (∀ j, |X - x (pts j)| / (X + x (pts j)) ≤ u j) ∧
      (∀ j, u j < 1) ∧ HitBounds P d σ u ∧
      (∀ j, 2 * x (pts j) / ((d : ℝ) * s ^ 2) ≤ ‖v‖ ^ 2 / ‖pts j‖ ^ 2) := by
  intro r s t w σ
  have hρ : 0 < ρ := hinv.1
  have hv_norm : ‖v‖ = ρ := hsing.1
  have hv_pos : 0 < ‖v‖ := hv_norm.symm ▸ hρ
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hr0 : 0 < r := Real.sqrt_pos.mpr hh0
  have hr1 : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hh0) hh1
  have hr2 : r ^ 2 = h := Real.sq_sqrt (le_of_lt hh0)
  have hs_eq : s = 1 - 3 * h / 8 := by dsimp [s, ratPosS, ratPosA]; rw [hr2]; ring
  have hs_gt : 1 / 2 < s := by rw [hs_eq]; linarith
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by dsimp [t, ratPosLowerT]; linarith
  set T : ℝ := ratPosUpperT r
  have hw_gt_t : t < w := by
    dsimp [t, w, ratPosLowerT, ratPosW]
    have : s < s / r := (lt_div_iff₀ hr0).mpr (by nlinarith)
    linarith
  have hT_gt_w : w < T := by
    dsimp [w, T, ratPosW, ratPosUpperT]
    have hr_sq : r ^ 2 < r := by nlinarith [hr0, hr1]
    have : s / r < s / r ^ 2 := by
      rw [div_lt_div_iff₀ hr0 (sq_pos_of_pos hr0)]
      nlinarith [hs_pos]
    linarith
  have hT_pos : 0 < T := lt_trans (lt_trans ht_pos hw_gt_t) hT_gt_w
  have hw_pos : 0 < w := lt_trans ht_pos hw_gt_t
  obtain ⟨hσ0, hσ1, hH1, _⟩ := lemma_2_5_rat_pos r hr0 hr1
  obtain ⟨_, _, hJH⟩ := thm_1_3_comparisonJ_identities r hr0 hr1
  obtain ⟨hG_diff, _, hG_maps, ⟨C_G, hG_asymp⟩, hG_w⟩ := comparisonG_properties hr0 hr1
  -- Obtain tangent-disc uniformization `ξ : Us ≃ ℍ`
  obtain ⟨hUs_noHoles, hc₁_Us, hf_inter_Us, _, ξ, hξ_diff, hξ_bij, ⟨R₀, C₀, hR₀, hW_asymp⟩, hcor⟩ :=
    exists_tangentDisc_uniformization hd hP hinv hsing hs_gt
  set Us : Set ℂ := connectedComponentIn (P.eval ⁻¹' tangentDisc v s) c₁
  -- Step 1: Lower bound `comparisonJReal t w ≤ X := (ξ (f (r * v))).re` via `julia_lemma_rhp` on `F ∘ comparisonG t`!
  set zstar : ℂ := f ((r : ℂ) * v)
  let F : ℂ → ℂ := fun W => ξ (f ((s : ℂ) * v / (W + (1 / 2 : ℂ))))
  have hΩ_mem : ∀ W : ℂ, 0 < W.re → s < ‖W + (1 / 2 : ℂ)‖ →
      (s : ℂ) * v / (W + (1 / 2 : ℂ)) ∈ Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s := by
    intro W hWre hWs
    have hW12_ne : W + (1 / 2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_trans hs_pos hWs)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hs_pos), hv_norm, div_lt_iff₀ (lt_trans hs_pos hWs)]
      nlinarith
    · have hw_ne : (s : ℂ) * v / (W + (1 / 2 : ℂ)) ≠ 0 :=
        div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)) hv_ne) hW12_ne
      rw [mem_tangentDisc_iff_re_pos hs_pos hw_ne]
      have h1 : (s : ℂ) * v / ((s : ℂ) * v / (W + (1 / 2 : ℂ))) - (1 / 2 : ℂ) = W := by
        have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
        field_simp [hsc, hv_ne, hW12_ne]; ring
      rwa [h1]
  let FG : ℂ → ℂ := fun u => F (comparisonG t u)
  have hFG_diff : DifferentiableOn ℂ FG rightHalfPlane := by
    intro u hu
    have hGm := hG_maps u hu
    have hG_at : DifferentiableAt ℂ (comparisonG t) u :=
      hG_diff.differentiableAt (isOpen_rightHalfPlane.mem_nhds hu)
    have hW12_ne : comparisonG t u + (1 / 2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_trans hs_pos hGm.2)
    have hdiv_at : DifferentiableAt ℂ (fun W => (s : ℂ) * v / (W + (1 / 2 : ℂ))) (comparisonG t u) :=
      (differentiableAt_const _).div (differentiableAt_id.add (differentiableAt_const _)) hW12_ne
    have hf_at : DifferentiableAt ℂ f ((s : ℂ) * v / (comparisonG t u + (1 / 2 : ℂ))) :=
      hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hΩ_mem _ hGm.1 hGm.2).1)
    have hξ_at : DifferentiableAt ℂ ξ (f ((s : ℂ) * v / (comparisonG t u + (1 / 2 : ℂ)))) :=
      hξ_diff.differentiableAt (hUs_noHoles.1.mem_nhds (hf_inter_Us _ (hΩ_mem _ hGm.1 hGm.2)))
    have h1 : DifferentiableAt ℂ (fun W => f ((s : ℂ) * v / (W + (1 / 2 : ℂ)))) (comparisonG t u) :=
      DifferentiableAt.comp (g := f) (f := fun W => (s : ℂ) * v / (W + (1 / 2 : ℂ))) (comparisonG t u) hf_at hdiv_at
    have h2 : DifferentiableAt ℂ F (comparisonG t u) :=
      DifferentiableAt.comp (g := ξ) (f := fun W => f ((s : ℂ) * v / (W + (1 / 2 : ℂ)))) (comparisonG t u) hξ_at h1
    exact (DifferentiableAt.comp (g := F) (f := comparisonG t) u h2 hG_at).differentiableWithinAt
  have hFG_rhp : ∀ u ∈ rightHalfPlane, 0 < (FG u).re := fun u hu =>
    hξ_bij.mapsTo (hf_inter_Us _ (hΩ_mem _ (hG_maps u hu).1 (hG_maps u hu).2))
  have hFG_asymp : ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ‖FG (M : ℂ) - (M : ℂ)‖ ≤ C := by
    let B : ℝ := max 1 (R₀ + max C_G 0 + 1)
    have hcont : ContinuousOn (fun M : ℝ => ‖FG (M : ℂ) - (M : ℂ)‖) (Icc 1 B) :=
      continuous_norm.comp_continuousOn
        ((hFG_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
          (fun M hM => by change 0 < ((M : ℂ)).re; simp; linarith [hM.1])).sub Complex.continuous_ofReal.continuousOn)
    obtain ⟨M₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, left_mem_Icc.mpr (le_max_left _ _)⟩ hcont
    refine ⟨max (C₀ + C_G) ‖FG (M₀ : ℂ) - (M₀ : ℂ)‖, fun M hM => ?_⟩
    by_cases hMB : M ≤ B
    · exact (hmax ⟨hM, hMB⟩).trans (le_max_right _ _)
    · push Not at hMB
      have hM_rhp : (M : ℂ) ∈ rightHalfPlane := by change 0 < ((M : ℂ)).re; simp; linarith
      have hGm := hG_maps (M : ℂ) hM_rhp
      have hG_diff_le := hG_asymp M hM
      have hG_norm : R₀ ≤ ‖comparisonG t (M : ℂ)‖ := by
        have htri := norm_sub_norm_le (M : ℂ) (comparisonG t (M : ℂ))
        rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
        have : R₀ + max C_G 0 + 1 < M := lt_of_le_of_lt (le_max_right _ _) hMB
        linarith [le_max_left C_G 0]
      have hF_bd := hW_asymp (comparisonG t (M : ℂ)) hGm.1 hGm.2 hG_norm
      have htri2 : ‖FG (M : ℂ) - (M : ℂ)‖ ≤
          ‖F (comparisonG t (M : ℂ)) - comparisonG t (M : ℂ)‖ + ‖comparisonG t (M : ℂ) - (M : ℂ)‖ := by
        have heq : FG (M : ℂ) - (M : ℂ) =
            (F (comparisonG t (M : ℂ)) - comparisonG t (M : ℂ)) + (comparisonG t (M : ℂ) - (M : ℂ)) := by
          dsimp [FG]; ring
        rw [heq]; exact norm_add_le _ _
      exact (by linarith : ‖FG (M : ℂ) - (M : ℂ)‖ ≤ C₀ + C_G).trans (le_max_left _ _)
  have hJ_pos : 0 < comparisonJReal t w := by
    have h1 : 0 < s ^ 2 * (1 - r ^ 2) := mul_pos (sq_pos_of_pos hs_pos) (by rw [hr2]; linarith)
    have h2 : 0 < 2 * comparisonJReal t w / (s ^ 2 * (1 - r ^ 2)) := by rw [hJH]; linarith
    have h3 := (div_pos_iff_of_pos_right h1).mp h2
    linarith
  have hFG_J : FG (comparisonJReal t w : ℂ) = ξ zstar := by
    dsimp [FG, F, zstar]
    rw [hG_w]
    congr 2
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    have hw12 : (w : ℂ) + (1 / 2 : ℂ) = (s : ℂ) / (r : ℂ) := by dsimp [w, ratPosW]; push_cast; ring
    rw [hw12]; field_simp [hrc, hsc]
  have hX_low : comparisonJReal t w ≤ (ξ zstar).re := by
    have hj := julia_lemma_rhp hFG_diff hFG_rhp hFG_asymp (z := (comparisonJReal t w : ℂ)) (by simpa using hJ_pos)
    rwa [hFG_J, Complex.ofReal_re] at hj
  -- Step 2: Half-disc domain `D_half` and preimage component `V_half ⊆ layerDomain P v c₁ h`
  let W_fn : ℂ → ℂ := fun z => (s : ℂ) * v / P.eval z - (1 / 2 : ℂ)
  let W_targ : ℂ → ℂ := fun z => (s : ℂ) * v / z - (1 / 2 : ℂ)
  set D_half : Set ℂ := {z ∈ tangentDisc v s | ‖W_targ z‖ < T}
  have hD_sub_Δ : D_half ⊆ tangentDisc v s := fun _ h => h.1
  have hD_ne0 : ∀ z ∈ D_half, z ≠ 0 := by
    intro z hz h0
    have h1 : ‖z - (s : ℂ) * v‖ < s * ‖v‖ := hz.1
    rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
    exact lt_irrefl _ h1
  have hD_open : IsOpen D_half := by
    have hΔ_open : IsOpen (tangentDisc v s) :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzΔ, hzT⟩
    have hz_ne : z ≠ 0 := hD_ne0 z ⟨hzΔ, hzT⟩
    have hcont : ContinuousAt W_targ z :=
      (continuousAt_const.div continuousAt_id hz_ne).sub continuousAt_const
    exact Filter.inter_mem (hΔ_open.mem_nhds hzΔ)
      (hcont.norm.preimage_mem_nhds (Iio_mem_nhds hzT))
  have hD_bdd : Bornology.IsBounded D_half := by
    refine (Metric.isBounded_ball (x := (s : ℂ) * v) (r := s * ‖v‖)).subset (hD_sub_Δ.trans ?_)
    intro z hz; simpa [tangentDisc, Metric.mem_ball, dist_eq_norm] using hz
  have hc₁_D : P.eval c₁ ∈ D_half := by
    have hv_Δ : v ∈ tangentDisc v s := by
      change ‖v - (s : ℂ) * v‖ < s * ‖v‖
      have : v - (s : ℂ) * v = ((1 - s : ℝ) : ℂ) * v := by push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) hv_pos
    refine ⟨hsing.2.2.1.symm ▸ hv_Δ, ?_⟩
    rw [hsing.2.2.1]
    have hWv : W_targ v = (t : ℂ) := by
      dsimp [W_targ, t, ratPosLowerT]; rw [mul_div_cancel_right₀ _ hv_ne]; push_cast; ring
    rw [hWv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
    exact lt_trans hw_gt_t hT_gt_w
  set V_half : Set ℂ := connectedComponentIn (P.eval ⁻¹' D_half) c₁
  have hV_sub_Us : V_half ⊆ Us :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hc₁_D)
      ((connectedComponentIn_subset _ c₁).trans (preimage_mono hD_sub_Δ))
  -- Identify `V_half` with `connectedComponentIn {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} c₁` for `hasNoHoles_halfDisc_preimage_component`!
  have hV_eq_Us : V_half = connectedComponentIn {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} c₁ := by
    have hsub1 : V_half ⊆ {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} := by
      intro z hz
      have hzD : P.eval z ∈ D_half := connectedComponentIn_subset (P.eval ⁻¹' D_half) c₁ hz
      exact ⟨hV_sub_Us hz, (mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 _ hzD)).mp hzD.1, hzD.2⟩
    have hsub2 : {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} ⊆ P.eval ⁻¹' D_half := by
      rintro z ⟨hzUs, _, hzT⟩
      exact ⟨connectedComponentIn_subset (P.eval ⁻¹' tangentDisc v s) c₁ hzUs, hzT⟩
    exact subset_antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hc₁_D) hsub1)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn ⟨hc₁_Us, (mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 _ hc₁_D)).mp hc₁_D.1, hc₁_D.2⟩)
        ((connectedComponentIn_subset _ c₁).trans hsub2))
  have hW_fn_diff : DifferentiableOn ℂ W_fn Us := by
    intro z hz
    have hPz_ne : P.eval z ≠ 0 := by
      intro h0
      have h1 : ‖P.eval z - (s : ℂ) * v‖ < s * ‖v‖ := connectedComponentIn_subset _ c₁ hz
      rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
      exact lt_irrefl _ h1
    exact ((differentiableAt_const _).div P.differentiableAt hPz_ne |>.sub (differentiableAt_const _)).differentiableWithinAt
  have hV_noHoles : HasNoHoles V_half := by
    rw [hV_eq_Us]
    exact hasNoHoles_halfDisc_preimage_component hUs_noHoles hW_fn_diff hT_pos hc₁_Us
      ((mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 _ hc₁_D)).mp hc₁_D.1) hc₁_D.2
  have hV_ne_univ : V_half ≠ univ := fun huniv => by
    have h0 : P.eval 0 ∈ D_half := connectedComponentIn_subset (P.eval ⁻¹' D_half) c₁ (by change (0 : ℂ) ∈ V_half; rw [huniv]; trivial)
    exact hD_ne0 _ h0 hP.2.1
  -- Show `V_half ⊆ layerDomain P v c₁ h`!
  have hV_sub_Ch : V_half ⊆ layerDomain P v c₁ h := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hc₁_D) ?_
    intro z hz
    have hzD : P.eval z ∈ D_half := connectedComponentIn_subset (P.eval ⁻¹' D_half) c₁ hz
    have hPz_ne : P.eval z ≠ 0 := hD_ne0 _ hzD
    refine ⟨by simpa [tangentDisc, hs_eq] using hzD.1, ?_⟩
    have htri : ‖(s : ℂ) * v / P.eval z‖ ≤ ‖W_targ (P.eval z)‖ + 1 / 2 := by
      have heq : (s : ℂ) * v / P.eval z = W_targ (P.eval z) + (1 / 2 : ℂ) := by dsimp [W_targ]; ring
      rw [heq]
      calc ‖W_targ (P.eval z) + (1 / 2 : ℂ)‖ ≤ ‖W_targ (P.eval z)‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ = ‖W_targ (P.eval z)‖ + 1 / 2 := by norm_num
    have hlt_T : ‖(s : ℂ) * v / P.eval z‖ < s / h := by
      have hT12 : T + 1 / 2 = s / h := by dsimp [T, ratPosUpperT]; rw [hr2]; ring
      linarith [hzD.2]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at hlt_T
    have hPz_pos : 0 < ‖P.eval z‖ := norm_pos_iff.mpr hPz_ne
    rw [div_lt_div_iff₀ hPz_pos hh0] at hlt_T
    nlinarith [hs_pos]
  -- Step 3: Biholomorphism `μ : D_half ≃ 𝔻` via `W_targ ↦ halfDiscU T ↦ (U - U₀) / (U + U₀)`!
  set U₀ : ℝ := 1 / w - w / T ^ 2
  set U₁ : ℝ := 1 / t - t / T ^ 2
  have hU₀_pos : 0 < U₀ := by
    dsimp [U₀]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) hw_pos]; nlinarith
  have hU₁_pos : 0 < U₁ := by
    dsimp [U₁]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) ht_pos]; nlinarith
  have hU_sigma : (U₁ - U₀) / (U₁ + U₀) = σ := by
    have hU1_sub : U₁ - U₀ = (w - t) * (T ^ 2 + t * w) / (t * w * T ^ 2) := by
      dsimp [U₁, U₀]; field_simp [ne_of_gt ht_pos, ne_of_gt hw_pos, ne_of_gt hT_pos]; ring
    have hU1_add : U₁ + U₀ = (w + t) * (T ^ 2 - t * w) / (t * w * T ^ 2) := by
      dsimp [U₁, U₀]; field_simp [ne_of_gt ht_pos, ne_of_gt hw_pos, ne_of_gt hT_pos]; ring
    rw [hU1_sub, hU1_add, div_div_div_cancel_right₀ (by positivity : t * w * T ^ 2 ≠ 0)]
    dsimp [σ, ratPosSigma, w, t, T]
    have hwt : ratPosW r + ratPosLowerT r ≠ 0 := by linarith [show w = ratPosW r from rfl, show t = ratPosLowerT r from rfl]
    have hTw : ratPosUpperT r ^ 2 - ratPosLowerT r * ratPosW r ≠ 0 := by
      nlinarith [show T = ratPosUpperT r from rfl, show w = ratPosW r from rfl, show t = ratPosLowerT r from rfl]
    field_simp [hwt, hTw]
  obtain ⟨hU_diff, hUinv_diff, hU_bij, hU_left, hU_right⟩ := halfDiscU_bijOn_rhp hT_pos
  set H_T : Set ℂ := {W : ℂ | 0 < W.re ∧ ‖W‖ < T}
  let κ : ℂ → ℂ := fun u => (u - (U₀ : ℂ)) / (u + (U₀ : ℂ))
  let κ_inv : ℂ → ℂ := fun ζ => (U₀ : ℂ) * (1 + ζ) / (1 - ζ)
  let μ : ℂ → ℂ := fun z => κ (halfDiscU T (W_targ z))
  let μ_inv : ℂ → ℂ := fun ζ => (s : ℂ) * v / (halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ))
  obtain ⟨hμ_diff, hμ_bij, hμ_inv_cont, hμ_inv_mem, hμ_left⟩ :=
    section2_layer_mu_bij hv_ne hs_pos hT_pos hU₀_pos
  obtain ⟨hzstar_V, hμ_zstar, γ₀, hγ₀_cont, hγ₀_V, hγ₀_0, hγ₀_val, hγ₀_lim⟩ :=
    section2_layer_lift_gamma hinv hsing hr0 hr1 hs_gt hσ0 hσ1 hU_sigma hc₁_D hV_noHoles
  -- Step 5: Apply shared component Blaschke engine and assemble!
  obtain ⟨m, pts, u, hpts, hu_nn, hsp, hu_lt, hprod⟩ :=
    component_hit_bounds hd hP hD_open hD_bdd hc₁_D hsing.2.1
      hV_noHoles hV_ne_univ hzstar_V hμ_diff hμ_bij hμ_inv_cont hμ_inv_mem hμ_left hμ_zstar
      hσ0 hσ1 hγ₀_cont hγ₀_V hγ₀_0 hγ₀_val hγ₀_lim
      (hξ_diff.mono hV_sub_Us) (fun z hz => hξ_bij.mapsTo (hV_sub_Us hz))
  have hpts_in_V : ∀ j : Fin m, pts j ∈ V_half := fun j => by
    have hmem : pts j ∈ ((List.ofFn pts : List ℂ) : Multiset ℂ) := by simp [List.mem_ofFn]
    rw [hpts] at hmem
    exact (Multiset.mem_filter.mp hmem).2
  have hpts_le_Ch : ((List.ofFn pts : List ℂ) : Multiset ℂ) ≤
      (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h) := by
    rw [hpts]
    rw [Multiset.le_iff_count]
    intro c
    by_cases hcV : c ∈ V_half
    · rw [Multiset.count_filter_of_pos hcV, Multiset.count_filter_of_pos (hV_sub_Ch hcV)]
    · rw [Multiset.count_filter_of_neg hcV]; exact Nat.zero_le _
  refine ⟨m, pts, (ξ zstar).re, u, fun z => (ξ z).re, hpts_le_Ch,
    hξ_bij.mapsTo (hV_sub_Us hzstar_V), hX_low,
    fun j => hξ_bij.mapsTo (hV_sub_Us (hpts_in_V j)), hu_nn, hsp, hu_lt, hprod, ?_⟩
  intro j
  exact (hcor (pts j) (hV_sub_Us (hpts_in_V j))).1

end

/-- All critical copies of multiplicity at least four give the stronger first-hit layer profile. -/
theorem ramified_profile_proved : RamifiedProfile := by
  classical
  intro d ζ hd hz hmul
  have hn : 0 < d-1 := by omega
  have hs : d-1+1 = d := by omega
  let P := criticalPolynomial ζ
  have hP : IsNormalized d P := by
    refine ⟨(criticalPolynomial_degree hn ζ hz).trans hs,criticalPolynomial_eval_zero ζ,?_⟩
    simp [P,criticalPolynomial_derivative_eval]
  have hM (c : ℂ) (hc : c ∈ criticalCopies P) : 4 ≤ (criticalCopies P).count c := by
    change c ∈ (criticalPolynomial ζ).derivative.roots at hc
    change 4 ≤ (criticalPolynomial ζ).derivative.roots.count c
    rw [criticalPolynomial_roots ζ hz] at hc ⊢
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hc
    rw [Fin.univ_val_map, DualSmale.Proofs.multiset_count_ofFn]
    exact hmul j
  obtain ⟨f,ρ,A,c,hbr,hsg⟩ := DualSmale.Proofs.exists_first_inverse_branch_and_singular_target
    d (by omega) P hP
  refine ⟨ρ,hbr.1,?_⟩
  intro h hh
  let r := Real.sqrt h
  have hr : 0 < r := Real.sqrt_pos.mpr hh.1
  have hr1 : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hh.1.le hh.2
  have hr2 : r^2=h := Real.sq_sqrt hh.1.le
  obtain ⟨m,pts,X,u,x,hpts,hX,hJ,hx,hu,hsp,_,hprod,hker⟩ :=
    section2_hit_heights (by omega) hP hbr hsg hh.1 hh.2
  obtain ⟨hσ0,hσ1,_,_⟩ := DualSmale.Proofs.lemma_2_5_rat_pos r hr hr1
  let v := (ratPosSigma r)^(1/10:ℝ)
  have hv : 0 < v := Real.rpow_pos_of_pos hσ0 _
  have hv1 : v < 1 := Real.rpow_lt_one hσ0.le hσ1 (by norm_num)
  have hpow (k : ℕ) : v^k = (ratPosSigma r)^((1/10:ℝ)*k) := by
    rw [Real.rpow_mul hσ0.le, Real.rpow_natCast]
  have he : v^10 = ratPosSigma r := by rw [hpow]; norm_num
  have he8 : v^8 = (ratPosSigma r)^(4/5:ℝ) := by rw [hpow]; norm_num
  have HH := local_ramified_mass (P:=P) (A:=A) (c:=c) (d:=d) (by omega) hP.1
    hr hr1 hv hv1 he pts u (fun j => x (pts j)) X (hr2 ▸ hpts) hX hJ hx hu hsp (he8 ▸ hprod.1 hM) hker
  rw [hr2] at HH
  unfold layerMassM criticalCopies at HH
  rw [hP.1, show P = criticalPolynomial ζ from rfl, criticalPolynomial_roots ζ hz,
    indexed_filter_weight, hsg.1, mul_sum] at HH
  apply HH.trans_le (sum_le_sum fun j _ => ?_)
  by_cases hj : ζ j ∈ layerDomain P A c h
  · have hc := (connectedComponentIn_subset _ _ hj).2
    rw [hsg.1] at hc
    have hhj : h ≤ height ζ ρ j := le_min hh.2.le ((le_div_iff₀ hbr.1).mpr hc.le)
    simp only [P] at hj
    simp [hj,hhj,weight,div_pow,hs]
  · simp only [P] at hj
    simp only [ite_eq_right hj,mul_zero]
    exact ite_nonneg (by unfold weight; positivity) le_rfl

/-- The second conjunct of the frozen statement, including its strict endpoint. -/
theorem multiplicity_four (d : ℕ) (ζ : Fin (d-1) → ℂ) (hd : 5 ≤ d)
    (hz : ∀ j, ζ j ≠ 0) (hm : ∀ k, 4 ≤ (univ.filter (fun j => ζ j = ζ k)).card) :
    ∃ k, (1:ℝ)/2 < ‖criticalQuotient (d-1) (fun l => ζ k/ζ l)‖ := by
  obtain ⟨ρ,hρ,H⟩ := ramified_profile_proved d ζ hd hz hm
  exact ramified_of_profile ζ hz hρ H

private theorem effective_height_gain {m : ℕ} (u x : Fin m → ℝ) {X q d : ℝ}
    (hX : 0<X) (hq : 0≤q) (hd : (10:ℝ)^75 ≤ d)
    (hx : ∀ j, 0≤x j) (hu : ∀ j, 0≤u j) (hu1 : ∀ j, u j<1)
    (hsp : ∀ j, |X-x j|/(X+x j) ≤ u j)
    (hcollar : ∀ j, 1-(u j)^2 ≤ 15488/d)
    (hGain : 4*(996/1000)*q ≤ (259/250)*(-Real.log (∏ j, u j))) :
    X*((48/25)*q) ≤ ∑ j, x j := by
  have hd0 : 0<d := by linarith
  have hc : 15488/d ≤ 1/100000 := (div_le_iff₀ hd0).mpr (by linarith)
  have hl (i) : 10000/10001 ≤ u i := by
    have H := (hcollar i).trans hc
    by_contra! h'
    have h := (sq_lt_sq₀ (hu i) (by norm_num : 0≤(10000/10001:ℝ))).mpr h'
    linarith
  have hp (i) : 0<u i := lt_of_lt_of_le (by norm_num) (hl i)
  have hsum : X*(-Real.log (∏ j, u j)) ≤ (2*(10001/10000))*∑ j, x j := by
    rw [Real.log_prod (fun i _ => (hp i).ne'),← Finset.sum_neg_distrib,mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    have hl' := Real.one_sub_inv_le_log_of_pos (hp i)
    have HP := (le_abs_self (X-x i)).trans ((div_le_iff₀ (show 0<X+x i by linarith [hx i])).mp (hsp i))
    have H₁ : (1-u i)*X ≤ 2*x i := by
      nlinarith [mul_le_mul_of_nonneg_right (hu1 i).le (hx i)]
    have H₂ : -(Real.log (u i)) ≤ (1-u i)/u i := by
      rw [sub_div,div_self (hp i).ne',one_div]; linarith
    have H₃ : X*((1-u i)/u i) ≤ 2*(10001/10000)*x i := by
      rw [← mul_div_assoc, div_le_iff₀ (hp i)]
      nlinarith only [H₁,mul_le_mul_of_nonneg_right (hl i) (hx i)]
    exact (mul_le_mul_of_nonneg_left H₂ hX.le).trans H₃
  nlinarith only [hsum,mul_le_mul_of_nonneg_left hGain hX.le,mul_nonneg hX.le hq]

open scoped Classical in
private theorem effective_layer_mass {P : ℂ[X]} {A c : ℂ} {d : ℕ} (hd : 0<d) (hdeg : P.natDegree=d)
    {r : ℝ} (hr : 0<r) (hr1 : r<1) {m : ℕ} (pts : Fin m → ℂ) (x : Fin m → ℝ) (X : ℝ)
    (hpts : ((List.ofFn pts : List ℂ) : Multiset ℂ) ≤
      (criticalCopies P).filter (fun z => z ∈ layerDomain P A c (r^2)))
    (hJ : comparisonJReal (ratPosLowerT r) (ratPosW r) ≤ X)
    (hx : X*((48/25)*((1-Real.sqrt (ratPosSigma r))/(1+Real.sqrt (ratPosSigma r)))) ≤ ∑ j, x j)
    (hk : ∀ j, 2*x j/((d:ℝ)*(ratPosS r)^2) ≤ ‖A‖^2/‖pts j‖^2) :
    (576/625)*(1-r^2) < layerMassM P A c (r^2) := by
  classical
  let q := (1-Real.sqrt (ratPosSigma r))/(1+Real.sqrt (ratPosSigma r))
  obtain ⟨_,_,_,H⟩ := DualSmale.Proofs.lemma_2_5_rat_pos r hr hr1
  change 12/25 < ratPosH r*q at H
  have hq : 0≤q := (show 0≤r/6 by positivity).trans (halfDisc_parameter hr hr1).1
  have hnj : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hpos : 0<1-r^2 := by nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  have hJid := (DualSmale.Proofs.thm_1_3_comparisonJ_identities r hr hr1).2.2
  have hcoef : ratPosH r*(1-r^2) = (2/(ratPosS r)^2)*comparisonJReal (ratPosLowerT r) (ratPosW r) := by
    rw [← hJid]; field_simp
  have H₁ : (576/625)*(1-r^2) < (ratPosH r*(1-r^2))*(48/25*q) := by
    nlinarith only [mul_lt_mul_of_pos_right H hpos]
  rw [hcoef,mul_assoc] at H₁
  refine H₁.trans_le ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hJ
    (show 0≤48/25*q by positivity)).trans hx) (by positivity)).trans ?_)
  let w := fun z : ℂ => ‖A‖^2/‖z‖^2
  have hkernel : (2/(ratPosS r)^2)*∑ j, x j ≤ (d:ℝ)*∑ j, w (pts j) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j _
    have hj := mul_le_mul_of_nonneg_left (hk j) hnj.le
    convert hj using 1
    field_simp
  refine hkernel.trans ?_
  unfold layerMassM
  rw [hdeg]
  apply mul_le_mul_of_nonneg_left _ hnj.le
  obtain ⟨K,hK⟩ := Multiset.le_iff_exists_add.mp hpts
  rw [hK,Multiset.map_add,Multiset.sum_add,Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn]
  apply le_add_of_nonneg_right
  apply Multiset.sum_nonneg
  intro t ht
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp ht
  positivity

set_option maxRecDepth 4000 in
/-- Every sufficiently large degree has a critical quotient strictly above 11/20. -/
theorem large_degree (d : ℕ) (ζ : Fin (d-1) → ℂ) (hd : 10^75 ≤ d) (hz : ∀ j, ζ j ≠ 0) :
    ∃ k, (11:ℝ)/20 < ‖criticalQuotient (d-1) (fun l => ζ k/ζ l)‖ := by
  classical
  by_contra! hbad
  have hd2 : 2≤d := le_trans (by decide : 2≤10^75) hd
  have hn : 0 < d-1 := by omega
  have hs : d-1+1=d := by omega
  have hd' : (10:ℝ)^75 ≤ (d:ℝ) := by exact_mod_cast hd
  let P := criticalPolynomial ζ
  have hP : IsNormalized d P := by
    refine ⟨(criticalPolynomial_degree hn ζ hz).trans hs,criticalPolynomial_eval_zero ζ,?_⟩
    simp [P,criticalPolynomial_derivative_eval]
  obtain ⟨f,ρ,A,c,hbr,hsg⟩ := DualSmale.Proofs.exists_first_inverse_branch_and_singular_target d hd2 P hP
  suffices HH : ∀ h ∈ Set.Ioo (1/20:ℝ) (19/20), (576/625)*(1-h)
      < ∑ j, if h ≤ height ζ ρ j then weight ζ ρ j else 0 by
    obtain ⟨j,hj⟩ := large_degree_of_profile ζ hz hbr.1 HH
    exact (hbad j).not_gt hj
  intro h hh
  let r := Real.sqrt h
  have h0 : 0<h := by linarith [hh.1]
  have h1 : h<1 := by linarith [hh.2]
  have hr : 0<r := Real.sqrt_pos.mpr h0
  have hr1 : r<1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt h0.le h1
  have hr2 : r^2=h := Real.sq_sqrt h0.le
  obtain ⟨m,pts,X,u,x,hpts,hX,hJ,hx,hu,hsp,hu1,hHit,hker⟩ := section2_hit_heights hd2 hP hbr hsg h0 h1
  let q := (1-Real.sqrt (ratPosSigma r))/(1+Real.sqrt (ratPosSigma r))
  have Hq := halfDisc_parameter hr hr1
  have hlow : 1/30≤q := by
    have hr' : 1/5 ≤ r := by nlinarith [hh.1]
    exact (show 1/30 ≤ r/6 by linarith).trans Hq.1
  have hhi : q≤7/25 := Hq.2.trans (by linarith)
  have hcol (i : Fin m) : 1-(u i)^2 ≤ 15488/(d:ℝ) := by
    have hm : pts i ∈ ((List.ofFn pts : List ℂ) : Multiset ℂ) := by simp [List.mem_ofFn]
    obtain ⟨hcrit,hdom⟩ := Multiset.mem_filter.mp (Multiset.mem_of_le hpts hm)
    have H := (connectedComponentIn_subset _ _ hdom).2
    change pts i ∈ (criticalPolynomial ζ).derivative.roots at hcrit
    rw [criticalPolynomial_roots ζ hz] at hcrit
    obtain ⟨k,_,he⟩ := Multiset.mem_map.mp hcrit
    have he' : ζ k = pts i := he
    have hl : r^2*‖A‖ < ‖(criticalPolynomial ζ).eval (ζ k)‖ := by
      rw [hr2,he']; exact H
    have hnorm : ‖((u i):ℂ)‖=u i := by simp [Complex.norm_real,Real.norm_of_nonneg (hu i)]
    have HK := effective_critical_collar ζ k (hbad k) (v:=A) (z:=((u i):ℂ))
      (r:=r) (X:=X) (x:=x (pts i)) (hsg.1.symm ▸ hbr.1) hr (hr2 ▸ hh.1.le) (hr2 ▸ hh.2.le)
      hl hJ (hx i).le (by rw [hs,he']; exact hker i) (by rw [hnorm]; exact hu1 i) (by rw [hnorm]; exact hsp i)
    simpa only [hnorm,hs] using HK
  have hGain := hHit.2 hd' hlow hhi hcol
  have hsum := effective_height_gain u (fun i => x (pts i)) hX (by linarith : 0≤q) hd'
    (fun i => (hx i).le) hu hu1 hsp hcol hGain
  have HH := effective_layer_mass (P:=P) (A:=A) (c:=c) (d:=d) (by omega) hP.1
    hr hr1 pts (fun i => x (pts i)) X (hr2 ▸ hpts) hJ hsum hker
  rw [hr2] at HH
  unfold layerMassM criticalCopies at HH
  rw [hP.1, show P = criticalPolynomial ζ from rfl, criticalPolynomial_roots ζ hz,
    indexed_filter_weight, hsg.1, mul_sum] at HH
  apply HH.trans_le (sum_le_sum fun j _ => ?_)
  by_cases hj : ζ j ∈ layerDomain P A c h
  · have hc := (connectedComponentIn_subset _ _ hj).2
    rw [hsg.1] at hc
    have hhj : h ≤ height ζ ρ j := le_min h1.le ((le_div_iff₀ hbr.1).mpr hc.le)
    simp only [P] at hj
    simp [hj,hhj,weight,div_pow,hs]
  · simp only [P] at hj
    simp only [ite_eq_right hj,mul_zero]
    exact ite_nonneg (by unfold weight; positivity) le_rfl

end
end GoldbachGrunsky

theorem Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit : ((∀ (d : ℕ) (ζ : Fin (d - 1) → ℂ), 2 ≤ d → (∀ j : Fin (d - 1), ζ j ≠ 0) → ∃ k : Fin (d - 1), (2 : ℝ) / 5 < ‖(fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun j => ζ k / ζ j)‖) ∧ (∀ (d : ℕ) (ζ : Fin (d - 1) → ℂ), 5 ≤ d → (∀ j : Fin (d - 1), ζ j ≠ 0) → (∀ k : Fin (d - 1), 4 ≤ (Finset.univ.filter (fun j : Fin (d - 1) => ζ j = ζ k)).card) → ∃ k : Fin (d - 1), (1 : ℝ) / 2 < ‖(fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun j => ζ k / ζ j)‖) ∧ (∀ (d : ℕ) (ζ : Fin (d - 1) → ℂ), 10 ^ 75 ≤ d → (∀ j : Fin (d - 1), ζ j ≠ 0) → ∃ k : Fin (d - 1), (11 : ℝ) / 20 < ‖(fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun j => ζ k / ζ j)‖)) :=
  ⟨GoldbachGrunsky.all_degrees,GoldbachGrunsky.multiplicity_four,GoldbachGrunsky.large_degree⟩
