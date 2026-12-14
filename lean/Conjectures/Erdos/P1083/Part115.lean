import Mathlib
import Conjectures.Erdos.P1083.Part114

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.OuterRegularity
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
set_option maxHeartbeats 1000000 in
theorem outer_smooth_subfamily {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (hs : ∀ i, M.s i = Real.log (regime.B i))
    (k j : ℕ) (hj : j < d) (hkj : k + j + 1 = d) (hk : 1 ≤ k ∧ k + 1 < d)
    (houter : ∀ i, T.IsOuter i)
    (htop : ∀ a : Fin d, j < a.val → M.b a = 1)
    (i₀ : Fin d) (ρ ε : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    (τ t₀ : ℝ) (ht₀1 : t₀ < 1) (ht₀β : M.b ⟨j, hj⟩ < t₀) (hεt : 4 * ε < 1 - t₀)
    (W : CommonPhysicalSequence T M (j + 1) τ)
    (h189 : ∀ ρ'' : ℝ, 0 < ρ'' → ∀ᶠ i in atTop,
      ∃ (chart : OuterChartCert T M k i j i₀ ρ ε ρ'' τ)
        (D : Finset (RPoint d × RPoint d)),
        chart.W = W ∧ D ⊆ chart.G ∧
        ((D.card : ℝ)) ≤ ρ'' * (chart.pool.S.card : ℝ) ^ 2 ∧
        ∀ pq ∈ chart.G \ D,
          commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈
            Bridges.envelopeComponents (⋃ Z ∈ chart.U, Z.points)
              (outerEnvDeg regime.B M.s t₀ i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ' : ℝ, 0 < ρ' → ∀ᶠ i in atTop,
      ∃ cert : OuterRegularityCert T M k i j i₀ ρ ε ρ'
        ((regime.B i) ^ (2 - c)) τ, cert.chart.W = W := by
  classical
  set t₁ : ℝ := (1 + t₀) / 2 with ht₁def
  have ht₀t₁ : t₀ < t₁ := by linarith
  have ht₁1 : t₁ < 1 := by linarith
  set c : ℝ := (1 - t₁) / 2 with hcdef
  have hcpos : 0 < c := by linarith
  refine ⟨c, hcpos, ?_⟩
  intro ρ' hρ'
  obtain ⟨Creg, hCregpos, hpolyreg⟩ := TrackA.poly_regularity (d + d)
  set δ : ℝ := (1 - t₀) / 2 - 2 * ε with hδdef
  have hδpos : 0 < δ := by linarith
  have hCregRpos : (0 : ℝ) < (Creg : ℝ) := by exact_mod_cast hCregpos
  have h1mρpos : (0 : ℝ) < 1 - ρ := by linarith
  have h1pρpos : (0 : ℝ) < 1 + ρ := by linarith
  set Cexc : ℝ := (ρ' / 3) * (1 - ρ) ^ 2 / (2 * (Creg : ℝ) * (1 + ρ)) with hCexcdef
  have hCexcpos : 0 < Cexc := by positivity
  have hexpEv : ∀ᶠ i in atTop, Real.exp (-δ * M.s i) ≤ Cexc := by
    have hpos : Filter.Tendsto (fun i => δ * M.s i) atTop atTop :=
      M.width_grows.const_mul_atTop hδpos
    have hExpTendsto : Filter.Tendsto (fun i => Real.exp (-δ * M.s i)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hpos
      simpa only [Function.comp_def, mul_neg, neg_mul] using h
    exact hExpTendsto.eventually (Iic_mem_nhds hCexcpos)
  have hBge1 : ∀ᶠ i in atTop, (1 : ℝ) ≤ regime.B i :=
    regime.B_tendsto.eventually_ge_atTop 1
  have hj1 : j + 1 < d := by omega
  set t₂ : ℝ := (1 + t₁) / 2 with ht₂def
  have ht₁t₂ : t₁ < t₂ := by linarith
  obtain ⟨τg, ht₁τg, hτgt₂, _⟩ :=
    exists_time_avoiding_cuts M.b t₁ t₂ ht₁t₂
  have hβτg : M.b ⟨j, hj⟩ < τg := by linarith [ht₀β, ht₀t₁, ht₁τg]
  have hτg1 : τg < 1 := by linarith [hτgt₂, ht₁1]
  set ξ : ℝ := min (τg - M.b ⟨j, hj⟩) (1 - τg) with hξdef
  have hξ : 0 < ξ := by
    rw [hξdef]
    exact lt_min (sub_pos.mpr hβτg) (sub_pos.mpr hτg1)
  have hplateau : TrackD.OnPlateau M.b (j + 1) ξ τg := by
    intro a
    constructor
    · intro ha
      have hle : M.b a ≤ M.b ⟨j, hj⟩ := M.sorted (show a.val ≤ j by omega)
      have e1 : ξ ≤ τg - M.b ⟨j, hj⟩ := by
        rw [hξdef]
        exact min_le_left _ _
      linarith
    · intro ha
      have htopa : M.b a = 1 := htop a (by omega)
      have e2 : ξ ≤ 1 - τg := by
        rw [hξdef]
        exact min_le_right _ _
      rw [htopa]
      linarith [e2]
  set θg : ℝ := (ρ' / 3) * (1 - ρ) ^ 2 with hθgdef
  have hθg : 0 < θg := by positivity
  have hCreg1 : 1 ≤ Creg := hCregpos
  have hKg1 : (1 : ℝ) ≤ (Creg : ℝ) := by exact_mod_cast hCreg1
  obtain ⟨θ₁, hθ₁, η, hη, hηξ, ρ₀, hρ₀, s₁, hproduct⟩ :=
    TrackD.prof_product_testing_labels_with_margin d regime.dimension_ge_three
      θg hθg ξ hξ (Creg : ℝ) hKg1
  have hpoolEv : ∀ᶠ i in atTop,
      TrackD.PoolGood (regime.P i) θ₁ η 1 (ρ₀ / 2) (T.sources i) (M.s i) M.b ∧
      TrackD.PoolGood (regime.P i) θ₁ η 1 (ρ₀ / 2) (T.targets i) (M.s i) M.b :=
    M.good θ₁ hθ₁ η hη 1 le_rfl (ρ₀ / 2) (by positivity)
  have hwidthEv : ∀ᶠ i in atTop, s₁ ≤ M.s i :=
    M.width_grows.eventually_ge_atTop s₁
  by_cases h10 : (0 : ℝ) < 1 + t₀
  · have hb₁ : (0 : ℝ) < 1 + t₁ := by linarith
    have h189u := h189 (ρ' / 3) (by positivity)
    have ht1pos : (0 : ℝ) < t₁ := by linarith
    have hτg : -1 < τg := by linarith [ht₁τg]
    have htestEv : ∀ᶠ i in atTop, 1 ≤ TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τg :=
      common_physical_test_degree_one M τg hτg
    filter_upwards [h189u,
      eventually_regularity_degree_dominates hs t₀ t₁ ht₀t₁ h10 hb₁ Creg,
      eventually_floor_ge_half hs t₀ h10,
      eventually_floor_ge_half hs t₁ hb₁, hexpEv, hBge1, hpoolEv, hwidthEv, htestEv] with i hi hdom hfl0 hfl1 hexp hB1 hpool hsW hTdeg
    obtain ⟨chart, D189, hchartW, hDsub, hDcard, hDmem⟩ := hi
    set T0n : ℕ := outerEnvDeg regime.B M.s t₀ i with hT0ndef
    set T1n : ℕ := ⌊TrackD.testDeg (regime.B i) (M.s i) t₁⌋₊ with hT1ndef
    have hT0eq : T0n = ⌊TrackD.testDeg (regime.B i) (M.s i) t₀⌋₊ := rfl
    set Famsurv : AffineFamily.Family (d + d) :=
      chart.U.filter (fun Z => Z ∈ Bridges.envelopeComponents
        (⋃ Z ∈ chart.U, Z.points) T0n) with hFamdef
    have hFamsubU : Famsurv ⊆ chart.U := Finset.filter_subset _ _
    have hFamsubEnv : Famsurv ⊆ Bridges.envelopeComponents
        (⋃ Z ∈ chart.U, Z.points) T0n := fun Z hZ => (Finset.mem_filter.mp hZ).2
    have hFampure : AffineFamily.IsPure Famsurv (2 * k) := by
      intro V hV
      obtain ⟨hVU, _⟩ := Finset.mem_filter.mp hV
      exact chart.hU V hVU
    have hFamLists : TrackA.FromAffineLists Famsurv T0n := by
      have hdef := TrackD.envelope_components_defined
        (⋃ Z ∈ chart.U, Z.points) T0n Famsurv hFamsubEnv
      have h1 : 1 ≤ T0n := hfl0.2.2
      exact fromLists_of_definedInDegree Famsurv T0n h1 hdef
    have hT0pos1 : 1 ≤ T0n := hfl0.2.2
    obtain ⟨bad, E, g, hbadsub, hbaddeg, hE, hgdeg, hgspan, hggood, hgerm⟩ :=
      hpolyreg Famsurv (2 * k) T0n T1n (by omega) hFampure hT0pos1 hFamLists hdom
    set chart' : OuterChartCert T M k i j i₀ ρ ε ρ' τ :=
      chart.mono (by linarith) with hchart'def
    set Eqs : Finset (TrackD.PairPoly d) :=
      (E.map (fun f => MvPolynomial.rename finSumFinEquiv.symm f)).toFinset with hEqsdef
    set good : RPoint d × RPoint d → Prop := fun pq =>
      pq ∈ chart.G ∧ pq ∉ D189 ∧
        commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∉ bad ∧
        MvPolynomial.eval (outerLabelPt i₀ pq) g ≠ 0 with hgooddef
    have hbadU : bad ⊆ chart.U := hbadsub.trans hFamsubU
    have hDexc : ((chart.G.filter (fun pq =>
        commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad)).card : ℝ) ≤
        (ρ' / 3) * (chart.pool.S.card : ℝ) ^ 2 := by
      have hdegNN_U : ∀ V ∈ chart.U, (0 : ℚ) ≤ V.degree := by
        intro V hV
        obtain ⟨hirr, _⟩ := chart.hU V hV
        have h1 : (1 : ℚ) ≤ V.degree := AffineVariety.one_le_degree V hirr.ne_top
        linarith
      have hFamdeg_le : AffineFamily.degree Famsurv ≤ AffineFamily.degree chart.U :=
        degree_filter_le _ _ hdegNN_U
      have hJsub : bad ⊆ chart.U := hbadU
      have hsum_le : ((∑ Z ∈ (commonChartImages chart.W chart.L i i₀).filter
          (fun Z => Z ∈ bad), (Z.degree : ℚ)) : ℚ) ≤ AffineFamily.degree bad := by
        have hdegNN_bad : ∀ V ∈ bad, (0 : ℚ) ≤ V.degree := by
          intro V hV
          have hVFam : V ∈ Famsurv := hbadsub hV
          obtain ⟨hirr, _⟩ := hFampure V hVFam
          have h1 : (1 : ℚ) ≤ V.degree := AffineVariety.one_le_degree V hirr.ne_top
          linarith
        have hsub : (commonChartImages chart.W chart.L i i₀).filter
            (fun Z => Z ∈ bad) ⊆ bad := by
          intro Z hZ
          exact (Finset.mem_filter.mp hZ).2
        unfold AffineFamily.degree
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun Z hZ _ => hdegNN_bad Z hZ)
      have hmass : ((chart.G.filter (fun pq =>
          commonProductImage i₀ (chart.W.owner i pq.1)
            (chart.W.owner i pq.2) ∈ bad)).card : ℝ) ≤
          Real.exp (ε * M.s i) *
            (((chart.W.sources i).card : ℝ) * (chart.W.targets i).card /
              (commonCarrierScale M (j + 1) i) ^ 2) *
            ((∑ Z ∈ (commonChartImages chart.W chart.L i i₀).filter
              (fun Z => Z ∈ bad), (Z.degree : ℚ)) : ℝ) :=
        chart.hmassW bad hbadU
      have hUdegR : ((AffineFamily.degree chart.U : ℚ) : ℝ) ≤
          (1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
            Real.exp (ε * M.s i) :=
        chart.hUdeg
      have hFamdegR : ((AffineFamily.degree Famsurv : ℚ) : ℝ) ≤
          (1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
            Real.exp (ε * M.s i) :=
        le_trans (by exact_mod_cast hFamdeg_le) hUdegR
      have hbaddegR : ((AffineFamily.degree bad : ℚ) : ℝ) ≤
          (Creg : ℝ) * ((AffineFamily.degree Famsurv : ℚ) : ℝ) *
            ((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ) := by
        exact_mod_cast hbaddeg
      have hBpos : (0 : ℝ) < regime.B i := by linarith [hB1]
      have hBne : regime.B i ≠ 0 := ne_of_gt hBpos
      have hT0nn : (0 : ℝ) ≤ TrackD.testDeg (regime.B i) (M.s i) t₀ :=
        le_trans zero_le_one hfl0.1
      have hT1pos : (0 : ℝ) < TrackD.testDeg (regime.B i) (M.s i) t₁ := by
        linarith [hfl1.1]
      have hT1n_posR : (0 : ℝ) < ((T1n : ℕ) : ℝ) := by
        have h1 : 1 ≤ T1n := hfl1.2.2
        exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have hT0n_le : ((T0n : ℕ) : ℝ) ≤ TrackD.testDeg (regime.B i) (M.s i) t₀ := by
        rw [hT0eq]
        exact Nat.floor_le hT0nn
      have hT0T1 : TrackD.testDeg (regime.B i) (M.s i) t₀ /
          TrackD.testDeg (regime.B i) (M.s i) t₁ =
          Real.exp ((t₀ - t₁) * M.s i) := by
        unfold TrackD.testDeg
        rw [mul_div_mul_left _ _ hBne, ← Real.exp_sub]
        congr 1
        ring
      have hRatio : ((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ) ≤
          2 * Real.exp ((t₀ - t₁) * M.s i) := by
        have hT0nn : (0 : ℝ) ≤ TrackD.testDeg (regime.B i) (M.s i) t₀ :=
          le_trans zero_le_one hfl0.1
        have hT1nn : (0 : ℝ) ≤ TrackD.testDeg (regime.B i) (M.s i) t₁ :=
          le_trans zero_le_one hfl1.1
        have hhalf_pos : (0 : ℝ) < TrackD.testDeg (regime.B i) (M.s i) t₁ / 2 := by
          linarith [hfl1.1]
        have hle : ((T0n : ℕ) : ℝ) * (TrackD.testDeg (regime.B i) (M.s i) t₁ / 2) ≤
            TrackD.testDeg (regime.B i) (M.s i) t₀ * ((T1n : ℕ) : ℝ) :=
          calc ((T0n : ℕ) : ℝ) * (TrackD.testDeg (regime.B i) (M.s i) t₁ / 2)
              ≤ TrackD.testDeg (regime.B i) (M.s i) t₀ *
                (TrackD.testDeg (regime.B i) (M.s i) t₁ / 2) :=
                mul_le_mul_of_nonneg_right hT0n_le (le_of_lt hhalf_pos)
            _ ≤ TrackD.testDeg (regime.B i) (M.s i) t₀ * ((T1n : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hfl1.2.1 hT0nn
        have hstep : ((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ) ≤
            TrackD.testDeg (regime.B i) (M.s i) t₀ /
              (TrackD.testDeg (regime.B i) (M.s i) t₁ / 2) := by
          rw [div_le_div_iff₀ hT1n_posR hhalf_pos]
          exact hle
        have hT1ne : TrackD.testDeg (regime.B i) (M.s i) t₁ ≠ 0 :=
          ne_of_gt (by linarith [hfl1.1])
        have h2 : TrackD.testDeg (regime.B i) (M.s i) t₀ /
              (TrackD.testDeg (regime.B i) (M.s i) t₁ / 2) =
            2 * (TrackD.testDeg (regime.B i) (M.s i) t₀ /
              TrackD.testDeg (regime.B i) (M.s i) t₁) := by
          field_simp
        calc ((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ)
            ≤ TrackD.testDeg (regime.B i) (M.s i) t₀ /
              (TrackD.testDeg (regime.B i) (M.s i) t₁ / 2) := hstep
          _ = 2 * (TrackD.testDeg (regime.B i) (M.s i) t₀ /
              TrackD.testDeg (regime.B i) (M.s i) t₁) := h2
          _ = 2 * Real.exp ((t₀ - t₁) * M.s i) := by rw [hT0T1]
      have he_pos : (0 : ℝ) < TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) := by
        unfold TrackD.eScale TrackD.cutScale TrackD.testDeg
        apply Finset.prod_pos
        intro a _
        exact mul_pos hBpos (Real.exp_pos _)
      have he_ne : TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) ≠ 0 :=
        ne_of_gt he_pos
      have he2_ne : (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 he_ne
      have hcommon_eq : commonCarrierScale M (j + 1) i =
          TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) := rfl
      rw [hcommon_eq] at hmass
      have hsumR : ((∑ Z ∈ (commonChartImages chart.W chart.L i i₀).filter
          (fun Z => Z ∈ bad), (Z.degree : ℚ)) : ℝ) ≤
          ((AffineFamily.degree bad : ℚ) : ℝ) := by
        exact_mod_cast hsum_le
      have hbaddegR' : ((AffineFamily.degree bad : ℚ) : ℝ) ≤
          ((Creg : ℝ) * ((AffineFamily.degree Famsurv : ℚ) : ℝ)) *
            (((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ)) := by
        rwa [mul_div_assoc] at hbaddegR
      have hr_nn : (0 : ℝ) ≤ ((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hCFd_le : (Creg : ℝ) * ((AffineFamily.degree Famsurv : ℚ) : ℝ) ≤
          (Creg : ℝ) * ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
            Real.exp (ε * M.s i)) :=
        mul_le_mul_of_nonneg_left hFamdegR hCregRpos.le
      have hCU2nn : (0 : ℝ) ≤ (Creg : ℝ) *
          ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
            Real.exp (ε * M.s i)) :=
        mul_nonneg hCregRpos.le
          (mul_nonneg (mul_nonneg h1pρpos.le (sq_nonneg _)) (Real.exp_nonneg _))
      have hDr_le : ((Creg : ℝ) * ((AffineFamily.degree Famsurv : ℚ) : ℝ)) *
          (((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ)) ≤
          ((Creg : ℝ) * ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
            Real.exp (ε * M.s i))) * (2 * Real.exp ((t₀ - t₁) * M.s i)) := by
        have h1 : ((Creg : ℝ) * ((AffineFamily.degree Famsurv : ℚ) : ℝ)) *
            (((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ)) ≤
            ((Creg : ℝ) * ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
              Real.exp (ε * M.s i))) * (((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hCFd_le hr_nn
        have h2 : ((Creg : ℝ) * ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
            Real.exp (ε * M.s i))) * (((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ)) ≤
            ((Creg : ℝ) * ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
              Real.exp (ε * M.s i))) * (2 * Real.exp ((t₀ - t₁) * M.s i)) :=
          mul_le_mul_of_nonneg_left hRatio hCU2nn
        exact h1.trans h2
      have hexp_combine : Real.exp (ε * M.s i) * Real.exp (ε * M.s i) *
          Real.exp ((t₀ - t₁) * M.s i) = Real.exp (-δ * M.s i) := by
        have harg : ε * M.s i + ε * M.s i + (t₀ - t₁) * M.s i = -δ * M.s i := by
          rw [hδdef, ht₁def]
          ring
        calc Real.exp (ε * M.s i) * Real.exp (ε * M.s i) *
              Real.exp ((t₀ - t₁) * M.s i)
            = Real.exp (ε * M.s i + ε * M.s i + (t₀ - t₁) * M.s i) := by
              rw [← Real.exp_add, ← Real.exp_add]
          _ = Real.exp (-δ * M.s i) := by rw [harg]
      have houter_eq : T.sources i = T.targets i := (houter i).1
      have hpool_eq : TrackD.poolPts (T.sources i) =
          TrackD.poolPts (T.targets i) := by rw [houter_eq]
      have hWs_le : ((chart.W.sources i).card : ℝ) ≤
          ((TrackD.poolPts (T.sources i)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hWt_le : ((chart.W.targets i).card : ℝ) ≤
          ((TrackD.poolPts (T.sources i)).card : ℝ) := by
        calc ((chart.W.targets i).card : ℝ)
            ≤ ((TrackD.poolPts (T.targets i)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          _ = ((TrackD.poolPts (T.sources i)).card : ℝ) := by rw [hpool_eq]
      have hpoolS_le : ((TrackD.poolPts (T.sources i)).card : ℝ) ≤
          (chart.pool.S.card : ℝ) / (1 - ρ) := by
        rw [le_div_iff₀ h1mρpos, mul_comm]
        exact chart.pool.hScard
      have hWp_le : ((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ) ≤
          (chart.pool.S.card : ℝ) ^ 2 / (1 - ρ) ^ 2 := by
        have h1 : ((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ) ≤
            ((TrackD.poolPts (T.sources i)).card : ℝ) *
              ((TrackD.poolPts (T.sources i)).card : ℝ) :=
          mul_le_mul hWs_le hWt_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h2 : ((TrackD.poolPts (T.sources i)).card : ℝ) *
            ((TrackD.poolPts (T.sources i)).card : ℝ) ≤
            ((chart.pool.S.card : ℝ) / (1 - ρ)) * ((chart.pool.S.card : ℝ) / (1 - ρ)) :=
          mul_le_mul hpoolS_le hpoolS_le (Nat.cast_nonneg _)
            (div_nonneg (Nat.cast_nonneg _) h1mρpos.le)
        have h3 : ((chart.pool.S.card : ℝ) / (1 - ρ)) *
            ((chart.pool.S.card : ℝ) / (1 - ρ)) =
            (chart.pool.S.card : ℝ) ^ 2 / (1 - ρ) ^ 2 := by
          rw [div_mul_div_comm, ← pow_two, ← pow_two]
        rw [h3] at h2
        exact h1.trans h2
      have hCreg_ne : (Creg : ℝ) ≠ 0 := ne_of_gt hCregRpos
      have h1pρ_ne : (1 + ρ : ℝ) ≠ 0 := ne_of_gt h1pρpos
      have hden_ne : (2 : ℝ) * (Creg : ℝ) * (1 + ρ) ≠ 0 :=
        ne_of_gt (mul_pos (mul_pos (by norm_num) hCregRpos) h1pρpos)
      have h1mρsq_ne : (1 - ρ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt h1mρpos)
      have hcoeff1nn : (0 : ℝ) ≤ Real.exp (ε * M.s i) *
          ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
            (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) :=
        mul_nonneg (Real.exp_nonneg _)
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
      have hKnn : (0 : ℝ) ≤ 2 * (Creg : ℝ) * (1 + ρ) :=
        mul_nonneg (mul_nonneg (by norm_num) hCregRpos.le) h1pρpos.le
      have hK2nn : (0 : ℝ) ≤ 2 * (Creg : ℝ) * (1 + ρ) *
          ((chart.pool.S.card : ℝ) ^ 2 / (1 - ρ) ^ 2) :=
        mul_nonneg hKnn (div_nonneg (sq_nonneg _) (sq_nonneg _))
      calc ((chart.G.filter (fun pq =>
            commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad)).card : ℝ)
          ≤ Real.exp (ε * M.s i) *
            ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
              (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
            ((AffineFamily.degree bad : ℚ) : ℝ) := by
            have h1 : Real.exp (ε * M.s i) *
                ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                  (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                ((∑ Z ∈ (commonChartImages chart.W chart.L i i₀).filter
                  (fun Z => Z ∈ bad), (Z.degree : ℚ)) : ℝ) ≤
                Real.exp (ε * M.s i) *
                ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                  (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                ((AffineFamily.degree bad : ℚ) : ℝ) :=
              mul_le_mul_of_nonneg_left hsumR hcoeff1nn
            exact hmass.trans h1
        _ ≤ 2 * (Creg : ℝ) * (1 + ρ) *
            ((chart.pool.S.card : ℝ) ^ 2 / (1 - ρ) ^ 2) *
            Real.exp (-δ * M.s i) := by
            have h1 : ((AffineFamily.degree bad : ℚ) : ℝ) ≤
                ((Creg : ℝ) * ((AffineFamily.degree Famsurv : ℚ) : ℝ)) *
                  (((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ)) := hbaddegR'
            have hX : Real.exp (ε * M.s i) *
                ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                  (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                ((AffineFamily.degree bad : ℚ) : ℝ) ≤
                Real.exp (ε * M.s i) *
                ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                  (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                (((Creg : ℝ) * ((AffineFamily.degree Famsurv : ℚ) : ℝ)) *
                  (((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hcoeff1nn
            have h2 : ((Creg : ℝ) * ((AffineFamily.degree Famsurv : ℚ) : ℝ)) *
                (((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ)) ≤
                ((Creg : ℝ) * ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
                  Real.exp (ε * M.s i))) * (2 * Real.exp ((t₀ - t₁) * M.s i)) :=
              hDr_le
            have h3 : Real.exp (ε * M.s i) *
                ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                  (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                (((Creg : ℝ) * ((AffineFamily.degree Famsurv : ℚ) : ℝ)) *
                  (((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ))) ≤
                Real.exp (ε * M.s i) *
                ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                  (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                (((Creg : ℝ) * ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
                  Real.exp (ε * M.s i))) * (2 * Real.exp ((t₀ - t₁) * M.s i))) :=
              mul_le_mul_of_nonneg_left h2 hcoeff1nn
            have heq : Real.exp (ε * M.s i) *
                ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                  (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                (((Creg : ℝ) * ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
                  Real.exp (ε * M.s i))) * (2 * Real.exp ((t₀ - t₁) * M.s i))) =
                2 * (Creg : ℝ) * (1 + ρ) *
                  (((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) *
                  (Real.exp (ε * M.s i) * Real.exp (ε * M.s i) *
                    Real.exp ((t₀ - t₁) * M.s i)) :=
              cancel_escale_sq _ _ _ _ _ _ he_ne
            have h4 : Real.exp (ε * M.s i) *
                ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                  (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                (((Creg : ℝ) * ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
                  Real.exp (ε * M.s i))) * (2 * Real.exp ((t₀ - t₁) * M.s i))) ≤
                2 * (Creg : ℝ) * (1 + ρ) *
                  ((chart.pool.S.card : ℝ) ^ 2 / (1 - ρ) ^ 2) *
                  Real.exp (-δ * M.s i) := by
              have h4a : Real.exp (ε * M.s i) *
                  ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                    (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                  (((Creg : ℝ) * ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
                    Real.exp (ε * M.s i))) * (2 * Real.exp ((t₀ - t₁) * M.s i))) =
                  2 * (Creg : ℝ) * (1 + ρ) *
                    (((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) *
                    (Real.exp (ε * M.s i) * Real.exp (ε * M.s i) *
                      Real.exp ((t₀ - t₁) * M.s i)) := heq
              have h4b : 2 * (Creg : ℝ) * (1 + ρ) *
                  (((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) *
                  (Real.exp (ε * M.s i) * Real.exp (ε * M.s i) *
                    Real.exp ((t₀ - t₁) * M.s i)) =
                  2 * (Creg : ℝ) * (1 + ρ) *
                    (((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) *
                    Real.exp (-δ * M.s i) := by
                rw [hexp_combine]
              have h4c : 2 * (Creg : ℝ) * (1 + ρ) *
                  (((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) *
                  Real.exp (-δ * M.s i) ≤
                  2 * (Creg : ℝ) * (1 + ρ) *
                    ((chart.pool.S.card : ℝ) ^ 2 / (1 - ρ) ^ 2) *
                    Real.exp (-δ * M.s i) := by
                have hinner : 2 * (Creg : ℝ) * (1 + ρ) *
                    (((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) ≤
                    2 * (Creg : ℝ) * (1 + ρ) *
                      ((chart.pool.S.card : ℝ) ^ 2 / (1 - ρ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hWp_le hKnn
                exact mul_le_mul_of_nonneg_right hinner (Real.exp_nonneg _)
              calc Real.exp (ε * M.s i) *
                    ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                      (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                    (((Creg : ℝ) * ((1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
                      Real.exp (ε * M.s i))) * (2 * Real.exp ((t₀ - t₁) * M.s i)))
                  = 2 * (Creg : ℝ) * (1 + ρ) *
                      (((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) *
                      (Real.exp (ε * M.s i) * Real.exp (ε * M.s i) *
                        Real.exp ((t₀ - t₁) * M.s i)) := heq
                _ = 2 * (Creg : ℝ) * (1 + ρ) *
                      (((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) *
                      Real.exp (-δ * M.s i) := h4b
                _ ≤ 2 * (Creg : ℝ) * (1 + ρ) *
                      ((chart.pool.S.card : ℝ) ^ 2 / (1 - ρ) ^ 2) *
                      Real.exp (-δ * M.s i) := h4c
            calc Real.exp (ε * M.s i) *
                  ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                    (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                  ((AffineFamily.degree bad : ℚ) : ℝ)
                ≤ Real.exp (ε * M.s i) *
                  ((((chart.W.sources i).card : ℝ) * ((chart.W.targets i).card : ℝ)) /
                    (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2) *
                  (((Creg : ℝ) * ((AffineFamily.degree Famsurv : ℚ) : ℝ)) *
                    (((T0n : ℕ) : ℝ) / ((T1n : ℕ) : ℝ))) := hX
              _ ≤ 2 * (Creg : ℝ) * (1 + ρ) *
                    ((chart.pool.S.card : ℝ) ^ 2 / (1 - ρ) ^ 2) *
                    Real.exp (-δ * M.s i) := h3.trans h4
          _ ≤ 2 * (Creg : ℝ) * (1 + ρ) *
              ((chart.pool.S.card : ℝ) ^ 2 / (1 - ρ) ^ 2) *
              Cexc := by
              have hK2 : (0 : ℝ) ≤ 2 * (Creg : ℝ) * (1 + ρ) *
                  ((chart.pool.S.card : ℝ) ^ 2 / (1 - ρ) ^ 2) := hK2nn
              exact mul_le_mul_of_nonneg_left hexp hK2
          _ = (ρ' / 3) * (chart.pool.S.card : ℝ) ^ 2 := by
              rw [hCexcdef, hθgdef]
              field_simp
    set Γg : Finset (RPoint d × RPoint d) :=
      chart.G.filter (fun pq => MvPolynomial.eval (outerLabelPt i₀ pq) g = 0) with hΓgdef
    set DgSet : Finset (RPoint d × RPoint d) :=
      Γg.filter (fun pq => commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ Famsurv ∧
        commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∉ bad) with hDgSetdef
    have hGg_eq : commonPairEquation (MvPolynomial.rename finSumFinEquiv.symm g) = g := by
      unfold commonPairEquation
      rw [MvPolynomial.rename_rename, Equiv.self_comp_symm]
      exact MvPolynomial.rename_id_apply _
    have heval_corr : ∀ pq : RPoint d × RPoint d,
        MvPolynomial.eval (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2))
          (MvPolynomial.rename finSumFinEquiv.symm g) =
          MvPolynomial.eval (outerLabelPt i₀ pq) g := by
      intro pq
      rw [MvPolynomial.eval_rename]
      congr 1
    have hBpos : (0 : ℝ) < regime.B i := by linarith [hB1]
    have hBcfg : regime.B i = TrackD.cfgB (regime.P i) := rfl
    have hsource : TrackD.CarrierAssignment (T.sources i) (j + 1) (chart.W.owner i) := by
      intro X hX q hq
      exact chart.W.supported i X (Finset.mem_union_left _ hX) q hq
    have htarget : TrackD.CarrierAssignment (T.targets i) (j + 1) (chart.W.owner i) := by
      intro Y hY q hq
      exact chart.W.supported i Y (Finset.mem_union_right _ hY) q hq
    have hGgdeg : ∀ G ∈ ({MvPolynomial.rename finSumFinEquiv.symm g} : Set (TrackD.PairPoly d)),
        (G.totalDegree : ℝ) ≤ (Creg : ℝ) * TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τg := by
      intro G hG
      rw [Set.mem_singleton_iff] at hG
      subst hG
      have c1 : ((MvPolynomial.rename finSumFinEquiv.symm g).totalDegree : ℝ) ≤
          ((g.totalDegree : ℕ) : ℝ) := by
        exact_mod_cast MvPolynomial.totalDegree_rename_le _ _
      have c2 : ((g.totalDegree : ℕ) : ℝ) ≤ (Creg : ℝ) * ((T1n : ℕ) : ℝ) := by
        exact_mod_cast hgdeg
      have c3 : ((T1n : ℕ) : ℝ) ≤ TrackD.testDeg (regime.B i) (M.s i) t₁ := by
        rw [hT1ndef]
        exact Nat.floor_le (le_trans zero_le_one hfl1.1)
      have c4 : TrackD.testDeg (regime.B i) (M.s i) t₁ ≤
          TrackD.testDeg (regime.B i) (M.s i) τg := by
        unfold TrackD.testDeg
        refine mul_le_mul_of_nonneg_left ?_ hBpos.le
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right ht₁τg.le (M.width_pos i).le
      have c5 : (Creg : ℝ) * ((T1n : ℕ) : ℝ) ≤
          (Creg : ℝ) * TrackD.testDeg (regime.B i) (M.s i) τg :=
        mul_le_mul_of_nonneg_left (c3.trans c4) hCregRpos.le
      have c6 : ((MvPolynomial.rename finSumFinEquiv.symm g).totalDegree : ℝ) ≤
          (Creg : ℝ) * TrackD.testDeg (regime.B i) (M.s i) τg :=
        c1.trans (c2.trans c5)
      rwa [hBcfg] at c6
    have hΓsub : Γg ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) := by
      intro pq hpq
      have hG : pq ∈ chart.G := (Finset.mem_filter.mp hpq).1
      obtain ⟨h1S, h2S⟩ := chart.hGmem pq hG
      have h1P : pq.1 ∈ TrackD.poolPts (T.sources i) := chart.pool.hSsub h1S
      have h2P : pq.2 ∈ TrackD.poolPts (T.sources i) := chart.pool.hSsub h2S
      have houter_eq : T.sources i = T.targets i := (houter i).1
      have h2Pt : pq.2 ∈ TrackD.poolPts (T.targets i) := houter_eq ▸ h2P
      exact Finset.mem_product.mpr ⟨h1P, h2Pt⟩
    have hgraph : ∀ pq ∈ Γg, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 ∧
        ∀ G ∈ ({MvPolynomial.rename finSumFinEquiv.symm g} : Set (TrackD.PairPoly d)),
          MvPolynomial.eval (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) G = 0 := by
      intro pq hpq
      have hG : pq ∈ chart.G := (Finset.mem_filter.mp hpq).1
      have hz : MvPolynomial.eval (outerLabelPt i₀ pq) g = 0 :=
        (Finset.mem_filter.mp hpq).2
      refine ⟨chart.hchart pq hG, ?_⟩
      intro G hGmem
      rw [Set.mem_singleton_iff] at hGmem
      subst hGmem
      rw [heval_corr pq]
      exact hz
    have hBad := hproduct (regime.P i) (T.sources i) (T.targets i)
      (M.s i) (ρ₀ / 2) M.b (by linarith) hpool.1 hpool.2 hsW (j + 1) hj1 τg hplateau
      hTdeg (chart.W.owner i) (chart.W.owner i) hsource htarget i₀
      ({MvPolynomial.rename finSumFinEquiv.symm g} : Set (TrackD.PairPoly d))
      hGgdeg Γg hΓsub hgraph
    have hDgSub : DgSet ⊆ Γg.filter (fun pq => ∃ G ∈
        ({MvPolynomial.rename finSumFinEquiv.symm g} : Set (TrackD.PairPoly d)),
        ∃ x ∈ chart.W.owner i pq.1, ∃ y ∈ chart.W.owner i pq.2,
          (y - x) i₀ ≠ 0 ∧ MvPolynomial.eval (TrackD.labelPt i₀ x y) G ≠ 0) := by
      intro pq hpq
      have hΓ : pq ∈ Γg := (Finset.mem_filter.mp hpq).1
      have hVmem : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ Famsurv :=
        (Finset.mem_filter.mp hpq).2.1
      have hVnb : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∉ bad :=
        (Finset.mem_filter.mp hpq).2.2
      have hnim : commonPairEquation (MvPolynomial.rename finSumFinEquiv.symm g) ∉
          (commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2)).ideal := by
        rw [hGg_eq]
        exact hggood _ hVmem hVnb
      have hnpair : ∃ x ∈ chart.W.owner i pq.1, ∃ y ∈ chart.W.owner i pq.2,
          (y - x) i₀ ≠ 0 ∧
            MvPolynomial.eval (TrackD.labelPt i₀ x y)
              (MvPolynomial.rename finSumFinEquiv.symm g) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hnim ((common_product_image_equation_iff i₀
          (chart.W.owner i pq.1) (chart.W.owner i pq.2)
          (MvPolynomial.rename finSumFinEquiv.symm g)).mpr hcon)
      obtain ⟨x, hx, y, hy, hchart, hzero⟩ := hnpair
      exact Finset.mem_filter.mpr ⟨hΓ, MvPolynomial.rename finSumFinEquiv.symm g,
        Set.mem_singleton_iff.mpr rfl, x, hx, y, hy, hchart, hzero⟩
    have hcardmono : (DgSet.card : ℝ) ≤
        ((Γg.filter (fun pq => ∃ G ∈
          ({MvPolynomial.rename finSumFinEquiv.symm g} : Set (TrackD.PairPoly d)),
          ∃ x ∈ chart.W.owner i pq.1, ∃ y ∈ chart.W.owner i pq.2,
            (y - x) i₀ ≠ 0 ∧ MvPolynomial.eval (TrackD.labelPt i₀ x y) G ≠ 0)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hDgSub
    have houter_eq2 : T.sources i = T.targets i := (houter i).1
    have hpool_eq2 : TrackD.poolPts (T.sources i) =
        TrackD.poolPts (T.targets i) := by rw [houter_eq2]
    have hcard_eq2 : ((TrackD.poolPts (T.targets i)).card : ℝ) =
        ((TrackD.poolPts (T.sources i)).card : ℝ) := by rw [hpool_eq2]
    have hS_le2 : ((TrackD.poolPts (T.sources i)).card : ℝ) ≤
        (chart.pool.S.card : ℝ) / (1 - ρ) := by
      rw [le_div_iff₀ h1mρpos, mul_comm]
      exact chart.pool.hScard
    have hconv : θg * ((TrackD.poolPts (T.sources i)).card : ℝ) *
        ((TrackD.poolPts (T.targets i)).card : ℝ) ≤
        (ρ' / 3) * (chart.pool.S.card : ℝ) ^ 2 := by
      have hPSPT : ((TrackD.poolPts (T.sources i)).card : ℝ) *
          ((TrackD.poolPts (T.targets i)).card : ℝ) ≤
          ((chart.pool.S.card : ℝ) / (1 - ρ)) * ((chart.pool.S.card : ℝ) / (1 - ρ)) := by
        rw [hcard_eq2]
        exact mul_le_mul hS_le2 hS_le2 (Nat.cast_nonneg _)
          (div_nonneg (Nat.cast_nonneg _) h1mρpos.le)
      have h1mρsq_ne : (1 - ρ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt h1mρpos)
      have h1mρ_ne : (1 - ρ : ℝ) ≠ 0 := ne_of_gt h1mρpos
      calc θg * ((TrackD.poolPts (T.sources i)).card : ℝ) *
            ((TrackD.poolPts (T.targets i)).card : ℝ)
          = θg * (((TrackD.poolPts (T.sources i)).card : ℝ) *
            ((TrackD.poolPts (T.targets i)).card : ℝ)) := by ring
        _ ≤ θg * (((chart.pool.S.card : ℝ) / (1 - ρ)) *
            ((chart.pool.S.card : ℝ) / (1 - ρ))) :=
          mul_le_mul_of_nonneg_left hPSPT hθg.le
        _ = (ρ' / 3) * (chart.pool.S.card : ℝ) ^ 2 := by
          rw [hθgdef]
          exact cancel_theta_sq _ _ _ h1mρ_ne
    have hDg : ((DgSet).card : ℝ) ≤ (ρ' / 3) * (chart.pool.S.card : ℝ) ^ 2 :=
      hcardmono.trans (hBad.trans hconv)
    have hEqdeg : ∀ G ∈ Eqs, (G.totalDegree : ℝ) ≤ (regime.B i) ^ (2 - c) := by
      intro G hG
      rw [hEqsdef] at hG
      rw [List.mem_toFinset] at hG
      obtain ⟨f, hfE, rfl⟩ := List.mem_map.mp hG
      have hBpos : (0 : ℝ) < regime.B i := by linarith [hB1]
      have c1 : ((MvPolynomial.rename finSumFinEquiv.symm f).totalDegree : ℝ) ≤
          ((f.totalDegree : ℕ) : ℝ) := by
        exact_mod_cast MvPolynomial.totalDegree_rename_le _ _
      have c2 : ((f.totalDegree : ℕ) : ℝ) ≤ ((T1n : ℕ) : ℝ) := by
        exact_mod_cast (hE f hfE).2
      have c3 : ((T1n : ℕ) : ℝ) ≤ TrackD.testDeg (regime.B i) (M.s i) t₁ := by
        rw [hT1ndef]
        exact Nat.floor_le (le_trans zero_le_one hfl1.1)
      have c4 : TrackD.testDeg (regime.B i) (M.s i) t₁ ≤
          (regime.B i) ^ ((1 : ℝ) + t₁) :=
        le_of_eq (testDeg_eq_rpow_of_logB _ _ _ hBpos (hs i))
      have c5 : (1 : ℝ) + t₁ ≤ 2 - c := by linarith
      have c6 : (regime.B i) ^ ((1 : ℝ) + t₁) ≤ (regime.B i) ^ (2 - c) :=
        regularity_degree_le_Bpow _ _ _ _ hB1 le_rfl c5
      exact c1.trans (c2.trans (c3.trans (c4.trans c6)))
    have hvanish : ∀ pq ∈ chart.G, good pq → ∀ G ∈ Eqs,
        commonPairEquation G ∈
          (commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2)).ideal := by
      have hvanishE : ∀ f ∈ E, ∀ V ∈ Famsurv, f ∈ V.ideal := by
        intro f hfE V hVFam
        rw [TrackD.mem_ideal_iff_eval_zero]
        intro x hx
        have hfL : f ∈ (AffineFamily.locus Famsurv).ideal := (hE f hfE).1
        have hxL : x ∈ (AffineFamily.locus Famsurv).points := by
          rw [AffineFamily.points_locus]
          exact Set.mem_biUnion hVFam hx
        have hz := (TrackD.mem_ideal_iff_eval_zero _ _).mp hfL _ hxL
        exact hz
      intro pq hpq hgoodpq G hG
      have hparts : pq ∈ chart.G ∧ pq ∉ D189 ∧
          commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∉ bad ∧
          MvPolynomial.eval (outerLabelPt i₀ pq) g ≠ 0 := hgoodpq
      obtain ⟨-, hnotD, hnim, hne⟩ := hparts
      have hUmemV : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ chart.U :=
        chart.hUmem pq hpq
      have hcompsV : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈
          Bridges.envelopeComponents (⋃ Z ∈ chart.U, Z.points) T0n :=
        hDmem pq (Finset.mem_sdiff.mpr ⟨hpq, hnotD⟩)
      have hFamV : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ Famsurv :=
        Finset.mem_filter.mpr ⟨hUmemV, hcompsV⟩
      rw [hEqsdef] at hG
      rw [List.mem_toFinset] at hG
      obtain ⟨f, hfE, rfl⟩ := List.mem_map.mp hG
      have hround : commonPairEquation (MvPolynomial.rename finSumFinEquiv.symm f) = f := by
        unfold commonPairEquation
        rw [MvPolynomial.rename_rename, Equiv.self_comp_symm]
        exact MvPolynomial.rename_id_apply _
      rw [hround]
      exact hvanishE f hfE _ hFamV
    have hsmooth : ∀ pq ∈ chart.G, good pq →
        Module.finrank ℂ (TrackD.jacKer (Eqs.image commonPairEquation)
          (outerLabelPt i₀ pq)) = 2 * k := by
      have hvanishE2 : ∀ f ∈ E, ∀ V ∈ Famsurv, f ∈ V.ideal := by
        intro f hfE V hVFam
        rw [TrackD.mem_ideal_iff_eval_zero]
        intro x hx
        have hfL : f ∈ (AffineFamily.locus Famsurv).ideal := (hE f hfE).1
        have hxL : x ∈ (AffineFamily.locus Famsurv).points := by
          rw [AffineFamily.points_locus]
          exact Set.mem_biUnion hVFam hx
        have hz := (TrackD.mem_ideal_iff_eval_zero _ _).mp hfL _ hxL
        exact hz
      have hround_all : ∀ f : Poly (d + d),
          commonPairEquation (MvPolynomial.rename finSumFinEquiv.symm f) = f := by
        intro f
        unfold commonPairEquation
        rw [MvPolynomial.rename_rename, Equiv.self_comp_symm]
        exact MvPolynomial.rename_id_apply _
      have hImEq : Finset.image commonPairEquation Eqs = E.toFinset := by
        ext y
        simp only [Finset.mem_image, List.mem_toFinset, hEqsdef]
        constructor
        · rintro ⟨G, hGmap, hGeq⟩
          obtain ⟨f, hfE, hfG⟩ := List.mem_map.mp hGmap
          have hyf : y = f := by rw [←hGeq, ←hfG, hround_all f]
          rwa [hyf]
        · intro hy
          exact ⟨MvPolynomial.rename finSumFinEquiv.symm y,
            List.mem_map.mpr ⟨y, hy, rfl⟩, hround_all y⟩
      intro pq hpq hgoodpq
      have hparts : pq ∈ chart.G ∧ pq ∉ D189 ∧
          commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∉ bad ∧
          MvPolynomial.eval (outerLabelPt i₀ pq) g ≠ 0 := hgoodpq
      obtain ⟨-, hnotD, hnim, hne⟩ := hparts
      have hUmemV : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ chart.U :=
        chart.hUmem pq hpq
      have hcompsV : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈
          Bridges.envelopeComponents (⋃ Z ∈ chart.U, Z.points) T0n :=
        hDmem pq (Finset.mem_sdiff.mpr ⟨hpq, hnotD⟩)
      have hFamV : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ Famsurv :=
        Finset.mem_filter.mpr ⟨hUmemV, hcompsV⟩
      obtain ⟨hVirr, hVdim⟩ := hFampure _ hFamV
      have hx : outerLabelPt i₀ pq ∈
          commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) :=
        chart.hlabel pq hpq
      have hk2le : 2 * k ≤ d + d := by omega
      have hdim : (commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2)).dimension =
          (d + d) - ((d + d) - 2 * k) := by omega
      have hEV : ∀ f ∈ E,
          f ∈ (commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2)).ideal :=
        fun f hfE => hvanishE2 f hfE _ hFamV
      obtain ⟨hsm, heq⟩ := TrackD.carrier_smooth_of_minor
        (commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2))
        hVirr ((d + d) - 2 * k) (Nat.sub_le _ _) hdim E hEV g hgspan
        (outerLabelPt i₀ pq) hx hne
      rw [hImEq]
      obtain ⟨hmem, hfin⟩ := hsm
      rw [← heq, hfin,
        (commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2)).localDimension_eq_dimension
          (outerLabelPt i₀ pq) hVirr hx]
      exact hVdim
    have hG' : chart'.G = chart.G := rfl
    have hS' : chart'.pool.S = chart.pool.S := rfl
    have hsub : chart'.G.filter (fun pq => ¬ good pq) ⊆
        D189 ∪ chart.G.filter (fun pq =>
          commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad) ∪
        DgSet := by
      intro pq hpq
      have hmem : pq ∈ chart'.G := (Finset.mem_filter.mp hpq).1
      rw [hG'] at hmem
      have hng : ¬ good pq := (Finset.mem_filter.mp hpq).2
      have hparts_neg : ¬ (pq ∈ chart.G ∧ pq ∉ D189 ∧
          commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∉ bad ∧
          MvPolynomial.eval (outerLabelPt i₀ pq) g ≠ 0) := hng
      by_cases hD : pq ∈ D189
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hD)))
      · by_cases hnb : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨hmem, hnb⟩))))
        · have hE0 : MvPolynomial.eval (outerLabelPt i₀ pq) g = 0 := by
            by_contra hne
            exact hparts_neg ⟨hmem, hD, hnb, hne⟩
          have hUmemV : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ chart.U :=
            chart.hUmem pq hmem
          have hcompsV : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈
              Bridges.envelopeComponents (⋃ Z ∈ chart.U, Z.points) T0n :=
            hDmem pq (Finset.mem_sdiff.mpr ⟨hmem, hD⟩)
          have hFamV : commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ Famsurv :=
            Finset.mem_filter.mpr ⟨hUmemV, hcompsV⟩
          have hΓ : pq ∈ Γg :=
            Finset.mem_filter.mpr ⟨hmem, hE0⟩
          have hDgmem : pq ∈ DgSet :=
            Finset.mem_filter.mpr ⟨hΓ, hFamV, hnb⟩
          exact Finset.mem_union.mpr (Or.inr hDgmem)
    have hcardle : ((chart'.G.filter (fun pq => ¬ good pq)).card : ℝ) ≤
        ((D189.card : ℝ) + ((chart.G.filter (fun pq =>
          commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad)).card : ℝ)) +
        ((DgSet).card : ℝ) := by
      have h1 : ((chart'.G.filter (fun pq => ¬ good pq)).card : ℝ) ≤
          ((D189 ∪ chart.G.filter (fun pq =>
            commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad) ∪
            DgSet).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 : ((D189 ∪ chart.G.filter (fun pq =>
          commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad) ∪
          DgSet).card : ℝ) ≤ (((D189.card : ℝ) +
          ((chart.G.filter (fun pq =>
            commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad)).card : ℝ))) +
          ((DgSet).card : ℝ) := by
        have u1 : (D189 ∪ chart.G.filter (fun pq =>
            commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad) ∪
            DgSet).card ≤ (D189 ∪ chart.G.filter (fun pq =>
            commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad)).card +
            DgSet.card :=
          Finset.card_union_le _ _
        have u2 : (D189 ∪ chart.G.filter (fun pq =>
            commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad)).card ≤
            D189.card + (chart.G.filter (fun pq =>
            commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad)).card :=
          Finset.card_union_le _ _
        have u1R : ((D189 ∪ chart.G.filter (fun pq =>
            commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad) ∪
            DgSet).card : ℝ) ≤
            ((D189 ∪ chart.G.filter (fun pq =>
            commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad)).card : ℝ) +
            (DgSet.card : ℝ) := by
          exact_mod_cast u1
        have u2R : ((D189 ∪ chart.G.filter (fun pq =>
            commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad)).card : ℝ) ≤
            (D189.card : ℝ) + ((chart.G.filter (fun pq =>
            commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈ bad)).card : ℝ) := by
          exact_mod_cast u2
        linarith
      linarith [h1, h2]
    have hbad : ((chart'.G.filter (fun pq => ¬ good pq)).card : ℝ) ≤
        ρ' * (chart'.pool.S.card : ℝ) ^ 2 := by
      rw [hS']
      linarith [hcardle, add_le_add (add_le_add hDcard hDexc) hDg]
    have hWpin : chart'.W = W := by simpa [hchart'def, OuterChartCert.mono] using hchartW
    refine ⟨⟨chart', Eqs, good, hEqdeg, ?_, hvanish, hsmooth⟩, hWpin⟩
    convert hbad using 2
    congr
  · push_neg at h10
    have hβlow : -1 ≤ M.b ⟨j, hj⟩ := common_profile_time_lower M _
    have hcon : False := by linarith
    exact False.elim hcon
def outerPairLinear : (Point d × Point d) →ₗ[ℂ] Point (d + d) :=
  LinearMap.pi fun kk => Sum.elim
    (fun a => (LinearMap.proj a).comp (LinearMap.fst ℂ (Point d) (Point d)))
    (fun a => (LinearMap.proj a).comp (LinearMap.snd ℂ (Point d) (Point d)))
    (finSumFinEquiv.symm kk)
def outerLabelTangent (Eqs : Finset (TrackD.PairPoly d)) (i₀ : Fin d) (p q : Point d) :
    Submodule ℂ (Point d × Point d) :=
  (TrackD.jacKer (Eqs.image commonPairEquation)
    (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk))).comap outerPairLinear
structure OuterTangentData (i₀ : Fin d) (p q : Point d) (X Y : AffineVariety d)
    (k : ℕ) (TW : Submodule ℂ (Point d × Point d)) where
  TX : Submodule ℂ (Point d)
  TY : Submodule ℂ (Point d)
  hchart : (q - p) i₀ ≠ 0
  hsrc : q - p ∉ TX
  htgt : q - p ∉ TY
  hdimX : Module.finrank ℂ TX = k
  hdimY : Module.finrank ℂ TY = k
  hrank : Module.finrank ℂ
    ((TX.prod TY).map (TrackD.labelDeriv (LinearMap.proj i₀) p q)) = k + k
  hdimW : Module.finrank ℂ TW = k + k
  hW : (TX.prod TY).map (TrackD.labelDeriv (LinearMap.proj i₀) p q) ≤ TW
  hneq : k ≥ 2 → TX ⊔ (ℂ ∙ (q - p)) ≠ TY ⊔ (ℂ ∙ (q - p))
  hTX : TX = X.tangentSpace p
  hTY : TY = Y.tangentSpace q
structure OuterTestSystem where
  gph : Poly d
  srcTests : Finset (TrackD.PairPoly d)
  tgtTests : Finset (TrackD.PairPoly d)
def OuterTestsNonvanishing (sys : @OuterTestSystem d) (p q' : Point d) : Prop :=
  MvPolynomial.eval q' sys.gph ≠ 0 ∧
  (∀ F ∈ sys.srcTests, MvPolynomial.eval (Sum.elim p q') F ≠ 0) ∧
  (∀ F ∈ sys.tgtTests, MvPolynomial.eval (Sum.elim p q') F ≠ 0)
set_option maxHeartbeats 1000000 in
theorem outerPairLinear_eq_productLinearEquiv :
    (@outerPairLinear d) = TrackD.productLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro p
  obtain ⟨a, b⟩ := p
  funext kk
  cases hsym : finSumFinEquiv.symm kk with
  | inl k =>
    have hkk : kk = finSumFinEquiv (Sum.inl k) := by
      rw [← hsym, Equiv.apply_symm_apply]
    rw [hkk]
    have hleft : outerPairLinear (a, b) (finSumFinEquiv (Sum.inl k)) = a k := by
      simp only [outerPairLinear, LinearMap.pi_apply]
      rw [Equiv.symm_apply_apply]
      simp
    have hright : (TrackD.productLinearEquiv.toLinearMap (a, b))
        (finSumFinEquiv (Sum.inl k)) = a k := by
      show TrackD.productPoint a b (finSumFinEquiv (Sum.inl k)) = a k
      exact TrackD.productPoint_inl a b k
    rw [hleft, hright]
  | inr k =>
    have hkk : kk = finSumFinEquiv (Sum.inr k) := by
      rw [← hsym, Equiv.apply_symm_apply]
    rw [hkk]
    have hleft : outerPairLinear (a, b) (finSumFinEquiv (Sum.inr k)) = b k := by
      simp only [outerPairLinear, LinearMap.pi_apply]
      rw [Equiv.symm_apply_apply]
      simp
    have hright : (TrackD.productLinearEquiv.toLinearMap (a, b))
        (finSumFinEquiv (Sum.inr k)) = b k := by
      show TrackD.productPoint a b (finSumFinEquiv (Sum.inr k)) = b k
      exact TrackD.productPoint_inr a b k
    rw [hleft, hright]
set_option maxHeartbeats 1000000 in
theorem outerLabelTangent_finrank' (Eqs : Finset (TrackD.PairPoly d)) (i₀ : Fin d)
    (p q : Point d) :
    Module.finrank ℂ (outerLabelTangent Eqs i₀ p q) =
      Module.finrank ℂ (TrackD.jacKer (Eqs.image commonPairEquation)
        (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk))) := by
  unfold outerLabelTangent
  let S := TrackD.jacKer (Eqs.image commonPairEquation)
    (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk))
  let e := TrackD.productLinearEquiv (d := d)
  have hbase : (@outerPairLinear d) = e.toLinearMap :=
    outerPairLinear_eq_productLinearEquiv
  have hcomap : S.comap (e.toLinearMap) =
      S.map e.symm.toLinearMap := by
    ext x
    constructor
    · intro hx
      have hxS : e x ∈ S := hx
      refine ⟨e x, hxS, ?_⟩
      simp
    · rintro ⟨y, hy, hxy⟩
      show e x ∈ S
      have hxy' : e.symm y = x := hxy
      have heq : e x = y := by
        conv_lhs => rw [← hxy']
        exact e.apply_symm_apply y
      rw [heq]; exact hy
  rw [hbase, hcomap]
  exact LinearEquiv.finrank_map_eq _ _
set_option maxHeartbeats 1000000 in
theorem label_image_le_outerTangent (i₀ : Fin d) (X Y : AffineVariety d)
    (p q : Point d) (hx : p ∈ X) (hy : q ∈ Y)
    (hchart : (q - p) i₀ ≠ 0)
    (Eqs : Finset (TrackD.PairPoly d))
    (hvanish : ∀ G ∈ Eqs,
      commonPairEquation G ∈ (commonProductImage i₀ X Y).ideal) :
    ((X.tangentSpace p).prod (Y.tangentSpace q)).map
      (TrackD.labelDeriv (LinearMap.proj i₀) p q) ≤
      outerLabelTangent Eqs i₀ p q := by
  classical
  have hprod_mem : TrackD.productPoint p q ∈ (TrackD.productVariety X Y) := by
    have hpts : TrackD.productPoint p q ∈
        (TrackD.productVariety X Y).points := by
      rw [TrackD.productVariety_points]
      constructor
      · have hL : TrackD.productLeft (TrackD.productPoint p q) = p := by
          funext i
          simp only [TrackD.productPoint, TrackD.productLeft, TrackD.pairPt,
            Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        rw [hL]; exact hx
      · have hR : TrackD.productRight (TrackD.productPoint p q) = q := by
          funext i
          simp only [TrackD.productPoint, TrackD.productRight, TrackD.pairPt,
            Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        rw [hR]; exact hy
    exact hpts
  have hg : MvPolynomial.eval (TrackD.productPoint p q)
      (TrackD.secantChartDenominator i₀) ≠ 0 := by
    rw [TrackD.eval_secantChartDenominator]
    exact hchart
  have h_all := TrackD.rational_image_tangent_all (TrackD.productVariety X Y)
    (TrackD.secantChartNumerator i₀) (TrackD.secantChartDenominator i₀)
    (TrackD.productPoint p q) hprod_mem hg
  have h_map := TrackD.rational_secant_tangent_map X Y i₀ p q hx hy hchart
  have hpt_eq : TrackD.rationalPoint (TrackD.secantChartNumerator i₀)
      (TrackD.secantChartDenominator i₀) (TrackD.productPoint p q) =
      (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk)) := by
    have hlab := TrackD.rational_secant_label i₀ p q hchart
    rw [hlab]
    funext kk
    simp only [TrackD.productPoint, Function.comp_apply, TrackD.labelPt,
      TrackD.pairPt, TrackD.dirChart, LinearMap.proj_apply]
  have h_jac : (commonProductImage i₀ X Y).tangentSpace
      (TrackD.rationalPoint (TrackD.secantChartNumerator i₀)
        (TrackD.secantChartDenominator i₀) (TrackD.productPoint p q)) ≤
      TrackD.jacKer (Eqs.image commonPairEquation)
        (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk)) := by
    rw [← hpt_eq]
    apply TrackD.tangent_le_jacKer
    intro f hf
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hf
    exact hvanish G hG
  have h_chain : (((X.tangentSpace p).prod (Y.tangentSpace q)).map
      (TrackD.labelDeriv (LinearMap.proj i₀) p q)).map
      TrackD.productLinearEquiv.toLinearMap ≤
      TrackD.jacKer (Eqs.image commonPairEquation)
        (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk)) := by
    calc (((X.tangentSpace p).prod (Y.tangentSpace q)).map
          (TrackD.labelDeriv (LinearMap.proj i₀) p q)).map
          TrackD.productLinearEquiv.toLinearMap
        = ((TrackD.productVariety X Y).tangentSpace
            (TrackD.productPoint p q)).map
            (TrackD.rationalDifferential (TrackD.secantChartNumerator i₀)
              (TrackD.secantChartDenominator i₀) (TrackD.productPoint p q)) := by
          rw [h_map]
      _ ≤ (commonProductImage i₀ X Y).tangentSpace
            (TrackD.rationalPoint (TrackD.secantChartNumerator i₀)
              (TrackD.secantChartDenominator i₀) (TrackD.productPoint p q)) := h_all
      _ ≤ _ := h_jac
  unfold outerLabelTangent
  rw [outerPairLinear_eq_productLinearEquiv]
  rwa [Submodule.map_le_iff_le_comap] at h_chain
set_option maxHeartbeats 1000000 in
theorem outer_tangent_data_from_kernels (i₀ : Fin d) (E : Finset (Poly d))
    (Eqs : Finset (TrackD.PairPoly d)) (X Y : AffineVariety d) (k : ℕ)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hXk : X.dimension = k) (hYk : Y.dimension = k)
    (hEX : ∀ f ∈ E, f ∈ X.ideal) (hEY : ∀ f ∈ E, f ∈ Y.ideal)
    (p q : Point d) (hp : p ∈ X.points) (hq : q ∈ Y.points)
    (hchart : (q - p) i₀ ≠ 0)
    (hprank : Module.finrank ℂ (TrackD.jacKer E p) ≤ k)
    (hqrank : Module.finrank ℂ (TrackD.jacKer E q) ≤ k)
    (hsrc : q - p ∉ TrackD.jacKer E p) (htgt : q - p ∉ TrackD.jacKer E q)
    (hneq : 2 ≤ k → TrackD.jacKer E p ⊔ (ℂ ∙ (q - p)) ≠
      TrackD.jacKer E q ⊔ (ℂ ∙ (q - p)))
    (hlab : Module.finrank ℂ (TrackD.jacKer (Eqs.image commonPairEquation)
      (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk))) = 2 * k)
    (hvanish : ∀ G ∈ Eqs, commonPairEquation G ∈ (commonProductImage i₀ X Y).ideal) :
    Nonempty (OuterTangentData i₀ p q X Y k (outerLabelTangent Eqs i₀ p q)) := by
  obtain ⟨hTX, hdimX⟩ := physical_tangent_eq_of_rank X hX E k hXk hEX p hp hprank
  obtain ⟨hTY, hdimY⟩ := physical_tangent_eq_of_rank Y hY E k hYk hEY q hq hqrank
  have hrank := label_image_rank_of_transverse p q i₀ hchart
    (TrackD.jacKer E p) (TrackD.jacKer E q) htgt
  rw [hdimX, hdimY] at hrank
  refine ⟨{
    TX := TrackD.jacKer E p, TY := TrackD.jacKer E q,
    hchart := hchart, hsrc := hsrc, htgt := htgt,
    hdimX := hdimX, hdimY := hdimY, hrank := hrank,
    hdimW := ?_, hW := ?_, hneq := hneq,
    hTX := hTX.symm, hTY := hTY.symm }⟩
  · rw [outerLabelTangent_finrank', hlab]
    omega
  · rw [← hTX, ← hTY]
    exact label_image_le_outerTangent i₀ X Y p q hp hq hchart Eqs hvanish
theorem outer_chart_equal_roles_or_empty {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T}
    {k i j : ℕ} {i₀ : Fin d} {ρ ε ρ' τ : ℝ}
    (chart : OuterChartCert T M k i j i₀ ρ ε ρ' τ) :
    T.sources i = T.targets i ∨ chart.G = ∅ := by
  rcases common_pool_roles_equal_or_disjoint T M i with heq | hdis
  · exact Or.inl heq
  · right
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro pq hpq
    have hqS := chart.pool.hSsub (chart.hGmem pq hpq).2
    have hqT : pq.2 ∈ TrackD.poolPts (T.targets i) :=
      (Finset.mem_filter.mp (chart.hGpoolsList pq hpq).2.1).1
    exact Finset.disjoint_left.mp hdis hqS hqT
set_option maxHeartbeats 1000000 in
theorem outer_label_rank_guard {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T}
    {k i j : ℕ} {i₀ : Fin d} {ρ ε ρ' Bdeg τ : ℝ}
    (cert : OuterRegularityCert T M k i j i₀ ρ ε ρ' Bdeg τ) (hkd : k ≤ d) :
    ∃ H : TrackD.PairPoly d,
      (∀ pq ∈ cert.chart.G, cert.good pq →
        MvPolynomial.eval (TrackD.pairPt (TrackD.toC pq.1) (TrackD.toC pq.2)) H ≠ 0) ∧
      ∀ p q : Point d, (q - p) i₀ ≠ 0 →
        MvPolynomial.eval (TrackD.pairPt p q) H ≠ 0 →
        Module.finrank ℂ (TrackD.jacKer (cert.Eqs.image commonPairEquation)
          (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk))) ≤ 2 * k := by
  let E := (cert.Eqs.image commonPairEquation).toList
  have hEfin : E.toFinset = cert.Eqs.image commonPairEquation := by
    exact Finset.toList_toFinset _
  let Z := (cert.chart.G.filter cert.good).image (outerLabelPt i₀)
  have hZ : ∀ z ∈ Z, Module.finrank ℂ (TrackD.jacKer E.toFinset z) = 2 * k := by
    intro z hz
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hpq, hgood⟩ := Finset.mem_filter.mp hpq
    rw [hEfin]
    exact cert.hsmooth pq hpq hgood
  obtain ⟨g, hgn, hgrank⟩ := finite_jacobian_rank_test E (2 * k) (by omega) Z hZ
  let G : TrackD.PairPoly d := MvPolynomial.rename finSumFinEquiv.symm g
  have hG (p q : Point d) : MvPolynomial.eval (TrackD.labelPt i₀ p q) G =
      MvPolynomial.eval (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk)) g := by
    simp [G, MvPolynomial.eval_rename, Function.comp_def]
  obtain ⟨N, H, hH⟩ := label_clear_exists i₀ G
  refine ⟨H, ?_, ?_⟩
  · intro pq hpq hgood
    rw [hH _ _ (cert.chart.hchart pq hpq), hG]
    apply mul_ne_zero (pow_ne_zero _ (cert.chart.hchart pq hpq))
    exact hgn _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpq, hgood⟩))
  · intro p q hc hn
    have hgne : MvPolynomial.eval
        (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk)) g ≠ 0 := by
      intro hz
      apply hn
      rw [hH p q hc, hG, hz, mul_zero]
    have hh := hgrank _ hgne
    rw [hEfin] at hh
    exact hh
set_option maxHeartbeats 1000000 in
theorem outer_tangent_tests_on_good {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T}
    {k i j : ℕ} {i₀ : Fin d} {ρ ε ρ' Bdeg τ : ℝ}
    (cert : OuterRegularityCert T M k i j i₀ ρ ε ρ' Bdeg τ)
    (hkj : k + j + 1 = d) (hkd : k ≤ d)
    (hE : ∀ Z, TrackD.PoolCarrier (T.sources i ∪ T.targets i) (j + 1) Z →
      ∀ f ∈ cert.chart.W.equations i, f ∈ Z.ideal)
    (hminor : ∀ y : Point d, MvPolynomial.eval y (cert.chart.W.minor i) ≠ 0 →
      Module.finrank ℂ (TrackD.jacKer (cert.chart.W.equations i) y) + (j + 1) ≤ d)
    (fs ft fm : TrackD.PairPoly d)
    (hfs : fs ∈ Submodule.span ℂ
      ((cert.chart.W.equations i).image secantSourceTest : Set _))
    (hft : ft ∈ Submodule.span ℂ
      ((cert.chart.W.equations i).image secantTargetTest : Set _))
    (hfm : 2 ≤ k → fm ∈ Submodule.span ℂ
      (combinedSecantMinors (cert.chart.W.equations i) (d - k) : Set _)) :
    ∃ sys : @OuterTestSystem d,
      (∀ pq ∈ cert.chart.G, cert.good pq →
        MvPolynomial.eval (TrackD.pairPt (TrackD.toC pq.1) (TrackD.toC pq.2))
          (fs * ft * fm) ≠ 0 → ∀ X Y : AffineVariety d,
        cert.chart.W.owner i pq.1 = X → cert.chart.W.owner i pq.2 = Y →
        OuterTestsNonvanishing sys (TrackD.toC pq.1) (TrackD.toC pq.2) ∧
        Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) X Y k
          (outerLabelTangent cert.Eqs i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)))) ∧
      (∀ pq ∈ cert.chart.G, cert.good pq → ∀ X Y : AffineVariety d, ∀ q' : Point d,
        cert.chart.W.owner i pq.1 = X → cert.chart.W.owner i pq.2 = Y →
        q' ∈ Y.points → (q' - TrackD.toC pq.1) i₀ ≠ 0 →
        (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) q'
          (finSumFinEquiv.symm kk)) ∈ (commonProductImage i₀ X Y).points →
        OuterTestsNonvanishing sys (TrackD.toC pq.1) q' →
        Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) q' X Y k
          (outerLabelTangent cert.Eqs i₀ (TrackD.toC pq.1) q'))) := by
  obtain ⟨H, hHgood, hHrank⟩ := outer_label_rank_guard cert hkd
  let sys : @OuterTestSystem d := {
    gph := cert.chart.W.minor i
    srcTests := {fs, fm, H}
    tgtTests := {ft} }
  have hsource (pq : RPoint d × RPoint d) (hpq : pq ∈ cert.chart.G) :=
    common_retained_owner_regular (T.sources i) (T.sources i ∪ T.targets i)
      Finset.subset_union_left (j + 1) (cert.chart.W.equations i) (cert.chart.W.minor i)
      (cert.chart.W.owner i) (cert.chart.W.supported i) pq.1
      (cert.chart.hGpoolsList pq hpq).1
  have htarget (pq : RPoint d × RPoint d) (hpq : pq ∈ cert.chart.G) :=
    common_retained_owner_regular (T.targets i) (T.sources i ∪ T.targets i)
      Finset.subset_union_right (j + 1) (cert.chart.W.equations i) (cert.chart.W.minor i)
      (cert.chart.W.owner i) (cert.chart.W.supported i) pq.2
      (cert.chart.hGpoolsList pq hpq).2.1
  have hsecond : ∀ pq ∈ cert.chart.G, cert.good pq →
      ∀ X Y : AffineVariety d, ∀ q' : Point d,
        cert.chart.W.owner i pq.1 = X → cert.chart.W.owner i pq.2 = Y →
        q' ∈ Y.points → (q' - TrackD.toC pq.1) i₀ ≠ 0 →
        (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) q'
          (finSumFinEquiv.symm kk)) ∈ (commonProductImage i₀ X Y).points →
        OuterTestsNonvanishing sys (TrackD.toC pq.1) q' →
        Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) q' X Y k
          (outerLabelTangent cert.Eqs i₀ (TrackD.toC pq.1) q')) := by
    intro pq hpq hgood X Y q' hX hY hq' hc hlabel hn
    obtain ⟨r, hr, hrX, hrY⟩ := cert.chart.hown pq hpq
    have hXr : X = r.1 := by rw [← hX, cert.chart.hWownF]; exact hrX
    have hYr : Y = r.2 := by rw [← hY, cert.chart.hWownF]; exact hrY
    have hirr := cert.chart.pool.hRirr r hr
    have hdim := cert.chart.pool.hRdim r hr
    rw [← hXr, ← hYr] at hirr hdim
    have hpdata := hsource pq hpq
    have hqdata := htarget pq hpq
    rw [hX] at hpdata
    rw [hY] at hqdata
    have hprank : Module.finrank ℂ
        (TrackD.jacKer (cert.chart.W.equations i) (TrackD.toC pq.1)) ≤ k := by
      have hh := hminor _ hpdata.2.2.2.2.2.1
      omega
    have hqrank : Module.finrank ℂ
        (TrackD.jacKer (cert.chart.W.equations i) q') ≤ k := by
      have hh := hminor _ hn.1
      omega
    have hs : q' - TrackD.toC pq.1 ∉
        TrackD.jacKer (cert.chart.W.equations i) (TrackD.toC pq.1) :=
      secantSource_combination_transverse _ _ _ hfs
        (hn.2.1 fs (by simp [sys]))
    have ht : q' - TrackD.toC pq.1 ∉ TrackD.jacKer (cert.chart.W.equations i) q' :=
      secantTarget_combination_transverse _ _ _ hft
        (hn.2.2 ft (by simp [sys]))
    have hpk := (physical_tangent_eq_of_rank X hirr.1 (cert.chart.W.equations i)
      k hdim.1 (hE X hpdata.1) _ hpdata.2.1 hprank).2
    have hneq : 2 ≤ k →
        TrackD.jacKer (cert.chart.W.equations i) (TrackD.toC pq.1) ⊔ (ℂ ∙ (q' - TrackD.toC pq.1)) ≠
        TrackD.jacKer (cert.chart.W.equations i) q' ⊔ (ℂ ∙ (q' - TrackD.toC pq.1)) := by
      intro hk2
      exact combinedSecant_combination_unequal _ _ _ k hkd hs ht hpk (hfm hk2)
        (hn.2.1 fm (by simp [sys]))
    have hvanish : ∀ G ∈ cert.Eqs,
        commonPairEquation G ∈ (commonProductImage i₀ X Y).ideal := by
      simpa only [hX, hY] using cert.hvanish pq hpq hgood
    have hU := cert.chart.hU _ (cert.chart.hUmem pq hpq)
    rw [hX, hY] at hU
    have hlo := TrackD.tangent_finrank_ge_dimension _ hU.1 _ hlabel
    rw [hU.2] at hlo
    have hle := Submodule.finrank_mono
      (TrackD.tangent_le_jacKer (commonProductImage i₀ X Y)
        (cert.Eqs.image commonPairEquation) (by
          intro f hf
          obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hf
          exact hvanish G hG)
        (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) q' (finSumFinEquiv.symm kk)))
    have hhi := hHrank _ _ hc (hn.2.1 H (by simp [sys]))
    have heq : Module.finrank ℂ (TrackD.jacKer (cert.Eqs.image commonPairEquation)
        (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) q' (finSumFinEquiv.symm kk))) = 2 * k := by
      omega
    exact outer_tangent_data_from_kernels i₀ (cert.chart.W.equations i) cert.Eqs
      X Y k hirr.1 hirr.2 hdim.1 hdim.2 (hE X hpdata.1) (hE Y hqdata.1)
      _ q' hpdata.2.1 hq' hc hprank hqrank hs ht hneq heq hvanish
  refine ⟨sys, ?_, hsecond⟩
  intro pq hpq hgood hn X Y hX hY
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hn
  have hnon : OuterTestsNonvanishing sys (TrackD.toC pq.1) (TrackD.toC pq.2) := by
    refine ⟨(htarget pq hpq).2.2.2.2.2.1, ?_, ?_⟩
    · intro G hG
      simp only [sys, Finset.mem_insert, Finset.mem_singleton] at hG
      rcases hG with rfl | rfl | rfl
      · exact hn.1.1
      · exact hn.2
      · exact hHgood pq hpq hgood
    · intro G hG
      have hGft : G = ft := by simpa only [sys, Finset.mem_singleton] using hG
      subst G
      exact hn.1.2
  refine ⟨hnon, hsecond pq hpq hgood X Y _ hX hY ?_ (cert.chart.hchart pq hpq) ?_ hnon⟩
  · have hh := (htarget pq hpq).2.1
    rw [hY] at hh
    exact hh
  · simpa only [hX, hY] using cert.chart.hlabel pq hpq
set_option maxHeartbeats 1000000 in
def outer_regularity_restrict {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T}
    {k i j : ℕ} {i₀ : Fin d} {ρ ε ρ₀ ρ₁ η Bdeg τ : ℝ}
    (cert : OuterRegularityCert T M k i j i₀ ρ ε ρ₀ Bdeg τ)
    (keep : RPoint d × RPoint d → Prop) (hη : 0 ≤ η) (hbudget : ρ₀ + η ≤ ρ₁)
    (hloss : ((cert.chart.G.filter (fun pq => ¬ keep pq)).card : ℝ) ≤
      η * (cert.chart.pool.S.card : ℝ) ^ 2) :
    OuterRegularityCert T M k i j i₀ ρ ε ρ₁ Bdeg τ where
  chart := cert.chart.mono (by linarith)
  Eqs := cert.Eqs
  good := fun pq => cert.good pq ∧ keep pq
  hEqdeg := cert.hEqdeg
  hbad := by
    have hsub : cert.chart.G.filter (fun pq => ¬ (cert.good pq ∧ keep pq)) ⊆
        cert.chart.G.filter (fun pq => ¬ cert.good pq) ∪
          cert.chart.G.filter (fun pq => ¬ keep pq) := by
      intro pq hpq
      obtain ⟨hpq, hn⟩ := Finset.mem_filter.mp hpq
      by_cases hg : cert.good pq
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpq, fun hk => hn ⟨hg, hk⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpq, hg⟩)
    have hcard : ((cert.chart.G.filter (fun pq => ¬ (cert.good pq ∧ keep pq))).card : ℝ) ≤
        ((cert.chart.G.filter (fun pq => ¬ cert.good pq)).card : ℝ) +
          ((cert.chart.G.filter (fun pq => ¬ keep pq)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hh := hcard.trans (add_le_add cert.hbad hloss)
    have hmul := mul_le_mul_of_nonneg_right hbudget (sq_nonneg (cert.chart.pool.S.card : ℝ))
    have htotal : ((cert.chart.G.filter (fun pq => ¬ (cert.good pq ∧ keep pq))).card : ℝ) ≤
        ρ₁ * (cert.chart.pool.S.card : ℝ) ^ 2 := by
      nlinarith
    convert htotal using 1 <;> dsimp only [OuterChartCert.mono]
    congr 2
    ext pq
    simp only [Finset.mem_filter]
  hvanish := fun pq hpq hg => cert.hvanish pq hpq hg.1
  hsmooth := fun pq hpq hg => cert.hsmooth pq hpq hg.1
set_option maxHeartbeats 1000000 in
theorem outer_chart_physical_tests {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T}
    {k i j : ℕ} {i₀ : Fin d} {ρ ε ρ' τ η : ℝ}
    (chart : OuterChartCert T M k i j i₀ ρ ε ρ' τ)
    (hkj : k + j + 1 = d) (hk : 1 ≤ k) (D : ℕ)
    (hdeg : ∀ f ∈ chart.W.equations i, f.totalDegree ≤ D)
    (hE : ∀ Z, TrackD.PoolCarrier (T.sources i ∪ T.targets i) (j + 1) Z →
      ∀ f ∈ chart.W.equations i, f ∈ Z.ideal)
    (hminor : ∀ y : Point d, MvPolynomial.eval y (chart.W.minor i) ≠ 0 →
      Module.finrank ℂ (TrackD.jacKer (chart.W.equations i) y) + (j + 1) ≤ d)
    (L : CommonProductLists chart.W η)
    (hgeometry : ∀ X ∈ chart.W.sourceCarriers i, ∀ Y ∈ L.lists i X,
      TrackD.GenericallyTransverse X Y) :
    ∃ fs ft fm : TrackD.PairPoly d,
      fs ∈ Submodule.span ℂ ((chart.W.equations i).image secantSourceTest : Set _) ∧
      ft ∈ Submodule.span ℂ ((chart.W.equations i).image secantTargetTest : Set _) ∧
      (2 ≤ k → fm ∈ Submodule.span ℂ
        (combinedSecantMinors (chart.W.equations i) (d - k) : Set _)) ∧
      (fs * ft * fm).totalDegree ≤ (2 * d + 2) * D ∧
      ∀ pq ∈ chart.G, chart.W.owner i pq.2 ∈ L.lists i (chart.W.owner i pq.1) →
        ¬ TrackD.VanishesOnProduct (fs * ft * fm)
          (chart.W.owner i pq.1) (chart.W.owner i pq.2) := by
  let R := (chart.G.filter (fun pq => chart.W.owner i pq.2 ∈
    L.lists i (chart.W.owner i pq.1))).image
      (fun pq => (chart.W.owner i pq.1, chart.W.owner i pq.2))
  have hwitness (r : AffineVariety d × AffineVariety d) (hr : r ∈ R) :
      ∃ pq ∈ chart.G, chart.W.owner i pq.2 ∈ L.lists i (chart.W.owner i pq.1) ∧
        chart.W.owner i pq.1 = r.1 ∧ chart.W.owner i pq.2 = r.2 := by
    obtain ⟨pq, hpq, heq⟩ := Finset.mem_image.mp hr
    obtain ⟨hpq, hlist⟩ := Finset.mem_filter.mp hpq
    exact ⟨pq, hpq, hlist, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  have hR (r : AffineVariety d × AffineVariety d) (hr : r ∈ R) :
      r.1.IsIrreducible ∧ r.2.IsIrreducible ∧ r.1.dimension = k ∧ r.2.dimension = k := by
    obtain ⟨pq, hpq, _, hX, hY⟩ := hwitness r hr
    obtain ⟨r₀, hr₀, hrX, hrY⟩ := chart.hown pq hpq
    have hXr : r.1 = r₀.1 := by rw [← hX, chart.hWownF]; exact hrX
    have hYr : r.2 = r₀.2 := by rw [← hY, chart.hWownF]; exact hrY
    have hirr := chart.pool.hRirr r₀ hr₀
    have hdim := chart.pool.hRdim r₀ hr₀
    rw [← hXr, ← hYr] at hirr hdim
    exact ⟨hirr.1, hirr.2, hdim.1, hdim.2⟩
  have hgeneric (X : AffineVariety d) (hX : X.IsIrreducible) (hdim : X.dimension = k)
      (hcarrier : TrackD.PoolCarrier (T.sources i ∪ T.targets i) (j + 1) X)
      (x : Point d) (hx : x ∈ X.points) (hn : MvPolynomial.eval x (chart.W.minor i) ≠ 0) :
      TrackD.ForGeneralPoint X (fun p => X.tangentSpace p =
        TrackD.jacKer (chart.W.equations i) p ∧
        Module.finrank ℂ (TrackD.jacKer (chart.W.equations i) p) = k) := by
    apply physical_tangent_generic X hX (chart.W.equations i) (chart.W.minor i) k hdim
      (hE X hcarrier) ⟨x, hx, hn⟩
    intro y hy
    have hh := hminor y hy
    omega
  have htr (r : AffineVariety d × AffineVariety d) (hr : r ∈ R) :
      TrackD.GenericallyTransverse r.1 r.2 := by
    obtain ⟨pq, hpq, hlist, hX, hY⟩ := hwitness r hr
    have hsource : chart.W.owner i pq.1 ∈ chart.W.sourceCarriers i :=
      Finset.mem_image_of_mem _ (chart.hGpoolsList pq hpq).1
    rw [← hX, ← hY]
    exact hgeometry _ hsource _ hlist
  have hpeq (r : AffineVariety d × AffineVariety d) (hr : r ∈ R) :
      TrackD.ForGeneralPoint r.1 (fun p => r.1.tangentSpace p =
        TrackD.jacKer (chart.W.equations i) p ∧
        Module.finrank ℂ (TrackD.jacKer (chart.W.equations i) p) = k) := by
    obtain ⟨pq, hpq, _, hX, _⟩ := hwitness r hr
    have hh := common_retained_owner_regular (T.sources i) (T.sources i ∪ T.targets i)
      Finset.subset_union_left (j + 1) (chart.W.equations i) (chart.W.minor i)
      (chart.W.owner i) (chart.W.supported i) pq.1 (chart.hGpoolsList pq hpq).1
    rw [hX] at hh
    exact hgeneric r.1 (hR r hr).1 (hR r hr).2.2.1 hh.1 _ hh.2.1 hh.2.2.2.2.2.1
  have hqeq (r : AffineVariety d × AffineVariety d) (hr : r ∈ R) :
      TrackD.ForGeneralPoint r.2 (fun q => r.2.tangentSpace q =
        TrackD.jacKer (chart.W.equations i) q ∧
        Module.finrank ℂ (TrackD.jacKer (chart.W.equations i) q) = k) := by
    obtain ⟨pq, hpq, _, _, hY⟩ := hwitness r hr
    have hh := common_retained_owner_regular (T.targets i) (T.sources i ∪ T.targets i)
      Finset.subset_union_right (j + 1) (chart.W.equations i) (chart.W.minor i)
      (chart.W.owner i) (chart.W.supported i) pq.2 (chart.hGpoolsList pq hpq).2.1
    rw [hY] at hh
    exact hgeneric r.2 (hR r hr).2.1 (hR r hr).2.2.2 hh.1 _ hh.2.1 hh.2.2.2.2.2.1
  have hspan : 2 ≤ k → ∀ r ∈ R, ¬ ∃ Ff : AffineSubspace ℂ (Point d),
      Module.finrank ℂ Ff.direction ≤ k + 1 ∧ r.1.points ⊆ ↑Ff := by
    intro hk2 r hr
    obtain ⟨pq, hpq, _, hX, _⟩ := hwitness r hr
    have hh := chart.pool.hspan hk2 pq.1 (chart.hGmem pq hpq).1
    rw [← chart.hWownF pq.1, hX] at hh
    exact hh
  obtain ⟨fs, ft, fm, hfs, hft, hfm, hdegree, hnonvan⟩ :=
    exists_physical_pair_tests (chart.W.equations i) D k R hk hdeg hR htr hpeq hqeq hspan
  refine ⟨fs, ft, fm, hfs, hft, hfm, hdegree, ?_⟩
  intro pq hpq hlist
  exact hnonvan _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpq, hlist⟩))
set_option maxHeartbeats 1000000 in
theorem outer_tangent_tests_of_plateau {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (k j : ℕ) (hkj : k + j + 1 = d) (hk : 1 ≤ k ∧ k + 1 < d)
    (i₀ : Fin d) (ρ ε : ℝ) (Bdeg : ℕ → ℝ) (τ : ℝ)
    (hρ1 : ρ < 1) (ξ : ℝ) (hξ : 0 < ξ)
    (hplateau : TrackD.OnPlateau M.b (j + 1) ξ τ)
    (W : CommonPhysicalSequence T M (j + 1) τ)
    (hreg : ∀ ρ'' : ℝ, 0 < ρ'' → ∀ᶠ i in atTop,
      ∃ cert : OuterRegularityCert T M k i j i₀ ρ ε ρ'' (Bdeg i) τ,
        cert.chart.W = W) :
    ∀ ρ' : ℝ, 0 < ρ' → ∀ᶠ i in atTop,
      ∃ (cert : OuterRegularityCert T M k i j i₀ ρ ε ρ' (Bdeg i) τ)
        (_ : cert.chart.W = W) (sys : @OuterTestSystem d),
      (∀ pq ∈ cert.chart.G, cert.good pq → ∀ X Y : AffineVariety d,
        cert.chart.W.owner i pq.1 = X → cert.chart.W.owner i pq.2 = Y →
        OuterTestsNonvanishing sys (TrackD.toC pq.1) (TrackD.toC pq.2) ∧
        Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) X Y k
          (outerLabelTangent cert.Eqs i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)))) ∧
      (∀ pq ∈ cert.chart.G, cert.good pq → ∀ X Y : AffineVariety d, ∀ q' : Point d,
        cert.chart.W.owner i pq.1 = X → cert.chart.W.owner i pq.2 = Y →
        q' ∈ Y.points → (q' - TrackD.toC pq.1) i₀ ≠ 0 →
        (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) q'
          (finSumFinEquiv.symm kk)) ∈ (commonProductImage i₀ X Y).points →
        OuterTestsNonvanishing sys (TrackD.toC pq.1) q' →
        Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) q' X Y k
          (outerLabelTangent cert.Eqs i₀ (TrackD.toC pq.1) q'))) := by
  intro ρ' hρ'
  have hj : j + 1 < d := by omega
  have hτ : -1 < τ := by
    have hb := common_profile_time_lower M ⟨0, by omega⟩
    have hh := (hplateau ⟨0, by omega⟩).1 (by change (0 : ℕ) < j + 1; omega)
    linarith
  obtain ⟨L⟩ := selected_common_product_lists W hj (by omega) 1 (by norm_num)
  have h1ρ : 0 < 1 - ρ := by linarith
  let θ : ℝ := (ρ' / 3) * (1 - ρ) ^ 2
  let K : ℝ := 2 * d + 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hK : 1 ≤ K := by dsimp [K]; have := Nat.cast_nonneg (α := ℝ) d; linarith
  filter_upwards [hreg (ρ' / 3) (by positivity), W.tests, L.geometry,
    common_list_pair_loss W L θ hθ,
    common_source_product_testing T M (j + 1) hj τ ξ W hτ hξ hplateau θ K hθ hK]
    with i hci htests hgeo hlists hprod
  obtain ⟨cert, hpin⟩ := hci
  subst W
  rcases outer_chart_equal_roles_or_empty cert.chart with hroles | hGempty
  · let D : ℕ := ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ⌋₊
    have hT0 : 0 ≤ TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ := by
      unfold TrackD.testDeg
      exact (mul_pos (regime.B_pos i) (Real.exp_pos _)).le
    have hdegree : ∀ f ∈ cert.chart.W.equations i, f.totalDegree ≤ D := by
      intro f hf
      exact Nat.le_floor (htests.1 f hf)
    have hgeometry : ∀ X ∈ cert.chart.W.sourceCarriers i,
        ∀ Y ∈ L.lists i X, TrackD.GenericallyTransverse X Y := by
      intro X hX Y hY
      exact (hgeo X hX Y hY).mono (fun _ _ _ _ hh => ⟨hh.1, hh.2.1⟩)
    obtain ⟨fs, ft, fm, hfs, hft, hfm, hFdeg, hFn⟩ := outer_chart_physical_tests
      cert.chart hkj hk.1 D hdegree htests.2.2.1 htests.2.2.2 L hgeometry
    let Ftest := fs * ft * fm
    have hFreal : (Ftest.totalDegree : ℝ) ≤ K * (D : ℝ) := by
      dsimp [Ftest, K]
      exact_mod_cast hFdeg
    have hDbound : (D : ℝ) ≤ TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ :=
      Nat.floor_le hT0
    have hFbound := hFreal.trans
      (mul_le_mul_of_nonneg_left hDbound (by dsimp [K]; positivity))
    let n : ℝ := (TrackD.poolPts (T.sources i)).card
    let s : ℝ := cert.chart.pool.S.card
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hscale : θ * n ^ 2 ≤ (ρ' / 3) * s ^ 2 := by
      have hh := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1 - ρ) hn0)
        cert.chart.pool.hScard 2
      calc θ * n ^ 2 = (ρ' / 3) * ((1 - ρ) * n) ^ 2 := by dsimp [θ]; ring
        _ ≤ (ρ' / 3) * s ^ 2 := mul_le_mul_of_nonneg_left hh (by positivity)
    let badL := cert.chart.G.filter (fun pq =>
      cert.chart.W.owner i pq.2 ∉ L.lists i (cert.chart.W.owner i pq.1))
    let badF := cert.chart.G.filter (fun pq =>
      cert.chart.W.owner i pq.2 ∈ L.lists i (cert.chart.W.owner i pq.1) ∧
      MvPolynomial.eval (TrackD.pairPt (TrackD.toC pq.1) (TrackD.toC pq.2)) Ftest = 0)
    have hbadL : (badL.card : ℝ) ≤ θ * n ^ 2 := by
      have hsub : badL ⊆ (cert.chart.W.sources i ×ˢ cert.chart.W.targets i).filter (fun pq =>
          cert.chart.W.owner i pq.2 ∉ L.lists i (cert.chart.W.owner i pq.1)) := by
        intro pq hpq
        obtain ⟨hpq, hnot⟩ := Finset.mem_filter.mp hpq
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(cert.chart.hGpoolsList pq hpq).1, (cert.chart.hGpoolsList pq hpq).2.1⟩, hnot⟩
      have hcard : (badL.card : ℝ) ≤
          (((cert.chart.W.sources i ×ˢ cert.chart.W.targets i).filter (fun pq =>
            cert.chart.W.owner i pq.2 ∉ L.lists i (cert.chart.W.owner i pq.1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hh := hcard.trans hlists
      rw [← common_physical_same_pool cert.chart.W i hroles] at hh
      have hret : (cert.chart.W.sources i).card ≤ (TrackD.poolPts (T.sources i)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hretR : ((cert.chart.W.sources i).card : ℝ) ≤ n := by
        dsimp [n]
        exact_mod_cast hret
      calc (badL.card : ℝ) ≤ θ * (cert.chart.W.sources i).card * (cert.chart.W.sources i).card := hh
        _ = θ * ((cert.chart.W.sources i).card : ℝ) ^ 2 := by ring
        _ ≤ θ * n ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hretR 2) hθ.le
    have hbadF : (badF.card : ℝ) ≤ θ * n ^ 2 := by
      have hsub : badF ⊆
          (TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.sources i)).filter (fun pq =>
            MvPolynomial.eval (TrackD.pairPt (TrackD.toC pq.1) (TrackD.toC pq.2)) Ftest = 0 ∧
            ¬ TrackD.VanishesOnProduct Ftest (cert.chart.W.owner i pq.1)
              (cert.chart.W.owner i pq.2)) := by
        intro pq hpq
        obtain ⟨hpq, hlist, hz⟩ := Finset.mem_filter.mp hpq
        have hmem := cert.chart.hGmem pq hpq
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨cert.chart.pool.hSsub hmem.1, cert.chart.pool.hSsub hmem.2⟩, hz, hFn pq hpq hlist⟩
      have hcard : (badF.card : ℝ) ≤
          (((TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.sources i)).filter (fun pq =>
            MvPolynomial.eval (TrackD.pairPt (TrackD.toC pq.1) (TrackD.toC pq.2)) Ftest = 0 ∧
            ¬ TrackD.VanishesOnProduct Ftest (cert.chart.W.owner i pq.1)
              (cert.chart.W.owner i pq.2))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hcard.trans (hprod Ftest hFbound)
    let keep : RPoint d × RPoint d → Prop := fun pq =>
      cert.chart.W.owner i pq.2 ∈ L.lists i (cert.chart.W.owner i pq.1) ∧
      MvPolynomial.eval (TrackD.pairPt (TrackD.toC pq.1) (TrackD.toC pq.2)) Ftest ≠ 0
    have hloss : ((cert.chart.G.filter (fun pq => ¬ keep pq)).card : ℝ) ≤
        (2 * ρ' / 3) * (cert.chart.pool.S.card : ℝ) ^ 2 := by
      have hsub : cert.chart.G.filter (fun pq => ¬ keep pq) ⊆ badL ∪ badF := by
        intro pq hpq
        obtain ⟨hpq, hn⟩ := Finset.mem_filter.mp hpq
        by_cases hlist : cert.chart.W.owner i pq.2 ∈ L.lists i (cert.chart.W.owner i pq.1)
        · have hz : MvPolynomial.eval (TrackD.pairPt (TrackD.toC pq.1) (TrackD.toC pq.2)) Ftest = 0 := by
            by_contra hne
            exact hn ⟨hlist, hne⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpq, hlist, hz⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpq, hlist⟩)
      have hcard : ((cert.chart.G.filter (fun pq => ¬ keep pq)).card : ℝ) ≤
          (badL.card : ℝ) + (badF.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      calc _ ≤ (badL.card : ℝ) + (badF.card : ℝ) := hcard
        _ ≤ θ * n ^ 2 + θ * n ^ 2 := add_le_add hbadL hbadF
        _ ≤ (ρ' / 3) * s ^ 2 + (ρ' / 3) * s ^ 2 := add_le_add hscale hscale
        _ = (2 * ρ' / 3) * (cert.chart.pool.S.card : ℝ) ^ 2 := by dsimp [s]; ring
    obtain ⟨sys, hfirst, hsecond⟩ := outer_tangent_tests_on_good cert hkj (by omega)
      htests.2.2.1 htests.2.2.2 fs ft fm hfs hft hfm
    let cert' := outer_regularity_restrict (ρ₁ := ρ') (η := 2 * ρ' / 3)
      cert keep (by positivity) (by linarith) (by
        convert hloss using 1 <;> congr 2 <;> ext pq <;> simp only [Finset.mem_filter])
    refine ⟨cert', rfl, sys, ?_, ?_⟩
    · intro pq hpq hgood
      change cert.good pq ∧ keep pq at hgood
      exact hfirst pq hpq hgood.1 hgood.2.2
    · intro pq hpq hgood
      change cert.good pq ∧ keep pq at hgood
      exact hsecond pq hpq hgood.1
  · let cert' := outer_regularity_restrict (ρ₁ := ρ') (η := 0)
      cert (fun _ => True) (by norm_num) (by linarith) (by simp)
    refine ⟨cert', rfl, { gph := 0, srcTests := ∅, tgtTests := ∅ }, ?_, ?_⟩
    · intro pq hpq
      have hh : pq ∈ cert.chart.G := hpq
      exfalso
      simpa [hGempty] using hh
    · intro pq hpq
      have hh : pq ∈ cert.chart.G := hpq
      exfalso
      simpa [hGempty] using hh
set_option maxHeartbeats 1000000 in
theorem outer_tangent_tests {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (k j : ℕ) (hkj : k + j + 1 = d) (hk : 1 ≤ k ∧ k + 1 < d)
    (i₀ : Fin d) (ρ ε : ℝ) (Bdeg : ℕ → ℝ) (τ : ℝ)
    (hρ1 : ρ < 1) (ξ : ℝ) (hξ : 0 < ξ)
    (hplateau : TrackD.OnPlateau M.b (j + 1) ξ τ)
    (W : CommonPhysicalSequence T M (j + 1) τ)
    (hreg : ∀ ρ'' : ℝ, 0 < ρ'' → ∀ᶠ i in atTop,
      ∃ cert : OuterRegularityCert T M k i j i₀ ρ ε ρ'' (Bdeg i) τ,
        cert.chart.W = W) :
    ∀ ρ' : ℝ, 0 < ρ' → ∀ᶠ i in atTop,
      ∃ (cert : OuterRegularityCert T M k i j i₀ ρ ε ρ' (Bdeg i) τ)
        (_ : cert.chart.W = W)
        (sys : @OuterTestSystem d),
      (∀ pq ∈ cert.chart.G, cert.good pq → ∀ X Y : AffineVariety d,
        cert.chart.W.owner i pq.1 = X → cert.chart.W.owner i pq.2 = Y →
        OuterTestsNonvanishing sys (TrackD.toC pq.1) (TrackD.toC pq.2) ∧
        Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) X Y k
          (outerLabelTangent cert.Eqs i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)))) ∧
      (∀ pq ∈ cert.chart.G, cert.good pq → ∀ X Y : AffineVariety d, ∀ q' : Point d,
        cert.chart.W.owner i pq.1 = X → cert.chart.W.owner i pq.2 = Y →
        q' ∈ Y.points →
        (q' - TrackD.toC pq.1) i₀ ≠ 0 →
        (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) q'
          (finSumFinEquiv.symm kk)) ∈ (commonProductImage i₀ X Y).points →
        OuterTestsNonvanishing sys (TrackD.toC pq.1) q' →
        Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) q' X Y k
          (outerLabelTangent cert.Eqs i₀ (TrackD.toC pq.1) q'))) :=
  outer_tangent_tests_of_plateau T M k j hkj hk i₀ ρ ε Bdeg τ hρ1 ξ hξ hplateau W hreg
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.OuterDiscard
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def outerGammaInEqs (i₀ : Fin d) (Eqs : Finset (TrackD.PairPoly d)) (p : Point d)
    (γ : ProjectiveVariety d) : Prop :=
  ∀ G ∈ Eqs, ∀ z ∈ γ.points, z.rep i₀ ≠ 0 →
    MvPolynomial.eval (TrackD.pairPt p ((z.rep i₀)⁻¹ • z.rep)) G = 0
def outerLineCap {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (i : ℕ) : ℝ :=
  TrackD.cfgB (regime.P i) ^ selectionTolerance (T.precision i)
theorem exists_witness_of_not_outerGammaInEqs (i₀ : Fin d)
    (Eqs : Finset (TrackD.PairPoly d)) (p : Point d) (γ : ProjectiveVariety d)
    (h : ¬ outerGammaInEqs i₀ Eqs p γ) :
    ∃ G ∈ Eqs, ∃ z ∈ γ.points, z.rep i₀ ≠ 0 ∧
      MvPolynomial.eval (TrackD.pairPt p (((z.rep i₀)⁻¹) • z.rep)) G ≠ 0 := by
  classical
  unfold outerGammaInEqs at h
  push_neg at h
  obtain ⟨G, hGmem, z, hzmem, hw, hne⟩ := h
  exact ⟨G, hGmem, z, hzmem, hw, hne⟩
theorem good_pair_label_vanishing {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (k i j : ℕ) (i₀ : Fin d) (ρ ε ρ' Bdeg : ℝ) {τ : ℝ}
    (cert : OuterRegularityCert T M k i j i₀ ρ ε ρ' Bdeg τ)
    (pq : RPoint d × RPoint d) (hpq : pq ∈ cert.chart.G)
    (hgood : cert.good pq) (G : TrackD.PairPoly d) (hG : G ∈ cert.Eqs) :
    MvPolynomial.eval
      (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)
        (finSumFinEquiv.symm kk))
      (commonPairEquation G) = 0 := by
  have hmem := cert.hvanish pq hpq hgood G hG
  have hpt := cert.chart.hlabel pq hpq
  have hzero := MvPolynomial.mem_zeroLocus_iff.mp hpt _ hmem
  simpa [MvPolynomial.aeval_eq_eval] using hzero
theorem good_pair_homogenized_vanishing_at_displacement
    {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (k i j : ℕ) (i₀ : Fin d) (ρ ε ρ' Bdeg : ℝ) {τ : ℝ}
    (cert : OuterRegularityCert T M k i j i₀ ρ ε ρ' Bdeg τ)
    (pq : RPoint d × RPoint d) (hpq : pq ∈ cert.chart.G)
    (hgood : cert.good pq) (G : TrackD.PairPoly d) (hG : G ∈ cert.Eqs) :
    MvPolynomial.eval (TrackD.toC pq.2 - TrackD.toC pq.1)
      (MOLiftAux.chartHomogenize
        (TrackD.pairFixLeft G (TrackD.toC pq.1)) i₀) = 0 := by
  classical
  set p := TrackD.toC pq.1 with hpdef
  set q := TrackD.toC pq.2 with hqdef
  set v := q - p with hvdef
  have hchart : v i₀ ≠ 0 := cert.chart.hchart pq hpq
  set H := TrackD.pairFixLeft G p with hHdef
  have heval := MOLiftAux.chartHomogenize_eval H i₀ v hchart
  rw [heval]
  have hspec : MvPolynomial.eval (((v i₀)⁻¹) • v) H =
      MvPolynomial.eval (TrackD.pairPt p (((v i₀)⁻¹) • v)) G := by
    rw [hHdef]
    exact TrackD.eval_pairFixLeft G p _
  rw [hspec]
  have hlabel_eq : TrackD.pairPt p (((v i₀)⁻¹) • v) =
      TrackD.labelPt i₀ p q := by
    simp [TrackD.labelPt, hvdef]
  rw [hlabel_eq]
  have hlab := good_pair_label_vanishing T M k i j i₀ ρ ε ρ' Bdeg cert pq hpq hgood G hG
  have hrename : MvPolynomial.eval
      (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk))
      (commonPairEquation G) =
      MvPolynomial.eval (TrackD.labelPt i₀ p q) G := by
    simp only [commonPairEquation, MvPolynomial.eval_rename]
    have hcomp : ((fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk)) ∘
        ⇑finSumFinEquiv) = TrackD.labelPt i₀ p q := by
      funext x
      simp [Function.comp]
    rw [hcomp]
  have hlab' : MvPolynomial.eval (TrackD.labelPt i₀ p q) G = 0 := hrename ▸ hlab
  rw [hlab']
  exact mul_zero _
theorem noncontained_curve_zero_finset (i₀ : Fin d)
    (Eqs : Finset (TrackD.PairPoly d)) (Bdeg : ℝ)
    (hdeg : ∀ G ∈ Eqs, (G.totalDegree : ℝ) ≤ Bdeg)
    (p : Point d) (γ : ProjectiveVariety d) (hγ : γ.IsIrreducible)
    (hdim : γ.dimension = 1) (hnot : ¬ outerGammaInEqs i₀ Eqs p γ) :
    ∃ Z : Finset (ProjectivePoint d),
      (Z.card : ℝ) ≤ (γ.degree : ℝ) * Bdeg ∧
      ∀ z ∈ γ.points,
        (∀ G ∈ Eqs, MvPolynomial.eval z.rep
          (MOLiftAux.chartHomogenize (TrackD.pairFixLeft G p) i₀) = 0) → z ∈ Z := by
  obtain ⟨G, hG, z, hz, hw, hne⟩ :=
    exists_witness_of_not_outerGammaInEqs i₀ Eqs p γ hnot
  let H := TrackD.pairFixLeft G p
  have hH : MvPolynomial.eval (((z.rep i₀)⁻¹) • z.rep) H ≠ 0 := by
    rw [TrackD.eval_pairFixLeft]
    exact hne
  have hnon := MOLiftAux.chartHomogenize_not_mem_of_witness H i₀ γ z hz hw hH
  obtain ⟨Z, hZ, hcard⟩ := MOLiftAux.projective_curve_zero_finset γ hγ hdim
    (MOLiftAux.chartHomogenize H i₀) H.totalDegree
    (MOLiftAux.chartHomogenize_homogeneous H i₀) hnon
  have hHdeg : (H.totalDegree : ℝ) ≤ Bdeg := by
    have hle : H.totalDegree ≤ G.totalDegree := MOLiftAux.pairFixLeft_totalDegree_le G p
    exact (by exact_mod_cast hle : (H.totalDegree : ℝ) ≤ (G.totalDegree : ℝ)).trans (hdeg G hG)
  refine ⟨Z, ?_, ?_⟩
  · calc
      (Z.card : ℝ) ≤ (H.totalDegree : ℝ) * (γ.degree : ℝ) := hcard
      _ ≤ Bdeg * (γ.degree : ℝ) :=
        mul_le_mul_of_nonneg_right hHdeg (MOLiftAux.projective_degree_nonneg γ)
      _ = (γ.degree : ℝ) * Bdeg := mul_comm _ _
  · intro u hu hzero
    exact (hZ u).2 ⟨hu, hzero G hG⟩
theorem outer_discard_uncontained {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (k i j : ℕ) (i₀ : Fin d) (ρ ε ρ' Bdeg : ℝ) {τ : ℝ}
    (cert : OuterRegularityCert T M k i j i₀ ρ ε ρ' Bdeg τ)
    (Cf : TrackD.Pt d → ProjectiveFamily.Family d)
    (hDir : ∀ pq ∈ cert.chart.G, cert.good pq →
      TrackD.DirIn (Cf pq.1) pq.1 pq.2)
    (E : ℝ) (hE : ∀ p ∈ cert.chart.pool.S,
      ((ProjectiveFamily.degree (Cf p) : ℚ) : ℝ) ≤ E)
    (hsmall : E * Bdeg * outerLineCap T i ≤ ρ' * (cert.chart.pool.S.card : ℝ)) :
    ∃ D : Finset (RPoint d × RPoint d), D ⊆ cert.chart.G ∧
      ((D.card : ℝ)) ≤ ρ' * (cert.chart.pool.S.card : ℝ) ^ 2 ∧
      ∀ pq ∈ cert.chart.G \ D, cert.good pq → ∀ γ ∈ Cf pq.1,
        γ.IsIrreducible → γ.dimension = 1 →
        (∃ h : TrackD.toC pq.2 ≠ TrackD.toC pq.1,
          radialProjection (TrackD.toC pq.1) (TrackD.toC pq.2) h ∈ γ.points) →
        outerGammaInEqs i₀ cert.Eqs (TrackD.toC pq.1) γ := by
  classical
  have hbudget : 0 ≤ ρ' * (cert.chart.pool.S.card : ℝ) ^ 2 :=
    (Nat.cast_nonneg _).trans cert.hbad
  by_cases hB : 0 ≤ Bdeg
  · have hex (p : RPoint d) (γ : ProjectiveVariety d) :
        ∃ Z : Finset (ProjectivePoint d),
          (Z.card : ℝ) ≤ (γ.degree : ℝ) * Bdeg ∧
          ((γ.IsIrreducible ∧ γ.dimension = 1 ∧
            ¬ outerGammaInEqs i₀ cert.Eqs (TrackD.toC p) γ) →
          ∀ z ∈ γ.points,
            (∀ G ∈ cert.Eqs, MvPolynomial.eval z.rep
              (MOLiftAux.chartHomogenize (TrackD.pairFixLeft G (TrackD.toC p)) i₀) = 0) →
            z ∈ Z) := by
      by_cases ha : γ.IsIrreducible ∧ γ.dimension = 1 ∧
          ¬ outerGammaInEqs i₀ cert.Eqs (TrackD.toC p) γ
      · obtain ⟨Z, hcard, hcover⟩ := noncontained_curve_zero_finset i₀ cert.Eqs
          Bdeg cert.hEqdeg (TrackD.toC p) γ ha.1 ha.2.1 ha.2.2
        exact ⟨Z, hcard, fun _ => hcover⟩
      · refine ⟨∅, ?_, fun h => (ha h).elim⟩
        simpa using mul_nonneg (MOLiftAux.projective_degree_nonneg γ) hB
    choose bad hbadcard hbadcover using hex
    let dirs (p : RPoint d) := (Cf p).biUnion (bad p)
    let D := cert.chart.G.filter (fun pq => cert.good pq ∧
      ∃ h : TrackD.toC pq.2 ≠ TrackD.toC pq.1,
        radialProjection (TrackD.toC pq.1) (TrackD.toC pq.2) h ∈ dirs pq.1)
    let row (p : RPoint d) := (D.filter (fun pq => pq.1 = p)).image Prod.snd
    have hDsub : D ⊆ cert.chart.G := Finset.filter_subset _ _
    have hrowmem (p q : RPoint d) : q ∈ row p ↔ (p, q) ∈ D := by
      constructor
      · intro hq
        obtain ⟨⟨a, b⟩, hab, hb⟩ := Finset.mem_image.mp hq
        obtain ⟨habD, ha⟩ := Finset.mem_filter.mp hab
        dsimp at ha hb
        subst a
        subst b
        exact habD
      · intro hpq
        exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr ⟨hpq, rfl⟩, rfl⟩
    have hrowcard (p : RPoint d) : (D.filter (fun pq => pq.1 = p)).card = (row p).card := by
      symm
      apply Finset.card_image_iff.mpr
      intro a ha b hb hab
      apply Prod.ext
      · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      · exact hab
    have hcap : 0 ≤ outerLineCap T i := by
      unfold outerLineCap
      exact Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
    have hSsub : cert.chart.pool.S ⊆ regime.P i := by
      intro q hq
      have hpool := cert.chart.pool.hSsub hq
      obtain ⟨X, hX, hqX⟩ := Finset.mem_biUnion.mp hpool
      exact ((T.certificate i).good.pieces_good X
        ((T.certificate i).sources_subset hX)).1.subset hqX
    have hrowbound : ∀ p ∈ cert.chart.pool.S,
        ((row p).card : ℝ) ≤ outerLineCap T i * (E * Bdeg) := by
      intro p hp
      apply MOLiftAux.discard_row_bound_of_gamma_bounds (regime.P i) (row p) p
        (Cf p) E Bdeg (outerLineCap T i) hcap hB (hE p hp) (bad p)
        (fun γ _ => hbadcard p γ)
      · intro q hq
        exact hSsub (cert.chart.hGmem (p, q) (hDsub ((hrowmem p q).1 hq))).2
      · intro q hq
        have hG := hDsub ((hrowmem p q).1 hq)
        have hsel := (Finset.mem_filter.mp (cert.chart.hGsub hG)).2
        exact hsel.2.2.2
      · intro q hq
        have hD := (hrowmem p q).1 hq
        exact (Finset.mem_filter.mp hD).2.2
    have hcardD : D.card = ∑ p ∈ cert.chart.pool.S, (row p).card := by
      rw [MOLiftAux.discard_pair_card_eq_fiber_sum cert.chart.pool.S D
        (fun pq hpq => (cert.chart.hGmem pq (hDsub hpq)).1)]
      exact Finset.sum_congr rfl (fun p _ => hrowcard p)
    refine ⟨D, hDsub, ?_, ?_⟩
    · rw [hcardD]
      exact MOLiftAux.discard_global_bound_of_row_sums cert.chart.pool.S
        (fun p => (row p).card) (outerLineCap T i) E Bdeg ρ' hsmall hrowbound
    · intro pq hpq hgood γ hγmem hγ hdim hdir
      by_contra hnot
      obtain ⟨hneq, hzγ⟩ := hdir
      let z := radialProjection (TrackD.toC pq.1) (TrackD.toC pq.2) hneq
      have hzbad : z ∈ bad pq.1 γ := by
        apply hbadcover pq.1 γ ⟨hγ, hdim, hnot⟩ z hzγ
        intro G hG
        apply MOLiftAux.homogenized_zero_of_rep_eq_of_vector_zero
          (TrackD.pairFixLeft G (TrackD.toC pq.1)) i₀
          (TrackD.toC pq.2 - TrackD.toC pq.1) (sub_ne_zero.mpr hneq) z rfl
        exact good_pair_homogenized_vanishing_at_displacement T M k i j i₀ ρ ε ρ'
          Bdeg cert pq (Finset.mem_sdiff.mp hpq).1 hgood G hG
      have hzdirs : z ∈ dirs pq.1 := Finset.mem_biUnion.mpr ⟨γ, hγmem, hzbad⟩
      have hpqD : pq ∈ D := Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hpq).1, hgood, hneq, hzdirs⟩
      exact (Finset.mem_sdiff.mp hpq).2 hpqD
  · refine ⟨∅, Finset.empty_subset _, by simpa using hbudget, ?_⟩
    intro pq hpq hgood γ hγmem hγ hdim hdir
    intro G hG z hz hw
    have hnonneg : (0 : ℝ) ≤ (G.totalDegree : ℝ) := Nat.cast_nonneg _
    exact (hB (hnonneg.trans (cert.hEqdeg G hG))).elim
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.OuterLiftSpec
noncomputable section
namespace DistinctDistances.SparseCones
open MvPolynomial
open scoped Classical
noncomputable section
variable {d : ℕ}
def outerSpecEq (p : Point d) (G : TrackD.PairPoly d) : Poly d :=
  aeval (Sum.elim (fun a => C (p a)) X) G
theorem outerSpecEq_eval (p w : Point d) (G : TrackD.PairPoly d) :
    eval w (outerSpecEq p G) = eval (TrackD.pairPt p w) G := by
  unfold outerSpecEq
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul]
    cases i <;> simp [TrackD.pairPt]
theorem outer_spec_vanish (i₀ : Fin d) (p : Point d) (X Y : AffineVariety d)
    (hpX : p ∈ X.points) (Eqs : Finset (TrackD.PairPoly d))
    (hvanish : ∀ G ∈ Eqs,
      commonPairEquation G ∈ (commonProductImage i₀ X Y).ideal) :
    ∀ y ∈ Y.points, (y - p) i₀ ≠ 0 → ∀ e ∈ Eqs.image (outerSpecEq p),
      eval (((y - p) i₀)⁻¹ • (y - p)) e = 0 := by
  intro y hy hi e he
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp he
  have hmem : commonPairEquation G ∈ (commonProductImage i₀ X Y).ideal :=
    hvanish G hG
  have hlabel : MvPolynomial.eval (TrackD.labelPt i₀ p y) G = 0 := by
    have h := (common_product_image_equation_iff i₀ X Y G).mp hmem p hpX y hy hi
    exact h
  have hpt : TrackD.labelPt i₀ p y = TrackD.pairPt p (((y - p) i₀)⁻¹ • (y - p)) := rfl
  rw [outerSpecEq_eval]
  rw [← hpt]
  exact hlabel
theorem rename_symm_commonPair (G : TrackD.PairPoly d) :
    MvPolynomial.rename finSumFinEquiv.symm (commonPairEquation G) = G := by
  simp [commonPairEquation]
theorem labelDeriv_apply (lam : Point d →ₗ[ℂ] ℂ) (x y : Point d)
    (a v : Point d) :
    TrackD.labelDeriv lam x y (a, v) =
      (a, TrackD.dirChartDeriv lam (y - x) (v - a)) := by
  simp [TrackD.labelDeriv]
theorem differential_outerSpecEq (p w : Point d) (G : TrackD.PairPoly d)
    (b : Point d) :
    differential (outerSpecEq p G) w b =
      differential (commonPairEquation G) (TrackD.productPoint p w)
        (outerPairLinear (0, b)) := by
  have hOuter : outerPairLinear (0, b) = TrackD.productPoint 0 b := by
    rw [outerPairLinear_eq_productLinearEquiv]
    rfl
  have hRename : MvPolynomial.rename finSumFinEquiv.symm (commonPairEquation G) = G :=
    rename_symm_commonPair G
  have hFix : TrackD.pairFixLeft G p = outerSpecEq p G := rfl
  have hprod := TrackD.differential_product (commonPairEquation G) p w 0 b
  rw [← hOuter] at hprod
  rw [hRename] at hprod
  rw [hFix] at hprod
  have hzero' : differential (TrackD.pairFixRight G w) p (0 : Point d) = 0 :=
    map_zero _
  rw [hzero', zero_add] at hprod
  exact hprod.symm
theorem outerLabelPt_eq (i₀ : Fin d) (p q : Point d) :
    (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk)) =
      TrackD.productPoint p (((q - p) i₀)⁻¹ • (q - p)) := by
  funext kk
  rfl
theorem outer_spec_tangent (i₀ : Fin d) (p q : Point d) (X Y : AffineVariety d)
    (k : ℕ) (Eqs : Finset (TrackD.PairPoly d))
    (tdata : OuterTangentData i₀ p q X Y k (outerLabelTangent Eqs i₀ p q)) :
    (∀ v ∈ Y.tangentSpace q,
      TrackD.dirChartDeriv (LinearMap.proj i₀) (q - p) v = 0 → v = 0) ∧
    Module.finrank ℂ (TrackD.jacKer (Eqs.image (outerSpecEq p))
      (((q - p) i₀)⁻¹ • (q - p))) ≤ k := by
  classical
  have hlam : ((LinearMap.proj i₀ : Point d →ₗ[ℂ] ℂ) (q - p)) ≠ 0 := by
    simpa [LinearMap.proj_apply] using tdata.hchart
  have hinj := TrackD.labelDeriv_injective_on_product
    (LinearMap.proj i₀ : Point d →ₗ[ℂ] ℂ) p q
    hlam tdata.TX tdata.TY tdata.htgt
  have hpart1 : ∀ v ∈ Y.tangentSpace q,
      TrackD.dirChartDeriv (LinearMap.proj i₀) (q - p) v = 0 → v = 0 := by
    intro v hv hDv
    have hvTY : v ∈ tdata.TY := by rw [tdata.hTY]; exact hv
    have hmem1 : ((0 : Point d), v) ∈ tdata.TX.prod tdata.TY :=
      ⟨Submodule.zero_mem _, hvTY⟩
    have hmem2 : ((0 : Point d), (0 : Point d)) ∈ tdata.TX.prod tdata.TY :=
      ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    have hL1 : TrackD.labelDeriv (LinearMap.proj i₀ : Point d →ₗ[ℂ] ℂ) p q (0, v) = 0 := by
      rw [labelDeriv_apply]
      simp [hDv]
    have hL2 : TrackD.labelDeriv (LinearMap.proj i₀ : Point d →ₗ[ℂ] ℂ) p q (0, 0) = 0 := by
      rw [labelDeriv_apply]
      simp
    have hf1 : ((TrackD.labelDeriv (LinearMap.proj i₀ : Point d →ₗ[ℂ] ℂ) p q).domRestrict
        (tdata.TX.prod tdata.TY)) ⟨(0, v), hmem1⟩ = 0 := by
      simpa using hL1
    have hf2 : ((TrackD.labelDeriv (LinearMap.proj i₀ : Point d →ₗ[ℂ] ℂ) p q).domRestrict
        (tdata.TX.prod tdata.TY)) ⟨(0, 0), hmem2⟩ = 0 := by
      simpa using hL2
    have heq := hinj (hf1.trans hf2.symm)
    have hval : ((0 : Point d), v) = ((0 : Point d), (0 : Point d)) :=
      congrArg Subtype.val heq
    exact (Prod.mk.injEq ..).mp hval |>.2
  refine ⟨hpart1, ?_⟩
  set w₀ : Point d := (((q - p) i₀)⁻¹ • (q - p)) with hw₀def
  set lam : Point d →ₗ[ℂ] ℂ := (LinearMap.proj i₀ : Point d →ₗ[ℂ] ℂ) with hlamdef
  set D : Point d →ₗ[ℂ] Point d := TrackD.dirChartDeriv lam (q - p) with hDdef
  set y₀ : Point (d + d) :=
    (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk)) with hy₀def
  have hy₀eq : y₀ = TrackD.productPoint p w₀ := outerLabelPt_eq i₀ p q
  have hWeq : ((tdata.TX.prod tdata.TY).map
      (TrackD.labelDeriv lam p q)) = outerLabelTangent Eqs i₀ p q := by
    apply Submodule.eq_of_le_of_finrank_eq tdata.hW
    rw [tdata.hrank, tdata.hdimW]
  have hKle : TrackD.jacKer (Eqs.image (outerSpecEq p)) w₀ ≤
      tdata.TY.map D := by
    intro b hb
    have hbG : ∀ G ∈ Eqs, differential (outerSpecEq p G) w₀ b = 0 := by
      intro G hG
      have he : outerSpecEq p G ∈ Eqs.image (outerSpecEq p) :=
        Finset.mem_image_of_mem _ hG
      have h := hb
      simp only [TrackD.jacKer, Submodule.mem_iInf, LinearMap.mem_ker] at h
      exact h _ he
    have hTWmem : ((0 : Point d), b) ∈ outerLabelTangent Eqs i₀ p q := by
      unfold outerLabelTangent
      rw [Submodule.mem_comap]
      rw [outerLabelPt_eq]
      simp only [TrackD.jacKer, Submodule.mem_iInf, LinearMap.mem_ker]
      intro f hf
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hf
      have h0 := hbG G hG
      have hdiff := differential_outerSpecEq p w₀ G b
      rw [hdiff] at h0
      rw [hw₀def] at h0
      exact h0
    have hMapmem : ((0 : Point d), b) ∈
        ((tdata.TX.prod tdata.TY).map (TrackD.labelDeriv lam p q)) := by
      rw [hWeq]
      exact hTWmem
    obtain ⟨⟨a, v⟩, hmem, himg⟩ := Submodule.mem_map.mp hMapmem
    obtain ⟨haTX, hvTY⟩ := hmem
    have hlab : TrackD.labelDeriv lam p q (a, v) = ((0 : Point d), b) := himg
    rw [labelDeriv_apply] at hlab
    have ha0 : a = 0 := (Prod.mk.injEq ..).mp hlab |>.1
    have hDv : D (v - a) = b := (Prod.mk.injEq ..).mp hlab |>.2
    subst ha0
    simp at hDv
    exact Submodule.mem_map.mpr ⟨v, hvTY, hDv⟩
  calc Module.finrank ℂ (TrackD.jacKer (Eqs.image (outerSpecEq p)) w₀)
      ≤ Module.finrank ℂ (tdata.TY.map D) := Submodule.finrank_mono hKle
    _ ≤ Module.finrank ℂ tdata.TY := Submodule.finrank_map_le _ _
    _ = k := tdata.hdimY
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.OuterTestAux
noncomputable section
namespace DistinctDistances.SparseCones.OuterTestAux
noncomputable section
open scoped Classical BigOperators
variable {d : ℕ}
def testPolynomial (sys : @OuterTestSystem d) (i₀ : Fin d) (p : Point d) : Poly d :=
  (MvPolynomial.X i₀ - MvPolynomial.C (p i₀)) * sys.gph *
    (∏ G ∈ sys.srcTests, TrackD.pairFixLeft G p) *
    (∏ G ∈ sys.tgtTests, TrackD.pairFixLeft G p)
theorem testPolynomial_nonzero_iff (sys : @OuterTestSystem d) (i₀ : Fin d)
    (p q : Point d) :
    MvPolynomial.eval q (testPolynomial sys i₀ p) ≠ 0 ↔
      (q-p) i₀ ≠ 0 ∧ OuterTestsNonvanishing sys p q := by
  simp [testPolynomial, OuterTestsNonvanishing, TrackD.pairPt,
    mul_ne_zero_iff, Finset.prod_ne_zero_iff, and_assoc]
theorem radial_image_eq (p : Point d) (C : AffineVariety d) (γ : ProjectiveVariety d)
    (hC : C.IsIrreducible) (hγ : γ.IsIrreducible)
    (hγdim : γ.dimension = 1) (himage : (radialImage p C).dimension = 1)
    (hproj : (radialImage p C).points ⊆ γ.points)
    (hactual : ∃ x ∈ C.points, x ≠ p) : radialImage p C = γ := by
  have hW := radialImage_irreducible p C hC hactual
  have hWne : (radialImage p C).points.Nonempty := by
    obtain ⟨x, hx, hxne⟩ := hactual
    exact ⟨_, ProjectiveVariety.subset_closure _ ⟨x, hx, hxne, rfl⟩⟩
  have hγne := ProjectiveFamily.irreducible_points_nonempty γ hγ
  have hdim : (radialImage p C).affineCone.dimension = γ.affineCone.dimension := by
    rw [ProjectiveVariety.dimension_cone _ hWne,
      ProjectiveVariety.dimension_cone _ hγne, himage, hγdim]
  exact ProjectiveVariety.ext (DistinctDistances.MReqAux.projective_ideal_eq_of_cone_dim_eq
    γ (radialImage p C) hγ hW
    (MOLiftAux.projectiveSubvariety_of_points_subset _ _ hproj) hdim).symm
theorem common_fibers {ι : Type*} (I : Finset ι) (C : ι → AffineVariety d)
    (r : ι → ℕ) (p : Point d) (γ : ProjectiveVariety d)
    (hγ : γ.IsIrreducible) (hγdim : γ.dimension = 1)
    (hC : ∀ i ∈ I, (C i).IsIrreducible ∧ (C i).dimension = 1)
    (himage : ∀ i ∈ I, radialImage p (C i) = γ)
    (hgen : ∀ i ∈ I, GenericallyFiniteRadialDegree p (C i) (r i))
    (hinj : ∀ i ∈ I, ∀ j ∈ I, C i = C j → i = j)
    (f : Poly d) (hf : ∀ i ∈ I, f ∉ (C i).ideal) :
    ∃ z ∈ γ.points,
      (∀ i ∈ I, (radialFiber p (C i) z).Finite ∧
        (radialFiber p (C i) z).ncard = r i) ∧
      (∀ i ∈ I, ∀ x ∈ radialFiber p (C i) z, MvPolynomial.eval x f ≠ 0) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (radialFiber p (C i) z) (radialFiber p (C j) z)) := by
  letI : γ.ideal.IsPrime := hγ
  have hw (i : I) : ∃ (g : Poly d) (e : ℕ), g.IsHomogeneous e ∧ g ∉ γ.ideal ∧
      ∀ z ∈ γ.points, MvPolynomial.eval z.rep g ≠ 0 →
        ((radialFiber p (C i.val) z).Finite ∧
          (radialFiber p (C i.val) z).ncard = r i.val) ∧
        ∀ x ∈ radialFiber p (C i.val) z, MvPolynomial.eval x f ≠ 0 := by
    obtain ⟨_, g, e, hh, hn, hcount⟩ := hgen i.val i.property
    rw [himage i.val i.property] at hn hcount
    obtain ⟨H, D, hHhom, hHnot, havoid⟩ := TrackA.radial_fiber_avoids_proper_cut
      (C i.val) (hC i.val i.property).1 (hC i.val i.property).2 p
      (by rw [himage i.val i.property]; exact hγdim)
      (TrackA.radial_actual_of_generic (C i.val) p (hgen i.val i.property))
      f (hf i.val i.property)
    rw [himage i.val i.property] at hHnot
    refine ⟨g * H, e+D, hh.mul hHhom,
      fun h => (hγ.mem_or_mem h).elim hn hHnot, ?_⟩
    intro z hz hval
    have hparts : MvPolynomial.eval z.rep g ≠ 0 ∧ MvPolynomial.eval z.rep H ≠ 0 := by
      simpa only [map_mul, mul_ne_zero_iff] using hval
    exact ⟨hcount z hz hparts.1, havoid z hparts.2⟩
  choose g e hhom hnot hgood using hw
  let Pairs := {a : I × I // a.1 ≠ a.2}
  have hpw (a : Pairs) : ∃ (H : Poly d) (D : ℕ), H.IsHomogeneous D ∧ H ∉ γ.ideal ∧
      ∀ z : ProjectivePoint d, MvPolynomial.eval z.rep H ≠ 0 →
        Disjoint (radialFiber p (C a.val.1.val) z) (radialFiber p (C a.val.2.val) z) := by
    have hne : C a.val.1.val ≠ C a.val.2.val := by
      intro he
      exact a.property (Subtype.ext (hinj _ a.val.1.property _ a.val.2.property he))
    obtain ⟨H, D, hh, hn, hdisj⟩ := TrackA.radial_fibers_disjoint_open
      (C a.val.1.val) (C a.val.2.val)
      (hC _ a.val.1.property).1 (hC _ a.val.2.property).1 le_rfl
      (hC _ a.val.1.property).2 (hC _ a.val.2.property).2 hne p
      (by rw [himage _ a.val.1.property]; exact hγdim)
      (TrackA.radial_actual_of_generic _ p (hgen _ a.val.1.property))
    rw [himage _ a.val.1.property] at hn
    exact ⟨H, D, hh, hn, hdisj⟩
  choose H D hHhom hHnot hdisj using hpw
  let Q := (∏ i : I, g i) * ∏ a : Pairs, H a
  have hgnot : (∏ i : I, g i) ∉ γ.ideal := by
    intro h
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hnot i hi
  have hHPnot : (∏ a : Pairs, H a) ∉ γ.ideal := by
    intro h
    obtain ⟨a, _, ha⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hHnot a ha
  have hQnot : Q ∉ γ.ideal := fun h => (hγ.mem_or_mem h).elim hgnot hHPnot
  have hQhom : Q.IsHomogeneous ((∑ i : I, e i) + ∑ a : Pairs, D a) :=
    (MvPolynomial.IsHomogeneous.prod Finset.univ g e (fun i _ => hhom i)).mul
      (MvPolynomial.IsHomogeneous.prod Finset.univ H D (fun a _ => hHhom a))
  obtain ⟨z, hz, hzQ⟩ := TrackA.projective_homogeneous_nonzero_point γ Q hQhom hQnot
  have hparts : (∏ i : I, MvPolynomial.eval z.rep (g i)) ≠ 0 ∧
      (∏ a : Pairs, MvPolynomial.eval z.rep (H a)) ≠ 0 := by
    simpa only [Q, map_mul, map_prod, mul_ne_zero_iff] using hzQ
  have hi (i : I) := hgood i z hz
    ((Finset.prod_ne_zero_iff.mp hparts.1) i (Finset.mem_univ _))
  refine ⟨z, hz, fun i hiI => (hi ⟨i, hiI⟩).1,
    fun i hiI => (hi ⟨i, hiI⟩).2, ?_⟩
  intro i hiI j hjI hne
  let a : Pairs := ⟨(⟨i, hiI⟩, ⟨j, hjI⟩), fun h => hne (congrArg Subtype.val h)⟩
  exact hdisj a z ((Finset.prod_ne_zero_iff.mp hparts.2) a (Finset.mem_univ _))
theorem label_mem_image (i₀ : Fin d) (p q : Point d) (X Y : AffineVariety d)
    (hp : p ∈ X.points) (hq : q ∈ Y.points) (hchart : (q-p) i₀ ≠ 0) :
    (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk)) ∈
      (commonProductImage i₀ X Y).points := by
  have hpt : TrackD.rationalPoint (TrackD.secantChartNumerator i₀)
      (TrackD.secantChartDenominator i₀) (TrackD.productPoint p q) =
      (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk)) := by
    rw [TrackD.rational_secant_label i₀ p q hchart]
    rfl
  rw [← hpt]
  exact TrackD.rationalPoint_mem_image (TrackD.productVariety X Y)
    (TrackD.secantChartNumerator i₀) (TrackD.secantChartDenominator i₀)
    (TrackD.productPoint p q) (AffineVariety.subset_closure _ ⟨p, hp, q, hq, rfl⟩)
    (by rwa [TrackD.eval_secantChartDenominator])
end
end DistinctDistances.SparseCones.OuterTestAux
end

-- DistinctDistances.TrackE.OuterLift
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
structure OuterLiftData (i₀ : Fin d) (p q : Point d) (X Y : AffineVariety d)
    (γ : ProjectiveVariety d) where
  C : AffineVariety d
  r : ℕ
  hC : C.IsIrreducible ∧ C.dimension = 1 ∧ q ∈ C.points ∧ C.Subvariety Y
  hproj : (radialImage p C).points ⊆ γ.points
  hdeg : GenericallyFiniteRadialDegree p C r
theorem outer_lift_curve {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (k : ℕ) (i₀ : Fin d)
    (p q : Point d) (γ : ProjectiveVariety d)
    (hγ : γ.IsIrreducible) (hγdim : γ.dimension = 1)
    (hdir : ∃ h : q ≠ p, radialProjection p q h ∈ γ.points)
    (X Y : AffineVariety d)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hXd : X.dimension = k) (hYd : Y.dimension = k)
    (hpX : p ∈ X.points) (hqY : q ∈ Y.points)
    (Eqs : Finset (TrackD.PairPoly d))
    (tdata : OuterTangentData i₀ p q X Y k (outerLabelTangent Eqs i₀ p q))
    (hsys : Module.finrank ℂ (TrackD.jacKer (Eqs.image commonPairEquation)
      (fun kk => TrackD.labelPt i₀ p q (finSumFinEquiv.symm kk))) = 2 * k)
    (hvanish : ∀ G ∈ Eqs,
      commonPairEquation G ∈ (commonProductImage i₀ X Y).ideal)
    (hcontain : outerGammaInEqs i₀ Eqs p γ) :
    Nonempty (OuterLiftData i₀ p q X Y γ) := by
  obtain ⟨h2, h3⟩ := outer_spec_tangent i₀ p q X Y k Eqs tdata
  have h1 := outer_spec_vanish i₀ p X Y hpX Eqs hvanish
  have hT : Module.finrank ℂ (Y.tangentSpace q) = Y.dimension := by
    rw [← tdata.hTY, tdata.hdimY, hYd]
  have h4 : ∀ e ∈ Eqs.image (outerSpecEq p), ∀ z ∈ γ.points, z.rep i₀ ≠ 0 →
      MvPolynomial.eval ((z.rep i₀)⁻¹ • z.rep) e = 0 := by
    intro e he z hz hz0
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp he
    rw [outerSpecEq_eval]
    exact hcontain G hG z hz hz0
  obtain ⟨C, hCi, hCd, hqC, hCY, hproj, himage⟩ :=
    outer_curve_from_jets Y hY q hqY hT p i₀ tdata.hchart (Eqs.image (outerSpecEq p))
      h1 h2 (by rw [hYd]; exact h3) γ hγ hγdim hdir h4
  obtain ⟨r, hr⟩ := TrackA.radial_generic_degree_exists C hCi le_rfl hCd p himage
  exact ⟨⟨C, r, ⟨hCi, hCd, hqC, hCY⟩, hproj, hr⟩⟩
theorem outer_terminal_curve_resolution {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F)
    (k : ℕ) (hk1 : k = 1) (i₀ : Fin d)
    (i : ℕ) (p q : RPoint d) (γ : ProjectiveVariety d)
    (X Y : AffineVariety d)
    (lift : OuterLiftData i₀ (TrackD.toC p) (TrackD.toC q) X Y γ)
    (hCY : lift.C = Y)
    (hterm : T.terminal i q = some Y)
    (P : Finset (TrackD.Pt d)) (Cf : TrackD.Pt d → ProjectiveFamily.Family d)
    (ρ : ℝ)
    (hsel : TrackD.SelectedIncidence P Cf (T.terminal i) ρ p q)
    (hγfam : γ.points ⊆ TrackD.familyPoints (Cf p)) :
    False := by
  apply hsel.2.2.1 Y hterm
  intro z hz
  have h := lift.hproj
  rw [hCY] at h
  exact hγfam (h hz)
structure OuterLiftBundle (i₀ : Fin d) (p : Point d) (X : AffineVariety d)
    (γ : ProjectiveVariety d) where
  q : Point d
  Y : AffineVariety d
  lift : OuterLiftData i₀ p q X Y γ
theorem outer_projection_image_bounds (p : Point d) (C : AffineVariety d)
    (γ : ProjectiveVariety d)
    (hC : C.IsIrreducible ∧ C.dimension = 1)
    (hγ : γ.IsIrreducible ∧ γ.dimension = 1)
    (hproj : (radialImage p C).points ⊆ γ.points)
    (r : ℕ) (hdeg : GenericallyFiniteRadialDegree p C r) :
    (radialImage p C).dimension = 1 ∧ (radialImage p C).degree ≤ γ.degree := by
  exact MOLiftAux.outer_projection_image_bounds_aux p C γ hC hγ hproj r hdeg
theorem outer_lift_map_degree {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F)
    (k : ℕ) (hk2 : 2 ≤ k) (i₀ : Fin d)
    (p : Point d) (γ : ProjectiveVariety d)
    (hγ : γ.IsIrreducible) (hγdim : γ.dimension = 1)
    (X : AffineVariety d) (hpX : p ∈ X.points)
    (Eqs : Finset (TrackD.PairPoly d))
    (lifts : Finset (OuterLiftBundle i₀ p X γ))
    (hCinj : ∀ l₁ ∈ lifts, ∀ l₂ ∈ lifts, l₁.lift.C = l₂.lift.C → l₁ = l₂)
    (hchart : ∀ l ∈ lifts, (l.q - p) i₀ ≠ 0)
    (sys : @OuterTestSystem d)
    (hsysnz : ∀ l ∈ lifts, OuterTestsNonvanishing sys p l.q)
    (himpl : ∀ l ∈ lifts, ∀ q' : Point d, q' ∈ l.Y.points →
      (q' - p) i₀ ≠ 0 →
      (fun kk => TrackD.labelPt i₀ p q' (finSumFinEquiv.symm kk)) ∈
        (commonProductImage i₀ X l.Y).points →
      OuterTestsNonvanishing sys p q' →
      Nonempty (OuterTangentData i₀ p q' X l.Y k (outerLabelTangent Eqs i₀ p q'))) :
    ∑ l ∈ lifts, l.lift.r ≤ 1 := by
  classical
  by_cases hlifts : lifts.Nonempty
  · have himage (l : OuterLiftBundle i₀ p X γ) (hl : l ∈ lifts) :
        radialImage p l.lift.C = γ := by
      have hdim := (outer_projection_image_bounds p l.lift.C γ
        ⟨l.lift.hC.1, l.lift.hC.2.1⟩ ⟨hγ, hγdim⟩ l.lift.hproj
        l.lift.r l.lift.hdeg).1
      exact OuterTestAux.radial_image_eq p l.lift.C γ l.lift.hC.1 hγ hγdim hdim
        l.lift.hproj (TrackA.radial_actual_of_generic _ p l.lift.hdeg)
    let f := OuterTestAux.testPolynomial sys i₀ p
    have hf (l : OuterLiftBundle i₀ p X γ) (hl : l ∈ lifts) : f ∉ l.lift.C.ideal := by
      intro hmem
      exact (OuterTestAux.testPolynomial_nonzero_iff sys i₀ p l.q).2
        ⟨hchart l hl, hsysnz l hl⟩ (l.lift.hC.2.2.1 f hmem)
    obtain ⟨z, hz, hcount, hgood, hdisj⟩ := OuterTestAux.common_fibers lifts
      (fun l => l.lift.C) (fun l => l.lift.r) p γ hγ hγdim
      (fun l _ => ⟨l.lift.hC.1, l.lift.hC.2.1⟩) himage
      (fun l _ => l.lift.hdeg) hCinj f hf
    let roots (l : OuterLiftBundle i₀ p X γ) : Finset (Point d) :=
      if hl : l ∈ lifts then (hcount l hl).1.toFinset else ∅
    have hmem (l : OuterLiftBundle i₀ p X γ) (hl : l ∈ lifts) (q : Point d) :
        q ∈ roots l ↔ q ∈ radialFiber p l.lift.C z := by
      simp only [roots, dif_pos hl, Set.Finite.mem_toFinset]
    have hcard (l : OuterLiftBundle i₀ p X γ) (hl : l ∈ lifts) :
        (roots l).card = l.lift.r := by
      simp only [roots, dif_pos hl]
      rw [← Set.ncard_eq_toFinset_card _ (hcount l hl).1]
      exact (hcount l hl).2
    have hdisjoint : (lifts : Set (OuterLiftBundle i₀ p X γ)).PairwiseDisjoint roots := by
      intro l hl l' hl' hne
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      exact Set.disjoint_left.mp (hdisj l hl l' hl' hne)
        ((hmem l hl q).1 hq) ((hmem l' hl' q).1 hq')
    let Q := lifts.biUnion roots
    have hdir (q : Point d) (hq : q ∈ Q) :
        ∃ hqp : q ≠ p, radialProjection p q hqp = z := by
      obtain ⟨l, hl, hqroot⟩ := Finset.mem_biUnion.mp hq
      exact ((hmem l hl q).1 hqroot).2
    have hqchart (q : Point d) (hq : q ∈ Q) : (q-p) i₀ ≠ 0 := by
      obtain ⟨l, hl, hqroot⟩ := Finset.mem_biUnion.mp hq
      exact ((OuterTestAux.testPolynomial_nonzero_iff sys i₀ p q).1
        (hgood l hl q ((hmem l hl q).1 hqroot))).1
    have hline (q : Point d) (hq : q ∈ Q) (s : Point d) (hs : s ∈ Q) :
        ∃ c : ℂ, s-p = c • (q-p) := by
      obtain ⟨hqp, hqz⟩ := hdir q hq
      obtain ⟨hsp, hsz⟩ := hdir s hs
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (s-p) (q-p)
        (sub_ne_zero.mpr hsp) (sub_ne_zero.mpr hqp)).mp (hsz.trans hqz.symm)
      exact ⟨c, hc.symm⟩
    obtain ⟨l₀, hl₀⟩ := hlifts
    obtain ⟨q₀, hq₀root⟩ := Finset.card_pos.mp
      (show 0 < (roots l₀).card by rw [hcard l₀ hl₀]; exact l₀.lift.hdeg.1)
    have hq₀ : q₀ ∈ Q := Finset.mem_biUnion.mpr ⟨l₀, hl₀, hq₀root⟩
    have hlabel (q : Point d) (hq : q ∈ Q) :
        outerLabelTangent Eqs i₀ p q = outerLabelTangent Eqs i₀ p q₀ := by
      obtain ⟨c, hc⟩ := hline q₀ hq₀ q hq
      have hc0 : c ≠ 0 := by
        intro he
        exact (hdir q hq).choose (sub_eq_zero.mp (by simpa [he] using hc))
      have hnorm : ((q-p) i₀)⁻¹ • (q-p) = ((q₀-p) i₀)⁻¹ • (q₀-p) := by
        change TrackD.dirChart (LinearMap.proj i₀) (q-p) =
          TrackD.dirChart (LinearMap.proj i₀) (q₀-p)
        rw [hc, TrackD.dirChart_smul _ _ c hc0 (hqchart q₀ hq₀)]
      have hpt : TrackD.labelPt i₀ p q = TrackD.labelPt i₀ p q₀ :=
        congrArg (TrackD.pairPt p) hnorm
      simp only [outerLabelTangent, hpt]
    have hdata (q : Point d) (hq : q ∈ Q) : ∃ Y : AffineVariety d,
        Nonempty (OuterTangentData i₀ p q X Y k (outerLabelTangent Eqs i₀ p q₀)) := by
      obtain ⟨l, hl, hqroot⟩ := Finset.mem_biUnion.mp hq
      have hqfiber := (hmem l hl q).1 hqroot
      have hqY := (AffineVariety.subvariety_iff_points_subset _ _).mp
        l.lift.hC.2.2.2 hqfiber.1
      have htests := ((OuterTestAux.testPolynomial_nonzero_iff sys i₀ p q).1
        (hgood l hl q hqfiber)).2
      refine ⟨l.Y, ?_⟩
      rw [← hlabel q hq]
      exact himpl l hl q hqY (hqchart q hq)
        (OuterTestAux.label_mem_image i₀ p q X l.Y hpX hqY (hqchart q hq)) htests
    choose Y hdata using hdata
    let t (q : Point d) (hq : q ∈ Q) := Classical.choice (hdata q hq)
    let TY (q : Point d) : Submodule ℂ (Point d) :=
      if hq : q ∈ Q then (t q hq).TY else ⊥
    have hTY (q : Point d) (hq : q ∈ Q) : TY q = (t q hq).TY := by
      simp only [TY, dif_pos hq]
    apply lift_map_degree_sum_le_one lifts roots (fun l => l.lift.r) hdisjoint hcard
    apply outer_roots_card_le_one (LinearMap.proj i₀) p Q (X.tangentSpace p) TY
      (outerLabelTangent Eqs i₀ p q₀) hqchart hline
    · intro q hq
      rw [← (t q hq).hTX]
      exact (t q hq).hsrc
    · intro q hq
      rw [hTY q hq]
      exact (t q hq).htgt
    · intro q hq
      rw [hTY q hq, ← (t q hq).hTX, (t q hq).hdimX, (t q hq).hdimY]
    · intro q hq
      rw [hTY q hq, ← (t q hq).hTX]
      exact (t q hq).hW
    · intro q hq
      rw [hTY q hq, ← (t q hq).hTX, (t q hq).hdimX, (t q hq).hdimY]
      exact (t q hq).hrank
    · intro q hq
      rw [hTY q hq, ← (t q hq).hTX, (t q hq).hdimX, (t q hq).hdimY]
      exact (t q hq).hdimW
    · intro q hq
      rw [hTY q hq, ← (t q hq).hTX]
      exact (t q hq).hneq hk2
  · simp [Finset.not_nonempty_iff_eq_empty.mp hlifts]
end
end DistinctDistances.SparseCones
end
