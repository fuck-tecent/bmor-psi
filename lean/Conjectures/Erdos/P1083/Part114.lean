import Mathlib
import Conjectures.Erdos.P1083.Part112
import Conjectures.Erdos.P1083.Part113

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
def outerLabelPt (i₀ : Fin d) (pq : RPoint d × RPoint d) : Point (d + d) :=
  fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) (finSumFinEquiv.symm kk)
def outerEnvDeg (B s : ℕ → ℝ) (t₀ : ℝ) (i : ℕ) : ℕ :=
  ⌊TrackD.testDeg (B i) (s i) t₀⌋₊
structure OuterRegularityCert {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (M : CommonPoolProfile T) (k i j : ℕ) (i₀ : Fin d) (ρ ε ρ' Bdeg τ : ℝ) where
  chart : OuterChartCert T M k i j i₀ ρ ε ρ' τ
  Eqs : Finset (TrackD.PairPoly d)
  good : RPoint d × RPoint d → Prop
  hEqdeg : ∀ G ∈ Eqs, (G.totalDegree : ℝ) ≤ Bdeg
  hbad : ((chart.G.filter (fun pq => ¬ good pq)).card : ℝ) ≤
    ρ' * (chart.pool.S.card : ℝ) ^ 2
  hvanish : ∀ pq ∈ chart.G, good pq → ∀ G ∈ Eqs,
    commonPairEquation G ∈
      (commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2)).ideal
  hsmooth : ∀ pq ∈ chart.G, good pq →
    Module.finrank ℂ (TrackD.jacKer (Eqs.image commonPairEquation)
      (outerLabelPt i₀ pq)) = 2 * k
set_option maxHeartbeats 1000000 in
theorem outer_envelope_larger_components_sparse {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (houter : ∀ i, T.IsOuter i) (hs : ∀ i, M.s i = Real.log (regime.B i))
    (k j : ℕ) (hj : j < d) (hkj : k + j + 1 = d) (hk : 1 ≤ k ∧ k + 1 < d)
    (htop : ∀ a : Fin d, j < a.val → M.b a = 1)
    (i₀ : Fin d) (ρ ε ρ' : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    (hρ' : 0 < ρ') (τ t₀ : ℝ) (ht₀1 : t₀ < 1)
    (ht₀β : M.b ⟨j, hj⟩ < t₀)
    (ht₀b : 1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩ < t₀)
    (hεβ : 4 * ε < t₀ - M.b ⟨j, hj⟩)
    (hεb : 4 * ε < t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩))
    (W : CommonPhysicalSequence T M (j + 1) τ)
    (hchart : ∀ᶠ i in atTop,
      ∃ chart : OuterChartCert T M k i j i₀ ρ ε ρ' τ, chart.W = W) :
    ∀ᶠ i in atTop, ∃ (chart : OuterChartCert T M k i j i₀ ρ ε ρ' τ)
      (D : Finset (RPoint d × RPoint d)),
      chart.W = W ∧ D ⊆ chart.G ∧
      ((D.card : ℝ)) ≤ ρ' * (chart.pool.S.card : ℝ) ^ 2 ∧
      ∀ pq ∈ chart.G \ D,
        commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈
          Bridges.envelopeComponents (⋃ Z ∈ chart.U, Z.points)
            (outerEnvDeg regime.B M.s t₀ i) := by
  classical
  have hd3 := regime.dimension_ge_three
  have hβlow : -1 ≤ M.b ⟨j, hj⟩ := common_profile_time_lower M _
  have h10 : (0 : ℝ) < 1 + t₀ := by linarith
  have hdposR : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  set κ : ℝ := ε / (8 * (d : ℝ) + 8) with hκdef
  have hκpos : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨τ', hτ'mem, hτ'lt, hτ'off⟩ := outer_borrow_time M j hj κ hκpos
  have hρhpos : (0 : ℝ) < ρ' / (2 * (2 * (d : ℝ) + 1)) * (1 - ρ) ^ 2 := by positivity
  have hRankEv : ∀ᶠ i in atTop, ∀ (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)),
      Γ ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) →
      (∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) →
      ρ' / (2 * (2 * (d : ℝ) + 1)) * (1 - ρ) ^ 2 *
        ((TrackD.poolPts (T.sources i)).card : ℝ) *
        (TrackD.poolPts (T.targets i)).card ≤ Γ.card →
      commonRankTarget M i τ' * Real.exp (-ε * M.s i) ≤
        commonLabelRank i₀ Γ ⌊TrackD.testDeg (regime.B i) (M.s i) τ'⌋₊ := by
    by_cases hτ'neg : -1 < τ'
    ·
      have hτ'last : τ' < commonLastTime M := by
        have hlast1 : commonLastTime M = 1 := by
          unfold commonLastTime
          have hj1 : j < d - 1 := by omega
          have htop1 := htop ⟨d - 1, by omega⟩ (by omega)
          simpa using htop1
        rw [hlast1]
        linarith
      have hRank := common_label_rank_proved T M τ' hτ'neg hτ'last hτ'off ε hε
        (ρ' / (2 * (2 * (d : ℝ) + 1)) * (1 - ρ) ^ 2) hρhpos
      exact hRank
    ·
      push Not at hτ'neg
      have hb0 : M.b ⟨0, by omega⟩ ≠ τ' := hτ'off ⟨0, by omega⟩
      have hb0low : -1 ≤ M.b ⟨0, by omega⟩ := common_profile_time_lower M _
      have hτ'b0 : τ' < M.b ⟨0, by omega⟩ :=
        lt_of_le_of_ne (le_trans hτ'neg hb0low) hb0.symm
      have hRankInit := common_rank_initial T M τ' hτ'b0 ε hε
        (ρ' / (2 * (2 * (d : ℝ) + 1)) * (1 - ρ) ^ 2) hρhpos
      exact hRankInit
  have hTtend := testDeg_tendsto_atTop_of_logB hs t₀ h10
  have hPtend := poolPts_card_tendsto_atTop M hs
  have h1ρ : (0 : ℝ) < 1 - ρ := by linarith
  have hcountpos : (0 : ℝ) < 2 * (2 * (d : ℝ) + 1) / ρ' := by positivity
  have hPthresh : (0 : ℝ) < (2 * (2 * (d : ℝ) + 1) / ρ') / (1 - ρ) := by positivity
  obtain ⟨c0, hc0pos, hcomp⟩ := TrackD.envelope_hilbert_comparison (d + d)
  have hκle : 2 * (d : ℝ) * κ ≤ ε / 4 := by
    have hdenom : (0 : ℝ) < 8 * (d : ℝ) + 8 := by positivity
    have hnpos : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    rw [hκdef, ← mul_div_assoc, div_le_iff₀ hdenom]
    nlinarith [hε, hnpos, hdposR]
  have hcmin : 4 * ε < min (t₀ - M.b ⟨j, hj⟩) (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) :=
    lt_min hεβ hεb
  set δ : ℝ := min (t₀ - M.b ⟨j, hj⟩) (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) -
    (2 * ε + 2 * (d : ℝ) * κ + (2 * (k : ℝ) + 1) * κ) with hδdef
  have hδpos : 0 < δ := by
    have h1 : 2 * ε + 2 * (d : ℝ) * κ + (2 * (k : ℝ) + 1) * κ ≤
        2 * ε + ε / 4 + ε / 4 := by
      have hk_le : (k : ℝ) ≤ (d : ℝ) := by
        have : k ≤ d := by omega
        exact_mod_cast this
      have h1a : 2 * (d : ℝ) * κ ≤ ε / 4 := by linarith [hκle]
      have h1b : (2 * (k : ℝ) + 1) * κ ≤ ε / 4 := by
        have hdenom : (0 : ℝ) < 8 * (d : ℝ) + 8 := by positivity
        rw [hκdef, ← mul_div_assoc, div_le_iff₀ hdenom]
        have hk2 : 2 * (k : ℝ) + 1 ≤ 2 * (d : ℝ) + 1 := by linarith [hk_le]
        nlinarith [hε, hk2, hdposR, hκle]
      linarith [h1a, h1b]
    have h2 : 2 * ε + ε / 4 + ε / 4 < 4 * ε := by linarith [hε]
    linarith [hcmin, h1, h2]
  have hC0pos : (0 : ℝ) < (1 + ρ) * (2 : ℝ) ^ (6 * d) / c0 := by positivity
  set C0 : ℝ := (1 + ρ) * (2 : ℝ) ^ (6 * d) / c0 with hC0def
  set S0 : ℝ := (Real.log C0 + 1) / δ with hS0def
  filter_upwards [hchart, hTtend.eventually_ge_atTop 2,
    eventually_floor_ge_half hs t₀ h10,
    hPtend.eventually_ge_atTop ((2 * (2 * (d : ℝ) + 1) / ρ') / (1 - ρ)),
    hRankEv, regime.B_tendsto.eventually_ge_atTop 2,
    M.width_grows.eventually_ge_atTop S0] with
    i hi hTge hfl hPge hRank hBge hsge
  obtain ⟨chart, hchartW⟩ := hi
  set T0n : ℕ := outerEnvDeg regime.B M.s t₀ i with hT0ndef
  have hT0eq : T0n = ⌊TrackD.testDeg (regime.B i) (M.s i) t₀⌋₊ := rfl
  have hT01 : 1 ≤ T0n := hfl.2.2
  set Bad : Finset (RPoint d × RPoint d) :=
    chart.G.filter (fun pq => commonProductImage i₀ (chart.W.owner i pq.1)
      (chart.W.owner i pq.2) ∉ Bridges.envelopeComponents
        (⋃ Z ∈ chart.U, Z.points) T0n) with hBaddef
  have hBadsub : Bad ⊆ chart.G := Finset.filter_subset _ _
  have hBadrem : ∀ pq ∈ chart.G \ Bad,
      commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2) ∈
        Bridges.envelopeComponents (⋃ Z ∈ chart.U, Z.points) T0n := by
    intro pq hpq
    have hmem := Finset.mem_sdiff.mp hpq
    have hnotbad : pq ∉ Bad := hmem.2
    rw [hBaddef] at hnotbad
    have hG : pq ∈ chart.G := hmem.1
    by_contra hcon
    exact hnotbad (Finset.mem_filter.mpr ⟨hG, hcon⟩)
  have hBadcard : ((Bad.card : ℝ)) ≤ ρ' * (chart.pool.S.card : ℝ) ^ 2 := by
    have hUmem : ∀ pq ∈ chart.G, commonProductImage i₀ (chart.W.owner i pq.1)
        (chart.W.owner i pq.2) ∈ chart.U := fun pq hpq => chart.hUmem pq hpq
    have hUirr_dim : ∀ Z ∈ chart.U, Z.IsIrreducible ∧ Z.dimension = 2 * k := by
      intro Z hZ
      exact chart.hU Z hZ
    set Tup : Set (Point (d + d)) := ⋃ Z ∈ chart.U, Z.points with hTupdef
    set Venv : AffineVariety (d + d) := DistinctDistances.envelope Tup T0n with hVdef
    have hTsubV : Tup ⊆ Venv.points :=
      Bridges.subset_envelope Tup T0n
    have hWex : ∀ pq ∈ Bad, ∃ W : AffineVariety (d + d),
        W ∈ Bridges.envelopeComponents Tup T0n ∧
        (commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2)).Subvariety W ∧
        2 * k + 1 ≤ W.dimension ∧ W.dimension ≤ 2 * d ∧
        W.IsIrreducible := by
      intro pq hpq
      have hpqG : pq ∈ chart.G := hBadsub hpq
      have hZmemU : commonProductImage i₀ (chart.W.owner i pq.1)
          (chart.W.owner i pq.2) ∈ chart.U := hUmem pq hpqG
      obtain ⟨hZirr, hZdim⟩ := hUirr_dim _ hZmemU
      have hZpts_sub : (commonProductImage i₀ (chart.W.owner i pq.1)
          (chart.W.owner i pq.2)).points ⊆ Tup := by
        intro y hy
        rw [hTupdef]
        exact Set.mem_biUnion hZmemU hy
      have hZsubV : (commonProductImage i₀ (chart.W.owner i pq.1)
          (chart.W.owner i pq.2)).Subvariety Venv := by
        apply (AffineVariety.subvariety_iff_points_subset _ _).mpr
        exact hZpts_sub.trans hTsubV
      have hle : Venv.ideal ≤ (commonProductImage i₀ (chart.W.owner i pq.1)
          (chart.W.owner i pq.2)).ideal := hZsubV
      haveI : (commonProductImage i₀ (chart.W.owner i pq.1)
          (chart.W.owner i pq.2)).ideal.IsPrime := hZirr
      obtain ⟨Q, hQmin, hQle⟩ := Ideal.exists_minimalPrimes_le hle
      let C : Venv.Component := ⟨Q, hQmin⟩
      have hCmem : C.variety ∈ Bridges.envelopeComponents Tup T0n := by
        unfold Bridges.envelopeComponents
        exact Finset.mem_image_of_mem _ (Finset.mem_univ C)
      have hCsub : (commonProductImage i₀ (chart.W.owner i pq.1)
          (chart.W.owner i pq.2)).Subvariety C.variety := hQle
      have hCirr : C.variety.IsIrreducible := C.irreducible
      have hCdim_lo : 2 * k ≤ C.variety.dimension := by
        rw [← hZdim]
        exact TrackD.irreducible_dimension_mono _ _ hZirr hCirr hCsub
      have hCdim_hi : C.variety.dimension ≤ 2 * d := by
        have hle_amb := TrackA.pooling_dimension_le_ambient C.variety hCirr
        omega
      have hCdim_ne : C.variety.dimension ≠ 2 * k := by
        intro heq
        have hpos : 0 < C.variety.dimension := by omega
        have hZeq : (commonProductImage i₀ (chart.W.owner i pq.1)
            (chart.W.owner i pq.2)) = C.variety :=
          TrackD.irreducible_subvariety_eq_of_pos_dimension_eq _ _ hZirr hCirr
            hCsub hpos (by omega)
        have hZmemComp : commonProductImage i₀ (chart.W.owner i pq.1)
            (chart.W.owner i pq.2) ∈ Bridges.envelopeComponents Tup T0n := by
          rw [hZeq]
          exact hCmem
        have hpqBad : pq ∈ Bad := hpq
        rw [hBaddef] at hpqBad
        have hcon := (Finset.mem_filter.mp hpqBad).2
        exact hcon hZmemComp
      have hCdim_ge : 2 * k + 1 ≤ C.variety.dimension := by omega
      exact ⟨C.variety, hCmem, hCsub, hCdim_ge, hCdim_hi, hCirr⟩
    have hWall : ∀ pq : RPoint d × RPoint d, ∃ W : AffineVariety (d + d),
        pq ∈ Bad →
          (W ∈ Bridges.envelopeComponents Tup T0n ∧
          (commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2)).Subvariety W ∧
          2 * k + 1 ≤ W.dimension ∧ W.dimension ≤ 2 * d ∧
          W.IsIrreducible) := by
      intro pq
      by_cases h : pq ∈ Bad
      · obtain ⟨W, h1, h2, h3, h4, h5⟩ := hWex pq h
        exact ⟨W, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
      · exact ⟨AffineVariety.whole, fun h' => absurd h' h⟩
    choose V hV using hWall
    have hVmem : ∀ pq ∈ Bad, V pq ∈ Bridges.envelopeComponents Tup T0n :=
      fun pq hpq => (hV pq hpq).1
    have hVsub : ∀ pq ∈ Bad, (commonProductImage i₀ (chart.W.owner i pq.1)
        (chart.W.owner i pq.2)).Subvariety (V pq) :=
      fun pq hpq => (hV pq hpq).2.1
    have hVlo : ∀ pq ∈ Bad, 2 * k + 1 ≤ (V pq).dimension :=
      fun pq hpq => (hV pq hpq).2.2.1
    have hVhi : ∀ pq ∈ Bad, (V pq).dimension ≤ 2 * d :=
      fun pq hpq => (hV pq hpq).2.2.2.1
    have hVirr : ∀ pq ∈ Bad, (V pq).IsIrreducible :=
      fun pq hpq => (hV pq hpq).2.2.2.2
    have hIcc_ne : (Finset.Icc (2 * k + 1) (2 * d)).Nonempty :=
      Finset.nonempty_Icc.mpr (by omega)
    have hHs_mem : ∀ pq ∈ Bad, (V pq).dimension ∈ Finset.Icc (2 * k + 1) (2 * d) := by
      intro pq hpq
      exact Finset.mem_Icc.mpr ⟨hVlo pq hpq, hVhi pq hpq⟩
    have hsum_nat : Bad.card =
        ∑ h ∈ Finset.Icc (2 * k + 1) (2 * d),
          (Bad.filter (fun pq => (V pq).dimension = h)).card := by
      have hmap : Set.MapsTo (fun pq => (V pq).dimension) (Bad : Set (RPoint d × RPoint d))
          ((Finset.Icc (2 * k + 1) (2 * d) : Finset ℕ) : Set ℕ) := by
        intro pq hpq
        exact Finset.mem_coe.mpr (hHs_mem pq (Finset.mem_coe.mp hpq))
      have h := Finset.card_eq_sum_card_fiberwise (s := Bad)
        (t := Finset.Icc (2 * k + 1) (2 * d))
        (f := fun pq => (V pq).dimension) hmap
      simpa using h
    obtain ⟨h, hhHs, hmax⟩ := Finset.exists_max_image
      (Finset.Icc (2 * k + 1) (2 * d))
      (fun h => (Bad.filter (fun pq => (V pq).dimension = h)).card) hIcc_ne
    have hhIcc : 2 * k + 1 ≤ h ∧ h ≤ 2 * d := Finset.mem_Icc.mp hhHs
    set Badh : Finset (RPoint d × RPoint d) :=
      Bad.filter (fun pq => (V pq).dimension = h) with hBadhdef
    have hBadh_sub : Badh ⊆ Bad := Finset.filter_subset _ _
    have hBad_eq_sum : Bad.card =
        ∑ h' ∈ Finset.Icc (2 * k + 1) (2 * d),
          (Bad.filter (fun pq => (V pq).dimension = h')).card := hsum_nat
    have hIcc_card_le : (Finset.Icc (2 * k + 1) (2 * d)).card ≤ 2 * d + 1 := by
      rw [Nat.card_Icc]
      omega
    have hSpos : (0 : ℝ) < (chart.pool.S.card : ℝ) := by
      have hSc := chart.pool.hScard
      have h1ρ' : (0 : ℝ) < 1 - ρ := by linarith
      have hSge : (2 * (2 * (d : ℝ) + 1) / ρ') ≤ (chart.pool.S.card : ℝ) := by
        have hPge_le := hPge
        calc (2 * (2 * (d : ℝ) + 1) / ρ')
            = (1 - ρ) * (((2 * (2 * (d : ℝ) + 1) / ρ') / (1 - ρ))) := by
              field_simp
          _ ≤ (1 - ρ) * ((TrackD.poolPts (T.sources i)).card : ℝ) :=
              mul_le_mul_of_nonneg_left hPge_le h1ρ'.le
          _ ≤ (chart.pool.S.card : ℝ) := hSc
      have hthresh_pos : (0 : ℝ) < 2 * (2 * (d : ℝ) + 1) / ρ' := by positivity
      linarith
    by_contra hBadlarge
    push Not at hBadlarge
    have hsum_le : ∑ h' ∈ Finset.Icc (2 * k + 1) (2 * d),
          (Bad.filter (fun pq => (V pq).dimension = h')).card ≤
        (Finset.Icc (2 * k + 1) (2 * d)).card * Badh.card := by
      calc ∑ h' ∈ Finset.Icc (2 * k + 1) (2 * d),
              (Bad.filter (fun pq => (V pq).dimension = h')).card
          ≤ ∑ _h' ∈ Finset.Icc (2 * k + 1) (2 * d), Badh.card :=
            Finset.sum_le_sum (fun h' hh' => hmax h' hh')
        _ = (Finset.Icc (2 * k + 1) (2 * d)).card * Badh.card := by
            simp [Finset.sum_const]
    have hBad_le : (Bad.card : ℝ) ≤
        (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) * (Badh.card : ℝ) := by
      have hn : Bad.card ≤ (Finset.Icc (2 * k + 1) (2 * d)).card * Badh.card :=
        hBad_eq_sum ▸ hsum_le
      exact_mod_cast hn
    have hCpos : (0 : ℝ) < (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) := by
      have hne : (Finset.Icc (2 * k + 1) (2 * d)).card ≠ 0 := by
        rw [Finset.card_ne_zero]
        exact hIcc_ne
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hCnt_le : (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) ≤
        2 * (d : ℝ) + 1 := by
      exact_mod_cast hIcc_card_le
    have hSge2 : (2 * (2 * (d : ℝ) + 1) / ρ') ≤ (chart.pool.S.card : ℝ) := by
      have hSc := chart.pool.hScard
      have hPge_le := hPge
      calc (2 * (2 * (d : ℝ) + 1) / ρ')
          = (1 - ρ) * (((2 * (2 * (d : ℝ) + 1) / ρ') / (1 - ρ))) := by
            field_simp
        _ ≤ (1 - ρ) * ((TrackD.poolPts (T.sources i)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hPge_le h1ρ.le
        _ ≤ (chart.pool.S.card : ℝ) := hSc
    set Diag : Finset (RPoint d × RPoint d) :=
      Badh.filter (fun pq => pq.1 = pq.2) with hDiagdef
    have hDiag_img : Diag.image Prod.fst ⊆ chart.pool.S := by
      intro p hp
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hp
      have hmem : pq ∈ Badh := (Finset.mem_filter.mp hpq).1
      have hG : pq ∈ chart.G :=
        hBadsub (hBadh_sub hmem)
      exact (chart.hGmem pq hG).1
    have hDiag_inj : Set.InjOn Prod.fst (Diag : Set (RPoint d × RPoint d)) := by
      intro a ha b hb hab
      have ha2 : a.1 = a.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb2 : b.1 = b.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      have h11 : a.1 = b.1 := hab
      exact Prod.ext h11 (ha2.symm.trans (h11.trans hb2))
    have hDiag_le : (Diag.card : ℝ) ≤ (chart.pool.S.card : ℝ) := by
      have hc : Diag.card ≤ chart.pool.S.card := by
        calc Diag.card = (Diag.image Prod.fst).card :=
              (Finset.card_image_of_injOn hDiag_inj).symm
          _ ≤ chart.pool.S.card := Finset.card_le_card hDiag_img
      exact_mod_cast hc
    set Lam : Finset (RPoint d × RPoint d) :=
      Badh.filter (fun pq => pq.1 ≠ pq.2) with hLamdef
    have hLam_sub : Lam ⊆ Badh := Finset.filter_subset _ _
    have hLam_card : Lam.card + Diag.card = Badh.card := by
      have hdisj : Disjoint Lam Diag := by
        rw [Finset.disjoint_left]
        intro pq hLamMem
        intro hDiagMem
        obtain ⟨_, hne⟩ := Finset.mem_filter.mp hLamMem
        obtain ⟨_, heq⟩ := Finset.mem_filter.mp hDiagMem
        exact hne heq
      have hunion : Lam ∪ Diag = Badh := by
        rw [hLamdef, hDiagdef]
        ext pq
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hm, hne⟩ | ⟨hm, heq⟩) <;> exact hm
        · intro hm
          by_cases he : pq.1 = pq.2
          · exact Or.inr ⟨hm, he⟩
          · exact Or.inl ⟨hm, he⟩
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion] at h
      omega
    have hBadh_gt : ρ' / (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) *
        (chart.pool.S.card : ℝ) ^ 2 < (Badh.card : ℝ) := by
      have h1 : ρ' * (chart.pool.S.card : ℝ) ^ 2 <
          (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) * (Badh.card : ℝ) :=
        hBadlarge.trans_le hBad_le
      rw [div_mul_eq_mul_div, div_lt_iff₀ hCpos]
      linarith [h1]
    have hDiag_half : (Diag.card : ℝ) ≤
        ρ' / (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ)) *
          (chart.pool.S.card : ℝ) ^ 2 := by
      have hSnn : (0 : ℝ) ≤ (chart.pool.S.card : ℝ) := Nat.cast_nonneg _
      have hCnn : (0 : ℝ) ≤ (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      have h1 : (1 : ℝ) ≤ ρ' / (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ)) *
          (chart.pool.S.card : ℝ) := by
        have hSge_nn : (0 : ℝ) ≤ (chart.pool.S.card : ℝ) := hSnn
        have hC2pos : (0 : ℝ) < 2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) := by
          positivity
        have hCntR : (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) ≤
            2 * (d : ℝ) + 1 := hCnt_le
        have hSgeC : (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) / ρ') ≤
            (chart.pool.S.card : ℝ) := by
          calc (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) / ρ')
              ≤ (2 * (2 * (d : ℝ) + 1) / ρ') := by
                gcongr
            _ ≤ (chart.pool.S.card : ℝ) := hSge2
        rw [div_mul_eq_mul_div, le_div_iff₀ hC2pos]
        calc (1:ℝ) * (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ))
            = 2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) := one_mul _
          _ ≤ ρ' * (chart.pool.S.card : ℝ) := by
              rw [div_le_iff₀ (by positivity : (0:ℝ) < ρ')] at hSgeC
              linarith [hSgeC]
      calc (Diag.card : ℝ) ≤ (chart.pool.S.card : ℝ) := hDiag_le
        _ = (chart.pool.S.card : ℝ) * 1 := by ring
        _ ≤ (chart.pool.S.card : ℝ) *
            (ρ' / (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ)) *
              (chart.pool.S.card : ℝ)) := by
              gcongr
        _ = ρ' / (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ)) *
            (chart.pool.S.card : ℝ) ^ 2 := by ring
    have hLam_gt : ρ' / (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ)) *
        (chart.pool.S.card : ℝ) ^ 2 < (Lam.card : ℝ) := by
      have hcardR : ((Lam.card : ℝ)) + (Diag.card : ℝ) = (Badh.card : ℝ) := by
        exact_mod_cast hLam_card
      have hC2pos : (0 : ℝ) < 2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) := by
        positivity
      have hhalf : ρ' / (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) *
          (chart.pool.S.card : ℝ) ^ 2 =
          ρ' / (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ)) *
            (chart.pool.S.card : ℝ) ^ 2 +
          ρ' / (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ)) *
            (chart.pool.S.card : ℝ) ^ 2 := by
        ring
      linarith [hBadh_gt, hDiag_half, hcardR, hhalf]
    have houter_eq : T.sources i = T.targets i := (houter i).1
    have hPt_eq : ((TrackD.poolPts (T.targets i)).card : ℝ) =
        ((TrackD.poolPts (T.sources i)).card : ℝ) := by rw [houter_eq]
    have hSq_conv : (1 - ρ) ^ 2 *
        ((TrackD.poolPts (T.sources i)).card : ℝ) *
        ((TrackD.poolPts (T.targets i)).card : ℝ) ≤
        (chart.pool.S.card : ℝ) ^ 2 := by
      rw [hPt_eq]
      have e : (1 - ρ) ^ 2 *
          ((TrackD.poolPts (T.sources i)).card : ℝ) *
          ((TrackD.poolPts (T.sources i)).card : ℝ) =
          (((1 - ρ) * ((TrackD.poolPts (T.sources i)).card : ℝ)) ^ 2) := by
        ring
      rw [e]
      exact pow_le_pow_left₀
        (mul_nonneg h1ρ.le (Nat.cast_nonneg _)) chart.pool.hScard 2
    have hLam_dense : ρ' / (2 * (2 * (d : ℝ) + 1)) * (1 - ρ) ^ 2 *
        ((TrackD.poolPts (T.sources i)).card : ℝ) *
        ((TrackD.poolPts (T.targets i)).card : ℝ) ≤ (Lam.card : ℝ) := by
      have hCle : (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) ≤
          2 * (d : ℝ) + 1 := hCnt_le
      have hnn : (0 : ℝ) ≤ ρ' * (chart.pool.S.card : ℝ) ^ 2 :=
        mul_nonneg hρ'.le (sq_nonneg _)
      have hstep : ρ' / (2 * (2 * (d : ℝ) + 1)) * (chart.pool.S.card : ℝ) ^ 2 ≤
          ρ' / (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ)) *
            (chart.pool.S.card : ℝ) ^ 2 := by
        have h2Cle : 2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) ≤
            2 * (2 * (d : ℝ) + 1) := by
          have hCle' : (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) ≤
              2 * (d : ℝ) + 1 := hCnt_le
          linarith
        have hDpos : (0 : ℝ) < 2 * (2 * (d : ℝ) + 1) := by positivity
        have hC2pos' : (0 : ℝ) <
            2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ) :=
          mul_pos two_pos hCpos
        have hle : ρ' / (2 * (2 * (d : ℝ) + 1)) ≤
            ρ' / (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left hρ'.le hC2pos' h2Cle
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      have hmid : ρ' / (2 * (2 * (d : ℝ) + 1)) * ((1 - ρ) ^ 2 *
          ((TrackD.poolPts (T.sources i)).card : ℝ) *
          ((TrackD.poolPts (T.targets i)).card : ℝ)) ≤
          ρ' / (2 * (((Finset.Icc (2 * k + 1) (2 * d)).card : ℕ) : ℝ)) *
            (chart.pool.S.card : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_left hSq_conv
          (div_nonneg hρ'.le (le_of_lt (show (0:ℝ) < 2 * (2 * (d:ℝ) + 1) by
            linarith [hdposR])))).trans hstep
      have hfin : ρ' / (2 * (2 * (d : ℝ) + 1)) * ((1 - ρ) ^ 2 *
          ((TrackD.poolPts (T.sources i)).card : ℝ) *
          ((TrackD.poolPts (T.targets i)).card : ℝ)) < (Lam.card : ℝ) :=
        lt_of_le_of_lt hmid hLam_gt
      have hrearr : ρ' / (2 * (2 * (d : ℝ) + 1)) * (1 - ρ) ^ 2 *
          ((TrackD.poolPts (T.sources i)).card : ℝ) *
          ((TrackD.poolPts (T.targets i)).card : ℝ) =
          ρ' / (2 * (2 * (d : ℝ) + 1)) * ((1 - ρ) ^ 2 *
            ((TrackD.poolPts (T.sources i)).card : ℝ) *
            ((TrackD.poolPts (T.targets i)).card : ℝ)) := by ring
      rw [hrearr]
      exact le_of_lt hfin
    have hLam_prod : Lam ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) := by
      intro pq hpq
      have hmem : pq ∈ Badh := hLam_sub hpq
      have hG : pq ∈ chart.G := hBadsub (hBadh_sub hmem)
      have h12 := chart.hGmem pq hG
      have hS1 : pq.1 ∈ TrackD.poolPts (T.sources i) :=
        chart.pool.hSsub h12.1
      have hS2 : pq.2 ∈ TrackD.poolPts (T.targets i) := by
        rw [← houter_eq]
        exact chart.pool.hSsub h12.2
      exact Finset.mem_product.mpr ⟨hS1, hS2⟩
    have hLam_chart : ∀ pq ∈ Lam, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 := by
      intro pq hpq
      have hmem : pq ∈ Badh := by
        rw [hLamdef] at hpq
        exact (Finset.mem_filter.mp hpq).1
      have hG : pq ∈ chart.G := hBadsub (hBadh_sub hmem)
      exact chart.hchart pq hG
    have hRankLe : commonRankTarget M i τ' * Real.exp (-ε * M.s i) ≤
        commonLabelRank i₀ Lam ⌊TrackD.testDeg (regime.B i) (M.s i) τ'⌋₊ :=
      hRank i₀ Lam hLam_prod hLam_chart hLam_dense
    set B : ℝ := regime.B i with hBdef
    set s : ℝ := M.s i with hsdef
    have hBs : s = Real.log B := hs i
    have hBge2 : (2 : ℝ) ≤ B := hBge
    have hBpos : (0 : ℝ) < B := by linarith
    have hB1 : (1 : ℝ) < B := by linarith
    have hspos : (0 : ℝ) < s := by
      rw [hBs]
      exact Real.log_pos hB1
    have hBne : B ≠ 0 := ne_of_gt hBpos
    have hexpB : Real.exp s = B := by
      rw [hBs]
      exact Real.exp_log hBpos
    set T0 : ℝ := TrackD.testDeg B s t₀ with hT0def
    set T' : ℝ := TrackD.testDeg B s τ' with hT'def
    have hT0pos : (0 : ℝ) < T0 := TrackD.RankCore.testDeg_pos hBpos _ _
    have hT'pos : (0 : ℝ) < T' := TrackD.RankCore.testDeg_pos hBpos _ _
    have hT0ge2 : (2 : ℝ) ≤ T0 := hTge
    have hT0ge1 : (1 : ℝ) ≤ T0 := by linarith
    set L0 : ℕ := T0n with hL0def
    have hL0eq : L0 = ⌊T0⌋₊ := hT0eq
    have hL0ge : T0 / 2 ≤ (L0 : ℝ) := hfl.2.1
    have hL0pos1 : (1 : ℝ) ≤ (L0 : ℝ) := by
      have := hT01
      exact_mod_cast this
    set E' : ℕ := ⌊T'⌋₊ with hE'def
    have hE'le : (E' : ℝ) ≤ T' := Nat.floor_le hT'pos.le
    set e : ℝ := TrackD.eScale B s M.b (j + 1) with hedef
    have hepos : (0 : ℝ) < e := by
      unfold e TrackD.eScale
      apply Finset.prod_pos
      intro a _
      exact TrackD.RankCore.testDeg_pos hBpos _ _
    have henn : (0 : ℝ) ≤ e := hepos.le
    set D0 : ℝ := TrackD.cutScale B s M.b ⟨0, by omega⟩ with hD0def
    set D1 : ℝ := TrackD.cutScale B s M.b ⟨1, by omega⟩ with hD1def
    have hD0pos : (0 : ℝ) < D0 := TrackD.RankCore.testDeg_pos hBpos _ _
    have hD1pos : (0 : ℝ) < D1 := TrackD.RankCore.testDeg_pos hBpos _ _
    have hDpos : (0 : ℝ) < D0 * D1 := mul_pos hD0pos hD1pos
    have hDge1 : (1 : ℝ) ≤ D0 * D1 := by
      have hb0low : (-1 : ℝ) ≤ M.b ⟨0, by omega⟩ := common_profile_time_lower M _
      have hb1low : (-1 : ℝ) ≤ M.b ⟨1, by omega⟩ := common_profile_time_lower M _
      have hD0ge1 : (1 : ℝ) ≤ D0 := by
        unfold D0 TrackD.cutScale TrackD.testDeg
        have : (0 : ℝ) ≤ (M.b ⟨0, by omega⟩ + 1) * s := by
          have h1 : (0 : ℝ) ≤ M.b ⟨0, by omega⟩ + 1 := by linarith
          exact mul_nonneg h1 hspos.le
        calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp ((M.b ⟨0, by omega⟩ + 1) * s) := Real.exp_le_exp.mpr (by linarith)
          _ = B * Real.exp (M.b ⟨0, by omega⟩ * s) := by
              rw [show (M.b ⟨0, by omega⟩ + 1) * s = M.b ⟨0, by omega⟩ * s + s by ring,
                Real.exp_add, hexpB]
              ring
      have hD1ge1 : (1 : ℝ) ≤ D1 := by
        unfold D1 TrackD.cutScale TrackD.testDeg
        have : (0 : ℝ) ≤ (M.b ⟨1, by omega⟩ + 1) * s := by
          have h1 : (0 : ℝ) ≤ M.b ⟨1, by omega⟩ + 1 := by linarith
          exact mul_nonneg h1 hspos.le
        calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp ((M.b ⟨1, by omega⟩ + 1) * s) := Real.exp_le_exp.mpr (by linarith)
          _ = B * Real.exp (M.b ⟨1, by omega⟩ * s) := by
              rw [show (M.b ⟨1, by omega⟩ + 1) * s = M.b ⟨1, by omega⟩ * s + s by ring,
                Real.exp_add, hexpB]
              ring
      calc (1 : ℝ) = 1 * 1 := (mul_one _).symm
        _ ≤ D0 * D1 := mul_le_mul hD0ge1 hD1ge1 zero_le_one (le_trans zero_le_one hD0ge1)
    have hj_lt : j < d := hj
    have hkj' : k + j + 1 = d := hkj
    have hk1 : 1 ≤ k := hk.1
    have hk_eq : d - (j + 1) = k := by omega
    have hτ'1 : τ' < 1 := by
      have hβt0 : M.b ⟨j, hj⟩ < t₀ := ht₀β
      have h1 : τ' < M.b ⟨j, hj⟩ := hτ'lt
      linarith [ht₀1, hβt0, h1]
    have hT0T'ge1 : (1 : ℝ) ≤ T0 / T' := by
      rw [le_div_iff₀ hT'pos]
      have hle : τ' ≤ t₀ := by
        have h1 : τ' < M.b ⟨j, hj⟩ := hτ'lt
        have h2 : M.b ⟨j, hj⟩ < t₀ := ht₀β
        linarith
      have := TrackD.RankCore.testDeg_mono hBpos.le hspos.le hle (B := B) (s := s)
      simpa [hT0def, hT'def] using this
    have hT0T'pos : (0 : ℝ) < T0 / T' := lt_of_lt_of_le (by norm_num) hT0T'ge1
    set Gh : AffineFamily.Family (d + d) := Badh.image V with hGhdef
    have hGh_subB' : Gh ⊆ Bridges.envelopeComponents Tup T0n := by
      intro W hW
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hW
      have hpqBad : pq ∈ Bad := hBadh_sub hpq
      exact hVmem pq hpqBad
    have hGh_sub : Gh ⊆ TrackD.envelopeComponents Tup T0n := hGh_subB'
    have hGh_pure : AffineFamily.IsPure Gh h := by
      intro W hW
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hW
      have hpqBad : pq ∈ Bad := hBadh_sub hpq
      have hdim : (V pq).dimension = h := (Finset.mem_filter.mp hpq).2
      exact ⟨hVirr pq hpqBad, hdim⟩
    have hlabels_sub : commonLabelPoints i₀ Lam ⊆ (AffineFamily.locus Gh).points := by
      intro y hy
      obtain ⟨pq, hpq, rfl⟩ := hy
      have hpqcoe : pq ∈ (Badh : Set (RPoint d × RPoint d)) := by
        have : pq ∈ Lam := Finset.mem_coe.mp hpq
        exact hLam_sub this
      have hpqBadh : pq ∈ Badh := Finset.mem_coe.mp hpqcoe
      have hpqBad : pq ∈ Bad := hBadh_sub hpqBadh
      have hpqG : pq ∈ chart.G := hBadsub hpqBad
      have hlab : (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)
          (finSumFinEquiv.symm kk)) ∈
          (commonProductImage i₀ (chart.W.owner i pq.1) (chart.W.owner i pq.2)).points :=
        chart.hlabel pq hpqG
      have hsub : (commonProductImage i₀ (chart.W.owner i pq.1)
          (chart.W.owner i pq.2)).points ⊆ (V pq).points :=
        (AffineVariety.subvariety_iff_points_subset _ _).mp (hVsub pq hpqBad)
      have hyV : (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)
          (finSumFinEquiv.symm kk)) ∈ (V pq).points := hsub hlab
      have hVmemGh : V pq ∈ Gh := Finset.mem_image_of_mem V hpqBadh
      rw [AffineFamily.points_locus]
      exact Set.mem_iUnion₂.mpr ⟨V pq, hVmemGh, hyV⟩
    have hcomp_inst := hcomp Tup (commonLabelPoints i₀ Lam) T0n h hT01 Gh hGh_sub hGh_pure hlabels_sub
    obtain ⟨hlower, hupper⟩ := hcomp_inst
    have hbridge : commonLabelRank i₀ Lam E' = hilbertOfSet (commonLabelPoints i₀ Lam) E' :=
      outer_rank_eq_hilbertOfSet i₀ Lam E'
    have hτ'mem' : M.b ⟨j, hj⟩ - κ < τ' ∧ τ' < M.b ⟨j, hj⟩ := ⟨hτ'mem, hτ'lt⟩
    have hsigma_lo := outer_sigma_lower M j k hkj hj τ' κ hκpos hτ'mem' htop hτ'1 i hspos hBpos
    have htarg_eq : commonRankTarget M i τ' =
        (TrackD.sigma (regime.B i) (M.s i) M.b τ') ^ 2 *
        min 1 (T' / (D0 * D1)) := rfl
    have hD_eq : D0 * D1 = TrackD.cutScale (regime.B i) (M.s i) M.b ⟨0, by omega⟩ *
        TrackD.cutScale (regime.B i) (M.s i) M.b ⟨1, by omega⟩ := rfl
    have hchoose_pos : (0 : ℝ) < (((E' + h).choose h : ℕ) : ℝ) := by
      have : 0 < (E' + h).choose h := Nat.choose_pos (Nat.le_add_left _ _)
      exact_mod_cast this
    have hrank_up : ((commonLabelRank i₀ Lam E' : ℕ) : ℝ) ≤
        ((AffineFamily.degree Gh : ℚ) : ℝ) * (((E' + h).choose h : ℕ) : ℝ) := by
      have h1 := hupper E'
      rw [← hbridge] at h1
      exact h1
    have hdeg_lo : commonRankTarget M i τ' * Real.exp (-ε * s) /
        (((E' + h).choose h : ℕ) : ℝ) ≤ ((AffineFamily.degree Gh : ℚ) : ℝ) := by
      rw [div_le_iff₀ hchoose_pos]
      calc commonRankTarget M i τ' * Real.exp (-ε * s)
          ≤ ((commonLabelRank i₀ Lam E' : ℕ) : ℝ) := by
            have h2 : commonRankTarget M i τ' * Real.exp (-ε * M.s i) ≤
                ((commonLabelRank i₀ Lam E' : ℕ) : ℝ) := by
              have := hRankLe
              simpa [hsdef, hE'def] using this
            simpa [hsdef] using h2
        _ ≤ ((AffineFamily.degree Gh : ℚ) : ℝ) * (((E' + h).choose h : ℕ) : ℝ) := hrank_up
    have hUpure : AffineFamily.IsPure chart.U (2 * k) := by
      intro W hW
      exact chart.hU W hW
    have hTup_eq : Tup = (AffineFamily.locus chart.U).points := by
      rw [AffineFamily.points_locus]
    have hclosure_le : (AffineVariety.closure Tup).Subvariety (AffineFamily.locus chart.U) :=
      TrackD.closure_subvariety_of_subset _ (hTup_eq ▸ Set.Subset.rfl)
    have hHle_hilbertU : (hilbertOfSet Tup T0n : ℝ) ≤ ((AffineFamily.hilbert chart.U T0n : ℕ) : ℝ) := by
      have hmono := AffineVariety.hilbert_mono (AffineVariety.closure Tup)
        (AffineFamily.locus chart.U) hclosure_le T0n
      exact_mod_cast hmono
    have hhilbU_up : ((AffineFamily.hilbert chart.U T0n : ℕ) : ℝ) ≤
        ((AffineFamily.degree chart.U : ℚ) : ℝ) * (((T0n + 2 * k).choose (2 * k) : ℕ) : ℝ) := by
      have hupQ := TrackA.poly_hilbert_upper (n := d + d) chart.U (2 * k) hUpure T0n
      have hmove : ((((AffineFamily.hilbert chart.U T0n : ℕ) : ℚ)) : ℝ) ≤
          ((AffineFamily.degree chart.U * (((T0n + 2 * k).choose (2 * k) : ℕ) : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hupQ
      simpa [Rat.cast_natCast] using hmove
    have hdegU_le : ((AffineFamily.degree chart.U : ℚ) : ℝ) ≤
        (1 + ρ) * e ^ 2 * Real.exp (ε * s) := by
      have h1 := chart.hUdeg
      have he_eq2 : TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) = e := rfl
      simpa [he_eq2, hsdef, hBdef] using h1
    have henv_eq : (DistinctDistances.envelope Tup T0n).hilbert T0n = hilbertOfSet Tup T0n :=
      DistinctDistances.envelope_hilbert Tup T0n
    have hVenv_eq : Venv = DistinctDistances.envelope Tup T0n := rfl
    by_cases hT'ge1 : (1 : ℝ) ≤ T'
    ·
      have hE'ge1 : 1 ≤ E' := Nat.le_floor (by simpa [hE'def] using hT'ge1)
      have hE'leT' : (E' : ℝ) ≤ T' := hE'le
      have hchoose1_le : (((E' + h).choose h : ℕ) : ℝ) ≤ (2 * T') ^ h := by
        have h1 := common_choose_le_pow E' h
        have hE1le : ((E' + 1 : ℕ) : ℝ) ≤ 2 * T' := by
          have hE1 : ((E' + 1 : ℕ) : ℝ) = (E' : ℝ) + 1 := by push_cast; ring
          rw [hE1]
          linarith [hE'leT', hT'ge1]
        calc (((E' + h).choose h : ℕ) : ℝ) ≤ ((E' + 1 : ℕ) : ℝ) ^ h := h1
          _ ≤ (2 * T') ^ h := pow_le_pow_left₀ (by positivity) hE1le _
      have hchoose2_le : (((T0n + 2 * k).choose (2 * k) : ℕ) : ℝ) ≤ (2 * T0) ^ (2 * k) := by
        have h1 := common_choose_le_pow T0n (2 * k)
        have hT1le : ((T0n + 1 : ℕ) : ℝ) ≤ 2 * T0 := by
          have hT0n_le : (T0n : ℝ) ≤ T0 := Nat.floor_le hT0pos.le
          have h1le : (1 : ℝ) ≤ T0 := hT0ge1
          have hcast : ((T0n + 1 : ℕ) : ℝ) = (T0n : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
        calc (((T0n + 2 * k).choose (2 * k) : ℕ) : ℝ) ≤ ((T0n + 1 : ℕ) : ℝ) ^ (2 * k) := h1
          _ ≤ (2 * T0) ^ (2 * k) := pow_le_pow_left₀ (by positivity) hT1le _
      have hL0pow : (T0 / 2) ^ h ≤ (L0 : ℝ) ^ h :=
        pow_le_pow_left₀ (by positivity) hL0ge _
      have htarget_lo : e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
          min 1 (T' / (D0 * D1)) ≤ commonRankTarget M i τ' := by
        rw [htarg_eq]
        have hsig2 : (e * T' ^ k * Real.exp (-(d : ℝ) * κ * s)) ^ 2 ≤
            (TrackD.sigma (regime.B i) (M.s i) M.b τ') ^ 2 := by
          apply pow_le_pow_left₀ (by positivity) hsigma_lo 2
        calc e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) * min 1 (T' / (D0 * D1))
            = (e * T' ^ k * Real.exp (-(d : ℝ) * κ * s)) ^ 2 * min 1 (T' / (D0 * D1)) := by
              have hT : T' ^ (2 * k) = (T' ^ k) ^ 2 := by
                rw [mul_comm 2 k, pow_mul]
              have hE : Real.exp (-2 * (d : ℝ) * κ * s) =
                  (Real.exp (-(d : ℝ) * κ * s)) ^ 2 := by
                rw [pow_two, ← Real.exp_add]
                congr 1
                ring
              rw [hT, hE, mul_pow, mul_pow]
          _ ≤ _ := mul_le_mul_of_nonneg_right hsig2 (le_min zero_le_one (le_of_lt (div_pos hT'pos hDpos)))
      have hmain : c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) ≤
          (1 + ρ) * (2 : ℝ) ^ (2 * h + 2 * k) * Real.exp ((2 * ε + 2 * (d : ℝ) * κ) * s) := by
        have h2k_le_h : 2 * k ≤ h := by omega
        have he2pos' : (0 : ℝ) < e ^ 2 := sq_pos_of_pos hepos
        have hC1pos' : (0 : ℝ) < (((E' + h).choose h : ℕ) : ℝ) := hchoose_pos
        have hT'ne : T' ≠ 0 := ne_of_gt hT'pos
        have hc0nn : (0 : ℝ) ≤ c0 := hc0pos.le
        have hHup : (hilbertOfSet Tup T0n : ℝ) ≤
            (1 + ρ) * e ^ 2 * Real.exp (ε * s) * (2 * T0) ^ (2 * k) := by
          calc (hilbertOfSet Tup T0n : ℝ)
              ≤ ((AffineFamily.hilbert chart.U T0n : ℕ) : ℝ) := hHle_hilbertU
            _ ≤ ((AffineFamily.degree chart.U : ℚ) : ℝ) *
                (((T0n + 2 * k).choose (2 * k) : ℕ) : ℝ) := hhilbU_up
            _ ≤ ((1 + ρ) * e ^ 2 * Real.exp (ε * s)) * (2 * T0) ^ (2 * k) := by
                apply mul_le_mul hdegU_le hchoose2_le (Nat.cast_nonneg _) (by positivity)
        have hdegGh_nn : (0 : ℝ) ≤ ((AffineFamily.degree Gh : ℚ) : ℝ) := by
          have h1 : (0 : ℚ) ≤ AffineFamily.degree Gh := by
            unfold AffineFamily.degree
            apply Finset.sum_nonneg
            intro V hV
            obtain ⟨hirr, _⟩ := hGh_pure V hV
            have hprime : V.ideal.IsPrime := hirr
            have hle : (1 : ℚ) ≤ V.degree :=
              V.one_le_degree (Ideal.IsPrime.ne_top hprime)
            linarith
          exact_mod_cast h1
        have hL0nn : (0 : ℝ) ≤ (L0 : ℝ) ^ h := pow_nonneg (Nat.cast_nonneg _) _
        have hexp_eps_nn : (0 : ℝ) ≤ Real.exp (-ε * s) := Real.exp_nonneg _
        have hHlow : c0 * ((AffineFamily.degree Gh : ℚ) : ℝ) * (L0 : ℝ) ^ h ≤
            (hilbertOfSet Tup T0n : ℝ) := by
          have h2 := hlower
          simpa [hL0def] using h2
        have hstep_deg : c0 * (commonRankTarget M i τ' * Real.exp (-ε * s) /
            (((E' + h).choose h : ℕ) : ℝ)) * (L0 : ℝ) ^ h ≤
            (hilbertOfSet Tup T0n : ℝ) := by
          calc c0 * (commonRankTarget M i τ' * Real.exp (-ε * s) /
                (((E' + h).choose h : ℕ) : ℝ)) * (L0 : ℝ) ^ h
              ≤ c0 * ((AffineFamily.degree Gh : ℚ) : ℝ) * (L0 : ℝ) ^ h := by
                apply mul_le_mul_of_nonneg_right _ hL0nn
                exact mul_le_mul_of_nonneg_left hdeg_lo hc0nn
            _ ≤ _ := hHlow
        have hstep_tgt : c0 * ((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
            min 1 (T' / (D0 * D1))) * Real.exp (-ε * s) /
            (((E' + h).choose h : ℕ) : ℝ)) * (L0 : ℝ) ^ h ≤
            (hilbertOfSet Tup T0n : ℝ) := by
          have hle : (e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
              min 1 (T' / (D0 * D1))) * Real.exp (-ε * s) /
              (((E' + h).choose h : ℕ) : ℝ) ≤
              commonRankTarget M i τ' * Real.exp (-ε * s) /
              (((E' + h).choose h : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right htarget_lo hexp_eps_nn) hC1pos'.le
          calc c0 * (((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
                min 1 (T' / (D0 * D1))) * Real.exp (-ε * s) /
                (((E' + h).choose h : ℕ) : ℝ))) * (L0 : ℝ) ^ h
              ≤ c0 * (commonRankTarget M i τ' * Real.exp (-ε * s) /
                (((E' + h).choose h : ℕ) : ℝ)) * (L0 : ℝ) ^ h := by
                apply mul_le_mul_of_nonneg_right _ hL0nn
                exact mul_le_mul_of_nonneg_left hle hc0nn
            _ ≤ _ := hstep_deg
        have hfrac_ge : (T0 / 2) ^ h / (2 * T') ^ h ≤
            (L0 : ℝ) ^ h / (((E' + h).choose h : ℕ) : ℝ) :=
          div_le_div₀ hL0nn hL0pow hC1pos' hchoose1_le
        have hnum_nn : (0 : ℝ) ≤ (e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
            min 1 (T' / (D0 * D1))) * Real.exp (-ε * s) := by positivity
        have hstep_frac : c0 * ((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
            min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) * ((T0 / 2) ^ h / (2 * T') ^ h) ≤
            (hilbertOfSet Tup T0n : ℝ) := by
          calc c0 * ((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
              min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) * ((T0 / 2) ^ h / (2 * T') ^ h)
              ≤ c0 * ((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
              min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) *
              ((L0 : ℝ) ^ h / (((E' + h).choose h : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hfrac_ge (mul_nonneg hc0nn hnum_nn)
            _ = c0 * (((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
              min 1 (T' / (D0 * D1))) * Real.exp (-ε * s) /
              (((E' + h).choose h : ℕ) : ℝ))) * (L0 : ℝ) ^ h := by ring
            _ ≤ _ := hstep_tgt
        have hpow_div : (T0 / 2) ^ h / (2 * T') ^ h = (T0 / T') ^ h / (4 : ℝ) ^ h := by
          have h4 : (4 : ℝ) ^ h = (2 : ℝ) ^ h * (2 : ℝ) ^ h := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
          have hden : (2 : ℝ) ^ h * (2 ^ h * T' ^ h) = T' ^ h * (2 ^ h * 2 ^ h) := by ring
          rw [div_pow, div_pow, mul_pow, h4, div_div, div_div, hden]
        have hsplit : (T0 / T') ^ h = (T0 / T') ^ (2 * k) * (T0 / T') ^ (h - 2 * k) := by
          conv_lhs => rw [← Nat.add_sub_cancel' h2k_le_h]
          rw [pow_add]
        have hbase : T' ^ (2 * k) * (T0 / T') ^ (2 * k) = T0 ^ (2 * k) := by
          rw [← mul_pow]
          have hcancel : T' * (T0 / T') = T0 := mul_div_cancel₀ T0 hT'ne
          rw [hcancel]
        have hcombine : T' ^ (2 * k) * (T0 / T') ^ h =
            T0 ^ (2 * k) * (T0 / T') ^ (h - 2 * k) := by
          rw [hsplit, ← mul_assoc, hbase]
        have hexp_merge : Real.exp (-2 * (d : ℝ) * κ * s) * Real.exp (-ε * s) =
            Real.exp (-(ε + 2 * (d : ℝ) * κ) * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        set E1 : ℝ := Real.exp (-(ε + 2 * (d : ℝ) * κ) * s) with hE1def
        have hE1pos : (0 : ℝ) < E1 := Real.exp_pos _
        have hHlow2 : c0 * (T0 ^ (2 * k) * (T0 / T') ^ (h - 2 * k)) *
            min 1 (T' / (D0 * D1)) * E1 * (e ^ 2 / (4 : ℝ) ^ h) ≤
            (hilbertOfSet Tup T0n : ℝ) := by
          have hbridge : c0 * (T0 ^ (2 * k) * (T0 / T') ^ (h - 2 * k)) *
              min 1 (T' / (D0 * D1)) * E1 * (e ^ 2 / (4 : ℝ) ^ h) =
              c0 * (((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
              min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) * ((T0 / T') ^ h / (4 : ℝ) ^ h)) := by
            rw [← hexp_merge, ← hcombine]
            ring
          have hfrom_frac : c0 * (((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
              min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) * ((T0 / T') ^ h / (4 : ℝ) ^ h)) ≤
              (hilbertOfSet Tup T0n : ℝ) := by
            have htmp : c0 * (((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
                min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) * ((T0 / 2) ^ h / (2 * T') ^ h)) ≤
                (hilbertOfSet Tup T0n : ℝ) := by
              have heq0 : ((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
                  min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) * ((T0 / 2) ^ h / (2 * T') ^ h) =
                  ((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
                  min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) * ((T0 / 2) ^ h / (2 * T') ^ h) := rfl
              calc c0 * (((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
                  min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) * ((T0 / 2) ^ h / (2 * T') ^ h))
                  = c0 * ((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
                  min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) * ((T0 / 2) ^ h / (2 * T') ^ h) := by
                    ring
                _ ≤ _ := hstep_frac
            calc c0 * (((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
                min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) * ((T0 / T') ^ h / (4 : ℝ) ^ h))
                = c0 * (((e ^ 2 * T' ^ (2 * k) * Real.exp (-2 * (d : ℝ) * κ * s) *
                min 1 (T' / (D0 * D1))) * Real.exp (-ε * s)) * ((T0 / 2) ^ h / (2 * T') ^ h)) := by
                  rw [hpow_div]
                _ ≤ _ := htmp
          rw [hbridge]
          exact hfrom_frac
        have h2T0 : (2 * T0) ^ (2 * k) = (2 : ℝ) ^ (2 * k) * T0 ^ (2 * k) := by
          rw [mul_pow]
        rw [h2T0] at hHup
        have h4eq : (4 : ℝ) ^ h = (2 : ℝ) ^ (2 * h) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul]
        have h2add : (2 : ℝ) ^ (2 * h + 2 * k) = (2 : ℝ) ^ (2 * h) * (2 : ℝ) ^ (2 * k) := by
          rw [pow_add]
        set C0f : ℝ := e ^ 2 * T0 ^ (2 * k) / (4 : ℝ) ^ h with hC0fdef
        have hC0fpos : (0 : ℝ) < C0f := by positivity
        have hLHS_eq : c0 * (T0 ^ (2 * k) * (T0 / T') ^ (h - 2 * k)) *
            min 1 (T' / (D0 * D1)) * E1 * (e ^ 2 / (4 : ℝ) ^ h) =
            (c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) * E1) * C0f := by
          rw [hC0fdef]
          ring
        have hRHS_eq : (1 + ρ) * e ^ 2 * Real.exp (ε * s) * ((2 : ℝ) ^ (2 * k) * T0 ^ (2 * k)) =
            ((1 + ρ) * (2 : ℝ) ^ (2 * h + 2 * k) * Real.exp (ε * s)) * C0f := by
          rw [hC0fdef, h2add, h4eq]
          field_simp
        have hle2 : (c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) * E1) * C0f ≤
            ((1 + ρ) * (2 : ℝ) ^ (2 * h + 2 * k) * Real.exp (ε * s)) * C0f := by
          rw [← hLHS_eq, ← hRHS_eq]
          exact hHlow2.trans hHup
        have hmid : c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) * E1 ≤
            (1 + ρ) * (2 : ℝ) ^ (2 * h + 2 * k) * Real.exp (ε * s) :=
          le_of_mul_le_mul_right hle2 hC0fpos
        have hE1inv : E1 * Real.exp ((ε + 2 * (d : ℝ) * κ) * s) = 1 := by
          rw [hE1def, ← Real.exp_add]
          have hz : -(ε + 2 * (d : ℝ) * κ) * s + (ε + 2 * (d : ℝ) * κ) * s = 0 := by ring
          rw [hz, Real.exp_zero]
        calc c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1))
            = (c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) * E1) *
              Real.exp ((ε + 2 * (d : ℝ) * κ) * s) := by
              have hback : (c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) * E1) *
                  Real.exp ((ε + 2 * (d : ℝ) * κ) * s) =
                  c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) := by
                calc (c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) * E1) *
                    Real.exp ((ε + 2 * (d : ℝ) * κ) * s)
                    = c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) *
                      (E1 * Real.exp ((ε + 2 * (d : ℝ) * κ) * s)) := by ring
                  _ = c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) * 1 := by
                      rw [hE1inv]
                  _ = c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) := by ring
              exact hback.symm
          _ ≤ ((1 + ρ) * (2 : ℝ) ^ (2 * h + 2 * k) * Real.exp (ε * s)) *
              Real.exp ((ε + 2 * (d : ℝ) * κ) * s) :=
              mul_le_mul_of_nonneg_right hmid (Real.exp_nonneg _)
          _ = (1 + ρ) * (2 : ℝ) ^ (2 * h + 2 * k) *
              Real.exp ((2 * ε + 2 * (d : ℝ) * κ) * s) := by
              rw [mul_assoc, ← Real.exp_add]
              congr 1
              ring
      have hT0exp : T0 = Real.exp ((1 + t₀) * s) := by
        rw [hT0def]
        unfold TrackD.testDeg
        rw [← hexpB, ← Real.exp_add]
        congr 1
        ring
      have hTpexp : T' = Real.exp ((1 + τ') * s) := by
        rw [hT'def]
        unfold TrackD.testDeg
        rw [← hexpB, ← Real.exp_add]
        congr 1
        ring
      have hD0exp : D0 = Real.exp ((1 + M.b ⟨0, by omega⟩) * s) := by
        rw [hD0def]
        unfold TrackD.cutScale TrackD.testDeg
        rw [← hexpB, ← Real.exp_add]
        congr 1
        ring
      have hD1exp : D1 = Real.exp ((1 + M.b ⟨1, by omega⟩) * s) := by
        rw [hD1def]
        unfold TrackD.cutScale TrackD.testDeg
        rw [← hexpB, ← Real.exp_add]
        congr 1
        ring
      have hTT' : T0 / T' = Real.exp ((t₀ - τ') * s) := by
        rw [hT0exp, hTpexp, ← Real.exp_sub]
        congr 1
        ring
      have hDprod : D0 * D1 =
          Real.exp ((2 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩) * s) := by
        rw [hD0exp, hD1exp, ← Real.exp_add]
        congr 1
        ring
      have hT0D : T0 / (D0 * D1) =
          Real.exp ((t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) := by
        rw [hT0exp, hDprod, ← Real.exp_sub]
        congr 1
        ring
      have hq_ge : Real.exp ((t₀ - M.b ⟨j, hj⟩) * s) ≤ T0 / T' := by
        rw [hTT']
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hspos.le
        linarith [hτ'lt]
      have hD_ge : Real.exp ((t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) ≤
          T0 / (D0 * D1) := by
        rw [hT0D]
      have hexp_min : Real.exp (min (t₀ - M.b ⟨j, hj⟩)
          (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) ≤
          min (T0 / T') (T0 / (D0 * D1)) := by
        apply le_min
        · calc Real.exp (min (t₀ - M.b ⟨j, hj⟩)
                (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) ≤
                Real.exp ((t₀ - M.b ⟨j, hj⟩) * s) := by
                apply Real.exp_le_exp.mpr
                apply mul_le_mul_of_nonneg_right _ hspos.le
                exact min_le_left _ _
            _ ≤ _ := hq_ge
        · calc Real.exp (min (t₀ - M.b ⟨j, hj⟩)
                (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) ≤
                Real.exp ((t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) := by
                apply Real.exp_le_exp.mpr
                apply mul_le_mul_of_nonneg_right _ hspos.le
                exact min_le_right _ _
            _ ≤ _ := hD_ge
      have hR_ge : T0 / T' ≤ (T0 / T') ^ (h - 2 * k) := by
        have h1 : 1 ≤ h - 2 * k := by omega
        calc T0 / T' = (T0 / T') ^ 1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ hT0T'ge1 h1
      have hT'ne2 : T' ≠ 0 := ne_of_gt hT'pos
      have hmin_nn' : (0 : ℝ) ≤ min 1 (T' / (D0 * D1)) :=
        le_min zero_le_one (le_of_lt (div_pos hT'pos hDpos))
      have hRmin : min (T0 / T') (T0 / (D0 * D1)) ≤
          (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) := by
        have hq_nn : (0 : ℝ) ≤ T0 / T' := le_of_lt (div_pos hT0pos hT'pos)
        have hqr : (T0 / T') * (T' / (D0 * D1)) = T0 / (D0 * D1) := by
          calc (T0 / T') * (T' / (D0 * D1)) = T0 * (T' / T') / (D0 * D1) := by ring
            _ = T0 * 1 / (D0 * D1) := by rw [div_self hT'ne2]
            _ = T0 / (D0 * D1) := by ring
        calc min (T0 / T') (T0 / (D0 * D1))
            = min (T0 / T') ((T0 / T') * (T' / (D0 * D1))) := by rw [hqr]
          _ = min ((T0 / T') * 1) ((T0 / T') * (T' / (D0 * D1))) := by rw [mul_one]
          _ = (T0 / T') * min 1 (T' / (D0 * D1)) := (mul_min_of_nonneg _ _ hq_nn).symm
          _ ≤ (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) :=
              mul_le_mul_of_nonneg_right hR_ge hmin_nn'
      have hA : c0 * Real.exp (min (t₀ - M.b ⟨j, hj⟩)
          (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) ≤
          (1 + ρ) * 2 ^ (2 * h + 2 * k) * Real.exp ((2 * ε + 2 * (d : ℝ) * κ) * s) := by
        have hle : Real.exp (min (t₀ - M.b ⟨j, hj⟩)
            (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) ≤
            (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) :=
          hexp_min.trans hRmin
        calc c0 * Real.exp (min (t₀ - M.b ⟨j, hj⟩)
              (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s)
            ≤ c0 * ((T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1))) :=
              mul_le_mul_of_nonneg_left hle hc0pos.le
          _ = c0 * (T0 / T') ^ (h - 2 * k) * min 1 (T' / (D0 * D1)) := by ring
          _ ≤ _ := hmain
      have hsge' : S0 ≤ s := by simpa [hsdef] using hsge
      have hkk : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * κ := mul_nonneg (by positivity) hκpos.le
      have hexp_δ_le : Real.exp (δ * s) ≤
          Real.exp ((min (t₀ - M.b ⟨j, hj⟩)
            (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) - (2 * ε + 2 * (d : ℝ) * κ)) * s) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hspos.le
        rw [hδdef]
        linarith [hkk]
      have hpow : (2 : ℝ) ^ (2 * h + 2 * k) ≤ (2 : ℝ) ^ (6 * d) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
      have hc0ne : c0 ≠ 0 := ne_of_gt hc0pos
      have hC1le : (1 + ρ) * (2 : ℝ) ^ (2 * h + 2 * k) ≤ c0 * C0 := by
        have heq : c0 * C0 = (1 + ρ) * (2 : ℝ) ^ (6 * d) := by
          rw [hC0def]
          field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      have hexp_le_C0 : Real.exp ((min (t₀ - M.b ⟨j, hj⟩)
          (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) - (2 * ε + 2 * (d : ℝ) * κ)) * s) ≤
          C0 := by
        have hD : Real.exp ((min (t₀ - M.b ⟨j, hj⟩)
            (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) - (2 * ε + 2 * (d : ℝ) * κ)) * s) *
            Real.exp ((2 * ε + 2 * (d : ℝ) * κ) * s) =
            Real.exp (min (t₀ - M.b ⟨j, hj⟩)
              (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hA2 : (c0 * Real.exp ((min (t₀ - M.b ⟨j, hj⟩)
            (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) - (2 * ε + 2 * (d : ℝ) * κ)) * s)) *
            Real.exp ((2 * ε + 2 * (d : ℝ) * κ) * s) ≤ (c0 * C0) *
            Real.exp ((2 * ε + 2 * (d : ℝ) * κ) * s) := by
          have heq2 : (c0 * Real.exp ((min (t₀ - M.b ⟨j, hj⟩)
              (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) - (2 * ε + 2 * (d : ℝ) * κ)) * s)) *
              Real.exp ((2 * ε + 2 * (d : ℝ) * κ) * s) = c0 * Real.exp (min (t₀ - M.b ⟨j, hj⟩)
              (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) := by
            rw [mul_assoc, hD]
          have hle2 : c0 * Real.exp (min (t₀ - M.b ⟨j, hj⟩)
              (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) ≤ (c0 * C0) *
              Real.exp ((2 * ε + 2 * (d : ℝ) * κ) * s) := by
            calc c0 * Real.exp (min (t₀ - M.b ⟨j, hj⟩)
                  (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) * s) ≤
                  (1 + ρ) * 2 ^ (2 * h + 2 * k) *
                  Real.exp ((2 * ε + 2 * (d : ℝ) * κ) * s) := hA
              _ = ((1 + ρ) * 2 ^ (2 * h + 2 * k)) *
                  Real.exp ((2 * ε + 2 * (d : ℝ) * κ) * s) := by ring
              _ ≤ (c0 * C0) * Real.exp ((2 * ε + 2 * (d : ℝ) * κ) * s) :=
                  mul_le_mul_of_nonneg_right hC1le (Real.exp_nonneg _)
          rw [heq2]
          exact hle2
        have hmid2 : c0 * Real.exp ((min (t₀ - M.b ⟨j, hj⟩)
            (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) - (2 * ε + 2 * (d : ℝ) * κ)) * s) ≤
            c0 * C0 :=
          le_of_mul_le_mul_right hA2 (Real.exp_pos _)
        exact le_of_mul_le_mul_left hmid2 hc0pos
      have hδne : δ ≠ 0 := ne_of_gt hδpos
      have hS0ge : Real.log C0 + 1 ≤ δ * s := by
        have hδs : S0 * δ = Real.log C0 + 1 := by
          rw [hS0def]
          field_simp
        have hle : S0 * δ ≤ s * δ := mul_le_mul_of_nonneg_right hsge' hδpos.le
        have hcomm : s * δ = δ * s := mul_comm _ _
        linarith
      have hexp1gt : (1 : ℝ) < Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hC0lt : C0 < C0 * Real.exp 1 := by
        have h := mul_lt_mul_of_pos_left hexp1gt hC0pos
        simpa using h
      have hexp_log : Real.exp (Real.log C0 + 1) = C0 * Real.exp 1 := by
        rw [Real.exp_add, Real.exp_log hC0pos]
      have hge : Real.exp (Real.log C0 + 1) ≤ Real.exp (δ * s) :=
        Real.exp_le_exp.mpr hS0ge
      linarith [hC0lt, hexp_log, hge, hexp_δ_le, hexp_le_C0]
    ·
      push_neg at hT'ge1
      have hE'eq0 : E' = 0 := Nat.floor_eq_zero.mpr (by linarith [hT'pos])
      have hLam_ne : Lam.Nonempty := by
        have hsrc_pos : (0 : ℝ) < ((TrackD.poolPts (T.sources i)).card : ℝ) :=
          lt_of_lt_of_le hPthresh hPge
        have htgt_pos : (0 : ℝ) < ((TrackD.poolPts (T.targets i)).card : ℝ) := by
          rw [hPt_eq]
          exact hsrc_pos
        have hpos : (0 : ℝ) < (Lam.card : ℝ) := by
          have h1 : (0 : ℝ) < ρ' / (2 * (2 * (d : ℝ) + 1)) * (1 - ρ) ^ 2 *
              ((TrackD.poolPts (T.sources i)).card : ℝ) *
              ((TrackD.poolPts (T.targets i)).card : ℝ) :=
            mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) hsrc_pos) htgt_pos
          exact lt_of_lt_of_le h1 hLam_dense
        exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      have hrank0_ge1 : (1 : ℝ) ≤ ((commonLabelRank i₀ Lam 0 : ℕ) : ℝ) := by
        have h1 : 1 ≤ commonLabelRank i₀ Lam 0 :=
          commonLabelRank_zero_ge_one d i₀ Lam hLam_ne
        exact_mod_cast h1
      have hdeg_ge1 : (1 : ℝ) ≤ ((AffineFamily.degree Gh : ℚ) : ℝ) := by
        have h3 := hrank_up
        rw [hE'eq0] at h3
        have hC0 : ((((0 + h).choose h : ℕ)) : ℝ) = 1 := by
          rw [Nat.zero_add, Nat.choose_self, Nat.cast_one]
        rw [hC0, mul_one] at h3
        exact hrank0_ge1.trans h3
      have hHlow1 : c0 * (L0 : ℝ) ^ h ≤ (hilbertOfSet Tup T0n : ℝ) := by
        have hbase : c0 * ((AffineFamily.degree Gh : ℚ) : ℝ) * (L0 : ℝ) ^ h ≤
            (hilbertOfSet Tup T0n : ℝ) := by
          have h2 := hlower
          simpa [hL0def] using h2
        have hL0nn0 : (0 : ℝ) ≤ (L0 : ℝ) ^ h := pow_nonneg (Nat.cast_nonneg _) _
        calc c0 * (L0 : ℝ) ^ h = c0 * (L0 : ℝ) ^ h * 1 := by ring
          _ ≤ c0 * (L0 : ℝ) ^ h * ((AffineFamily.degree Gh : ℚ) : ℝ) :=
              mul_le_mul_of_nonneg_left hdeg_ge1 (mul_nonneg hc0pos.le hL0nn0)
          _ = c0 * ((AffineFamily.degree Gh : ℚ) : ℝ) * (L0 : ℝ) ^ h := by ring
          _ ≤ _ := hbase
      have hchoose2_le' : (((T0n + 2 * k).choose (2 * k) : ℕ) : ℝ) ≤ (2 * T0) ^ (2 * k) := by
        have h1 := common_choose_le_pow T0n (2 * k)
        have hT1le : ((T0n + 1 : ℕ) : ℝ) ≤ 2 * T0 := by
          have hT0n_le : (T0n : ℝ) ≤ T0 := Nat.floor_le hT0pos.le
          have h1le : (1 : ℝ) ≤ T0 := hT0ge1
          have hcast : ((T0n + 1 : ℕ) : ℝ) = (T0n : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
        calc (((T0n + 2 * k).choose (2 * k) : ℕ) : ℝ) ≤ ((T0n + 1 : ℕ) : ℝ) ^ (2 * k) := h1
          _ ≤ (2 * T0) ^ (2 * k) := pow_le_pow_left₀ (by positivity) hT1le _
      have hHup' : (hilbertOfSet Tup T0n : ℝ) ≤
          (1 + ρ) * e ^ 2 * Real.exp (ε * s) * (2 * T0) ^ (2 * k) := by
        calc (hilbertOfSet Tup T0n : ℝ)
            ≤ ((AffineFamily.hilbert chart.U T0n : ℕ) : ℝ) := hHle_hilbertU
          _ ≤ ((AffineFamily.degree chart.U : ℚ) : ℝ) *
              (((T0n + 2 * k).choose (2 * k) : ℕ) : ℝ) := hhilbU_up
          _ ≤ ((1 + ρ) * e ^ 2 * Real.exp (ε * s)) * (2 * T0) ^ (2 * k) := by
              apply mul_le_mul hdegU_le hchoose2_le' (Nat.cast_nonneg _) (by positivity)
      have hL0pow' : (T0 / 2) ^ h ≤ (L0 : ℝ) ^ h :=
        pow_le_pow_left₀ (by positivity) hL0ge _
      have hTpexp' : T' = Real.exp ((1 + τ') * s) := by
        rw [hT'def]
        unfold TrackD.testDeg
        rw [← hexpB, ← Real.exp_add]
        congr 1
        ring
      have hexp_lt1 : Real.exp ((1 + τ') * s) < 1 := by
        rw [← hTpexp']
        exact hT'ge1
      have hprod_neg : (1 + τ') * s < 0 := Real.exp_lt_one_iff.mp hexp_lt1
      have h1τneg : 1 + τ' < 0 := by
        by_contra hcon
        push Not at hcon
        have hnn : 0 ≤ (1 + τ') * s := mul_nonneg hcon hspos.le
        linarith [hprod_neg, hnn]
      have hτ'neg1 : τ' < -1 := by linarith [h1τneg]
      have hbj_neg : M.b ⟨j, hj⟩ < -1 + κ := by linarith [hτ'mem, hτ'neg1]
      set F1 : Finset (Fin d) := Finset.univ.filter (fun a : Fin d => a.val < j + 1) with hF1def
      have heScale_eq : e = ∏ a ∈ F1, TrackD.cutScale B s M.b a := rfl
      have hF1card : F1.card ≤ d := by
        calc F1.card ≤ Finset.univ.card := Finset.card_filter_le _ _
          _ = d := by rw [Finset.card_univ, Fintype.card_fin]
      have hDapos : ∀ a ∈ F1, 0 ≤ TrackD.cutScale B s M.b a := by
        intro a _
        exact (TrackD.RankCore.testDeg_pos hBpos _ _).le
      have hDale : ∀ a ∈ F1, TrackD.cutScale B s M.b a ≤ Real.exp (κ * s) := by
        intro a ha
        have hval : a.val ≤ j := by
          have hmem := (Finset.mem_filter.mp ha).2
          omega
        have hle : M.b a ≤ M.b ⟨j, hj⟩ := M.sorted (Fin.le_def.mpr hval)
        have hbκ : M.b a < -1 + κ := by linarith [hle, hbj_neg]
        have h1ba : 1 + M.b a ≤ κ := by linarith [hbκ]
        have hDaexp : TrackD.cutScale B s M.b a = Real.exp ((1 + M.b a) * s) := by
          unfold TrackD.cutScale TrackD.testDeg
          rw [← hexpB, ← Real.exp_add]
          congr 1
          ring
        rw [hDaexp]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right h1ba hspos.le
      have he_le : e ≤ Real.exp ((F1.card : ℝ) * (κ * s)) := by
        rw [heScale_eq]
        calc ∏ a ∈ F1, TrackD.cutScale B s M.b a ≤ ∏ _a ∈ F1, Real.exp (κ * s) :=
              Finset.prod_le_prod₀ hDapos hDale
          _ = Real.exp ((F1.card : ℝ) * (κ * s)) := by
              rw [Finset.prod_const, ← Real.exp_nat_mul]
      have he2bound : e ^ 2 ≤ Real.exp (2 * (d : ℝ) * κ * s) := by
        have he_card : (F1.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hF1card
        have hks_nn : (0 : ℝ) ≤ κ * s := mul_nonneg hκpos.le hspos.le
        have h1 : e ≤ Real.exp ((d : ℝ) * κ * s) := by
          calc e ≤ Real.exp ((F1.card : ℝ) * (κ * s)) := he_le
            _ ≤ Real.exp ((d : ℝ) * κ * s) := by
                apply Real.exp_le_exp.mpr
                calc (F1.card : ℝ) * (κ * s) ≤ (d : ℝ) * (κ * s) :=
                      mul_le_mul_of_nonneg_right he_card hks_nn
                  _ = (d : ℝ) * κ * s := by ring
        calc e ^ 2 ≤ (Real.exp ((d : ℝ) * κ * s)) ^ 2 :=
              pow_le_pow_left₀ hepos.le h1 _
          _ = Real.exp (2 * (d : ℝ) * κ * s) := by
              rw [pow_two, ← Real.exp_add]
              congr 1
              ring
      have hHup2 : (hilbertOfSet Tup T0n : ℝ) ≤
          (1 + ρ) * Real.exp (2 * (d : ℝ) * κ * s) * Real.exp (ε * s) * (2 * T0) ^ (2 * k) := by
        calc (hilbertOfSet Tup T0n : ℝ)
            ≤ (1 + ρ) * e ^ 2 * Real.exp (ε * s) * (2 * T0) ^ (2 * k) := hHup'
          _ = e ^ 2 * ((1 + ρ) * Real.exp (ε * s) * (2 * T0) ^ (2 * k)) := by ring
          _ ≤ Real.exp (2 * (d : ℝ) * κ * s) *
              ((1 + ρ) * Real.exp (ε * s) * (2 * T0) ^ (2 * k)) :=
              mul_le_mul_of_nonneg_right he2bound (by positivity)
          _ = (1 + ρ) * Real.exp (2 * (d : ℝ) * κ * s) * Real.exp (ε * s) * (2 * T0) ^ (2 * k) := by
              ring
      have hT0exp' : T0 = Real.exp ((1 + t₀) * s) := by
        rw [hT0def]
        unfold TrackD.testDeg
        rw [← hexpB, ← Real.exp_add]
        congr 1
        ring
      have h2k_le_h' : 2 * k ≤ h := by omega
      have hT0pow_split' : T0 ^ h = T0 ^ (2 * k) * T0 ^ (h - 2 * k) := by
        conv_lhs => rw [← Nat.add_sub_cancel' h2k_le_h']
        rw [pow_add]
      have hhalf' : (T0 / 2) ^ h = T0 ^ (2 * k) * T0 ^ (h - 2 * k) / (2 : ℝ) ^ h := by
        rw [div_pow, hT0pow_split']
      have hT0pow1 : T0 ≤ T0 ^ (h - 2 * k) := by
        calc T0 = T0 ^ 1 := (pow_one _).symm
          _ ≤ T0 ^ (h - 2 * k) := pow_le_pow_right₀ hT0ge1 (by omega)
      have h2T0' : (2 * T0) ^ (2 * k) = (2 : ℝ) ^ (2 * k) * T0 ^ (2 * k) := by
        rw [mul_pow]
      have h2cancel : (2 : ℝ) ^ (h + 2 * k) / (2 : ℝ) ^ h = (2 : ℝ) ^ (2 * k) := by
        rw [pow_add, mul_div_cancel_left₀ _ (by positivity)]
      have hexpE2 : Real.exp (2 * (d : ℝ) * κ * s) * Real.exp (ε * s) =
          Real.exp ((2 * (d : ℝ) * κ + ε) * s) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hstep1a : c0 * (T0 / 2) ^ h ≤ (hilbertOfSet Tup T0n : ℝ) := by
        calc c0 * (T0 / 2) ^ h ≤ c0 * (L0 : ℝ) ^ h :=
              mul_le_mul_of_nonneg_left hL0pow' hc0pos.le
          _ ≤ _ := hHlow1
      have hleF : c0 * (T0 ^ (2 * k) * T0 / (2 : ℝ) ^ h) ≤ c0 * (T0 / 2) ^ h := by
        have hleF0 : T0 ^ (2 * k) * T0 / (2 : ℝ) ^ h ≤ (T0 / 2) ^ h := by
          rw [hhalf']
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hT0pow1 (pow_nonneg hT0pos.le _)
        exact mul_le_mul_of_nonneg_left hleF0 hc0pos.le
      have hlowF2 : (c0 * T0) * (T0 ^ (2 * k) / (2 : ℝ) ^ h) ≤
          (hilbertOfSet Tup T0n : ℝ) := by
        calc (c0 * T0) * (T0 ^ (2 * k) / (2 : ℝ) ^ h)
            = c0 * (T0 ^ (2 * k) * T0 / (2 : ℝ) ^ h) := by ring
          _ ≤ c0 * (T0 / 2) ^ h := hleF
          _ ≤ _ := hstep1a
      have hHup2m : (hilbertOfSet Tup T0n : ℝ) ≤
          (1 + ρ) * Real.exp ((2 * (d : ℝ) * κ + ε) * s) * (2 * T0) ^ (2 * k) := by
        calc (hilbertOfSet Tup T0n : ℝ)
            ≤ (1 + ρ) * Real.exp (2 * (d : ℝ) * κ * s) * Real.exp (ε * s) * (2 * T0) ^ (2 * k) :=
              hHup2
          _ = (1 + ρ) * (Real.exp (2 * (d : ℝ) * κ * s) * Real.exp (ε * s)) * (2 * T0) ^ (2 * k) := by
              ring
          _ = (1 + ρ) * Real.exp ((2 * (d : ℝ) * κ + ε) * s) * (2 * T0) ^ (2 * k) := by
              rw [hexpE2]
      have hupF2 : (hilbertOfSet Tup T0n : ℝ) ≤
          ((1 + ρ) * (2 : ℝ) ^ (h + 2 * k) * Real.exp ((2 * (d : ℝ) * κ + ε) * s)) *
            (T0 ^ (2 * k) / (2 : ℝ) ^ h) := by
        calc (hilbertOfSet Tup T0n : ℝ)
            ≤ (1 + ρ) * Real.exp ((2 * (d : ℝ) * κ + ε) * s) * (2 * T0) ^ (2 * k) := hHup2m
          _ = (1 + ρ) * Real.exp ((2 * (d : ℝ) * κ + ε) * s) *
              ((2 : ℝ) ^ (2 * k) * T0 ^ (2 * k)) := by rw [h2T0']
          _ = ((1 + ρ) * (2 : ℝ) ^ (h + 2 * k) * Real.exp ((2 * (d : ℝ) * κ + ε) * s)) *
              (T0 ^ (2 * k) / (2 : ℝ) ^ h) := by
              rw [← h2cancel]
              ring
      have hF2pos : (0 : ℝ) < T0 ^ (2 * k) / (2 : ℝ) ^ h := by positivity
      have hcoreT0 : c0 * T0 ≤
          (1 + ρ) * (2 : ℝ) ^ (h + 2 * k) * Real.exp ((2 * (d : ℝ) * κ + ε) * s) :=
        le_of_mul_le_mul_right (hlowF2.trans hupF2) hF2pos
      have hmargin_iso : Real.exp (((1 + t₀) - 2 * (d : ℝ) * κ - ε) * s) ≤ C0 := by
        have hD2 : Real.exp (((1 + t₀) - 2 * (d : ℝ) * κ - ε) * s) *
            Real.exp ((2 * (d : ℝ) * κ + ε) * s) = Real.exp ((1 + t₀) * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hC1le' : (1 + ρ) * (2 : ℝ) ^ (h + 2 * k) ≤ c0 * C0 := by
          have hpow' : (2 : ℝ) ^ (h + 2 * k) ≤ (2 : ℝ) ^ (6 * d) := by
            apply pow_le_pow_right₀ (by norm_num)
            omega
          have hc0ne' : c0 ≠ 0 := ne_of_gt hc0pos
          have heq' : c0 * C0 = (1 + ρ) * (2 : ℝ) ^ (6 * d) := by
            rw [hC0def]
            field_simp
          rw [heq']
          exact mul_le_mul_of_nonneg_left hpow' (by positivity)
        have hA2b : (c0 * Real.exp (((1 + t₀) - 2 * (d : ℝ) * κ - ε) * s)) *
            Real.exp ((2 * (d : ℝ) * κ + ε) * s) ≤ (c0 * C0) *
            Real.exp ((2 * (d : ℝ) * κ + ε) * s) := by
          have heq2b : (c0 * Real.exp (((1 + t₀) - 2 * (d : ℝ) * κ - ε) * s)) *
              Real.exp ((2 * (d : ℝ) * κ + ε) * s) = c0 * Real.exp ((1 + t₀) * s) := by
            rw [mul_assoc, hD2]
          have hle2b : c0 * Real.exp ((1 + t₀) * s) ≤ (c0 * C0) *
              Real.exp ((2 * (d : ℝ) * κ + ε) * s) := by
            calc c0 * Real.exp ((1 + t₀) * s) = c0 * T0 := by rw [hT0exp']
              _ ≤ (1 + ρ) * (2 : ℝ) ^ (h + 2 * k) *
                  Real.exp ((2 * (d : ℝ) * κ + ε) * s) := hcoreT0
              _ = ((1 + ρ) * (2 : ℝ) ^ (h + 2 * k)) *
                  Real.exp ((2 * (d : ℝ) * κ + ε) * s) := by ring
              _ ≤ (c0 * C0) * Real.exp ((2 * (d : ℝ) * κ + ε) * s) :=
                  mul_le_mul_of_nonneg_right hC1le' (Real.exp_nonneg _)
          rwa [heq2b]
        have hmid2b : c0 * Real.exp (((1 + t₀) - 2 * (d : ℝ) * κ - ε) * s) ≤ c0 * C0 :=
          le_of_mul_le_mul_right hA2b (Real.exp_pos _)
        exact le_of_mul_le_mul_left hmid2b hc0pos
      have hm_t01 : min (t₀ - M.b ⟨j, hj⟩) (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩)) ≤
          t₀ + 1 := by
        calc min (t₀ - M.b ⟨j, hj⟩) (t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩))
            ≤ t₀ - M.b ⟨j, hj⟩ := min_le_left _ _
          _ ≤ t₀ + 1 := by linarith [hβlow]
      have hkk' : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * κ := mul_nonneg (by positivity) hκpos.le
      have hexp_δ_le' : Real.exp (δ * s) ≤
          Real.exp (((1 + t₀) - 2 * (d : ℝ) * κ - ε) * s) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hspos.le
        rw [hδdef]
        linarith [hm_t01, hkk', hε.le]
      have hsge'' : S0 ≤ s := by simpa [hsdef] using hsge
      have hδne' : δ ≠ 0 := ne_of_gt hδpos
      have hS0ge' : Real.log C0 + 1 ≤ δ * s := by
        have hδs : S0 * δ = Real.log C0 + 1 := by
          rw [hS0def]
          field_simp
        have hle : S0 * δ ≤ s * δ := mul_le_mul_of_nonneg_right hsge'' hδpos.le
        have hcomm : s * δ = δ * s := mul_comm _ _
        linarith
      have hexp1gt' : (1 : ℝ) < Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hC0lt' : C0 < C0 * Real.exp 1 := by
        have h := mul_lt_mul_of_pos_left hexp1gt' hC0pos
        simpa using h
      have hexp_log' : Real.exp (Real.log C0 + 1) = C0 * Real.exp 1 := by
        rw [Real.exp_add, Real.exp_log hC0pos]
      have hge' : Real.exp (Real.log C0 + 1) ≤ Real.exp (δ * s) :=
        Real.exp_le_exp.mpr hS0ge'
      linarith [hC0lt', hexp_log', hge', hexp_δ_le', hmargin_iso]
  exact ⟨chart, Bad, hchartW, hBadsub, hBadcard, hBadrem⟩
end
end SparseCones
end DistinctDistances
end
