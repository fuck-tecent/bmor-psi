import Mathlib
import Conjectures.Erdos.P1083.Part108

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.CommonLabelGroup
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem common_profile_time_lower {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) (a : Fin d) :
    -1 ≤ M.b a := by
  by_contra hnot
  have hlt : M.b a < -1 := lt_of_not_ge hnot
  have hρ : 0 < (-1 - M.b a) / 2 := by linarith
  obtain ⟨i, hi⟩ := (M.limit _ hρ).exists
  obtain ⟨X, hX⟩ := (T.certificate i).sources_nonempty
  have hgood := ((T.certificate i).good.pieces_good X
    ((T.certificate i).sources_subset hX)).1
  have hrange := (hgood.time_range a).1
  have hclose := hi X (Finset.mem_union_left _ hX) a
  have := (abs_le.mp hclose).2
  linarith
theorem common_plateau_test_degree_ge_one {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) (a : Fin d) (τ : ℝ)
    (hτ : M.b a < τ) (i : ℕ) :
    1 ≤ TrackD.testDeg (regime.B i) (M.s i) τ := by
  have hb := common_profile_time_lower M a
  have hs := common_pool_width_le_logB M i
  have hspos := M.width_pos i
  have hB := regime.B_pos i
  unfold TrackD.testDeg
  rw [← Real.exp_log hB, ← Real.exp_add]
  apply Real.one_le_exp
  nlinarith
theorem common_label_image_certificate_retained {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (j : ℕ) (hj : j + 1 < d) (hj1 : 1 ≤ j) (τ : ℝ)
    (hτ : M.b ⟨j, by omega⟩ < τ ∧ τ < M.b ⟨j + 1, hj⟩) :
    ∀ θ : ℝ, 0 < θ → ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)),
        Γ ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) →
        (∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) →
        ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) *
          (TrackD.poolPts (T.targets i)).card ≤ Γ.card →
        ∃ (Γr : Finset (RPoint d × RPoint d)) (Z : RPoint d × RPoint d → AffineVariety (d + d)),
          CommonImageCertificate M j θ ρ i i₀
            ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ Γ Γr Z := by
  intro θ hθ ρ hρ
  have hd3 := regime.dimension_ge_three
  set β := M.b ⟨j, by omega⟩ with hβdef
  set γ := M.b ⟨j + 1, hj⟩ with hγdef
  have hβ1 : -1 ≤ β := common_profile_time_lower M _
  have hplat : ∀ t : ℝ, β < t → t < γ →
      TrackD.OnPlateau M.b (j + 1) (min (t - β) (γ - t)) t := by
    intro t ht1 ht2 a
    constructor
    · intro ha
      have hab : M.b a ≤ β := M.sorted (show a ≤ (⟨j, by omega⟩ : Fin d) from
        Nat.lt_succ_iff.mp ha)
      have := min_le_left (t - β) (γ - t)
      linarith
    · intro ha
      have hab : γ ≤ M.b a := M.sorted (show (⟨j + 1, hj⟩ : Fin d) ≤ a from ha)
      have := min_le_right (t - β) (γ - t)
      linarith
  set τph := (β + τ) / 2 with hτphdef
  have hτph1 : β < τph := by rw [hτphdef]; linarith [hτ.1]
  have hτph2 : τph < γ := by rw [hτphdef]; linarith [hτ.1, hτ.2]
  obtain ⟨W⟩ := selected_common_physical_retention T M (j + 1) hj τph
    (min (τph - β) (γ - τph)) (by linarith) (lt_min (by linarith) (by linarith))
    (hplat τph hτph1 hτph2)
  obtain ⟨L, hLmass⟩ := selected_common_chart_graph_mass W hj (by omega) θ hθ
  have hρ6 : 0 < ρ / 6 := by positivity
  have htest := common_graph_complete_images T M (j + 1) hj τph W τ
    (min (τ - β) (γ - τ)) (by linarith [hτ.1]) (lt_min (by linarith [hτ.1]) (by linarith [hτ.2]))
    (hplat τ hτ.1 hτ.2) (ρ / 6) hρ6 1 le_rfl
  filter_upwards [hLmass, htest, common_retained_pair_omissions W (ρ / 6) hρ6,
    common_list_pair_loss W L (ρ / 6) hρ6] with i hmass hpt homit hlist
  intro i₀ Γ hΓ hchart hdense
  have hB : TrackD.cfgB (regime.P i) = regime.B i := by
    simp [TrackD.cfgB, Regime.B, Regime.N]
  set Lg := ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ with hLgdef
  let 𝒢 : Set (TrackD.PairPoly d) := {G | G.totalDegree ≤ Lg ∧ ∀ pq ∈ Γ,
    MvPolynomial.eval (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) G = 0}
  have htd0 : 0 ≤ TrackD.testDeg (regime.B i) (M.s i) τ := by
    unfold TrackD.testDeg; exact (mul_pos (regime.B_pos i) (Real.exp_pos _)).le
  obtain ⟨hgsub, hgloss, hgimg⟩ := hpt i₀ 𝒢 (by
      intro G hG
      rw [hB, one_mul]
      exact (Nat.cast_le.mpr hG.1).trans (Nat.floor_le htd0))
    Γ hΓ (fun pq hpq => ⟨hchart pq hpq, fun G hG => hG.2 pq hpq⟩)
  set good := commonImageGoodGraph i₀ Γ 𝒢 (W.owner i) with hgooddef
  let Γr := good.filter (fun pq => pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i ∧
    W.owner i pq.2 ∈ L.lists i (W.owner i pq.1))
  let Z : RPoint d × RPoint d → AffineVariety (d + d) :=
    fun pq => commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2)
  set Sx := TrackD.poolPts (T.sources i) with hSxdef
  set Sy := TrackD.poolPts (T.targets i) with hSydef
  have hWx : W.sources i ⊆ Sx := Finset.filter_subset _ _
  have hWy : W.targets i ⊆ Sy := Finset.filter_subset _ _
  have hWcard : ((W.sources i).card : ℝ) * (W.targets i).card ≤ (Sx.card : ℝ) * Sy.card := by
    have h1 : ((W.sources i).card : ℝ) ≤ Sx.card := by exact_mod_cast Finset.card_le_card hWx
    have h2 : ((W.targets i).card : ℝ) ≤ Sy.card := by exact_mod_cast Finset.card_le_card hWy
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hown : ∀ x, x ∈ Sx ∨ x ∈ Sy → TrackD.toC x ∈ W.owner i x := by
    intro x hx
    have hx' : ∃ X ∈ T.sources i ∪ T.targets i, x ∈ X.pts := by
      rcases hx with hx | hx
      · rw [hSxdef, TrackD.poolPts, Finset.mem_biUnion] at hx
        obtain ⟨X, hX, h⟩ := hx
        exact ⟨X, Finset.mem_union_left _ hX, h⟩
      · rw [hSydef, TrackD.poolPts, Finset.mem_biUnion] at hx
        obtain ⟨X, hX, h⟩ := hx
        exact ⟨X, Finset.mem_union_right _ hX, h⟩
    obtain ⟨X, hX, hxX⟩ := hx'
    exact (W.supported i X hX x hxX).2
  have hΓr : ∀ pq ∈ Γr, pq ∈ Γ ∧ pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i ∧
      W.owner i pq.2 ∈ L.lists i (W.owner i pq.1) ∧ pq ∈ good := by
    intro pq hpq
    obtain ⟨hg, h1, h2, h3⟩ := Finset.mem_filter.mp hpq
    exact ⟨hgsub hg, h1, h2, h3, hg⟩
  have hchartImg : ∀ pq ∈ Γr, Z pq ∈ commonChartImages W L i i₀ := by
    intro pq hpq
    obtain ⟨hpΓ, h1, h2, h3, _⟩ := hΓr pq hpq
    simp only [commonChartImages, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨W.owner i pq.1, Finset.mem_image_of_mem _ h1, W.owner i pq.2, ?_, rfl⟩
    rw [mem_common_chart_targets]
    refine ⟨h3, TrackD.toC pq.1, hown _ (Or.inl (hWx h1)),
      TrackD.toC pq.2, hown _ (Or.inr (hWy h2)), hchart pq hpΓ⟩
  refine ⟨Γr, Z, fun pq hpq => (hΓr pq hpq).1, ?_, ?_, ?_⟩
  ·
    have hsub : Γ \ Γr ⊆ (Γ \ good) ∪
        (((Sx ×ˢ Sy) \ (W.sources i ×ˢ W.targets i)) ∪
          ((W.sources i ×ˢ W.targets i).filter (fun pq =>
            W.owner i pq.2 ∉ L.lists i (W.owner i pq.1)))) := by
      intro pq hpq
      obtain ⟨hpΓ, hnot⟩ := Finset.mem_sdiff.mp hpq
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_product, Finset.mem_filter]
      by_cases hg : pq ∈ good
      · by_cases hw : pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i
        · right; right
          refine ⟨hw, fun hl => hnot ?_⟩
          exact Finset.mem_filter.mpr ⟨hg, hw.1, hw.2, hl⟩
        · right; left
          have hpS := Finset.mem_product.mp (hΓ hpΓ)
          exact ⟨hpS, hw⟩
      · left; exact ⟨hpΓ, hg⟩
    have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hc' := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast at hc'
    have hW6 := mul_le_mul_of_nonneg_left hWcard (by positivity : (0 : ℝ) ≤ ρ / 6)
    have e1 : ρ / 6 * (((W.sources i).card : ℝ) * (W.targets i).card) =
        ρ / 6 * ((W.sources i).card : ℝ) * (W.targets i).card := by ring
    have e2 : ρ / 6 * ((Sx.card : ℝ) * Sy.card) = ρ / 6 * (Sx.card : ℝ) * Sy.card := by ring
    have e3 : ρ / 2 * (Sx.card : ℝ) * Sy.card =
        ρ / 6 * (Sx.card : ℝ) * Sy.card + ρ / 6 * (Sx.card : ℝ) * Sy.card +
          ρ / 6 * (Sx.card : ℝ) * Sy.card := by ring
    rw [e3]
    linarith [hgloss, homit, hlist]
  · intro pq hpq
    obtain ⟨hpΓ, h1, h2, h3, hg⟩ := hΓr pq hpq
    obtain ⟨hirr, hdim⟩ := (hmass i₀).1 (Z pq) (hchartImg pq hpq)
    refine ⟨hirr, hdim, ?_, ?_⟩
    · apply common_image_subvariety_envelope i₀ Γ Lg (Z pq)
      intro G hG hv
      exact hgimg pq hg G ⟨hG, hv⟩
    · exact common_label_mem_product_image i₀ _ _ pq.1 pq.2
        (hown _ (Or.inl (hWx h1)))
        (hown _ (Or.inr (hWy h2))) (hchart pq hpΓ)
  · intro Γ'' hΓ''
    have hsubW : Γ'' ⊆ W.sources i ×ˢ W.targets i := by
      intro pq hpq
      obtain ⟨_, h1, h2, _, _⟩ := hΓr pq (hΓ'' hpq)
      exact Finset.mem_product.mpr ⟨h1, h2⟩
    have hb := (hmass i₀).2 Γ'' hsubW (fun pq hpq => (hΓr pq (hΓ'' hpq)).2.2.2.1)
      (fun pq hpq => hchart pq (hΓr pq (hΓ'' hpq)).1) (Γ''.image Z)
    have hfilt : Γ''.filter (fun pq =>
        commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2) ∈ Γ''.image Z) = Γ'' := by
      apply Finset.filter_true_of_mem
      intro pq hpq
      exact Finset.mem_image_of_mem Z hpq
    rw [hfilt] at hb
    have hdegJ : (∑ Z' ∈ (commonChartImages W L i i₀).filter (fun Z' => Z' ∈ Γ''.image Z),
        (Z'.degree : ℝ)) ≤ ((AffineFamily.degree (Γ''.image Z) : ℚ) : ℝ) := by
      rw [AffineFamily.degree, Rat.cast_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro Z' hZ'
        exact (Finset.mem_filter.mp hZ').2
      · intro Z' hZ' _
        obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hZ'
        have hirr := ((hmass i₀).1 (Z pq) (hchartImg pq (hΓ'' hpq))).1
        have := AffineVariety.one_le_degree (Z pq) hirr.ne_top
        exact_mod_cast (show (0 : ℚ) ≤ (Z pq).degree by linarith)
    have hdeg0 : (0 : ℝ) ≤ ((AffineFamily.degree (Γ''.image Z) : ℚ) : ℝ) := by
      rw [AffineFamily.degree, Rat.cast_sum]
      apply Finset.sum_nonneg
      intro Z' hZ'
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hZ'
      have hirr := ((hmass i₀).1 (Z pq) (hchartImg pq (hΓ'' hpq))).1
      have := AffineVariety.one_le_degree (Z pq) hirr.ne_top
      exact_mod_cast (show (0 : ℚ) ≤ (Z pq).degree by linarith)
    have hlower : commonEqualDimLower M i j = (commonCarrierScale M (j + 1) i) ^ 2 := by
      unfold commonEqualDimLower commonCarrierScale
      rw [if_neg (show ¬ j = 0 by omega)]
    have he : 0 < commonCarrierScale M (j + 1) i := by
      unfold commonCarrierScale TrackD.eScale
      apply Finset.prod_pos
      intro a _
      unfold TrackD.cutScale TrackD.testDeg
      exact mul_pos (regime.B_pos i) (Real.exp_pos _)
    rw [hlower]
    set e := commonCarrierScale M (j + 1) i
    have hexp : Real.exp (-θ * M.s i) * Real.exp (θ * M.s i) = 1 := by
      rw [← Real.exp_add, show -θ * M.s i + θ * M.s i = 0 by ring, Real.exp_zero]
    have hstep : (Γ''.card : ℝ) ≤ Real.exp (θ * M.s i) *
        (((W.sources i).card : ℝ) * (W.targets i).card / e ^ 2) *
        ((AffineFamily.degree (Γ''.image Z) : ℚ) : ℝ) := by
      refine hb.trans (mul_le_mul_of_nonneg_left hdegJ ?_)
      exact mul_nonneg (Real.exp_pos _).le
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
    have he2 : 0 < e ^ 2 := pow_pos he 2
    set w : ℝ := ((W.sources i).card : ℝ) * (W.targets i).card with hwdef
    set D : ℝ := ((AffineFamily.degree (Γ''.image Z) : ℚ) : ℝ) with hDdef
    calc e ^ 2 * Real.exp (-θ * M.s i) * (Γ''.card : ℝ)
        ≤ e ^ 2 * Real.exp (-θ * M.s i) * (Real.exp (θ * M.s i) * (w / e ^ 2) * D) :=
          mul_le_mul_of_nonneg_left hstep (mul_nonneg (sq_nonneg e) (Real.exp_pos _).le)
      _ = (Real.exp (-θ * M.s i) * Real.exp (θ * M.s i)) * w * D * (e ^ 2 / e ^ 2) := by
          ring
      _ = w * D := by rw [hexp, div_self he2.ne']; ring
      _ ≤ (Sx.card : ℝ) * Sy.card * D := mul_le_mul_of_nonneg_right hWcard hdeg0
theorem common_label_image_certificate_hypersurface {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T) (hd : 1 < d) (τ : ℝ)
    (hτ : M.b ⟨0, by omega⟩ < τ ∧ τ < M.b ⟨1, hd⟩) :
    ∀ θ : ℝ, 0 < θ → ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)),
        Γ ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) →
        (∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) →
        ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) *
          (TrackD.poolPts (T.targets i)).card ≤ Γ.card →
        ∃ (Γr : Finset (RPoint d × RPoint d)) (Z : RPoint d × RPoint d → AffineVariety (d + d)),
          CommonImageCertificate M 0 θ ρ i i₀
            ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ Γ Γr Z := by
  intro θ hθ ρ hρ
  have hd3 := regime.dimension_ge_three
  set β := M.b ⟨0, by omega⟩ with hβdef
  set γ := M.b ⟨1, hd⟩ with hγdef
  have hβ1 : -1 ≤ β := common_profile_time_lower M _
  have hplat : ∀ t : ℝ, β < t → t < γ →
      TrackD.OnPlateau M.b 1 (min (t - β) (γ - t)) t := by
    intro t ht1 ht2 a
    constructor
    · intro ha
      have hab : M.b a ≤ β := M.sorted (show a ≤ (⟨0, by omega⟩ : Fin d) from
        Nat.lt_succ_iff.mp ha)
      have := min_le_left (t - β) (γ - t)
      linarith
    · intro ha
      have hab : γ ≤ M.b a := M.sorted (show (⟨1, hd⟩ : Fin d) ≤ a from ha)
      have := min_le_right (t - β) (γ - t)
      linarith
  set τph := (β + τ) / 2 with hτphdef
  have hτph1 : β < τph := by rw [hτphdef]; linarith [hτ.1]
  have hτph2 : τph < γ := by rw [hτphdef]; linarith [hτ.1, hτ.2]
  obtain ⟨W⟩ := selected_common_physical_retention T M 1 hd τph
    (min (τph - β) (γ - τph)) (by linarith) (lt_min (by linarith) (by linarith))
    (hplat τph hτph1 hτph2)
  have hρ6 : 0 < ρ / 6 := by positivity
  have htest := common_graph_complete_images T M 1 hd τph W τ
    (min (τ - β) (γ - τ)) (by linarith [hτ.1]) (lt_min (by linarith [hτ.1]) (by linarith [hτ.2]))
    (hplat τ hτ.1 hτ.2) (ρ / 6) hρ6 1 le_rfl
  have hBlarge : ∀ᶠ i in atTop, (12 / ρ) ^ 4 ≤ regime.B i :=
    regime.B_tendsto.eventually_ge_atTop _
  filter_upwards [htest, common_retained_pair_omissions W (ρ / 6) hρ6,
    wide_regime_flat_cap regime, common_retained_mass_lower W (1 / 12) (by norm_num),
    selected_common_carrier_budgets W (by omega) θ hθ, hBlarge]
    with i hpt homit hcap hmassLow hbud hBi
  intro i₀ Γ hΓ hchart hdense
  have hB : TrackD.cfgB (regime.P i) = regime.B i := by
    simp [TrackD.cfgB, Regime.B, Regime.N]
  have hN : TrackD.cfgN (regime.P i) = regime.N i := by
    simp [TrackD.cfgN, Regime.N]
  obtain ⟨hpureX, hpureY, hSX, hTY, _⟩ := common_retained_carrier_structure W (by omega) i
  obtain ⟨Lp, _, hLloss, hLtr⟩ := TrackD.generic_depth_transverse_pruning (regime.P i)
    (1 / 3) hcap (d - 1) (d - 1) (by omega) (by omega) (W.sourceCarriers i)
    (W.targetCarriers i) (W.sourceAssigned i) (W.targetAssigned i)
    (fun X hX => hpureX X hX) (fun Y hY => hpureY Y hY) hSX hTY
  set Lg := ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ with hLgdef
  let 𝒢 : Set (TrackD.PairPoly d) := {G | G.totalDegree ≤ Lg ∧ ∀ pq ∈ Γ,
    MvPolynomial.eval (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) G = 0}
  have htd0 : 0 ≤ TrackD.testDeg (regime.B i) (M.s i) τ := by
    unfold TrackD.testDeg; exact (mul_pos (regime.B_pos i) (Real.exp_pos _)).le
  obtain ⟨hgsub, hgloss, hgimg⟩ := hpt i₀ 𝒢 (by
      intro G hG
      rw [hB, one_mul]
      exact (Nat.cast_le.mpr hG.1).trans (Nat.floor_le htd0))
    Γ hΓ (fun pq hpq => ⟨hchart pq hpq, fun G hG => hG.2 pq hpq⟩)
  set good := commonImageGoodGraph i₀ Γ 𝒢 (W.owner i) with hgooddef
  let Γr := good.filter (fun pq => pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i ∧
    W.owner i pq.2 ∈ Lp (W.owner i pq.1))
  let Z : RPoint d × RPoint d → AffineVariety (d + d) :=
    fun pq => commonLabelCylinder i₀ (W.owner i pq.1)
  set Sx := TrackD.poolPts (T.sources i) with hSxdef
  set Sy := TrackD.poolPts (T.targets i) with hSydef
  have hWx : W.sources i ⊆ Sx := Finset.filter_subset _ _
  have hWy : W.targets i ⊆ Sy := Finset.filter_subset _ _
  have hWxS : ((W.sources i).card : ℝ) ≤ Sx.card := by
    exact_mod_cast Finset.card_le_card hWx
  have hWyS : ((W.targets i).card : ℝ) ≤ Sy.card := by
    exact_mod_cast Finset.card_le_card hWy
  have hWcard : ((W.sources i).card : ℝ) * (W.targets i).card ≤ (Sx.card : ℝ) * Sy.card :=
    mul_le_mul hWxS hWyS (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hown : ∀ x, x ∈ Sx ∨ x ∈ Sy → TrackD.toC x ∈ W.owner i x := by
    intro x hx
    have hx' : ∃ X ∈ T.sources i ∪ T.targets i, x ∈ X.pts := by
      rcases hx with hx | hx
      · rw [hSxdef, TrackD.poolPts, Finset.mem_biUnion] at hx
        obtain ⟨X, hX, h⟩ := hx
        exact ⟨X, Finset.mem_union_left _ hX, h⟩
      · rw [hSydef, TrackD.poolPts, Finset.mem_biUnion] at hx
        obtain ⟨X, hX, h⟩ := hx
        exact ⟨X, Finset.mem_union_right _ hX, h⟩
    obtain ⟨X, hX, hxX⟩ := hx'
    exact (W.supported i X hX x hxX).2
  have hΓr : ∀ pq ∈ Γr, pq ∈ Γ ∧ pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i ∧
      W.owner i pq.2 ∈ Lp (W.owner i pq.1) ∧ pq ∈ good := by
    intro pq hpq
    obtain ⟨hg, h1, h2, h3⟩ := Finset.mem_filter.mp hpq
    exact ⟨hgsub hg, h1, h2, h3, hg⟩
  have himage : ∀ pq ∈ Γr,
      commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2) = Z pq ∧
      (W.owner i pq.1).IsIrreducible ∧ (W.owner i pq.1).dimension = d - 1 ∧
      W.owner i pq.1 ∈ W.sourceCarriers i := by
    intro pq hpq
    obtain ⟨hpΓ, h1, h2, h3, _⟩ := hΓr pq hpq
    set X := W.owner i pq.1 with hXdef
    set Y := W.owner i pq.2 with hYdef
    have hXmem : X ∈ W.sourceCarriers i := Finset.mem_image_of_mem _ h1
    have hYmem : Y ∈ W.targetCarriers i := Finset.mem_image_of_mem _ h2
    obtain ⟨hXirr, hXdim⟩ := hpureX X hXmem
    obtain ⟨hYirr, hYdim⟩ := hpureY Y hYmem
    have hp : TrackD.toC pq.1 ∈ X := hown _ (Or.inl (hWx h1))
    have hq : TrackD.toC pq.2 ∈ Y := hown _ (Or.inr (hWy h2))
    have htr := (hLtr X hXmem Y h3).mono (fun x _ y _ h => h.2)
    obtain ⟨hZirr, hZdim⟩ := common_product_image_geometry i₀ X Y hXirr hYirr
      ⟨_, hp, _, hq, hchart pq hpΓ⟩ htr
    obtain ⟨hCirr, hCdim, _, hCpts, _⟩ := common_label_cylinder i₀ X hXirr
    have hsub : (commonProductImage i₀ X Y).Subvariety (commonLabelCylinder i₀ X) := by
      intro f hf
      let G : TrackD.PairPoly d := MvPolynomial.rename finSumFinEquiv.symm f
      have hG : commonPairEquation G = f := by
        simp only [commonPairEquation, G, MvPolynomial.rename_rename]
        simp
      rw [← hG]
      apply (common_product_image_equation_iff i₀ X Y G).mpr
      intro x hx y hy hi
      have hpt : TrackD.productPoint x (TrackD.dirChart (LinearMap.proj i₀) (y - x)) ∈
          commonLabelCylinder i₀ X := by
        rw [hCpts]
        refine ⟨hx, ?_⟩
        simp only [TrackD.dirChart, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
        exact inv_mul_cancel₀ hi
      have h0 : MvPolynomial.eval
          (TrackD.productPoint x (TrackD.dirChart (LinearMap.proj i₀) (y - x))) f = 0 := hpt f hf
      have heq : TrackD.labelPt i₀ x y ∘ finSumFinEquiv.symm =
          TrackD.productPoint x (TrackD.dirChart (LinearMap.proj i₀) (y - x)) := by
        funext k
        simp only [TrackD.productPoint, TrackD.labelPt, TrackD.dirChart, LinearMap.proj_apply,
          Function.comp_apply]
      simp only [G, MvPolynomial.eval_rename, heq]
      exact h0
    refine ⟨TrackD.irreducible_subvariety_eq_of_pos_dimension_eq _ _ hZirr hCirr hsub
      (by rw [hCdim]; omega) (by rw [hZdim, hCdim, hXdim, hYdim]), hXirr, hXdim, hXmem⟩
  refine ⟨Γr, Z, fun pq hpq => (hΓr pq hpq).1, ?_, ?_, ?_⟩
  ·
    have hsubd : Γ \ Γr ⊆ (Γ \ good) ∪
        (((Sx ×ˢ Sy) \ (W.sources i ×ˢ W.targets i)) ∪
          ((W.sources i ×ˢ W.targets i).filter (fun pq =>
            W.owner i pq.2 ∉ Lp (W.owner i pq.1)))) := by
      intro pq hpq
      obtain ⟨hpΓ, hnot⟩ := Finset.mem_sdiff.mp hpq
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_product, Finset.mem_filter]
      by_cases hg : pq ∈ good
      · by_cases hw : pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i
        · right; right
          refine ⟨hw, fun hl => hnot ?_⟩
          exact Finset.mem_filter.mpr ⟨hg, hw.1, hw.2, hl⟩
        · right; left
          exact ⟨Finset.mem_product.mp (hΓ hpΓ), hw⟩
      · left; exact ⟨hpΓ, hg⟩
    have hc := (Finset.card_le_card hsubd).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hc' := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast at hc'
    have hout := common_pairs_outside_lists_card W Lp i
    have hmassX := common_owner_family_mass (W.sources i) (W.owner i)
    have hmassY := common_owner_family_mass (W.targets i) (W.owner i)
    have hLloss' : commonDiscardedProductMass W Lp i ≤
        regime.N i * regime.B i ^ (-(1 / 3 : ℝ)) *
          (((W.sources i).card : ℝ) + (W.targets i).card) := by
      have h := hLloss
      rw [hB, hN] at h
      unfold commonDiscardedProductMass
      have e1 : TrackD.famMass (W.sourceCarriers i) (W.sourceAssigned i) =
          ((W.sources i).card : ℝ) := hmassX
      have e2 : TrackD.famMass (W.targetCarriers i) (W.targetAssigned i) =
          ((W.targets i).card : ℝ) := hmassY
      rw [e1, e2] at h
      exact h
    have hNpos := regime.N_pos i
    have hBpos := regime.B_pos i
    have hs := common_pool_width_le_logB M i
    have hlogB : 4 * Real.log (12 / ρ) ≤ Real.log (regime.B i) := by
      have := Real.log_le_log (by positivity) hBi
      rwa [Real.log_pow] at this
    have hrp : regime.B i ^ (-(1 / 3 : ℝ)) = Real.exp (-(1 / 3) * Real.log (regime.B i)) := by
      rw [Real.rpow_def_of_pos hBpos]; ring_nf
    have hkey : regime.N i * regime.B i ^ (-(1 / 3 : ℝ)) ≤
        (ρ / 12) * (regime.N i * Real.exp (-(1 / 12) * M.s i)) := by
      rw [hrp]
      have h1 : Real.exp (-(1 / 3) * Real.log (regime.B i)) ≤
          (ρ / 12) * Real.exp (-(1 / 12) * Real.log (regime.B i)) := by
        have h12 : Real.exp (-(1 / 4) * Real.log (regime.B i)) ≤ ρ / 12 := by
          calc Real.exp (-(1 / 4) * Real.log (regime.B i))
              ≤ Real.exp (-(1 / 4) * (4 * Real.log (12 / ρ))) :=
                Real.exp_le_exp.mpr (by nlinarith)
            _ = ρ / 12 := by
                rw [show -(1 / 4) * (4 * Real.log (12 / ρ)) = -Real.log (12 / ρ) by ring,
                  Real.exp_neg, Real.exp_log (by positivity)]
                field_simp
        calc Real.exp (-(1 / 3) * Real.log (regime.B i))
            = Real.exp (-(1 / 4) * Real.log (regime.B i)) *
                Real.exp (-(1 / 12) * Real.log (regime.B i)) := by
              rw [← Real.exp_add]; ring_nf
          _ ≤ (ρ / 12) * Real.exp (-(1 / 12) * Real.log (regime.B i)) :=
              mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
      have h2 : Real.exp (-(1 / 12) * Real.log (regime.B i)) ≤
          Real.exp (-(1 / 12) * M.s i) := Real.exp_le_exp.mpr (by nlinarith)
      calc regime.N i * Real.exp (-(1 / 3) * Real.log (regime.B i))
          ≤ regime.N i * ((ρ / 12) * Real.exp (-(1 / 12) * Real.log (regime.B i))) :=
            mul_le_mul_of_nonneg_left h1 hNpos.le
        _ ≤ regime.N i * ((ρ / 12) * Real.exp (-(1 / 12) * M.s i)) := by gcongr
        _ = _ := by ring
    obtain ⟨hlowX, hlowY⟩ := hmassLow
    have hSxl : regime.N i * Real.exp (-(1 / 12) * M.s i) ≤ Sx.card := hlowX.trans hWxS
    have hSyl : regime.N i * Real.exp (-(1 / 12) * M.s i) ≤ Sy.card := hlowY.trans hWyS
    have hfin : regime.N i * regime.B i ^ (-(1 / 3 : ℝ)) *
        (((W.sources i).card : ℝ) + (W.targets i).card) ≤
        ρ / 6 * (Sx.card : ℝ) * Sy.card := by
      have hρ12 : (0 : ℝ) ≤ ρ / 12 := by linarith
      have a1 : regime.N i * regime.B i ^ (-(1 / 3 : ℝ)) ≤ (ρ / 12) * Sy.card :=
        hkey.trans (mul_le_mul_of_nonneg_left hSyl hρ12)
      have a2 : regime.N i * regime.B i ^ (-(1 / 3 : ℝ)) ≤ (ρ / 12) * Sx.card :=
        hkey.trans (mul_le_mul_of_nonneg_left hSxl hρ12)
      have b1 := mul_le_mul a1 hWxS (Nat.cast_nonneg _)
        (mul_nonneg hρ12 (Nat.cast_nonneg _))
      have b2 := mul_le_mul a2 hWyS (Nat.cast_nonneg _)
        (mul_nonneg hρ12 (Nat.cast_nonneg _))
      calc regime.N i * regime.B i ^ (-(1 / 3 : ℝ)) *
            (((W.sources i).card : ℝ) + (W.targets i).card)
          = regime.N i * regime.B i ^ (-(1 / 3 : ℝ)) * ((W.sources i).card : ℝ) +
            regime.N i * regime.B i ^ (-(1 / 3 : ℝ)) * (W.targets i).card := by ring
        _ ≤ (ρ / 12) * Sy.card * Sx.card + (ρ / 12) * Sx.card * Sy.card := add_le_add b1 b2
        _ = ρ / 6 * (Sx.card : ℝ) * Sy.card := by ring
    have e3 : ρ / 2 * (Sx.card : ℝ) * Sy.card =
        ρ / 6 * (Sx.card : ℝ) * Sy.card + ρ / 6 * (Sx.card : ℝ) * Sy.card +
          ρ / 6 * (Sx.card : ℝ) * Sy.card := by ring
    rw [e3]
    linarith [hgloss, homit, hout, hLloss', hfin]
  · intro pq hpq
    obtain ⟨hpΓ, h1, h2, h3, hg⟩ := hΓr pq hpq
    obtain ⟨hZeq, hXirr, hXdim, _⟩ := himage pq hpq
    obtain ⟨hCirr, hCdim, _, _, _⟩ := common_label_cylinder i₀ (W.owner i pq.1) hXirr
    refine ⟨hCirr, by rw [hCdim, hXdim]; omega, ?_, ?_⟩
    · apply common_image_subvariety_envelope i₀ Γ Lg (Z pq)
      intro G hG hv
      rw [← hZeq]
      exact hgimg pq hg G ⟨hG, hv⟩
    · rw [← hZeq]
      exact common_label_mem_product_image i₀ _ _ pq.1 pq.2
        (hown _ (Or.inl (hWx h1))) (hown _ (Or.inr (hWy h2))) (hchart pq hpΓ)
  · intro Γ'' hΓ''
    set Xs := Γ''.image (fun pq => W.owner i pq.1) with hXsdef
    have hXsC : ∀ X ∈ Xs, X ∈ W.sourceCarriers i ∧ X.IsIrreducible := by
      intro X hX
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨_, hXirr, _, hXmem⟩ := himage pq (hΓ'' hpq)
      exact ⟨hXmem, hXirr⟩
    have himgZ : Γ''.image Z = Xs.image (commonLabelCylinder i₀) := by
      rw [hXsdef, Finset.image_image]
      rfl
    have hinj : Set.InjOn (commonLabelCylinder i₀) (Xs : Set (AffineVariety d)) := by
      intro X hX X' _ hEq
      exact ((common_label_cylinder i₀ X (hXsC X hX).2).2.2.2.2 X' hEq.symm).symm
    have hdegimg : (∑ X ∈ Xs, (X.degree : ℝ)) ≤
        ((AffineFamily.degree (Γ''.image Z) : ℚ) : ℝ) := by
      rw [himgZ, AffineFamily.degree, Finset.sum_image hinj, Rat.cast_sum]
      apply Finset.sum_le_sum
      intro X hX
      exact_mod_cast (common_label_cylinder i₀ X (hXsC X hX).2).2.2.1
    have hdeg0 : (0 : ℝ) ≤ ∑ X ∈ Xs, (X.degree : ℝ) := by
      apply Finset.sum_nonneg
      intro X hX
      have := AffineVariety.one_le_degree X (hXsC X hX).2.ne_top
      exact_mod_cast (show (0 : ℚ) ≤ X.degree by linarith)
    have hfib : ∀ X ∈ Xs, ((Γ''.filter (fun pq => W.owner i pq.1 = X)).card : ℝ) ≤
        ((W.sourceAssigned i X).card : ℝ) * (W.targets i).card := by
      intro X _
      have hsub : Γ''.filter (fun pq => W.owner i pq.1 = X) ⊆
          W.sourceAssigned i X ×ˢ W.targets i := by
        intro pq hpq
        obtain ⟨hpq, hX⟩ := Finset.mem_filter.mp hpq
        obtain ⟨_, h1, h2, _, _⟩ := hΓr pq (hΓ'' hpq)
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, hX⟩, h2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_product] at this
      exact_mod_cast this
    have hsplit : (Γ''.card : ℝ) = ∑ X ∈ Xs,
        ((Γ''.filter (fun pq => W.owner i pq.1 = X)).card : ℝ) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun pq => W.owner i pq.1) (t := Xs)
        (fun pq hpq => Finset.mem_image_of_mem _ hpq)]
      push_cast
      rfl
    set e := commonCarrierScale M 1 i with hedef
    have he : 0 < e := by
      rw [hedef]
      unfold commonCarrierScale TrackD.eScale
      apply Finset.prod_pos
      intro a _
      unfold TrackD.cutScale TrackD.testDeg
      exact mul_pos (regime.B_pos i) (Real.exp_pos _)
    have hlower : commonEqualDimLower M i 0 = e := by
      rw [hedef]
      unfold commonEqualDimLower commonCarrierScale TrackD.eScale
      rw [if_pos (rfl : (0 : ℕ) = 0)]
      have hfilt : (Finset.univ.filter (fun a : Fin d => a.val < 1)) =
          {(⟨0, by omega⟩ : Fin d)} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ha; exact Fin.ext (by show a.val = 0; omega)
        · intro ha; rw [ha]; show (0 : ℕ) < 1; omega
      rw [hfilt, Finset.prod_singleton]
    have hbudX := hbud.2.2.1
    have hsum : (Γ''.card : ℝ) ≤ ((W.sources i).card : ℝ) * (W.targets i).card / e *
        Real.exp (θ * M.s i) * ∑ X ∈ Xs, (X.degree : ℝ) := by
      rw [hsplit, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro X hX
      have h1 := hfib X hX
      have h2 := hbudX X (hXsC X hX).1
      calc ((Γ''.filter (fun pq => W.owner i pq.1 = X)).card : ℝ)
          ≤ ((W.sourceAssigned i X).card : ℝ) * (W.targets i).card := h1
        _ ≤ (((W.sources i).card : ℝ) * (X.degree : ℝ) / e * Real.exp (θ * M.s i)) *
              (W.targets i).card := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        _ = ((W.sources i).card : ℝ) * (W.targets i).card / e *
              Real.exp (θ * M.s i) * (X.degree : ℝ) := by ring
    rw [hlower]
    have hexp : Real.exp (-θ * M.s i) * Real.exp (θ * M.s i) = 1 := by
      rw [← Real.exp_add, show -θ * M.s i + θ * M.s i = 0 by ring, Real.exp_zero]
    set w : ℝ := ((W.sources i).card : ℝ) * (W.targets i).card with hwdef
    set Dg : ℝ := ∑ X ∈ Xs, (X.degree : ℝ) with hDgdef
    calc e * Real.exp (-θ * M.s i) * (Γ''.card : ℝ)
        ≤ e * Real.exp (-θ * M.s i) * (w / e * Real.exp (θ * M.s i) * Dg) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg he.le (Real.exp_pos _).le)
      _ = (Real.exp (-θ * M.s i) * Real.exp (θ * M.s i)) * w * Dg * (e / e) := by ring
      _ = w * Dg := by rw [hexp, div_self he.ne']; ring
      _ ≤ (Sx.card : ℝ) * Sy.card * Dg := mul_le_mul_of_nonneg_right hWcard hdeg0
      _ ≤ (Sx.card : ℝ) * Sy.card * ((AffineFamily.degree (Γ''.image Z) : ℚ) : ℝ) :=
          mul_le_mul_of_nonneg_left hdegimg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
theorem common_label_dense_group {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (j : ℕ) (hj : j + 1 < d) (τ : ℝ)
    (hτ : M.b ⟨j, by omega⟩ < τ ∧ τ < M.b ⟨j + 1, hj⟩) :
    ∀ θ : ℝ, 0 < θ → ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)),
        Γ ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) →
        (∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) →
        ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) *
          (TrackD.poolPts (T.targets i)).card ≤ Γ.card →
        ∃ h : ℕ, 2 * (d - (j + 1)) ≤ h ∧ h ≤ 2 * d ∧
          ∃ Γ' : Finset (RPoint d × RPoint d), Γ' ⊆ Γ ∧
            (ρ / (2 * (2 * d + 1 : ℝ))) * ((TrackD.poolPts (T.sources i)).card : ℝ) *
              (TrackD.poolPts (T.targets i)).card ≤ Γ'.card ∧
            commonLabelPoints i₀ Γ' ⊆
              (AffineFamily.locus (commonLabelGroup i₀ Γ
                ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ h)).points ∧
            (h = 2 * (d - (j + 1)) →
              commonEqualDimLower M i j * Real.exp (-θ * M.s i) ≤
                ((AffineFamily.degree (commonLabelGroup i₀ Γ
                  ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ h) : ℚ) : ℝ)) := by
  intro θ hθ ρ hρ
  have hcert : ∀ᶠ i in atTop,
      ∀ (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)),
        Γ ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) →
        (∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) →
        ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) *
          (TrackD.poolPts (T.targets i)).card ≤ Γ.card →
        ∃ (Γr : Finset (RPoint d × RPoint d)) (Z : RPoint d × RPoint d → AffineVariety (d + d)),
          CommonImageCertificate M j (θ / 2) ρ i i₀
            ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ Γ Γr Z := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      exact common_label_image_certificate_hypersurface T M hj τ hτ (θ / 2) (by positivity) ρ hρ
    · exact common_label_image_certificate_retained T M j hj hj1 τ hτ (θ / 2)
        (by positivity) ρ hρ
  set ρ' : ℝ := ρ / (2 * (2 * d + 1 : ℝ)) with hρ'def
  have hρ' : 0 < ρ' := by positivity
  filter_upwards [hcert, M.width_grows.eventually_ge_atTop ((2 / θ) * Real.log (1 / ρ'))]
    with i hi hs
  intro i₀ Γ hΓ hchart hdense
  obtain ⟨Γr, Z, hZ⟩ := hi i₀ Γ hΓ hchart hdense
  obtain ⟨h, hh1, hh2, Γ', hΓ', hdense', hlabels, hdeg⟩ :=
    common_label_dense_group_of_certificate M j hj (θ / 2) ρ hρ i i₀ _ Γ Γr Z hZ hdense
  refine ⟨h, hh1, hh2, Γ', hΓ', hdense', hlabels, fun heq => ?_⟩
  have hdeg' := hdeg heq
  have hexp : Real.exp (-(θ / 2) * M.s i) ≤ ρ' := by
    calc Real.exp (-(θ / 2) * M.s i)
        ≤ Real.exp (-(θ / 2) * ((2 / θ) * Real.log (1 / ρ'))) := by
          apply Real.exp_le_exp.mpr
          have : 0 < θ / 2 := by positivity
          nlinarith
      _ = ρ' := by
          rw [show -(θ / 2) * ((2 / θ) * Real.log (1 / ρ')) = -Real.log (1 / ρ') by
            field_simp]
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          simp
  have hlower : 0 ≤ commonEqualDimLower M i j := by
    unfold commonEqualDimLower
    split_ifs
    · unfold TrackD.cutScale TrackD.testDeg
      exact (mul_pos (regime.B_pos i) (Real.exp_pos _)).le
    · exact sq_nonneg _
  calc commonEqualDimLower M i j * Real.exp (-θ * M.s i)
      = commonEqualDimLower M i j * Real.exp (-(θ / 2) * M.s i) *
          Real.exp (-(θ / 2) * M.s i) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ commonEqualDimLower M i j * Real.exp (-(θ / 2) * M.s i) * ρ' := by
        apply mul_le_mul_of_nonneg_left hexp
        exact mul_nonneg hlower (Real.exp_pos _).le
    _ ≤ _ := hdeg'
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRankVariant
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem common_rank_envelope_variant {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (j : ℕ) (hj : j + 1 < d) (τ : ℝ)
    (hτ : M.b ⟨j, by omega⟩ < τ ∧ τ < M.b ⟨j + 1, hj⟩) :
    CommonRankVariant M j τ := by
  obtain ⟨c, hc, hrank⟩ := common_label_group_rank d
  refine ⟨c, hc, fun θ hθ ρ hρ => ?_⟩
  filter_upwards [common_label_dense_group T M j hj τ hτ θ hθ ρ hρ] with i hi
  intro i₀ Γ hΓ hchart hdense
  obtain ⟨h, hh1, hh2, Γ', hΓ', hdense', hlabels, hdeg⟩ := hi i₀ Γ hΓ hchart hdense
  set L := ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef]
    exact Nat.le_floor (by
      simpa using common_plateau_test_degree_ge_one M ⟨j, by omega⟩ τ hτ.1 i)
  obtain ⟨hlow, hup⟩ := hrank i₀ Γ L hL h
  refine ⟨h, hh1, hh2, Γ', hΓ', hdense', ?_⟩
  have hpow : 0 ≤ (L : ℝ) ^ h := by positivity
  rcases eq_or_lt_of_le hh1 with heq | hlt
  · left
    refine ⟨heq.symm, ?_⟩
    have hd := hdeg heq.symm
    calc c * commonEqualDimLower M i j * Real.exp (-θ * M.s i) * (L : ℝ) ^ h
        = c * (commonEqualDimLower M i j * Real.exp (-θ * M.s i)) * (L : ℝ) ^ h := by ring
      _ ≤ c * ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) * (L : ℝ) ^ h := by
          gcongr
      _ ≤ _ := hlow
  · right
    refine ⟨hlt, fun E => ?_⟩
    have hu := hup Γ' hlabels E
    have hchoose : (0 : ℝ) ≤ ((E + h).choose h : ℝ) := Nat.cast_nonneg _
    calc c * (commonLabelRank i₀ Γ' E : ℝ) * (L : ℝ) ^ h
        ≤ c * (((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) *
            ((E + h).choose h : ℝ)) * (L : ℝ) ^ h := by gcongr
      _ = (c * ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) * (L : ℝ) ^ h) *
            ((E + h).choose h : ℝ) := by ring
      _ ≤ (commonLabelRank i₀ Γ L : ℝ) * ((E + h).choose h : ℝ) :=
          mul_le_mul_of_nonneg_right hlow hchoose
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.MERankAux
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem common_cutScale_ge_one {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) (i : ℕ)
    (a : Fin d) : 1 ≤ TrackD.cutScale (regime.B i) (M.s i) M.b a := by
  have hb := common_profile_time_lower M a
  have hs := common_pool_width_le_logB M i
  have hB := regime.B_pos i
  unfold TrackD.cutScale TrackD.testDeg
  rw [← Real.exp_log hB, ← Real.exp_add]
  apply Real.one_le_exp
  nlinarith [M.width_pos i]
theorem common_sigma_plateau_eq {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (j : ℕ) (hj : j + 1 < d) (τ : ℝ)
    (hτ : M.b ⟨j, by omega⟩ < τ ∧ τ < M.b ⟨j + 1, hj⟩) (i : ℕ) :
    TrackD.sigma (regime.B i) (M.s i) M.b τ =
      TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
        (TrackD.testDeg (regime.B i) (M.s i) τ) ^ (d - (j + 1)) := by
  classical
  have hspos := M.width_pos i
  have hBnn := (regime.B_pos i).le
  have hfactor : ∀ a : Fin d,
      min (TrackD.testDeg (regime.B i) (M.s i) τ)
        (TrackD.cutScale (regime.B i) (M.s i) M.b a) =
        (if a.val < j + 1 then TrackD.cutScale (regime.B i) (M.s i) M.b a
         else TrackD.testDeg (regime.B i) (M.s i) τ) := by
    intro a
    by_cases ha : a.val < j + 1
    · rw [if_pos ha]
      apply min_eq_right
      have hval : a.val ≤ j := by omega
      have hle : M.b a ≤ M.b ⟨j, by omega⟩ :=
        M.sorted (Fin.le_def.mpr hval)
      exact TrackD.RankCore.testDeg_mono hBnn hspos.le
        (le_trans hle hτ.1.le)
    · rw [if_neg ha]
      apply min_eq_left
      have hval : j + 1 ≤ a.val := by omega
      have hle : M.b ⟨j + 1, hj⟩ ≤ M.b a :=
        M.sorted (Fin.le_def.mpr hval)
      exact TrackD.RankCore.testDeg_mono hBnn hspos.le
        (le_trans hτ.2.le hle)
  unfold TrackD.sigma TrackD.eScale
  simp_rw [hfactor]
  rw [Finset.prod_ite]
  congr 1
  have hcard : (Finset.univ.filter (fun x : Fin d => ¬ x.val < j + 1)).card =
      d - (j + 1) := by
    have hcomp : Finset.univ.filter (fun x : Fin d => ¬ x.val < j + 1) =
        Finset.univ.filter (fun x : Fin d => j + 1 ≤ x.val) := by
      apply Finset.filter_congr
      intro a _
      exact Nat.not_lt
    rw [hcomp]
    exact TrackD.RankCore.card_after (j + 1) (by omega)
  rw [Finset.prod_const, hcard]
theorem common_floor_ge_half {T : ℝ} (hT : 1 ≤ T) :
    T / 2 ≤ (⌊T⌋₊ : ℝ) := by
  have hT0 : 0 ≤ T := le_trans zero_le_one hT
  by_cases h2 : 2 ≤ T
  · have hfl : T - 1 ≤ (⌊T⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one T
      linarith
    linarith
  · push Not at h2
    have hfl1 : (1 : ℝ) ≤ (⌊T⌋₊ : ℝ) := by
      have h1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using hT)
      exact_mod_cast h1
    linarith
private theorem choose_succ_mul (E h : ℕ) :
    (E + (h + 1)).choose (h + 1) * (h + 1) =
      (E + h).choose h * (E + h + 1) := by
  have h1 : h ≤ E + h := Nat.le_add_left _ _
  have h2 : h + 1 ≤ E + (h + 1) := Nat.le_add_left _ _
  have hsub1 : (E + h) - h = E := by omega
  have hsub2 : (E + (h + 1)) - (h + 1) = E := by omega
  have e1 : (E + h).choose h * (Nat.factorial h * Nat.factorial E) =
      Nat.factorial (E + h) := by
    have e := Nat.choose_eq_factorial_div_factorial h1
    rw [hsub1] at e
    have dvd : Nat.factorial h * Nat.factorial E ∣ Nat.factorial (E + h) := by
      have := Nat.factorial_mul_factorial_dvd_factorial h1
      rwa [hsub1] at this
    rw [e]
    exact Nat.div_mul_cancel dvd
  have e2 : (E + (h + 1)).choose (h + 1) *
      (Nat.factorial (h + 1) * Nat.factorial E) =
      Nat.factorial (E + (h + 1)) := by
    have e := Nat.choose_eq_factorial_div_factorial h2
    rw [hsub2] at e
    have dvd : Nat.factorial (h + 1) * Nat.factorial E ∣ Nat.factorial (E + (h + 1)) := by
      have := Nat.factorial_mul_factorial_dvd_factorial h2
      rwa [hsub2] at this
    rw [e]
    exact Nat.div_mul_cancel dvd
  have f1 : Nat.factorial (E + (h + 1)) = (E + h + 1) * Nat.factorial (E + h) := by
    have heq : E + (h + 1) = (E + h) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  have f2 : Nat.factorial (h + 1) = (h + 1) * Nat.factorial h := Nat.factorial_succ _
  have hC1pos : 0 < Nat.factorial h * Nat.factorial E :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hEq : (E + (h + 1)).choose (h + 1) * (h + 1) * (Nat.factorial h * Nat.factorial E) =
      (E + h).choose h * (E + h + 1) * (Nat.factorial h * Nat.factorial E) := by
    calc (E + (h + 1)).choose (h + 1) * (h + 1) * (Nat.factorial h * Nat.factorial E)
        = (E + (h + 1)).choose (h + 1) * ((h + 1) * (Nat.factorial h * Nat.factorial E)) := by
          ring
      _ = (E + (h + 1)).choose (h + 1) * (Nat.factorial (h + 1) * Nat.factorial E) := by
          rw [f2]; ring
      _ = Nat.factorial (E + (h + 1)) := e2
      _ = (E + h + 1) * Nat.factorial (E + h) := f1
      _ = (E + h + 1) * ((E + h).choose h * (Nat.factorial h * Nat.factorial E)) := by
          rw [← e1]
      _ = (E + h).choose h * (E + h + 1) * (Nat.factorial h * Nat.factorial E) := by
          ring
  exact Nat.mul_right_cancel hC1pos hEq
theorem common_choose_le_pow (E h : ℕ) :
    ((E + h).choose h : ℝ) ≤ ((E + 1 : ℕ) : ℝ) ^ h := by
  classical
  induction h generalizing E with
  | zero => simp
  | succ h ih =>
    have hnat : (E + (h + 1)).choose (h + 1) * (h + 1) =
        (E + h).choose h * (E + h + 1) := choose_succ_mul E h
    have hratio : ((((E + (h + 1)).choose (h + 1) : ℕ)) : ℝ) =
        ((((E + h).choose h : ℕ)) : ℝ) * (((E + h + 1 : ℕ)) : ℝ) /
          (((h + 1 : ℕ)) : ℝ) := by
      have hnatR : ((((E + (h + 1)).choose (h + 1) : ℕ)) : ℝ) *
          ((((h + 1 : ℕ))) : ℝ) =
          ((((E + h).choose h : ℕ)) : ℝ) * ((((E + h + 1 : ℕ))) : ℝ) := by
        exact_mod_cast hnat
      have hpos : (0 : ℝ) < ((((h + 1 : ℕ))) : ℝ) := by positivity
      rw [eq_div_iff hpos.ne']
      linarith [hnatR]
    have hle : ((((E + h + 1 : ℕ))) : ℝ) / ((((h + 1 : ℕ))) : ℝ) ≤
        ((((E + 1 : ℕ))) : ℝ) := by
      have hpos : (0 : ℝ) < ((((h + 1 : ℕ))) : ℝ) := by positivity
      rw [div_le_iff₀ hpos]
      have hexpand : ((((E + 1 : ℕ))) : ℝ) * ((((h + 1 : ℕ))) : ℝ) =
          ((E : ℕ) : ℝ) * ((h : ℕ) : ℝ) + ((h : ℕ) : ℝ) + ((E : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      have hcast : ((((E + h + 1 : ℕ))) : ℝ) =
          ((E : ℕ) : ℝ) + ((h : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      have hEi : (0 : ℝ) ≤ ((E : ℕ) : ℝ) * ((h : ℕ) : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [hcast, hexpand]
      linarith
    calc ((((E + (h + 1)).choose (h + 1) : ℕ)) : ℝ)
        = ((((E + h).choose h : ℕ)) : ℝ) * (((E + h + 1 : ℕ)) : ℝ) /
            (((h + 1 : ℕ)) : ℝ) := hratio
      _ = ((((E + h).choose h : ℕ)) : ℝ) *
          (((((E + h + 1 : ℕ))) : ℝ) / ((((h + 1 : ℕ))) : ℝ)) := by ring
      _ ≤ ((E + 1 : ℕ) : ℝ) ^ h * (((E + 1 : ℕ))) :=
        mul_le_mul (ih E) hle (by positivity) (by positivity)
      _ = ((E + 1 : ℕ) : ℝ) ^ (h + 1) := by ring
theorem common_absorb_eventually {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ i in atTop, C ≤ Real.exp (ε * M.s i) := by
  obtain ⟨s₀, hs₀⟩ := TrackD.RankCore.absorb_constant hC hε
  filter_upwards [M.width_grows.eventually_ge_atTop s₀] with i hi
  exact hs₀ _ hi
theorem commonLabelRank_zero_ge_one (d : ℕ) (i₀ : Fin d)
    (Γ : Finset (RPoint d × RPoint d)) (hne : Γ.Nonempty) :
    1 ≤ commonLabelRank i₀ Γ 0 := by
  classical
  let S : Set (Fin d ⊕ Fin d → ℂ) :=
    (fun pq : RPoint d × RPoint d =>
      TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) '' (Γ : Set (RPoint d × RPoint d))
  have hRank : commonLabelRank i₀ Γ 0 = restrictionRank S 0 := rfl
  rw [hRank]
  have hneS : S.Nonempty := by
    obtain ⟨pq, hpq⟩ := hne
    exact ⟨_, Set.mem_image_of_mem _ (Finset.mem_coe.mpr hpq)⟩
  obtain ⟨z0, hz0⟩ := hneS
  let p0 : MvPolynomial.restrictTotalDegree (Fin d ⊕ Fin d) ℂ 0 :=
    ⟨MvPolynomial.C 1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)⟩
  have himg : restrictionMap S 0 p0 ≠ 0 := by
    intro h0
    have h0z := congrFun h0 ⟨z0, hz0⟩
    have h1 : (1 : ℂ) = 0 := by simpa [restrictionMap, p0] using h0z
    exact one_ne_zero h1
  have hmem : restrictionMap S 0 p0 ∈ LinearMap.range (restrictionMap S 0) :=
    LinearMap.mem_range_self _ _
  have hpos : 0 < Module.finrank ℂ (LinearMap.range (restrictionMap S 0)) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨_, hmem⟩, ?_⟩
    intro hzero
    apply himg
    have hval := congrArg Subtype.val hzero
    simpa using hval
  unfold restrictionRank
  omega
theorem common_rank_equal_dim_final
    (lower T L : ℝ) (h : ℕ) (c θ s target rank : ℝ)
    (hlower_pos : 0 < lower) (hTpos : 0 < T)
    (hLge : T / 2 ≤ L)
    (htarg : target ≤ lower * T ^ h)
    (hlow : c * lower * Real.exp (-(θ / 2) * s) * L ^ h ≤ rank)
    (hcpos : 0 < c)
    (habs : 4 ^ h / c ≤ Real.exp ((θ / 2) * s)) :
    target * Real.exp (-θ * s) ≤ rank := by
  have hTnn : (0 : ℝ) ≤ T := hTpos.le
  have hLnn : (0 : ℝ) ≤ L := le_trans (by positivity) hLge
  have hexp_half : Real.exp (-(θ / 2) * s) * Real.exp (-(θ / 2) * s) =
      Real.exp (-θ * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2h : (2 : ℝ) ^ h ≤ 4 ^ h :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  have hpos4 : (0 : ℝ) < (4 : ℝ) ^ h := by positivity
  have hposE : (0 : ℝ) < Real.exp ((θ / 2) * s) := Real.exp_pos _
  have hpowL : (T / 2) ^ h ≤ L ^ h :=
    pow_le_pow_left₀ (by positivity) hLge _
  have hdiv : (T / 2) ^ h = T ^ h / 2 ^ h := div_pow _ _ _
  have hle : (1 : ℝ) / Real.exp ((θ / 2) * s) ≤ c / 4 ^ h := by
    rw [div_le_div_iff₀ hposE hpos4]
    have h2 : (4 : ℝ) ^ h ≤ Real.exp ((θ / 2) * s) * c := by
      rw [div_le_iff₀ hcpos] at habs
      linarith [habs]
    calc 1 * (4 : ℝ) ^ h = (4 : ℝ) ^ h := one_mul _
      _ ≤ Real.exp ((θ / 2) * s) * c := h2
      _ = c * Real.exp ((θ / 2) * s) := mul_comm _ _
  have hle2 : (1 : ℝ) / Real.exp ((θ / 2) * s) ≤ c / 2 ^ h := by
    calc 1 / Real.exp ((θ / 2) * s) ≤ c / 4 ^ h := hle
      _ ≤ c / 2 ^ h := by gcongr
  have hexp_neg : Real.exp (-(θ / 2) * s) = 1 / Real.exp ((θ / 2) * s) := by
    simp [neg_mul, Real.exp_neg]
  have hc2 : Real.exp (-(θ / 2) * s) ≤ c / 2 ^ h := by
    rw [hexp_neg]
    exact hle2
  have hnn : (0 : ℝ) ≤ lower * T ^ h := by positivity
  have hexp_nonneg : (0 : ℝ) ≤ Real.exp (-(θ / 2) * s) := Real.exp_nonneg _
  have hpow_eq : (T / 2) ^ h = T ^ h / 2 ^ h := div_pow _ _ _
  calc target * Real.exp (-θ * s)
      ≤ lower * T ^ h * Real.exp (-θ * s) :=
        mul_le_mul_of_nonneg_right htarg (Real.exp_nonneg _)
    _ = lower * T ^ h * (Real.exp (-(θ / 2) * s) * Real.exp (-(θ / 2) * s)) := by
        rw [hexp_half]
    _ ≤ lower * T ^ h * (c / 2 ^ h * Real.exp (-(θ / 2) * s)) := by
        apply mul_le_mul_of_nonneg_left _ hnn
        apply mul_le_mul_of_nonneg_right hc2 hexp_nonneg
    _ = c * lower * Real.exp (-(θ / 2) * s) * (T ^ h / 2 ^ h) := by
        ring
    _ = c * lower * Real.exp (-(θ / 2) * s) * (T / 2) ^ h := by
        rw [hpow_eq]
    _ ≤ c * lower * Real.exp (-(θ / 2) * s) * L ^ h := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hpowL
    _ ≤ rank := hlow
theorem common_rank_borrow_ge_one
    (T T' L : ℝ) (E h k : ℕ) (d : ℕ) (c θ s κ target target' rank rank' : ℝ)
    (hTpos : 0 < T) (hT'pos : 0 < T') (hTge1 : 1 ≤ T) (hT'ge1 : 1 ≤ T')
    (hLge : T / 2 ≤ L) (hE1le : ((E + 1 : ℕ) : ℝ) ≤ 2 * T')
    (hTle : T' ≤ T) (hkh : 2 * k + 1 ≤ h) (hd2 : h ≤ 2 * d)
    (hchoose : ((E + h).choose h : ℝ) ≤ ((E + 1 : ℕ) : ℝ) ^ h)
    (hborrow : c * rank' * L ^ h ≤ rank * ((E + h).choose h : ℝ))
    (hprev : target' * Real.exp (-(θ / 4) * s) ≤ rank')
    (htarg_growth : target ≤ target' * (T / T') ^ (2 * k + 1) * Real.exp (2 * d * κ * s))
    (hcpos : 0 < c)
    (habs : 4 ^ h / c ≤ Real.exp ((3 * θ / 4 - 2 * d * κ) * s))
    (htarget_nn : 0 ≤ target') (hrank_nn : 0 ≤ rank')
    (hTnn' : 0 ≤ target) :
    target * Real.exp (-θ * s) ≤ rank := by
  have hTnn : (0 : ℝ) ≤ T := hTpos.le
  have hT'nn : (0 : ℝ) ≤ T' := hT'pos.le
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hLge
  have hCpos : (0 : ℝ) < ((E + h).choose h : ℝ) := by
    have hposNat : 0 < (E + h).choose h := Nat.choose_pos (Nat.le_add_left _ _)
    exact_mod_cast hposNat
  have hTTpos : (0 : ℝ) < T / T' := div_pos hTpos hT'pos
  have hTTge1 : (1 : ℝ) ≤ T / T' := (le_div_iff₀ hT'pos).mpr (by simpa using hTle)
  have hpowTT : (T / T') ^ (2 * k + 1) ≤ (T / T') ^ h :=
    pow_le_pow_right₀ hTTge1 hkh
  have hE1pow : (((E + 1 : ℕ) : ℝ) ^ h) ≤ (2 * T') ^ h :=
    pow_le_pow_left₀ (by positivity) hE1le _
  have hCup : ((E + h).choose h : ℝ) ≤ (2 * T') ^ h :=
    hchoose.trans hE1pow
  have hpowL : (T / 2) ^ h ≤ L ^ h :=
    pow_le_pow_left₀ (by positivity) hLge _
  have hdivL : (T / 2) ^ h = T ^ h / 2 ^ h := div_pow _ _ _
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  have hpos4 : (0 : ℝ) < (4 : ℝ) ^ h := by positivity
  have h2h : (2 : ℝ) ^ h ≤ 4 ^ h :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h44 : (2 : ℝ) ^ h * 2 ^ h = 4 ^ h := by
    have h42 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h42, mul_pow]
  have hexp_add1 : Real.exp (-(θ / 4) * s) * Real.exp ((3 * θ / 4 - 2 * d * κ) * s) =
      Real.exp ((θ / 2 - 2 * d * κ) * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_add2 : Real.exp ((θ / 2 - 2 * d * κ) * s) * Real.exp ((2 * d * κ) * s) =
      Real.exp ((θ / 2) * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_split : Real.exp (-θ * s) =
      Real.exp (-(θ / 4) * s) * (Real.exp (-(θ / 4) * s) *
        (Real.exp (-(θ / 4) * s) * Real.exp (-(θ / 4) * s))) := by
    have h4 : (-θ : ℝ) * s = (-(θ / 4) * s) + (-(θ / 4) * s + (-(θ / 4) * s + -(θ / 4) * s)) := by
      ring
    rw [h4, Real.exp_add, Real.exp_add, Real.exp_add]
  have hCpos' : (0 : ℝ) < ((E + h).choose h : ℝ) := hCpos
  have hLpos'' : (0 : ℝ) < L := hLpos
  have hexp4_pos : (0 : ℝ) < Real.exp (-(θ / 4) * s) := Real.exp_pos _
  have hT'ne : T' ≠ 0 := ne_of_gt hT'pos
  have hTne : T ≠ 0 := ne_of_gt hTpos
  have hLnn : (0 : ℝ) ≤ L := hLpos.le
  have hT'pow_pos1 : (0 : ℝ) < T' ^ (2 * k + 1) := pow_pos hT'pos _
  have hT'pow_nn1 : (0 : ℝ) ≤ T' ^ (2 * k + 1) := hT'pow_pos1.le
  have hTpow_nn : (0 : ℝ) ≤ T ^ (2 * k + 1) := pow_nonneg hTnn _
  have hRpow_nn : (0 : ℝ) ≤ (T / T') ^ (2 * k + 1) := pow_nonneg hTTpos.le _
  have hTp_le : T' ^ (h - (2 * k + 1)) ≤ T ^ (h - (2 * k + 1)) :=
    pow_le_pow_left₀ hT'nn hTle _
  have hhp : (2 * k + 1) + (h - (2 * k + 1)) = h := by omega
  have hTh_eq : T ^ h = T ^ (2 * k + 1) * T ^ (h - (2 * k + 1)) := by
    conv_lhs => rw [← hhp]
    rw [pow_add]
  have hT'h_eq : T' ^ h = T' ^ (2 * k + 1) * T' ^ (h - (2 * k + 1)) := by
    conv_lhs => rw [← hhp]
    rw [pow_add]
  have hRpow_eq : (T / T') ^ (2 * k + 1) = T ^ (2 * k + 1) / T' ^ (2 * k + 1) :=
    div_pow _ _ _
  have h2T'mul : (2 * T') ^ h = (2 : ℝ) ^ h * T' ^ h := mul_pow _ _ _
  have hTh_le : T ^ h ≤ L ^ h * (2 : ℝ) ^ h := by
    have hle := hpowL
    rw [hdivL] at hle
    exact (div_le_iff₀ hpos2).mp hle
  have hTh2 : T ^ h * (2 : ℝ) ^ h ≤ (4 : ℝ) ^ h * L ^ h := by
    calc T ^ h * (2 : ℝ) ^ h ≤ (L ^ h * (2 : ℝ) ^ h) * (2 : ℝ) ^ h :=
          mul_le_mul_of_nonneg_right hTh_le (le_of_lt hpos2)
      _ = L ^ h * ((2 : ℝ) ^ h * (2 : ℝ) ^ h) := by ring
      _ = L ^ h * (4 : ℝ) ^ h := by rw [h44]
      _ = (4 : ℝ) ^ h * L ^ h := mul_comm _ _
  have hmid_le : T ^ (2 * k + 1) * (2 : ℝ) ^ h * T' ^ (h - (2 * k + 1)) ≤
      (4 : ℝ) ^ h * L ^ h := by
    have h1 : T ^ (2 * k + 1) * (2 : ℝ) ^ h * T' ^ (h - (2 * k + 1)) ≤
        T ^ (2 * k + 1) * (2 : ℝ) ^ h * T ^ (h - (2 * k + 1)) :=
      mul_le_mul_of_nonneg_left hTp_le (mul_nonneg hTpow_nn (le_of_lt hpos2))
    have h2 : T ^ (2 * k + 1) * (2 : ℝ) ^ h * T ^ (h - (2 * k + 1)) =
        T ^ h * (2 : ℝ) ^ h := by
      rw [hTh_eq]; ring
    calc T ^ (2 * k + 1) * (2 : ℝ) ^ h * T' ^ (h - (2 * k + 1))
        ≤ T ^ (2 * k + 1) * (2 : ℝ) ^ h * T ^ (h - (2 * k + 1)) := h1
      _ = T ^ h * (2 : ℝ) ^ h := h2
      _ ≤ (4 : ℝ) ^ h * L ^ h := hTh2
  have hbig_le : T ^ (2 * k + 1) * (2 * T') ^ h ≤
      (4 : ℝ) ^ h * L ^ h * T' ^ (2 * k + 1) := by
    have h2T'h : (2 * T') ^ h = (2 : ℝ) ^ h * (T' ^ (2 * k + 1) * T' ^ (h - (2 * k + 1))) := by
      rw [h2T'mul, hT'h_eq]
    have heq1 : T ^ (2 * k + 1) * (2 * T') ^ h =
        T' ^ (2 * k + 1) * (T ^ (2 * k + 1) * (2 : ℝ) ^ h * T' ^ (h - (2 * k + 1))) := by
      rw [h2T'h]; ring
    have heq2 : (4 : ℝ) ^ h * L ^ h * T' ^ (2 * k + 1) =
        T' ^ (2 * k + 1) * ((4 : ℝ) ^ h * L ^ h) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hmid_le hT'pow_nn1
  have hTC_le : T ^ (2 * k + 1) * ((E + h).choose h : ℝ) ≤
      (4 : ℝ) ^ h * L ^ h * T' ^ (2 * k + 1) := by
    have hCup' : T ^ (2 * k + 1) * ((E + h).choose h : ℝ) ≤
        T ^ (2 * k + 1) * (2 * T') ^ h :=
      mul_le_mul_of_nonneg_left hCup hTpow_nn
    exact hCup'.trans hbig_le
  have hkey : (T / T') ^ (2 * k + 1) * ((E + h).choose h : ℝ) ≤ (4 : ℝ) ^ h * L ^ h := by
    have hR_eq : (T / T') ^ (2 * k + 1) * ((E + h).choose h : ℝ) =
        (T ^ (2 * k + 1) * ((E + h).choose h : ℝ)) / T' ^ (2 * k + 1) := by
      rw [hRpow_eq, div_mul_eq_mul_div]
    rw [hR_eq]
    exact (div_le_iff₀ hT'pow_pos1).mpr hTC_le
  have hEeq : Real.exp (2 * (d : ℝ) * κ * s) * Real.exp (-θ * s) =
      Real.exp (-(θ / 4) * s) * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexp_inv : Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) *
      Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have habs' : (4 : ℝ) ^ h ≤ c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := by
    have habs_le := (div_le_iff₀ hcpos).mp habs
    calc (4 : ℝ) ^ h ≤ Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) * c := habs_le
      _ = c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := mul_comm _ _
  have hE4_nn : (0 : ℝ) ≤ Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) :=
    Real.exp_nonneg _
  have hRE4_nn : (0 : ℝ) ≤ (T / T') ^ (2 * k + 1) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) :=
    mul_nonneg hRpow_nn hE4_nn
  have hRC_le : (T / T') ^ (2 * k + 1) * ((E + h).choose h : ℝ) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) ≤ c * L ^ h := by
    have h1 : (T / T') ^ (2 * k + 1) * ((E + h).choose h : ℝ) *
        Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) ≤
        (4 : ℝ) ^ h * L ^ h * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) :=
      mul_le_mul_of_nonneg_right hkey hE4_nn
    have h2 : (4 : ℝ) ^ h * L ^ h * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) ≤
        c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) * L ^ h *
        Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right habs' (pow_nonneg hLnn _)) hE4_nn
    have heq : c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) * L ^ h *
        Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) = c * L ^ h := by
      calc c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) * L ^ h *
            Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))
          = c * L ^ h * (Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) *
            Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := by ring
        _ = c * L ^ h * (Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) *
            Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := by ring
        _ = c * L ^ h * 1 := by rw [hexp_inv]
        _ = c * L ^ h := mul_one _
    calc (T / T') ^ (2 * k + 1) * ((E + h).choose h : ℝ) *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))
        ≤ (4 : ℝ) ^ h * L ^ h * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := h1
      _ ≤ c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) * L ^ h *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := h2
      _ = c * L ^ h := heq
  have htarget_le1 : target * Real.exp (-θ * s) ≤
      (target' * (T / T') ^ (2 * k + 1) * Real.exp (2 * (d : ℝ) * κ * s)) *
      Real.exp (-θ * s) :=
    mul_le_mul_of_nonneg_right htarg_growth (Real.exp_nonneg _)
  have htarget_eq : (target' * (T / T') ^ (2 * k + 1) * Real.exp (2 * (d : ℝ) * κ * s)) *
      Real.exp (-θ * s) =
      (target' * Real.exp (-(θ / 4) * s)) * ((T / T') ^ (2 * k + 1) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := by
    calc (target' * (T / T') ^ (2 * k + 1) * Real.exp (2 * (d : ℝ) * κ * s)) *
          Real.exp (-θ * s)
        = target' * (T / T') ^ (2 * k + 1) *
          (Real.exp (2 * (d : ℝ) * κ * s) * Real.exp (-θ * s)) := by ring
      _ = target' * (T / T') ^ (2 * k + 1) *
          (Real.exp (-(θ / 4) * s) * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := by
          rw [hEeq]
      _ = (target' * Real.exp (-(θ / 4) * s)) * ((T / T') ^ (2 * k + 1) *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := by ring
  have htarget_le2 : (target' * (T / T') ^ (2 * k + 1) * Real.exp (2 * (d : ℝ) * κ * s)) *
      Real.exp (-θ * s) ≤ rank' * ((T / T') ^ (2 * k + 1) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := by
    rw [htarget_eq]
    exact mul_le_mul_of_nonneg_right hprev hRE4_nn
  have htarget_mid : target * Real.exp (-θ * s) ≤
      rank' * ((T / T') ^ (2 * k + 1) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) :=
    htarget_le1.trans htarget_le2
  have hfinal : rank' * ((T / T') ^ (2 * k + 1) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) ≤ rank := by
    have h1 : rank' * ((T / T') ^ (2 * k + 1) *
        Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) * ((E + h).choose h : ℝ) ≤
        rank * ((E + h).choose h : ℝ) := by
      have ha : rank' * ((T / T') ^ (2 * k + 1) *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) * ((E + h).choose h : ℝ) =
          rank' * ((T / T') ^ (2 * k + 1) * ((E + h).choose h : ℝ) *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := by ring
      have hb : rank' * ((T / T') ^ (2 * k + 1) * ((E + h).choose h : ℝ) *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) ≤ rank' * (c * L ^ h) :=
        mul_le_mul_of_nonneg_left hRC_le hrank_nn
      have hc : rank' * (c * L ^ h) = c * rank' * L ^ h := by ring
      calc rank' * ((T / T') ^ (2 * k + 1) *
            Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) * ((E + h).choose h : ℝ)
          = rank' * ((T / T') ^ (2 * k + 1) * ((E + h).choose h : ℝ) *
            Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := ha
        _ ≤ rank' * (c * L ^ h) := hb
        _ = c * rank' * L ^ h := hc
        _ ≤ rank * ((E + h).choose h : ℝ) := hborrow
    exact le_of_mul_le_mul_right h1 hCpos
  exact htarget_mid.trans hfinal
theorem common_rank_borrow_lt_one
    (T L : ℝ) (h k : ℕ) (d : ℕ) (c θ s κ target rank : ℝ)
    (hTpos : 0 < T) (hTge1 : 1 ≤ T)
    (hLge : T / 2 ≤ L) (hkh : 2 * k + 1 ≤ h) (hd2 : h ≤ 2 * d)
    (hborrow0 : c * 1 * L ^ h ≤ rank * 1)
    (htarg0 : target ≤ Real.exp (2 * d * κ * s) * T ^ (2 * k + 1))
    (hcpos : 0 < c)
    (habs : 4 ^ h / c ≤ Real.exp ((3 * θ / 4 - 2 * d * κ) * s))
    (htarget_nn : 0 ≤ target) (hs : 0 ≤ s) (hθ : 0 ≤ θ) :
    target * Real.exp (-θ * s) ≤ rank := by
  have hTnn : (0 : ℝ) ≤ T := hTpos.le
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hLge
  have hLnn : (0 : ℝ) ≤ L := hLpos.le
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  have hpos4 : (0 : ℝ) < (4 : ℝ) ^ h := by positivity
  have h2h : (2 : ℝ) ^ h ≤ 4 ^ h :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h44 : (2 : ℝ) ^ h * 2 ^ h = 4 ^ h := by
    have h42 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h42, mul_pow]
  have hpowL : (T / 2) ^ h ≤ L ^ h :=
    pow_le_pow_left₀ (by positivity) hLge _
  have hdivL : (T / 2) ^ h = T ^ h / 2 ^ h := div_pow _ _ _
  have hTh_le : T ^ h ≤ L ^ h * (2 : ℝ) ^ h := by
    have hle := hpowL
    rw [hdivL] at hle
    exact (div_le_iff₀ hpos2).mp hle
  have hTh2 : T ^ h * (2 : ℝ) ^ h ≤ (4 : ℝ) ^ h * L ^ h := by
    calc T ^ h * (2 : ℝ) ^ h ≤ (L ^ h * (2 : ℝ) ^ h) * (2 : ℝ) ^ h :=
          mul_le_mul_of_nonneg_right hTh_le (le_of_lt hpos2)
      _ = L ^ h * ((2 : ℝ) ^ h * (2 : ℝ) ^ h) := by ring
      _ = L ^ h * (4 : ℝ) ^ h := by rw [h44]
      _ = (4 : ℝ) ^ h * L ^ h := mul_comm _ _
  have hTpow_le : T ^ (2 * k + 1) ≤ T ^ h := pow_le_pow_right₀ hTge1 hkh
  have hkey_lt : T ^ (2 * k + 1) ≤ (4 : ℝ) ^ h * L ^ h := by
    have h2h_le : L ^ h * (2 : ℝ) ^ h ≤ L ^ h * (4 : ℝ) ^ h :=
      mul_le_mul_of_nonneg_left h2h (pow_nonneg hLnn _)
    calc T ^ (2 * k + 1) ≤ T ^ h := hTpow_le
      _ ≤ L ^ h * (2 : ℝ) ^ h := hTh_le
      _ ≤ L ^ h * (4 : ℝ) ^ h := h2h_le
      _ = (4 : ℝ) ^ h * L ^ h := mul_comm _ _
  have hEeq : Real.exp (2 * (d : ℝ) * κ * s) * Real.exp (-θ * s) =
      Real.exp (-(θ / 4) * s) * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexp_inv : Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) *
      Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have habs' : (4 : ℝ) ^ h ≤ c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := by
    have habs_le := (div_le_iff₀ hcpos).mp habs
    calc (4 : ℝ) ^ h ≤ Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) * c := habs_le
      _ = c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := mul_comm _ _
  have hTpow_nn : (0 : ℝ) ≤ T ^ (2 * k + 1) := pow_nonneg hTnn _
  have hE4_nn : (0 : ℝ) ≤ Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) :=
    Real.exp_nonneg _
  have hθ4_nn : (0 : ℝ) ≤ θ / 4 := div_nonneg hθ (by norm_num)
  have hθs_nn : (0 : ℝ) ≤ (θ / 4) * s := mul_nonneg hθ4_nn hs
  have hE1_le : Real.exp (-(θ / 4) * s) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have heq : -(θ / 4) * s = -((θ / 4) * s) := by ring
    rw [heq]
    exact neg_nonpos.mpr hθs_nn
  have hTE4_nn : (0 : ℝ) ≤ T ^ (2 * k + 1) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) :=
    mul_nonneg hTpow_nn hE4_nn
  have hE1E4_le : T ^ (2 * k + 1) * Real.exp (-(θ / 4) * s) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) ≤
      T ^ (2 * k + 1) * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := by
    have hle : Real.exp (-(θ / 4) * s) * (T ^ (2 * k + 1) *
        Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) ≤
        1 * (T ^ (2 * k + 1) *
        Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) :=
      mul_le_mul_of_nonneg_right hE1_le hTE4_nn
    calc T ^ (2 * k + 1) * Real.exp (-(θ / 4) * s) *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))
        = Real.exp (-(θ / 4) * s) * (T ^ (2 * k + 1) *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := by ring
      _ ≤ 1 * (T ^ (2 * k + 1) *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := hle
      _ = T ^ (2 * k + 1) * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := one_mul _
  have hTE4_le : T ^ (2 * k + 1) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) ≤ c * L ^ h := by
    have h1 : T ^ (2 * k + 1) *
        Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) ≤
        (4 : ℝ) ^ h * L ^ h * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) :=
      mul_le_mul_of_nonneg_right hkey_lt hE4_nn
    have h2 : (4 : ℝ) ^ h * L ^ h * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) ≤
        c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) * L ^ h *
        Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right habs' (pow_nonneg hLnn _)) hE4_nn
    have heq : c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) * L ^ h *
        Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) = c * L ^ h := by
      calc c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) * L ^ h *
            Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))
          = c * L ^ h * (Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) *
            Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := by ring
        _ = c * L ^ h * (Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) *
            Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := by ring
        _ = c * L ^ h * 1 := by rw [hexp_inv]
        _ = c * L ^ h := mul_one _
    calc T ^ (2 * k + 1) * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))
        ≤ (4 : ℝ) ^ h * L ^ h * Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := h1
      _ ≤ c * Real.exp (((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) * L ^ h *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := h2
      _ = c * L ^ h := heq
  have hborrow0' : c * L ^ h ≤ rank := by simpa using hborrow0
  have htarget_le1 : target * Real.exp (-θ * s) ≤
      (Real.exp (2 * (d : ℝ) * κ * s) * T ^ (2 * k + 1)) * Real.exp (-θ * s) :=
    mul_le_mul_of_nonneg_right htarg0 (Real.exp_nonneg _)
  have htarget_eq : (Real.exp (2 * (d : ℝ) * κ * s) * T ^ (2 * k + 1)) *
      Real.exp (-θ * s) =
      T ^ (2 * k + 1) * Real.exp (-(θ / 4) * s) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := by
    calc (Real.exp (2 * (d : ℝ) * κ * s) * T ^ (2 * k + 1)) * Real.exp (-θ * s)
        = T ^ (2 * k + 1) * (Real.exp (2 * (d : ℝ) * κ * s) * Real.exp (-θ * s)) := by
          ring
      _ = T ^ (2 * k + 1) * (Real.exp (-(θ / 4) * s) *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s))) := by rw [hEeq]
      _ = T ^ (2 * k + 1) * Real.exp (-(θ / 4) * s) *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := by ring
  have htarget_mid : target * Real.exp (-θ * s) ≤
      T ^ (2 * k + 1) * Real.exp (-(θ / 4) * s) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := by
    calc target * Real.exp (-θ * s)
        ≤ (Real.exp (2 * (d : ℝ) * κ * s) * T ^ (2 * k + 1)) * Real.exp (-θ * s) :=
          htarget_le1
      _ = T ^ (2 * k + 1) * Real.exp (-(θ / 4) * s) *
          Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) := htarget_eq
  have htarget_le : T ^ (2 * k + 1) * Real.exp (-(θ / 4) * s) *
      Real.exp (-((3 * θ / 4 - 2 * (d : ℝ) * κ) * s)) ≤ c * L ^ h :=
    hE1E4_le.trans hTE4_le
  exact htarget_mid.trans (htarget_le.trans hborrow0')
theorem common_sigma_initial_eq {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) (τ : ℝ)
    (hτ : τ < M.b ⟨0, by have := regime.dimension_ge_three; omega⟩) (i : ℕ) :
    TrackD.sigma (regime.B i) (M.s i) M.b τ =
      (TrackD.testDeg (regime.B i) (M.s i) τ) ^ d := by
  classical
  have hspos := M.width_pos i
  have hBnn := (regime.B_pos i).le
  have hle : ∀ a : Fin d, τ ≤ M.b a := by
    intro a
    have h0le : (⟨0, by have := regime.dimension_ge_three; omega⟩ : Fin d) ≤ a :=
      Fin.le_def.mpr (Nat.zero_le _)
    have hba : M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ ≤ M.b a :=
      M.sorted h0le
    exact le_of_lt (lt_of_lt_of_le hτ hba)
  have hfactor : ∀ a : Fin d,
      min (TrackD.testDeg (regime.B i) (M.s i) τ)
        (TrackD.cutScale (regime.B i) (M.s i) M.b a) =
        TrackD.testDeg (regime.B i) (M.s i) τ := by
    intro a
    apply min_eq_left
    exact TrackD.RankCore.testDeg_mono hBnn hspos.le (hle a)
  unfold TrackD.sigma
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem common_initial_OnPlateau {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) (τ : ℝ)
    (hτ : τ < M.b ⟨0, by have := regime.dimension_ge_three; omega⟩) :
    TrackD.OnPlateau M.b 0 ((M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ - τ) / 2) τ := by
  intro a
  constructor
  · intro hlt
    omega
  · intro _
    have h0le : (⟨0, by have := regime.dimension_ge_three; omega⟩ : Fin d) ≤ a :=
      Fin.le_def.mpr (Nat.zero_le _)
    have hba : M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ ≤ M.b a :=
      M.sorted h0le
    linarith
theorem common_zero_carrier_assignment (pl : Finset (TrackD.Piece d)) :
    ∃ α : TrackD.Pt d → AffineVariety d, TrackD.CarrierAssignment pl 0 α := by
  classical
  have hrad : (⊥ : Ideal (Poly d)).IsRadical :=
    (inferInstance : (⊥ : Ideal (Poly d)).IsPrime).isRadical
  refine ⟨fun _ => ⟨⊥, hrad⟩, ?_⟩
  intro X hX p hp
  constructor
  · show (⟨⊥, hrad⟩ : AffineVariety d).ideal ∈ (X.path.system 0).minimalPrimes
    have hs : X.path.system 0 = ⊥ := by simp [TrackD.CutPath.system]
    rw [hs, Ideal.minimalPrimes_eq_subsingleton_self]
    rfl
  · show TrackD.toC p ∈ (⟨⊥, hrad⟩ : AffineVariety d).points
    intro f hf
    rw [Ideal.mem_bot.mp hf]
    simp
theorem common_pow_le_factorial_mul_choose (L h : ℕ) :
    L ^ h ≤ Nat.factorial h * (L + h).choose h := by
  induction h generalizing L with
  | zero => simp
  | succ h ih =>
    have hnat : (L + (h + 1)).choose (h + 1) * (h + 1) =
        (L + h).choose h * (L + h + 1) := choose_succ_mul L h
    have hfac : Nat.factorial (h + 1) = (h + 1) * Nat.factorial h :=
      Nat.factorial_succ _
    have hpow : L ^ (h + 1) = L ^ h * L := pow_succ _ _
    have hge : L ≤ L + h + 1 := by omega
    have hEq : Nat.factorial (h + 1) * (L + (h + 1)).choose (h + 1) =
        Nat.factorial h * (L + h).choose h * (L + h + 1) := by
      calc Nat.factorial (h + 1) * (L + (h + 1)).choose (h + 1)
          = ((h + 1) * Nat.factorial h) * (L + (h + 1)).choose (h + 1) := by
            rw [hfac]
        _ = Nat.factorial h * ((L + (h + 1)).choose (h + 1) * (h + 1)) := by ring
        _ = Nat.factorial h * ((L + h).choose h * (L + h + 1)) := by rw [hnat]
        _ = Nat.factorial h * (L + h).choose h * (L + h + 1) := by ring
    have hle : L ^ h * L ≤ Nat.factorial h * (L + h).choose h * (L + h + 1) :=
      (mul_le_mul_of_nonneg_right (ih L) (Nat.zero_le _)).trans
        (mul_le_mul_of_nonneg_left (Nat.le_add_right L (h + 1)) (Nat.zero_le _))
    calc L ^ (h + 1) = L ^ h * L := hpow
      _ ≤ Nat.factorial h * (L + h).choose h * (L + h + 1) := hle
      _ = Nat.factorial (h + 1) * (L + (h + 1)).choose (h + 1) := hEq.symm
private lemma finsupp_sum_id_eq_sum_self_aux {σ : Type*} [Fintype σ] (f : σ →₀ ℕ) :
    f.sum (fun _ e => e) = f.sum (fun _ => id) := by
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  simp
private lemma finite_restrictTotalDegreeExponents_aux (σ : Type*) [Fintype σ] (D : ℕ) :
    Finite {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D} := by
  classical
  have hbounded : Finite {m : σ →₀ ℕ // ∀ a, m a ≤ D} :=
    ((Set.Finite.pi' fun _ => Set.finite_le_nat D).preimage
      DFunLike.coe_injective.injOn).to_subtype
  letI : Finite {m : σ →₀ ℕ // ∀ a, m a ≤ D} := hbounded
  refine Finite.of_injective (fun m : {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D} =>
    (⟨m.1, fun a => ?_⟩ : {m : σ →₀ ℕ // ∀ a, m a ≤ D})) ?_
  · by_cases ha : m.1 a = 0
    · exact ha ▸ Nat.zero_le _
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr ha)).trans m.2
  · intro a b h
    apply Subtype.ext
    exact congrArg (fun x : {m : σ →₀ ℕ // ∀ a, m a ≤ D} => x.1) h
theorem common_finrank_restrictTotalDegree_eq_choose (σ : Type*) [Fintype σ]
    [DecidableEq σ] (D : ℕ) :
    Module.finrank ℂ (MvPolynomial.restrictTotalDegree σ ℂ D) =
      Nat.choose (D + Fintype.card σ) (Fintype.card σ) := by
  classical
  let S : Set (σ →₀ ℕ) := {m | m.sum (fun _ e => e) ≤ D}
  have hfinite := finite_restrictTotalDegreeExponents_aux σ D
  letI : Finite S := by
    change Finite {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D}
    exact hfinite
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D} := Fintype.ofFinite _
  have hdim : Module.finrank ℂ (MvPolynomial.restrictTotalDegree σ ℂ D) =
      Fintype.card {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D} := by
    change Module.finrank ℂ (MvPolynomial.restrictSupport ℂ S) = _
    rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℂ S)]
    rfl
  let E := {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D}
  let total (m : E) : Fin (D + 1) := ⟨m.1.sum (fun _ e => e), Nat.lt_succ_of_le m.2⟩
  let fiberEquiv (k : Fin (D + 1)) : {m : E // total m = k} ≃
      {m : σ →₀ ℕ // m.sum (fun _ => id) = k.val} := {
    toFun := fun m => ⟨m.1.1, by
      have h := congrArg Fin.val m.2
      exact (finsupp_sum_id_eq_sum_self_aux m.1.1).symm.trans h⟩
    invFun := fun m => ⟨⟨m.1, by
      have hsum : m.1.sum (fun _ e => e) = k.val :=
        (finsupp_sum_id_eq_sum_self_aux m.1).trans m.2
      rw [hsum]
      exact Nat.lt_succ_iff.mp k.isLt⟩, by
      apply Fin.ext
      have hsum : m.1.sum (fun _ e => e) = k.val :=
        (finsupp_sum_id_eq_sum_self_aux m.1).trans m.2
      exact hsum⟩
    left_inv := by intro m; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro m; apply Subtype.ext; rfl
  }
  let F := (Equiv.sigmaFiberEquiv total).symm
  letI : Finite E := hfinite
  letI : Fintype E := Fintype.ofFinite E
  letI : ∀ k : Fin (D + 1), Fintype {m : E // total m = k} := fun _ => Fintype.ofFinite _
  have hcard : Fintype.card E = Nat.choose (D + Fintype.card σ) (Fintype.card σ) := by
    calc
      Fintype.card E = ∑ k : Fin (D + 1),
          Fintype.card {m : E // total m = k} := by
        rw [Fintype.card_congr F, Fintype.card_sigma]
      _ = ∑ k : Fin (D + 1), Nat.multichoose (Fintype.card σ) k.val := by
        congr 1
        funext k
        letI : Finite {P : σ →₀ ℕ // P.sum (fun _ => id) = k.val} := by
          apply Finite.of_injective (fiberEquiv k).symm
          exact Equiv.injective (fiberEquiv k).symm
        letI : Fintype {P : σ →₀ ℕ // P.sum (fun _ => id) = k.val} := Fintype.ofFinite _
        rw [Fintype.card_congr (fiberEquiv k)]
        rw [Fintype.card_congr (Sym.equivNatSum σ k.val).symm]
        simp [Sym.card_sym_eq_multichoose]
      _ = ∑ k ∈ Finset.range (D + 1), Nat.multichoose (Fintype.card σ) k := by
        rw [← Fin.sum_univ_eq_sum_range]
      _ = Nat.choose (D + Fintype.card σ) (Fintype.card σ) := by
        rw [Nat.sum_range_multichoose]
  rw [hdim]
  exact hcard
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRankNumerics
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
private theorem exists_plateau_borrow_time {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (j : ℕ) (hj : j < d) (κ : ℝ) (hκ : 0 < κ) :
    ∃ τ' : ℝ, M.b ⟨j, hj⟩ - κ < τ' ∧ τ' < M.b ⟨j, hj⟩ ∧
      ∀ a : Fin d, M.b a ≠ τ' := by
  classical
  have hdpos_nat : 0 < d := by have := regime.dimension_ge_three; omega
  set bj := M.b ⟨j, hj⟩ with hbjdef
  set δ : ℝ := κ / 2 with hδdef
  have hδpos : 0 < δ := by positivity
  have hδκ : δ ≤ κ := by dsimp [δ]; linarith
  let t : ℕ → ℝ := fun k => bj - δ * (((k : ℝ) + 1) / ((d : ℝ) + 2))
  have hDpos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hDne : ((d : ℝ) + 2) ≠ 0 := ne_of_gt hDpos
  have hmem_of_le : ∀ k : ℕ, k ≤ d → bj - δ < t k ∧ t k < bj := by
    intro k hk
    have hkR : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk
    have h1 : (0 : ℝ) < ((k : ℝ) + 1) / ((d : ℝ) + 2) := by positivity
    have h2 : ((k : ℝ) + 1) / ((d : ℝ) + 2) < 1 := by
      rw [div_lt_one hDpos]
      linarith
    constructor
    · simp only [t]
      have hlt : δ * (((k : ℝ) + 1) / ((d : ℝ) + 2)) < δ := by
        calc δ * (((k : ℝ) + 1) / ((d : ℝ) + 2))
            < δ * 1 := mul_lt_mul_of_pos_left h2 hδpos
          _ = δ := mul_one _
      linarith
    · simp only [t]
      have hgt : 0 < δ * (((k : ℝ) + 1) / ((d : ℝ) + 2)) :=
        mul_pos hδpos h1
      linarith
  have htinj : Function.Injective t := by
    intro k l h
    simp only [t] at h
    have hsub : δ * (((k : ℝ) + 1) / ((d : ℝ) + 2)) =
        δ * (((l : ℝ) + 1) / ((d : ℝ) + 2)) := by
      have h' : bj - δ * (((k : ℝ) + 1) / ((d : ℝ) + 2)) =
          bj - δ * (((l : ℝ) + 1) / ((d : ℝ) + 2)) := h
      exact sub_right_inj.mp h'
    have hδne : δ ≠ 0 := ne_of_gt hδpos
    have hkl : ((k : ℝ) + 1) / ((d : ℝ) + 2) =
        ((l : ℝ) + 1) / ((d : ℝ) + 2) :=
      mul_left_cancel₀ hδne hsub
    have hmul : (((k : ℝ) + 1) / ((d : ℝ) + 2)) * ((d : ℝ) + 2) =
        (((l : ℝ) + 1) / ((d : ℝ) + 2)) * ((d : ℝ) + 2) := by
      rw [hkl]
    rw [div_mul_cancel₀ _ hDne, div_mul_cancel₀ _ hDne] at hmul
    have hkl2 : (k : ℝ) = (l : ℝ) := by linarith
    exact_mod_cast hkl2
  let S : Finset ℝ := (Finset.range (d + 1)).image t
  have hScard : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ htinj, Finset.card_range]
  let Cc : Finset ℝ := Finset.image M.b Finset.univ
  have hCcard : Cc.card ≤ d := by
    calc Cc.card ≤ Finset.univ.card := Finset.card_image_le
      _ = d := by rw [Finset.card_univ, Fintype.card_fin]
  have hnotsub : ¬ S ⊆ Cc := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  rw [Finset.not_subset] at hnotsub
  obtain ⟨τ', hτ'S, hτ'not⟩ := hnotsub
  rw [Finset.mem_image] at hτ'S
  obtain ⟨k, hkrange, rfl⟩ := hτ'S
  have hk_le : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hkrange)
  have hIoo := hmem_of_le k hk_le
  refine ⟨t k, by linarith [hIoo.1, hδκ], hIoo.2, ?_⟩
  intro a ha
  apply hτ'not
  show t k ∈ Cc
  unfold Cc
  rw [Finset.mem_image]
  exact ⟨a, Finset.mem_univ a, ha⟩
private theorem common_target_plateau_upper {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (j : ℕ) (hj : j + 1 < d) (τ : ℝ)
    (hτ : M.b ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩ < τ ∧ τ < M.b ⟨j + 1, hj⟩) (i : ℕ) :
    commonRankTarget M i τ ≤
      (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
        (TrackD.testDeg (regime.B i) (M.s i) τ) ^ (2 * (d - (j + 1))) := by
  have hsig := common_sigma_plateau_eq M j hj τ hτ i
  unfold commonRankTarget
  rw [hsig]
  have hmin : min 1 (TrackD.testDeg (regime.B i) (M.s i) τ /
      (TrackD.cutScale (regime.B i) (M.s i) M.b
        ⟨0, by have := regime.dimension_ge_three; omega⟩ *
       TrackD.cutScale (regime.B i) (M.s i) M.b
        ⟨1, by have := regime.dimension_ge_three; omega⟩)) ≤ 1 :=
    min_le_left _ _
  have hsq : (0 : ℝ) ≤ (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
      TrackD.testDeg (regime.B i) (M.s i) τ ^ (d - (j + 1))) ^ 2 :=
    sq_nonneg _
  calc (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
        TrackD.testDeg (regime.B i) (M.s i) τ ^ (d - (j + 1))) ^ 2 *
        min 1 _ ≤ (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
        TrackD.testDeg (regime.B i) (M.s i) τ ^ (d - (j + 1))) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hmin hsq
    _ = _ := by
      rw [mul_one, mul_pow]
      congr 1
      rw [← pow_mul]
      congr 1
      omega
private theorem common_target_first_plateau_upper {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (hj : 0 + 1 < d) (τ : ℝ)
    (hτ : M.b ⟨0, by omega⟩ < τ ∧ τ < M.b ⟨0 + 1, hj⟩) (i : ℕ) :
    commonRankTarget M i τ ≤
      TrackD.cutScale (regime.B i) (M.s i) M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ *
        (TrackD.testDeg (regime.B i) (M.s i) τ) ^ (2 * d - 2) := by
  classical
  have hd3 := regime.dimension_ge_three
  have hspos := M.width_pos i
  have hBnn := (regime.B_pos i).le
  set Tdeg := TrackD.testDeg (regime.B i) (M.s i) τ with hTdef
  set D0 := TrackD.cutScale (regime.B i) (M.s i) M.b
    ⟨0, by have := regime.dimension_ge_three; omega⟩ with hD0def
  set D1 := TrackD.cutScale (regime.B i) (M.s i) M.b
    ⟨1, by have := regime.dimension_ge_three; omega⟩ with hD1def
  have hTpos : 0 < Tdeg := TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
  have hD0pos : 0 < D0 := TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
  have hD1pos : 0 < D1 := TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
  have hTD1 : Tdeg ≤ D1 := by
    have hle : τ ≤ M.b ⟨1, by omega⟩ := by
      have h1 : (⟨0 + 1, hj⟩ : Fin d) = (⟨1, by omega⟩ : Fin d) := by
        apply Fin.ext
        simp
      rw [h1] at hτ
      exact hτ.2.le
    unfold Tdeg D1 TrackD.cutScale
    exact TrackD.RankCore.testDeg_mono hBnn hspos.le hle
  have hsig := common_sigma_plateau_eq M 0 hj τ
    (by simpa using hτ) i
  have hk : d - (0 + 1) = d - 1 := by omega
  have he : TrackD.eScale (regime.B i) (M.s i) M.b (0 + 1) = D0 := by
    unfold TrackD.eScale
    have hfilt : (Finset.univ.filter (fun a : Fin d => a.val < 0 + 1)) =
        {(⟨0, by have := regime.dimension_ge_three; omega⟩ : Fin d)} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ha
        have ha1 : a.val < 1 := by omega
        exact Fin.ext (Nat.lt_one_iff.mp ha1)
      · intro ha
        rw [ha]
        simp
    rw [hfilt, Finset.prod_singleton]
  have hexp : 2 * d - 2 = 2 * (d - 1) := by omega
  rw [hexp]
  unfold commonRankTarget
  rw [hsig, hk, he]
  have hmin : min 1 (Tdeg / (D0 * D1)) ≤ Tdeg / (D0 * D1) := min_le_right _ _
  have hsqnn : (0 : ℝ) ≤ (D0 * Tdeg ^ (d - 1)) ^ 2 := sq_nonneg _
  calc (D0 * Tdeg ^ (d - 1)) ^ 2 * min 1 (Tdeg / (D0 * D1))
      ≤ (D0 * Tdeg ^ (d - 1)) ^ 2 * (Tdeg / (D0 * D1)) :=
        mul_le_mul_of_nonneg_left hmin hsqnn
    _ = D0 * Tdeg ^ (2 * (d - 1)) * (Tdeg / D1 / D0 * D0) := by
        field_simp
        ring
    _ ≤ D0 * Tdeg ^ (2 * (d - 1)) := by
        have hTD : Tdeg / D1 ≤ 1 := (div_le_one₀ hD1pos).mpr hTD1
        have hnn : (0 : ℝ) ≤ D0 * Tdeg ^ (2 * (d - 1)) := by positivity
        calc D0 * Tdeg ^ (2 * (d - 1)) * (Tdeg / D1 / D0 * D0)
            = D0 * Tdeg ^ (2 * (d - 1)) * (Tdeg / D1) := by
              field_simp
          _ ≤ D0 * Tdeg ^ (2 * (d - 1)) * 1 :=
              mul_le_mul_of_nonneg_left hTD hnn
          _ = _ := mul_one _
private theorem common_target_growth {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (j : ℕ) (hj : j + 1 < d) (τ' τ : ℝ) (κ : ℝ)
    (hτ' : τ' < M.b ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩)
    (hτ : M.b ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩ < τ ∧ τ < M.b ⟨j + 1, hj⟩)
    (hκ : M.b ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩ - τ' ≤ κ) (i : ℕ) :
    commonRankTarget M i τ ≤
      commonRankTarget M i τ' *
        (TrackD.testDeg (regime.B i) (M.s i) τ / TrackD.testDeg (regime.B i) (M.s i) τ') ^
          (2 * (d - (j + 1)) + 1) *
        Real.exp (2 * (d : ℝ) * κ * M.s i) := by
  classical
  have hspos := M.width_pos i
  have hsnn := hspos.le
  have hBpos := regime.B_pos i
  have hBnn := hBpos.le
  have hBne : regime.B i ≠ 0 := ne_of_gt hBpos
  set B := regime.B i with hBdef
  set s := M.s i with hsdef
  set Tdeg := TrackD.testDeg B s τ with hTdef
  set Tdeg' := TrackD.testDeg B s τ' with hTdef'
  set D0 := TrackD.cutScale B s M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ with hD0def
  set D1 := TrackD.cutScale B s M.b ⟨1, by have := regime.dimension_ge_three; omega⟩ with hD1def
  set D := D0 * D1 with hDdef
  have hTpos : 0 < Tdeg := TrackD.RankCore.testDeg_pos hBpos _ _
  have hT'pos : 0 < Tdeg' := TrackD.RankCore.testDeg_pos hBpos _ _
  have hTne : Tdeg ≠ 0 := ne_of_gt hTpos
  have hT'ne : Tdeg' ≠ 0 := ne_of_gt hT'pos
  have hD0pos : 0 < D0 := TrackD.RankCore.testDeg_pos hBpos _ _
  have hD1pos : 0 < D1 := TrackD.RankCore.testDeg_pos hBpos _ _
  have hDpos : 0 < D := mul_pos hD0pos hD1pos
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hDnn : (0 : ℝ) ≤ D := hDpos.le
  have hbj : M.b ⟨j, by omega⟩ ≤ M.b ⟨j, by omega⟩ := le_rfl
  have hac : τ' ≤ M.b ⟨j, by omega⟩ := le_of_lt hτ'
  have hcb : M.b ⟨j, by omega⟩ ≤ τ := le_of_lt hτ.1
  have hgap : M.b ⟨j, by omega⟩ - τ' ≤ κ := hκ
  have hc_plat : TrackD.OnPlateau M.b (j + 1) 0 (M.b ⟨j, by omega⟩) := by
    intro a
    constructor
    · intro ha
      have hval : a.val ≤ j := by omega
      have hle : M.b a ≤ M.b ⟨j, by omega⟩ :=
        M.sorted (Fin.le_def.mpr hval)
      simpa using hle
    · intro ha
      have hval : j ≤ a.val := by omega
      have hle : M.b ⟨j, by omega⟩ ≤ M.b a :=
        M.sorted (Fin.le_def.mpr hval)
      simpa using hle
  have hb_plat : TrackD.OnPlateau M.b (j + 1) 0 τ := by
    intro a
    constructor
    · intro ha
      have hval : a.val ≤ j := by omega
      have hle : M.b a ≤ M.b ⟨j, by omega⟩ :=
        M.sorted (Fin.le_def.mpr hval)
      have hlt : M.b ⟨j, by omega⟩ < τ := hτ.1
      have hle' : M.b a ≤ τ := le_trans hle hlt.le
      simpa using hle'
    · intro ha
      have hle : M.b ⟨j + 1, hj⟩ ≤ M.b a :=
        M.sorted (Fin.le_def.mpr ha)
      have hlt : τ < M.b ⟨j + 1, hj⟩ := hτ.2
      have hle' : τ ≤ M.b a := le_trans hlt.le hle
      simpa using hle'
  have hsigma := TrackD.RankCore.sigma_cluster_growth hBnn hsnn
    hac hcb hgap M.b (j + 1) (by omega) hc_plat hb_plat
  have hTTeq : Tdeg / Tdeg' = Real.exp ((τ - τ') * s) := by
    unfold Tdeg Tdeg' TrackD.testDeg
    rw [mul_div_mul_left _ _ hBne, ← Real.exp_sub]
    congr 1
    ring
  set k := d - (j + 1) with hkdef
  have hTle : Tdeg' ≤ Tdeg :=
    TrackD.RankCore.testDeg_mono hBnn hsnn (le_of_lt (lt_trans hτ' hτ.1))
  have hTTpos : 0 < Tdeg / Tdeg' := div_pos hTpos hT'pos
  have hTTnn : 0 ≤ Tdeg / Tdeg' := hTTpos.le
  have hTTge1 : (1 : ℝ) ≤ Tdeg / Tdeg' := (le_div_iff₀ hT'pos).mpr (by simpa using hTle)
  have hTTpow : (Tdeg / Tdeg') ^ (2 * k) = Real.exp (((2 * k : ℕ) : ℝ) * ((τ - τ') * s)) := by
    rw [hTTeq, ← Real.exp_nat_mul]
  have hE2 : (Real.exp ((((k : ℝ)) * (τ - τ') + (d : ℝ) * κ) * s)) ^ 2
      = (Tdeg / Tdeg') ^ (2 * k) * Real.exp (2 * (d : ℝ) * κ * s) := by
    rw [hTTpow, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hsig2 : (TrackD.sigma B s M.b τ) ^ 2 ≤ (TrackD.sigma B s M.b τ') ^ 2 *
      ((Tdeg / Tdeg') ^ (2 * k) * Real.exp (2 * (d : ℝ) * κ * s)) := by
    have h := pow_le_pow_left₀ (TrackD.RankCore.sigma_nonneg hBnn _ _ _) hsigma 2
    rw [mul_pow, hE2] at h
    exact h
  have hTD : (Tdeg / Tdeg') * (Tdeg' / D) = Tdeg / D := by
    field_simp
  have hmin : min 1 (Tdeg / D) ≤ (Tdeg / Tdeg') * min 1 (Tdeg' / D) := by
    have hmul : (Tdeg / Tdeg') * min 1 (Tdeg' / D) =
        min ((Tdeg / Tdeg') * 1) ((Tdeg / Tdeg') * (Tdeg' / D)) :=
      mul_min_of_nonneg _ _ hTTnn
    rw [hmul, mul_one, hTD]
    exact min_le_min hTTge1 le_rfl
  have htarg_eq : commonRankTarget M i τ =
      (TrackD.sigma B s M.b τ) ^ 2 * min 1 (Tdeg / D) := rfl
  have htarg'_eq : commonRankTarget M i τ' =
      (TrackD.sigma B s M.b τ') ^ 2 * min 1 (Tdeg' / D) := rfl
  have hpow : (Tdeg / Tdeg') ^ (2 * k + 1)
      = (Tdeg / Tdeg') ^ (2 * k) * (Tdeg / Tdeg') :=
    pow_succ _ _
  calc commonRankTarget M i τ
      = (TrackD.sigma B s M.b τ) ^ 2 * min 1 (Tdeg / D) := htarg_eq
    _ ≤ ((TrackD.sigma B s M.b τ') ^ 2 * ((Tdeg / Tdeg') ^ (2 * k) * Real.exp (2 * (d : ℝ) * κ * s))) *
        ((Tdeg / Tdeg') * min 1 (Tdeg' / D)) :=
        mul_le_mul hsig2 hmin (by positivity) (by positivity)
    _ = commonRankTarget M i τ' * (Tdeg / Tdeg') ^ (2 * k + 1) * Real.exp (2 * (d : ℝ) * κ * s) := by
        rw [htarg'_eq, hpow]
        ring
theorem common_rank_step_of_variant {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (j : ℕ) (hj : j + 1 < d)
    (hprev : ∀ τ' : ℝ, τ' < M.b ⟨j, by omega⟩ → (∀ a : Fin d, M.b a ≠ τ') →
      ∀ θ : ℝ, 0 < θ → CommonRankAt M τ' θ)
    (τ : ℝ) (hτ : M.b ⟨j, by omega⟩ < τ ∧ τ < M.b ⟨j + 1, hj⟩)
    (halt : CommonRankVariant M j τ) :
    ∀ θ : ℝ, 0 < θ → CommonRankAt M τ θ := by
  classical
  have hd3 := regime.dimension_ge_three
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  intro θ hθ ρ hρ
  obtain ⟨c, hc, halt'⟩ := halt
  have hcpos : 0 < c := hc
  set k := d - (j + 1) with hkdef
  have hkj : j + 1 + k = d := by omega
  have hk_le : k ≤ d := Nat.sub_le _ _
  have hk_pos : 1 ≤ k := by omega
  set κ : ℝ := θ / (8 * (d : ℝ) + 8) with hκdef
  have hdenom : (0 : ℝ) < 8 * (d : ℝ) + 8 := by positivity
  have hκpos : 0 < κ := by dsimp [κ]; positivity
  have hρdenom : (0 : ℝ) < 2 * (2 * (d : ℝ) + 1) := by positivity
  have hρ'pos : 0 < ρ / (2 * (2 * (d : ℝ) + 1)) := by positivity
  have hθ2 : (0 : ℝ) < θ / 2 := by positivity
  have hθ4 : (0 : ℝ) < θ / 4 := by positivity
  obtain ⟨τ', hτ'mem, hτ'lt, hτ'off⟩ :=
    exists_plateau_borrow_time M j (by omega) κ hκpos
  have hprev_at := hprev τ' hτ'lt hτ'off (θ / 4) hθ4
  have halt_ev := halt' (θ / 2) hθ2 ρ hρ
  have prev_ev := hprev_at (ρ / (2 * (2 * (d : ℝ) + 1))) hρ'pos
  have h4dd : (0 : ℝ) < 4 ^ (2 * d) / c := by positivity
  have habs_eq := common_absorb_eventually M (4 ^ (2 * d) / c) (θ / 2) h4dd hθ2
  have hexp_pos : (0 : ℝ) < 3 * θ / 4 - 2 * (d : ℝ) * κ := by
    dsimp [κ]
    have hne : (8 * (d : ℝ) + 8) ≠ 0 := ne_of_gt hdenom
    field_simp
    nlinarith [hdR, hθ]
  have habs_borrow := common_absorb_eventually M (4 ^ (2 * d) / c)
    (3 * θ / 4 - 2 * (d : ℝ) * κ) h4dd hexp_pos
  have hSpos_ev : ∀ᶠ i in atTop, 0 < ((TrackD.poolPts (T.sources i)).card : ℝ) := by
    have hlow := M.source_size.1 1 one_pos
    filter_upwards [hlow] with i hi
    have hNpos := regime.N_pos i
    have hexp_pos2 := Real.exp_pos (-1 * M.s i)
    have hprod_pos : (0 : ℝ) < regime.N i * Real.exp (-1 * M.s i) :=
      mul_pos hNpos hexp_pos2
    have hle := hi ()
    linarith
  have hTpool_ev : ∀ᶠ i in atTop, 0 < ((TrackD.poolPts (T.targets i)).card : ℝ) := by
    have hlow := M.target_size.1 1 one_pos
    filter_upwards [hlow] with i hi
    have hNpos := regime.N_pos i
    have hexp_pos2 := Real.exp_pos (-1 * M.s i)
    have hprod_pos : (0 : ℝ) < regime.N i * Real.exp (-1 * M.s i) :=
      mul_pos hNpos hexp_pos2
    have hle := hi ()
    linarith
  filter_upwards [halt_ev, prev_ev, habs_eq, habs_borrow, hSpos_ev, hTpool_ev] with i hi_halt hi_prev hi_abs1 hi_abs2 hi_Spool hi_Tpool
  intro i₀ Γ hΓ hchart hdense
  obtain ⟨h, hh1, hh2, Γ', hΓ', hdense', hor⟩ := hi_halt i₀ Γ hΓ hchart hdense
  have hk_eq : 2 * (d - (j + 1)) = 2 * k := by rw [hkdef]
  rw [hk_eq] at hh1 hor
  set Tdeg := TrackD.testDeg (regime.B i) (M.s i) τ with hTdef
  set Lnat : ℕ := ⌊Tdeg⌋₊ with hLdef
  have hTpos : 0 < Tdeg := TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
  have hTge1 : 1 ≤ Tdeg := common_plateau_test_degree_ge_one M ⟨j, by omega⟩ τ hτ.1 i
  have hLle : (Lnat : ℝ) ≤ Tdeg := Nat.floor_le hTpos.le
  have hLge : Tdeg / 2 ≤ (Lnat : ℝ) := common_floor_ge_half hTge1
  have hΓ'sub : Γ' ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) :=
    hΓ'.trans hΓ
  have hchart' : ∀ pq ∈ Γ', (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 := by
    intro pq hpq
    exact hchart pq (hΓ' hpq)
  rcases hor with ⟨heq, hlow_eq⟩ | ⟨hlt, hborrow⟩
  ·
    have hk2 : h = 2 * k := heq
    have h2d : h ≤ 2 * d := hh2
    have h4h : (4 : ℝ) ^ h ≤ 4 ^ (2 * d) :=
      pow_le_pow_right₀ (by norm_num) h2d
    have habs : (4 : ℝ) ^ h / c ≤ Real.exp ((θ / 2) * M.s i) := by
      calc (4 : ℝ) ^ h / c ≤ 4 ^ (2 * d) / c :=
            div_le_div_of_nonneg_right h4h hcpos.le
        _ ≤ _ := hi_abs1
    by_cases hj0 : j = 0
    · subst hj0
      have hk1 : k = d - 1 := by omega
      have hexp : h = 2 * d - 2 := by omega
      have htarg0 := common_target_first_plateau_upper M hj τ hτ i
      have htarg0' : commonRankTarget M i τ ≤
          TrackD.cutScale (regime.B i) (M.s i) M.b
            ⟨0, by have := regime.dimension_ge_three; omega⟩ * Tdeg ^ h := by
        have h1 : (2 * d - 2 : ℕ) = h := hexp.symm
        rw [h1] at htarg0
        simpa [hTdef] using htarg0
      have hD0pos : 0 < TrackD.cutScale (regime.B i) (M.s i) M.b
          ⟨0, by have := regime.dimension_ge_three; omega⟩ :=
        TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
      have hlow0 : c * TrackD.cutScale (regime.B i) (M.s i) M.b
          ⟨0, by have := regime.dimension_ge_three; omega⟩ *
          Real.exp (-(θ / 2) * M.s i) * (Lnat : ℝ) ^ h ≤
          (commonLabelRank i₀ Γ Lnat : ℝ) := by
        have hlow_def : commonEqualDimLower M i 0 =
            TrackD.cutScale (regime.B i) (M.s i) M.b
              ⟨0, by have := regime.dimension_ge_three; omega⟩ := by
          simp [commonEqualDimLower]
        have h := hlow_eq
        rw [hlow_def] at h
        have hLrw : (⌊Tdeg⌋₊ : ℝ) = (Lnat : ℝ) := rfl
        rw [hLrw] at h
        exact_mod_cast h
      exact common_rank_equal_dim_final
        (TrackD.cutScale (regime.B i) (M.s i) M.b
          ⟨0, by have := regime.dimension_ge_three; omega⟩)
        Tdeg (Lnat : ℝ) h c θ (M.s i)
        (commonRankTarget M i τ) (commonLabelRank i₀ Γ Lnat : ℝ)
        hD0pos hTpos hLge htarg0' hlow0 hcpos habs
    · have hj1 : 1 ≤ j := by omega
      have hlower_eq : commonEqualDimLower M i j =
          (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 := by
        unfold commonEqualDimLower
        rw [if_neg (by omega)]
      have hepos : 0 < TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) := by
        unfold TrackD.eScale
        apply Finset.prod_pos
        intro a _
        exact TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
      have hlower_pos : 0 < (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 :=
        sq_pos_of_pos hepos
      have htarg1 := common_target_plateau_upper M j hj τ hτ i
      have htarg1' : commonRankTarget M i τ ≤
          (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 * Tdeg ^ h := by
        have h2k : (2 : ℕ) * (d - (j + 1)) = h := hk2.symm
        have hk' : d - (j + 1) = k := by omega
        rw [hk'] at htarg1
        have h2k' : 2 * (d - (j + 1)) = 2 * k := by omega
        rw [h2k'] at htarg1
        rw [← hk2] at htarg1
        simpa [hTdef] using htarg1
      have hlow1 : c * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
          Real.exp (-(θ / 2) * M.s i) * (Lnat : ℝ) ^ h ≤
          (commonLabelRank i₀ Γ Lnat : ℝ) := by
        have h := hlow_eq
        rw [hlower_eq] at h
        have hLrw : (⌊Tdeg⌋₊ : ℝ) = (Lnat : ℝ) := rfl
        rw [hLrw] at h
        exact_mod_cast h
      exact common_rank_equal_dim_final
        ((TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2)
        Tdeg (Lnat : ℝ) h c θ (M.s i)
        (commonRankTarget M i τ) (commonLabelRank i₀ Γ Lnat : ℝ)
        hlower_pos hTpos hLge htarg1' hlow1 hcpos habs
  ·
    have hkh : 2 * k + 1 ≤ h := by omega
    set T'deg := TrackD.testDeg (regime.B i) (M.s i) τ' with hT'def
    set Enat : ℕ := ⌊T'deg⌋₊ with hEdef
    have hT'pos : 0 < T'deg := TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
    have hspos := M.width_pos i
    have hsnn := hspos.le
    have hBpos := regime.B_pos i
    have hBnn := hBpos.le
    have hT'Tle : T'deg ≤ Tdeg :=
      TrackD.RankCore.testDeg_mono hBnn hsnn (le_of_lt (lt_trans hτ'lt hτ.1))
    have hκle : M.b ⟨j, by omega⟩ - τ' ≤ κ := by linarith [hτ'mem]
    have hgrowth0 := common_target_growth M j hj τ' τ κ hτ'lt hτ hκle i
    have hk' : d - (j + 1) = k := hkdef.symm
    have hgrowth : commonRankTarget M i τ ≤
        commonRankTarget M i τ' * (Tdeg / T'deg) ^ (2 * k + 1) *
        Real.exp (2 * (d : ℝ) * κ * M.s i) := by
      have h1 : 2 * (d - (j + 1)) + 1 = 2 * k + 1 := by rw [hk']
      simpa [hTdef, hT'def, h1] using hgrowth0
    have hprev_le := hi_prev i₀ Γ' hΓ'sub hchart' hdense'
    have hborrow_E := hborrow Enat
    have hchoose := common_choose_le_pow Enat h
    have h4h : (4 : ℝ) ^ h ≤ 4 ^ (2 * d) := pow_le_pow_right₀ (by norm_num) hh2
    have habs : (4 : ℝ) ^ h / c ≤ Real.exp ((3 * θ / 4 - 2 * (d : ℝ) * κ) * M.s i) := by
      calc (4 : ℝ) ^ h / c ≤ 4 ^ (2 * d) / c :=
            div_le_div_of_nonneg_right h4h hcpos.le
        _ ≤ _ := hi_abs2
    have hD0pos : 0 < TrackD.cutScale (regime.B i) (M.s i) M.b
        ⟨0, by have := regime.dimension_ge_three; omega⟩ :=
      TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
    have hD1pos : 0 < TrackD.cutScale (regime.B i) (M.s i) M.b
        ⟨1, by have := regime.dimension_ge_three; omega⟩ :=
      TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
    have htarget_nn : 0 ≤ commonRankTarget M i τ' := by
      unfold commonRankTarget
      apply mul_nonneg (sq_nonneg _)
      apply le_min zero_le_one
      exact le_of_lt (div_pos hT'pos (mul_pos hD0pos hD1pos))
    have htarget_nn_tau : 0 ≤ commonRankTarget M i τ := by
      unfold commonRankTarget
      apply mul_nonneg (sq_nonneg _)
      apply le_min zero_le_one
      exact le_of_lt (div_pos hTpos (mul_pos hD0pos hD1pos))
    have hrank_nn : (0 : ℝ) ≤ (commonLabelRank i₀ Γ' Enat : ℝ) := Nat.cast_nonneg _
    by_cases hT'ge1 : 1 ≤ T'deg
    · have hE_le : (Enat : ℝ) ≤ T'deg := Nat.floor_le hT'pos.le
      have hE1_eq : ((Enat + 1 : ℕ) : ℝ) = (Enat : ℝ) + 1 := by push_cast; ring
      have hE1le : ((Enat + 1 : ℕ) : ℝ) ≤ 2 * T'deg := by
        rw [hE1_eq]
        linarith
      have hLrw : (⌊Tdeg⌋₊ : ℝ) = (Lnat : ℝ) := rfl
      have hErw : (⌊T'deg⌋₊ : ℝ) = (Enat : ℝ) := rfl
      have hborrow_E' : c * (commonLabelRank i₀ Γ' Enat : ℝ) * (Lnat : ℝ) ^ h ≤
          (commonLabelRank i₀ Γ Lnat : ℝ) * ((Enat + h).choose h : ℝ) := by
        have h := hborrow_E
        simpa [hTdef, hLdef, hT'def, hEdef] using h
      have hprev_le' : commonRankTarget M i τ' * Real.exp (-(θ / 4) * M.s i) ≤
          (commonLabelRank i₀ Γ' Enat : ℝ) := by
        simpa [hT'def, hEdef] using hprev_le
      have hgrowth' : commonRankTarget M i τ ≤
          commonRankTarget M i τ' * (Tdeg / T'deg) ^ (2 * k + 1) *
          Real.exp (2 * (d : ℝ) * κ * M.s i) := hgrowth
      exact common_rank_borrow_ge_one Tdeg T'deg (Lnat : ℝ) Enat h k d c θ (M.s i) κ
        (commonRankTarget M i τ) (commonRankTarget M i τ')
        (commonLabelRank i₀ Γ Lnat : ℝ) (commonLabelRank i₀ Γ' Enat : ℝ)
        hTpos hT'pos hTge1 hT'ge1 hLge hE1le hT'Tle hkh hh2 hchoose hborrow_E'
        hprev_le' hgrowth' hcpos habs htarget_nn hrank_nn htarget_nn_tau
    · have hT'lt : T'deg < 1 := lt_of_not_ge hT'ge1
      have hEeq0 : Enat = 0 := by
        rw [hEdef]
        exact Nat.floor_eq_zero.mpr hT'lt
      have hCeq1 : ((Enat + h).choose h : ℝ) = 1 := by
        rw [hEeq0, Nat.zero_add, Nat.choose_self, Nat.cast_one]
      have hΓ'posR : (0 : ℝ) < (Γ'.card : ℝ) := by
        have hprod_pos : (0 : ℝ) <
            ρ / (2 * (2 * (d : ℝ) + 1)) * ((TrackD.poolPts (T.sources i)).card : ℝ) *
            ((TrackD.poolPts (T.targets i)).card : ℝ) :=
          mul_pos (mul_pos hρ'pos hi_Spool) hi_Tpool
        exact lt_of_lt_of_le hprod_pos hdense'
      have hΓ'card_pos : 0 < Γ'.card := Nat.cast_pos.mp hΓ'posR
      have hΓ'ne : Γ'.Nonempty := Finset.card_pos.mp hΓ'card_pos
      have hrank'_ge1 : (1 : ℝ) ≤ (commonLabelRank i₀ Γ' Enat : ℝ) := by
        rw [hEeq0]
        have h1 : 1 ≤ commonLabelRank i₀ Γ' 0 :=
          commonLabelRank_zero_ge_one d i₀ Γ' hΓ'ne
        exact_mod_cast h1
      have hborrow_E1 : c * (commonLabelRank i₀ Γ' Enat : ℝ) * (Lnat : ℝ) ^ h ≤
          (commonLabelRank i₀ Γ Lnat : ℝ) * 1 := by
        have h2 := hborrow_E
        rw [hCeq1] at h2
        simpa [hTdef, hLdef, hT'def, hEdef] using h2
      have hLnn : (0 : ℝ) ≤ (Lnat : ℝ) := Nat.cast_nonneg _
      have hcL_nn : (0 : ℝ) ≤ c * (Lnat : ℝ) ^ h :=
        mul_nonneg hcpos.le (pow_nonneg hLnn _)
      have hborrow0 : c * 1 * (Lnat : ℝ) ^ h ≤
          (commonLabelRank i₀ Γ Lnat : ℝ) * 1 := by
        have hle : c * 1 * (Lnat : ℝ) ^ h ≤
            c * (commonLabelRank i₀ Γ' Enat : ℝ) * (Lnat : ℝ) ^ h := by
          calc c * 1 * (Lnat : ℝ) ^ h = (c * (Lnat : ℝ) ^ h) * 1 := by ring
            _ ≤ (c * (Lnat : ℝ) ^ h) * (commonLabelRank i₀ Γ' Enat : ℝ) :=
              mul_le_mul_of_nonneg_left hrank'_ge1 hcL_nn
            _ = c * (commonLabelRank i₀ Γ' Enat : ℝ) * (Lnat : ℝ) ^ h := by ring
        exact hle.trans hborrow_E1
      have hDge1 : ∀ a : Fin d, 1 ≤ TrackD.cutScale (regime.B i) (M.s i) M.b a :=
        fun a => common_cutScale_ge_one M i a
      have hmin_eq : ∀ a : Fin d,
          min T'deg (TrackD.cutScale (regime.B i) (M.s i) M.b a) = T'deg := by
        intro a
        exact min_eq_left (le_trans (le_of_lt hT'lt) (hDge1 a))
      have hsigma_eq : TrackD.sigma (regime.B i) (M.s i) M.b τ' = T'deg ^ d := by
        unfold TrackD.sigma
        have h : ∀ a : Fin d,
            min (TrackD.testDeg (regime.B i) (M.s i) τ')
              (TrackD.cutScale (regime.B i) (M.s i) M.b a) = T'deg := by
          intro a
          have hT'eq : TrackD.testDeg (regime.B i) (M.s i) τ' = T'deg := rfl
          rw [hT'eq]
          exact hmin_eq a
        simp_rw [h]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have htarget'_le : commonRankTarget M i τ' ≤ T'deg ^ (2 * d) := by
        have hmin_le : min 1 (T'deg /
            (TrackD.cutScale (regime.B i) (M.s i) M.b
              ⟨0, by have := regime.dimension_ge_three; omega⟩ *
            TrackD.cutScale (regime.B i) (M.s i) M.b
              ⟨1, by have := regime.dimension_ge_three; omega⟩)) ≤ 1 :=
          min_le_left _ _
        have hsq : TrackD.sigma (regime.B i) (M.s i) M.b τ' ^ 2 ≤ (T'deg ^ d) ^ 2 := by
          rw [hsigma_eq]
        have hle : TrackD.sigma (regime.B i) (M.s i) M.b τ' ^ 2 *
            min 1 _ ≤ (T'deg ^ d) ^ 2 * 1 :=
          mul_le_mul hsq hmin_le (by positivity) (by positivity)
        have hpow : (T'deg ^ d) ^ 2 = T'deg ^ (2 * d) := by
          rw [← pow_mul]
          congr 1
          ring
        calc commonRankTarget M i τ'
            = TrackD.sigma (regime.B i) (M.s i) M.b τ' ^ 2 * min 1 _ := rfl
          _ ≤ (T'deg ^ d) ^ 2 * 1 := hle
          _ = T'deg ^ (2 * d) := by rw [hpow, mul_one]
      have hp2_eq : (2 * k + 1) + (2 * d - (2 * k + 1)) = 2 * d := by
        have hle2 : 2 * k + 1 ≤ 2 * d := by omega
        omega
      have hT'pow_eq : T'deg ^ (2 * d) =
          T'deg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1)) := by
        conv_lhs => rw [← hp2_eq]
        rw [pow_add]
      have hTpow_ne : T'deg ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hT'pos)
      have hT'pow_le_one : T'deg ^ (2 * d - (2 * k + 1)) ≤ 1 := by
        calc T'deg ^ (2 * d - (2 * k + 1)) ≤ (1 : ℝ) ^ (2 * d - (2 * k + 1)) :=
              pow_le_pow_left₀ hT'pos.le (le_of_lt hT'lt) _
          _ = 1 := one_pow _
      have hR_nn : (0 : ℝ) ≤ (Tdeg / T'deg) ^ (2 * k + 1) :=
        pow_nonneg (div_nonneg hTpos.le hT'pos.le) _
      have hE2_nn : (0 : ℝ) ≤ Real.exp (2 * (d : ℝ) * κ * M.s i) := Real.exp_nonneg _
      have htarg_mid : commonRankTarget M i τ' * (Tdeg / T'deg) ^ (2 * k + 1) ≤
          Tdeg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1)) := by
        have hR_eq : (Tdeg / T'deg) ^ (2 * k + 1) =
            Tdeg ^ (2 * k + 1) / T'deg ^ (2 * k + 1) := div_pow _ _ _
        have hle : T'deg ^ (2 * d) * (Tdeg ^ (2 * k + 1) / T'deg ^ (2 * k + 1)) =
            Tdeg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1)) := by
          rw [hT'pow_eq, div_eq_mul_inv]
          have hcancel : T'deg ^ (2 * k + 1) * (T'deg ^ (2 * k + 1))⁻¹ = 1 :=
            mul_inv_cancel₀ hTpow_ne
          calc T'deg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1)) *
                (Tdeg ^ (2 * k + 1) * (T'deg ^ (2 * k + 1))⁻¹)
              = Tdeg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1)) *
                (T'deg ^ (2 * k + 1) * (T'deg ^ (2 * k + 1))⁻¹) := by ring
            _ = Tdeg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1)) * 1 := by
              rw [hcancel]
            _ = Tdeg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1)) := mul_one _
        calc commonRankTarget M i τ' * (Tdeg / T'deg) ^ (2 * k + 1)
            ≤ T'deg ^ (2 * d) * (Tdeg ^ (2 * k + 1) / T'deg ^ (2 * k + 1)) := by
              rw [← hR_eq]
              exact mul_le_mul_of_nonneg_right htarget'_le hR_nn
          _ = Tdeg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1)) := hle
      have hTpow_nn : (0 : ℝ) ≤ Tdeg ^ (2 * k + 1) := pow_nonneg hTpos.le _
      have htarg0 : commonRankTarget M i τ ≤
          Real.exp (2 * (d : ℝ) * κ * M.s i) * Tdeg ^ (2 * k + 1) := by
        have hle1 : commonRankTarget M i τ ≤
            (Tdeg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1))) *
            Real.exp (2 * (d : ℝ) * κ * M.s i) := by
          calc commonRankTarget M i τ
              ≤ commonRankTarget M i τ' * (Tdeg / T'deg) ^ (2 * k + 1) *
                Real.exp (2 * (d : ℝ) * κ * M.s i) := hgrowth
            _ = (commonRankTarget M i τ' * (Tdeg / T'deg) ^ (2 * k + 1)) *
                Real.exp (2 * (d : ℝ) * κ * M.s i) := by ring
            _ ≤ (Tdeg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1))) *
                Real.exp (2 * (d : ℝ) * κ * M.s i) :=
              mul_le_mul_of_nonneg_right htarg_mid hE2_nn
        have hle2 : (Tdeg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1))) *
            Real.exp (2 * (d : ℝ) * κ * M.s i) ≤
            (Tdeg ^ (2 * k + 1) * 1) * Real.exp (2 * (d : ℝ) * κ * M.s i) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hT'pow_le_one hTpow_nn) hE2_nn
        calc commonRankTarget M i τ
            ≤ (Tdeg ^ (2 * k + 1) * T'deg ^ (2 * d - (2 * k + 1))) *
              Real.exp (2 * (d : ℝ) * κ * M.s i) := hle1
          _ ≤ (Tdeg ^ (2 * k + 1) * 1) * Real.exp (2 * (d : ℝ) * κ * M.s i) := hle2
          _ = Real.exp (2 * (d : ℝ) * κ * M.s i) * Tdeg ^ (2 * k + 1) := by ring
      exact common_rank_borrow_lt_one Tdeg (Lnat : ℝ) h k d c θ (M.s i) κ
        (commonRankTarget M i τ) (commonLabelRank i₀ Γ Lnat : ℝ)
        hTpos hTge1 hLge hkh hh2 hborrow0 htarg0 hcpos habs htarget_nn_tau
        hspos.le hθ.le
end
end DistinctDistances.SparseCones
end
