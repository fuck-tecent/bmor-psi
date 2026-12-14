import Mathlib
import Conjectures.Erdos.P1083.Part108
import Conjectures.Erdos.P1083.Part109

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.MOChartAux
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem mo_chart_image_sum_le {n m : ℕ} (F : AffineFamily.Family n)
    (f : AffineVariety n → AffineVariety m)
    (hdeg : ∀ Z ∈ F.image f, (0 : ℝ) ≤ (Z.degree : ℝ)) :
    (∑ Z ∈ F.image f, (Z.degree : ℝ)) ≤ ∑ Y ∈ F, ((f Y).degree : ℝ) := by
  classical
  by_cases hF : F.Nonempty
  ·
    have hchoice : ∀ Z ∈ F.image f, ∃ Y ∈ F, f Y = Z := by
      intro Z hZ
      exact Finset.mem_image.mp hZ
    choose g hgmem hgimg using hchoice
    let g0 : AffineVariety m → AffineVariety n := fun Z =>
      if h : Z ∈ F.image f then g Z h else AffineVariety.empty
    have hg0mem : ∀ Z ∈ F.image f, g0 Z ∈ F := by
      intro Z hZ
      simp only [g0, dif_pos hZ]
      exact hgmem _ hZ
    have hg0img : ∀ Z ∈ F.image f, f (g0 Z) = Z := by
      intro Z hZ
      simp only [g0, dif_pos hZ]
      exact hgimg _ hZ
    have hg0_inj : Set.InjOn g0 (↑(F.image f) : Set (AffineVariety m)) := by
      intro a ha b hb hab
      have ha' : a ∈ F.image f := ha
      have hb' : b ∈ F.image f := hb
      have heq : a = b := by
        calc a = f (g0 a) := (hg0img a ha').symm
          _ = f (g0 b) := by rw [hab]
          _ = b := hg0img b hb'
      exact heq
    have hnn : ∀ Y ∈ F, (0 : ℝ) ≤ ((f Y).degree : ℝ) := by
      intro Y hY
      exact hdeg _ (Finset.mem_image.mpr ⟨Y, hY, rfl⟩)
    have h1 : ∑ Z ∈ F.image f, (Z.degree : ℝ)
        = ∑ Z ∈ F.image f, ((f (g0 Z)).degree : ℝ) := by
      apply Finset.sum_congr rfl
      intro Z hZ
      rw [hg0img Z hZ]
    have h2 : ∑ Z ∈ F.image f, ((f (g0 Z)).degree : ℝ)
        = ∑ Y ∈ (F.image f).image g0, ((f Y).degree : ℝ) := by
      rw [Finset.sum_image (fun a ha b hb hab => hg0_inj ha hb hab)]
    have h3 : (F.image f).image g0 ⊆ F := by
      intro Y hY
      obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hY
      exact hg0mem Z hZ
    rw [h1, h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg h3 (fun Y _ _ => hnn Y ‹_›)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    simp only [Finset.image_empty, Finset.sum_empty, le_refl]
theorem mo_chart_family_degree_le
    {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {M : CommonPoolProfile T} {jW : ℕ} {τ ε : ℝ}
    (W : CommonPhysicalSequence T M jW τ) (L : CommonProductLists W (ε / 2))
    (k : ℕ) (hk : 1 ≤ k) (hkdim : d - jW = k) (hjW : jW ≤ d)
    (i : ℕ) (i₀ : Fin d) (ρ : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (C : ℝ) (hC : 0 < C)
    (hpair : ∀ X ∈ W.sourceCarriers i, ∀ Y ∈ L.lists i X,
      X.IsIrreducible → X.dimension = k → Y.IsIrreducible → Y.dimension = k →
      (∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0) →
      ((commonProductImage i₀ X Y).degree : ℝ) ≤
        C * (X.degree : ℝ) * (Y.degree : ℝ))
    (hbudgets : CommonCarrierBudgets W i (ε / 4))
    (hpure : AffineFamily.IsPure (commonChartImages W L i i₀) (2 * k))
    (hCabsorb : C ≤ Real.exp ((ε / 2) * M.s i)) :
    ((AffineFamily.degree (commonChartImages W L i i₀) : ℚ) : ℝ) ≤
      (1 + ρ) * (commonCarrierScale M jW i) ^ 2 * Real.exp (ε * M.s i) := by
  classical
  have hstruct := common_retained_carrier_structure W hjW i
  have hdim_eq : d - jW = k := hkdim
  have hsrc_pure : ∀ X ∈ W.sourceCarriers i, X.IsIrreducible ∧ X.dimension = k := by
    intro X hX
    have h := hstruct.1 X hX
    exact ⟨h.1, by omega⟩
  have htgt_pure : ∀ Y ∈ W.targetCarriers i, Y.IsIrreducible ∧ Y.dimension = k := by
    intro Y hY
    have h := hstruct.2.1 Y hY
    exact ⟨h.1, by omega⟩
  have hsub_img : ∀ X ∈ W.sourceCarriers i,
      (commonChartTargets W L i i₀ X).image (commonProductImage i₀ X) ⊆
        commonChartImages W L i i₀ := by
    intro X hX
    intro Z hZ
    simp only [commonChartImages, Finset.mem_biUnion]
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hZ
    exact ⟨X, hX, Finset.mem_image.mpr ⟨Y, hY, rfl⟩⟩
  have hpure_img : ∀ X ∈ W.sourceCarriers i,
      AffineFamily.IsPure ((commonChartTargets W L i i₀ X).image (commonProductImage i₀ X)) (2 * k) := by
    intro X hX Z hZ
    exact hpure Z (hsub_img X hX hZ)
  have hstep1 : ((AffineFamily.degree (commonChartImages W L i i₀) : ℚ) : ℝ) ≤
      ∑ X ∈ W.sourceCarriers i,
        ((AffineFamily.degree ((commonChartTargets W L i i₀ X).image (commonProductImage i₀ X)) : ℚ) : ℝ) := by
    have hle : AffineFamily.degree (commonChartImages W L i i₀) ≤
        ∑ X ∈ W.sourceCarriers i,
          AffineFamily.degree ((commonChartTargets W L i i₀ X).image (commonProductImage i₀ X)) := by
      have hunfold : commonChartImages W L i i₀ =
          (W.sourceCarriers i).biUnion (fun X => (commonChartTargets W L i i₀ X).image (commonProductImage i₀ X)) := rfl
      rw [hunfold]
      exact TrackA.pooling_degree_biUnion _ _ _ hpure_img
    have hcast : (((AffineFamily.degree (commonChartImages W L i i₀) : ℚ)) : ℝ) ≤
        (((∑ X ∈ W.sourceCarriers i,
          AffineFamily.degree ((commonChartTargets W L i i₀ X).image (commonProductImage i₀ X)) : ℚ)) : ℝ) := by
      exact_mod_cast hle
    rwa [Rat.cast_sum] at hcast
  have himg_nn : ∀ X ∈ W.sourceCarriers i, ∀ Z ∈
      (commonChartTargets W L i i₀ X).image (commonProductImage i₀ X),
      (0 : ℝ) ≤ (Z.degree : ℝ) := by
    intro X hX Z hZ
    have h := hpure_img X hX Z hZ
    have h1 : (1 : ℚ) ≤ Z.degree := AffineVariety.one_le_degree Z h.1.ne_top
    exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) h1
  have hstep2 : ∀ X ∈ W.sourceCarriers i,
      ((AffineFamily.degree ((commonChartTargets W L i i₀ X).image (commonProductImage i₀ X)) : ℚ) : ℝ) ≤
        C * (X.degree : ℝ) * ∑ Y ∈ commonChartTargets W L i i₀ X, (Y.degree : ℝ) := by
    intro X hX
    have hXpure := hsrc_pure X hX
    have hCTsub : commonChartTargets W L i i₀ X ⊆ L.lists i X := Finset.filter_subset _ _
    have hCTtgt : ∀ Y ∈ commonChartTargets W L i i₀ X, Y ∈ W.targetCarriers i := by
      intro Y hY
      exact L.subset i X hX (hCTsub hY)
    have hYle : ∀ Y ∈ commonChartTargets W L i i₀ X,
        ((commonProductImage i₀ X Y).degree : ℝ) ≤ C * (X.degree : ℝ) * (Y.degree : ℝ) := by
      intro Y hY
      have hYlist : Y ∈ L.lists i X := hCTsub hY
      have hYpure := htgt_pure Y (hCTtgt Y hY)
      have hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0 := by
        have hmem : Y ∈ commonChartTargets W L i i₀ X := hY
        simp only [commonChartTargets, Finset.mem_filter] at hmem
        exact hmem.2
      exact hpair X hX Y hYlist hXpure.1 hXpure.2 hYpure.1 hYpure.2 hchart
    calc ((AffineFamily.degree ((commonChartTargets W L i i₀ X).image (commonProductImage i₀ X)) : ℚ) : ℝ)
        = ∑ Z ∈ (commonChartTargets W L i i₀ X).image (commonProductImage i₀ X), (Z.degree : ℝ) := by
          rw [AffineFamily.degree, Rat.cast_sum]
      _ ≤ ∑ Y ∈ commonChartTargets W L i i₀ X, ((commonProductImage i₀ X Y).degree : ℝ) :=
          mo_chart_image_sum_le _ _ (fun Z hZ => himg_nn X hX Z hZ)
      _ ≤ ∑ Y ∈ commonChartTargets W L i i₀ X, C * (X.degree : ℝ) * (Y.degree : ℝ) :=
          Finset.sum_le_sum hYle
      _ = C * (X.degree : ℝ) * ∑ Y ∈ commonChartTargets W L i i₀ X, (Y.degree : ℝ) := by
          rw [Finset.mul_sum]
  have htgt_nn : ∀ Y ∈ W.targetCarriers i, (0 : ℝ) ≤ (Y.degree : ℝ) := by
    intro Y hY
    have h := htgt_pure Y hY
    have h1 : (1 : ℚ) ≤ Y.degree := AffineVariety.one_le_degree Y h.1.ne_top
    exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) h1
  have hsrc_nn : ∀ X ∈ W.sourceCarriers i, (0 : ℝ) ≤ (X.degree : ℝ) := by
    intro X hX
    have h := hsrc_pure X hX
    have h1 : (1 : ℚ) ≤ X.degree := AffineVariety.one_le_degree X h.1.ne_top
    exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) h1
  have hCT_sum_le : ∀ X ∈ W.sourceCarriers i,
      ∑ Y ∈ commonChartTargets W L i i₀ X, (Y.degree : ℝ) ≤
        ∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ) := by
    intro X hX
    have hsub : commonChartTargets W L i i₀ X ⊆ W.targetCarriers i := by
      intro Y hY
      exact L.subset i X hX (Finset.filter_subset _ _ hY)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Y _ _ => htgt_nn Y ‹_›)
  have hcomb : ∑ X ∈ W.sourceCarriers i,
        ((AffineFamily.degree ((commonChartTargets W L i i₀ X).image (commonProductImage i₀ X)) : ℚ) : ℝ) ≤
      C * (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ)) *
        (∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ)) := by
    calc ∑ X ∈ W.sourceCarriers i,
          ((AffineFamily.degree ((commonChartTargets W L i i₀ X).image (commonProductImage i₀ X)) : ℚ) : ℝ)
        ≤ ∑ X ∈ W.sourceCarriers i,
            C * (X.degree : ℝ) * ∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ) := by
          apply Finset.sum_le_sum
          intro X hX
          exact (hstep2 X hX).trans (by
            apply mul_le_mul_of_nonneg_left (hCT_sum_le X hX)
            apply mul_nonneg hC.le (hsrc_nn X hX))
      _ = C * (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ)) *
          (∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ)) := by
          have heq : ∀ X : AffineVariety d, C * (X.degree : ℝ) *
              (∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ))
              = (C * (∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ))) * (X.degree : ℝ) := by
            intro X; ring
          simp_rw [heq, ← Finset.mul_sum]
          ring
  have hSbud := hbudgets.1
  have hTbud := hbudgets.2.1
  have he_pos : 0 < commonCarrierScale M jW i := by
    unfold commonCarrierScale TrackD.eScale TrackD.cutScale TrackD.testDeg
    exact Finset.prod_pos fun _ _ => mul_pos (regime.B_pos i) (Real.exp_pos _)
  have hexp2 : Real.exp ((ε / 4) * M.s i) * Real.exp ((ε / 4) * M.s i) =
      Real.exp ((ε / 2) * M.s i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod_le : C * (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ)) *
        (∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ)) ≤
      (1 + ρ) * (commonCarrierScale M jW i) ^ 2 * Real.exp (ε * M.s i) := by
    have h1 : (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ)) ≤
        commonCarrierScale M jW i * Real.exp ((ε / 4) * M.s i) := hSbud
    have h2 : (∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ)) ≤
        commonCarrierScale M jW i * Real.exp ((ε / 4) * M.s i) := hTbud
    have hnn1 : 0 ≤ (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ)) :=
      Finset.sum_nonneg fun X hX => hsrc_nn X hX
    have hnn2 : 0 ≤ (∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ)) :=
      Finset.sum_nonneg fun Y hY => htgt_nn Y hY
    have hbase : C * (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ)) *
        (∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ)) ≤
        C * (commonCarrierScale M jW i * Real.exp ((ε / 4) * M.s i)) *
          (commonCarrierScale M jW i * Real.exp ((ε / 4) * M.s i)) := by
      have hCS : C * (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ)) ≤
          C * (commonCarrierScale M jW i * Real.exp ((ε / 4) * M.s i)) :=
        mul_le_mul_of_nonneg_left h1 hC.le
      have hS'nn : 0 ≤ C * (commonCarrierScale M jW i * Real.exp ((ε / 4) * M.s i)) :=
        mul_nonneg hC.le (mul_nonneg he_pos.le (Real.exp_pos _).le)
      exact mul_le_mul hCS h2 hnn2 hS'nn
    have hexp_rw : C * (commonCarrierScale M jW i * Real.exp ((ε / 4) * M.s i)) *
        (commonCarrierScale M jW i * Real.exp ((ε / 4) * M.s i)) =
        (commonCarrierScale M jW i) ^ 2 * (C * Real.exp ((ε / 2) * M.s i)) := by
      rw [← hexp2]
      ring
    have hCexp : C * Real.exp ((ε / 2) * M.s i) ≤
        (1 + ρ) * Real.exp (ε * M.s i) := by
      have hexp_le : Real.exp ((ε / 2) * M.s i) ≤ Real.exp (ε * M.s i) := by
        apply Real.exp_le_exp.mpr
        have hs : 0 ≤ M.s i := (M.width_pos i).le
        have hε2 : ε / 2 ≤ ε := by linarith [hε]
        exact mul_le_mul_of_nonneg_right hε2 hs
      calc C * Real.exp ((ε / 2) * M.s i)
          ≤ Real.exp ((ε / 2) * M.s i) * Real.exp ((ε / 2) * M.s i) := by
            exact mul_le_mul_of_nonneg_right hCabsorb (Real.exp_pos _).le
        _ = Real.exp (ε * M.s i) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ (1 + ρ) * Real.exp (ε * M.s i) := by
            apply le_mul_of_one_le_left (Real.exp_pos _).le
            linarith [hρ]
    calc C * (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ)) *
          (∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ))
        ≤ C * (commonCarrierScale M jW i * Real.exp ((ε / 4) * M.s i)) *
            (commonCarrierScale M jW i * Real.exp ((ε / 4) * M.s i)) := hbase
      _ = (commonCarrierScale M jW i) ^ 2 * (C * Real.exp ((ε / 2) * M.s i)) := hexp_rw
      _ ≤ (commonCarrierScale M jW i) ^ 2 * ((1 + ρ) * Real.exp (ε * M.s i)) :=
          mul_le_mul_of_nonneg_left hCexp (sq_nonneg _)
      _ = (1 + ρ) * (commonCarrierScale M jW i) ^ 2 * Real.exp (ε * M.s i) := by ring
  exact hstep1.trans (hcomb.trans hprod_le)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.SecantImageAux
noncomputable section
namespace DistinctDistances.SparseCones
noncomputable section
variable {d : ℕ}
theorem mo_chart_product_image_degree_const_full (i₀ : Fin d) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : AffineVariety d),
      X.IsIrreducible → X.dimension = k → Y.IsIrreducible → Y.dimension = k →
      (∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0) →
      (commonProductImage i₀ X Y).dimension = 2 * k →
      ((commonProductImage i₀ X Y).degree : ℝ) ≤
        C * (X.degree : ℝ) * (Y.degree : ℝ) := by
  refine ⟨((2 ^ (2 * k) : ℕ) : ℝ), by positivity,
    fun X Y hX hXd hY hYd hchart hZdim => ?_⟩
  have hSirr := TrackD.productVariety_irreducible X Y hX hY
  have hSdim : (TrackD.productVariety X Y).dimension = 2 * k := by
    rw [TrackD.product_dimension X Y hX hY, hXd, hYd]
    ring
  have hSpure := irreducible_isPure _ hSirr hSdim
  have hZirr := mo_product_image_irreducible i₀ X Y hX hY hchart
  obtain ⟨Q, P, E, hQ, hcard, hE, hP⟩ :=
    fulldim_package i₀ k X Y hX hY hXd hYd hchart hk hZirr hZdim
  have hcount := mo_counting_bound k
    (TrackD.productVariety X Y) (commonProductImage i₀ X Y) hSpure Q P E hQ hcard hE hP
  have hprod := mo_product_degree_upper k X Y hX hY hXd hYd
  have hcountR : ((commonProductImage i₀ X Y).degree : ℝ) ≤
      ((TrackD.productVariety X Y).degree : ℝ) * ((2 ^ (2 * k) : ℕ) : ℝ) := by
    exact_mod_cast hcount
  calc ((commonProductImage i₀ X Y).degree : ℝ)
      ≤ ((TrackD.productVariety X Y).degree : ℝ) * ((2 ^ (2 * k) : ℕ) : ℝ) := hcountR
    _ = ((2 ^ (2 * k) : ℕ) : ℝ) * ((TrackD.productVariety X Y).degree : ℝ) := by ring
    _ ≤ ((2 ^ (2 * k) : ℕ) : ℝ) * ((X.degree : ℝ) * (Y.degree : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ((2 ^ (2 * k) : ℕ) : ℝ) * (X.degree : ℝ) * (Y.degree : ℝ) := by ring
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.OuterPool
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
structure OuterPoolData {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (M : CommonPoolProfile T) (k i j : ℕ) (ρ ε : ℝ) where
  S : Finset (RPoint d)
  R : Finset (AffineVariety d × AffineVariety d)
  own : TrackD.Pt d → AffineVariety d
  hkj : k + j + 1 = d
  hSsub : S ⊆ TrackD.poolPts (T.sources i)
  hScard : (1 - ρ) * ((TrackD.poolPts (T.sources i)).card : ℝ) ≤ (S.card : ℝ)
  hownsup : TrackD.CarrierAssignment (T.sources i ∪ T.targets i) (j + 1) own
  hRirr : ∀ r ∈ R, r.1.IsIrreducible ∧ r.2.IsIrreducible
  hRdim : ∀ r ∈ R, r.1.dimension = k ∧ r.2.dimension = k
  hownfull : ∀ pq ∈ outerSelectedGraph T i, ∃ r ∈ R, own pq.1 = r.1 ∧ own pq.2 = r.2
  hspan : 2 ≤ k → ∀ q ∈ S, ¬ ∃ Ff : AffineSubspace ℂ (Point d),
    Module.finrank ℂ Ff.direction ≤ k + 1 ∧ (own q).points ⊆ ↑Ff
structure OuterChartCert {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (M : CommonPoolProfile T) (k i j : ℕ) (i₀ : Fin d) (ρ ε ρ' τ : ℝ) where
  pool : OuterPoolData T M k i j ρ ε
  W : CommonPhysicalSequence T M (j + 1) τ
  L : CommonProductLists W (ε / 2)
  hWownF : ∀ q : TrackD.Pt d, W.owner i q = pool.own q
  G : Finset (RPoint d × RPoint d)
  U : Finset (AffineVariety (d + d))
  hGsub : G ⊆ outerSelectedGraph T i
  hGmem : ∀ pq ∈ G, pq.1 ∈ pool.S ∧ pq.2 ∈ pool.S
  hchart : ∀ pq ∈ G, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0
  hGdel : (((outerSelectedGraph T i).filter (fun pq =>
    (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0)) \ G).card ≤
    ρ' * (pool.S.card : ℝ) ^ 2
  hU : ∀ W ∈ U, W.IsIrreducible ∧ W.dimension = 2 * k
  hUdeg : ((AffineFamily.degree U : ℚ) : ℝ) ≤
    (1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
      Real.exp (ε * M.s i)
  hUmem : ∀ pq ∈ G, commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2) ∈ U
  hlabel : ∀ pq ∈ G, (fun kk =>
    TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)
      (finSumFinEquiv.symm kk)) ∈
        (commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2)).points
  hown : ∀ pq ∈ G, ∃ r ∈ pool.R, pool.own pq.1 = r.1 ∧ pool.own pq.2 = r.2
  hGpoolsList : ∀ pq ∈ G, pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i ∧
    W.owner i pq.2 ∈ L.lists i (W.owner i pq.1)
  hmassW : ∀ J : Finset (AffineVariety (d + d)), J ⊆ U →
    ((G.filter (fun pq =>
      commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2) ∈ J)).card : ℝ) ≤
      Real.exp (ε * M.s i) * (((W.sources i).card : ℝ) * (W.targets i).card /
        (commonCarrierScale M (j + 1) i) ^ 2) *
        ((∑ Z ∈ (commonChartImages W L i i₀).filter (fun Z => Z ∈ J),
          (Z.degree : ℚ)) : ℝ)
def OuterChartCert.mono {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {M : CommonPoolProfile T} {k i j : ℕ} {i₀ : Fin d} {ρ ε ρ₁ ρ₂ τ : ℝ}
    (c : OuterChartCert T M k i j i₀ ρ ε ρ₁ τ) (h : ρ₁ ≤ ρ₂) :
    OuterChartCert T M k i j i₀ ρ ε ρ₂ τ :=
  { c with
    hGdel := c.hGdel.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)) }
theorem outer_lowspan_carrier_count {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (k : ℕ) {τ : ℝ} (W : CommonPhysicalSequence T M (d - k) τ) (hk : 1 ≤ k ∧ k + 1 < d)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ C : Finset (AffineVariety d),
      (∀ X ∈ C, ∃ Ff : AffineSubspace ℂ (Point d),
        Module.finrank ℂ Ff.direction ≤ k + 1 ∧ X.points ⊆ ↑Ff) ∧
      ((C.card : ℝ)) ≤ TrackD.eScale (regime.B i) (M.s i) M.b (d - k) *
        Real.exp (ε * M.s i) ∧
      ∀ q : RPoint d, q ∈ TrackD.poolPts (T.sources i) →
        (∃ Ff : AffineSubspace ℂ (Point d), Module.finrank ℂ Ff.direction ≤ k + 1 ∧
          (W.owner i q).points ⊆ ↑Ff) → W.owner i q ∈ C := by
  classical
  have hj : d - k ≤ d := Nat.sub_le d k
  have hη : 0 < ε / 2 := half_pos hε
  have hθ : 0 < ε / 2 := half_pos hε
  have heta : ε / 2 + ε / 2 = ε := add_halves ε
  filter_upwards [common_piece_limiting_budgets M (d - k) hj (ε / 2) hη,
    M.good (ε / 2) hθ 1 (by norm_num) 1 le_rfl 1 (by norm_num)] with i hpiece hgood
  set U : Finset (AffineVariety d) :=
    (T.sources i).biUnion (fun X => TrackD.pieceCarrierFamily X (d - k)) with hUdef
  set C : Finset (AffineVariety d) := U.filter
    (fun X => ∃ Ff : AffineSubspace ℂ (Point d),
      Module.finrank ℂ Ff.direction ≤ k + 1 ∧ X.points ⊆ ↑Ff) with hCdef
  refine ⟨C, ?_, ?_, ?_⟩
  · intro X hX
    simp only [hCdef, Finset.mem_filter] at hX
    exact hX.2
  ·
    have hCsubU : C ⊆ U := Finset.filter_subset _ _
    have hUcard_le : (U.card : ℝ) ≤
        ∑ X ∈ T.sources i, ((TrackD.pieceCarrierFamily X (d - k)).card : ℝ) := by
      have hnat : U.card ≤
          ∑ X ∈ T.sources i, (TrackD.pieceCarrierFamily X (d - k)).card := by
        simpa only [hUdef] using Finset.card_biUnion_le
      exact_mod_cast hnat
    have hdeg_one : ∀ X ∈ T.sources i, ∀ Z ∈ TrackD.pieceCarrierFamily X (d - k),
        (1 : ℝ) ≤ (Z.degree : ℝ) := by
      intro X hXmem Z hZmem
      obtain ⟨hcarr, q, hq, hqZ⟩ :=
        (TrackD.mem_pieceCarrierFamily X (d - k) Z).mp hZmem
      have hXunion : X ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_left _ hXmem
      have hgoodX := hgood.1.pieces X hXmem
      have hvan : ∀ a : Fin d,
          MvPolynomial.eval (TrackD.toC q) (X.path.cut a) = 0 :=
        fun a => hgoodX.vanish q hq a
      have hprop : X.path.ProperAt (TrackD.toC q) := hgoodX.proper q hq
      have hirr : Z.IsIrreducible :=
        (TrackD.prof_partition_pure X q hq hvan hprop (d - k) hj Z
          ⟨hcarr, hqZ⟩).1
      have hle : (1 : ℚ) ≤ Z.degree := AffineVariety.one_le_degree Z hirr.ne_top
      exact_mod_cast hle
    have hfam_card_le : ∀ X ∈ T.sources i,
        ((TrackD.pieceCarrierFamily X (d - k)).card : ℝ) ≤
        ∑ Z ∈ TrackD.pieceCarrierFamily X (d - k), (Z.degree : ℝ) := by
      intro X hXmem
      calc ((TrackD.pieceCarrierFamily X (d - k)).card : ℝ)
          = ∑ _Z ∈ TrackD.pieceCarrierFamily X (d - k), (1 : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ Z ∈ TrackD.pieceCarrierFamily X (d - k), (Z.degree : ℝ) :=
            Finset.sum_le_sum (fun Z hZ => hdeg_one X hXmem Z hZ)
    have hsum_le : ∑ X ∈ T.sources i,
        ((TrackD.pieceCarrierFamily X (d - k)).card : ℝ) ≤
        ∑ X ∈ T.sources i, ∑ Z ∈ TrackD.pieceCarrierFamily X (d - k),
          (Z.degree : ℝ) :=
      Finset.sum_le_sum hfam_card_le
    have hpiece_sum : ∀ X ∈ T.sources i,
        (∑ Z ∈ TrackD.pieceCarrierFamily X (d - k), (Z.degree : ℝ)) ≤
        commonCarrierScale M (d - k) i * Real.exp ((ε / 2) * M.s i) := by
      intro X hXmem
      have hXunion : X ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_left _ hXmem
      exact (hpiece X hXunion).1
    have htotal : ∑ X ∈ T.sources i, ∑ Z ∈ TrackD.pieceCarrierFamily X (d - k),
        (Z.degree : ℝ) ≤
        commonCarrierScale M (d - k) i * Real.exp (ε * M.s i) := by
      have hcount : ((T.sources i).card : ℝ) ≤ Real.exp ((ε / 2) * M.s i) :=
        hgood.1.count
      have he_pos : 0 < commonCarrierScale M (d - k) i := by
        unfold commonCarrierScale TrackD.eScale TrackD.cutScale TrackD.testDeg
        exact Finset.prod_pos fun _ _ =>
          mul_pos (regime.B_pos i) (Real.exp_pos _)
      have hexp_pos : 0 < Real.exp ((ε / 2) * M.s i) := Real.exp_pos _
      calc ∑ X ∈ T.sources i, ∑ Z ∈ TrackD.pieceCarrierFamily X (d - k),
            (Z.degree : ℝ)
          ≤ ∑ _X ∈ T.sources i, commonCarrierScale M (d - k) i *
              Real.exp ((ε / 2) * M.s i) :=
            Finset.sum_le_sum hpiece_sum
        _ = ((T.sources i).card : ℝ) * (commonCarrierScale M (d - k) i *
              Real.exp ((ε / 2) * M.s i)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp ((ε / 2) * M.s i) * (commonCarrierScale M (d - k) i *
              Real.exp ((ε / 2) * M.s i)) :=
            mul_le_mul_of_nonneg_right hcount (mul_nonneg he_pos.le hexp_pos.le)
        _ = commonCarrierScale M (d - k) i * Real.exp (ε * M.s i) := by
            have hexp_add : Real.exp ((ε / 2) * M.s i) *
                Real.exp ((ε / 2) * M.s i) = Real.exp (ε * M.s i) := by
              rw [← Real.exp_add]
              congr 1
              linarith [heta]
            calc Real.exp ((ε / 2) * M.s i) * (commonCarrierScale M (d - k) i *
                Real.exp ((ε / 2) * M.s i))
                = commonCarrierScale M (d - k) i *
                  (Real.exp ((ε / 2) * M.s i) * Real.exp ((ε / 2) * M.s i)) := by
                  ring
              _ = commonCarrierScale M (d - k) i * Real.exp (ε * M.s i) := by
                  rw [hexp_add]
    have hCcard : (C.card : ℝ) ≤
        commonCarrierScale M (d - k) i * Real.exp (ε * M.s i) := by
      calc (C.card : ℝ) ≤ (U.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hCsubU
        _ ≤ ∑ X ∈ T.sources i, ((TrackD.pieceCarrierFamily X (d - k)).card : ℝ) :=
            hUcard_le
        _ ≤ ∑ X ∈ T.sources i, ∑ Z ∈ TrackD.pieceCarrierFamily X (d - k),
              (Z.degree : ℝ) := hsum_le
        _ ≤ commonCarrierScale M (d - k) i * Real.exp (ε * M.s i) := htotal
    simpa only [commonCarrierScale] using hCcard
  · intro q hqP hex
    simp only [hCdef, Finset.mem_filter]
    constructor
    ·
      obtain ⟨Xpiece, hXmem, hqmem⟩ := Finset.mem_biUnion.mp hqP
      have hXunion : Xpiece ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_left _ hXmem
      obtain ⟨hcarr, hpt⟩ := W.supported i Xpiece hXunion q hqmem
      have hmemFam : W.owner i q ∈ TrackD.pieceCarrierFamily Xpiece (d - k) := by
        rw [TrackD.mem_pieceCarrierFamily]
        exact ⟨hcarr, q, hqmem, hpt⟩
      simp only [hUdef, Finset.mem_biUnion]
      exact ⟨Xpiece, hXmem, hmemFam⟩
    · exact hex
theorem outer_carrier_regular {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    {jW : ℕ} {τ : ℝ} (W : CommonPhysicalSequence T M jW τ)
    (k : ℕ) (i : ℕ) (p : RPoint d) (X : AffineVariety d)
    (hp : p ∈ W.sources i ∪ W.targets i)
    (hX : X.IsIrreducible ∧ X.dimension = k)
    (hmem : TrackD.toC p ∈ X.points)
    (hown : W.owner i p = X) :
    X.IsSmoothAt (TrackD.toC p) ∧
      ∀ Y : AffineVariety d, TrackD.PoolCarrier (T.sources i ∪ T.targets i) jW Y →
        Y.IsIrreducible → Y.dimension = k → TrackD.toC p ∈ Y.points → Y = X := by
  have hcase : ∃ pl : Finset (TrackD.Piece d), pl ⊆ T.sources i ∪ T.targets i ∧
      p ∈ TrackD.poolPts pl ∧ TrackD.JacRegularAt (T.sources i ∪ T.targets i) jW
        (W.equations i) (W.minor i) (TrackD.toC p) := by
    rcases Finset.mem_union.mp hp with h | h
    · simp only [CommonPhysicalSequence.sources, retainedCommonPool, Finset.mem_filter] at h
      exact ⟨T.sources i, Finset.subset_union_left, h.1, h.2.1⟩
    · simp only [CommonPhysicalSequence.targets, retainedCommonPool, Finset.mem_filter] at h
      exact ⟨T.targets i, Finset.subset_union_right, h.1, h.2.1⟩
  obtain ⟨pl, hpl, hppool, hreg⟩ := hcase
  obtain ⟨_, Z, ⟨_, _⟩, huniq, hsm, _⟩ := hreg
  obtain ⟨Xp, hXp, hpXp⟩ := Finset.mem_biUnion.mp hppool
  obtain ⟨hcarr, hpown⟩ := W.supported i Xp (hpl hXp) p hpXp
  have hownZ : W.owner i p = Z := huniq _ ⟨⟨Xp, hpl hXp, hcarr, p, hpXp, hpown⟩, hpown⟩
  have hXZ : X = Z := hown.symm.trans hownZ
  subst hXZ
  refine ⟨hsm, ?_⟩
  intro Y hY _ _ hpY
  exact huniq Y ⟨hY, hpY⟩
theorem outer_chart_restriction {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (houter : ∀ i, T.IsOuter i) (hs : ∀ i, M.s i = Real.log (regime.B i))
    {j : ℕ} {τ : ℝ} (W : CommonPhysicalSequence T M (j + 1) τ)
    (k : ℕ) (hk : 1 ≤ k ∧ k + 1 < d) (hkj : k + j + 1 = d)
    (htop : ∀ a : Fin d, j < a.val → M.b a = 1)
    (ρ ε : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    (i₀ : Fin d) (ρ' : ℝ) (hρ' : 0 < ρ') :
    ∀ᶠ i in atTop, ∃ chart : OuterChartCert T M k i j i₀ ρ ε ρ' τ,
      chart.W = W := by
  classical
  have hd : 3 ≤ d := regime.dimension_ge_three
  have hj1 : j + 1 < d := by omega
  have hdk : d - (j + 1) = k := by omega
  have hkj1 : d - (j + 1) + 1 < d := by omega
  obtain ⟨L, hLmassEv⟩ := selected_common_chart_graph_mass W hj1 hkj1 ε hε
  have hjeq : j + 1 = d - k := by omega
  let W' : CommonPhysicalSequence T M (d - k) τ :=
    { equations := W.equations,
      minor := W.minor,
      owner := W.owner,
      supported := fun i => by rw [← hjeq]; exact W.supported i,
      terminal := fun hdk i q hq Y hY => W.terminal (hjeq.trans hdk) i q hq Y hY,
      tests := by rw [← hjeq]; exact W.tests,
      source_omissions := by rw [← hjeq]; exact W.source_omissions,
      target_omissions := by rw [← hjeq]; exact W.target_omissions }
  have hWowner_eq : ∀ i (q : RPoint d), W'.owner i q = W.owner i q := fun i q => rfl
  obtain ⟨Cdeg, hCdeg, hCpair⟩ := mo_chart_product_image_degree_const_full i₀ k hk.1
  by_cases hk2 : 2 ≤ k
  ·
    set ε₀ : ℝ := min ε 1 / 4 with hε₀def
    have hminpos : 0 < min ε 1 := lt_min hε one_pos
    have hε₀pos : 0 < ε₀ := by positivity
    have hε₀leε : ε₀ ≤ ε := by
      calc ε₀ = min ε 1 / 4 := rfl
        _ ≤ min ε 1 := by
            have h0 := le_of_lt hminpos
            have h14 : (1 / 4 : ℝ) ≤ 1 := by norm_num
            calc min ε 1 / 4 = min ε 1 * (1 / 4) := by ring
              _ ≤ min ε 1 * 1 := by gcongr
              _ = min ε 1 := by ring
        _ ≤ ε := min_le_left _ _
    have hε₀le14 : ε₀ ≤ 1 / 4 := by
      calc ε₀ = min ε 1 / 4 := rfl
        _ ≤ 1 / 4 := by gcongr; exact min_le_right _ _
    have hLowspanEv := outer_lowspan_carrier_count T M k W' hk ε₀ hε₀pos
    have hFlatEv := mo_outer_flat_cap_aux T M houter hs k hk ε₀ hε₀pos hk2
    have hsum : ∑ a ∈ Finset.univ.filter (fun a : Fin d => a.val < j + 1),
        M.b a = -(k : ℝ) := by
      have hsum0 := M.sum_zero
      have hsplit : ∑ a : Fin d, M.b a =
          (∑ a ∈ Finset.univ.filter (fun a : Fin d => a.val < j + 1), M.b a) +
          (∑ a ∈ Finset.univ.filter (fun a : Fin d => ¬ a.val < j + 1), M.b a) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun a : Fin d => a.val < j + 1) M.b]
      have htop_sum : ∑ a ∈ Finset.univ.filter (fun a : Fin d => ¬ a.val < j + 1),
          M.b a = (k : ℝ) := by
        have hcard : (Finset.univ.filter (fun a : Fin d => ¬ a.val < j + 1)).card
            = k := by
          have hkj' : j + 1 + k = d := by omega
          have : Finset.univ.filter (fun a : Fin d => ¬ a.val < j + 1) =
              Finset.Ioi (⟨j, by omega⟩ : Fin d) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi,
              Fin.lt_def, not_lt]
            omega
          rw [this, Fin.card_Ioi]
          show d - 1 - j = k
          omega
        have h1 : ∀ a ∈ Finset.univ.filter (fun a : Fin d => ¬ a.val < j + 1),
            M.b a = 1 := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact htop a (by omega)
        rw [Finset.sum_congr rfl h1]
        simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
      linarith
    have hNpow : ∀ i, regime.N i = (regime.B i) ^ d := by
      intro i
      have hN := regime.N_pos i
      have hd0 : d ≠ 0 := by omega
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      have hB : regime.B i = (regime.N i) ^ (1 / (d : ℝ)) := rfl
      rw [hB, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN)]
      have : (1 / (d : ℝ)) * (d : ℝ) = 1 := by
        rw [one_div, inv_mul_cancel₀ hd']
      rw [this, Real.rpow_one]
    have hexp_eq : ∀ i, TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
        (regime.B i) ^ (k + 1) / (regime.N i) =
        Real.exp ((1 - (k : ℝ)) * M.s i) := by
      intro i
      have hcard : (Finset.univ.filter (fun a : Fin d => a.val < j + 1)).card
          = j + 1 := by
        have : Finset.univ.filter (fun a : Fin d => a.val < j + 1) =
            Finset.Iio (⟨j + 1, by omega⟩ : Fin d) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
            Fin.lt_def]
        rw [this, Fin.card_Iio]
      have hBpos : 0 < regime.B i := regime.B_pos i
      simp only [TrackD.eScale, TrackD.cutScale, TrackD.testDeg]
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, hcard]
      rw [← Real.exp_sum]
      have hBne : regime.B i ≠ 0 := ne_of_gt hBpos
      rw [hNpow i]
      have hpow : (regime.B i) ^ (j + 1) * Real.exp (∑ x ∈ Finset.univ.filter
          (fun a : Fin d => a.val < j + 1), M.b x * M.s i) * (regime.B i) ^ (k + 1) /
          (regime.B i) ^ d = regime.B i * Real.exp (∑ x ∈ Finset.univ.filter
          (fun a : Fin d => a.val < j + 1), M.b x * M.s i) := by
        have hinner : (regime.B i) ^ (j + 1) * (regime.B i) ^ (k + 1) /
            (regime.B i) ^ d = regime.B i := by
          have : j + 1 + (k + 1) = d + 1 := by omega
          rw [← pow_add, this, pow_succ']
          field_simp
        have hrw : (regime.B i) ^ (j + 1) * Real.exp (∑ x ∈ Finset.univ.filter
            (fun a : Fin d => a.val < j + 1), M.b x * M.s i) * (regime.B i) ^ (k + 1) /
            (regime.B i) ^ d =
            ((regime.B i) ^ (j + 1) * (regime.B i) ^ (k + 1) / (regime.B i) ^ d) *
              Real.exp (∑ x ∈ Finset.univ.filter
                (fun a : Fin d => a.val < j + 1), M.b x * M.s i) := by
          ring
        rw [hrw, hinner]
      rw [hpow]
      have hexpsum : ∑ x ∈ Finset.univ.filter (fun a : Fin d => a.val < j + 1),
          M.b x * M.s i =
          (∑ x ∈ Finset.univ.filter (fun a : Fin d => a.val < j + 1), M.b x) *
            M.s i := by
        rw [Finset.sum_mul]
      rw [hexpsum, hsum, hs i]
      nth_rewrite 1 [← Real.exp_log hBpos]
      have : Real.exp (Real.log (regime.B i)) *
          Real.exp (-(k : ℝ) * Real.log (regime.B i))
          = Real.exp ((1 - (k : ℝ)) * Real.log (regime.B i)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      exact this
    have hθ₀ : 0 < (1 / 4 : ℝ) := by norm_num
    have hPoolLowEv : ∀ᶠ i in atTop,
        regime.N i * Real.exp (-(1 / 4) * M.s i) ≤
          ((TrackD.poolPts (T.sources i)).card : ℝ) := by
      have hlow := M.source_size.1 (1 / 4) hθ₀
      filter_upwards [hlow] with i hi
      simpa only using hi ()
    have hcneg : (1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4 < 0 := by
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hε0 : ε₀ ≤ 1 / 4 := hε₀le14
      linarith
    have hExpTendsto : Filter.Tendsto
        (fun i => Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i))
        atTop (𝓝 0) := by
      have hcpos : 0 < -((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) := by linarith
      have htop : Filter.Tendsto
          (fun i => -((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i)
          atTop atTop :=
        M.width_grows.const_mul_atTop hcpos
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp htop
      simpa only [Function.comp_def, neg_mul, neg_neg] using h
    have hRatioEv : ∀ᶠ i in atTop,
        Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) ≤ ρ := by
      exact hExpTendsto.eventually (Iic_mem_nhds hρ)
    have h1mρ : 0 < 1 - ρ := by linarith
    set ηG : ℝ := ρ' * (1 - ρ) ^ 2 / 9 with hηGdef
    have hηGpos : 0 < ηG := by positivity
    have hRetainEv := common_retained_pair_omissions W ηG hηGpos
    have hListEv := common_list_pair_loss W L ηG hηGpos
    have hRatioSmallEv : ∀ᶠ i in atTop,
        Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) ≤ ηG := by
      exact hExpTendsto.eventually (Iic_mem_nhds hηGpos)
    have hBudgetsEv : ∀ᶠ i in atTop, CommonCarrierBudgets W i (ε / 4) :=
      selected_common_carrier_budgets W (by omega) (ε / 4) (by positivity)
    have hCabsorbEv : ∀ᶠ i in atTop, Cdeg ≤ Real.exp ((ε / 2) * M.s i) := by
      have hexp : Filter.Tendsto (fun i => Real.exp ((ε / 2) * M.s i)) atTop atTop :=
        Real.tendsto_exp_atTop.comp
          (M.width_grows.const_mul_atTop (half_pos hε))
      exact hexp.eventually (Filter.eventually_ge_atTop Cdeg)
    filter_upwards [hLowspanEv, hFlatEv, hPoolLowEv, hRatioEv, hRatioSmallEv,
      hRetainEv, hListEv, hLmassEv, hBudgetsEv, hCabsorbEv] with i hLowspan hFlat hPoolLow hRatio
      hRatioSmall hRetain hList hLmass hBudgets hCabsorb
    have hLmass0 := hLmass i₀
    obtain ⟨C, hClow, hCcount0, hCcover⟩ := hLowspan
    have hspos : 0 < M.s i := M.width_pos i
    have hCcount : ((C.card : ℝ)) ≤ TrackD.eScale (regime.B i) (M.s i) M.b (d - k) *
        Real.exp (ε * M.s i) := by
      have hle : Real.exp (ε₀ * M.s i) ≤ Real.exp (ε * M.s i) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hspos.le
        linarith [hε₀leε]
      have he0 : 0 ≤ TrackD.eScale (regime.B i) (M.s i) M.b (d - k) := by
        unfold TrackD.eScale TrackD.cutScale TrackD.testDeg
        apply Finset.prod_nonneg
        intro _ _
        apply mul_nonneg (regime.B_pos i).le (Real.exp_pos _).le
      calc ((C.card : ℝ)) ≤ TrackD.eScale (regime.B i) (M.s i) M.b (d - k) *
            Real.exp (ε₀ * M.s i) := hCcount0
        _ ≤ TrackD.eScale (regime.B i) (M.s i) M.b (d - k) *
            Real.exp (ε * M.s i) :=
          mul_le_mul_of_nonneg_left hle he0
    have hCapDef : ∀ X ∈ C, ∃ Ff : AffineSubspace ℂ (Point d),
        X.points ⊆ ↑Ff ∧ (((TrackD.poolPts (T.sources i)).filter
          (fun q => TrackD.toC q ∈ Ff)).card : ℝ) ≤
          (regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i) := by
      intro X hX
      obtain ⟨Ff0, hle0, hsub0⟩ := hClow X hX
      have hcard0 := hFlat Ff0 hle0
      exact ⟨Ff0, hsub0, hcard0⟩
    have hdel : (C.card : ℝ) *
        ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) ≤
        ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) := by
      have hBpos : 0 < regime.B i := regime.B_pos i
      have hNpos : 0 < regime.N i := regime.N_pos i
      have heScale0 : 0 ≤ TrackD.eScale (regime.B i) (M.s i) M.b (d - k) := by
        unfold TrackD.eScale TrackD.cutScale TrackD.testDeg
        apply Finset.prod_nonneg
        intro _ _
        apply mul_nonneg hBpos.le (Real.exp_pos _).le
      have hcap0 : 0 ≤ (regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i) :=
        mul_nonneg (pow_nonneg hBpos.le _) (Real.exp_pos _).le
      have hpool0 : 0 ≤ ((TrackD.poolPts (T.sources i)).card : ℝ) :=
        Nat.cast_nonneg _
      have heScale_eq : TrackD.eScale (regime.B i) (M.s i) M.b (d - k) =
          TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) := by
        congr 1
        omega
      have hCC : (C.card : ℝ) *
          ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) ≤
          TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
            (regime.B i) ^ (k + 1) * Real.exp (2 * ε₀ * M.s i) := by
        have h1 : (C.card : ℝ) ≤ TrackD.eScale (regime.B i) (M.s i) M.b (d - k) *
            Real.exp (ε₀ * M.s i) := hCcount0
        rw [heScale_eq] at h1
        have hexp2 : Real.exp (ε₀ * M.s i) * Real.exp (ε₀ * M.s i) =
            Real.exp (2 * ε₀ * M.s i) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc (C.card : ℝ) * ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i))
            ≤ (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
                Real.exp (ε₀ * M.s i)) *
              ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) :=
              mul_le_mul_of_nonneg_right h1 hcap0
          _ = TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
              (regime.B i) ^ (k + 1) * Real.exp (2 * ε₀ * M.s i) := by
              rw [mul_assoc, mul_assoc, mul_comm ((regime.B i) ^ (k + 1)) _,
                ← mul_assoc, ← hexp2]
              ring
      have hprod_eq : TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
          (regime.B i) ^ (k + 1) =
          regime.N i * Real.exp ((1 - (k : ℝ)) * M.s i) := by
        have h := hexp_eq i
        have hNne : regime.N i ≠ 0 := ne_of_gt hNpos
        have h2 : TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
            (regime.B i) ^ (k + 1) / regime.N i =
            Real.exp ((1 - (k : ℝ)) * M.s i) := h
        calc TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
              (regime.B i) ^ (k + 1)
            = (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
                (regime.B i) ^ (k + 1) / regime.N i) * regime.N i := by
              field_simp
          _ = Real.exp ((1 - (k : ℝ)) * M.s i) * regime.N i := by rw [h2]
          _ = regime.N i * Real.exp ((1 - (k : ℝ)) * M.s i) := by ring
      have hexp_split : Real.exp ((1 - (k : ℝ)) * M.s i) *
          Real.exp (2 * ε₀ * M.s i) =
          Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) *
            Real.exp (-(1 / 4) * M.s i) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hNexp : regime.N i * Real.exp ((1 - (k : ℝ)) * M.s i) *
          Real.exp (2 * ε₀ * M.s i) =
          (regime.N i * Real.exp (-(1 / 4) * M.s i)) *
            Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) := by
        rw [mul_assoc, hexp_split]
        ring
      have hle1 : TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
          (regime.B i) ^ (k + 1) * Real.exp (2 * ε₀ * M.s i) ≤
          (regime.N i * Real.exp (-(1 / 4) * M.s i)) *
            Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) := by
        rw [← hNexp, ← hprod_eq]
      have hle2 : (regime.N i * Real.exp (-(1 / 4) * M.s i)) *
          Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) ≤
          ((TrackD.poolPts (T.sources i)).card : ℝ) *
            Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) := by
        apply mul_le_mul_of_nonneg_right hPoolLow (Real.exp_pos _).le
      have hle3 : ((TrackD.poolPts (T.sources i)).card : ℝ) *
          Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) ≤
          ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hRatio hpool0
        simpa only [mul_comm] using h
      exact le_trans hCC (le_trans hle1 (le_trans hle2 hle3))
    have hsmall : ∀ q : RPoint d, q ∈ TrackD.poolPts (T.sources i) →
        (∃ Ff : AffineSubspace ℂ (Point d), Module.finrank ℂ Ff.direction ≤ k + 1 ∧
          (W.owner i q).points ⊆ ↑Ff) → W.owner i q ∈ C := by
      intro q hqP hex
      have hex' : ∃ Ff : AffineSubspace ℂ (Point d),
          Module.finrank ℂ Ff.direction ≤ k + 1 ∧
          (W'.owner i q).points ⊆ ↑Ff := by
        obtain ⟨Ff0, hle0, hsub0⟩ := hex
        refine ⟨Ff0, hle0, ?_⟩
        rw [hWowner_eq]
        exact hsub0
      have hmem : W'.owner i q ∈ C := hCcover q hqP hex'
      rw [hWowner_eq] at hmem
      exact hmem
    have hCcount_shrink : ((C.card : ℝ)) ≤
        TrackD.eScale (regime.B i) (M.s i) M.b (d - k) *
          Real.exp (ε * M.s i) := by
      have heq : TrackD.eScale (regime.B i) (M.s i) M.b (d - k) =
          TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) := by
        congr 1
        omega
      exact hCcount
    have hownsup : TrackD.CarrierAssignment (T.sources i ∪ T.targets i) (j + 1)
        (W.owner i) := W.supported i
    have hcap_shrink : ∀ X ∈ C, ∃ Ff : AffineSubspace ℂ (Point d),
        X.points ⊆ ↑Ff ∧ (((TrackD.poolPts (T.sources i)).filter
          (fun q => TrackD.toC q ∈ Ff)).card : ℝ) ≤
          (regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i) :=
      hCapDef
    set Ppool : Finset (RPoint d) := TrackD.poolPts (T.sources i) with hPpooldef
    let FfC : AffineVariety d → AffineSubspace ℂ (Point d) := fun X =>
      if h : X ∈ C then Classical.choose (hCapDef X h) else ⊤
    have hFfCsub : ∀ X ∈ C, X.points ⊆ ↑(FfC X) := by
      intro X hX
      have hspec := Classical.choose_spec (hCapDef X hX)
      simp only [FfC, dif_pos hX] at *
      exact hspec.1
    have hFfCcap : ∀ X ∈ C, (((Ppool.filter
        (fun q => TrackD.toC q ∈ FfC X)).card : ℝ)) ≤
        (regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i) := by
      intro X hX
      have hspec := Classical.choose_spec (hCapDef X hX)
      have hFfeq : FfC X = Classical.choose (hCapDef X hX) := by
        simp only [FfC, dif_pos hX]
      rw [hFfeq]
      have hPeq : Ppool = TrackD.poolPts (T.sources i) := hPpooldef.symm
      simpa only [hPeq] using hspec.2
    set Dpool : Finset (RPoint d) :=
      Ppool.filter (fun q => 2 ≤ k ∧ W.owner i q ∈ C) with hDpooldef
    set Spool : Finset (RPoint d) := Ppool \ Dpool with hSpooldef
    set Rpool : Finset (AffineVariety d × AffineVariety d) :=
      (outerSelectedGraph T i).image
        (fun pq => (W.owner i pq.1, W.owner i pq.2)) with hRpooldef
    have hj1le2 : j + 1 ≤ d := by omega
    have hdim_eq2 : d - (j + 1) = k := by omega
    have hpiece_good2 : ∀ X ∈ T.sources i ∪ T.targets i,
        TrackD.PieceGood (regime.P i) (selectionTolerance (T.precision i))
          (selectionTolerance (T.precision i)) (selectionScale (T.precision i)) X := by
      intro X hX
      have hmem : X ∈ (T.partition i).pieces := by
        rcases Finset.mem_union.mp hX with h | h
        · exact (T.certificate i).sources_subset h
        · exact (T.certificate i).targets_subset h
      exact ((T.certificate i).good.pieces_good X hmem).1
    have hown_pure2 : ∀ q : RPoint d, ∀ X : TrackD.Piece d,
        X ∈ T.sources i ∪ T.targets i → q ∈ X.pts →
        (W.owner i q).IsIrreducible ∧ (W.owner i q).dimension = k := by
      intro q X hXmem hqmem
      obtain ⟨hcarr, hpt⟩ := hownsup X hXmem q hqmem
      have hgood := hpiece_good2 X hXmem
      have hvan : ∀ a : Fin d,
          MvPolynomial.eval (TrackD.toC q) (X.path.cut a) = 0 :=
        fun a => hgood.vanish q hqmem a
      have hprop : X.path.ProperAt (TrackD.toC q) := hgood.proper q hqmem
      have hlocal : W.owner i q ∈ X.path.localCarriers (j + 1) (TrackD.toC q) :=
        ⟨hcarr, hpt⟩
      have hpure := TrackD.prof_partition_pure X q hqmem hvan hprop
        (j + 1) hj1le2 (W.owner i q) hlocal
      rw [hdim_eq2] at hpure
      exact hpure
    have hDsubP2 : Dpool ⊆ Ppool := Finset.filter_subset _ _
    have hSsubP2 : Spool ⊆ Ppool := Finset.sdiff_subset
    have hRpure2 : ∀ r ∈ Rpool,
        r.1.IsIrreducible ∧ r.1.dimension = k ∧
        r.2.IsIrreducible ∧ r.2.dimension = k := by
      intro r hr
      simp only [hRpooldef, Finset.mem_image] at hr
      obtain ⟨pq, hpq, rfl⟩ := hr
      have h1P : pq.1 ∈ Ppool := by
        simp only [outerSelectedGraph, Finset.mem_filter, Finset.mem_product,
          hPpooldef] at hpq
        exact hpq.1.1
      have h2P : pq.2 ∈ TrackD.poolPts (T.targets i) := by
        simp only [outerSelectedGraph, Finset.mem_filter, Finset.mem_product] at hpq
        exact hpq.1.2
      obtain ⟨X1, hX1mem, hq1mem⟩ := Finset.mem_biUnion.mp h1P
      have hX1union : X1 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_left _ hX1mem
      have hpure1 := hown_pure2 pq.1 X1 hX1union hq1mem
      obtain ⟨X2, hX2mem, hq2mem⟩ := Finset.mem_biUnion.mp h2P
      have hX2union : X2 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_right _ hX2mem
      have hpure2 := hown_pure2 pq.2 X2 hX2union hq2mem
      exact ⟨hpure1.1, hpure1.2, hpure2.1, hpure2.2⟩
    have hRirr2 : ∀ r ∈ Rpool, r.1.IsIrreducible ∧ r.2.IsIrreducible := by
      intro r hr
      obtain ⟨h1, _, h2, _⟩ := hRpure2 r hr
      exact ⟨h1, h2⟩
    have hRdim2 : ∀ r ∈ Rpool, r.1.dimension = k ∧ r.2.dimension = k := by
      intro r hr
      obtain ⟨_, h1, _, h2⟩ := hRpure2 r hr
      exact ⟨h1, h2⟩
    have hownfull2 : ∀ pq ∈ outerSelectedGraph T i,
        ∃ r ∈ Rpool, W.owner i pq.1 = r.1 ∧ W.owner i pq.2 = r.2 := by
      intro pq hpq
      exact ⟨(W.owner i pq.1, W.owner i pq.2),
        Finset.mem_image.mpr ⟨pq, hpq, rfl⟩, rfl, rfl⟩
    have hspan2 : 2 ≤ k → ∀ q ∈ Spool,
        ¬ ∃ Ff : AffineSubspace ℂ (Point d),
          Module.finrank ℂ Ff.direction ≤ k + 1 ∧ (W.owner i q).points ⊆ ↑Ff := by
      intro hk2' q hqS hex
      obtain ⟨Ff0, hle, hsub⟩ := hex
      have hqP : q ∈ Ppool := hSsubP2 hqS
      have hmemC : W.owner i q ∈ C := hsmall q hqP ⟨Ff0, hle, hsub⟩
      have hqD : q ∈ Dpool := Finset.mem_filter.mpr ⟨hqP, hk2', hmemC⟩
      simp only [hSpooldef, Finset.mem_sdiff] at hqS
      exact hqS.2 hqD
    have hScard2 : (1 - ρ) * (Ppool.card : ℝ) ≤ (Spool.card : ℝ) := by
      have hDcover2 : Dpool ⊆ C.biUnion
          (fun X => Ppool.filter (fun q => TrackD.toC q ∈ FfC X)) := by
        intro q hqD
        simp only [hDpooldef, Finset.mem_filter] at hqD
        obtain ⟨hqP, _, hownC⟩ := hqD
        obtain ⟨Xpiece, hXmem, hqmem⟩ := Finset.mem_biUnion.mp hqP
        have hXunion : Xpiece ∈ T.sources i ∪ T.targets i :=
          Finset.mem_union_left _ hXmem
        obtain ⟨_, hpt⟩ := hownsup Xpiece hXunion q hqmem
        have hsub := hFfCsub (W.owner i q) hownC
        have hmemFf : TrackD.toC q ∈ FfC (W.owner i q) := hsub hpt
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨W.owner i q, hownC, hqP, hmemFf⟩
      have hDcard2 : (Dpool.card : ℝ) ≤ (C.card : ℝ) *
          ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) := by
        have h1 : Dpool.card ≤
            (C.biUnion (fun X => Ppool.filter
              (fun q => TrackD.toC q ∈ FfC X))).card :=
          Finset.card_le_card hDcover2
        have hnat : (C.biUnion (fun X => Ppool.filter
            (fun q => TrackD.toC q ∈ FfC X))).card ≤
            ∑ X ∈ C, (Ppool.filter (fun q => TrackD.toC q ∈ FfC X)).card :=
          Finset.card_biUnion_le
        have h2 : ((C.biUnion (fun X => Ppool.filter
            (fun q => TrackD.toC q ∈ FfC X))).card : ℝ) ≤
            ∑ X ∈ C, ((Ppool.filter
              (fun q => TrackD.toC q ∈ FfC X)).card : ℝ) := by
          exact_mod_cast hnat
        have h3 : ∑ X ∈ C, ((Ppool.filter
            (fun q => TrackD.toC q ∈ FfC X)).card : ℝ) ≤
            (C.card : ℝ) * ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) := by
          have hle : ∀ X ∈ C, ((Ppool.filter
              (fun q => TrackD.toC q ∈ FfC X)).card : ℝ) ≤
              (regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i) :=
            fun X hX => hFfCcap X hX
          calc ∑ X ∈ C, ((Ppool.filter
                (fun q => TrackD.toC q ∈ FfC X)).card : ℝ)
              ≤ ∑ X ∈ C, (regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i) :=
                Finset.sum_le_sum hle
            _ = (C.card : ℝ) * ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        calc (Dpool.card : ℝ) ≤ ((C.biUnion (fun X => Ppool.filter
              (fun q => TrackD.toC q ∈ FfC X))).card : ℝ) := by
                exact_mod_cast h1
          _ ≤ _ := h2
          _ ≤ _ := h3
      have hSD : Spool.card + Dpool.card = Ppool.card :=
        Finset.card_sdiff_add_card_eq_card hDsubP2
      have hDle : (Dpool.card : ℝ) ≤ ρ * (Ppool.card : ℝ) :=
        le_trans hDcard2 hdel
      have hSDreal : (Spool.card : ℝ) + (Dpool.card : ℝ) = (Ppool.card : ℝ) := by
        exact_mod_cast hSD
      linarith
    have hSsub_goal2 : Spool ⊆ TrackD.poolPts (T.sources i) := by
      simpa only [hPpooldef] using hSsubP2
    have hScard_goal2 : (1 - ρ) * ((TrackD.poolPts (T.sources i)).card : ℝ) ≤
        (Spool.card : ℝ) := by
      simpa only [hPpooldef] using hScard2
    let pool : OuterPoolData T M k i j ρ ε :=
      ⟨Spool, Rpool, W.owner i, hkj, hSsub_goal2, hScard_goal2, hownsup,
        hRirr2, hRdim2, hownfull2, hspan2⟩
    have hSTEq : T.targets i = T.sources i := (houter i).1.symm
    set Sel : Finset (RPoint d × RPoint d) := outerSelectedGraph T i with hSeldef
    set Filt : Finset (RPoint d × RPoint d) := Sel.filter (fun pq =>
      (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) with hFiltdef
    set G : Finset (RPoint d × RPoint d) := Filt.filter (fun pq =>
      pq.1 ∈ pool.S ∧ pq.2 ∈ pool.S ∧ pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i ∧
        W.owner i pq.2 ∈ L.lists i (W.owner i pq.1)) with hGdef
    set U : Finset (AffineVariety (d + d)) :=
      commonChartImages W L i i₀ with hUdef
    obtain ⟨hUpure, hGraphMass⟩ := hLmass0
    have hUpure2k : AffineFamily.IsPure U (2 * k) := by
      have hdk2 : d - (j + 1) = k := by omega
      simpa only [hUdef, hdk2] using hUpure
    have hGsub : G ⊆ outerSelectedGraph T i := by
      simp only [hGdef, hFiltdef, hSeldef]
      exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hGmem : ∀ pq ∈ G, pq.1 ∈ pool.S ∧ pq.2 ∈ pool.S := by
      intro pq hpq
      simp only [hGdef, Finset.mem_filter] at hpq
      exact ⟨hpq.2.1, hpq.2.2.1⟩
    have hchart : ∀ pq ∈ G, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 := by
      intro pq hpq
      simp only [hGdef, hFiltdef, Finset.mem_filter] at hpq
      exact hpq.1.2
    have hGpoolsList : ∀ pq ∈ G, pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i ∧
        W.owner i pq.2 ∈ L.lists i (W.owner i pq.1) := by
      intro pq hpq
      simp only [hGdef, Finset.mem_filter] at hpq
      exact ⟨hpq.2.2.2.1, hpq.2.2.2.2.1, hpq.2.2.2.2.2⟩
    have hWownF : ∀ q : TrackD.Pt d, W.owner i q = pool.own q := fun q => rfl
    have hown : ∀ pq ∈ G, ∃ r ∈ pool.R, pool.own pq.1 = r.1 ∧ pool.own pq.2 = r.2 := by
      intro pq hpq
      have hpqSel : pq ∈ outerSelectedGraph T i := hGsub hpq
      obtain ⟨r, hr, h1, h2⟩ := pool.hownfull pq hpqSel
      exact ⟨r, hr, h1, h2⟩
    have hU : ∀ W0 ∈ U, W0.IsIrreducible ∧ W0.dimension = 2 * k := by
      intro W0 hW0
      exact hUpure2k W0 hW0
    have hUdeg : ((AffineFamily.degree U : ℚ) : ℝ) ≤
        (1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
          Real.exp (ε * M.s i) := by
      have hpair : ∀ X ∈ W.sourceCarriers i, ∀ Y ∈ L.lists i X,
          X.IsIrreducible → X.dimension = k → Y.IsIrreducible → Y.dimension = k →
          (∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0) →
          ((commonProductImage i₀ X Y).degree : ℝ) ≤
            Cdeg * (X.degree : ℝ) * (Y.degree : ℝ) := by
        intro X hX Y hY hXi hXd hYi hYd hch
        have hZmem : commonProductImage i₀ X Y ∈ U := by
          simp only [hUdef, commonChartImages, Finset.mem_biUnion]
          refine ⟨X, hX, Finset.mem_image.mpr ⟨Y, ?_, rfl⟩⟩
          exact Finset.mem_filter.mpr ⟨hY, hch⟩
        exact hCpair X Y hXi hXd hYi hYd hch (hUpure2k _ hZmem).2
      have hfam := mo_chart_family_degree_le W L k hk.1 (by omega : d - (j + 1) = k)
        (by omega : j + 1 ≤ d) i i₀ ρ hρ hε Cdeg hCdeg hpair hBudgets hUpure2k hCabsorb
      simpa only [commonCarrierScale] using hfam
    have hUmem : ∀ pq ∈ G, commonProductImage i₀ (W.owner i pq.1)
        (W.owner i pq.2) ∈ U := by
      intro pq hpq
      have hWsWt := hGpoolsList pq hpq
      obtain ⟨hWs, hWt, hlist⟩ := hWsWt
      have hch := hchart pq hpq
      have hXmem : W.owner i pq.1 ∈ W.sourceCarriers i := by
        simp only [CommonPhysicalSequence.sourceCarriers, commonOwnerFamily]
        exact Finset.mem_image.mpr ⟨pq.1, hWs, rfl⟩
      have hPsrc1 : pq.1 ∈ TrackD.poolPts (T.sources i) := by
        have hsub : W.sources i ⊆ TrackD.poolPts (T.sources i) :=
          Finset.filter_subset _ _
        exact hsub hWs
      have hPsrc2 : pq.2 ∈ TrackD.poolPts (T.targets i) := by
        have hsub : W.targets i ⊆ TrackD.poolPts (T.targets i) :=
          Finset.filter_subset _ _
        exact hsub hWt
      obtain ⟨X1, hX1mem, hq1mem⟩ := Finset.mem_biUnion.mp hPsrc1
      have hX1union : X1 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_left _ hX1mem
      obtain ⟨_, hpt1⟩ := W.supported i X1 hX1union pq.1 hq1mem
      obtain ⟨X2, hX2mem, hq2mem⟩ := Finset.mem_biUnion.mp hPsrc2
      have hX2union : X2 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_right _ hX2mem
      obtain ⟨_, hpt2⟩ := W.supported i X2 hX2union pq.2 hq2mem
      have hYchart : W.owner i pq.2 ∈
          commonChartTargets W L i i₀ (W.owner i pq.1) := by
        simp only [commonChartTargets, Finset.mem_filter]
        refine ⟨hlist, ?_⟩
        exact ⟨TrackD.toC pq.1, hpt1, TrackD.toC pq.2, hpt2, hch⟩
      simp only [hUdef, commonChartImages, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨W.owner i pq.1, hXmem, W.owner i pq.2, hYchart, rfl⟩
    have hlabel : ∀ pq ∈ G, (fun kk =>
        TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)
          (finSumFinEquiv.symm kk)) ∈
            (commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2)).points := by
      intro pq hpq
      have hch := hchart pq hpq
      have hWsWt := hGpoolsList pq hpq
      obtain ⟨hWs, hWt, -⟩ := hWsWt
      have hPsrc1 : pq.1 ∈ TrackD.poolPts (T.sources i) := by
        have hsub : W.sources i ⊆ TrackD.poolPts (T.sources i) :=
          Finset.filter_subset _ _
        exact hsub hWs
      have hPsrc2 : pq.2 ∈ TrackD.poolPts (T.targets i) := by
        have hsub : W.targets i ⊆ TrackD.poolPts (T.targets i) :=
          Finset.filter_subset _ _
        exact hsub hWt
      obtain ⟨X1, hX1mem, hq1mem⟩ := Finset.mem_biUnion.mp hPsrc1
      have hX1union : X1 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_left _ hX1mem
      obtain ⟨_, hpt1⟩ := W.supported i X1 hX1union pq.1 hq1mem
      obtain ⟨X2, hX2mem, hq2mem⟩ := Finset.mem_biUnion.mp hPsrc2
      have hX2union : X2 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_right _ hX2mem
      obtain ⟨_, hpt2⟩ := W.supported i X2 hX2union pq.2 hq2mem
      have hleft_eq : TrackD.productLeft
          (TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2)) =
          TrackD.toC pq.1 := by
        funext i
        simp only [TrackD.productLeft, TrackD.productPoint_inl]
      have hright_eq : TrackD.productRight
          (TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2)) =
          TrackD.toC pq.2 := by
        funext i
        simp only [TrackD.productRight, TrackD.productPoint_inr]
      have hprodmem : TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2) ∈
          (TrackD.productVariety (W.owner i pq.1) (W.owner i pq.2)).points := by
        rw [TrackD.productVariety_points]
        simp only [Set.mem_setOf_eq]
        rw [hleft_eq, hright_eq]
        exact ⟨hpt1, hpt2⟩
      have hdenom : MvPolynomial.eval
          (TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2))
          (TrackD.secantChartDenominator i₀) ≠ 0 := by
        rw [TrackD.eval_secantChartDenominator]
        exact hch
      have hmem : TrackD.rationalPoint (TrackD.secantChartNumerator i₀)
          (TrackD.secantChartDenominator i₀)
          (TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2)) ∈
          (commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2)).points := by
        simp only [commonProductImage]
        exact TrackD.rationalPoint_mem_image _ _ _
          _ hprodmem hdenom
      have hsec := TrackD.rational_secant_label i₀
        (TrackD.toC pq.1) (TrackD.toC pq.2) hch
      have hdir : TrackD.dirChart (LinearMap.proj i₀)
          (TrackD.toC pq.2 - TrackD.toC pq.1) =
          ((TrackD.toC pq.2 - TrackD.toC pq.1) i₀)⁻¹ •
            (TrackD.toC pq.2 - TrackD.toC pq.1) := rfl
      have hlabel_eq : (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1)
          (TrackD.toC pq.2) (finSumFinEquiv.symm kk)) =
          TrackD.rationalPoint (TrackD.secantChartNumerator i₀)
            (TrackD.secantChartDenominator i₀)
            (TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2)) := by
        simp only [TrackD.labelPt, hsec]
        rfl
      rw [hlabel_eq]
      exact hmem
    have hGdel : ((Filt \ G).card : ℝ) ≤ ρ' * (pool.S.card : ℝ) ^ 2 := by
      have hPeq : TrackD.poolPts (T.targets i) = Ppool := by
        rw [hSTEq]
      have hDsmall : (Dpool.card : ℝ) ≤ ηG * (Ppool.card : ℝ) := by
        have hBpos : 0 < regime.B i := regime.B_pos i
        have hNpos : 0 < regime.N i := regime.N_pos i
        have heScale_eq2 : TrackD.eScale (regime.B i) (M.s i) M.b (d - k) =
            TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) := by
          congr 1
          omega
        have hCC2 : (C.card : ℝ) *
            ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) ≤
            regime.N i * Real.exp ((1 - (k : ℝ) + 2 * ε₀) * M.s i) := by
          have h1 : (C.card : ℝ) ≤ TrackD.eScale (regime.B i) (M.s i) M.b (d - k) *
              Real.exp (ε₀ * M.s i) := hCcount0
          rw [heScale_eq2] at h1
          have hcap0 : 0 ≤ (regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i) :=
            mul_nonneg (pow_nonneg hBpos.le _) (Real.exp_pos _).le
          have he0 : 0 ≤ TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) := by
            unfold TrackD.eScale TrackD.cutScale TrackD.testDeg
            apply Finset.prod_nonneg
            intro _ _
            apply mul_nonneg hBpos.le (Real.exp_pos _).le
          have hexp2 : Real.exp (ε₀ * M.s i) * Real.exp (ε₀ * M.s i) =
              Real.exp (2 * ε₀ * M.s i) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have hprod : TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
              (regime.B i) ^ (k + 1) =
              regime.N i * Real.exp ((1 - (k : ℝ)) * M.s i) := by
            have h := hexp_eq i
            have hNne : regime.N i ≠ 0 := ne_of_gt hNpos
            calc TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
                  (regime.B i) ^ (k + 1)
                = (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
                    (regime.B i) ^ (k + 1) / regime.N i) * regime.N i := by
                  field_simp
              _ = Real.exp ((1 - (k : ℝ)) * M.s i) * regime.N i := by rw [h]
              _ = regime.N i * Real.exp ((1 - (k : ℝ)) * M.s i) := by ring
          calc (C.card : ℝ) * ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i))
              ≤ (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
                  Real.exp (ε₀ * M.s i)) *
                ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) :=
                mul_le_mul_of_nonneg_right h1 hcap0
            _ = (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
                  (regime.B i) ^ (k + 1)) * Real.exp (2 * ε₀ * M.s i) := by
                rw [mul_assoc, mul_assoc, mul_comm ((regime.B i) ^ (k + 1)) _,
                  ← mul_assoc, ← hexp2]
                ring
            _ = regime.N i * Real.exp ((1 - (k : ℝ) + 2 * ε₀) * M.s i) := by
                rw [hprod, mul_assoc, ← Real.exp_add]
                congr 1
                ring
        have hDleCC : (Dpool.card : ℝ) ≤ (C.card : ℝ) *
            ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) := by
          have hDcover : Dpool ⊆ C.biUnion
              (fun X => Ppool.filter (fun q => TrackD.toC q ∈ FfC X)) := by
            intro q hqD
            simp only [hDpooldef, Finset.mem_filter] at hqD
            obtain ⟨hqP, _, hownC⟩ := hqD
            obtain ⟨Xpiece, hXmem, hqmem⟩ := Finset.mem_biUnion.mp hqP
            have hXunion : Xpiece ∈ T.sources i ∪ T.targets i :=
              Finset.mem_union_left _ hXmem
            obtain ⟨_, hpt⟩ := hownsup Xpiece hXunion q hqmem
            have hsub := hFfCsub (W.owner i q) hownC
            have hmemFf : TrackD.toC q ∈ FfC (W.owner i q) := hsub hpt
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨W.owner i q, hownC, hqP, hmemFf⟩
          have h1 : Dpool.card ≤
              (C.biUnion (fun X => Ppool.filter
                (fun q => TrackD.toC q ∈ FfC X))).card :=
            Finset.card_le_card hDcover
          have hnat : (C.biUnion (fun X => Ppool.filter
              (fun q => TrackD.toC q ∈ FfC X))).card ≤
              ∑ X ∈ C, (Ppool.filter (fun q => TrackD.toC q ∈ FfC X)).card :=
            Finset.card_biUnion_le
          have h2 : ((C.biUnion (fun X => Ppool.filter
              (fun q => TrackD.toC q ∈ FfC X))).card : ℝ) ≤
              ∑ X ∈ C, ((Ppool.filter
                (fun q => TrackD.toC q ∈ FfC X)).card : ℝ) := by
            exact_mod_cast hnat
          have h3 : ∑ X ∈ C, ((Ppool.filter
              (fun q => TrackD.toC q ∈ FfC X)).card : ℝ) ≤
              (C.card : ℝ) * ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) := by
            have hle : ∀ X ∈ C, ((Ppool.filter
                (fun q => TrackD.toC q ∈ FfC X)).card : ℝ) ≤
                (regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i) :=
              fun X hX => hFfCcap X hX
            calc ∑ X ∈ C, ((Ppool.filter
                  (fun q => TrackD.toC q ∈ FfC X)).card : ℝ)
                ≤ ∑ X ∈ C, (regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i) :=
                  Finset.sum_le_sum hle
              _ = (C.card : ℝ) * ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          calc (Dpool.card : ℝ) ≤ ((C.biUnion (fun X => Ppool.filter
                (fun q => TrackD.toC q ∈ FfC X))).card : ℝ) := by
                  exact_mod_cast h1
            _ ≤ _ := h2
            _ ≤ _ := h3
        have hCCsmall : (C.card : ℝ) *
            ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) ≤
            ηG * (Ppool.card : ℝ) := by
          have hexp_split2 : Real.exp ((1 - (k : ℝ) + 2 * ε₀) * M.s i) =
              Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) *
                Real.exp (-(1 / 4) * M.s i) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have hNexp2 : regime.N i * Real.exp ((1 - (k : ℝ) + 2 * ε₀) * M.s i) =
              (regime.N i * Real.exp (-(1 / 4) * M.s i)) *
                Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) := by
            rw [hexp_split2]
            ring
          have hle1 : regime.N i * Real.exp ((1 - (k : ℝ) + 2 * ε₀) * M.s i) ≤
              (Ppool.card : ℝ) *
                Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) := by
            have hPeq2 : Ppool = TrackD.poolPts (T.sources i) := hPpooldef.symm
            have hlow : regime.N i * Real.exp (-(1 / 4) * M.s i) ≤
                (Ppool.card : ℝ) := by
              simpa only [hPeq2] using hPoolLow
            calc regime.N i * Real.exp ((1 - (k : ℝ) + 2 * ε₀) * M.s i)
                = (regime.N i * Real.exp (-(1 / 4) * M.s i)) *
                    Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) := by
                  rw [← hNexp2]
                _ ≤ (Ppool.card : ℝ) *
                    Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) :=
                  mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le
          have hle2 : (Ppool.card : ℝ) *
              Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) ≤
              ηG * (Ppool.card : ℝ) := by
            have hP0 : 0 ≤ (Ppool.card : ℝ) := Nat.cast_nonneg _
            have h := mul_le_mul_of_nonneg_left hRatioSmall hP0
            simpa only [mul_comm] using h
          calc (C.card : ℝ) * ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i))
              ≤ regime.N i * Real.exp ((1 - (k : ℝ) + 2 * ε₀) * M.s i) := by
                have h := hCC2
                exact h
            _ ≤ (Ppool.card : ℝ) *
                Real.exp (((1 : ℝ) - (k : ℝ) + 2 * ε₀ + 1 / 4) * M.s i) := by
                exact hle1
            _ ≤ ηG * (Ppool.card : ℝ) := hle2
        calc (Dpool.card : ℝ) ≤ (C.card : ℝ) *
              ((regime.B i) ^ (k + 1) * Real.exp (ε₀ * M.s i)) := hDleCC
          _ ≤ ηG * (Ppool.card : ℝ) := hCCsmall
      have hPcard0 : 0 ≤ (Ppool.card : ℝ) := Nat.cast_nonneg _
      have hScard0 : 0 ≤ (pool.S.card : ℝ) := Nat.cast_nonneg _
      have hSge : (1 - ρ) * (Ppool.card : ℝ) ≤ (pool.S.card : ℝ) := by
        simpa only using hScard2
      have hWsP : W.sources i ⊆ Ppool := Finset.filter_subset _ _
      have hWtP : W.targets i ⊆ Ppool := by
        have hsub : W.targets i ⊆ TrackD.poolPts (T.targets i) :=
          Finset.filter_subset _ _
        rw [hPeq] at hsub
        simpa only [hPeq] using hsub
      have hSelPP : Sel ⊆ Ppool ×ˢ Ppool := by
        intro pq hpq
        simp only [hSeldef, outerSelectedGraph, Finset.mem_filter,
          Finset.mem_product] at hpq ⊢
        obtain ⟨⟨h1, h2⟩, -⟩ := hpq
        refine ⟨h1, ?_⟩
        rw [← hPeq]
        exact h2
      have hFiltPP : Filt ⊆ Ppool ×ˢ Ppool :=
        (Finset.filter_subset _ _).trans hSelPP
      have hAcard : (((Ppool ×ˢ Ppool) \ (pool.S ×ˢ pool.S)).card : ℝ) ≤
          2 * (Dpool.card : ℝ) * (Ppool.card : ℝ) := by
        have hPS : Ppool \ pool.S = Dpool := by
          have hSeq : pool.S = Spool := rfl
          have hDeq : Dpool ⊆ Ppool := hDsubP2
          rw [hSeq, hSpooldef]
          ext q
          constructor
          · intro hq
            obtain ⟨hqP, hqnS⟩ := Finset.mem_sdiff.mp hq
            by_cases hqD : q ∈ Dpool
            · exact hqD
            · exfalso
              have hqS : q ∈ Spool :=
                Finset.mem_sdiff.mpr ⟨hqP, hqD⟩
              exact hqnS hqS
          · intro hq
            have hqP : q ∈ Ppool := hDeq hq
            have hqnS : q ∉ Spool := by
              intro hqS
              have hqDmem := hq
              have hqSmem := hqS
              simp only [hSpooldef, Finset.mem_sdiff] at hqSmem
              exact hqSmem.2 hqDmem
            exact Finset.mem_sdiff.mpr ⟨hqP, hqnS⟩
        have hsubA : (Ppool ×ˢ Ppool) \ (pool.S ×ˢ pool.S) ⊆
            (Dpool ×ˢ Ppool) ∪ (Ppool ×ˢ Dpool) := by
          intro pq hpq
          simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_union] at hpq ⊢
          obtain ⟨⟨h1P, h2P⟩, hnot⟩ := hpq
          by_cases h1S : pq.1 ∈ pool.S
          · have h2nS : pq.2 ∉ pool.S := by
              intro h2S
              exact hnot ⟨h1S, h2S⟩
            have h2D : pq.2 ∈ Dpool := by
              have h2P' : pq.2 ∈ Ppool := h2P
              have hPS' : pq.2 ∈ Ppool \ pool.S :=
                Finset.mem_sdiff.mpr ⟨h2P', h2nS⟩
              rw [hPS] at hPS'
              simpa only [hPS] using hPS'
            exact Or.inr ⟨h1P, h2D⟩
          · have h1D : pq.1 ∈ Dpool := by
              have hPS' : pq.1 ∈ Ppool \ pool.S :=
                Finset.mem_sdiff.mpr ⟨h1P, h1S⟩
              simpa only [hPS] using hPS'
            exact Or.inl ⟨h1D, h2P⟩
        have hcard_le : (((Ppool ×ˢ Ppool) \ (pool.S ×ˢ pool.S)).card : ℝ) ≤
            ((Dpool ×ˢ Ppool).card : ℝ) + ((Ppool ×ˢ Dpool).card : ℝ) := by
          have h := (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
          simp only [Finset.card_product] at h ⊢
          exact_mod_cast h
        have hprod1 : ((Dpool ×ˢ Ppool).card : ℝ) =
            (Dpool.card : ℝ) * (Ppool.card : ℝ) := by
          simp [Finset.card_product]
        have hprod2 : ((Ppool ×ˢ Dpool).card : ℝ) =
            (Ppool.card : ℝ) * (Dpool.card : ℝ) := by
          simp [Finset.card_product]
        calc (((Ppool ×ˢ Ppool) \ (pool.S ×ˢ pool.S)).card : ℝ)
            ≤ ((Dpool ×ˢ Ppool).card : ℝ) + ((Ppool ×ˢ Dpool).card : ℝ) := hcard_le
          _ = (Dpool.card : ℝ) * (Ppool.card : ℝ) +
              (Ppool.card : ℝ) * (Dpool.card : ℝ) := by rw [hprod1, hprod2]
          _ = 2 * (Dpool.card : ℝ) * (Ppool.card : ℝ) := by ring
      have hBcard : (((Ppool ×ˢ Ppool) \
          (W.sources i ×ˢ W.targets i)).card : ℝ) ≤
          ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
        have hR := hRetain
        have hR' : (((Ppool ×ˢ Ppool) \
            (W.sources i ×ˢ W.targets i)).card : ℝ) ≤
            ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
          have hEq : Ppool ×ˢ TrackD.poolPts (T.targets i) =
              Ppool ×ˢ Ppool := by
            rw [hPeq]
          simpa only [hEq, hPeq] using hR
        exact hR'
      have hC0card : ((((W.sources i ×ˢ W.targets i).filter (fun pq =>
          W.owner i pq.2 ∉ L.lists i (W.owner i pq.1))).card : ℝ)) ≤
          ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
        have hL := hList
        have hWs0 : ((W.sources i).card : ℝ) ≤ (Ppool.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hWsP
        have hWt0 : ((W.targets i).card : ℝ) ≤ (Ppool.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hWtP
        have hnn1 : 0 ≤ ((W.sources i).card : ℝ) := Nat.cast_nonneg _
        have hnn2 : 0 ≤ ((W.targets i).card : ℝ) := Nat.cast_nonneg _
        have hη0 : 0 ≤ ηG := le_of_lt hηGpos
        calc ((((W.sources i ×ˢ W.targets i).filter _).card : ℝ))
            ≤ ηG * ((W.sources i).card : ℝ) * (W.targets i).card := hL
          _ ≤ ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
            have h1 : ηG * ((W.sources i).card : ℝ) ≤ ηG * (Ppool.card : ℝ) :=
              mul_le_mul_of_nonneg_left hWs0 hη0
            calc ηG * ((W.sources i).card : ℝ) * (W.targets i).card
                = (ηG * ((W.sources i).card : ℝ)) * (W.targets i).card := by ring
              _ ≤ (ηG * (Ppool.card : ℝ)) * (W.targets i).card :=
                mul_le_mul_of_nonneg_right h1 hnn2
              _ ≤ (ηG * (Ppool.card : ℝ)) * (Ppool.card : ℝ) :=
                mul_le_mul_of_nonneg_left hWt0 (mul_nonneg hη0 hPcard0)
      have hFGsub : Filt \ G ⊆
          ((Ppool ×ˢ Ppool) \ (pool.S ×ˢ pool.S)) ∪
          (((Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i)) ∪
            ((W.sources i ×ˢ W.targets i).filter (fun pq =>
              W.owner i pq.2 ∉ L.lists i (W.owner i pq.1)))) := by
        intro pq hpq
        have hpq_mem : pq ∈ Filt ∧ pq ∉ G := Finset.mem_sdiff.mp hpq
        obtain ⟨hFilt, hnotG⟩ := hpq_mem
        have hFiltPP' : pq ∈ Ppool ×ˢ Ppool := hFiltPP hFilt
        have hFmem : pq ∈ Filt := hFilt
        have hnotG' : pq ∉ G := hnotG
        simp only [hGdef, Finset.mem_filter] at hnotG'
        have hcond : ¬ (pq.1 ∈ pool.S ∧ pq.2 ∈ pool.S ∧ pq.1 ∈ W.sources i ∧
            pq.2 ∈ W.targets i ∧ W.owner i pq.2 ∈ L.lists i (W.owner i pq.1)) := by
          intro h
          exact hnotG' ⟨hFilt, h⟩
        by_cases hSS : pq.1 ∈ pool.S ∧ pq.2 ∈ pool.S
        · by_cases hWW : pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i
          ·
            have hnl : W.owner i pq.2 ∉ L.lists i (W.owner i pq.1) := by
              intro hlist
              exact hcond ⟨hSS.1, hSS.2, hWW.1, hWW.2, hlist⟩
            have hWWmem : pq ∈ W.sources i ×ˢ W.targets i :=
              Finset.mem_product.mpr hWW
            have hC0mem : pq ∈ (W.sources i ×ˢ W.targets i).filter (fun pq =>
                W.owner i pq.2 ∉ L.lists i (W.owner i pq.1)) :=
              Finset.mem_filter.mpr ⟨hWWmem, hnl⟩
            exact Finset.mem_union.mpr (Or.inr
              (Finset.mem_union.mpr (Or.inr hC0mem)))
          ·
            have hBmem : pq ∈ (Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i) :=
              Finset.mem_sdiff.mpr ⟨hFiltPP', by
                intro hWWmem
                exact hWW (Finset.mem_product.mp hWWmem)⟩
            exact Finset.mem_union.mpr (Or.inr
              (Finset.mem_union.mpr (Or.inl hBmem)))
        ·
          have hAmem : pq ∈ (Ppool ×ˢ Ppool) \ (pool.S ×ˢ pool.S) :=
            Finset.mem_sdiff.mpr ⟨hFiltPP', by
              intro hSSmem
              exact hSS (Finset.mem_product.mp hSSmem)⟩
          exact Finset.mem_union.mpr (Or.inl hAmem)
      have hcardFG : ((Filt \ G).card : ℝ) ≤
          (((Ppool ×ˢ Ppool) \ (pool.S ×ˢ pool.S)).card : ℝ) +
          ((((Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i)).card : ℝ) +
            ((((W.sources i ×ˢ W.targets i).filter (fun pq =>
              W.owner i pq.2 ∉ L.lists i (W.owner i pq.1))).card : ℝ))) := by
        have h := (Finset.card_le_card hFGsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le
          ((Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i))
          ((W.sources i ×ˢ W.targets i).filter (fun pq =>
            W.owner i pq.2 ∉ L.lists i (W.owner i pq.1)))
        have hle : ((Filt \ G).card : ℝ) ≤
            (((Ppool ×ˢ Ppool) \ (pool.S ×ˢ pool.S)).card : ℝ) +
            (((Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i) ∪
              ((W.sources i ×ˢ W.targets i).filter (fun pq =>
                W.owner i pq.2 ∉ L.lists i (W.owner i pq.1)))).card : ℝ) := by
          exact_mod_cast h
        have hle2 : ((((Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i) ∪
            ((W.sources i ×ˢ W.targets i).filter (fun pq =>
              W.owner i pq.2 ∉ L.lists i (W.owner i pq.1)))).card : ℝ)) ≤
            (((Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i)).card : ℝ) +
              ((((W.sources i ×ˢ W.targets i).filter (fun pq =>
                W.owner i pq.2 ∉ L.lists i (W.owner i pq.1))).card : ℝ)) := by
          exact_mod_cast h2
        linarith
      have hA2 : (((Ppool ×ˢ Ppool) \ (pool.S ×ˢ pool.S)).card : ℝ) ≤
          2 * ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
        calc (((Ppool ×ˢ Ppool) \ (pool.S ×ˢ pool.S)).card : ℝ)
            ≤ 2 * (Dpool.card : ℝ) * (Ppool.card : ℝ) := hAcard
          _ ≤ 2 * (ηG * (Ppool.card : ℝ)) * (Ppool.card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hDsmall (by norm_num))
              (Nat.cast_nonneg _)
          _ = 2 * ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by ring
      have htot : ((Filt \ G).card : ℝ) ≤
          4 * ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
        calc ((Filt \ G).card : ℝ)
            ≤ (((Ppool ×ˢ Ppool) \ (pool.S ×ˢ pool.S)).card : ℝ) +
              ((((Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i)).card : ℝ) +
                ((((W.sources i ×ˢ W.targets i).filter (fun pq =>
                  W.owner i pq.2 ∉ L.lists i (W.owner i pq.1))).card : ℝ))) :=
              hcardFG
          _ ≤ (2 * ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ)) +
              (ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) +
                ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ)) :=
              (add_le_add) hA2 (add_le_add hBcard hC0card)
          _ = 4 * ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by ring
      have hfinal : ((Filt \ G).card : ℝ) ≤ ρ' * (pool.S.card : ℝ) ^ 2 := by
        have hηGdef : ηG = ρ' * (1 - ρ) ^ 2 / 9 := hηGdef
        have h1mρ0 : 0 ≤ 1 - ρ := le_of_lt h1mρ
        have hSge2 : (1 - ρ) * (Ppool.card : ℝ) ≤ (pool.S.card : ℝ) := hSge
        have hSq : ((1 - ρ) * (Ppool.card : ℝ)) ^ 2 ≤ (pool.S.card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg h1mρ0 hPcard0) hSge2 2
        calc ((Filt \ G).card : ℝ)
            ≤ 4 * ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := htot
          _ = 4 * (ρ' * (1 - ρ) ^ 2 / 9) * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
              rw [hηGdef]
          _ ≤ ρ' * (1 - ρ) ^ 2 * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
              have h49 : (4 : ℝ) / 9 ≤ 1 := by norm_num
              have hnn : 0 ≤ ρ' * (1 - ρ) ^ 2 * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
                have h1 : 0 ≤ ρ' * (1 - ρ) ^ 2 := by
                  apply mul_nonneg (le_of_lt hρ')
                  exact sq_nonneg _
                exact mul_nonneg (mul_nonneg h1 hPcard0) hPcard0
              calc 4 * (ρ' * (1 - ρ) ^ 2 / 9) * _ * _ =
                  (4 / 9) * (ρ' * (1 - ρ) ^ 2 * _ * _) := by ring
                _ ≤ 1 * (ρ' * (1 - ρ) ^ 2 * _ * _) :=
                  mul_le_mul_of_nonneg_right h49 hnn
                _ = ρ' * (1 - ρ) ^ 2 * _ * _ := by ring
          _ = ρ' * ((1 - ρ) * (Ppool.card : ℝ)) ^ 2 := by ring
          _ ≤ ρ' * (pool.S.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hSq (le_of_lt hρ')
      simpa only [hFiltdef, hSeldef] using hfinal
    have hmassW : ∀ J : Finset (AffineVariety (d + d)), J ⊆ U →
        ((G.filter (fun pq =>
          commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2) ∈ J)).card : ℝ) ≤
          Real.exp (ε * M.s i) * (((W.sources i).card : ℝ) * (W.targets i).card /
            (commonCarrierScale M (j + 1) i) ^ 2) *
            ((∑ Z ∈ (commonChartImages W L i i₀).filter (fun Z => Z ∈ J),
              (Z.degree : ℚ)) : ℝ) := by
      intro J _
      have hGsubProd : G ⊆ W.sources i ×ˢ W.targets i := by
        intro pq hpq
        simp only [Finset.mem_product]
        exact ⟨(hGpoolsList pq hpq).1, (hGpoolsList pq hpq).2.1⟩
      have hGlist : ∀ pq ∈ G, W.owner i pq.2 ∈ L.lists i (W.owner i pq.1) :=
        fun pq hpq => (hGpoolsList pq hpq).2.2
      have hGchart : ∀ pq ∈ G, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 :=
        hchart
      have hmass := hGraphMass G hGsubProd hGlist hGchart J
      simpa only [hUdef] using hmass
    exact ⟨⟨pool, W, L, hWownF, G, U, hGsub, hGmem, hchart, hGdel, hU,
      hUdeg, hUmem, hlabel, hown, hGpoolsList, hmassW⟩, rfl⟩
  ·
    have hk1 : k = 1 := by omega
    have h1mρ : 0 < 1 - ρ := by linarith
    set ηG : ℝ := ρ' * (1 - ρ) ^ 2 / 9 with hηGdef
    have hηGpos : 0 < ηG := by positivity
    have hRetainEv := common_retained_pair_omissions W ηG hηGpos
    have hListEv := common_list_pair_loss W L ηG hηGpos
    have hBudgetsEv : ∀ᶠ i in atTop, CommonCarrierBudgets W i (ε / 4) :=
      selected_common_carrier_budgets W (by omega) (ε / 4) (by positivity)
    have hCabsorbEv : ∀ᶠ i in atTop, Cdeg ≤ Real.exp ((ε / 2) * M.s i) := by
      have hexp : Filter.Tendsto (fun i => Real.exp ((ε / 2) * M.s i)) atTop atTop :=
        Real.tendsto_exp_atTop.comp
          (M.width_grows.const_mul_atTop (half_pos hε))
      exact hexp.eventually (Filter.eventually_ge_atTop Cdeg)
    filter_upwards [hRetainEv, hListEv, hLmassEv, hBudgetsEv, hCabsorbEv] with i
      hRetain hList hLmass hBudgets hCabsorb
    have hLmass0 := hLmass i₀
    set Ppool : Finset (RPoint d) := TrackD.poolPts (T.sources i) with hPpooldef
    set Spool : Finset (RPoint d) := Ppool with hSpooldef
    set Rpool : Finset (AffineVariety d × AffineVariety d) :=
      (outerSelectedGraph T i).image
        (fun pq => (W.owner i pq.1, W.owner i pq.2)) with hRpooldef
    have hownsup : TrackD.CarrierAssignment (T.sources i ∪ T.targets i) (j + 1)
        (W.owner i) := W.supported i
    have hj1le : j + 1 ≤ d := by omega
    have hdim_eq : d - (j + 1) = k := by omega
    have hpiece_good : ∀ X ∈ T.sources i ∪ T.targets i,
        TrackD.PieceGood (regime.P i) (selectionTolerance (T.precision i))
          (selectionTolerance (T.precision i)) (selectionScale (T.precision i)) X := by
      intro X hX
      have hmem : X ∈ (T.partition i).pieces := by
        rcases Finset.mem_union.mp hX with h | h
        · exact (T.certificate i).sources_subset h
        · exact (T.certificate i).targets_subset h
      exact ((T.certificate i).good.pieces_good X hmem).1
    have hown_pure : ∀ q : RPoint d, ∀ X : TrackD.Piece d,
        X ∈ T.sources i ∪ T.targets i → q ∈ X.pts →
        (W.owner i q).IsIrreducible ∧ (W.owner i q).dimension = k := by
      intro q X hXmem hqmem
      obtain ⟨hcarr, hpt⟩ := hownsup X hXmem q hqmem
      have hgood := hpiece_good X hXmem
      have hvan : ∀ a : Fin d,
          MvPolynomial.eval (TrackD.toC q) (X.path.cut a) = 0 :=
        fun a => hgood.vanish q hqmem a
      have hprop : X.path.ProperAt (TrackD.toC q) := hgood.proper q hqmem
      have hlocal : W.owner i q ∈ X.path.localCarriers (j + 1) (TrackD.toC q) :=
        ⟨hcarr, hpt⟩
      have hpure := TrackD.prof_partition_pure X q hqmem hvan hprop
        (j + 1) hj1le (W.owner i q) hlocal
      rw [hdim_eq] at hpure
      exact hpure
    have hRpure : ∀ r ∈ Rpool,
        r.1.IsIrreducible ∧ r.1.dimension = k ∧
        r.2.IsIrreducible ∧ r.2.dimension = k := by
      intro r hr
      simp only [hRpooldef, Finset.mem_image] at hr
      obtain ⟨pq, hpq, rfl⟩ := hr
      have h1P : pq.1 ∈ Ppool := by
        simp only [outerSelectedGraph, Finset.mem_filter, Finset.mem_product,
          hPpooldef] at hpq
        exact hpq.1.1
      have h2P : pq.2 ∈ TrackD.poolPts (T.targets i) := by
        simp only [outerSelectedGraph, Finset.mem_filter, Finset.mem_product] at hpq
        exact hpq.1.2
      obtain ⟨X1, hX1mem, hq1mem⟩ := Finset.mem_biUnion.mp h1P
      have hX1union : X1 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_left _ hX1mem
      have hpure1 := hown_pure pq.1 X1 hX1union hq1mem
      obtain ⟨X2, hX2mem, hq2mem⟩ := Finset.mem_biUnion.mp h2P
      have hX2union : X2 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_right _ hX2mem
      have hpure2 := hown_pure pq.2 X2 hX2union hq2mem
      exact ⟨hpure1.1, hpure1.2, hpure2.1, hpure2.2⟩
    have hRirr : ∀ r ∈ Rpool, r.1.IsIrreducible ∧ r.2.IsIrreducible := by
      intro r hr
      obtain ⟨h1, _, h2, _⟩ := hRpure r hr
      exact ⟨h1, h2⟩
    have hRdim : ∀ r ∈ Rpool, r.1.dimension = k ∧ r.2.dimension = k := by
      intro r hr
      obtain ⟨_, h1, _, h2⟩ := hRpure r hr
      exact ⟨h1, h2⟩
    have hownfull : ∀ pq ∈ outerSelectedGraph T i,
        ∃ r ∈ Rpool, W.owner i pq.1 = r.1 ∧ W.owner i pq.2 = r.2 := by
      intro pq hpq
      exact ⟨(W.owner i pq.1, W.owner i pq.2),
        Finset.mem_image.mpr ⟨pq, hpq, rfl⟩, rfl, rfl⟩
    have hspan : 2 ≤ k → ∀ q ∈ Spool,
        ¬ ∃ Ff : AffineSubspace ℂ (Point d),
          Module.finrank ℂ Ff.direction ≤ k + 1 ∧ (W.owner i q).points ⊆ ↑Ff := by
      intro h2
      exact absurd h2 hk2
    have hScard : (1 - ρ) * (Ppool.card : ℝ) ≤ (Spool.card : ℝ) := by
      have hP0 : 0 ≤ (Ppool.card : ℝ) := Nat.cast_nonneg _
      have hle : (1 - ρ : ℝ) ≤ 1 := by linarith [hρ]
      calc (1 - ρ) * (Ppool.card : ℝ) ≤ 1 * (Ppool.card : ℝ) :=
            mul_le_mul_of_nonneg_right hle hP0
        _ = (Spool.card : ℝ) := by
            simp only [hSpooldef, one_mul]
    have hSsub_goal : Spool ⊆ TrackD.poolPts (T.sources i) := by
      simpa only [hSpooldef, hPpooldef] using Finset.Subset.rfl
    have hScard_goal : (1 - ρ) * ((TrackD.poolPts (T.sources i)).card : ℝ) ≤
        (Spool.card : ℝ) := by
      simpa only [hPpooldef] using hScard
    let pool : OuterPoolData T M k i j ρ ε :=
      ⟨Spool, Rpool, W.owner i, hkj, hSsub_goal, hScard_goal, hownsup,
        hRirr, hRdim, hownfull, hspan⟩
    have hSTEq : T.targets i = T.sources i := (houter i).1.symm
    set Sel : Finset (RPoint d × RPoint d) := outerSelectedGraph T i with hSeldef
    set Filt : Finset (RPoint d × RPoint d) := Sel.filter (fun pq =>
      (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) with hFiltdef
    set G : Finset (RPoint d × RPoint d) := Filt.filter (fun pq =>
      pq.1 ∈ pool.S ∧ pq.2 ∈ pool.S ∧ pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i ∧
        W.owner i pq.2 ∈ L.lists i (W.owner i pq.1)) with hGdef
    set U : Finset (AffineVariety (d + d)) :=
      commonChartImages W L i i₀ with hUdef
    obtain ⟨hUpure, hGraphMass⟩ := hLmass0
    have hUpure2k : AffineFamily.IsPure U (2 * k) := by
      have hdk2 : d - (j + 1) = k := by omega
      simpa only [hUdef, hdk2] using hUpure
    have hGsub : G ⊆ outerSelectedGraph T i := by
      simp only [hGdef, hFiltdef, hSeldef]
      exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hGmem : ∀ pq ∈ G, pq.1 ∈ pool.S ∧ pq.2 ∈ pool.S := by
      intro pq hpq
      simp only [hGdef, Finset.mem_filter] at hpq
      exact ⟨hpq.2.1, hpq.2.2.1⟩
    have hchart : ∀ pq ∈ G, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 := by
      intro pq hpq
      simp only [hGdef, hFiltdef, Finset.mem_filter] at hpq
      exact hpq.1.2
    have hGpoolsList : ∀ pq ∈ G, pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i ∧
        W.owner i pq.2 ∈ L.lists i (W.owner i pq.1) := by
      intro pq hpq
      simp only [hGdef, Finset.mem_filter] at hpq
      exact ⟨hpq.2.2.2.1, hpq.2.2.2.2.1, hpq.2.2.2.2.2⟩
    have hWownF : ∀ q : TrackD.Pt d, W.owner i q = pool.own q := fun q => rfl
    have hown : ∀ pq ∈ G, ∃ r ∈ pool.R, pool.own pq.1 = r.1 ∧ pool.own pq.2 = r.2 := by
      intro pq hpq
      have hpqSel : pq ∈ outerSelectedGraph T i := hGsub hpq
      obtain ⟨r, hr, h1, h2⟩ := pool.hownfull pq hpqSel
      exact ⟨r, hr, h1, h2⟩
    have hU : ∀ W0 ∈ U, W0.IsIrreducible ∧ W0.dimension = 2 * k := by
      intro W0 hW0
      exact hUpure2k W0 hW0
    have hUdeg : ((AffineFamily.degree U : ℚ) : ℝ) ≤
        (1 + ρ) * (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2 *
          Real.exp (ε * M.s i) := by
      have hpair : ∀ X ∈ W.sourceCarriers i, ∀ Y ∈ L.lists i X,
          X.IsIrreducible → X.dimension = k → Y.IsIrreducible → Y.dimension = k →
          (∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0) →
          ((commonProductImage i₀ X Y).degree : ℝ) ≤
            Cdeg * (X.degree : ℝ) * (Y.degree : ℝ) := by
        intro X hX Y hY hXi hXd hYi hYd hch
        have hZmem : commonProductImage i₀ X Y ∈ U := by
          simp only [hUdef, commonChartImages, Finset.mem_biUnion]
          refine ⟨X, hX, Finset.mem_image.mpr ⟨Y, ?_, rfl⟩⟩
          exact Finset.mem_filter.mpr ⟨hY, hch⟩
        exact hCpair X Y hXi hXd hYi hYd hch (hUpure2k _ hZmem).2
      have hfam := mo_chart_family_degree_le W L k hk.1 (by omega : d - (j + 1) = k)
        (by omega : j + 1 ≤ d) i i₀ ρ hρ hε Cdeg hCdeg hpair hBudgets hUpure2k hCabsorb
      simpa only [commonCarrierScale] using hfam
    have hUmem : ∀ pq ∈ G, commonProductImage i₀ (W.owner i pq.1)
        (W.owner i pq.2) ∈ U := by
      intro pq hpq
      have hWsWt := hGpoolsList pq hpq
      obtain ⟨hWs, hWt, hlist⟩ := hWsWt
      have hch := hchart pq hpq
      have hXmem : W.owner i pq.1 ∈ W.sourceCarriers i := by
        simp only [CommonPhysicalSequence.sourceCarriers, commonOwnerFamily]
        exact Finset.mem_image.mpr ⟨pq.1, hWs, rfl⟩
      have hPsrc1 : pq.1 ∈ TrackD.poolPts (T.sources i) := by
        have hsub : W.sources i ⊆ TrackD.poolPts (T.sources i) :=
          Finset.filter_subset _ _
        exact hsub hWs
      have hPsrc2 : pq.2 ∈ TrackD.poolPts (T.targets i) := by
        have hsub : W.targets i ⊆ TrackD.poolPts (T.targets i) :=
          Finset.filter_subset _ _
        exact hsub hWt
      obtain ⟨X1, hX1mem, hq1mem⟩ := Finset.mem_biUnion.mp hPsrc1
      have hX1union : X1 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_left _ hX1mem
      obtain ⟨_, hpt1⟩ := W.supported i X1 hX1union pq.1 hq1mem
      obtain ⟨X2, hX2mem, hq2mem⟩ := Finset.mem_biUnion.mp hPsrc2
      have hX2union : X2 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_right _ hX2mem
      obtain ⟨_, hpt2⟩ := W.supported i X2 hX2union pq.2 hq2mem
      have hYchart : W.owner i pq.2 ∈
          commonChartTargets W L i i₀ (W.owner i pq.1) := by
        simp only [commonChartTargets, Finset.mem_filter]
        refine ⟨hlist, ?_⟩
        exact ⟨TrackD.toC pq.1, hpt1, TrackD.toC pq.2, hpt2, hch⟩
      simp only [hUdef, commonChartImages, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨W.owner i pq.1, hXmem, W.owner i pq.2, hYchart, rfl⟩
    have hlabel : ∀ pq ∈ G, (fun kk =>
        TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)
          (finSumFinEquiv.symm kk)) ∈
            (commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2)).points := by
      intro pq hpq
      have hch := hchart pq hpq
      have hWsWt := hGpoolsList pq hpq
      obtain ⟨hWs, hWt, -⟩ := hWsWt
      have hPsrc1 : pq.1 ∈ TrackD.poolPts (T.sources i) := by
        have hsub : W.sources i ⊆ TrackD.poolPts (T.sources i) :=
          Finset.filter_subset _ _
        exact hsub hWs
      have hPsrc2 : pq.2 ∈ TrackD.poolPts (T.targets i) := by
        have hsub : W.targets i ⊆ TrackD.poolPts (T.targets i) :=
          Finset.filter_subset _ _
        exact hsub hWt
      obtain ⟨X1, hX1mem, hq1mem⟩ := Finset.mem_biUnion.mp hPsrc1
      have hX1union : X1 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_left _ hX1mem
      obtain ⟨_, hpt1⟩ := W.supported i X1 hX1union pq.1 hq1mem
      obtain ⟨X2, hX2mem, hq2mem⟩ := Finset.mem_biUnion.mp hPsrc2
      have hX2union : X2 ∈ T.sources i ∪ T.targets i :=
        Finset.mem_union_right _ hX2mem
      obtain ⟨_, hpt2⟩ := W.supported i X2 hX2union pq.2 hq2mem
      have hleft_eq : TrackD.productLeft
          (TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2)) =
          TrackD.toC pq.1 := by
        funext i
        simp only [TrackD.productLeft, TrackD.productPoint_inl]
      have hright_eq : TrackD.productRight
          (TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2)) =
          TrackD.toC pq.2 := by
        funext i
        simp only [TrackD.productRight, TrackD.productPoint_inr]
      have hprodmem : TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2) ∈
          (TrackD.productVariety (W.owner i pq.1) (W.owner i pq.2)).points := by
        rw [TrackD.productVariety_points]
        simp only [Set.mem_setOf_eq]
        rw [hleft_eq, hright_eq]
        exact ⟨hpt1, hpt2⟩
      have hdenom : MvPolynomial.eval
          (TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2))
          (TrackD.secantChartDenominator i₀) ≠ 0 := by
        rw [TrackD.eval_secantChartDenominator]
        exact hch
      have hmem : TrackD.rationalPoint (TrackD.secantChartNumerator i₀)
          (TrackD.secantChartDenominator i₀)
          (TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2)) ∈
          (commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2)).points := by
        simp only [commonProductImage]
        exact TrackD.rationalPoint_mem_image _ _ _
          _ hprodmem hdenom
      have hsec := TrackD.rational_secant_label i₀
        (TrackD.toC pq.1) (TrackD.toC pq.2) hch
      have hlabel_eq : (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1)
          (TrackD.toC pq.2) (finSumFinEquiv.symm kk)) =
          TrackD.rationalPoint (TrackD.secantChartNumerator i₀)
            (TrackD.secantChartDenominator i₀)
            (TrackD.productPoint (TrackD.toC pq.1) (TrackD.toC pq.2)) := by
        simp only [TrackD.labelPt, hsec]
        rfl
      rw [hlabel_eq]
      exact hmem
    have hGdel : (((outerSelectedGraph T i).filter (fun pq =>
        (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0)) \ G).card ≤
        ρ' * (pool.S.card : ℝ) ^ 2 := by
      have hPeq : TrackD.poolPts (T.targets i) = Ppool := by
        rw [hSTEq]
      have hSeq : pool.S = Ppool := rfl
      have hPcard0 : 0 ≤ (Ppool.card : ℝ) := Nat.cast_nonneg _
      have hWsP : W.sources i ⊆ Ppool := Finset.filter_subset _ _
      have hWtP : W.targets i ⊆ Ppool := by
        have hsub : W.targets i ⊆ TrackD.poolPts (T.targets i) :=
          Finset.filter_subset _ _
        simpa only [hPeq] using hsub
      have hSelPP : Sel ⊆ Ppool ×ˢ Ppool := by
        intro pq hpq
        simp only [hSeldef, outerSelectedGraph, Finset.mem_filter,
          Finset.mem_product] at hpq ⊢
        obtain ⟨⟨h1, h2⟩, -⟩ := hpq
        refine ⟨h1, ?_⟩
        rw [← hPeq]
        exact h2
      have hFiltPP : Filt ⊆ Ppool ×ˢ Ppool :=
        (Finset.filter_subset _ _).trans hSelPP
      have hBcard : (((Ppool ×ˢ Ppool) \
          (W.sources i ×ˢ W.targets i)).card : ℝ) ≤
          ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
        have hR := hRetain
        have hEq : Ppool ×ˢ TrackD.poolPts (T.targets i) =
            Ppool ×ˢ Ppool := by
          rw [hPeq]
        simpa only [hEq, hPeq] using hR
      have hC0card : ((((W.sources i ×ˢ W.targets i).filter (fun pq =>
          W.owner i pq.2 ∉ L.lists i (W.owner i pq.1))).card : ℝ)) ≤
          ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
        have hL := hList
        have hWs0 : ((W.sources i).card : ℝ) ≤ (Ppool.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hWsP
        have hWt0 : ((W.targets i).card : ℝ) ≤ (Ppool.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hWtP
        have hnn1 : 0 ≤ ((W.sources i).card : ℝ) := Nat.cast_nonneg _
        have hnn2 : 0 ≤ ((W.targets i).card : ℝ) := Nat.cast_nonneg _
        have hη0 : 0 ≤ ηG := le_of_lt hηGpos
        calc ((((W.sources i ×ˢ W.targets i).filter _).card : ℝ))
            ≤ ηG * ((W.sources i).card : ℝ) * (W.targets i).card := hL
          _ ≤ ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
            have h1 : ηG * ((W.sources i).card : ℝ) ≤ ηG * (Ppool.card : ℝ) :=
              mul_le_mul_of_nonneg_left hWs0 hη0
            calc ηG * ((W.sources i).card : ℝ) * (W.targets i).card
                = (ηG * ((W.sources i).card : ℝ)) * (W.targets i).card := by ring
              _ ≤ (ηG * (Ppool.card : ℝ)) * (W.targets i).card :=
                mul_le_mul_of_nonneg_right h1 hnn2
              _ ≤ (ηG * (Ppool.card : ℝ)) * (Ppool.card : ℝ) :=
                mul_le_mul_of_nonneg_left hWt0 (mul_nonneg hη0 hPcard0)
      have hFGsub : Filt \ G ⊆
          (((Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i)) ∪
            ((W.sources i ×ˢ W.targets i).filter (fun pq =>
              W.owner i pq.2 ∉ L.lists i (W.owner i pq.1)))) := by
        intro pq hpq
        have hpq_mem : pq ∈ Filt ∧ pq ∉ G := Finset.mem_sdiff.mp hpq
        obtain ⟨hFilt, hnotG⟩ := hpq_mem
        have hFiltPP' : pq ∈ Ppool ×ˢ Ppool := hFiltPP hFilt
        simp only [hGdef, Finset.mem_filter] at hnotG
        have hSS : pq.1 ∈ pool.S ∧ pq.2 ∈ pool.S := by
          have hmem := Finset.mem_product.mp hFiltPP'
          rw [hSeq]
          exact hmem
        have hcond : ¬ (pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i ∧
            W.owner i pq.2 ∈ L.lists i (W.owner i pq.1)) := by
          intro h
          exact hnotG ⟨hFilt, hSS.1, hSS.2, h.1, h.2.1, h.2.2⟩
        by_cases hWW : pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i
        · have hnl : W.owner i pq.2 ∉ L.lists i (W.owner i pq.1) := by
            intro hlist
            exact hcond ⟨hWW.1, hWW.2, hlist⟩
          have hWWmem : pq ∈ W.sources i ×ˢ W.targets i :=
            Finset.mem_product.mpr hWW
          have hC0mem : pq ∈ (W.sources i ×ˢ W.targets i).filter (fun pq =>
              W.owner i pq.2 ∉ L.lists i (W.owner i pq.1)) :=
            Finset.mem_filter.mpr ⟨hWWmem, hnl⟩
          exact Finset.mem_union.mpr (Or.inr hC0mem)
        · have hBmem : pq ∈ (Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i) :=
            Finset.mem_sdiff.mpr ⟨hFiltPP', by
              intro hWWmem
              exact hWW (Finset.mem_product.mp hWWmem)⟩
          exact Finset.mem_union.mpr (Or.inl hBmem)
      have hcardFG : ((Filt \ G).card : ℝ) ≤
          ((((Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i)).card : ℝ) +
            ((((W.sources i ×ˢ W.targets i).filter (fun pq =>
              W.owner i pq.2 ∉ L.lists i (W.owner i pq.1))).card : ℝ))) := by
        have h := (Finset.card_le_card hFGsub).trans (Finset.card_union_le _ _)
        exact_mod_cast h
      have htot : ((Filt \ G).card : ℝ) ≤
          2 * ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by
        calc ((Filt \ G).card : ℝ)
            ≤ ((((Ppool ×ˢ Ppool) \ (W.sources i ×ˢ W.targets i)).card : ℝ) +
              ((((W.sources i ×ˢ W.targets i).filter (fun pq =>
                W.owner i pq.2 ∉ L.lists i (W.owner i pq.1))).card : ℝ))) := hcardFG
          _ ≤ (ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) +
              ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ)) :=
              (add_le_add) hBcard hC0card
          _ = 2 * ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := by ring
      have h2η : 2 * ηG ≤ ρ' := by
        have hsq : (1 - ρ) ^ 2 ≤ 1 := by
          have h1 : 0 ≤ 1 - ρ := le_of_lt h1mρ
          have h2 : 1 - ρ ≤ 1 := by linarith [hρ]
          calc (1 - ρ) ^ 2 = (1 - ρ) * (1 - ρ) := by ring
            _ ≤ 1 * 1 := mul_le_mul h2 h2 h1 (by norm_num)
            _ = 1 := mul_one 1
        calc 2 * ηG = ρ' * (2 * (1 - ρ) ^ 2 / 9) := by rw [hηGdef]; ring
          _ ≤ ρ' * 1 := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hρ')
            calc (2 : ℝ) * (1 - ρ) ^ 2 / 9 ≤ 2 * 1 / 9 := by linarith [hsq]
              _ = 2 / 9 := by ring
              _ ≤ 1 := by norm_num
          _ = ρ' := mul_one _
      have hfinal : ((Filt \ G).card : ℝ) ≤ ρ' * (pool.S.card : ℝ) ^ 2 := by
        have hSq : (pool.S.card : ℝ) = (Ppool.card : ℝ) := by rw [hSeq]
        calc ((Filt \ G).card : ℝ)
            ≤ 2 * ηG * (Ppool.card : ℝ) * (Ppool.card : ℝ) := htot
          _ = (2 * ηG) * ((Ppool.card : ℝ) * (Ppool.card : ℝ)) := by ring
          _ ≤ ρ' * ((Ppool.card : ℝ) * (Ppool.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h2η
                (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ = ρ' * (pool.S.card : ℝ) ^ 2 := by rw [hSq]; ring
      simpa only [hFiltdef, hSeldef] using hfinal
    have hmassW : ∀ J : Finset (AffineVariety (d + d)), J ⊆ U →
        ((G.filter (fun pq =>
          commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2) ∈ J)).card : ℝ) ≤
          Real.exp (ε * M.s i) * (((W.sources i).card : ℝ) * (W.targets i).card /
            (commonCarrierScale M (j + 1) i) ^ 2) *
            ((∑ Z ∈ (commonChartImages W L i i₀).filter (fun Z => Z ∈ J),
              (Z.degree : ℚ)) : ℝ) := by
      intro J _
      have hGsubProd : G ⊆ W.sources i ×ˢ W.targets i := by
        intro pq hpq
        simp only [Finset.mem_product]
        exact ⟨(hGpoolsList pq hpq).1, (hGpoolsList pq hpq).2.1⟩
      have hGlist : ∀ pq ∈ G, W.owner i pq.2 ∈ L.lists i (W.owner i pq.1) :=
        fun pq hpq => (hGpoolsList pq hpq).2.2
      have hGchart : ∀ pq ∈ G, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 :=
        hchart
      have hmass := hGraphMass G hGsubProd hGlist hGchart J
      simpa only [hUdef] using hmass
    exact ⟨⟨pool, W, L, hWownF, G, U, hGsub, hGmem, hchart, hGdel, hU,
      hUdeg, hUmem, hlabel, hown, hGpoolsList, hmassW⟩, rfl⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.MOR191Aux
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem label_image_rank_of_transverse (p q : Point d) (i₀ : Fin d)
    (hchart : (q - p) i₀ ≠ 0)
    (TX TY : Submodule ℂ (Point d)) (hTY : q - p ∉ TY) :
    Module.finrank ℂ ((TX.prod TY).map (TrackD.labelDeriv (LinearMap.proj i₀) p q)) =
      Module.finrank ℂ TX + Module.finrank ℂ TY := by
  have hlam : (LinearMap.proj i₀ : Point d →ₗ[ℂ] ℂ) (q - p) ≠ 0 := by
    simpa using hchart
  exact TrackD.labelDeriv_product_finrank _ _ _ hlam TX TY hTY
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.MOR190Aux
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem exists_time_avoiding_cuts (b : Fin d → ℝ) (lo hi : ℝ) (h : lo < hi) :
    ∃ τ : ℝ, lo < τ ∧ τ < hi ∧ ∀ a : Fin d, b a ≠ τ := by
  obtain ⟨τ, hτ, hnot⟩ :=
    (Set.Ioo_infinite h).exists_notMem_finite (Set.finite_range b)
  exact ⟨τ, hτ.1, hτ.2, fun a ha => hnot ⟨a, ha⟩⟩
theorem cancel_escale_sq (X Wp e C Rp E01 : ℝ) (he : e ≠ 0) :
    X * (Wp / e ^ 2) * (C * ((Rp * e ^ 2 * X)) * (2 * E01)) =
      2 * C * Rp * Wp * (X * X * E01) := by
  field_simp
theorem cancel_theta_sq (S Rm Rho : ℝ) (hRm : Rm ≠ 0) :
    ((Rho / 3) * Rm ^ 2) * ((S / Rm) * (S / Rm)) = (Rho / 3) * S ^ 2 := by
  field_simp
end
end DistinctDistances.SparseCones
end
