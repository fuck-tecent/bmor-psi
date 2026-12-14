import Mathlib
import Conjectures.Erdos.P1083.Part110
import Conjectures.Erdos.P1083.Part111

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.CommonRankInitial
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
private lemma finite_exponents_initial_aux (σ : Type*) [Fintype σ] (D : ℕ) :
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
theorem common_rank_initial {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T) (τ : ℝ)
    (hτ : τ < M.b ⟨0, by have := regime.dimension_ge_three; omega⟩) :
    ∀ θ : ℝ, 0 < θ → CommonRankAt M τ θ := by
  classical
  have hd3 := regime.dimension_ge_three
  intro θ hθ ρ hρ
  set b0 := M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ with hb0def
  have hτb0 : τ < b0 := hτ
  set ξ : ℝ := (b0 - τ) / 2 with hξdef
  have hξ : 0 < ξ := by dsimp [ξ]; linarith
  have hOnPlateau : TrackD.OnPlateau M.b 0 ξ τ :=
    common_initial_OnPlateau M τ hτ
  obtain ⟨θ1, hθ1, η, hη, hηξ, ρ0, hρ0, s1, hproduct⟩ :=
    TrackD.prof_product_testing_labels_with_margin d hd3 (ρ / 2) (by positivity) ξ hξ 1 le_rfl
  have hPoolGood_ev : ∀ᶠ i in atTop,
      TrackD.PoolGood (regime.P i) θ1 η 1 (ρ0 / 2) (T.sources i) (M.s i) M.b ∧
      TrackD.PoolGood (regime.P i) θ1 η 1 (ρ0 / 2) (T.targets i) (M.s i) M.b := by
    have hρ02 : (0 : ℝ) < ρ0 / 2 := by positivity
    filter_upwards [M.good θ1 hθ1 η hη 1 le_rfl (ρ0 / 2) hρ02] with i hi
    exact hi
  have hwidth_ge : ∀ᶠ i in atTop, s1 ≤ M.s i :=
    M.width_grows.eventually_ge_atTop s1
  set hInit : ℕ := 2 * d - 1 with hhInitdef
  have hInit_eq : hInit = 2 * d - 1 := rfl
  have hfac_pos : (0 : ℝ) < (Nat.factorial hInit : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  set cInit : ℝ := 1 / (Nat.factorial hInit : ℝ) with hcInitdef
  have hcInit_pos : 0 < cInit := by dsimp [cInit]; positivity
  have h4hc_pos : (0 : ℝ) < 4 ^ hInit / cInit := by positivity
  have hθ2 : (0 : ℝ) < θ / 2 := by positivity
  have habs_eq := common_absorb_eventually M (4 ^ hInit / cInit) (θ / 2) h4hc_pos hθ2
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
  filter_upwards [hPoolGood_ev, hwidth_ge, habs_eq, hSpos_ev, hTpool_ev] with i hi_PoolGood hi_width hi_abs hi_Spool hi_Tpool
  intro i₀ Γ hΓ hchart hdense
  set Tdeg := TrackD.testDeg (regime.B i) (M.s i) τ with hTdef
  set Lnat : ℕ := ⌊Tdeg⌋₊ with hLdef
  have hTpos : 0 < Tdeg := TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
  have hTnn : (0 : ℝ) ≤ Tdeg := hTpos.le
  have hspos := M.width_pos i
  by_cases hTlt : Tdeg < 1
  · have hEeq0 : Lnat = 0 := by
      rw [hLdef]
      exact Nat.floor_eq_zero.mpr hTlt
    have hΓposR : (0 : ℝ) < (Γ.card : ℝ) := by
      have hprod_pos : (0 : ℝ) < ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) *
          ((TrackD.poolPts (T.targets i)).card : ℝ) :=
        mul_pos (mul_pos hρ hi_Spool) hi_Tpool
      exact lt_of_lt_of_le hprod_pos hdense
    have hΓcard_pos : 0 < Γ.card := Nat.cast_pos.mp hΓposR
    have hΓne : Γ.Nonempty := Finset.card_pos.mp hΓcard_pos
    have hrank_ge1 : (1 : ℝ) ≤ (commonLabelRank i₀ Γ Lnat : ℝ) := by
      rw [hEeq0]
      have h1 : 1 ≤ commonLabelRank i₀ Γ 0 :=
        commonLabelRank_zero_ge_one d i₀ Γ hΓne
      exact_mod_cast h1
    have hsigma_eq := common_sigma_initial_eq M τ hτ i
    set D0 := TrackD.cutScale (regime.B i) (M.s i) M.b
      ⟨0, by have := regime.dimension_ge_three; omega⟩ with hD0def
    set D1 := TrackD.cutScale (regime.B i) (M.s i) M.b
      ⟨1, by have := regime.dimension_ge_three; omega⟩ with hD1def
    have htarget_eq : commonRankTarget M i τ =
        (Tdeg ^ d) ^ 2 * min 1 (Tdeg / (D0 * D1)) := by
      unfold commonRankTarget
      rw [hsigma_eq]
    have htarget_le_pow : commonRankTarget M i τ ≤ Tdeg ^ (2 * d) := by
      have hmin_le : min 1 (Tdeg / (D0 * D1)) ≤ 1 := min_le_left _ _
      have hsq_nn : (0 : ℝ) ≤ (Tdeg ^ d) ^ 2 := sq_nonneg _
      have hle : (Tdeg ^ d) ^ 2 * min 1 (Tdeg / (D0 * D1)) ≤ (Tdeg ^ d) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hmin_le hsq_nn
      have hpow : (Tdeg ^ d) ^ 2 = Tdeg ^ (2 * d) := by
        rw [← pow_mul]
        congr 1
        ring
      calc commonRankTarget M i τ = (Tdeg ^ d) ^ 2 * min 1 (Tdeg / (D0 * D1)) :=
          htarget_eq
        _ ≤ (Tdeg ^ d) ^ 2 * 1 := hle
        _ = Tdeg ^ (2 * d) := by rw [hpow, mul_one]
    have hdpos : 0 < d := by omega
    have h2d_ne : 2 * d ≠ 0 := by omega
    have hTpow_lt1 : Tdeg ^ (2 * d) < 1 :=
      pow_lt_one₀ hTnn hTlt h2d_ne
    have htarget_lt1 : commonRankTarget M i τ < 1 :=
      lt_of_le_of_lt htarget_le_pow hTpow_lt1
    have hE1_le : Real.exp (-θ * M.s i) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hle : -θ * M.s i ≤ 0 := by
        have hprod : (0 : ℝ) ≤ θ * M.s i := mul_nonneg hθ.le hspos.le
        linarith
      exact hle
    calc commonRankTarget M i τ * Real.exp (-θ * M.s i)
        ≤ 1 * 1 :=
          mul_le_mul (le_of_lt htarget_lt1) hE1_le (Real.exp_nonneg _) zero_le_one
      _ = 1 := mul_one _
      _ ≤ (commonLabelRank i₀ Γ Lnat : ℝ) := hrank_ge1
  · have hTge1 : 1 ≤ Tdeg := le_of_not_gt hTlt
    have hLge1 : 1 ≤ Lnat := Nat.le_floor (by simpa using hTge1)
    have hLge : Tdeg / 2 ≤ (Lnat : ℝ) := common_floor_ge_half hTge1
    have hsigma_eq := common_sigma_initial_eq M τ hτ i
    set D0 := TrackD.cutScale (regime.B i) (M.s i) M.b
      ⟨0, by have := regime.dimension_ge_three; omega⟩ with hD0def
    set D1 := TrackD.cutScale (regime.B i) (M.s i) M.b
      ⟨1, by have := regime.dimension_ge_three; omega⟩ with hD1def
    have hD0pos : 0 < D0 := TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
    have hD1pos : 0 < D1 := TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
    have hD0nn : (0 : ℝ) ≤ D0 := hD0pos.le
    have hD1nn : (0 : ℝ) ≤ D1 := hD1pos.le
    have hTD0 : Tdeg ≤ D0 := by
      have hle : τ ≤ M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ :=
        le_of_lt hτ
      have h0le : (⟨0, by have := regime.dimension_ge_three; omega⟩ : Fin d) ≤
          ⟨0, by have := regime.dimension_ge_three; omega⟩ := le_rfl
      unfold D0 Tdeg
      exact TrackD.RankCore.testDeg_mono (regime.B_pos i).le hspos.le hle
    have hTD1 : Tdeg ≤ D1 := by
      have hle : τ ≤ M.b ⟨1, by have := regime.dimension_ge_three; omega⟩ := by
        have h0le : (⟨0, by have := regime.dimension_ge_three; omega⟩ : Fin d) ≤
            ⟨1, by have := regime.dimension_ge_three; omega⟩ :=
          Fin.le_def.mpr (Nat.zero_le _)
        have hba := M.sorted h0le
        exact le_trans (le_of_lt hτ) hba
      unfold D1 Tdeg
      exact TrackD.RankCore.testDeg_mono (regime.B_pos i).le hspos.le hle
    have hD0D1_ge : Tdeg ^ 2 ≤ D0 * D1 := by
      have hle : Tdeg * Tdeg ≤ D0 * D1 :=
        mul_le_mul hTD0 hTD1 hTnn hD0nn
      rwa [← pow_two] at hle
    have htarget_eq : commonRankTarget M i τ =
        (Tdeg ^ d) ^ 2 * min 1 (Tdeg / (D0 * D1)) := by
      unfold commonRankTarget
      rw [hsigma_eq]
    have htarget_upper : commonRankTarget M i τ ≤ Tdeg ^ hInit := by
      have hpow2d : (Tdeg ^ d) ^ 2 = Tdeg ^ (2 * d) := by
        rw [← pow_mul]
        congr 1
        ring
      have hmin_le : min 1 (Tdeg / (D0 * D1)) ≤ Tdeg / (D0 * D1) :=
        min_le_right _ _
      have hsq_nn : (0 : ℝ) ≤ (Tdeg ^ d) ^ 2 := sq_nonneg _
      have hle1 : (Tdeg ^ d) ^ 2 * min 1 (Tdeg / (D0 * D1)) ≤
          (Tdeg ^ d) ^ 2 * (Tdeg / (D0 * D1)) :=
        mul_le_mul_of_nonneg_left hmin_le hsq_nn
      have hTpow_pos : (0 : ℝ) < Tdeg ^ 2 := by positivity
      have hD01_pos : (0 : ℝ) < D0 * D1 := mul_pos hD0pos hD1pos
      have hT2d1_eq : Tdeg ^ (2 * d) * (Tdeg / (D0 * D1)) =
          (Tdeg ^ (2 * d + 1) / (D0 * D1)) := by ring
      have hle2 : Tdeg ^ (2 * d) * (Tdeg / (D0 * D1)) ≤
          Tdeg ^ (2 * d + 1) / Tdeg ^ 2 := by
        have heq : Tdeg ^ (2 * d) * (Tdeg / (D0 * D1)) =
            Tdeg ^ (2 * d + 1) / (D0 * D1) := by
          have hpow_add : Tdeg ^ (2 * d) * Tdeg = Tdeg ^ (2 * d + 1) := by
            rw [← pow_succ]
          calc Tdeg ^ (2 * d) * (Tdeg / (D0 * D1))
              = (Tdeg ^ (2 * d) * Tdeg) / (D0 * D1) := by ring
            _ = Tdeg ^ (2 * d + 1) / (D0 * D1) := by rw [hpow_add]
        rw [heq]
        apply div_le_div_of_nonneg_left (by positivity) hTpow_pos hD0D1_ge
      have hpow_div : Tdeg ^ (2 * d + 1) / Tdeg ^ 2 = Tdeg ^ hInit := by
        have hpred : 2 * d + 1 = hInit + 2 := by omega
        rw [hpred]
        have hpow_add : Tdeg ^ (hInit + 2) = Tdeg ^ hInit * Tdeg ^ 2 := pow_add _ _ _
        rw [hpow_add]
        exact mul_div_cancel_right₀ _ (ne_of_gt hTpow_pos)
      calc commonRankTarget M i τ
          = (Tdeg ^ d) ^ 2 * min 1 (Tdeg / (D0 * D1)) := htarget_eq
        _ ≤ (Tdeg ^ d) ^ 2 * (Tdeg / (D0 * D1)) := hle1
        _ = Tdeg ^ (2 * d) * (Tdeg / (D0 * D1)) := by rw [hpow2d]
        _ ≤ Tdeg ^ (2 * d + 1) / Tdeg ^ 2 := hle2
        _ = Tdeg ^ hInit := hpow_div
    have hlow : cInit * 1 * Real.exp (-(θ / 2) * M.s i) * (Lnat : ℝ) ^ hInit ≤
        (commonLabelRank i₀ Γ Lnat : ℝ) := by
      have hC_le_rank : ((Lnat + hInit).choose hInit : ℝ) ≤
          (commonLabelRank i₀ Γ Lnat : ℝ) := by
        set Chart : Set (Fin d ⊕ Fin d → ℂ) :=
          (fun xy : Point d × Point d => TrackD.labelPt i₀ xy.1 xy.2) ''
            {xy | (xy.2 - xy.1) i₀ ≠ 0} with hChartdef
        set SΓ : Set (Fin d ⊕ Fin d → ℂ) :=
          (fun pq : RPoint d × RPoint d =>
            TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) ''
            (Γ : Set (RPoint d × RPoint d)) with hSΓdef
        have hRank_eq : commonLabelRank i₀ Γ Lnat = restrictionRank SΓ Lnat := rfl
        have hC_le_chart : ((Lnat + hInit).choose hInit : ℝ) ≤
            (restrictionRank Chart Lnat : ℝ) := by
          let σ_rem : Type := {i : Fin d ⊕ Fin d // i ≠ Sum.inr i₀}
          have hcard_sum : Fintype.card (Fin d ⊕ Fin d) = d + d := by
            rw [Fintype.card_sum, Fintype.card_fin]
          have hcard_single : Fintype.card {x : Fin d ⊕ Fin d // x = Sum.inr i₀} = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨_, rfl⟩, fun y => Subtype.ext y.property⟩
          have hcard_rem : Fintype.card σ_rem = hInit := by
            have hcompl := Fintype.card_subtype_compl (fun x : Fin d ⊕ Fin d => x = Sum.inr i₀)
            have heq : Fintype.card σ_rem =
                Fintype.card (Fin d ⊕ Fin d) - Fintype.card {x : Fin d ⊕ Fin d // x = Sum.inr i₀} := hcompl
            rw [hcard_sum, hcard_single] at heq
            omega
          let e : σ_rem → (Fin d ⊕ Fin d) := Subtype.val
          have he_inj : Function.Injective e := Subtype.val_injective
          have hmem_rename : ∀ F : MvPolynomial.restrictTotalDegree σ_rem ℂ Lnat,
              (MvPolynomial.rename e) F.val ∈
                MvPolynomial.restrictTotalDegree (Fin d ⊕ Fin d) ℂ Lnat := by
            intro F
            have hdeg : F.val.totalDegree ≤ Lnat := by
              have hmem : F.val ∈ MvPolynomial.restrictTotalDegree σ_rem ℂ Lnat := F.property
              rwa [MvPolynomial.mem_restrictTotalDegree] at hmem
            have hle : ((MvPolynomial.rename e) F.val).totalDegree ≤ F.val.totalDegree :=
              MvPolynomial.totalDegree_rename_le _ _
            have hle2 : ((MvPolynomial.rename e) F.val).totalDegree ≤ Lnat :=
              hle.trans hdeg
            exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hle2
          let renameSub : MvPolynomial.restrictTotalDegree σ_rem ℂ Lnat →ₗ[ℂ]
              MvPolynomial.restrictTotalDegree (Fin d ⊕ Fin d) ℂ Lnat :=
            LinearMap.codRestrict _ ((MvPolynomial.rename e).toLinearMap.comp
              (MvPolynomial.restrictTotalDegree σ_rem ℂ Lnat).subtype) hmem_rename
          let Cmap : MvPolynomial.restrictTotalDegree σ_rem ℂ Lnat →ₗ[ℂ] (Chart → ℂ) :=
            (restrictionMap Chart Lnat).comp renameSub
          have hC_inj : Function.Injective ⇑Cmap := by
            intro F1 F2 h12
            have hsub : Cmap (F1 - F2) = 0 := by
              rw [map_sub, h12, sub_self]
            have hF0 : F1 - F2 = 0 := by
              apply Subtype.ext
              have hvan_all : ∀ v : σ_rem → ℂ, MvPolynomial.eval v (F1 - F2).val = 0 := by
                intro v
                let x : Point d := fun k => v ⟨Sum.inl k, Sum.inl_ne_inr⟩
                let u : Point d := fun j => if h : j = i₀ then 1 else v ⟨Sum.inr j, fun heq => h (Sum.inr.inj heq)⟩
                have hu0 : u i₀ = 1 := by simp [u]
                set y : Point d := x + u with hydef
                have hyx : y - x = u := by rw [hydef]; abel
                have hyx0 : (y - x) i₀ ≠ 0 := by rw [hyx, hu0]; exact one_ne_zero
                set z : Fin d ⊕ Fin d → ℂ := fun i =>
                  if h : i = Sum.inr i₀ then 1 else v ⟨i, h⟩ with hzdef
                have hz_mem : z ∈ Chart := by
                  rw [hChartdef]
                  refine ⟨(x, y), hyx0, ?_⟩
                  have hlabel : TrackD.labelPt i₀ x y = TrackD.pairPt x u := by
                    unfold TrackD.labelPt
                    have heq : ((y - x) i₀)⁻¹ • (y - x) = u := by
                      rw [hyx, hu0, inv_one, one_smul]
                    rw [heq]
                  have hpair_eq : TrackD.pairPt x u = z := by
                    funext i
                    cases i with
                    | inl k =>
                      show (TrackD.pairPt x u) (Sum.inl k) = z (Sum.inl k)
                      simp only [TrackD.pairPt, Sum.elim_inl]
                      show x k = (if h : Sum.inl k = Sum.inr i₀ then 1 else v ⟨Sum.inl k, h⟩)
                      rw [dif_neg (Sum.inl_ne_inr)]
                    | inr j =>
                      show (TrackD.pairPt x u) (Sum.inr j) = z (Sum.inr j)
                      simp only [TrackD.pairPt, Sum.elim_inr]
                      show u j = (if h : Sum.inr j = Sum.inr i₀ then 1 else v ⟨Sum.inr j, h⟩)
                      by_cases hj : j = i₀
                      · have hjeq : (Sum.inr j : Fin d ⊕ Fin d) = Sum.inr i₀ := by rw [hj]
                        rw [dif_pos hjeq, hj]
                        exact hu0
                      · rw [dif_neg (fun heq => hj (Sum.inr.inj heq))]
                        show (if h : j = i₀ then 1 else v ⟨Sum.inr j, _⟩) = v ⟨Sum.inr j, _⟩
                        rw [dif_neg hj]
                  show TrackD.labelPt i₀ x y = z
                  rw [hlabel, hpair_eq]
                have hC0 : Cmap (F1 - F2) ⟨z, hz_mem⟩ = 0 := by rw [hsub]; rfl
                have htrans : MvPolynomial.eval v (F1 - F2).val = 0 := by
                  have haeval_eq : MvPolynomial.aeval z ((MvPolynomial.rename e) (F1 - F2).val) = 0 := hC0
                  have hrename_eq : MvPolynomial.aeval z ((MvPolynomial.rename e) (F1 - F2).val) =
                      MvPolynomial.aeval (z ∘ e) (F1 - F2).val :=
                    MvPolynomial.aeval_rename _ _ _
                  have hcoe_eq : z ∘ e = v := by
                    funext s
                    show z s.val = v s
                    have hs : s.val ≠ Sum.inr i₀ := s.property
                    simp only [hzdef]
                    rw [dif_neg hs]
                  rw [hrename_eq, hcoe_eq] at haeval_eq
                  simpa using haeval_eq
                exact htrans
              have hval_eq : (F1 - F2).val = 0 := by
                have h0 : ∀ v : σ_rem → ℂ, MvPolynomial.eval v (F1 - F2).val =
                    MvPolynomial.eval v 0 := by
                  intro v
                  exact (hvan_all v).trans (map_zero _).symm
                exact MvPolynomial.funext h0
              simpa using hval_eq
            exact sub_eq_zero.mp hF0
          have hfinrank_rem : Module.finrank ℂ
              (MvPolynomial.restrictTotalDegree σ_rem ℂ Lnat) =
              (Lnat + hInit).choose hInit := by
            have h := common_finrank_restrictTotalDegree_eq_choose σ_rem Lnat
            rw [hcard_rem] at h
            exact h
          have hrange_Cmap : Module.finrank ℂ ↥(LinearMap.range Cmap) =
              Module.finrank ℂ (MvPolynomial.restrictTotalDegree σ_rem ℂ Lnat) :=
            LinearMap.finrank_range_of_inj hC_inj
          have hrange_le : LinearMap.range Cmap ≤
              LinearMap.range (restrictionMap Chart Lnat) := by
            intro y hy
            rcases hy with ⟨F, rfl⟩
            exact ⟨renameSub F, rfl⟩
          haveI hfinite_dom : Module.Finite ℂ
              (MvPolynomial.restrictTotalDegree σ_rem ℂ Lnat) := by
            haveI hfin : Finite ↥{m : σ_rem →₀ ℕ | m.sum (fun _ e => e) ≤ Lnat} := by
              change Finite {m : σ_rem →₀ ℕ // m.sum (fun _ e => e) ≤ Lnat}
              exact finite_exponents_initial_aux σ_rem Lnat
            letI : Fintype ↥{m : σ_rem →₀ ℕ | m.sum (fun _ e => e) ≤ Lnat} :=
              Fintype.ofFinite _
            exact Module.Finite.of_basis
              (MvPolynomial.basisRestrictSupport ℂ
                {m | m.sum (fun _ e => e) ≤ Lnat})
          haveI hfin_pair : Module.Finite ℂ
              (MvPolynomial.restrictTotalDegree (Fin d ⊕ Fin d) ℂ Lnat) := by
            haveI hfin : Finite ↥{m : (Fin d ⊕ Fin d) →₀ ℕ | m.sum (fun _ e => e) ≤ Lnat} := by
              change Finite {m : (Fin d ⊕ Fin d) →₀ ℕ // m.sum (fun _ e => e) ≤ Lnat}
              exact finite_exponents_initial_aux (Fin d ⊕ Fin d) Lnat
            letI : Fintype ↥{m : (Fin d ⊕ Fin d) →₀ ℕ | m.sum (fun _ e => e) ≤ Lnat} :=
              Fintype.ofFinite _
            exact Module.Finite.of_basis
              (MvPolynomial.basisRestrictSupport ℂ
                {m | m.sum (fun _ e => e) ≤ Lnat})
          have hmono : Module.finrank ℂ ↥(LinearMap.range Cmap) ≤
              Module.finrank ℂ ↥(LinearMap.range (restrictionMap Chart Lnat)) :=
            Submodule.finrank_mono hrange_le
          have hC_eq : ((Lnat + hInit).choose hInit : ℝ) =
              ((Module.finrank ℂ (MvPolynomial.restrictTotalDegree σ_rem ℂ Lnat) : ℕ) : ℝ) := by
            rw [hfinrank_rem]
          calc ((Lnat + hInit).choose hInit : ℝ)
              = ((Module.finrank ℂ (MvPolynomial.restrictTotalDegree σ_rem ℂ Lnat) : ℕ) : ℝ) := hC_eq
            _ = ((Module.finrank ℂ ↥(LinearMap.range Cmap) : ℕ) : ℝ) := by
              rw [hrange_Cmap]
            _ ≤ ((Module.finrank ℂ ↥(LinearMap.range (restrictionMap Chart Lnat)) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hmono
            _ = (restrictionRank Chart Lnat : ℝ) := by
              unfold restrictionRank
              rfl
        have hchart_le_rank : (restrictionRank Chart Lnat : ℝ) ≤
            (commonLabelRank i₀ Γ Lnat : ℝ) := by
          have hker : LinearMap.ker (restrictionMap SΓ Lnat) ≤
              LinearMap.ker (restrictionMap Chart Lnat) := by
            intro F hF
            have hFdeg : F.val.totalDegree ≤ Lnat := by
              have hmem : F.val ∈ MvPolynomial.restrictTotalDegree (Fin d ⊕ Fin d) ℂ Lnat :=
                F.property
              rwa [MvPolynomial.mem_restrictTotalDegree] at hmem
            have hFvan : ∀ pq ∈ Γ, MvPolynomial.eval
                (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) F.val = 0 := by
              intro pq hpq
              have hmem : TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) ∈ SΓ :=
                Set.mem_image_of_mem _ (Finset.mem_coe.mpr hpq)
              have h0 := LinearMap.mem_ker.mp hF
              have h0z := congrFun h0 ⟨_, hmem⟩
              simpa [restrictionMap] using h0z
            obtain ⟨αx, hαx⟩ := common_zero_carrier_assignment (T.sources i)
            obtain ⟨αy, hαy⟩ := common_zero_carrier_assignment (T.targets i)
            set 𝒢 : Set (TrackD.PairPoly d) :=
              {G | G.totalDegree ≤ Lnat ∧ ∀ pq ∈ Γ, MvPolynomial.eval
                (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) G = 0} with h𝒢def
            have hFmem : F.val ∈ 𝒢 := ⟨hFdeg, hFvan⟩
            have hBcfg : TrackD.cfgB (regime.P i) = regime.B i := rfl
            have hLle : ((Lnat : ℕ) : ℝ) ≤ Tdeg := Nat.floor_le hTpos.le
            have hdegree : ∀ G ∈ 𝒢, (G.totalDegree : ℝ) ≤
                1 * TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ := by
              intro G hG
              have hGle : G.totalDegree ≤ Lnat := hG.1
              have hcast : ((G.totalDegree : ℕ) : ℝ) ≤ ((Lnat : ℕ) : ℝ) :=
                Nat.cast_le.mpr hGle
              have hTcfg : TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ = Tdeg := by
                rw [hBcfg]
              calc ((G.totalDegree : ℕ) : ℝ) ≤ ((Lnat : ℕ) : ℝ) := hcast
                _ ≤ Tdeg := hLle
                _ = 1 * TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ := by
                  rw [hTcfg, one_mul]
            have hgraph : ∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 ∧
                ∀ G ∈ 𝒢, MvPolynomial.eval
                  (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) G = 0 := by
              intro pq hpq
              exact ⟨hchart pq hpq, fun G hG => hG.2 pq hpq⟩
            have hρ0le : ρ0 / 2 ≤ ρ0 := by linarith [hρ0]
            have hTcfg : 1 ≤ TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ := by
              have hB : TrackD.cfgB (regime.P i) = regime.B i := rfl
              rw [hB]
              simpa [hTdef] using hTge1
            have hbad_le := hproduct (regime.P i) (T.sources i) (T.targets i) (M.s i)
              (ρ0 / 2) M.b hρ0le hi_PoolGood.1 hi_PoolGood.2 hi_width 0 (by omega) τ
              hOnPlateau hTcfg αx αy hαx hαy i₀ 𝒢 hdegree Γ hΓ hgraph
            set bad : Finset (RPoint d × RPoint d) := Γ.filter (fun pq =>
              ∃ G ∈ 𝒢, ∃ x ∈ αx pq.1, ∃ y ∈ αy pq.2,
                (y - x) i₀ ≠ 0 ∧ MvPolynomial.eval (TrackD.labelPt i₀ x y) G ≠ 0) with hbaddef
            have hbad_sub : bad ⊆ Γ := Finset.filter_subset _ _
            have hbad_card : ((bad.card : ℕ) : ℝ) ≤
                ρ / 2 * ((TrackD.poolPts (T.sources i)).card : ℝ) *
                ((TrackD.poolPts (T.targets i)).card : ℝ) := hbad_le
            have hprod_pos : (0 : ℝ) < ρ / 2 * ((TrackD.poolPts (T.sources i)).card : ℝ) *
                ((TrackD.poolPts (T.targets i)).card : ℝ) :=
              mul_pos (mul_pos (by positivity) hi_Spool) hi_Tpool
            have hΓpos : (0 : ℝ) < (Γ.card : ℝ) :=
              lt_of_lt_of_le (mul_pos (mul_pos hρ hi_Spool) hi_Tpool) hdense
            have hreal_lt : ((bad.card : ℕ) : ℝ) < ((Γ.card : ℕ) : ℝ) := by
              calc ((bad.card : ℕ) : ℝ)
                  ≤ ρ / 2 * _ * _ := hbad_card
                _ < ρ * _ * _ :=
                  mul_lt_mul_of_pos_right
                    (mul_lt_mul_of_pos_right (half_lt_self hρ) hi_Spool) hi_Tpool
                _ ≤ ((Γ.card : ℕ) : ℝ) := hdense
            have hcard_lt : bad.card < Γ.card := by exact_mod_cast hreal_lt
            have hne : bad ≠ Γ := by
              intro heq
              rw [heq] at hcard_lt
              exact lt_irrefl _ hcard_lt
            have hss : bad ⊂ Γ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hbad_sub, hne⟩
            obtain ⟨pq0, hpq0Γ, hpq0bad⟩ := Finset.exists_of_ssubset hss
            have hgood : ∀ G ∈ 𝒢, ∀ x : Point d, ∀ y : Point d, (y - x) i₀ ≠ 0 →
                MvPolynomial.eval (TrackD.labelPt i₀ x y) G = 0 := by
              intro G hG x y hxy
              have hmemX : ∃ X ∈ T.sources i, pq0.1 ∈ X.pts := by
                have hmem : pq0.1 ∈ TrackD.poolPts (T.sources i) := by
                  have hsub : pq0 ∈ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) :=
                    hΓ hpq0Γ
                  simpa using (Finset.mem_product.mp hsub).1
                rw [TrackD.poolPts] at hmem
                simpa using Finset.mem_biUnion.mp hmem
              obtain ⟨X0, hX0, hx0⟩ := hmemX
              have hmemY : ∃ Y ∈ T.targets i, pq0.2 ∈ Y.pts := by
                have hmem : pq0.2 ∈ TrackD.poolPts (T.targets i) := by
                  have hsub : pq0 ∈ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) :=
                    hΓ hpq0Γ
                  simpa using (Finset.mem_product.mp hsub).2
                rw [TrackD.poolPts] at hmem
                simpa using Finset.mem_biUnion.mp hmem
              obtain ⟨Y0, hY0, hy0⟩ := hmemY
              have hcarX := hαx X0 hX0 pq0.1 hx0
              have hcarY := hαy Y0 hY0 pq0.2 hy0
              have hidealX : (αx pq0.1).ideal = ⊥ :=
                TrackD.regularity_zero_carrier _ _ hcarX.1
              have hidealY : (αy pq0.2).ideal = ⊥ :=
                TrackD.regularity_zero_carrier _ _ hcarY.1
              have hxmem : x ∈ αx pq0.1 := by
                show x ∈ (αx pq0.1).points
                intro f hf
                rw [hidealX] at hf
                rw [Ideal.mem_bot.mp hf]
                simp
              have hymem : y ∈ αy pq0.2 := by
                show y ∈ (αy pq0.2).points
                intro f hf
                rw [hidealY] at hf
                rw [Ideal.mem_bot.mp hf]
                simp
              have hgood_xy : MvPolynomial.eval (TrackD.labelPt i₀ x y) G = 0 := by
                by_contra hne
                have hex : ∃ G ∈ 𝒢, ∃ x ∈ αx pq0.1, ∃ y ∈ αy pq0.2,
                    (y - x) i₀ ≠ 0 ∧ MvPolynomial.eval (TrackD.labelPt i₀ x y) G ≠ 0 :=
                  ⟨G, hG, x, hxmem, y, hymem, hxy, hne⟩
                have hP : (fun pq =>
                    ∃ G ∈ 𝒢, ∃ x ∈ αx pq.1, ∃ y ∈ αy pq.2,
                      (y - x) i₀ ≠ 0 ∧ MvPolynomial.eval (TrackD.labelPt i₀ x y) G ≠ 0) pq0 :=
                  hex
                have hbad_mem : pq0 ∈ bad := Finset.mem_filter.mpr ⟨hpq0Γ, hP⟩
                exact hpq0bad hbad_mem
              simpa using hgood_xy
            rw [LinearMap.mem_ker]
            funext z
            rcases z with ⟨zval, hzmem⟩
            show MvPolynomial.aeval zval F.val = 0
            have hzChart : zval ∈ Chart := hzmem
            rw [hChartdef] at hzChart
            obtain ⟨xy, hxyMem, rfl⟩ := hzChart
            have hxyNe : (xy.2 - xy.1) i₀ ≠ 0 := hxyMem
            have hGmem : F.val ∈ 𝒢 := hFmem
            exact hgood F.val hGmem xy.1 xy.2 hxyNe
          have hAker := (restrictionMap SΓ Lnat).finrank_range_add_finrank_ker
          have hBker := (restrictionMap Chart Lnat).finrank_range_add_finrank_ker
          have hmono : Module.finrank ℂ ↥(LinearMap.ker (restrictionMap SΓ Lnat)) ≤
              Module.finrank ℂ ↥(LinearMap.ker (restrictionMap Chart Lnat)) :=
            Submodule.finrank_mono hker
          have hle_nat : restrictionRank Chart Lnat ≤ restrictionRank SΓ Lnat := by
            unfold restrictionRank
            omega
          have hle_real : ((restrictionRank Chart Lnat : ℕ) : ℝ) ≤
              ((restrictionRank SΓ Lnat : ℕ) : ℝ) :=
            Nat.cast_le.mpr hle_nat
          have hRankSΓ : commonLabelRank i₀ Γ Lnat = restrictionRank SΓ Lnat := rfl
          calc ((restrictionRank Chart Lnat : ℕ) : ℝ)
              ≤ ((restrictionRank SΓ Lnat : ℕ) : ℝ) := hle_real
            _ = (commonLabelRank i₀ Γ Lnat : ℝ) := by rw [← hRankSΓ]
        calc ((Lnat + hInit).choose hInit : ℝ)
            ≤ ((restrictionRank Chart Lnat : ℕ) : ℝ) := hC_le_chart
          _ ≤ (commonLabelRank i₀ Γ Lnat : ℝ) := hchart_le_rank
      have hCL : cInit * (Lnat : ℝ) ^ hInit ≤ ((Lnat + hInit).choose hInit : ℝ) := by
        have hnat : Lnat ^ hInit ≤ Nat.factorial hInit * (Lnat + hInit).choose hInit :=
          common_pow_le_factorial_mul_choose Lnat hInit
        have hfac_pos_nat : 0 < Nat.factorial hInit := Nat.factorial_pos _
        have hfac_posR : (0 : ℝ) < (Nat.factorial hInit : ℝ) := by
          exact_mod_cast hfac_pos_nat
        have hle : (Lnat : ℝ) ^ hInit ≤ (Nat.factorial hInit : ℝ) *
            (((Lnat + hInit).choose hInit : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hle' : (Lnat : ℝ) ^ hInit ≤ (((Lnat + hInit).choose hInit : ℕ) : ℝ) *
            (Nat.factorial hInit : ℝ) := by
          rw [mul_comm]
          exact hle
        have hc_eq : cInit = 1 / (Nat.factorial hInit : ℝ) := rfl
        rw [hc_eq]
        rw [div_mul_eq_mul_div, one_mul]
        exact (div_le_iff₀ hfac_posR).mpr hle'
      have hcL_le_rank : cInit * (Lnat : ℝ) ^ hInit ≤
          (commonLabelRank i₀ Γ Lnat : ℝ) :=
        hCL.trans hC_le_rank
      have hE1_le : Real.exp (-(θ / 2) * M.s i) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hle : -(θ / 2) * M.s i ≤ 0 := by
          have hprod : (0 : ℝ) ≤ (θ / 2) * M.s i :=
            mul_nonneg (div_nonneg hθ.le (by norm_num)) hspos.le
          linarith
        exact hle
      have hLnn : (0 : ℝ) ≤ (Lnat : ℝ) := Nat.cast_nonneg _
      have hcL_nn : (0 : ℝ) ≤ cInit * (Lnat : ℝ) ^ hInit :=
        mul_nonneg hcInit_pos.le (pow_nonneg hLnn _)
      have hrank_nn : (0 : ℝ) ≤ (commonLabelRank i₀ Γ Lnat : ℝ) := Nat.cast_nonneg _
      calc cInit * 1 * Real.exp (-(θ / 2) * M.s i) * (Lnat : ℝ) ^ hInit
          = (cInit * (Lnat : ℝ) ^ hInit) * Real.exp (-(θ / 2) * M.s i) := by ring
        _ ≤ (commonLabelRank i₀ Γ Lnat : ℝ) * 1 :=
          mul_le_mul hcL_le_rank hE1_le (Real.exp_nonneg _) hrank_nn
        _ = (commonLabelRank i₀ Γ Lnat : ℝ) := mul_one _
    have htarg' : commonRankTarget M i τ ≤ 1 * Tdeg ^ hInit := by
      simpa using htarget_upper
    exact common_rank_equal_dim_final 1 Tdeg (Lnat : ℝ) hInit cInit θ (M.s i)
      (commonRankTarget M i τ) (commonLabelRank i₀ Γ Lnat : ℝ)
      one_pos hTpos hLge htarg' hlow hcInit_pos hi_abs
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRankProof
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem common_rank_plateau_step {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (j : ℕ) (hj : j + 1 < d)
    (hprev : ∀ τ' : ℝ, τ' < M.b ⟨j, by omega⟩ → (∀ a : Fin d, M.b a ≠ τ') →
      ∀ θ : ℝ, 0 < θ → CommonRankAt M τ' θ)
    (τ : ℝ) (hτ₁ : M.b ⟨j, by omega⟩ < τ) (hτ₂ : τ < M.b ⟨j + 1, hj⟩) :
    ∀ θ : ℝ, 0 < θ → CommonRankAt M τ θ :=
  common_rank_step_of_variant T M j hj hprev τ ⟨hτ₁, hτ₂⟩
    (common_rank_envelope_variant T M j hj τ ⟨hτ₁, hτ₂⟩)
theorem common_label_rank_proved {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (τ : ℝ) (_hτ₀ : -1 < τ) (hτ : τ < commonLastTime M)
    (hcut : ∀ a : Fin d, M.b a ≠ τ) :
    ∀ θ : ℝ, 0 < θ → ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)),
        Γ ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) →
        (∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) →
        ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) *
          (TrackD.poolPts (T.targets i)).card ≤ Γ.card →
        commonRankTarget M i τ * Real.exp (-θ * M.s i) ≤
          commonLabelRank i₀ Γ ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ :=
  common_label_rank_of_steps T M (common_rank_initial T M)
    (fun j hj hprev τ h₁ h₂ => common_rank_plateau_step T M j hj hprev τ h₁ h₂) τ hτ hcut
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonEndpoint
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem common_endpoint_margins {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (hstrict : (∀ i, 2 * M.s i ≤ Real.log (regime.B i)) ∨ commonLastTime M < 1) :
    ∃ c : ℝ, 0 < c ∧
      (∀ i, Real.exp (c * M.s i) *
        TrackD.testDeg (regime.B i) (M.s i) (commonLastTime M) ≤ regime.A i) ∧
      (∀ i, Real.exp (c * M.s i) *
        (TrackD.cutScale (regime.B i) (M.s i) M.b
          ⟨0, by have := regime.dimension_ge_three; omega⟩ *
         TrackD.cutScale (regime.B i) (M.s i) M.b
          ⟨1, by have := regime.dimension_ge_three; omega⟩) ≤ regime.A i) := by
  obtain ⟨a, ha, _, _, hpair⟩ := M.balance
  obtain ⟨c₀, hc₀, hwidth⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ i, (c₀ + commonLastTime M) * M.s i ≤ Real.log (regime.B i) := by
    rcases hstrict with hhalf | hlast
    · refine ⟨1, by norm_num, ?_⟩
      intro i
      have hlastle : commonLastTime M ≤ 1 := common_profile_time_upper M _
      exact (mul_le_mul_of_nonneg_right (by linarith : 1 + commonLastTime M ≤ 2)
        (M.width_pos i).le).trans (hhalf i)
    · refine ⟨1 - commonLastTime M, by linarith, ?_⟩
      intro i
      simpa only [sub_add_cancel, one_mul] using common_pool_width_le_logB M i
  let c : ℝ := min a c₀
  have hc : 0 < c := lt_min ha hc₀
  have hca : c ≤ a := min_le_left _ _
  have hcc : c ≤ c₀ := min_le_right _ _
  refine ⟨c, hc, ?_, ?_⟩
  · intro i
    have htime : (c + commonLastTime M) * M.s i ≤ Real.log (regime.B i) :=
      (mul_le_mul_of_nonneg_right
        (show c + commonLastTime M ≤ c₀ + commonLastTime M by linarith)
        (M.width_pos i).le).trans
        (hwidth i)
    have hexp : Real.exp ((c + commonLastTime M) * M.s i) ≤ regime.B i := by
      simpa only [Real.exp_log (regime.B_pos i)] using Real.exp_le_exp.mpr htime
    calc
      _ = regime.B i * Real.exp ((c + commonLastTime M) * M.s i) := by
        rw [show (c + commonLastTime M) * M.s i =
          c * M.s i + commonLastTime M * M.s i by ring, Real.exp_add]
        unfold TrackD.testDeg
        ring
      _ ≤ regime.B i * regime.B i := mul_le_mul_of_nonneg_left hexp (regime.B_pos i).le
      _ = regime.A i := by rw [regime.A_eq_B_sq i]; ring
  · intro i
    have hsum : c + M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ +
        M.b ⟨1, by have := regime.dimension_ge_three; omega⟩ ≤ 0 := by linarith
    have hexp : Real.exp ((c + M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ +
        M.b ⟨1, by have := regime.dimension_ge_three; omega⟩) * M.s i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hsum (M.width_pos i).le)
    calc
      _ = regime.B i ^ 2 * Real.exp ((c +
          M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ +
          M.b ⟨1, by have := regime.dimension_ge_three; omega⟩) * M.s i) := by
        rw [show (c + M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ +
          M.b ⟨1, by have := regime.dimension_ge_three; omega⟩) * M.s i =
          (c * M.s i + M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ * M.s i) +
            M.b ⟨1, by have := regime.dimension_ge_three; omega⟩ * M.s i by ring,
          Real.exp_add, Real.exp_add]
        unfold TrackD.cutScale TrackD.testDeg
        ring
      _ ≤ regime.B i ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = regime.A i := by rw [regime.A_eq_B_sq i, mul_one]
theorem strict_common_profile_contradiction {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (hstrict : (∀ i, 2 * M.s i ≤ Real.log (regime.B i)) ∨ commonLastTime M < 1) :
    False := by
  obtain ⟨c, hc, hfirst, hpair⟩ := common_endpoint_margins M hstrict
  obtain ⟨τ, hτ₀, hτ, hcut, hgap⟩ := exists_common_endpoint_test M c hc
  let θ : ℝ := c / 4
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hgap' : 2 * (d : ℝ) * (commonLastTime M - τ) + θ < c := by
    dsimp [θ]
    linarith
  have hd : 0 < (d : ℝ) := by
    exact_mod_cast (show 0 < d by have := regime.dimension_ge_three; omega)
  let ρ : ℝ := 1 / (4 * (d : ℝ))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hrank := common_label_rank_proved T M τ (by linarith) hτ hcut θ hθ ρ hρ
  have hdom := common_rank_target_dominates_cones M 1 c θ τ (by norm_num) hτ₀.le hτ
    hgap' (Eventually.of_forall hfirst) (Eventually.of_forall hpair)
  obtain ⟨i, hdense, hranki, hdomi⟩ :=
    ((selected_terminal_graph_dense T).and (hrank.and hdom)).exists
  let Γ := terminalSelectedGraph T i
  have hneq : ∀ pq ∈ Γ, pq.1 ≠ pq.2 := by
    intro pq hpq
    exact ((mem_terminalSelectedGraph T i pq.1 pq.2).mp hpq).2.2.1.1
  obtain ⟨i₀, Γ', hsub, hchart, hcard⟩ := exists_dense_common_chart
    (by have := regime.dimension_ge_three; omega) Γ hneq
  have hpool : Γ' ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) := by
    intro pq hpq
    obtain ⟨hp, hq, _, _⟩ := (mem_terminalSelectedGraph T i pq.1 pq.2).mp (hsub hpq)
    exact Finset.mem_product.mpr ⟨hp, hq⟩
  have hchartdense : ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) *
      (TrackD.poolPts (T.targets i)).card ≤ Γ'.card := by
    calc
      _ = ((1 / 4 : ℝ) * (TrackD.poolPts (T.sources i)).card *
          (TrackD.poolPts (T.targets i)).card) / (d : ℝ) := by dsimp [ρ]; ring
      _ ≤ (Γ.card : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right hdense hd.le
      _ ≤ Γ'.card := hcard
  have hlower := hranki i₀ Γ' hpool hchart hchartdense
  have hP : ∀ pq ∈ Γ', pq.1 ∈ regime.P i := by
    intro pq hpq
    have hp := ((mem_terminalSelectedGraph T i pq.1 pq.2).mp (hsub hpq)).1
    change pq.1 ∈ (T.sources i).biUnion TrackD.Piece.pts at hp
    obtain ⟨X, hX, hpX⟩ := Finset.mem_biUnion.mp hp
    exact ((T.certificate i).good.pieces_good X
      ((T.certificate i).sources_subset hX)).1.subset hpX
  have hcovered : ∀ pq ∈ Γ', TrackD.DirIn (F.family i pq.1) pq.1 pq.2 := by
    intro pq hpq
    exact ((mem_terminalSelectedGraph T i pq.1 pq.2).mp (hsub hpq)).2.2.1.2.1
  have hδpos : 0 < F.delta i := F.delta_pos i
  have hA : 0 < regime.A i := regime.A_pos i
  have hN : 0 < regime.N i := regime.N_pos i
  let x : ℝ := TrackD.testDeg (regime.B i) (M.s i) τ
  let L : ℕ := ⌊x⌋₊
  have hx : 0 < x := TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
  have hupper := covered_common_label_rank_upper (regime.P i) (F.family i)
    (F.directional i) (F.delta i * regime.N i / regime.A i) (by positivity)
    (F.degree i) i₀ Γ' hP hchart hcovered L
  have hfloor : (L : ℝ) ≤ x := Nat.floor_le hx.le
  have hupper' : (commonLabelRank i₀ Γ' L : ℝ) <
      commonRankTarget M i τ * Real.exp (-θ * M.s i) := by
    calc
      _ ≤ regime.N i * (F.delta i * regime.N i / regime.A i) * (L + 1 : ℝ) := hupper
      _ ≤ regime.N i * (F.delta i * regime.N i / regime.A i) * (x + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 * F.delta i * regime.N i ^ 2 / regime.A i * (x + 1) := by ring
      _ < _ := hdomi
  exact (not_lt_of_ge hlower) hupper'
theorem common_profile_contradiction {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (hcommon : ∀ i, T.IsCommon i) : False := by
  exact strict_common_profile_contradiction T M
    (Or.inl (common_singleton_width_half T M hcommon))
theorem outer_profile_last_eq_one {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T) :
    commonLastTime M = 1 := by
  have hle : commonLastTime M ≤ 1 :=
    common_profile_time_upper M ⟨d - 1, by have := regime.dimension_ge_three; omega⟩
  have hge : 1 ≤ commonLastTime M := by
    by_contra hlt
    have hlt' : commonLastTime M < 1 := lt_of_not_ge hlt
    exact strict_common_profile_contradiction T M (Or.inr hlt')
  exact le_antisymm hle hge
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.MORegAux
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem testDeg_eq_rpow_of_logB (B s b : ℝ) (hB : 0 < B) (hs : s = Real.log B) :
    TrackD.testDeg B s b = B ^ ((1 : ℝ) + b) := by
  unfold TrackD.testDeg
  rw [hs, mul_comm b (Real.log B), ← Real.rpow_def_of_pos hB,
    (add_comm) (1 : ℝ) b, Real.rpow_add_one hB.ne']
  exact mul_comm _ _
theorem testDeg_tendsto_atTop_of_logB {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T}
    (hs : ∀ i, M.s i = Real.log (regime.B i)) (b : ℝ) (hb : 0 < 1 + b) :
    Tendsto (fun i => TrackD.testDeg (regime.B i) (M.s i) b) atTop atTop := by
  have hB := regime.B_tendsto
  have hexp : 0 < 1 + b := hb
  have : Tendsto (fun i => (regime.B i) ^ ((1 : ℝ) + b)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp hB
  apply this.congr
  intro i
  rw [testDeg_eq_rpow_of_logB _ _ _ (regime.B_pos i) (hs i)]
theorem eventually_floor_ge_half {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T}
    (hs : ∀ i, M.s i = Real.log (regime.B i)) (b : ℝ) (hb : 0 < 1 + b) :
    ∀ᶠ i in atTop, (1 : ℝ) ≤ TrackD.testDeg (regime.B i) (M.s i) b ∧
      TrackD.testDeg (regime.B i) (M.s i) b / 2 ≤
        (⌊TrackD.testDeg (regime.B i) (M.s i) b⌋₊ : ℝ) ∧
      1 ≤ ⌊TrackD.testDeg (regime.B i) (M.s i) b⌋₊ := by
  filter_upwards [(testDeg_tendsto_atTop_of_logB hs b hb).eventually_ge_atTop 2]
    with i hi
  refine ⟨by linarith, ?_, ?_⟩
  · have hfl : TrackD.testDeg (regime.B i) (M.s i) b - 1 <
        (⌊TrackD.testDeg (regime.B i) (M.s i) b⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor (TrackD.testDeg (regime.B i) (M.s i) b)
      have hcast : ((⌊TrackD.testDeg (regime.B i) (M.s i) b⌋₊ : ℕ) : ℝ) =
          (⌊TrackD.testDeg (regime.B i) (M.s i) b⌋₊ : ℝ) := rfl
      linarith
    linarith
  · have hfl : TrackD.testDeg (regime.B i) (M.s i) b - 1 <
        (⌊TrackD.testDeg (regime.B i) (M.s i) b⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor (TrackD.testDeg (regime.B i) (M.s i) b)
      have hcast : ((⌊TrackD.testDeg (regime.B i) (M.s i) b⌋₊ : ℕ) : ℝ) =
          (⌊TrackD.testDeg (regime.B i) (M.s i) b⌋₊ : ℝ) := rfl
      linarith
    have h1 : (1 : ℝ) < (⌊TrackD.testDeg (regime.B i) (M.s i) b⌋₊ : ℝ) := by
      linarith
    have h2 : (1 : ℝ) ≤ (⌊TrackD.testDeg (regime.B i) (M.s i) b⌋₊ : ℝ) :=
      le_of_lt h1
    exact_mod_cast h2
theorem fromLists_of_definedInDegree {n : ℕ} (F : AffineFamily.Family n) (L : ℕ)
    (hL : 1 ≤ L) (hdef : AffineFamily.ComponentsDefinedInDegree F L) :
    TrackA.FromAffineLists F L := by
  refine ⟨1, fun _ => F, fun _ => L, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hL, hdef⟩
  · intro V
    constructor
    · intro hV
      exact ⟨⟨0, by omega⟩, by simpa using hV⟩
    · rintro ⟨⟨i, hi⟩, hV⟩
      have : i = 0 := by omega
      subst this
      simpa using hV
  · simp
theorem degree_filter_le {n : ℕ} (F : AffineFamily.Family n)
    (p : AffineVariety n → Prop) [DecidablePred p]
    (hnn : ∀ V ∈ F, (0 : ℚ) ≤ V.degree) :
    AffineFamily.degree (F.filter p) ≤ AffineFamily.degree F := by
  unfold AffineFamily.degree
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro V hV
    exact (Finset.mem_filter.mp hV).1
  · intro V hV _
    exact hnn V hV
theorem testDeg_ratio_tendsto_atTop {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T}
    (hs : ∀ i, M.s i = Real.log (regime.B i)) (t₀ t₁ : ℝ) (h : t₀ < t₁) :
    Tendsto (fun i => TrackD.testDeg (regime.B i) (M.s i) t₁ /
      TrackD.testDeg (regime.B i) (M.s i) t₀) atTop atTop := by
  have hratio : ∀ i, TrackD.testDeg (regime.B i) (M.s i) t₁ /
      TrackD.testDeg (regime.B i) (M.s i) t₀ =
      (regime.B i) ^ (t₁ - t₀) := by
    intro i
    have hB : 0 < regime.B i := regime.B_pos i
    unfold TrackD.testDeg
    rw [mul_div_mul_left _ _ hB.ne']
    rw [← Real.exp_sub]
    have heq : t₁ * M.s i - t₀ * M.s i = (t₁ - t₀) * M.s i := by ring
    rw [heq, hs i]
    rw [Real.rpow_def_of_pos hB]
    congr 1
    ring
  have hexp : (0 : ℝ) < t₁ - t₀ := by linarith
  have htend : Tendsto (fun i => (regime.B i) ^ (t₁ - t₀)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp regime.B_tendsto
  exact htend.congr (fun i => (hratio i).symm)
theorem eventually_regularity_degree_dominates {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T}
    (hs : ∀ i, M.s i = Real.log (regime.B i)) (t₀ t₁ : ℝ) (h : t₀ < t₁)
    (hb₀ : (0 : ℝ) < 1 + t₀) (hb₁ : (0 : ℝ) < 1 + t₁)
    (C : ℕ) :
    ∀ᶠ i in atTop, C * ⌊TrackD.testDeg (regime.B i) (M.s i) t₀⌋₊ ≤
      ⌊TrackD.testDeg (regime.B i) (M.s i) t₁⌋₊ := by
  have hT0pos : ∀ᶠ i in atTop, 0 < TrackD.testDeg (regime.B i) (M.s i) t₀ := by
    filter_upwards with i
    unfold TrackD.testDeg
    exact mul_pos (regime.B_pos i) (Real.exp_pos _)
  have hratio := testDeg_ratio_tendsto_atTop hs t₀ t₁ h
  have hbig := hratio.eventually_ge_atTop (((2 * C + 2 : ℕ) : ℝ))
  have hT1ge := (testDeg_tendsto_atTop_of_logB hs t₁ hb₁).eventually_ge_atTop 2
  filter_upwards [hT0pos, hbig, hT1ge,
    eventually_floor_ge_half hs t₁ hb₁] with i hpos hbigi hT1gei hfloor1
  have hT0le : (⌊TrackD.testDeg (regime.B i) (M.s i) t₀⌋₊ : ℝ) ≤
      TrackD.testDeg (regime.B i) (M.s i) t₀ :=
    Nat.floor_le (le_of_lt hpos)
  have hT1half : TrackD.testDeg (regime.B i) (M.s i) t₁ / 2 ≤
      (⌊TrackD.testDeg (regime.B i) (M.s i) t₁⌋₊ : ℝ) := hfloor1.2.1
  have hT0pos' : (0 : ℝ) < TrackD.testDeg (regime.B i) (M.s i) t₀ := hpos
  have hratioi : (((2 * C + 2 : ℕ) : ℝ)) ≤ TrackD.testDeg (regime.B i) (M.s i) t₁ /
      TrackD.testDeg (regime.B i) (M.s i) t₀ := hbigi
  have hmul : (((2 * C + 2 : ℕ) : ℝ)) * TrackD.testDeg (regime.B i) (M.s i) t₀ ≤
      TrackD.testDeg (regime.B i) (M.s i) t₁ := by
    rwa [le_div_iff₀ hT0pos'] at hratioi
  have hC2 : ((2 * C + 2 : ℕ) : ℝ) = 2 * (C : ℝ) + 2 := by push_cast; ring
  have hC : (C : ℝ) * (⌊TrackD.testDeg (regime.B i) (M.s i) t₀⌋₊ : ℝ) ≤
      TrackD.testDeg (regime.B i) (M.s i) t₁ / 2 := by
    have hmul2 : (2 * (C : ℝ) + 2) * TrackD.testDeg (regime.B i) (M.s i) t₀ ≤
        TrackD.testDeg (regime.B i) (M.s i) t₁ := by
      rw [← hC2]
      exact hmul
    calc (C : ℝ) * _ ≤ (C : ℝ) * TrackD.testDeg (regime.B i) (M.s i) t₀ := by
          gcongr
        _ ≤ _ := by linarith
  have hfin : (C : ℝ) * (⌊TrackD.testDeg (regime.B i) (M.s i) t₀⌋₊ : ℝ) ≤
      (⌊TrackD.testDeg (regime.B i) (M.s i) t₁⌋₊ : ℝ) := hC.trans hT1half
  have hcast : (((C * ⌊TrackD.testDeg (regime.B i) (M.s i) t₀⌋₊ : ℕ)) : ℝ) =
      (C : ℝ) * (⌊TrackD.testDeg (regime.B i) (M.s i) t₀⌋₊ : ℝ) := by
    push_cast
    ring
  rw [← hcast] at hfin
  exact Nat.cast_le.mp hfin
theorem regularity_degree_le_Bpow (B T₁ c t₁ : ℝ) (hB : 1 ≤ B)
    (hT : T₁ ≤ B ^ ((1 : ℝ) + t₁)) (hle : (1 : ℝ) + t₁ ≤ 2 - c) :
    T₁ ≤ B ^ (2 - c) :=
  hT.trans (Real.rpow_le_rpow_of_exponent_le hB hle)
theorem poolPts_card_tendsto_atTop {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (hs : ∀ i, M.s i = Real.log (regime.B i)) :
    Tendsto (fun i => ((TrackD.poolPts (T.sources i)).card : ℝ)) atTop atTop := by
  have hd3 := regime.dimension_ge_three
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    linarith
  have hlow := M.source_size.1 1 one_pos
  have hB := regime.B_tendsto
  have hbound : ∀ᶠ i in atTop, (regime.B i) ^ ((d : ℝ) - 1) ≤
      ((TrackD.poolPts (T.sources i)).card : ℝ) := by
    filter_upwards [hlow] with i hi
    have h1 := hi ()
    have hdne : (d : ℝ) ≠ 0 := by
      have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    have hNeq : regime.N i = (regime.B i) ^ (d : ℝ) := by
      have hBdef : regime.B i = (regime.N i) ^ ((1 : ℝ) / (d : ℝ)) := rfl
      have hNnn : (0 : ℝ) ≤ regime.N i := (regime.N_pos i).le
      have hmul : ((1 : ℝ) / (d : ℝ)) * (d : ℝ) = 1 := by field_simp
      have hBd : (regime.B i) ^ (d : ℝ) = regime.N i := by
        rw [hBdef, ← Real.rpow_mul hNnn, hmul, Real.rpow_one]
      exact hBd.symm
    have hseq : Real.exp (-1 * M.s i) = (regime.B i) ^ (-1 : ℝ) := by
      rw [hs i, Real.rpow_def_of_pos (regime.B_pos i)]
      congr 1
      ring
    calc (regime.B i) ^ ((d : ℝ) - 1)
        = regime.N i * Real.exp (-1 * M.s i) := by
          rw [hNeq, hseq, ← Real.rpow_add (regime.B_pos i)]
          congr 1
      _ ≤ _ := h1
  apply tendsto_atTop.2
  intro b
  filter_upwards [(((tendsto_rpow_atTop hd1).comp hB)).eventually_ge_atTop b,
    hbound] with i hi1 hi2
  exact hi1.trans hi2
theorem outer_borrow_time {F : ConeCoverageSequence regime}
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
theorem outer_rank_eq_hilbertOfSet (i₀ : Fin d)
    (Γ : Finset (RPoint d × RPoint d)) (L : ℕ) :
    commonLabelRank i₀ Γ L = hilbertOfSet (commonLabelPoints i₀ Γ) L := by
  classical
  let S : Set (Fin d ⊕ Fin d → ℂ) :=
    (fun pq : RPoint d × RPoint d =>
      TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) '' (Γ : Set (RPoint d × RPoint d))
  have hS : S = (fun pq : RPoint d × RPoint d =>
      TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) '' (Γ : Set (RPoint d × RPoint d)) := rfl
  have hRank : commonLabelRank i₀ Γ L = restrictionRank S L := by
    unfold commonLabelRank
    rfl
  have hPts : commonLabelPoints i₀ Γ =
      (fun x : Fin d ⊕ Fin d → ℂ => fun i => x (finSumFinEquiv.symm i)) '' S := by
    unfold commonLabelPoints S
    rw [Set.image_image]
  rw [hRank, hPts]
  let e : (Fin d ⊕ Fin d) ≃ Fin (d + d) := finSumFinEquiv
  let T' : Set (Point (d + d)) :=
    (fun x : Fin d ⊕ Fin d → ℂ => fun i => x (e.symm i)) '' S
  let V := AffineVariety.closure T'
  let rename := MvPolynomial.renameEquiv ℂ e
  let q : MvPolynomial.restrictTotalDegree (Fin d ⊕ Fin d) ℂ L →ₗ[ℂ] (Poly (d + d) ⧸ V.ideal) :=
    (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap.comp
      (rename.toLinearMap.comp (MvPolynomial.restrictTotalDegree (Fin d ⊕ Fin d) ℂ L).subtype)
  have hrange : LinearMap.range q = V.restrictionSpace L := by
    ext y
    change (∃ f, q f = y) ↔ ∃ f,
      f ∈ OAI.QuarticPowerFree.totalSpace L ∧
        (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap f = y
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨rename f.val, OAI.QuarticPowerFree.mem_totalSpace.mpr ?_, rfl⟩
      rw [MvPolynomial.totalDegree_renameEquiv]
      exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property
    · rintro ⟨f, hf, rfl⟩
      have hdegree : (rename.symm f).totalDegree ≤ L := by
        rw [MvPolynomial.renameEquiv_symm, MvPolynomial.totalDegree_renameEquiv]
        exact OAI.QuarticPowerFree.mem_totalSpace.mp hf
      let p : MvPolynomial.restrictTotalDegree (Fin d ⊕ Fin d) ℂ L :=
        ⟨rename.symm f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hdegree⟩
      refine ⟨p, ?_⟩
      change Ideal.Quotient.mk V.ideal (rename (rename.symm f)) =
        Ideal.Quotient.mk V.ideal f
      rw [rename.apply_symm_apply]
  have hker : LinearMap.ker (restrictionMap S L) = LinearMap.ker q := by
    ext f
    change (restrictionMap S L f = 0) ↔
      Ideal.Quotient.mk V.ideal (rename f.val) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change (restrictionMap S L f = 0) ↔
      ∀ x ∈ T', MvPolynomial.aeval x (rename f.val) = 0
    constructor
    · intro hf x hx
      obtain ⟨z, hz, rfl⟩ := hx
      have hzero := congrFun hf ⟨z, hz⟩
      change MvPolynomial.aeval z f.val = 0 at hzero
      simpa only [rename, MvPolynomial.renameEquiv_apply, MvPolynomial.aeval_rename,
        Function.comp_def, Equiv.symm_apply_apply] using hzero
    · intro hf
      funext z
      have hzero := hf (fun i => z.val (e.symm i)) ⟨z.val, z.property, rfl⟩
      change MvPolynomial.aeval z.val f.val = 0
      simpa only [rename, MvPolynomial.renameEquiv_apply, MvPolynomial.aeval_rename,
        Function.comp_def, Equiv.symm_apply_apply] using hzero
  have he := (restrictionMap S L).finrank_range_add_finrank_ker
  have hq := q.finrank_range_add_finrank_ker
  rw [← hker] at hq
  change Module.finrank ℂ (LinearMap.range (restrictionMap S L)) =
    Module.finrank ℂ (V.restrictionSpace L)
  rw [← hrange]
  exact Nat.add_right_cancel (he.trans hq.symm)
theorem outer_sigma_lower {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (j k : ℕ) (hkj : k + j + 1 = d) (hj : j < d)
    (τ' κ : ℝ) (hκ : 0 < κ)
    (hmem : M.b ⟨j, hj⟩ - κ < τ' ∧ τ' < M.b ⟨j, hj⟩)
    (htop : ∀ a : Fin d, j < a.val → M.b a = 1)
    (hτ'1 : τ' < 1) (i : ℕ)
    (hspos : 0 < M.s i) (hBpos : 0 < regime.B i) :
    TrackD.eScale (regime.B i) (M.s i) M.b (j + 1) *
      (TrackD.testDeg (regime.B i) (M.s i) τ') ^ k *
      Real.exp (-(d : ℝ) * κ * M.s i) ≤
      TrackD.sigma (regime.B i) (M.s i) M.b τ' := by
  classical
  have hd3 := regime.dimension_ge_three
  have hj1le : j + 1 ≤ d := by omega
  have hk_eq : d - (j + 1) = k := by omega
  set B := regime.B i with hBdef
  set s := M.s i with hsdef
  set t : Fin d → ℝ := M.b with htdef
  set T' := TrackD.testDeg B s τ' with hT'def
  have hBne : B ≠ 0 := ne_of_gt hBpos
  have hsnn := hspos.le
  have hT'pos : 0 < T' := TrackD.RankCore.testDeg_pos hBpos _ _
  have hDpos : ∀ a : Fin d, 0 < TrackD.cutScale B s t a :=
    fun a => TrackD.RankCore.testDeg_pos hBpos _ _
  have hmin_eq : ∀ a : Fin d, j + 1 ≤ a.val →
      min T' (TrackD.cutScale B s t a) = T' := by
    intro a ha
    apply min_eq_left
    have hb1 : t a = 1 := htop a (by omega)
    have hle : τ' ≤ t a := by rw [hb1]; exact le_of_lt hτ'1
    unfold T' TrackD.cutScale
    exact TrackD.RankCore.testDeg_mono hBpos.le hsnn hle
  have hmin_ge : ∀ a : Fin d, a.val < j + 1 →
      TrackD.cutScale B s t a * Real.exp (-κ * s) ≤ min T' (TrackD.cutScale B s t a) := by
    intro a ha
    have hval : a.val ≤ j := by omega
    have hle : t a ≤ t ⟨j, hj⟩ :=
      M.sorted (Fin.le_def.mpr hval)
    have hgap : -κ ≤ τ' - t a := by
      have h1 : t ⟨j, hj⟩ - κ < τ' := by
        have := hmem.1
        simpa [htdef] using this
      linarith
    have hexp_le : Real.exp (-κ * s) ≤ T' / TrackD.cutScale B s t a := by
      have hTeq : T' / TrackD.cutScale B s t a = Real.exp ((τ' - t a) * s) := by
        unfold T' TrackD.cutScale TrackD.testDeg
        rw [mul_div_mul_left _ _ hBne, ← Real.exp_sub]
        congr 1
        ring
      rw [hTeq]
      apply Real.exp_le_exp.mpr
      have hmul : -κ * s ≤ (τ' - t a) * s :=
        mul_le_mul_of_nonneg_right hgap hsnn
      linarith [hmul]
    have hexp1 : Real.exp (-κ * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : -κ * s ≤ 0 := by
        have hks : (0 : ℝ) ≤ κ * s := mul_nonneg hκ.le hsnn
        linarith
      linarith
    have hDpos_a := hDpos a
    apply le_min
    · calc TrackD.cutScale B s t a * Real.exp (-κ * s)
          ≤ TrackD.cutScale B s t a * (T' / TrackD.cutScale B s t a) :=
            mul_le_mul_of_nonneg_left hexp_le hDpos_a.le
        _ = T' := by field_simp
    · calc TrackD.cutScale B s t a * Real.exp (-κ * s)
          ≤ TrackD.cutScale B s t a * 1 :=
            mul_le_mul_of_nonneg_left hexp1 hDpos_a.le
        _ = _ := mul_one _
  set F1 : Finset (Fin d) := Finset.univ.filter (fun a : Fin d => a.val < j + 1) with hF1def
  have hF1card_le : F1.card ≤ d := by
    calc F1.card ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = d := by rw [Finset.card_univ, Fintype.card_fin]
  have heScale_eq : TrackD.eScale B s t (j + 1) =
      ∏ a ∈ F1, TrackD.cutScale B s t a := rfl
  have hsigma_eq : TrackD.sigma B s t τ' =
      (∏ a ∈ F1, min T' (TrackD.cutScale B s t a)) *
      (∏ a ∈ Finset.univ.filter (fun a : Fin d => j + 1 ≤ a.val),
        min T' (TrackD.cutScale B s t a)) := by
    unfold TrackD.sigma
    have hsplit := Finset.prod_filter_mul_prod_filter_not
      (s := (Finset.univ : Finset (Fin d)))
      (f := fun a => min T' (TrackD.cutScale B s t a))
      (p := fun a : Fin d => a.val < j + 1)
    have hnot : Finset.univ.filter (fun a : Fin d => ¬ a.val < j + 1) =
        Finset.univ.filter (fun a : Fin d => j + 1 ≤ a.val) := by
      apply Finset.filter_congr
      intro a _
      exact Nat.not_lt
    rw [hnot] at hsplit
    simpa [hF1def] using hsplit.symm
  have hF2eq : ∏ a ∈ Finset.univ.filter (fun a : Fin d => j + 1 ≤ a.val),
      min T' (TrackD.cutScale B s t a) = T' ^ k := by
    have h1 : ∀ a ∈ Finset.univ.filter (fun a : Fin d => j + 1 ≤ a.val),
        min T' (TrackD.cutScale B s t a) = T' := by
      intro a ha
      exact hmin_eq a (Finset.mem_filter.mp ha).2
    rw [Finset.prod_congr rfl h1, Finset.prod_const]
    congr 1
    have hcard := TrackD.RankCore.card_after (d := d) (j + 1) hj1le
    omega
  have hF1ge : (∏ a ∈ F1, TrackD.cutScale B s t a * Real.exp (-κ * s)) ≤
      (∏ a ∈ F1, min T' (TrackD.cutScale B s t a)) := by
    apply Finset.prod_le_prod₀
    · intro a _
      exact mul_nonneg (hDpos a).le (Real.exp_nonneg _)
    · intro a ha
      exact hmin_ge a (Finset.mem_filter.mp ha).2
  have hF1prod : ∏ a ∈ F1, TrackD.cutScale B s t a * Real.exp (-κ * s) =
      (∏ a ∈ F1, TrackD.cutScale B s t a) * Real.exp (-(F1.card : ℝ) * κ * s) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hexp_ge : Real.exp (-(d : ℝ) * κ * s) ≤
      Real.exp (-(F1.card : ℝ) * κ * s) := by
    apply Real.exp_le_exp.mpr
    have hcardR : (F1.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hF1card_le
    have hks : (0 : ℝ) ≤ κ * s := mul_nonneg hκ.le hsnn
    nlinarith
  have hepos : 0 < ∏ a ∈ F1, TrackD.cutScale B s t a := by
    apply Finset.prod_pos
    intro a _
    exact hDpos a
  calc TrackD.eScale B s t (j + 1) * T' ^ k * Real.exp (-(d : ℝ) * κ * s)
      = (∏ a ∈ F1, TrackD.cutScale B s t a) * T' ^ k *
        Real.exp (-(d : ℝ) * κ * s) := by rw [heScale_eq]
    _ ≤ (∏ a ∈ F1, TrackD.cutScale B s t a) * T' ^ k *
        Real.exp (-(F1.card : ℝ) * κ * s) := by gcongr
    _ = (∏ a ∈ F1, TrackD.cutScale B s t a * Real.exp (-κ * s)) * T' ^ k := by
        rw [hF1prod]; ring
    _ ≤ (∏ a ∈ F1, min T' (TrackD.cutScale B s t a)) * T' ^ k := by gcongr
    _ = TrackD.sigma B s t τ' := by rw [hsigma_eq, hF2eq]
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.OuterAssembly
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem outer_first_two_cuts_below_one {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) :
    M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ < 1 ∧
    M.b ⟨1, by have := regime.dimension_ge_three; omega⟩ < 1 := by
  obtain ⟨c, hc0, hb0, _, h01⟩ := M.balance
  have h0 : -1 ≤ M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ :=
    common_profile_time_lower M _
  have h1 : -1 ≤ M.b ⟨1, by have := regime.dimension_ge_three; omega⟩ :=
    common_profile_time_lower M _
  refine ⟨by linarith, ?_⟩
  by_contra hcon
  simp only [not_lt] at hcon
  linarith
theorem outer_final_plateau_exists {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) :
    ∃ (k j : ℕ) (hj : j < d), k + j + 1 = d ∧ 1 ≤ k ∧ k + 1 < d ∧
      M.b ⟨j, hj⟩ < 1 ∧
      ∀ a : Fin d, j < a.val → M.b a = 1 := by
  have hd := regime.dimension_ge_three
  have h01 := outer_first_two_cuts_below_one M
  have hlast : M.b ⟨d - 1, by omega⟩ = 1 := by
    have h := outer_profile_last_eq_one _ M
    rwa [commonLastTime] at h
  classical
  let S : Finset (Fin d) :=
    Finset.univ.filter (fun a : Fin d => M.b a < 1)
  have h0mem : (⟨0, by omega⟩ : Fin d) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h01.1
  have h1mem : (⟨1, by omega⟩ : Fin d) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h01.2
  have hne : S.Nonempty := ⟨_, h0mem⟩
  have hlt' : (S.max' hne).val < d := (S.max' hne).isLt
  refine ⟨d - ((S.max' hne).val + 1), (S.max' hne).val, hlt', ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · have hmax1 : (⟨1, by omega⟩ : Fin d) ≤ S.max' hne :=
      Finset.le_max' S _ h1mem
    have hlt : (S.max' hne).val ≤ d - 2 := by
      by_contra hcon
      simp only [not_le] at hcon
      have hmax : (S.max' hne).val = d - 1 := by omega
      have hmem := Finset.max'_mem S hne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hlast' : M.b (S.max' hne) = 1 := by
        have : (S.max' hne) = (⟨d - 1, by omega⟩ : Fin d) := Fin.ext hmax
        rw [this]; exact hlast
      linarith
    omega
  · have hmax1 : (⟨1, by omega⟩ : Fin d) ≤ S.max' hne :=
      Finset.le_max' S _ h1mem
    simp only [Fin.le_def] at hmax1
    omega
  · have hmem := Finset.max'_mem S hne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  · intro a ha
    have hnotmem : a ∉ S := by
      intro hmem
      have hle := Finset.le_max' S a hmem
      simp only [Fin.le_def] at hle
      omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt] at hnotmem
    have hle : M.b a ≤ M.b ⟨d - 1, by omega⟩ :=
      M.sorted (by simp only [Fin.le_def]; omega)
    linarith
end
end DistinctDistances.SparseCones
end
