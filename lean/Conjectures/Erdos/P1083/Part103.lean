import Mathlib
import Conjectures.Erdos.P1083.Part102

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.WindowBranches
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
namespace SelectedProfileSequence
def IsCommon {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (i : ℕ) : Prop :=
  ∃ X Y : TrackD.Piece d, T.sources i = {X} ∧ T.targets i = {Y} ∧
    X.width = Y.width ∧ X.width < Real.log (regime.B i)
def IsOuter {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (i : ℕ) : Prop :=
  T.sources i = T.targets i ∧
    (∀ X ∈ T.sources i, X.width = Real.log (regime.B i)) ∧
    regime.N i * Real.sqrt (F.delta i) ≤ (TrackD.poolPts (T.sources i)).card
end SelectedProfileSequence
theorem selected_window_branch {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      (∀ i, (T.comp φ hφ).IsCommon i) ∨
      (∀ i, (T.comp φ hφ).IsSeparated i) ∨
      (∀ i, (T.comp φ hφ).IsOuter i) := by
  have hvariant (i : ℕ) : T.IsCommon i ∨ T.IsSeparated i ∨ T.IsOuter i := by
    have hwin := (T.certificate i).window
    have hB : TrackD.cfgB (regime.P i) = regime.B i := rfl
    have hN : TrackD.cfgN (regime.P i) = regime.N i := rfl
    rcases hwin with hcommon | hseparated | houter
    · left
      rcases hcommon with ⟨X, Y, hX, hY, hw, hbound⟩
      rw [hB] at hbound
      exact ⟨X, Y, hX, hY, hw, hbound⟩
    · right; left
      rcases hseparated with ⟨X, Y, hX, hY, hw, hboundX, hboundY⟩
      rw [hB] at hboundX hboundY
      exact ⟨X, Y, hX, hY, hw, hboundX, hboundY⟩
    · right; right
      rcases houter with ⟨hXY, hwidth, hcard⟩
      rw [hB] at hwidth
      rw [hN] at hcard
      exact ⟨hXY, hwidth, hcard⟩
  have hfreq : (∃ᶠ i in atTop, T.IsCommon i) ∨
      (∃ᶠ i in atTop, T.IsSeparated i) ∨
      (∃ᶠ i in atTop, T.IsOuter i) := by
    have hevt : ∀ᶠ i in atTop, T.IsCommon i ∨ T.IsSeparated i ∨ T.IsOuter i :=
      Eventually.of_forall hvariant
    have hf := hevt.frequently
    rwa [frequently_or_distrib, frequently_or_distrib] at hf
  rcases hfreq with hcom | hsep | hout
  · obtain ⟨φ, hφ, h⟩ := Filter.extraction_of_frequently_atTop hcom
    exact ⟨φ, hφ, Or.inl h⟩
  · obtain ⟨φ, hφ, h⟩ := Filter.extraction_of_frequently_atTop hsep
    exact ⟨φ, hφ, Or.inr (Or.inl h)⟩
  · obtain ⟨φ, hφ, h⟩ := Filter.extraction_of_frequently_atTop hout
    exact ⟨φ, hφ, Or.inr (Or.inr h)⟩
theorem selected_common_profile {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (hcommon : ∃ᶠ i in atTop, T.IsCommon i) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (M : CommonPoolProfile (T.comp φ hφ)),
      ∀ i, (T.comp φ hφ).IsCommon i := by
  obtain ⟨ψ, hψ, hψcom⟩ := Filter.extraction_of_frequently_atTop hcommon
  let T' := T.comp ψ hψ
  have hwidth (i : ℕ) : ∃ s : ℝ, ∀ Z ∈ T'.sources i ∪ T'.targets i, Z.width = s := by
    obtain ⟨X, Y, hX, hY, hXYw, _⟩ := hψcom i
    refine ⟨X.width, ?_⟩
    intro Z hZ
    have hZ' : Z ∈ T.sources (ψ i) ∪ T.targets (ψ i) := hZ
    rw [hX, hY, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hZ'
    rcases hZ' with rfl | rfl
    · rfl
    · exact hXYw.symm
  obtain ⟨θ, hθ, ⟨M⟩⟩ := selected_common_pool_profile T' hwidth
  let φ := ψ ∘ θ
  have hφ : StrictMono φ := hψ.comp hθ
  have hcompEq : T'.comp θ hθ = T.comp φ hφ := rfl
  rw [hcompEq] at M
  refine ⟨φ, hφ, M, fun i => hψcom (θ i)⟩
theorem selected_outer_profile {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (houter : ∃ᶠ i in atTop, T.IsOuter i) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (M : CommonPoolProfile (T.comp φ hφ)),
      (∀ i, (T.comp φ hφ).IsOuter i) ∧
      (∀ i, M.s i = Real.log (regime.B (φ i))) := by
  obtain ⟨ψ, hψ, hψout⟩ := Filter.extraction_of_frequently_atTop houter
  let T' := T.comp ψ hψ
  have hwidth (i : ℕ) : ∃ s : ℝ, ∀ Z ∈ T'.sources i ∪ T'.targets i, Z.width = s := by
    obtain ⟨hXY, hwidth, _⟩ := hψout i
    refine ⟨Real.log (regime.B (ψ i)), ?_⟩
    intro Z hZ
    have hZ' : Z ∈ T.sources (ψ i) ∨ Z ∈ T.targets (ψ i) := Finset.mem_union.mp hZ
    rcases hZ' with h | h
    · exact hwidth Z h
    · rw [← hXY] at h
      exact hwidth Z h
  obtain ⟨θ, hθ, ⟨M⟩⟩ := selected_common_pool_profile T' hwidth
  let φ := ψ ∘ θ
  have hφ : StrictMono φ := hψ.comp hθ
  have hcompEq : T'.comp θ hθ = T.comp φ hφ := rfl
  rw [hcompEq] at M
  have hM_s (i : ℕ) : M.s i = Real.log (regime.B (φ i)) := by
    obtain ⟨X, hX⟩ := (T.comp φ hφ).certificate i |>.sources_nonempty
    have hXmem : X ∈ (T.comp φ hφ).sources i ∪ (T.comp φ hφ).targets i :=
      Finset.mem_union_left _ hX
    have h1 := M.width i X hXmem
    have h2 := (hψout (θ i)).2.1 X hX
    rw [← h1, h2]
    rfl
  exact ⟨φ, hφ, M, fun i => hψout (θ i), hM_s⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonEndpointInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem common_pool_width_le_logB {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) :
    ∀ i, M.s i ≤ Real.log (regime.B i) := by
  intro i
  obtain ⟨X, hX⟩ := (T.certificate i).sources_nonempty
  have hmem : X ∈ (T.partition i).pieces := (T.certificate i).sources_subset hX
  have hgood := ((T.certificate i).good.pieces_good X hmem).1
  obtain ⟨a, ha⟩ := hgood.width_dyadic
  have hwidth : X.width = M.s i :=
    M.width i X (Finset.mem_union_left _ hX)
  have hB : TrackD.cfgB (regime.P i) = regime.B i := rfl
  rw [hB] at ha
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
  have hXpos : 0 < X.width := hwidth.symm ▸ M.width_pos i
  rw [ha] at hXpos
  have hlog_pos : 0 < Real.log (regime.B i) := by
    have hmul : Real.log (regime.B i) =
        (Real.log (regime.B i) / (2 : ℝ) ^ a) * (2 : ℝ) ^ a := by
      field_simp
    rw [hmul]
    exact mul_pos hXpos hpow_pos
  calc M.s i = Real.log (regime.B i) / (2 : ℝ) ^ a := by
        rw [← hwidth, ha]
    _ ≤ Real.log (regime.B i) := div_le_self hlog_pos.le h1le
theorem common_profile_time_upper {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) :
    ∀ a : Fin d, M.b a ≤ 1 := by
  intro a
  apply le_of_forall_pos_le_add
  intro ε hε
  have hθ : (0 : ℝ) < ε / 2 := by positivity
  have hρ : (0 : ℝ) < ε / 2 := by positivity
  have hgood := M.good (ε / 2) hθ 1 zero_lt_one 1 le_rfl (ε / 2) hρ
  have hlim := M.limit (ε / 2) hρ
  obtain ⟨i, hgood_i, hlim_i⟩ := (hgood.and hlim).exists
  obtain ⟨X, hX⟩ := (T.certificate i).sources_nonempty
  have hXmem : X ∈ T.sources i ∪ T.targets i := Finset.mem_union_left _ hX
  have hpool : TrackD.PoolGood (regime.P i) (ε / 2) 1 1 (ε / 2)
      (T.sources i) (M.s i) M.b := hgood_i.1
  have hpiece : TrackD.PieceGood (regime.P i) (ε / 2) 1 1 X :=
    hpool.pieces X hX
  have htime := (hpiece.time_range a).2
  have hclose := hlim_i X hXmem a
  rw [abs_le] at hclose
  linarith
theorem common_profile_sigma_last {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) (i : ℕ) :
    TrackD.sigma (regime.B i) (M.s i) M.b (commonLastTime M) = regime.N i := by
  have hd3 := regime.dimension_ge_three
  have hdpos_nat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos_nat
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  have hBpos := regime.B_pos i
  have hNpos := regime.N_pos i
  have hspos := M.width_pos i
  have hlast : ∀ j : Fin d, M.b j ≤ commonLastTime M := by
    intro j
    unfold commonLastTime
    apply M.sorted
    show j ≤ ⟨d - 1, by omega⟩
    rw [Fin.le_def]
    simp only
    omega
  have hmin : ∀ j : Fin d,
      min (TrackD.testDeg (regime.B i) (M.s i) (commonLastTime M))
        (TrackD.cutScale (regime.B i) (M.s i) M.b j) =
      TrackD.cutScale (regime.B i) (M.s i) M.b j := by
    intro j
    apply min_eq_right
    show TrackD.cutScale (regime.B i) (M.s i) M.b j ≤
      TrackD.testDeg (regime.B i) (M.s i) (commonLastTime M)
    unfold TrackD.cutScale
    exact TrackD.RankCore.testDeg_mono hBpos.le hspos.le (hlast j)
  have hsig : TrackD.sigma (regime.B i) (M.s i) M.b (commonLastTime M) =
      ∏ j : Fin d, TrackD.cutScale (regime.B i) (M.s i) M.b j := by
    unfold TrackD.sigma
    apply Finset.prod_congr rfl
    intro j _
    exact hmin j
  rw [hsig]
  have hcut : ∀ j : Fin d, TrackD.cutScale (regime.B i) (M.s i) M.b j =
      regime.B i * Real.exp (M.b j * M.s i) := by
    intro j
    rfl
  simp_rw [hcut]
  rw [Finset.prod_mul_distrib]
  have hprodB : (∏ _ : Fin d, regime.B i) = regime.B i ^ d := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprodB]
  have hexp : (∏ j : Fin d, Real.exp (M.b j * M.s i)) =
      Real.exp ((∑ j : Fin d, M.b j) * M.s i) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_mul]
  rw [hexp, M.sum_zero]
  simp only [zero_mul, Real.exp_zero, mul_one]
  have hBdef : regime.B i = regime.N i ^ ((1 : ℝ) / (d : ℝ)) := rfl
  rw [hBdef]
  have hrpow : (regime.N i ^ ((1 : ℝ) / (d : ℝ))) ^ d =
      regime.N i ^ (((1 : ℝ) / (d : ℝ)) * (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  rw [hrpow]
  have hone : ((1 : ℝ) / (d : ℝ)) * (d : ℝ) = 1 := by
    field_simp
  rw [hone, Real.rpow_one]
theorem common_singleton_width_half {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (hcommon : ∀ i, T.IsCommon i) :
    ∀ i, 2 * M.s i ≤ Real.log (regime.B i) := by
  intro i
  obtain ⟨X, Y, hXs, hYs, hXYw, hbound⟩ := hcommon i
  have hXsrc : X ∈ T.sources i := by rw [hXs]; exact Finset.mem_singleton_self X
  have hmem : X ∈ (T.partition i).pieces := (T.certificate i).sources_subset hXsrc
  have hgood := ((T.certificate i).good.pieces_good X hmem).1
  obtain ⟨a, ha⟩ := hgood.width_dyadic
  have hB : TrackD.cfgB (regime.P i) = regime.B i := rfl
  rw [hB] at ha
  have hwidth : X.width = M.s i :=
    M.width i X (Finset.mem_union_left _ hXsrc)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hspos := M.width_pos i
  have hXpos : 0 < X.width := hwidth.symm ▸ hspos
  rw [ha] at hXpos hwidth hbound
  have hlog_pos : 0 < Real.log (regime.B i) := by
    have hmul : Real.log (regime.B i) =
        (Real.log (regime.B i) / (2 : ℝ) ^ a) * (2 : ℝ) ^ a := by
      field_simp
    rw [hmul]
    exact mul_pos hXpos hpow_pos
  have hane : a ≠ 0 := by
    intro h
    subst h
    simp at hbound
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr hane
  have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ a := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
      _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha1
  have hfrac : (2 : ℝ) / (2 : ℝ) ^ a ≤ 1 := (div_le_one hpow_pos).mpr h2le
  have h2s : 2 * M.s i = Real.log (regime.B i) * ((2 : ℝ) / (2 : ℝ) ^ a) := by
    rw [← hwidth]
    ring
  rw [h2s]
  calc Real.log (regime.B i) * ((2 : ℝ) / (2 : ℝ) ^ a)
      ≤ Real.log (regime.B i) * 1 :=
        mul_le_mul_of_nonneg_left hfrac hlog_pos.le
    _ = Real.log (regime.B i) := mul_one _
theorem exists_common_endpoint_test {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (c : ℝ) (hc : 0 < c) :
    ∃ τ : ℝ, 0 < τ ∧ τ < commonLastTime M ∧
      (∀ a : Fin d, M.b a ≠ τ) ∧
      2 * (d : ℝ) * (commonLastTime M - τ) < c / 2 := by
  obtain ⟨cb, hcb, _, hblast, _⟩ := M.balance
  have hlast_pos : 0 < commonLastTime M :=
    lt_of_lt_of_le hcb hblast
  have hdpos_nat : 0 < d := by have := regime.dimension_ge_three; omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos_nat
  have h8d : (0 : ℝ) < 8 * (d : ℝ) := by positivity
  set last := commonLastTime M with hlastdef
  set δ : ℝ := min (last / 2) (c / (8 * (d : ℝ))) with hδdef
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ last / 2 := min_le_left _ _
  have hδ2 : δ ≤ c / (8 * (d : ℝ)) := min_le_right _ _
  have hDpos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hDne : ((d : ℝ) + 2) ≠ 0 := ne_of_gt hDpos
  let t : ℕ → ℝ := fun k => last - δ * (((k : ℝ) + 1) / ((d : ℝ) + 2))
  have hmem_of_le : ∀ k : ℕ, k ≤ d →
      last - δ < t k ∧ t k < last := by
    intro k hk
    have hkR : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk
    have h1 : (0 : ℝ) < ((k : ℝ) + 1) / ((d : ℝ) + 2) := by positivity
    have h2 : ((k : ℝ) + 1) / ((d : ℝ) + 2) < 1 := by
      rw [div_lt_one hDpos]
      linarith
    constructor
    · simp only [t]
      have : δ * (((k : ℝ) + 1) / ((d : ℝ) + 2)) < δ := by
        calc δ * (((k : ℝ) + 1) / ((d : ℝ) + 2))
            < δ * 1 := mul_lt_mul_of_pos_left h2 hδpos
          _ = δ := mul_one _
      linarith
    · simp only [t]
      have : 0 < δ * (((k : ℝ) + 1) / ((d : ℝ) + 2)) :=
        mul_pos hδpos h1
      linarith
  have htinj : Function.Injective t := by
    intro k l h
    simp only [t] at h
    have hsub : δ * (((k : ℝ) + 1) / ((d : ℝ) + 2)) =
        δ * (((l : ℝ) + 1) / ((d : ℝ) + 2)) := by
      have h' : last - δ * (((k : ℝ) + 1) / ((d : ℝ) + 2)) =
          last - δ * (((l : ℝ) + 1) / ((d : ℝ) + 2)) := h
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
  let F : Finset ℝ := Finset.image M.b Finset.univ
  have hFcard : F.card ≤ d := by
    calc F.card ≤ Finset.univ.card := Finset.card_image_le
      _ = d := by rw [Finset.card_univ, Fintype.card_fin]
  have hnotsub : ¬ S ⊆ F := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  rw [Finset.not_subset] at hnotsub
  obtain ⟨τ, hτS, hτnot⟩ := hnotsub
  rw [Finset.mem_image] at hτS
  obtain ⟨k, hkrange, rfl⟩ := hτS
  have hk_le : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hkrange)
  have hIoo := hmem_of_le k hk_le
  have hτpos : 0 < t k := by
    have hge : last / 2 ≤ last - δ := by linarith
    have hpos2 : 0 < last / 2 := by linarith
    linarith
  have hτlt : t k < last := hIoo.2
  have hgap_lt : last - t k < δ := by linarith
  have h2d : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hbound : 2 * (d : ℝ) * (last - t k) < c / 2 := by
    have hdne' : (d : ℝ) ≠ 0 := ne_of_gt hdpos
    calc 2 * (d : ℝ) * (last - t k) < 2 * (d : ℝ) * δ :=
          mul_lt_mul_of_pos_left hgap_lt h2d
      _ ≤ 2 * (d : ℝ) * (c / (8 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hδ2 h2d.le
      _ = c / 4 := by field_simp; ring
      _ < c / 2 := by linarith
  refine ⟨t k, hτpos, hτlt, ?_, hbound⟩
  intro a ha
  apply hτnot
  show t k ∈ F
  unfold F
  rw [Finset.mem_image]
  exact ⟨a, Finset.mem_univ a, ha⟩
theorem exists_dense_common_chart (hd : 1 ≤ d)
    (Γ : Finset (RPoint d × RPoint d)) (hneq : ∀ pq ∈ Γ, pq.1 ≠ pq.2) :
    ∃ i₀ : Fin d, ∃ Γ' : Finset (RPoint d × RPoint d), Γ' ⊆ Γ ∧
      (∀ pq ∈ Γ', (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) ∧
      (Γ.card : ℝ) / (d : ℝ) ≤ Γ'.card := by
  classical
  have hdpos_nat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos_nat
  have htoC_inj : Function.Injective (TrackD.toC (d := d)) :=
    profile_toC_injective
  have hcover : ∀ pq ∈ Γ, ∃ i₀ : Fin d,
      (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 := by
    intro pq hpq
    have hne : pq.1 ≠ pq.2 := hneq pq hpq
    have htoCne : TrackD.toC pq.1 ≠ TrackD.toC pq.2 :=
      fun h => hne (htoC_inj h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp htoCne
    have hne' : TrackD.toC pq.2 i ≠ TrackD.toC pq.1 i :=
      fun heq => hi heq.symm
    exact ⟨i, by simpa [Pi.sub_apply] using sub_ne_zero.mpr hne'⟩
  let F : Fin d → Finset (RPoint d × RPoint d) :=
    fun i₀ => Γ.filter (fun pq => (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0)
  have hsub : Γ ⊆ Finset.univ.biUnion F := by
    intro pq hpq
    rw [Finset.mem_biUnion]
    obtain ⟨i₀, hi₀⟩ := hcover pq hpq
    exact ⟨i₀, Finset.mem_univ i₀, Finset.mem_filter.mpr ⟨hpq, hi₀⟩⟩
  have hcard_le : Γ.card ≤ ∑ i₀ ∈ Finset.univ, (F i₀).card := by
    calc Γ.card ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ i₀ ∈ Finset.univ, (F i₀).card :=
          Finset.card_biUnion_le
  have hcast : (Γ.card : ℝ) ≤ ∑ i₀ ∈ Finset.univ, ((F i₀).card : ℝ) := by
    calc (Γ.card : ℝ) ≤ (((∑ i₀ ∈ Finset.univ, (F i₀).card : ℕ)) : ℝ) := by
            exact_mod_cast hcard_le
      _ = ∑ i₀ ∈ Finset.univ, ((F i₀).card : ℝ) := by
            rw [Nat.cast_sum]
  by_contra hnone
  rw [not_exists] at hnone
  have hlt : ∀ i₀ : Fin d, ((F i₀).card : ℝ) < (Γ.card : ℝ) / (d : ℝ) := by
    intro i₀
    by_contra hge
    rw [not_lt] at hge
    have hsubF : F i₀ ⊆ Γ := Finset.filter_subset _ _
    have hchartF : ∀ pq ∈ F i₀,
        (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 := by
      intro pq hpq
      exact (Finset.mem_filter.mp hpq).2
    exact hnone i₀ ⟨F i₀, hsubF, hchartF, hge⟩
  have hsum_lt : ∑ i₀ ∈ Finset.univ, ((F i₀).card : ℝ) < (Γ.card : ℝ) := by
    calc ∑ i₀ ∈ Finset.univ, ((F i₀).card : ℝ)
        < ∑ _i₀ ∈ Finset.univ, ((Γ.card : ℝ) / (d : ℝ)) :=
          Finset.sum_lt_sum (fun i₀ _ => (hlt i₀).le)
            (by
              obtain ⟨i₀⟩ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
              exact ⟨i₀, Finset.mem_univ i₀, hlt i₀⟩)
      _ = (Γ.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  linarith
theorem commonLabelRank_row_le (i₀ : Fin d) (p : RPoint d)
    (Γp : Finset (RPoint d × RPoint d))
    (hfirst : ∀ pq ∈ Γp, pq.1 = p)
    (hchart : ∀ pq ∈ Γp, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0)
    (L : ℕ) :
    restrictionRank ((fun pq : RPoint d × RPoint d =>
      TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) '' (↑Γp : Set (RPoint d × RPoint d))) L ≤
    rowDirectionRank (TrackD.toC p)
      (Γp.image Prod.snd) L := by
  classical
  let Xp : Fin d → ℂ := TrackD.toC p
  let e : Fin d ⊕ Fin d → MvPolynomial (Fin d) ℂ :=
    fun i => match i with
      | Sum.inl k => MvPolynomial.C (Xp k)
      | Sum.inr k => MvPolynomial.X k
  let phi' : MvPolynomial (Fin d ⊕ Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ :=
    (MvPolynomial.aeval e).toLinearMap
  let etaFun : MvPolynomial (Fin d) ℂ → MvPolynomial (Fin d) ℂ :=
    fun G => ∑ j ∈ Finset.range (L + 1),
      (MvPolynomial.homogeneousComponent j G * MvPolynomial.X i₀ ^ (L - j))
  have heta_add : ∀ G1 G2 : MvPolynomial (Fin d) ℂ,
      etaFun (G1 + G2) = etaFun G1 + etaFun G2 := by
    intro G1 G2
    simp only [etaFun, map_add, add_mul, Finset.sum_add_distrib]
  have heta_smul : ∀ (c : ℂ) (G : MvPolynomial (Fin d) ℂ),
      etaFun (c • G) = c • etaFun G := by
    intro c G
    simp only [etaFun, map_smul, smul_mul_assoc, Finset.smul_sum]
  let eta' : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ :=
    { toFun := etaFun, map_add' := heta_add, map_smul' := heta_smul }
  let psi' : MvPolynomial (Fin d ⊕ Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ :=
    eta'.comp phi'
  have he_deg : ∀ i : Fin d ⊕ Fin d, (e i).totalDegree ≤ 1 := by
    intro i
    cases i with
    | inl k => simp [e, MvPolynomial.totalDegree_C]
    | inr k => simp [e, MvPolynomial.totalDegree_X]
  have hphi_deg : ∀ F : MvPolynomial (Fin d ⊕ Fin d) ℂ,
      (phi' F).totalDegree ≤ F.totalDegree := by
    intro F
    conv_lhs => rw [show phi' F = MvPolynomial.aeval e F from rfl]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro m hm
    rw [MvPolynomial.aeval_monomial]
    have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (F.coeff m))
      (m.prod fun i k => e i ^ k)
    simp only [MvPolynomial.totalDegree_C, zero_add] at hmul
    apply hmul.trans
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    apply le_trans _ (MvPolynomial.le_totalDegree hm)
    apply Finset.sum_le_sum
    intro i _
    simpa only [Nat.mul_one] using
      (MvPolynomial.totalDegree_pow (e i) (m i)).trans
        (Nat.mul_le_mul_left (m i) (he_deg i))
  have heta_hom : ∀ G : MvPolynomial (Fin d) ℂ,
      (eta' G).IsHomogeneous L := by
    intro G
    show etaFun G |>.IsHomogeneous L
    unfold etaFun
    apply MvPolynomial.IsHomogeneous.sum
    intro j hj
    have hjL : j ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h1 : (MvPolynomial.homogeneousComponent j G).IsHomogeneous j :=
      MvPolynomial.homogeneousComponent_isHomogeneous j G
    have h2 : (MvPolynomial.X i₀ ^ (L - j) : MvPolynomial (Fin d) ℂ).IsHomogeneous (L - j) := by
      have hX : (MvPolynomial.X i₀ : MvPolynomial (Fin d) ℂ).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X ℂ i₀
      have := hX.pow (L - j)
      simpa using this
    have hmul := h1.mul h2
    have heq : j + (L - j) = L := Nat.add_sub_of_le hjL
    rwa [heq] at hmul
  have hhom_smul : ∀ (H : MvPolynomial (Fin d) ℂ) (j : ℕ),
      H.IsHomogeneous j → ∀ (c : ℂ) (u : Fin d → ℂ),
        MvPolynomial.aeval (c • u) H = c ^ j * MvPolynomial.aeval u H := by
    intro H j hH c u
    conv_lhs => rw [H.as_sum]
    rw [map_sum]
    conv_rhs => rw [H.as_sum]
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hdeg : m.degree = j := by
      have h := hH (Finsupp.mem_support_iff.mp hm)
      have h' : Finsupp.weight (fun _ : Fin d => (1 : ℕ)) m = j := by
        simpa only [Pi.one_def] using h
      rw [← Finsupp.degree_eq_weight_one] at h'
      exact h'
    have hsmul : ∀ i : Fin d, (c • u) i = c * u i := fun i => by
      simp [Pi.smul_apply, smul_eq_mul]
    have hprod : m.prod (fun i k => (c • u) i ^ k) =
        c ^ j * m.prod (fun i k => u i ^ k) := by
      simp_rw [hsmul]
      show (∏ i ∈ m.support, (c * u i) ^ m i) = c ^ j * ∏ i ∈ m.support, u i ^ m i
      calc (∏ i ∈ m.support, (c * u i) ^ m i) =
          ∏ i ∈ m.support, c ^ m i * u i ^ m i := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [mul_pow]
        _ = (∏ i ∈ m.support, c ^ m i) * ∏ i ∈ m.support, u i ^ m i := by
            rw [Finset.prod_mul_distrib]
        _ = c ^ j * ∏ i ∈ m.support, u i ^ m i := by
            rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hdeg]
    simp only [MvPolynomial.aeval_monomial, map_mul,
      MvPolynomial.aeval_C]
    rw [hprod]
    ring
  have hsubst : ∀ (F : MvPolynomial (Fin d ⊕ Fin d) ℂ) (u : Fin d → ℂ),
      MvPolynomial.aeval u (phi' F) =
        MvPolynomial.aeval (Sum.elim Xp u) F := by
    intro F u
    have hhom : (MvPolynomial.aeval u).comp (MvPolynomial.aeval e) =
        MvPolynomial.aeval (Sum.elim Xp u) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      have heq : MvPolynomial.aeval u (e i) = Sum.elim Xp u i := by
        cases i with
        | inl k =>
            simp [e, Sum.elim_inl, Xp]
        | inr k =>
            simp [e, MvPolynomial.aeval_X, Sum.elim_inr]
      exact heq
    calc MvPolynomial.aeval u (phi' F)
        = ((MvPolynomial.aeval u).comp (MvPolynomial.aeval e)) F := by
          simp [phi']
      _ = MvPolynomial.aeval (Sum.elim Xp u) F := by rw [hhom]
  have hhom_eval : ∀ (G : MvPolynomial (Fin d) ℂ),
      G.totalDegree ≤ L → ∀ (c₀ : ℂ) (u v : Fin d → ℂ),
        v = c₀ • u → u i₀ = 1 →
        MvPolynomial.aeval v (eta' G) = c₀ ^ L * MvPolynomial.aeval u G := by
    intro G hG c₀ u v hv hu
    have hv0 : v i₀ = c₀ := by
      rw [hv]
      simp [Pi.smul_apply, smul_eq_mul, hu]
    show MvPolynomial.aeval v (etaFun G) = _
    unfold etaFun
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range (L + 1),
        MvPolynomial.aeval v
          (MvPolynomial.homogeneousComponent j G * MvPolynomial.X i₀ ^ (L - j)) =
        c₀ ^ L * MvPolynomial.aeval u (MvPolynomial.homogeneousComponent j G) := by
      intro j hj
      have hjL : j ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [map_mul, map_pow, MvPolynomial.aeval_X]
      rw [hv]
      rw [hhom_smul _ j (MvPolynomial.homogeneousComponent_isHomogeneous j G) c₀ u]
      have hv0' : ((c₀ • u) i₀) = c₀ := by
        simp [Pi.smul_apply, smul_eq_mul, hu]
      rw [hv0']
      have hpow : c₀ ^ j * c₀ ^ (L - j) = c₀ ^ L := by
        rw [← pow_add]
        congr 1
        exact Nat.add_sub_of_le hjL
      calc c₀ ^ j * MvPolynomial.aeval u ((MvPolynomial.homogeneousComponent j) G) * c₀ ^ (L - j)
          = (c₀ ^ j * c₀ ^ (L - j)) * MvPolynomial.aeval u ((MvPolynomial.homogeneousComponent j) G) := by
            ring
        _ = c₀ ^ L * MvPolynomial.aeval u ((MvPolynomial.homogeneousComponent j) G) := by
            rw [hpow]
    rw [Finset.sum_congr rfl (fun j hj => hterm j hj)]
    rw [← Finset.mul_sum]
    congr 1
    have hsum : ∑ j ∈ Finset.range (L + 1),
        MvPolynomial.aeval u (MvPolynomial.homogeneousComponent j G) =
        MvPolynomial.aeval u G := by
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [map_sum]
      symm
      apply Finset.sum_subset
      ·
        apply Finset.range_mono
        omega
      · intro j hj1 hj2
        have hjdeg : G.totalDegree < j := by
          have h1 : ¬ (j < G.totalDegree + 1) := by
            simpa [Finset.mem_range] using hj2
          omega
        rw [MvPolynomial.homogeneousComponent_eq_zero j G hjdeg]
        simp
    exact hsum
  have hscale : ∀ (F : MvPolynomial (Fin d ⊕ Fin d) ℂ),
      F.totalDegree ≤ L → ∀ pq ∈ Γp,
        let y := TrackD.toC pq.2
        let v : Fin d → ℂ := y - Xp
        let c₀ : ℂ := v i₀
        MvPolynomial.aeval v (psi' F) =
          c₀ ^ L * MvPolynomial.aeval
            (TrackD.labelPt i₀ Xp y) F := by
    intro F hF pq hpq
    have hp1 : pq.1 = p := hfirst pq hpq
    have hXp : TrackD.toC pq.1 = Xp := by rw [hp1]
    have hchartpq := hchart pq hpq
    rw [hXp] at hchartpq
    set y : Fin d → ℂ := TrackD.toC pq.2 with hy
    set v : Fin d → ℂ := y - Xp with hv
    have hc₀ : v i₀ ≠ 0 := hchartpq
    set c₀ : ℂ := v i₀ with hc₀def
    have hc₀ne : c₀ ≠ 0 := hc₀
    set u : Fin d → ℂ := c₀⁻¹ • v with hugeo
    have hu0 : u i₀ = 1 := by
      simp only [hugeo, Pi.smul_apply, smul_eq_mul, hc₀def]
      exact inv_mul_cancel₀ hc₀
    have hv_eq : v = c₀ • u := by
      rw [hugeo]
      simp only [smul_smul]
      have : c₀ * c₀⁻¹ = 1 := mul_inv_cancel₀ hc₀ne
      simp only [this, one_smul]
    have hGdeg : (phi' F).totalDegree ≤ L :=
      (hphi_deg F).trans hF
    have hG : phi' F = phi' F := rfl
    have heta := hhom_eval (phi' F) hGdeg c₀ u v hv_eq hu0
    have hsub := hsubst F u
    have hlabel : TrackD.labelPt i₀ Xp y = Sum.elim Xp u := rfl
    calc MvPolynomial.aeval v (psi' F)
        = MvPolynomial.aeval v (eta' (phi' F)) := rfl
      _ = c₀ ^ L * MvPolynomial.aeval u (phi' F) := heta
      _ = c₀ ^ L * MvPolynomial.aeval (Sum.elim Xp u) F := by rw [hsub]
      _ = c₀ ^ L * MvPolynomial.aeval (TrackD.labelPt i₀ Xp y) F := by rw [hlabel]
  let V1sub : Submodule ℂ (MvPolynomial (Fin d ⊕ Fin d) ℂ) :=
    MvPolynomial.restrictTotalDegree (Fin d ⊕ Fin d) ℂ L
  let Hsub : Submodule ℂ (MvPolynomial (Fin d) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin d) ℂ L
  let TpSet : Set (Fin d ⊕ Fin d → ℂ) :=
    (fun pq : RPoint d × RPoint d =>
      TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) '' (↑Γp : Set (RPoint d × RPoint d))
  let Q : Finset (RPoint d) := Γp.image Prod.snd
  let A : ↥V1sub →ₗ[ℂ] (TpSet → ℂ) :=
    DistinctDistances.restrictionMap TpSet L
  let Brep : ↥Q → (Fin d → ℂ) := fun q => TrackD.toC (q.val) - Xp
  let B : ↥Hsub →ₗ[ℂ] (↥Q → ℂ) :=
    { toFun := fun H q => MvPolynomial.aeval (Brep q) (H.val),
      map_add' := by intro x y; funext q; simp [map_add],
      map_smul' := by intro c x; funext q; simp [map_smul] }
  have hpsi_mem : ∀ F : ↥V1sub, (psi' (F.val)) ∈ Hsub := by
    intro F
    simp only [Hsub]
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact heta_hom (phi' (F.val))
  let psiSub : ↥V1sub →ₗ[ℂ] ↥Hsub :=
    LinearMap.codRestrict Hsub (psi'.comp V1sub.subtype) hpsi_mem
  have hker : LinearMap.ker (B.comp psiSub) ≤ LinearMap.ker A := by
    intro F hF
    have hB0 : ∀ q : ↥Q, B (psiSub F) q = 0 := by
      have h0 : (B.comp psiSub) F = 0 := LinearMap.mem_ker.mp hF
      intro q
      have h0q := congrFun h0 q
      simpa [LinearMap.comp_apply] using h0q
    rw [LinearMap.mem_ker]
    funext ℓ
    rcases ℓ with ⟨ℓval, hℓ⟩
    simp only [TpSet] at hℓ
    rcases hℓ with ⟨pq, hpq, rfl⟩
    have hpqF : pq ∈ Γp := Finset.mem_coe.mp hpq
    have hp1 : pq.1 = p := hfirst pq hpqF
    have hqQ : pq.2 ∈ Q := Finset.mem_image.mpr ⟨pq, hpqF, rfl⟩
    let q : ↥Q := ⟨pq.2, hqQ⟩
    have hBq : B (psiSub F) q = 0 := hB0 q
    have hFdeg : (F.val).totalDegree ≤ L := by
      have hmem : F.val ∈ V1sub := F.property
      rwa [MvPolynomial.mem_restrictTotalDegree] at hmem
    have hsc := hscale (F.val) hFdeg pq hpqF
    have hchartpq := hchart pq hpqF
    have hXp : TrackD.toC pq.1 = Xp := by rw [hp1]
    rw [hXp] at hchartpq
    have hc₀ne : ((TrackD.toC pq.2 - Xp) i₀) ≠ 0 := hchartpq
    have hpowne : ((TrackD.toC pq.2 - Xp) i₀) ^ L ≠ 0 :=
      pow_ne_zero L hc₀ne
    have hBq_aeval : MvPolynomial.aeval (TrackD.toC (q.val) - Xp) (psi' (F.val)) = 0 := hBq
    have heq : MvPolynomial.aeval (TrackD.toC pq.2 - Xp) (psi' (F.val)) =
        ((TrackD.toC pq.2 - Xp) i₀) ^ L *
          MvPolynomial.aeval
            (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) (F.val) := by
      have hsc' := hsc
      rw [← hXp] at hsc' ⊢
      exact hsc'
    have hqq : TrackD.toC (q.val) - Xp = TrackD.toC pq.2 - Xp := rfl
    rw [hqq, heq] at hBq_aeval
    show (A F) ⟨TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2),
      Set.mem_image_of_mem _ hpq⟩ = 0
    have hA_aeval : (A F) ⟨TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2),
        Set.mem_image_of_mem _ hpq⟩ =
        MvPolynomial.aeval (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) (F.val) := rfl
    rcases mul_eq_zero.mp hBq_aeval with hzero | hzero
    · exact absurd hzero hpowne
    · have hgoal : MvPolynomial.aeval
          (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) (F.val) = 0 := hzero
      show MvPolynomial.aeval _ (F.val) = 0
      exact hgoal
  have hrank1 : Module.finrank ℂ ↥(LinearMap.range A) ≤
      Module.finrank ℂ ↥(LinearMap.range (B.comp psiSub)) := by
    have hAker := (B.comp psiSub).finrank_range_add_finrank_ker
    have hBker := A.finrank_range_add_finrank_ker
    have hmono : Module.finrank ℂ ↥(LinearMap.ker (B.comp psiSub)) ≤
        Module.finrank ℂ ↥(LinearMap.ker A) := by
      apply Submodule.finrank_mono hker
    omega
  have hrank2 : Module.finrank ℂ ↥(LinearMap.range (B.comp psiSub)) ≤
      Module.finrank ℂ ↥(LinearMap.range B) := by
    have hsub : LinearMap.range (B.comp psiSub) ≤ LinearMap.range B := by
      intro y hy
      rcases hy with ⟨F, rfl⟩
      exact ⟨psiSub F, rfl⟩
    exact Submodule.finrank_mono hsub
  let RDirs : Set (ProjectivePoint d) := rowDirections Xp Q
  let Clos : ProjectiveVariety d := ProjectiveVariety.closure RDirs
  have hQmem : ∀ H : ↥Hsub,
      (Ideal.Quotient.mkₐ ℂ Clos.ideal).toLinearMap (H.val) ∈
        Clos.restrictionSpace L := by
    intro H
    simp only [ProjectiveVariety.restrictionSpace]
    apply Submodule.mem_map.mpr
    exact ⟨H.val, H.property, rfl⟩
  let Qmap : ↥Hsub →ₗ[ℂ] ↥(Clos.restrictionSpace L) :=
    LinearMap.codRestrict (Clos.restrictionSpace L)
      ((Ideal.Quotient.mkₐ ℂ Clos.ideal).toLinearMap.comp Hsub.subtype) hQmem
  have hkerQ : LinearMap.ker Qmap ≤ LinearMap.ker B := by
    intro H hH
    have hmem : (H.val) ∈ Clos.ideal := by
      have h0 : Qmap H = 0 := LinearMap.mem_ker.mp hH
      have h0q : (Ideal.Quotient.mkₐ ℂ Clos.ideal).toLinearMap (H.val) = 0 :=
        congrArg Subtype.val h0
      have h0mk : (Ideal.Quotient.mk Clos.ideal) (H.val) = 0 := h0q
      rwa [Ideal.Quotient.eq_zero_iff_mem] at h0mk
    have hvan : H.val ∈ ProjectiveVariety.vanishingIdeal RDirs := hmem
    rw [LinearMap.mem_ker]
    funext q
    show MvPolynomial.aeval (Brep q) (H.val) = 0
    have hqQ : q.val ∈ Q := q.property
    rcases Finset.mem_image.mp hqQ with ⟨pq, hpqF, hq⟩
    have hp1 : pq.1 = p := hfirst pq hpqF
    have hchartpq := hchart pq hpqF
    have hXp : TrackD.toC pq.1 = Xp := by rw [hp1]
    rw [hXp] at hchartpq
    have hqeq : q.val = pq.2 := by simpa using hq.symm
    have hq2 : q.val = pq.2 := hq.symm
    have hrep_ne : Brep q ≠ 0 := by
      intro h0
      have h0i : (Brep q) i₀ = 0 := by rw [h0]; rfl
      have hchart' : (TrackD.toC (q.val) - Xp) i₀ ≠ 0 := by
        rw [hq2]
        exact hchartpq
      exact hchart' h0i
    have hdir_mem : Projectivization.mk ℂ (Brep q) hrep_ne ∈ RDirs := by
      show Projectivization.mk ℂ (Brep q) hrep_ne ∈ rowDirections Xp Q
      unfold rowDirections
      simp only [Set.mem_setOf_eq]
      refine ⟨q.val, hqQ, ?_, ?_⟩
      ·
        intro hcontra
        apply hrep_ne
        show TrackD.toC (q.val) - Xp = 0
        rw [hcontra]
        simp
      ·
        unfold DistinctDistances.radialProjection
        rfl
    have hrep_mem : Brep q ∈ ProjectiveVariety.nonzeroRepresentatives RDirs := by
      exact ⟨hrep_ne, hdir_mem⟩
    have hvan_aff : H.val ∈ MvPolynomial.vanishingIdeal ℂ
        (ProjectiveVariety.nonzeroRepresentatives RDirs) := by
      exact hvan
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hvan_aff) _ hrep_mem
  have hQsurj : Function.Surjective Qmap := by
    intro s
    have hmem : s.val ∈ Clos.restrictionSpace L := s.property
    simp only [ProjectiveVariety.restrictionSpace] at hmem
    rcases Submodule.mem_map.mp hmem with ⟨H, hH, hs⟩
    refine ⟨⟨H, hH⟩, ?_⟩
    apply Subtype.ext
    show ((Ideal.Quotient.mkₐ ℂ Clos.ideal).toLinearMap.comp Hsub.subtype) ⟨H, hH⟩ = s.val
    simp only [LinearMap.comp_apply, Submodule.coe_subtype]
    exact hs
  have hQrange : LinearMap.range Qmap = ⊤ := by
    rw [LinearMap.range_eq_top.mpr hQsurj]
  let Qquot := Hsub ⧸ LinearMap.ker Qmap
  let Blift : Qquot →ₗ[ℂ] (↥Q → ℂ) :=
    Submodule.liftQ (LinearMap.ker Qmap) B hkerQ
  have hBlift_eq : ∀ H : ↥Hsub, Blift (Submodule.mkQ _ H) = B H := by
    intro H
    rfl
  have hrange_eq : LinearMap.range B = LinearMap.range Blift := by
    apply le_antisymm
    · intro y hy
      rcases hy with ⟨H, rfl⟩
      exact ⟨Submodule.mkQ _ H, hBlift_eq H⟩
    · intro y hy
      rcases hy with ⟨q, rfl⟩
      obtain ⟨H, rfl⟩ := Submodule.mkQ_surjective _ q
      exact ⟨H, (hBlift_eq H).symm⟩
  let iso1 : Qquot ≃ₗ[ℂ] ↥(LinearMap.range Qmap) :=
    LinearMap.quotKerEquivRange Qmap
  have hrange_top : LinearMap.range Qmap = ⊤ := hQrange
  have hfin_Qquot : Module.finrank ℂ Qquot =
      Module.finrank ℂ ↥(Clos.restrictionSpace L) := by
    have h1 : Module.finrank ℂ Qquot = Module.finrank ℂ ↥(LinearMap.range Qmap) :=
      LinearEquiv.finrank_eq iso1
    rw [h1, hrange_top]
    exact LinearEquiv.finrank_eq Submodule.topEquiv
  haveI : Module.Finite ℂ Qquot := by
    have htop : ↥(LinearMap.range Qmap) ≃ₗ[ℂ] ↥(Clos.restrictionSpace L) := by
      have heq : LinearMap.range Qmap = ⊤ := hrange_top
      rw [heq]
      exact Submodule.topEquiv
    have hiso : Qquot ≃ₗ[ℂ] ↥(Clos.restrictionSpace L) := iso1.trans htop
    exact Module.Finite.equiv hiso.symm
  have hrank3 : Module.finrank ℂ ↥(LinearMap.range B) ≤
      Module.finrank ℂ ↥(Clos.restrictionSpace L) := by
    rw [hrange_eq]
    calc Module.finrank ℂ ↥(LinearMap.range Blift)
        ≤ Module.finrank ℂ Qquot := LinearMap.finrank_range_le Blift
      _ = Module.finrank ℂ ↥(Clos.restrictionSpace L) := hfin_Qquot
  have hfinal : restrictionRank TpSet L ≤ rowDirectionRank Xp Q L := by
    unfold rowDirectionRank
    show Module.finrank ℂ ↥(LinearMap.range A) ≤
      Module.finrank ℂ ↥((ProjectiveVariety.closure (rowDirections Xp Q)).restrictionSpace L)
    calc Module.finrank ℂ ↥(LinearMap.range A)
        ≤ Module.finrank ℂ ↥(LinearMap.range (B.comp psiSub)) := hrank1
      _ ≤ Module.finrank ℂ ↥(LinearMap.range B) := hrank2
      _ ≤ Module.finrank ℂ ↥(Clos.restrictionSpace L) := hrank3
  exact hfinal
theorem covered_common_label_rank_upper (P : Finset (RPoint d))
    (C : RPoint d → ProjectiveFamily.Family d)
    (hC : ∀ p ∈ P, TrackD.IsDirectionalFamily (C p))
    (E : ℝ) (hE : 0 ≤ E)
    (hdegree : ∀ p ∈ P, (ProjectiveFamily.degree (C p) : ℝ) ≤ E)
    (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d))
    (hP : ∀ pq ∈ Γ, pq.1 ∈ P)
    (hchart : ∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0)
    (hcovered : ∀ pq ∈ Γ, TrackD.DirIn (C pq.1) pq.1 pq.2) (L : ℕ) :
    (commonLabelRank i₀ Γ L : ℝ) ≤ (P.card : ℝ) * E * (L + 1 : ℝ) := by
  classical
  let Gp : RPoint d → Finset (RPoint d × RPoint d) :=
    fun p => Γ.filter (fun pq => pq.1 = p)
  let Tp : RPoint d → Set (Fin d ⊕ Fin d → ℂ) := fun p =>
    (fun pq : RPoint d × RPoint d =>
      TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) '' (↑(Gp p) : Set (RPoint d × RPoint d))
  have hGpsub : ∀ p, Gp p ⊆ Γ := fun p => Finset.filter_subset _ _
  have hunion : (fun pq : RPoint d × RPoint d =>
      TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) '' (↑Γ : Set (RPoint d × RPoint d)) =
      ⋃ p ∈ P, Tp p := by
    ext z
    constructor
    · rintro ⟨pq, hpq, rfl⟩
      have hpP : pq.1 ∈ P := hP pq hpq
      refine Set.mem_iUnion.mpr ⟨pq.1, ?_⟩
      refine Set.mem_iUnion.mpr ⟨hpP, ?_⟩
      show TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) ∈ Tp pq.1
      show _ ∈ _ '' (↑(Gp pq.1) : Set (RPoint d × RPoint d))
      refine Set.mem_image_of_mem _ ?_
      show pq ∈ (↑(Gp pq.1) : Set (RPoint d × RPoint d))
      have hfin : pq ∈ Gp pq.1 := Finset.mem_filter.mpr ⟨hpq, rfl⟩
      exact Finset.mem_coe.mpr hfin
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨p, hz2⟩
      rcases Set.mem_iUnion.mp hz2 with ⟨_, hz3⟩
      rcases hz3 with ⟨pq, hpq, rfl⟩
      have hpqΓ : pq ∈ (↑Γ : Set (RPoint d × RPoint d)) := by
        have hmem : pq ∈ Gp p := by simpa using hpq
        exact hGpsub p hmem
      exact ⟨pq, hpqΓ, rfl⟩
  have hrank_eq : commonLabelRank i₀ Γ L =
      restrictionRank (⋃ p ∈ P, Tp p) L := by
    unfold commonLabelRank
    rw [hunion]
  rw [hrank_eq]
  have hbi := DistinctDistances.Reduction.restrictionRank_biUnion_le P Tp L
  have hrow : ∀ p ∈ P, (restrictionRank (Tp p) L : ℝ) ≤ E * (L + 1 : ℝ) := by
    intro p hp
    have hfirst : ∀ pq ∈ Gp p, pq.1 = p := by
      intro pq hpq
      exact (Finset.mem_filter.mp hpq).2
    have hchartp : ∀ pq ∈ Gp p,
        (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 := by
      intro pq hpq
      exact hchart pq (hGpsub p hpq)
    have hle := commonLabelRank_row_le i₀ p (Gp p) hfirst hchartp L
    have hQ : ∀ q ∈ (Gp p).image Prod.snd, TrackD.DirIn (C p) p q := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨pq, hpqΓp, rfl⟩
      have hpqΓ : pq ∈ Γ := hGpsub p hpqΓp
      have hp1 : pq.1 = p := hfirst pq hpqΓp
      have hdir := hcovered pq hpqΓ
      rw [hp1] at hdir
      simpa using hdir
    have hrow := covered_row_direction_rank_upper (C p) (hC p hp) p
      ((Gp p).image Prod.snd) hQ L
    have hdeg := hdegree p hp
    have hL : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
    calc (restrictionRank (Tp p) L : ℝ)
        ≤ (rowDirectionRank (TrackD.toC p) ((Gp p).image Prod.snd) L : ℝ) := by
          have hle' : restrictionRank ((fun pq : RPoint d × RPoint d =>
              TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) ''
              (↑(Gp p) : Set (RPoint d × RPoint d))) L ≤
              rowDirectionRank (TrackD.toC p) ((Gp p).image Prod.snd) L := hle
          have heq : Tp p = (fun pq : RPoint d × RPoint d =>
              TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) ''
              (↑(Gp p) : Set (RPoint d × RPoint d)) := rfl
          rw [heq]
          exact_mod_cast hle'
      _ ≤ (ProjectiveFamily.degree (C p) : ℝ) * (L + 1 : ℝ) := hrow
      _ ≤ E * (L + 1 : ℝ) := mul_le_mul_of_nonneg_right hdeg hL
  calc (restrictionRank (⋃ p ∈ P, Tp p) L : ℝ)
      ≤ (∑ p ∈ P, restrictionRank (Tp p) L : ℕ) := by
        exact_mod_cast hbi
    _ = ∑ p ∈ P, (restrictionRank (Tp p) L : ℝ) := by
        rw [Nat.cast_sum]
    _ ≤ ∑ _p ∈ P, (E * (L + 1 : ℝ)) := Finset.sum_le_sum hrow
    _ = (P.card : ℝ) * E * (L + 1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRankInduction
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def CommonRankAt {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    (M : CommonPoolProfile T) (τ θ : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
    ∀ (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)),
      Γ ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) →
      (∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) →
      ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) *
        (TrackD.poolPts (T.targets i)).card ≤ Γ.card →
      commonRankTarget M i τ * Real.exp (-θ * M.s i) ≤
        commonLabelRank i₀ Γ ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊
theorem common_label_rank_of_steps {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (hinit : ∀ τ : ℝ, τ < M.b ⟨0, by have := regime.dimension_ge_three; omega⟩ →
      ∀ θ : ℝ, 0 < θ → CommonRankAt M τ θ)
    (hstep : ∀ (j : ℕ) (hj : j + 1 < d),
      (∀ τ' : ℝ, τ' < M.b ⟨j, by omega⟩ → (∀ a : Fin d, M.b a ≠ τ') →
        ∀ θ : ℝ, 0 < θ → CommonRankAt M τ' θ) →
      ∀ τ : ℝ, M.b ⟨j, by omega⟩ < τ → τ < M.b ⟨j + 1, hj⟩ →
        ∀ θ : ℝ, 0 < θ → CommonRankAt M τ θ)
    (τ : ℝ) (hτ : τ < commonLastTime M)
    (hcut : ∀ a : Fin d, M.b a ≠ τ) :
    ∀ θ : ℝ, 0 < θ → CommonRankAt M τ θ := by
  have hd := regime.dimension_ge_three
  have key : ∀ j : ℕ, j < d → ∀ τ : ℝ, (∀ a : Fin d, M.b a ≠ τ) →
      (∀ a : Fin d, j ≤ a.val → τ < M.b a) → ∀ θ : ℝ, 0 < θ → CommonRankAt M τ θ := by
    intro j
    induction j with
    | zero =>
      intro _ τ _ hbelow
      exact hinit τ (hbelow _ (Nat.zero_le _))
    | succ j ih =>
      intro hj τ hcut hbelow
      rcases lt_or_gt_of_ne (hcut ⟨j, by omega⟩).symm with hlt | hgt
      · apply ih (by omega) τ hcut
        intro a ha
        rcases Nat.lt_or_ge j a.val with hja | hja
        · exact hbelow a hja
        · have hEq : a = ⟨j, by omega⟩ := Fin.ext (by show a.val = j; omega)
          rw [hEq]
          exact hlt
      · apply hstep j hj ?_ τ hgt (hbelow ⟨j + 1, hj⟩ le_rfl)
        intro τ' hτ' hcut'
        apply ih (by omega) τ' hcut'
        intro a ha
        exact lt_of_lt_of_le hτ' (M.sorted (show (⟨j, by omega⟩ : Fin d) ≤ a from ha))
  apply key (d - 1) (by omega) τ hcut
  intro a ha
  have hEq : a = ⟨d - 1, by omega⟩ := Fin.ext (by show a.val = d - 1; have := a.isLt; omega)
  rw [hEq]
  exact hτ
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRankVariantData
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def commonEqualDimLower {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    (M : CommonPoolProfile T) (i j : ℕ) : ℝ :=
  if j = 0 then
    TrackD.cutScale (regime.B i) (M.s i) M.b ⟨0, by have := regime.dimension_ge_three; omega⟩
  else (TrackD.eScale (regime.B i) (M.s i) M.b (j + 1)) ^ 2
def CommonRankVariant {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    (M : CommonPoolProfile T) (j : ℕ) (τ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ → ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
    ∀ (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)),
      Γ ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) →
      (∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) →
      ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) *
        (TrackD.poolPts (T.targets i)).card ≤ Γ.card →
      ∃ h : ℕ, 2 * (d - (j + 1)) ≤ h ∧ h ≤ 2 * d ∧
        ∃ Γ' : Finset (RPoint d × RPoint d), Γ' ⊆ Γ ∧
          (ρ / (2 * (2 * d + 1 : ℝ))) * ((TrackD.poolPts (T.sources i)).card : ℝ) *
            (TrackD.poolPts (T.targets i)).card ≤ Γ'.card ∧
          ((h = 2 * (d - (j + 1)) ∧
            c * commonEqualDimLower M i j * Real.exp (-θ * M.s i) *
              (⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ : ℝ) ^ h ≤
              commonLabelRank i₀ Γ ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊) ∨
          (2 * (d - (j + 1)) < h ∧ ∀ E : ℕ,
            c * (commonLabelRank i₀ Γ' E : ℝ) *
              (⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ : ℝ) ^ h ≤
              (commonLabelRank i₀ Γ ⌊TrackD.testDeg (regime.B i) (M.s i) τ⌋₊ : ℝ) *
                ((E + h).choose h : ℝ)))
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonLabelEnvelope
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ}
def commonLabelPoints (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)) :
    Set (Point (d + d)) :=
  (fun pq : RPoint d × RPoint d => fun k =>
    TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) (finSumFinEquiv.symm k)) ''
    (Γ : Set (RPoint d × RPoint d))
def commonLabelGroup (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)) (L h : ℕ) :
    AffineFamily.Family (d + d) :=
  (Bridges.envelopeComponents (commonLabelPoints i₀ Γ) L).filter (fun V => V.dimension = h)
private theorem commonLabelRank_eq_hilbertOfSet (d : ℕ) (i₀ : Fin d)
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
private theorem commonLabelGroup_subvariety (d : ℕ) (i₀ : Fin d)
    (Γ : Finset (RPoint d × RPoint d)) (L h : ℕ) :
    (AffineFamily.locus (commonLabelGroup i₀ Γ L h)).Subvariety
      (envelope (commonLabelPoints i₀ Γ) L) := by
  rw [AffineVariety.subvariety_iff_points_subset, AffineFamily.points_locus]
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨V, hVmem, hxV⟩ := hx
  have hVF : V ∈ Bridges.envelopeComponents (commonLabelPoints i₀ Γ) L :=
    Finset.mem_filter.mp hVmem |>.1
  obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hVF
  have hsub : W.variety.points ⊆ (envelope (commonLabelPoints i₀ Γ) L).points := by
    intro y hy
    have hmem : y ∈ (envelope (commonLabelPoints i₀ Γ) L).points := by
      rw [AffineVariety.points_components]
      exact Set.mem_iUnion.mpr ⟨W, hy⟩
    exact hmem
  exact hsub hxV
private theorem closure_subvariety_of_subset {n : ℕ} (T : Set (Point n))
    (W : AffineVariety n) (h : T ⊆ W.points) :
    (AffineVariety.closure T).Subvariety W := by
  show W.ideal ≤ (AffineVariety.closure T).ideal
  have h1 : W.ideal = MvPolynomial.vanishingIdeal ℂ W.points := by
    rw [AffineVariety.vanishingIdeal_points]
  have h2 : (AffineVariety.closure T).ideal = MvPolynomial.vanishingIdeal ℂ T := rfl
  rw [h1, h2]
  exact MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) h
theorem common_label_group_rank (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)) (L : ℕ),
      1 ≤ L → ∀ h : ℕ,
        c * ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) * (L : ℝ) ^ h ≤
          commonLabelRank i₀ Γ L ∧
        ∀ Γ'' : Finset (RPoint d × RPoint d),
          commonLabelPoints i₀ Γ'' ⊆
            (AffineFamily.locus (commonLabelGroup i₀ Γ L h)).points →
          ∀ E : ℕ, (commonLabelRank i₀ Γ'' E : ℝ) ≤
            ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) *
              ((E + h).choose h : ℝ) := by
  classical
  obtain ⟨c0, hc0, hlow⟩ := TrackA.poly_hilbert_at_L (d + d)
  have hc0R : (0 : ℝ) < ((c0 : ℚ) : ℝ) := by exact_mod_cast hc0
  refine ⟨((c0 : ℚ) : ℝ), hc0R, ?_⟩
  intro i₀ Γ L hL h
  set T0 := commonLabelPoints i₀ Γ with hT0def
  set G := commonLabelGroup i₀ Γ L h with hGdef
  set E0 := envelope T0 L with hE0def
  have hGsub : G ⊆ Bridges.envelopeComponents T0 L := by
    rw [hGdef, hT0def]
    unfold commonLabelGroup
    exact Finset.filter_subset _ _
  have hGirr : ∀ V ∈ G, V.IsIrreducible := by
    intro V hV
    have hVF : V ∈ Bridges.envelopeComponents T0 L := hGsub hV
    obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hVF
    exact W.irreducible
  have hGpure : AffineFamily.IsPure G h := by
    intro V hV
    obtain ⟨hVF, hdim⟩ := Finset.mem_filter.mp hV
    exact ⟨hGirr V hV, hdim⟩
  have hGdef : AffineFamily.ComponentsDefinedInDegree G L :=
    Bridges.envelope_components_defined T0 L G hGsub
  have hlowQ := hlow G h L hGpure hL hGdef
  have hlowR : ((c0 : ℚ) : ℝ) * ((AffineFamily.degree G : ℚ) : ℝ) * (L : ℝ) ^ h ≤
      ((AffineFamily.hilbert G L : ℕ) : ℝ) := by
    have hQ := hlowQ
    have hcast : (((AffineFamily.hilbert G L : ℕ) : ℚ) : ℝ) =
        ((AffineFamily.hilbert G L : ℕ) : ℝ) := by
      push_cast
      rfl
    have hdeg : (((AffineFamily.degree G : ℚ)) : ℝ) = ((AffineFamily.degree G : ℚ) : ℝ) := rfl
    have hmove : ((c0 * AffineFamily.degree G * (L : ℚ) ^ h : ℚ) : ℝ) ≤
        ((((AffineFamily.hilbert G L : ℕ) : ℚ) : ℝ)) := by
      exact_mod_cast hQ
    simpa [mul_assoc, Rat.cast_pow, Rat.cast_natCast] using hmove
  have hsubvar : (AffineFamily.locus G).Subvariety E0 :=
    commonLabelGroup_subvariety d i₀ Γ L h
  have hmonoNat : (AffineFamily.locus G).hilbert L ≤ E0.hilbert L :=
    AffineVariety.hilbert_mono _ _ hsubvar L
  have hmonoR : ((AffineFamily.hilbert G L : ℕ) : ℝ) ≤ ((E0.hilbert L : ℕ) : ℝ) := by
    have : AffineFamily.hilbert G L ≤ E0.hilbert L := by
      simpa [AffineFamily.hilbert] using hmonoNat
    exact_mod_cast this
  have henv : E0.hilbert L = hilbertOfSet T0 L := envelope_hilbert T0 L
  have hbridge : commonLabelRank i₀ Γ L = hilbertOfSet T0 L :=
    commonLabelRank_eq_hilbertOfSet d i₀ Γ L
  have hrankR : ((E0.hilbert L : ℕ) : ℝ) = ((commonLabelRank i₀ Γ L : ℕ) : ℝ) := by
    rw [henv, ← hbridge]
  have hG_eq : G = commonLabelGroup i₀ Γ L h := rfl
  have hdeg_eq : ((AffineFamily.degree G : ℚ) : ℝ) =
      ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) := by rw [hG_eq]
  refine ⟨?_, ?_⟩
  · rw [hdeg_eq]
    calc ((c0 : ℚ) : ℝ) * ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) * (L : ℝ) ^ h
        = ((c0 : ℚ) : ℝ) * ((AffineFamily.degree G : ℚ) : ℝ) * (L : ℝ) ^ h := by rw [← hdeg_eq]
      _ ≤ ((AffineFamily.hilbert G L : ℕ) : ℝ) := hlowR
      _ ≤ ((E0.hilbert L : ℕ) : ℝ) := hmonoR
      _ = ((commonLabelRank i₀ Γ L : ℕ) : ℝ) := hrankR
      _ = (commonLabelRank i₀ Γ L : ℝ) := by rfl
  · intro Γ'' hsub E
    set T'' := commonLabelPoints i₀ Γ'' with hTdef
    have hbridge'' : commonLabelRank i₀ Γ'' E = hilbertOfSet T'' E :=
      commonLabelRank_eq_hilbertOfSet d i₀ Γ'' E
    have hclosure : (AffineVariety.closure T'').Subvariety (AffineFamily.locus G) :=
      closure_subvariety_of_subset T'' _ hsub
    have hmonoNat2 : (AffineVariety.closure T'').hilbert E ≤ (AffineFamily.locus G).hilbert E :=
      AffineVariety.hilbert_mono _ _ hclosure E
    have hmonoR2 : ((hilbertOfSet T'' E : ℕ) : ℝ) ≤ ((AffineFamily.hilbert G E : ℕ) : ℝ) := by
      have : hilbertOfSet T'' E ≤ AffineFamily.hilbert G E := by
        simpa [hilbertOfSet, AffineFamily.hilbert] using hmonoNat2
      exact_mod_cast this
    have hupperQ := TrackA.poly_hilbert_upper (n := d + d) G h hGpure E
    have hupperR : ((AffineFamily.hilbert G E : ℕ) : ℝ) ≤
        ((AffineFamily.degree G : ℚ) : ℝ) * (((E + h).choose h : ℕ) : ℝ) := by
      have hmove : ((((AffineFamily.hilbert G E : ℕ) : ℚ)) : ℝ) ≤
          ((AffineFamily.degree G * (((E + h).choose h : ℕ) : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hupperQ
      simpa [Rat.cast_natCast] using hmove
    calc (commonLabelRank i₀ Γ'' E : ℝ)
        = ((hilbertOfSet T'' E : ℕ) : ℝ) := by rw [hbridge'']
      _ ≤ ((AffineFamily.hilbert G E : ℕ) : ℝ) := hmonoR2
      _ ≤ ((AffineFamily.degree G : ℚ) : ℝ) * (((E + h).choose h : ℕ) : ℝ) := hupperR
      _ = ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) *
          ((E + h).choose h : ℝ) := by rw [hG_eq]
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonPhysicalData
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def retainedCommonPool (pl allpl : Finset (TrackD.Piece d)) (j : ℕ)
    (E : Finset (Poly d)) (g : Poly d) (α : RPoint d → AffineVariety d) :
    Finset (RPoint d) :=
  (TrackD.poolPts pl).filter (fun q =>
    TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧ keepRealCarrier (α q))
structure CommonPhysicalTests {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (j : ℕ) (τ : ℝ) (i : ℕ) (θ : ℝ) where
  equations : Finset (Poly d)
  minor : Poly d
  equations_degree : ∀ f ∈ equations,
    (f.totalDegree : ℝ) ≤ TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ
  minor_degree : (minor.totalDegree : ℝ) ≤
    TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ
  carrier_equations : ∀ Z, TrackD.PoolCarrier (T.sources i ∪ T.targets i) j Z →
    ∀ f ∈ equations, f ∈ Z.ideal
  minor_rank : ∀ y : Point d, MvPolynomial.eval y minor ≠ 0 →
    Module.finrank ℂ (TrackD.jacKer equations y) + j ≤ d
  regularity_loss : ∀ X ∈ T.sources i ∪ T.targets i,
    ((X.pts.filter (fun q => ¬ TrackD.JacRegularAt (T.sources i ∪ T.targets i)
      j equations minor (TrackD.toC q))).card : ℝ) ≤ (θ / 2) * X.pts.card
  nonreal_loss : ∀ X ∈ T.sources i ∪ T.targets i,
    ((X.pts.filter (fun q => ∃ Z ∈ X.path.localCarriers j (TrackD.toC q),
      TrackD.IsFlat Z ∧ ¬ TrackD.IsRealFlat Z)).card : ℝ) ≤ (θ / 2) * X.pts.card
structure CommonPhysicalSequence {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T) (j : ℕ) (τ : ℝ) where
  equations : ℕ → Finset (Poly d)
  minor : ℕ → Poly d
  owner : ℕ → RPoint d → AffineVariety d
  supported : ∀ i, TrackD.CarrierAssignment (T.sources i ∪ T.targets i) j (owner i)
  terminal : j = d - 1 → ∀ i q, q ∈ TrackD.poolPts (T.sources i ∪ T.targets i) →
    ∀ Y, T.terminal i q = some Y → owner i q = Y
  tests : ∀ᶠ i in atTop,
    (∀ f ∈ equations i, (f.totalDegree : ℝ) ≤
      TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ) ∧
    (minor i).totalDegree ≤ ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ⌋₊ ∧
    (∀ Z, TrackD.PoolCarrier (T.sources i ∪ T.targets i) j Z →
      ∀ f ∈ equations i, f ∈ Z.ideal) ∧
    (∀ y : Point d, MvPolynomial.eval y (minor i) ≠ 0 →
      Module.finrank ℂ (TrackD.jacKer (equations i) y) + j ≤ d)
  source_omissions : Framework.LittleO
    (fun i => (((TrackD.poolPts (T.sources i)) \ retainedCommonPool (T.sources i)
      (T.sources i ∪ T.targets i) j (equations i) (minor i) (owner i)).card : ℝ))
    (fun i => ((TrackD.poolPts (T.sources i)).card : ℝ))
  target_omissions : Framework.LittleO
    (fun i => (((TrackD.poolPts (T.targets i)) \ retainedCommonPool (T.targets i)
      (T.sources i ∪ T.targets i) j (equations i) (minor i) (owner i)).card : ℝ))
    (fun i => ((TrackD.poolPts (T.targets i)).card : ℝ))
namespace CommonPhysicalSequence
variable {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
def sources (W : CommonPhysicalSequence T M j τ) (i : ℕ) : Finset (RPoint d) :=
  retainedCommonPool (T.sources i) (T.sources i ∪ T.targets i) j
    (W.equations i) (W.minor i) (W.owner i)
def targets (W : CommonPhysicalSequence T M j τ) (i : ℕ) : Finset (RPoint d) :=
  retainedCommonPool (T.targets i) (T.sources i ∪ T.targets i) j
    (W.equations i) (W.minor i) (W.owner i)
end CommonPhysicalSequence
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonPhysicalInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem selected_common_union_good {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (θ η ρ : ℝ) (hθ : 0 < θ) (hη : 0 < η) (hρ : 0 < ρ) :
    ∀ᶠ i in atTop, TrackD.PoolGood (regime.P i) θ η 1 ρ
      (T.sources i ∪ T.targets i) (M.s i) M.b := by
  have hpieces := selected_piece_good_eventually T θ hθ η hη 1 le_rfl
  have hlim := M.limit ρ hρ
  have htol := selection_tolerance_tendsto_zero T.precision T.precision_grows
  have htol_le : ∀ᶠ i in atTop, selectionTolerance (T.precision i) ≤ θ :=
    (htol.eventually (Iio_mem_nhds hθ)).mono fun _ hi => hi.le
  filter_upwards [hpieces, hlim, htol_le] with i hpieces_i hlim_i htol_i
  have hQ := (T.certificate i).good
  have hsub : T.sources i ∪ T.targets i ⊆ (T.partition i).pieces :=
    Finset.union_subset (T.certificate i).sources_subset (T.certificate i).targets_subset
  have hwidth : ∀ X ∈ T.sources i ∪ T.targets i, X.width = M.s i :=
    fun X hX => M.width i X hX
  have hclose : ∀ X ∈ T.sources i ∪ T.targets i, ∀ a,
      |X.path.time a - M.b a| ≤ ρ :=
    fun X hX a => hlim_i X hX a
  have hN : 0 < TrackD.cfgN (regime.P i) := by
    have h2 : 2 ≤ (regime.P i).card := regime.card_ge_two i
    unfold TrackD.cfgN
    have hpos : 0 < ((regime.P i).card : ℝ) := by
      have : 0 < (regime.P i).card := by omega
      exact_mod_cast this
    linarith
  have hpool_small := pool_good_of_partition (regime.P i) (T.partition i)
    (F.delta i) (selectionTolerance (T.precision i)) (selectionTolerance (T.precision i))
    (selectionScale (T.precision i)) (selectionScale (T.precision i)) ρ (M.s i) M.b
    hN hQ _ hsub hwidth hclose
  have hcount : (((T.sources i ∪ T.targets i).card : ℕ) : ℝ) ≤
      Real.exp (θ * M.s i) := by
    calc (((T.sources i ∪ T.targets i).card : ℕ) : ℝ)
        ≤ Real.exp (selectionTolerance (T.precision i) * M.s i) :=
          hpool_small.count
      _ ≤ Real.exp (θ * M.s i) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right htol_i (M.width_pos i).le)
  exact ⟨hpieces_i, hwidth, hlim_i, hcount, hpool_small.disjoint⟩
theorem common_physical_test_degree_one {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (τ : ℝ) (hτ : -1 < τ) :
    ∀ᶠ i in atTop, 1 ≤ TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ := by
  have hB_eq : ∀ i, TrackD.cfgB (regime.P i) = regime.B i := fun i => by
    simp [TrackD.cfgB, Regime.B, Regime.N]
  have h1τ : 0 < 1 + τ := by linarith
  apply Filter.Eventually.of_forall
  intro i
  rw [hB_eq i]
  have hBpos : 0 < regime.B i := regime.B_pos i
  have hs_pos : 0 < M.s i := M.width_pos i
  have hs_le : M.s i ≤ Real.log (regime.B i) := common_pool_width_le_logB M i
  have hge : (1 + τ) * M.s i ≤ Real.log (regime.B i) + τ * M.s i := by
    linarith [hs_le]
  have hpos : 0 < (1 + τ) * M.s i := mul_pos h1τ hs_pos
  have hnonneg : 0 ≤ Real.log (regime.B i) + τ * M.s i :=
    le_trans hpos.le hge
  have hBexp : regime.B i = Real.exp (Real.log (regime.B i)) :=
    (Real.exp_log hBpos).symm
  have htest : TrackD.testDeg (regime.B i) (M.s i) τ =
      Real.exp (Real.log (regime.B i) + τ * M.s i) := by
    unfold TrackD.testDeg
    conv_lhs => rw [hBexp]
    rw [← Real.exp_add]
  rw [htest]
  exact Real.one_le_exp hnonneg
theorem exists_selected_common_owner {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (j : ℕ) (hj : j < d) :
    ∃ α : ℕ → RPoint d → AffineVariety d,
      (∀ i, TrackD.CarrierAssignment (T.sources i ∪ T.targets i) j (α i)) ∧
      (j = d - 1 → ∀ i q, q ∈ TrackD.poolPts (T.sources i ∪ T.targets i) →
        ∀ Y, T.terminal i q = some Y → α i q = Y) := by
  classical
  have hpiece_exists : ∀ (i : ℕ) (X : TrackD.Piece d),
      X ∈ (T.sources i ∪ T.targets i) → ∀ q ∈ X.pts,
      ∃ Z : AffineVariety d, X.path.IsCarrier j Z ∧ TrackD.toC q ∈ Z := by
    intro i X hX q hq
    have hmem_pieces : X ∈ (T.partition i).pieces := by
      rcases Finset.mem_union.mp hX with h | h
      · exact (T.certificate i).sources_subset h
      · exact (T.certificate i).targets_subset h
    have hgood := ((T.certificate i).good.pieces_good X hmem_pieces).1
    have hsys : X.path.system j ≤ pointIdeal (TrackD.toC q) := by
      apply Ideal.span_le.mpr
      rintro f ⟨k, hk, rfl⟩
      change X.path.cut k ∈ MvPolynomial.vanishingIdeal ℂ {TrackD.toC q}
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      have hzx : z = TrackD.toC q := Set.mem_singleton_iff.mp hz
      subst hzx
      exact hgood.vanish q hq k
    haveI : (pointIdeal (TrackD.toC q)).IsPrime :=
      (pointIdeal_isMaximal (TrackD.toC q)).isPrime
    obtain ⟨I, hI, hIle⟩ := Ideal.exists_minimalPrimes_le hsys
    refine ⟨⟨I, hI.isPrime.isRadical⟩, hI, ?_⟩
    change TrackD.toC q ∈ MvPolynomial.zeroLocus ℂ I
    intro f hf
    have hfp : f ∈ pointIdeal (TrackD.toC q) := hIle hf
    have hvan : f ∈ MvPolynomial.vanishingIdeal ℂ {TrackD.toC q} := by
      simpa [pointIdeal] using hfp
    exact MvPolynomial.mem_vanishingIdeal_iff.mp hvan _ (by simp)
  have hdisjoint_union : ∀ i,
      ((T.sources i ∪ T.targets i : Finset (TrackD.Piece d)) : Set (TrackD.Piece d)).PairwiseDisjoint
        TrackD.Piece.pts := by
    intro i
    have hQdis := (T.certificate i).good.pieces_disjoint
    have hsub : T.sources i ∪ T.targets i ⊆ (T.partition i).pieces :=
      Finset.union_subset (T.certificate i).sources_subset
        (T.certificate i).targets_subset
    exact hQdis.subset (Finset.coe_subset.mpr hsub)
  have hpool_exists : ∀ (i : ℕ) (q : RPoint d),
      q ∈ TrackD.poolPts (T.sources i ∪ T.targets i) →
      ∃ Z : AffineVariety d, ∃ X ∈ (T.sources i ∪ T.targets i),
        q ∈ X.pts ∧ X.path.IsCarrier j Z ∧ TrackD.toC q ∈ Z := by
    intro i q hq
    simp only [TrackD.poolPts, Finset.mem_biUnion] at hq
    obtain ⟨X, hX, hqX⟩ := hq
    obtain ⟨Z, hcarrier, hpoint⟩ := hpiece_exists i X hX q hqX
    exact ⟨Z, X, hX, hqX, hcarrier, hpoint⟩
  let fallback : ℕ → RPoint d → AffineVariety d := fun i q =>
    dite (q ∈ TrackD.poolPts (T.sources i ∪ T.targets i))
      (fun h => Classical.choose (hpool_exists i q h))
      (fun _ => AffineVariety.whole)
  have hfallback_spec : ∀ (i : ℕ) (q : RPoint d)
      (h : q ∈ TrackD.poolPts (T.sources i ∪ T.targets i)),
      ∃ X ∈ (T.sources i ∪ T.targets i),
        q ∈ X.pts ∧ X.path.IsCarrier j (fallback i q) ∧
          TrackD.toC q ∈ (fallback i q) := by
    intro i q h
    have hfb : fallback i q = Classical.choose (hpool_exists i q h) := by
      simp only [fallback, dif_pos h]
    rw [hfb]
    exact Classical.choose_spec (hpool_exists i q h)
  have hfallback : ∀ i,
      TrackD.CarrierAssignment (T.sources i ∪ T.targets i) j (fallback i) := by
    intro i X hX q hqX
    obtain ⟨X', hX', hqX', hcarrier', hpoint'⟩ := hfallback_spec i q (by
      simp only [TrackD.poolPts, Finset.mem_biUnion]
      exact ⟨X, hX, hqX⟩)
    have hXX : X' = X := by
      by_contra hne
      have hdis := hdisjoint_union i (Finset.mem_coe.mpr hX')
        (Finset.mem_coe.mpr hX) hne
      exact (Finset.disjoint_left.mp hdis) hqX' hqX
    subst hXX
    exact ⟨hcarrier', hpoint'⟩
  let α : ℕ → RPoint d → AffineVariety d := fun i q =>
    dite (j = d - 1) (fun _ => (T.terminal i q).getD (fallback i q))
      (fun _ => fallback i q)
  have hα_eq_fallback : ∀ i q, j ≠ d - 1 → α i q = fallback i q := by
    intro i q hne
    simp only [α, dif_neg hne]
  have hα_eq_terminal : ∀ i q (h : j = d - 1),
      α i q = (T.terminal i q).getD (fallback i q) := by
    intro i q h
    simp only [α, dif_pos h]
  refine ⟨α, ?_, ?_⟩
  · intro i X hX q hqX
    by_cases hj_eq : j = d - 1
    · have hαeq := hα_eq_terminal i q hj_eq
      rw [hαeq]
      rcases hτ : T.terminal i q with _ | Y
      · simp only [Option.getD_none]
        exact (hfallback i X hX q hqX)
      · simp only [Option.getD_some]
        have hmem_pieces : X ∈ (T.partition i).pieces := by
          rcases Finset.mem_union.mp hX with h | h
          · exact (T.certificate i).sources_subset h
          · exact (T.certificate i).targets_subset h
        have hterm := (T.certificate i).terminal.carrier X hmem_pieces q hqX Y hτ
        have hterm' : X.path.IsCarrier j Y ∧ TrackD.toC q ∈ Y := by
          rw [hj_eq]
          exact hterm
        exact hterm'
    · rw [hα_eq_fallback i q hj_eq]
      exact (hfallback i X hX q hqX)
  · intro hj_eq i q hqpool Y hY
    rw [hα_eq_terminal i q hj_eq, hY, Option.getD_some]
theorem common_physical_omissions_card (pl allpl : Finset (TrackD.Piece d))
    (hsub : pl ⊆ allpl)
    (hdis : (pl : Set (TrackD.Piece d)).PairwiseDisjoint TrackD.Piece.pts)
    (j : ℕ) (E : Finset (Poly d)) (g : Poly d)
    (α : RPoint d → AffineVariety d) (hα : TrackD.CarrierAssignment allpl j α)
    (θ : ℝ)
    (hregular : ∀ X ∈ pl, ((X.pts.filter (fun q =>
      ¬ TrackD.JacRegularAt allpl j E g (TrackD.toC q))).card : ℝ) ≤
        (θ / 2) * X.pts.card)
    (hnonreal : ∀ X ∈ pl, ((X.pts.filter (fun q =>
      ∃ Z ∈ X.path.localCarriers j (TrackD.toC q),
        TrackD.IsFlat Z ∧ ¬ TrackD.IsRealFlat Z)).card : ℝ) ≤
          (θ / 2) * X.pts.card) :
    (((TrackD.poolPts pl) \ retainedCommonPool pl allpl j E g α).card : ℝ) ≤
      θ * (TrackD.poolPts pl).card := by
  classical
  have hsdiff : (TrackD.poolPts pl \ retainedCommonPool pl allpl j E g α) =
      (TrackD.poolPts pl).filter (fun q =>
        ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
          keepRealCarrier (α q))) := by
    ext q
    simp only [retainedCommonPool, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [hsdiff]
  have hsubX : ∀ X ∈ pl,
      (X.pts.filter (fun q =>
        ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
          keepRealCarrier (α q)))) ⊆
      ((X.pts.filter (fun q =>
        ¬ TrackD.JacRegularAt allpl j E g (TrackD.toC q))) ∪
       (X.pts.filter (fun q =>
        ∃ Z ∈ X.path.localCarriers j (TrackD.toC q),
          TrackD.IsFlat Z ∧ ¬ TrackD.IsRealFlat Z))) := by
    intro X hX q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqX, hneg⟩ := hq
    by_cases hJ : TrackD.JacRegularAt allpl j E g (TrackD.toC q)
    ·
      have hkeep_neg : ¬ keepRealCarrier (α q) := fun hkeep =>
        hneg ⟨hJ, hkeep⟩
      have hflat : TrackD.IsFlat (α q) := by
        by_contra hflat
        exact hkeep_neg (fun h => absurd h hflat)
      have hnonreal_flat : ¬ TrackD.IsRealFlat (α q) := by
        intro hreal
        exact hkeep_neg (fun _ => hreal)
      have hXall : X ∈ allpl := hsub hX
      obtain ⟨hcarrier, hpoint⟩ := hα X hXall q hqX
      have hmem : (α q) ∈ X.path.localCarriers j (TrackD.toC q) :=
        ⟨hcarrier, hpoint⟩
      rw [Finset.mem_union]
      exact Or.inr (Finset.mem_filter.mpr
        ⟨hqX, (α q), hmem, hflat, hnonreal_flat⟩)
    · rw [Finset.mem_union]
      exact Or.inl (Finset.mem_filter.mpr ⟨hqX, hJ⟩)
  have hcardX : ∀ X ∈ pl,
      (((X.pts.filter (fun q =>
        ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
          keepRealCarrier (α q)))).card : ℝ) ≤
      ((X.pts.filter (fun q =>
        ¬ TrackD.JacRegularAt allpl j E g (TrackD.toC q))).card : ℝ) +
      ((X.pts.filter (fun q =>
        ∃ Z ∈ X.path.localCarriers j (TrackD.toC q),
          TrackD.IsFlat Z ∧ ¬ TrackD.IsRealFlat Z)).card : ℝ)) := by
    intro X hX
    set R := X.pts.filter (fun q =>
      ¬ TrackD.JacRegularAt allpl j E g (TrackD.toC q)) with hRdef
    set N := X.pts.filter (fun q => ∃ Z ∈ X.path.localCarriers j (TrackD.toC q),
      TrackD.IsFlat Z ∧ ¬ TrackD.IsRealFlat Z) with hNdef
    set O := X.pts.filter (fun q =>
      ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
        keepRealCarrier (α q))) with hOdef
    have hle_nat : O.card ≤ (R ∪ N).card :=
      Finset.card_le_card (hsubX X hX)
    have hunion_nat : ((R ∪ N).card : ℝ) ≤ (R.card : ℝ) + (N.card : ℝ) := by
      have hnat : (R ∪ N).card ≤ R.card + N.card :=
        Finset.card_union_le R N
      have hcast : ((R ∪ N).card : ℝ) ≤ ((R.card + N.card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      rwa [Nat.cast_add] at hcast
    exact (Nat.cast_le.mpr hle_nat).trans hunion_nat
  have hglobal_sub : ((TrackD.poolPts pl).filter (fun q =>
        ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
          keepRealCarrier (α q)))) ⊆
      pl.biUnion (fun X => X.pts.filter (fun q =>
        ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
          keepRealCarrier (α q)))) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqS, hneg⟩ := hq
    simp only [TrackD.poolPts, Finset.mem_biUnion] at hqS
    obtain ⟨X, hX, hqX⟩ := hqS
    exact Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_filter.mpr ⟨hqX, hneg⟩⟩
  have hglobal_nat : (((TrackD.poolPts pl).filter (fun q =>
        ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
          keepRealCarrier (α q)))).card) ≤
      ∑ X ∈ pl, (X.pts.filter (fun q =>
        ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
          keepRealCarrier (α q)))).card :=
    (Finset.card_le_card hglobal_sub).trans Finset.card_biUnion_le
  have hglobal : ((((TrackD.poolPts pl).filter (fun q =>
        ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
          keepRealCarrier (α q)))).card : ℝ) ≤
      ∑ X ∈ pl, ((X.pts.filter (fun q =>
        ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
          keepRealCarrier (α q)))).card : ℝ)) := by
    have h : ((((TrackD.poolPts pl).filter (fun q =>
        ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
          keepRealCarrier (α q)))).card : ℝ) ≤
        (((∑ X ∈ pl, (X.pts.filter (fun q =>
          ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
            keepRealCarrier (α q)))).card : ℕ)) : ℝ)) :=
      Nat.cast_le.mpr hglobal_nat
    rwa [Nat.cast_sum] at h
  have hsum_split : (∑ X ∈ pl, ((X.pts.filter (fun q =>
        ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
          keepRealCarrier (α q)))).card : ℝ)) ≤
      (∑ X ∈ pl, ((X.pts.filter (fun q =>
        ¬ TrackD.JacRegularAt allpl j E g (TrackD.toC q))).card : ℝ)) +
      (∑ X ∈ pl, ((X.pts.filter (fun q =>
        ∃ Z ∈ X.path.localCarriers j (TrackD.toC q),
          TrackD.IsFlat Z ∧ ¬ TrackD.IsRealFlat Z)).card : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun X hX => hcardX X hX)
  have hsum_reg : (∑ X ∈ pl, ((X.pts.filter (fun q =>
      ¬ TrackD.JacRegularAt allpl j E g (TrackD.toC q))).card : ℝ)) ≤
      (θ / 2) * ∑ X ∈ pl, (X.pts.card : ℝ) := by
    calc ∑ X ∈ pl, ((X.pts.filter (fun q =>
          ¬ TrackD.JacRegularAt allpl j E g (TrackD.toC q))).card : ℝ)
        ≤ ∑ X ∈ pl, (θ / 2) * (X.pts.card : ℝ) :=
          Finset.sum_le_sum (fun X hX => hregular X hX)
      _ = (θ / 2) * ∑ X ∈ pl, (X.pts.card : ℝ) := by rw [Finset.mul_sum]
  have hsum_nonreal : (∑ X ∈ pl, ((X.pts.filter (fun q =>
      ∃ Z ∈ X.path.localCarriers j (TrackD.toC q),
        TrackD.IsFlat Z ∧ ¬ TrackD.IsRealFlat Z)).card : ℝ)) ≤
      (θ / 2) * ∑ X ∈ pl, (X.pts.card : ℝ) := by
    calc ∑ X ∈ pl, ((X.pts.filter (fun q =>
          ∃ Z ∈ X.path.localCarriers j (TrackD.toC q),
            TrackD.IsFlat Z ∧ ¬ TrackD.IsRealFlat Z)).card : ℝ)
        ≤ ∑ X ∈ pl, (θ / 2) * (X.pts.card : ℝ) :=
          Finset.sum_le_sum (fun X hX => hnonreal X hX)
      _ = (θ / 2) * ∑ X ∈ pl, (X.pts.card : ℝ) := by rw [Finset.mul_sum]
  have hpool_eq : ((TrackD.poolPts pl).card : ℝ) =
      ∑ X ∈ pl, (X.pts.card : ℝ) := by
    have hnat : (TrackD.poolPts pl).card = ∑ X ∈ pl, X.pts.card := by
      unfold TrackD.poolPts
      exact Finset.card_biUnion (fun X hX Y hY hne =>
        hdis (Finset.mem_coe.mpr hX) (Finset.mem_coe.mpr hY) hne)
    rw [hnat, Nat.cast_sum]
  set G : ℝ := ((((TrackD.poolPts pl).filter (fun q =>
    ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
      keepRealCarrier (α q)))).card : ℕ) : ℝ) with hGdef
  set O : ℝ := ∑ X ∈ pl, ((X.pts.filter (fun q =>
    ¬ (TrackD.JacRegularAt allpl j E g (TrackD.toC q) ∧
      keepRealCarrier (α q)))).card : ℝ) with hOdef
  set Rsum : ℝ := ∑ X ∈ pl, ((X.pts.filter (fun q =>
    ¬ TrackD.JacRegularAt allpl j E g (TrackD.toC q))).card : ℝ) with hRsumdef
  set Nsum : ℝ := ∑ X ∈ pl, ((X.pts.filter (fun q => ∃ Z ∈
    X.path.localCarriers j (TrackD.toC q),
      TrackD.IsFlat Z ∧ ¬ TrackD.IsRealFlat Z)).card : ℝ) with hNsumdef
  set S : ℝ := ∑ X ∈ pl, (X.pts.card : ℝ) with hSdef
  have h1 : G ≤ O := hglobal
  have h2 : O ≤ Rsum + Nsum := hsum_split
  have h3 : Rsum + Nsum ≤ (θ / 2) * S + ((θ / 2) * S) :=
    (add_le_add) hsum_reg hsum_nonreal
  have heq : (θ / 2) * S + ((θ / 2) * S) = θ * S := by ring
  have h13 : G ≤ θ * S := (h1.trans h2).trans ((h3).trans_eq heq)
  have hSf : S = ((TrackD.poolPts pl).card : ℝ) := hpool_eq.symm
  rw [hSf] at h13
  simpa [hGdef] using h13
theorem common_retained_owner_regular (pl allpl : Finset (TrackD.Piece d))
    (hsub : pl ⊆ allpl) (j : ℕ) (E : Finset (Poly d)) (g : Poly d)
    (α : RPoint d → AffineVariety d) (hα : TrackD.CarrierAssignment allpl j α)
    (q : RPoint d) (hq : q ∈ retainedCommonPool pl allpl j E g α) :
    TrackD.PoolCarrier allpl j (α q) ∧ TrackD.toC q ∈ α q ∧
    (∀ Z, TrackD.PoolCarrier allpl j Z ∧ TrackD.toC q ∈ Z → Z = α q) ∧
    (α q).IsSmoothAt (TrackD.toC q) ∧
    (α q).tangentSpace (TrackD.toC q) = TrackD.jacKer E (TrackD.toC q) ∧
    MvPolynomial.eval (TrackD.toC q) g ≠ 0 ∧ keepRealCarrier (α q) := by
  classical
  unfold retainedCommonPool at hq
  rw [Finset.mem_filter] at hq
  obtain ⟨hqpool, hJac, hkeep⟩ := hq
  obtain ⟨heval, Z, hZmem, hZuniq, hZsmooth, hZtangent⟩ := hJac
  have hqX : ∃ X ∈ pl, q ∈ X.pts := by
    simp only [TrackD.poolPts, Finset.mem_biUnion] at hqpool
    exact hqpool
  obtain ⟨X, hXpl, hqX⟩ := hqX
  have hXall : X ∈ allpl := hsub hXpl
  obtain ⟨hcarrier, hpoint⟩ := hα X hXall q hqX
  have hαPool : TrackD.PoolCarrier allpl j (α q) :=
    ⟨X, hXall, hcarrier, q, hqX, hpoint⟩
  have hZeq : Z = α q := (hZuniq (α q) ⟨hαPool, hpoint⟩).symm
  subst hZeq
  exact ⟨hαPool, hpoint, hZuniq, hZsmooth, hZtangent, heval, hkeep⟩
theorem common_physical_same_pool {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M j τ) (i : ℕ)
    (hpool : T.sources i = T.targets i) : W.sources i = W.targets i := by
  simp only [CommonPhysicalSequence.sources, CommonPhysicalSequence.targets, hpool]
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonPhysical
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem selected_common_physical_tests {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (j : ℕ) (hj : j < d) (τ ξ : ℝ) (hτ : -1 < τ) (hξ : 0 < ξ)
    (hplateau : TrackD.OnPlateau M.b j ξ τ) (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ i in atTop, Nonempty (CommonPhysicalTests T M j τ i θ) := by
  have hgood : ∀ θ' > 0, ∀ η > 0, ∀ ρ > 0, ∀ᶠ i in atTop,
      TrackD.PoolGood (regime.P i) θ' η 1 ρ
        (T.sources i ∪ T.targets i) (M.s i) M.b := by
    intro θ' hθ' η hη ρ hρ
    exact selected_common_union_good M θ' η ρ hθ' hη hρ
  have hJac := TrackD.regularity_jacobian_sequence d regime.dimension_ge_three
    regime.P (fun i => T.sources i ∪ T.targets i) M.s M.b hgood M.width_grows
    (θ / 2) ξ (by positivity) hξ
  obtain ⟨θ₁, hθ₁, η, hη, hηξ, s₁, hnonreal⟩ :=
    TrackD.prof_regularity_nonreal_with_margin d
      regime.dimension_ge_three (θ / 2) (by positivity) (ξ / 2) (by positivity)
  filter_upwards [hJac, hgood θ₁ hθ₁ η hη (ξ / 4) (by positivity),
    common_physical_test_degree_one M τ hτ, M.width_grows.eventually_ge_atTop s₁]
    with i hJ hpool hT hs
  obtain ⟨E, g, hE, hg, hcarrier, hrank, hloss⟩ := hJ j hj τ hplateau hT
  refine ⟨{
    equations := E
    minor := g
    equations_degree := hE
    minor_degree := hg
    carrier_equations := hcarrier
    minor_rank := hrank
    regularity_loss := hloss
    nonreal_loss := ?_ }⟩
  intro X hX
  have hw := hpool.width X hX
  have hbX : TrackD.OnPlateau X.path.time j (ξ / 2) τ := by
    intro a
    obtain ⟨hpre, hpost⟩ := hplateau a
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hpool.close X hX a)
    constructor
    · intro ha
      have h := hpre ha
      linarith
    · intro ha
      have h := hpost ha
      linarith
  exact hnonreal (regime.P i) X (hpool.pieces X hX)
    (by simpa only [hw] using hs) j hj
    ⟨τ, hbX, by simpa only [hw] using hT⟩
theorem selected_common_physical_retention {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (j : ℕ) (hj : j < d) (τ ξ : ℝ) (hτ : -1 < τ) (hξ : 0 < ξ)
    (hplateau : TrackD.OnPlateau M.b j ξ τ) :
    Nonempty (CommonPhysicalSequence T M j τ) := by
  obtain ⟨α, hα, hterminal⟩ := exists_selected_common_owner T j hj
  let Q : ℕ → ℕ → Prop := fun n i =>
    Nonempty (CommonPhysicalTests T M j τ i (selectionTolerance n))
  have hQ (n : ℕ) : ∀ᶠ i in atTop, Q n i :=
    selected_common_physical_tests T M j hj τ ξ hτ hξ hplateau
      (selectionTolerance n) (by unfold selectionTolerance; positivity)
  obtain ⟨a, _, hagrows, hdiag⟩ := Framework.exists_slow_diagonal Q hQ
  have hchosen : ∀ᶠ i in atTop,
      Nonempty (CommonPhysicalTests T M j τ i (selectionTolerance (a i))) :=
    hdiag.mono fun i hi => hi (a i) le_rfl
  let E : ℕ → Finset (Poly d) := fun i =>
    if hi : Nonempty (CommonPhysicalTests T M j τ i (selectionTolerance (a i)))
      then (Classical.choice hi).equations else ∅
  let g : ℕ → Poly d := fun i =>
    if hi : Nonempty (CommonPhysicalTests T M j τ i (selectionTolerance (a i)))
      then (Classical.choice hi).minor else 0
  have htests : ∀ᶠ i in atTop,
      (∀ f ∈ E i, (f.totalDegree : ℝ) ≤
        TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ) ∧
      (g i).totalDegree ≤ ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ⌋₊ ∧
      (∀ Z, TrackD.PoolCarrier (T.sources i ∪ T.targets i) j Z →
        ∀ f ∈ E i, f ∈ Z.ideal) ∧
      (∀ y : Point d, MvPolynomial.eval y (g i) ≠ 0 →
        Module.finrank ℂ (TrackD.jacKer (E i) y) + j ≤ d) := by
    filter_upwards [hchosen] with i hi
    let D := Classical.choice hi
    have hE : E i = D.equations := by simp only [E, dif_pos hi]; rfl
    have hg : g i = D.minor := by simp only [g, dif_pos hi]; rfl
    rw [hE, hg]
    have hT : 0 ≤ TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ :=
      (Nat.cast_nonneg D.minor.totalDegree).trans D.minor_degree
    exact ⟨D.equations_degree, (Nat.le_floor_iff hT).mpr D.minor_degree,
      D.carrier_equations, D.minor_rank⟩
  have htolerance := selection_tolerance_tendsto_zero a hagrows
  have hone (pl : ℕ → Finset (TrackD.Piece d))
      (hsub : ∀ i, pl i ⊆ T.sources i ∪ T.targets i)
      (hdis : ∀ i, (pl i : Set (TrackD.Piece d)).PairwiseDisjoint TrackD.Piece.pts) :
      Framework.LittleO
        (fun i => (((TrackD.poolPts (pl i)) \ retainedCommonPool (pl i)
          (T.sources i ∪ T.targets i) j (E i) (g i) (α i)).card : ℝ))
        (fun i => ((TrackD.poolPts (pl i)).card : ℝ)) := by
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [hchosen, htolerance.eventually (Iio_mem_nhds hc)] with i hi hci
    let D := Classical.choice hi
    have hE : E i = D.equations := by simp only [E, dif_pos hi]; rfl
    have hg : g i = D.minor := by simp only [g, dif_pos hi]; rfl
    have hb := common_physical_omissions_card (pl i) (T.sources i ∪ T.targets i)
      (hsub i) (hdis i) j (E i) (g i) (α i) (hα i) (selectionTolerance (a i))
      (by
        intro X hX
        rw [hE, hg]
        exact D.regularity_loss X (hsub i hX))
      (fun X hX => D.nonreal_loss X (hsub i hX))
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact hb.trans (mul_le_mul_of_nonneg_right hci.le (Nat.cast_nonneg _))
  refine ⟨{
    equations := E
    minor := g
    owner := α
    supported := hα
    terminal := hterminal
    tests := htests
    source_omissions := hone T.sources (fun i => Finset.subset_union_left)
      (fun i => (T.certificate i).good.pieces_disjoint.subset
        (Finset.coe_subset.mpr (T.certificate i).sources_subset))
    target_omissions := hone T.targets (fun i => Finset.subset_union_right)
      (fun i => (T.certificate i).good.pieces_disjoint.subset
        (Finset.coe_subset.mpr (T.certificate i).targets_subset)) }⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonImageData
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ}
def commonProductImage (i₀ : Fin d) (X Y : AffineVariety d) : AffineVariety (d + d) :=
  TrackD.rationalImage (TrackD.productVariety X Y)
    (TrackD.secantChartNumerator i₀) (TrackD.secantChartDenominator i₀)
def commonSourcePolynomial (f : Poly d) : Poly (d + d) :=
  MvPolynomial.rename (fun k => finSumFinEquiv (Sum.inl k)) f
def commonPairEquation (G : TrackD.PairPoly d) : Poly (d + d) :=
  MvPolynomial.rename finSumFinEquiv G
def commonImageGoodGraph (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d))
    (𝒢 : Set (TrackD.PairPoly d)) (α : RPoint d → AffineVariety d) :
    Finset (RPoint d × RPoint d) :=
  Γ.filter (fun pq => ∀ G ∈ 𝒢,
    commonPairEquation G ∈ (commonProductImage i₀ (α pq.1) (α pq.2)).ideal)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonImageInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem common_product_label_mem (i₀ : Fin d) (X Y : AffineVariety d)
    (x y : Point d) (hx : x ∈ X) (hy : y ∈ Y) (hi : (y - x) i₀ ≠ 0) :
    TrackD.productPoint x (TrackD.dirChart (LinearMap.proj i₀) (y - x)) ∈
      commonProductImage i₀ X Y := by
  have hmem : TrackD.productPoint x y ∈ TrackD.productVariety X Y :=
    AffineVariety.subset_closure _ ⟨x, hx, y, hy, rfl⟩
  have hden : MvPolynomial.eval (TrackD.productPoint x y)
      (TrackD.secantChartDenominator i₀) ≠ 0 := by
    rw [TrackD.eval_secantChartDenominator]
    exact hi
  have h := TrackD.rationalPoint_mem_image (TrackD.productVariety X Y)
    (TrackD.secantChartNumerator i₀) (TrackD.secantChartDenominator i₀)
    (TrackD.productPoint x y) hmem hden
  rw [TrackD.rational_secant_label i₀ x y hi] at h
  exact h
theorem eval_common_source_polynomial (f : Poly d) (x v : Point d) :
    MvPolynomial.eval (TrackD.productPoint x v) (commonSourcePolynomial f) =
      MvPolynomial.eval x f := by
  simpa only [commonSourcePolynomial] using TrackD.eval_product_left_rename f x v
theorem eval_common_pair_equation (i₀ : Fin d) (x y : Point d) (G : TrackD.PairPoly d) :
    MvPolynomial.eval (TrackD.productPoint x
      (TrackD.dirChart (LinearMap.proj i₀) (y - x))) (commonPairEquation G) =
        MvPolynomial.eval (TrackD.labelPt i₀ x y) G := by
  unfold commonPairEquation
  rw [MvPolynomial.eval_rename]
  have hfun : (TrackD.productPoint x
      (TrackD.dirChart (LinearMap.proj i₀) (y - x)) ∘ finSumFinEquiv) =
      TrackD.labelPt i₀ x y := by
    funext j
    cases j with
    | inl k =>
      simp only [Function.comp_apply, TrackD.productPoint, Function.comp_apply,
        Equiv.symm_apply_apply, TrackD.labelPt, TrackD.pairPt, Sum.elim_inl]
    | inr k =>
      simp only [Function.comp_apply, TrackD.productPoint, Function.comp_apply,
        Equiv.symm_apply_apply, TrackD.labelPt, TrackD.pairPt, Sum.elim_inr,
        TrackD.dirChart, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
theorem common_product_image_equation_iff (i₀ : Fin d) (X Y : AffineVariety d)
    (G : TrackD.PairPoly d) :
    commonPairEquation G ∈ (commonProductImage i₀ X Y).ideal ↔
      ∀ x ∈ X, ∀ y ∈ Y, (y - x) i₀ ≠ 0 →
        MvPolynomial.eval (TrackD.labelPt i₀ x y) G = 0 := by
  constructor
  · intro h x hx y hy hi
    have hvan := (TrackD.mem_ideal_iff_eval_zero _ _).mp h
    have hlabel := common_product_label_mem i₀ X Y x y hx hy hi
    have hz := hvan _ hlabel
    rwa [eval_common_pair_equation] at hz
  · intro h
    intro z hz
    obtain ⟨p, hp, hg, rfl⟩ := hz
    have hxy : TrackD.productLeft p ∈ X ∧ TrackD.productRight p ∈ Y := by
      have hpts : p ∈ (TrackD.productVariety X Y).points := hp
      rwa [TrackD.productVariety_points] at hpts
    have hp_eq : TrackD.productPoint (TrackD.productLeft p)
        (TrackD.productRight p) = p :=
      TrackD.productPoint_left_right p
    have hi : ((TrackD.productRight p) - (TrackD.productLeft p)) i₀ ≠ 0 := by
      have he : MvPolynomial.eval p (TrackD.secantChartDenominator i₀) ≠ 0 := hg
      rw [← hp_eq] at he
      simpa only [TrackD.eval_secantChartDenominator] using he
    have hG := h _ hxy.1 _ hxy.2 hi
    have hrat : TrackD.rationalPoint (TrackD.secantChartNumerator i₀)
          (TrackD.secantChartDenominator i₀) p =
        TrackD.productPoint (TrackD.productLeft p)
          (TrackD.dirChart (LinearMap.proj i₀)
            ((TrackD.productRight p) - (TrackD.productLeft p))) := by
      conv_lhs => rw [← hp_eq]
      exact TrackD.rational_secant_label i₀ _ _ hi
    change MvPolynomial.eval (TrackD.rationalPoint
      (TrackD.secantChartNumerator i₀) (TrackD.secantChartDenominator i₀)
      p) (commonPairEquation G) = 0
    rw [hrat, eval_common_pair_equation]
    exact hG
theorem common_product_chart_general (i₀ : Fin d) (X Y : AffineVariety d)
    (hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0) :
    TrackD.ForGeneralPair X Y (fun x y => (y - x) i₀ ≠ 0) := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hi₀⟩ := hchart
  refine ⟨MvPolynomial.rename finSumFinEquiv.symm
    (TrackD.secantChartDenominator i₀), ⟨x₀, hx₀, y₀, hy₀, ?_⟩, ?_⟩
  · have he : MvPolynomial.eval (TrackD.pairPt x₀ y₀)
        (MvPolynomial.rename finSumFinEquiv.symm
          (TrackD.secantChartDenominator i₀)) = (y₀ - x₀) i₀ := by
      rw [TrackD.eval_product_rename, TrackD.eval_secantChartDenominator]
    rw [he]
    exact hi₀
  · intro x hx y hy hn
    have he : MvPolynomial.eval (TrackD.pairPt x y)
        (MvPolynomial.rename finSumFinEquiv.symm
          (TrackD.secantChartDenominator i₀)) = (y - x) i₀ := by
      rw [TrackD.eval_product_rename, TrackD.eval_secantChartDenominator]
    rw [he] at hn
    exact hn
theorem common_image_domain_not_mem (i₀ : Fin d) (X Y : AffineVariety d)
    (hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0) :
    TrackD.secantChartDenominator i₀ ∉ (TrackD.productVariety X Y).ideal := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hi₀⟩ := hchart
  intro hcon
  have hmem : TrackD.productPoint x₀ y₀ ∈ TrackD.productVariety X Y :=
    AffineVariety.subset_closure _ ⟨x₀, hx₀, y₀, hy₀, rfl⟩
  have hz := (TrackD.mem_ideal_iff_eval_zero _ _).mp hcon _ hmem
  have he : MvPolynomial.eval (TrackD.productPoint x₀ y₀)
      (TrackD.secantChartDenominator i₀) = (y₀ - x₀) i₀ :=
    TrackD.eval_secantChartDenominator _ _ _
  rw [he] at hz
  exact hi₀ hz
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonLiftingData
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
def commonTailRename {n : ℕ} : Poly n →ₐ[ℂ] Poly (n + 1) :=
  { MvPolynomial.rename Fin.succ with commutes' := by intro c; simp }
def commonReciprocalEvaluation {n : ℕ} (K : Type*) [Field K] [Algebra ℂ K]
    (φ : Poly n →ₐ[ℂ] K) (g : Poly n) : Poly (n + 1) →ₐ[ℂ] K :=
  MvPolynomial.aeval (Fin.cons (φ g)⁻¹ (fun i => φ (MvPolynomial.X i)))
def commonReciprocalLabelMap {n m : ℕ} (f : Fin m → Poly n) :
    Poly m →ₐ[ℂ] Poly (n + 1) :=
  MvPolynomial.aeval (fun i => MvPolynomial.X 0 * commonTailRename (f i))
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonLiftingInputs
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_reciprocal_tail {n : ℕ} (K : Type*) [Field K] [Algebra ℂ K]
    (φ : Poly n →ₐ[ℂ] K) (g q : Poly n) :
    commonReciprocalEvaluation K φ g (commonTailRename q) = φ q := by
  have hcomp : (commonReciprocalEvaluation K φ g).comp commonTailRename = φ := by
    apply MvPolynomial.algHom_ext
    intro i
    show MvPolynomial.aeval (Fin.cons (φ g)⁻¹ (fun j => φ (MvPolynomial.X j)))
      (MvPolynomial.rename Fin.succ (MvPolynomial.X i)) = φ (MvPolynomial.X i)
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.cons_succ]
  exact AlgHom.congr_fun hcomp q
theorem common_reciprocal_composition {n m : ℕ} (K : Type*) [Field K] [Algebra ℂ K]
    (φ : Poly n →ₐ[ℂ] K) (f : Fin m → Poly n) (g : Poly n) :
    (commonReciprocalEvaluation K φ g).comp (commonReciprocalLabelMap f) =
      TrackD.rationalFieldPullback K φ f g := by
  apply MvPolynomial.algHom_ext
  intro i
  have hlabel : commonReciprocalLabelMap f (MvPolynomial.X i) =
      MvPolynomial.X 0 * commonTailRename (f i) := by
    show MvPolynomial.aeval
      (fun j : Fin m => MvPolynomial.X (0 : Fin (n + 1)) * commonTailRename (f j))
      (MvPolynomial.X i) = _
    simp only [MvPolynomial.aeval_X]
  have hX0 : commonReciprocalEvaluation K φ g (MvPolynomial.X (0 : Fin (n + 1))) =
      (φ g)⁻¹ := by
    show MvPolynomial.aeval (Fin.cons (φ g)⁻¹ (fun j => φ (MvPolynomial.X j)))
      (MvPolynomial.X (0 : Fin (n + 1))) = _
    simp only [MvPolynomial.aeval_X, Fin.cons_zero]
  have htail := common_reciprocal_tail K φ g (f i)
  have hLHS : ((commonReciprocalEvaluation K φ g).comp
      (commonReciprocalLabelMap f)) (MvPolynomial.X i) =
      (φ g)⁻¹ * φ (f i) := by
    rw [AlgHom.comp_apply, hlabel, map_mul, hX0, htail]
  have hRHS : TrackD.rationalFieldPullback K φ f g (MvPolynomial.X i) =
      (φ g)⁻¹ * φ (f i) := by
    show MvPolynomial.aeval (fun j : Fin m => φ (f j) / φ g)
      (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X, div_eq_mul_inv, mul_comm]
  rw [hLHS, hRHS]
theorem common_reciprocal_point_source {n : ℕ} (V : AffineVariety n)
    (K : Type*) [Field K] [Algebra ℂ K] (φ : Poly n →ₐ[ℂ] K)
    (hker : RingHom.ker φ = V.ideal) (g : Poly n) (q : Point (n + 1))
    (hq : ∀ a ∈ RingHom.ker (commonReciprocalEvaluation K φ g),
      MvPolynomial.aeval q a = 0) : Fin.tail q ∈ V := by
  show Fin.tail q ∈ MvPolynomial.zeroLocus ℂ V.ideal
  rw [MvPolynomial.mem_zeroLocus_iff]
  intro f hf
  have hfker : f ∈ RingHom.ker φ := by
    rw [hker]
    exact hf
  have htailker : commonTailRename f ∈
      RingHom.ker (commonReciprocalEvaluation K φ g) := by
    rw [RingHom.mem_ker, common_reciprocal_tail]
    exact RingHom.mem_ker.mp hfker
  have hq0 : MvPolynomial.aeval q (commonTailRename f) = 0 := hq _ htailker
  have heval : MvPolynomial.aeval q (commonTailRename f) =
      MvPolynomial.aeval (Fin.tail q) f := by
    show MvPolynomial.aeval q (MvPolynomial.rename Fin.succ f) = _
    rw [MvPolynomial.aeval_rename]
    rfl
  rw [heval, MvPolynomial.aeval_eq_eval] at hq0
  simpa only [MvPolynomial.aeval_eq_eval] using hq0
theorem common_reciprocal_point_denominator {n : ℕ} (K : Type*) [Field K] [Algebra ℂ K]
    (φ : Poly n →ₐ[ℂ] K) (g : Poly n) (hg : φ g ≠ 0) (q : Point (n + 1))
    (hq : ∀ a ∈ RingHom.ker (commonReciprocalEvaluation K φ g),
      MvPolynomial.aeval q a = 0) :
    MvPolynomial.eval (Fin.tail q) g ≠ 0 ∧
      q 0 = (MvPolynomial.eval (Fin.tail q) g)⁻¹ := by
  have hX0 : commonReciprocalEvaluation K φ g (MvPolynomial.X (0 : Fin (n + 1))) =
      (φ g)⁻¹ := by
    show MvPolynomial.aeval (Fin.cons (φ g)⁻¹ (fun j => φ (MvPolynomial.X j)))
      (MvPolynomial.X (0 : Fin (n + 1))) = _
    simp only [MvPolynomial.aeval_X, Fin.cons_zero]
  have htail : commonReciprocalEvaluation K φ g (commonTailRename g) = φ g :=
    common_reciprocal_tail K φ g g
  have heker : MvPolynomial.X (0 : Fin (n + 1)) * commonTailRename g - 1 ∈
      RingHom.ker (commonReciprocalEvaluation K φ g) := by
    rw [RingHom.mem_ker, map_sub, map_mul, hX0, htail, map_one,
      inv_mul_cancel₀ hg, sub_self]
  have hq0 := hq _ heker
  have heval_tail : MvPolynomial.aeval q (commonTailRename g) =
      MvPolynomial.eval (Fin.tail q) g := by
    have h : MvPolynomial.aeval q (commonTailRename g) =
        MvPolynomial.aeval (Fin.tail q) g := by
      show MvPolynomial.aeval q (MvPolynomial.rename Fin.succ g) = _
      rw [MvPolynomial.aeval_rename]
      rfl
    rw [h, MvPolynomial.aeval_eq_eval]
  have hX0q : MvPolynomial.aeval q (MvPolynomial.X (0 : Fin (n + 1)) : Poly (n + 1)) =
      q 0 := by
    simp only [MvPolynomial.aeval_X]
  have hmul : q 0 * MvPolynomial.eval (Fin.tail q) g = 1 := by
    have h := hq0
    simp only [map_sub, map_mul, map_one] at h
    rw [hX0q, heval_tail] at h
    exact sub_eq_zero.mp h
  have hne : MvPolynomial.eval (Fin.tail q) g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  have hinv : q 0 = (MvPolynomial.eval (Fin.tail q) g)⁻¹ := by
    calc q 0 = q 0 * 1 := by rw [mul_one]
      _ = q 0 * (MvPolynomial.eval (Fin.tail q) g *
          (MvPolynomial.eval (Fin.tail q) g)⁻¹) := by
        rw [mul_inv_cancel₀ hne]
      _ = (q 0 * MvPolynomial.eval (Fin.tail q) g) *
          (MvPolynomial.eval (Fin.tail q) g)⁻¹ := by ring
      _ = 1 * (MvPolynomial.eval (Fin.tail q) g)⁻¹ := by rw [hmul]
      _ = (MvPolynomial.eval (Fin.tail q) g)⁻¹ := by rw [one_mul]
  exact ⟨hne, hinv⟩
theorem common_reciprocal_point_label {n m : ℕ} (f : Fin m → Poly n) (g : Poly n)
    (q : Point (n + 1)) (hrecip : q 0 = (MvPolynomial.eval (Fin.tail q) g)⁻¹) :
    ∀ i, MvPolynomial.aeval q (commonReciprocalLabelMap f (MvPolynomial.X i)) =
      TrackD.rationalPoint f g (Fin.tail q) i := by
  intro i
  have hlabel : commonReciprocalLabelMap f (MvPolynomial.X i) =
      MvPolynomial.X (0 : Fin (n + 1)) * commonTailRename (f i) := by
    show MvPolynomial.aeval
      (fun j : Fin m => MvPolynomial.X (0 : Fin (n + 1)) * commonTailRename (f j))
      (MvPolynomial.X i) = _
    simp only [MvPolynomial.aeval_X]
  have h1 : MvPolynomial.aeval q (commonReciprocalLabelMap f (MvPolynomial.X i)) =
      q 0 * MvPolynomial.eval (Fin.tail q) (f i) := by
    rw [hlabel, map_mul, MvPolynomial.aeval_X]
    congr 1
    have h : MvPolynomial.aeval q (commonTailRename (f i)) =
        MvPolynomial.aeval (Fin.tail q) (f i) := by
      show MvPolynomial.aeval q (MvPolynomial.rename Fin.succ (f i)) = _
      rw [MvPolynomial.aeval_rename]
      rfl
    rw [h, MvPolynomial.aeval_eq_eval]
  rw [h1, hrecip]
  show (MvPolynomial.eval (Fin.tail q) g)⁻¹ * MvPolynomial.eval (Fin.tail q) (f i) =
    TrackD.rationalPoint f g (Fin.tail q) i
  show (MvPolynomial.eval (Fin.tail q) g)⁻¹ * MvPolynomial.eval (Fin.tail q) (f i) =
    MvPolynomial.eval (Fin.tail q) (f i) / MvPolynomial.eval (Fin.tail q) g
  rw [div_eq_mul_inv, mul_comm]
theorem common_equal_labels_direction {d : ℕ} (i₀ : Fin d) (x y x' y' : Point d)
    (hi : (y - x) i₀ ≠ 0) (hi' : (y' - x') i₀ ≠ 0)
    (heq : TrackD.productPoint x (TrackD.dirChart (LinearMap.proj i₀) (y - x)) =
      TrackD.productPoint x' (TrackD.dirChart (LinearMap.proj i₀) (y' - x'))) :
    x' = x ∧ ∃ hy : y ≠ x, ∃ hy' : y' ≠ x,
      radialProjection x y hy = radialProjection x y' hy' := by
  have hxeq : x' = x := by
    funext k
    have h := congrFun heq (finSumFinEquiv (Sum.inl k))
    simpa only [TrackD.productPoint_inl] using h.symm
  have hdir : TrackD.dirChart (LinearMap.proj i₀) (y - x) =
      TrackD.dirChart (LinearMap.proj i₀) (y' - x') := by
    funext k
    have h := congrFun heq (finSumFinEquiv (Sum.inr k))
    simpa only [TrackD.productPoint_inr] using h
  have hy : y ≠ x := by
    intro h
    apply hi
    simp [h]
  have hi'' : (y' - x) i₀ ≠ 0 := hxeq ▸ hi'
  have hy' : y' ≠ x := by
    intro h
    apply hi''
    simp [h]
  have hu : y - x ≠ 0 := by
    intro h
    apply hi
    have hcoord := congrFun h i₀
    simpa using hcoord
  have hu' : y' - x ≠ 0 := by
    intro h
    apply hi''
    have hcoord := congrFun h i₀
    simpa using hcoord
  rw [hxeq] at hdir
  have hc : ((y - x) i₀ * ((y' - x) i₀)⁻¹) • (y' - x) = (y - x) := by
    have hcoord : ∀ i, ((y - x) i₀)⁻¹ * (y - x) i =
        ((y' - x) i₀)⁻¹ * (y' - x) i := by
      intro i
      have h := congrFun hdir i
      simpa only [TrackD.dirChart, Pi.smul_apply, smul_eq_mul,
        LinearMap.proj_apply] using h
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    have hci : (y - x) i =
        (y - x) i₀ * (((y' - x) i₀)⁻¹ * (y' - x) i) := by
      calc (y - x) i
          = (y - x) i₀ * (((y - x) i₀)⁻¹ * (y - x) i) := by
            rw [← mul_assoc, mul_inv_cancel₀ hi, one_mul]
        _ = (y - x) i₀ * (((y' - x) i₀)⁻¹ * (y' - x) i) := by
            rw [hcoord i]
    calc (y - x) i₀ * ((y' - x) i₀)⁻¹ * (y' - x) i
        = (y - x) i₀ * (((y' - x) i₀)⁻¹ * (y' - x) i) := by
          ring
      _ = (y - x) i := hci.symm
  have hproj : radialProjection x y hy = radialProjection x y' hy' := by
    show Projectivization.mk ℂ (y - x) _ = Projectivization.mk ℂ (y' - x) _
    exact (Projectivization.mk_eq_mk_iff' ℂ (y - x) (y' - x) hu hu').mpr
      ⟨_, hc⟩
  exact ⟨hxeq, hy, hy', hproj⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.ProfileBranches
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
structure SeparatedPoolProfile {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) where
  profile : LimitingSeparatedProfile regime
  source : ∀ i, T.sources i = {profile.sequence.source i}
  target : ∀ i, T.targets i = {profile.sequence.target i}
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.OuterRowsData
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def outerSelectedGraph {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (i : ℕ) : Finset (RPoint d × RPoint d) :=
  (TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i)).filter (fun pq =>
    TrackD.SelectedIncidence (regime.P i) (F.family i) (T.terminal i)
      (selectionTolerance (T.precision i)) pq.1 pq.2)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.MOFlatAux
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem mo_pool_subset_global {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (i : ℕ) :
    TrackD.poolPts (T.sources i) ⊆ regime.P i := by
  intro x hx
  obtain ⟨X, hXmem, hxmem⟩ := Finset.mem_biUnion.mp hx
  have hsub : X ∈ (T.partition i).pieces :=
    (T.certificate i).sources_subset hXmem
  have hgood := ((T.certificate i).good.pieces_good X hsub).1
  exact hgood.subset hxmem
theorem mo_cplx_preserves_independence {r : ℕ} (v : Fin r → RPoint d)
    (h : LinearIndependent ℝ v) :
    LinearIndependent ℂ (fun i => cplx (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set a : Fin r → ℝ := fun j => (g j).re with ha
  set b : Fin r → ℝ := fun j => (g j).im with hb
  have hg0 : ∑ j, g j • cplx (v j) = 0 := hg
  have hcoord : ∀ k : Fin d, ∑ j, g j * ((v j k : ℝ) : ℂ) = 0 := by
    intro k
    have := congrFun hg0 k
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cplx] using this
  have hre : ∀ k : Fin d, ∑ j, a j * (v j k) = 0 := by
    intro k
    have h0 := hcoord k
    have hre0 : (∑ j, g j * ((v j k : ℝ) : ℂ)).re = 0 := by rw [h0]; rfl
    rw [Complex.re_sum] at hre0
    have hexpand : ∀ j : Fin r, (g j * ((v j k : ℝ) : ℂ)).re = a j * (v j k) := by
      intro j
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      simp [ha]
    have hre1 : ∑ j : Fin r, (g j * ((v j k : ℝ) : ℂ)).re
        = ∑ j, a j * (v j k) :=
      Finset.sum_congr rfl (fun j _ => hexpand j)
    rw [hre1] at hre0
    exact hre0
  have him : ∀ k : Fin d, ∑ j, b j * (v j k) = 0 := by
    intro k
    have h0 := hcoord k
    have him0 : (∑ j, g j * ((v j k : ℝ) : ℂ)).im = 0 := by rw [h0]; rfl
    rw [Complex.im_sum] at him0
    have hexpand : ∀ j : Fin r, (g j * ((v j k : ℝ) : ℂ)).im = b j * (v j k) := by
      intro j
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      simp [hb]
    have him1 : ∑ j : Fin r, (g j * ((v j k : ℝ) : ℂ)).im
        = ∑ j, b j * (v j k) :=
      Finset.sum_congr rfl (fun j _ => hexpand j)
    rw [him1] at him0
    exact him0
  have ha0 : ∑ j, a j • v j = 0 := by
    ext k
    have hproj : (EuclideanSpace.projₗ k) (∑ j, a j • v j)
        = ∑ j, a j * (v j k) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      rfl
    have hzero : (EuclideanSpace.projₗ k) (∑ j, a j • v j) = 0 := by
      rw [hproj]
      exact hre k
    simpa using hzero
  have hb0 : ∑ j, b j • v j = 0 := by
    ext k
    have hproj : (EuclideanSpace.projₗ k) (∑ j, b j • v j)
        = ∑ j, b j * (v j k) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      rfl
    have hzero : (EuclideanSpace.projₗ k) (∑ j, b j • v j) = 0 := by
      rw [hproj]
      exact him k
    simpa using hzero
  have ha_i := Fintype.linearIndependent_iff.mp h a ha0 i
  have hb_i := Fintype.linearIndependent_iff.mp h b hb0 i
  have hgi : g i = ((a i : ℝ) : ℂ) + ((b i : ℝ) : ℂ) * Complex.I := by
    rw [ha, hb]
    exact (Complex.re_add_im (g i)).symm
  rw [hgi, ha_i, hb_i]
  simp
theorem mo_span_dim_le (V : Submodule ℝ (RPoint d)) (W : Submodule ℂ (Point d))
    (h : ∀ v ∈ V, cplx v ∈ W) :
    Module.finrank ℝ V ≤ Module.finrank ℂ W := by
  classical
  set r := Module.finrank ℝ V with hr
  set b := Module.finBasis ℝ V with hb
  set v : Fin r → RPoint d := fun i => ((b i : V) : RPoint d) with hv
  have hv_eq : v = fun i => V.subtype (b i) := rfl
  have hv_indep : LinearIndependent ℝ v := by
    rw [hv_eq]
    exact b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hw_indep : LinearIndependent ℂ (fun i => cplx (v i)) :=
    mo_cplx_preserves_independence v hv_indep
  have hw_mem : ∀ i, cplx (v i) ∈ W := fun i => h _ (b i).property
  have hspan_le : Submodule.span ℂ (Set.range (fun i => cplx (v i))) ≤ W :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hw_mem)
  have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i => cplx (v i))))
      = r := by
    have hfin := finrank_span_eq_card hw_indep
    simpa [Fintype.card_fin] using hfin
  calc Module.finrank ℝ V = r := rfl
    _ = Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i => cplx (v i)))) :=
        hcard.symm
    _ ≤ Module.finrank ℂ W := Submodule.finrank_mono hspan_le
theorem mo_affine_dim_le (S : Finset (RPoint d)) (Ff : AffineSubspace ℂ (Point d))
    (hmem : ∀ q ∈ S, cplx q ∈ Ff) :
    Module.finrank ℝ (affineSpan ℝ (↑S : Set (RPoint d))).direction ≤
      Module.finrank ℂ Ff.direction := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨p0, hp0⟩ := hS
    have hp0mem : p0 ∈ (↑S : Set (RPoint d)) := Finset.mem_coe.mpr hp0
    have hp0F : cplx p0 ∈ Ff := hmem p0 hp0
    have hdir_eq : (affineSpan ℝ (↑S : Set (RPoint d))).direction
        = vectorSpan ℝ (↑S : Set (RPoint d)) := direction_affineSpan ℝ _
    rw [hdir_eq, vectorSpan_eq_span_vsub_set_right ℝ hp0mem]
    apply mo_span_dim_le _ _ ?_
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro x ⟨q, hq, rfl⟩
      have hqmem : q ∈ (↑S : Set (RPoint d)) := hq
      have hqS : q ∈ S := Finset.mem_coe.mp hqmem
      have hqF : cplx q ∈ Ff := hmem q hqS
      have hdiff : cplx (q -ᵥ p0) = cplx q - cplx p0 := by
        ext i
        simp [cplx, vsub_eq_sub]
      have hsub : cplx q - cplx p0 ∈ Ff.direction := by
        have hvs : cplx q -ᵥ cplx p0 ∈ Ff.direction :=
          AffineSubspace.vsub_mem_direction hqF hp0F
        rwa [vsub_eq_sub] at hvs
      rw [hdiff]
      exact hsub
    · have hzero : cplx (0 : RPoint d) = 0 := by ext i; simp [cplx]
      rw [hzero]
      exact Ff.direction.zero_mem
    · intro x y hx hy hxW hyW
      have hadd : cplx (x + y) = cplx x + cplx y := by ext i; simp [cplx]
      rw [hadd]
      exact Ff.direction.add_mem hxW hyW
    · intro a x hx ih
      have hsmul : cplx (a • x) = (a : ℂ) • cplx x := by ext i; simp [cplx]
      rw [hsmul]
      exact Ff.direction.smul_mem _ ih
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hempty : ((∅ : Finset (RPoint d)) : Set (RPoint d)) = ∅ := Finset.coe_empty
    rw [hempty, direction_affineSpan ℝ ∅, vectorSpan_empty, finrank_bot]
    exact Nat.zero_le _
theorem mo_outer_flat_cap_aux {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (houter : ∀ i, T.IsOuter i) (hs : ∀ i, M.s i = Real.log (regime.B i))
    (k : ℕ) (hk : 1 ≤ k ∧ k + 1 < d)
    (ε : ℝ) (hε : 0 < ε) (hk2 : 2 ≤ k) :
    ∀ᶠ i in atTop, ∀ Ff : AffineSubspace ℂ (Point d),
      Module.finrank ℂ Ff.direction ≤ k + 1 →
      (((TrackD.poolPts (T.sources i)).filter
        (fun q => TrackD.toC q ∈ Ff)).card : ℝ) ≤
        (regime.B i) ^ (k + 1) * Real.exp (ε * M.s i) := by
  classical
  have hd : 3 ≤ d := regime.dimension_ge_three
  have hIH : IH d := regime.inductionHypothesis
  have hk1 : 1 ≤ k := hk.1
  have hkd : k + 1 < d := hk.2
  have hk3 : 3 ≤ k + 1 := by omega
  obtain ⟨Cplane, hCplane, hplane⟩ := Reduction.card_inter_plane_le (d := d)
  have hrpow : ∀ u : ℕ, 3 ≤ u → u < d →
      ∃ N₀ : ℕ, ∀ P : Finset (RPoint d), N₀ ≤ P.card →
        Mcount P ≤ Ascale d P.card →
        ∀ F : AffineSubspace ℝ (RPoint d), Module.finrank ℝ F.direction = u →
          ((P.filter (· ∈ F)).card : ℝ) ≤ Bscale d P.card ^ ((u : ℝ) + ε) := by
    intro u hu3 hud
    exact Reduction.card_inter_flat_le_rpow hd hIH u hu3 hud ε hε
  choose N0 hN0 using hrpow
  set Nmax : ℕ := (Finset.range (k + 2)).sup (fun u => if h : 3 ≤ u ∧ u < d then N0 u h.1 h.2 else 0) with hNmax
  have hNmax_ge : ∀ (u : ℕ) (hu3 : 3 ≤ u) (hud : u < d) (hult : u < k + 2),
      N0 u hu3 hud ≤ Nmax := by
    intro u hu3 hud hult
    have hmem : u ∈ Finset.range (k + 2) := Finset.mem_range.mpr hult
    have hle := Finset.le_sup hmem (f := fun u => if h : 3 ≤ u ∧ u < d then N0 u h.1 h.2 else 0)
    have hif : (if h : 3 ≤ u ∧ u < d then N0 u h.1 h.2 else 0) = N0 u hu3 hud := by
      simp [hu3, hud]
    rw [hif] at hle
    exact hle
  have hevM : ∀ᶠ i in atTop, regime.M i ≤ regime.A i := regime.eventually_M_le_A
  have hevCard : ∀ᶠ i in atTop, Nmax ≤ (regime.P i).card :=
    regime.card_tendsto.eventually (eventually_ge_atTop Nmax)
  have hevB1 : ∀ᶠ i in atTop, 1 ≤ regime.B i := by
    filter_upwards [regime.B_tendsto.eventually (eventually_ge_atTop 1)] with i hi
    exact hi
  have hgap_line : (0 : ℝ) < (k : ℝ) - 1 + ε := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hgap_plane : (0 : ℝ) < (k : ℝ) + 1 + ε - 8 / 3 := by
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hevLine : ∀ᶠ i in atTop, (2 : ℝ) ≤ (regime.B i) ^ ((k : ℝ) - 1 + ε) := by
    have htend : Tendsto (fun i => (regime.B i) ^ ((k : ℝ) - 1 + ε)) atTop atTop :=
      (tendsto_rpow_atTop hgap_line).comp regime.B_tendsto
    exact htend.eventually (eventually_ge_atTop 2)
  have hevPlane : ∀ᶠ i in atTop, Cplane ≤ (regime.B i) ^ ((k : ℝ) + 1 + ε - 8 / 3) := by
    have htend : Tendsto (fun i => (regime.B i) ^ ((k : ℝ) + 1 + ε - 8 / 3)) atTop atTop :=
      (tendsto_rpow_atTop hgap_plane).comp regime.B_tendsto
    exact htend.eventually (eventually_ge_atTop Cplane)
  filter_upwards [hevM, hevCard, hevB1, hevLine, hevPlane] with i hM hCard hB1 hLine hPlane
  intro Ff hFf
  set Sfin : Finset (RPoint d) :=
    (TrackD.poolPts (T.sources i)).filter (fun q => TrackD.toC q ∈ Ff) with hSfin
  set Pglob : Finset (RPoint d) := regime.P i with hPglob
  set H : AffineSubspace ℝ (RPoint d) := affineSpan ℝ (↑Sfin : Set (RPoint d)) with hH
  set u : ℕ := Module.finrank ℝ H.direction with hu
  have hSsub : Sfin ⊆ Pglob := by
    intro q hq
    have hqpool : q ∈ TrackD.poolPts (T.sources i) := (Finset.mem_filter.mp hq).1
    have hpool := mo_pool_subset_global T i hqpool
    simpa [hPglob] using hpool
  have hSmemH : ∀ q ∈ Sfin, q ∈ H := by
    intro q hq
    have hqset : q ∈ (↑Sfin : Set (RPoint d)) := Finset.mem_coe.mpr hq
    exact mem_affineSpan ℝ hqset
  have hS_le_Pcap : Sfin.card ≤ (Pglob.filter (· ∈ H)).card := by
    apply Finset.card_le_card
    intro q hq
    exact Finset.mem_filter.mpr ⟨hSsub hq, hSmemH q hq⟩
  have hu_le : u ≤ k + 1 := by
    have hmem : ∀ q ∈ Sfin, cplx q ∈ Ff := by
      intro q hq
      have hqF : TrackD.toC q ∈ Ff := (Finset.mem_filter.mp hq).2
      exact hqF
    have hdim := mo_affine_dim_le Sfin Ff hmem
    simpa [hH, hu] using hdim.trans hFf
  have hBpos : 0 < regime.B i := regime.B_pos i
  have hBnonneg : 0 ≤ regime.B i := hBpos.le
  have hAeq : regime.A i = (regime.B i) ^ (2 : ℕ) := by
    rw [regime.A_eq_B_sq]
  have hMcount_eq : Mcount Pglob = regime.M i := by
    simp [Mcount, Regime.M, hPglob, add_comm]
  have hAscale_eq : Ascale d Pglob.card = regime.A i := by
    simp [Ascale, Regime.A, Regime.N, hPglob]
  have hBscale_eq : Bscale d Pglob.card = regime.B i := by
    simp [Bscale, Regime.B, Regime.N, hPglob]
  have hMleA : Mcount Pglob ≤ Ascale d Pglob.card := by
    rw [hMcount_eq, hAscale_eq]
    exact hM
  have hN0le : Nmax ≤ Pglob.card := by simpa [hPglob] using hCard
  have hexp_eq : Real.exp (ε * M.s i) = (regime.B i) ^ ε := by
    rw [hs i, mul_comm, ← Real.rpow_def_of_pos hBpos]
  have hRHS_eq : (regime.B i) ^ (k + 1) * Real.exp (ε * M.s i)
      = (regime.B i) ^ ((k + 1 : ℝ) + ε) := by
    rw [hexp_eq, ← Real.rpow_natCast, ← Real.rpow_add hBpos]
    congr 1
    push_cast
    ring
  rw [hRHS_eq]
  by_cases hu0 : u ≤ 1
  ·
    have hHle : Module.finrank ℝ H.direction ≤ 1 := hu ▸ hu0
    have hcap := Reduction.card_inter_line_le Pglob H hHle
    have hSle : (Sfin.card : ℝ) ≤ ((Pglob.filter (· ∈ H)).card : ℝ) :=
      by exact_mod_cast hS_le_Pcap
    have hMcount_le_A : Mcount Pglob ≤ regime.A i := by
      rw [hMcount_eq]
      exact hM
    have hMle : ((Pglob.filter (· ∈ H)).card : ℝ) ≤ 2 * regime.A i := by
      have hcapM : ((Pglob.filter (· ∈ H)).card : ℝ) ≤ 2 * Mcount Pglob - 1 := hcap
      linarith
    have hA_rpow : regime.A i = (regime.B i) ^ (2 : ℝ) := by
      rw [hAeq]
      simp
    have hB2_nonneg : (0 : ℝ) ≤ (regime.B i) ^ (2 : ℝ) :=
      Real.rpow_nonneg hBnonneg _
    have hexp_split : ((k + 1 : ℝ) + ε) = 2 + ((k : ℝ) - 1 + ε) := by
      ring
    have hBpow_split : (regime.B i) ^ ((k + 1 : ℝ) + ε)
        = (regime.B i) ^ (2 : ℝ) * (regime.B i) ^ ((k : ℝ) - 1 + ε) := by
      rw [hexp_split, Real.rpow_add hBpos]
    rw [hBpow_split]
    calc (Sfin.card : ℝ)
        ≤ ((Pglob.filter (· ∈ H)).card : ℝ) := hSle
      _ ≤ 2 * regime.A i := hMle
      _ = 2 * (regime.B i) ^ (2 : ℝ) := by rw [hA_rpow]
      _ = (regime.B i) ^ (2 : ℝ) * 2 := by ring
      _ ≤ (regime.B i) ^ (2 : ℝ) * (regime.B i) ^ ((k : ℝ) - 1 + ε) :=
          mul_le_mul_of_nonneg_left hLine hB2_nonneg
  · have hu0lt : 1 < u := not_le.mp hu0
    by_cases hu2 : u = 2
    ·
      have hH2 : Module.finrank ℝ H.direction = 2 := hu ▸ hu2
      have hcap := hplane Pglob H hH2
      have hSle : (Sfin.card : ℝ) ≤ ((Pglob.filter (· ∈ H)).card : ℝ) :=
        by exact_mod_cast hS_le_Pcap
      have hMnonneg : (0 : ℝ) ≤ Mcount Pglob := by
        unfold Mcount
        positivity
      have hMleA' : Mcount Pglob ≤ regime.A i := by
        rw [hMcount_eq]
        exact hM
      have hA_nonneg : (0 : ℝ) ≤ regime.A i := le_trans hMnonneg hMleA'
      have hMpow_le : Mcount Pglob ^ ((4 : ℝ) / 3) ≤ regime.A i ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow hMnonneg hMleA' (by norm_num)
      have hA_rpow2 : regime.A i ^ ((4 : ℝ) / 3) = (regime.B i) ^ ((8 : ℝ) / 3) := by
        have hA2 : regime.A i = (regime.B i) ^ (2 : ℝ) := by
          rw [hAeq]
          simp
        rw [hA2, ← Real.rpow_mul hBnonneg]
        congr 1
        norm_num
      have hB83_nonneg : (0 : ℝ) ≤ (regime.B i) ^ ((8 : ℝ) / 3) :=
        Real.rpow_nonneg hBnonneg _
      have hexp_split_plane : ((k + 1 : ℝ) + ε) = 8 / 3 + ((k : ℝ) + 1 + ε - 8 / 3) := by
        ring
      have hBpow_split_plane : (regime.B i) ^ ((k + 1 : ℝ) + ε)
          = (regime.B i) ^ ((8 : ℝ) / 3) * (regime.B i) ^ ((k : ℝ) + 1 + ε - 8 / 3) := by
        conv_lhs => rw [hexp_split_plane]
        rw [Real.rpow_add hBpos]
      rw [hBpow_split_plane]
      calc (Sfin.card : ℝ)
          ≤ ((Pglob.filter (· ∈ H)).card : ℝ) := hSle
        _ ≤ Cplane * Mcount Pglob ^ ((4 : ℝ) / 3) := hcap
        _ ≤ Cplane * (regime.A i ^ ((4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hMpow_le hCplane.le
        _ = Cplane * (regime.B i) ^ ((8 : ℝ) / 3) := by rw [hA_rpow2]
        _ ≤ (regime.B i) ^ ((k : ℝ) + 1 + ε - 8 / 3) * (regime.B i) ^ ((8 : ℝ) / 3) := by
            apply mul_le_mul_of_nonneg_right hPlane hB83_nonneg
        _ = (regime.B i) ^ ((8 : ℝ) / 3) * (regime.B i) ^ ((k : ℝ) + 1 + ε - 8 / 3) := by
            ring
    · have hu3 : 3 ≤ u := by omega
      have hud : u < d := lt_of_le_of_lt hu_le hkd
      have hult : u < k + 2 := by omega
      have hN0u_le : N0 u hu3 hud ≤ Pglob.card :=
        le_trans (hNmax_ge u hu3 hud hult) hN0le
      have hHu_eq : Module.finrank ℝ H.direction = u := hu.symm
      have hcap := hN0 u hu3 hud Pglob hN0u_le hMleA H hHu_eq
      have hSle : (Sfin.card : ℝ) ≤ ((Pglob.filter (· ∈ H)).card : ℝ) :=
        by exact_mod_cast hS_le_Pcap
      have hBcap : ((Pglob.filter (· ∈ H)).card : ℝ)
          ≤ (regime.B i) ^ (((u : ℝ)) + ε) := by
        have hcapB : ((Pglob.filter (· ∈ H)).card : ℝ)
            ≤ Bscale d Pglob.card ^ (((u : ℝ)) + ε) := hcap
        rwa [hBscale_eq] at hcapB
      have hexp_le : ((u : ℝ) + ε) ≤ ((k + 1 : ℝ) + ε) := by
        have hu_le_r : (u : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hu_le
        have hkcast : (((k + 1 : ℕ)) : ℝ) = ((k : ℝ) + 1) := by push_cast; ring
        rw [hkcast] at hu_le_r
        have hgoal : ((u : ℝ) + ε) ≤ ((k : ℝ) + 1 + ε) := by linarith
        simpa using hgoal
      have hBpow_le : (regime.B i) ^ (((u : ℝ)) + ε)
          ≤ (regime.B i) ^ ((k + 1 : ℝ) + ε) :=
        Real.rpow_le_rpow_of_exponent_le hB1 hexp_le
      calc (Sfin.card : ℝ)
          ≤ ((Pglob.filter (· ∈ H)).card : ℝ) := hSle
        _ ≤ (regime.B i) ^ (((u : ℝ)) + ε) := hBcap
        _ ≤ (regime.B i) ^ ((k + 1 : ℝ) + ε) := hBpow_le
end
end DistinctDistances.SparseCones
end
