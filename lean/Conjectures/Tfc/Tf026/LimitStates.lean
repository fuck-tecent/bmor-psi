import Conjectures.Tfc.Tf026.UniformBounds
import Conjectures.Tfc.Tf026.NewtonSubcritical2
import Conjectures.Tfc.Tf026.HardCapAnchor

/-!
# Wave 2A for TF026: Finite-q Newton ground-state recovery and infinite-q hard-cap field recovery

Sections 4 and 5 of the TF026 proof:
- Scalar inverse and reaction limit lemmas (`invG_tendsto_finite`, `reactF_tendsto_finite`,
  `invG_tendsto_top`, `reactF_tendsto_top`);
- Finite-`q` Newton ground-state recovery with full-real global minimality and weak-radial
  preservation (`finite_q_single_limit`), plus common-limit uniqueness (`finite_q_pair_limit`);
- Infinite-`q` hard-cap field recovery (`infinite_q_single_limit`) and common-limit uniqueness
  via the Newton hard-cap anchor (`infinite_q_pair_limit`).
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TF026

open TfcTf000

/-! ### Section 1: Scalar inverse and reaction limit lemmas -/

private lemma rpow_tendsto_zero_of_lt_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun j => s ^ (f j)) atTop (𝓝 0) := by
  have hlog : Real.log s < 0 := Real.log_neg hs0 hs1
  have hpos_mul : Tendsto (fun j => (-Real.log s) * f j) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (neg_pos.mpr hlog)).mpr hf
  have hmul : Tendsto (fun j => Real.log s * f j) atTop atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp hpos_mul
    refine hneg.congr fun j => ?_
    simp only [Function.comp_apply, neg_mul, neg_neg]
  have hexp : Tendsto (fun j => Real.exp (Real.log s * f j)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hmul
  refine hexp.congr fun j => ?_
  rw [Real.rpow_def_of_pos hs0]

private lemma rpow_tendsto_atTop_of_one_lt {s : ℝ} (hs1 : 1 < s)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun j => s ^ (f j)) atTop atTop := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hlog : 0 < Real.log s := Real.log_pos hs1
  have hmul : Tendsto (fun j => Real.log s * f j) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hlog).mpr hf
  have hexp : Tendsto (fun j => Real.exp (Real.log s * f j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hmul
  refine hexp.congr fun j => ?_
  rw [Real.rpow_def_of_pos hs0]

private lemma fwd_strictMonoOn {p q : ℝ} (hp2 : p < 2) (hpq : p < q) :
    StrictMonoOn (fwd p q) (Set.Ici 0) := by
  rw [fwd_eq_boundaryNonlinearity]
  exact TfcTf000.OriginalPositiveInverse.boundary_strictMonoOn_le_two hp2.le hpq

private lemma fwd_nonneg {p q s : ℝ} (hs : 0 ≤ s) : 0 ≤ fwd p q s := by
  unfold fwd
  exact add_nonneg (Real.rpow_nonneg hs _) (Real.rpow_nonneg hs _)

theorem invG_tendsto_finite {p q₀ v₀ : ℝ} {q_seq v_seq : ℕ → ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p ≤ q₀)
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_lim : Tendsto q_seq atTop (𝓝 q₀))
    (hv_nn : ∀ j, 0 ≤ v_seq j)
    (hv_lim : Tendsto v_seq atTop (𝓝 v₀)) :
    Tendsto (fun j => invG p (q_seq j) (v_seq j)) atTop (𝓝 (invG p q₀ v₀)) := by
  have hpq₀ : p < q₀ := by linarith
  have hpq : ∀ j, p < q_seq j := fun j => by linarith [hq_ge j]
  have hv₀_nn : 0 ≤ v₀ := ge_of_tendsto hv_lim (Eventually.of_forall hv_nn)
  set s₀ : ℝ := invG p q₀ v₀
  have hs₀_nn : 0 ≤ s₀ := invG_nonneg hp2 hpq₀ v₀
  have hfwd_s₀ : fwd p q₀ s₀ = v₀ := fwd_invG hp2 hpq₀ hv₀_nn
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Upper bound: invG p (q_seq j) (v_seq j) < s₀ + ε eventually
  have hs_hi_pos : 0 < s₀ + ε := by linarith
  have hfwd_hi_gt : v₀ < fwd p q₀ (s₀ + ε) := by
    rw [← hfwd_s₀]
    exact fwd_strictMonoOn hp2 hpq₀ hs₀_nn hs_hi_pos.le (by linarith)
  have hfwd_hi_tend : Tendsto (fun j => fwd p (q_seq j) (s₀ + ε)) atTop (𝓝 (fwd p q₀ (s₀ + ε))) := by
    unfold fwd
    refine tendsto_const_nhds.add ?_
    exact (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const)
      (Or.inl hs_hi_pos.ne')).tendsto.comp hq_lim
  have hev_hi : ∀ᶠ j in atTop, invG p (q_seq j) (v_seq j) < s₀ + ε := by
    have hdiff : Tendsto (fun j => fwd p (q_seq j) (s₀ + ε) - v_seq j) atTop
        (𝓝 (fwd p q₀ (s₀ + ε) - v₀)) := hfwd_hi_tend.sub hv_lim
    filter_upwards [hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hfwd_hi_gt))] with j hj
    have hv_lt : v_seq j < fwd p (q_seq j) (s₀ + ε) := sub_pos.mp hj
    have hlt := invG_strictMono hp2 (hpq j) (hv_nn j) (fwd_nonneg hs_hi_pos.le) hv_lt
    rwa [invG_fwd hp2 (hpq j) hs_hi_pos.le] at hlt
  -- Lower bound: s₀ - ε < invG p (q_seq j) (v_seq j) eventually
  have hev_lo : ∀ᶠ j in atTop, s₀ - ε < invG p (q_seq j) (v_seq j) := by
    by_cases hs₀_le : s₀ < ε
    · filter_upwards with j
      have hnn := invG_nonneg hp2 (hpq j) (v_seq j)
      linarith
    · have hs₀_pos : 0 < s₀ := by linarith
      let δ : ℝ := min (ε / 2) (s₀ / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hs₀_pos)
      let s_lo : ℝ := s₀ - δ
      have hs_lo_pos : 0 < s_lo := by
        have : δ ≤ s₀ / 2 := min_le_right _ _
        dsimp only [s_lo]; linarith
      have hs_lo_lt : s_lo < s₀ := by dsimp only [s_lo]; linarith
      have hs_lo_gt : s₀ - ε < s_lo := by
        have : δ ≤ ε / 2 := min_le_left _ _
        dsimp only [s_lo]; linarith
      have hfwd_lo_lt : fwd p q₀ s_lo < v₀ := by
        rw [← hfwd_s₀]
        exact fwd_strictMonoOn hp2 hpq₀ hs_lo_pos.le hs₀_nn hs_lo_lt
      have hfwd_lo_tend : Tendsto (fun j => fwd p (q_seq j) s_lo) atTop (𝓝 (fwd p q₀ s_lo)) := by
        unfold fwd
        refine tendsto_const_nhds.add ?_
        exact (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const)
          (Or.inl hs_lo_pos.ne')).tendsto.comp hq_lim
      have hdiff : Tendsto (fun j => v_seq j - fwd p (q_seq j) s_lo) atTop
          (𝓝 (v₀ - fwd p q₀ s_lo)) := hv_lim.sub hfwd_lo_tend
      filter_upwards [hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hfwd_lo_lt))] with j hj
      have hv_gt : fwd p (q_seq j) s_lo < v_seq j := sub_pos.mp hj
      have hlt := invG_strictMono hp2 (hpq j) (fwd_nonneg hs_lo_pos.le) (hv_nn j) hv_gt
      rw [invG_fwd hp2 (hpq j) hs_lo_pos.le] at hlt
      exact hs_lo_gt.trans hlt
  filter_upwards [hev_lo, hev_hi] with j hlo hhi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

theorem reactF_tendsto_finite {p q₀ v₀ : ℝ} {q_seq v_seq : ℕ → ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p ≤ q₀)
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_lim : Tendsto q_seq atTop (𝓝 q₀))
    (hv_nn : ∀ j, 0 ≤ v_seq j)
    (hv_lim : Tendsto v_seq atTop (𝓝 v₀)) :
    Tendsto (fun j => reactF p (q_seq j) (v_seq j)) atTop (𝓝 (reactF p q₀ v₀)) := by
  have hp0 : 0 ≤ p := by linarith
  exact ((Real.continuous_rpow_const hp0).tendsto (invG p q₀ v₀)).comp
    (invG_tendsto_finite hp1 hp2 hq₀ hq_ge hq_lim hv_nn hv_lim)

theorem invG_tendsto_top {p v₀ : ℝ} {q_seq v_seq : ℕ → ℝ}
    (hp1 : 1 < p) (hp2 : p < 2)
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_top : Tendsto q_seq atTop atTop)
    (hv_nn : ∀ j, 0 ≤ v_seq j)
    (hv_lim : Tendsto v_seq atTop (𝓝 v₀)) :
    Tendsto (fun j => invG p (q_seq j) (v_seq j)) atTop (𝓝 (min (v₀ ^ (1 / (2 - p))) 1)) := by
  have ha : 0 < 2 - p := sub_pos.mpr hp2
  have hpq : ∀ j, p < q_seq j := fun j => by linarith [hq_ge j]
  have hv₀_nn : 0 ≤ v₀ := ge_of_tendsto hv_lim (Eventually.of_forall hv_nn)
  have hqp_top : Tendsto (fun j => q_seq j - p) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-p) hq_top
  rcases hv₀_nn.eq_or_lt with rfl | hv₀_pos
  · -- Case 1: v₀ = 0
    have hzero : min ((0 : ℝ) ^ (1 / (2 - p))) 1 = 0 := by
      rw [Real.zero_rpow (one_div_pos.mpr ha).ne', min_eq_left zero_le_one]
    rw [hzero]
    have hpow_lim : Tendsto (fun j => (v_seq j) ^ (1 / (2 - p))) atTop (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (one_div_pos.mpr ha).le).tendsto 0
      rw [Real.zero_rpow (one_div_pos.mpr ha).ne'] at hc
      exact hc.comp hv_lim
    exact squeeze_zero (fun j => invG_nonneg hp2 (hpq j) (v_seq j))
      (fun j => invG_le_rpow hp2 (hpq j) (hv_nn j)) hpow_lim
  · by_cases hv₀_lt1 : v₀ < 1
    · -- Case 2: 0 < v₀ < 1
      set s₀ : ℝ := v₀ ^ (1 / (2 - p))
      have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos hv₀_pos _
      have hs₀_lt1 : s₀ < 1 := Real.rpow_lt_one hv₀_pos.le hv₀_lt1 (one_div_pos.mpr ha)
      have hs₀_pow : s₀ ^ (2 - p) = v₀ := by
        dsimp only [s₀]
        rw [← Real.rpow_mul hv₀_pos.le, one_div_mul_cancel ha.ne', Real.rpow_one]
      rw [min_eq_left hs₀_lt1.le, Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := min (ε / 2) (min (s₀ / 2) ((1 - s₀) / 2))
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hs₀_pos) (half_pos (sub_pos.mpr hs₀_lt1)))
      have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      let s_lo : ℝ := s₀ - δ
      let s_hi : ℝ := s₀ + δ
      have hs_lo_pos : 0 < s_lo := by
        have : δ ≤ s₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp only [s_lo]; linarith
      have hs_lo_lt1 : s_lo < 1 := by dsimp only [s_lo]; linarith
      have hs_hi_pos : 0 < s_hi := by dsimp only [s_hi]; linarith
      have hs_hi_lt1 : s_hi < 1 := by
        have : δ ≤ (1 - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        dsimp only [s_hi]; linarith
      have hlo_pow : s_lo ^ (2 - p) < v₀ := by
        rw [← hs₀_pow]
        exact Real.rpow_lt_rpow hs_lo_pos.le (by dsimp only [s_lo]; linarith) ha
      have hhi_pow : v₀ < s_hi ^ (2 - p) := by
        rw [← hs₀_pow]
        exact Real.rpow_lt_rpow hs₀_pos.le (by dsimp only [s_hi]; linarith) ha
      have hfwd_lo : Tendsto (fun j => fwd p (q_seq j) s_lo) atTop (𝓝 (s_lo ^ (2 - p))) := by
        unfold fwd
        simpa only [add_zero] using
          (tendsto_const_nhds (x := s_lo ^ (2 - p))).add
            (rpow_tendsto_zero_of_lt_one hs_lo_pos hs_lo_lt1 hqp_top)
      have hfwd_hi : Tendsto (fun j => fwd p (q_seq j) s_hi) atTop (𝓝 (s_hi ^ (2 - p))) := by
        unfold fwd
        simpa only [add_zero] using
          (tendsto_const_nhds (x := s_hi ^ (2 - p))).add
            (rpow_tendsto_zero_of_lt_one hs_hi_pos hs_hi_lt1 hqp_top)
      have hev_lo : ∀ᶠ j in atTop, fwd p (q_seq j) s_lo < v_seq j := by
        have hdiff := hv_lim.sub hfwd_lo
        filter_upwards [hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hlo_pow))] with j hj
        exact sub_pos.mp hj
      have hev_hi : ∀ᶠ j in atTop, v_seq j < fwd p (q_seq j) s_hi := by
        have hdiff := hfwd_hi.sub hv_lim
        filter_upwards [hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hhi_pow))] with j hj
        exact sub_pos.mp hj
      filter_upwards [hev_lo, hev_hi] with j hlo hhi
      have h1 := invG_strictMono hp2 (hpq j) (fwd_nonneg hs_lo_pos.le) (hv_nn j) hlo
      rw [invG_fwd hp2 (hpq j) hs_lo_pos.le] at h1
      have h2 := invG_strictMono hp2 (hpq j) (hv_nn j) (fwd_nonneg hs_hi_pos.le) hhi
      rw [invG_fwd hp2 (hpq j) hs_hi_pos.le] at h2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by dsimp only [s_lo] at h1; linarith, by dsimp only [s_hi] at h2; linarith⟩
    · -- Case 3: 1 ≤ v₀
      have hv₀_ge1 : 1 ≤ v₀ := le_of_not_gt hv₀_lt1
      have hpow_ge1 : 1 ≤ v₀ ^ (1 / (2 - p)) :=
        Real.one_le_rpow hv₀_ge1 (one_div_pos.mpr ha).le
      rw [min_eq_right hpow_ge1, Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      let s_lo : ℝ := 1 - δ
      let s_hi : ℝ := 1 + δ
      have hs_lo_pos : 0 < s_lo := by
        have : δ ≤ 1 / 2 := min_le_right _ _
        dsimp only [s_lo]; linarith
      have hs_lo_lt1 : s_lo < 1 := by dsimp only [s_lo]; linarith
      have hs_hi_gt1 : 1 < s_hi := by dsimp only [s_hi]; linarith
      have hs_hi_pos : 0 < s_hi := zero_lt_one.trans hs_hi_gt1
      have hlo_pow : s_lo ^ (2 - p) < v₀ :=
        (Real.rpow_lt_one hs_lo_pos.le hs_lo_lt1 ha).trans_le hv₀_ge1
      have hfwd_lo : Tendsto (fun j => fwd p (q_seq j) s_lo) atTop (𝓝 (s_lo ^ (2 - p))) := by
        unfold fwd
        simpa only [add_zero] using
          (tendsto_const_nhds (x := s_lo ^ (2 - p))).add
            (rpow_tendsto_zero_of_lt_one hs_lo_pos hs_lo_lt1 hqp_top)
      have hfwd_hi_top : Tendsto (fun j => fwd p (q_seq j) s_hi) atTop atTop := by
        have hterm := rpow_tendsto_atTop_of_one_lt hs_hi_gt1 hqp_top
        refine tendsto_atTop_mono (fun j => ?_) hterm
        unfold fwd
        exact le_add_of_nonneg_left (Real.rpow_nonneg hs_hi_pos.le _)
      have hev_lo : ∀ᶠ j in atTop, fwd p (q_seq j) s_lo < v_seq j := by
        have hdiff := hv_lim.sub hfwd_lo
        filter_upwards [hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hlo_pow))] with j hj
        exact sub_pos.mp hj
      have hev_hi : ∀ᶠ j in atTop, v_seq j < fwd p (q_seq j) s_hi := by
        filter_upwards [hv_lim.eventually (Iio_mem_nhds (lt_add_one v₀)),
          hfwd_hi_top.eventually_gt_atTop (v₀ + 1)] with j hj1 hj2
        exact hj1.trans hj2
      filter_upwards [hev_lo, hev_hi] with j hlo hhi
      have h1 := invG_strictMono hp2 (hpq j) (fwd_nonneg hs_lo_pos.le) (hv_nn j) hlo
      rw [invG_fwd hp2 (hpq j) hs_lo_pos.le] at h1
      have h2 := invG_strictMono hp2 (hpq j) (hv_nn j) (fwd_nonneg hs_hi_pos.le) hhi
      rw [invG_fwd hp2 (hpq j) hs_hi_pos.le] at h2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by dsimp only [s_lo] at h1; linarith, by dsimp only [s_hi] at h2; linarith⟩

theorem reactF_tendsto_top {p v₀ : ℝ} {q_seq v_seq : ℕ → ℝ}
    (hp1 : 1 < p) (hp2 : p < 2)
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_top : Tendsto q_seq atTop atTop)
    (hv_nn : ∀ j, 0 ≤ v_seq j)
    (hv_lim : Tendsto v_seq atTop (𝓝 v₀)) :
    Tendsto (fun j => reactF p (q_seq j) (v_seq j)) atTop (𝓝 (min (v₀ ^ (p / (2 - p))) 1)) := by
  have hp0 : 0 < p := by linarith
  have hv₀_nn : 0 ≤ v₀ := ge_of_tendsto hv_lim (Eventually.of_forall hv_nn)
  have ht := ((Real.continuous_rpow_const hp0.le).tendsto (min (v₀ ^ (1 / (2 - p))) 1)).comp
    (invG_tendsto_top hp1 hp2 hq_ge hq_top hv_nn hv_lim)
  have hmin : (min (v₀ ^ (1 / (2 - p))) 1) ^ p = min (v₀ ^ (p / (2 - p))) 1 := by
    have hpow : (v₀ ^ (1 / (2 - p))) ^ p = v₀ ^ (p / (2 - p)) := by
      rw [← Real.rpow_mul hv₀_nn, one_div_mul_eq_div]
    rcases le_total (v₀ ^ (1 / (2 - p))) 1 with h | h
    · have h' : v₀ ^ (p / (2 - p)) ≤ 1 := by
        rw [← hpow]
        exact Real.rpow_le_one (Real.rpow_nonneg hv₀_nn _) h hp0.le
      rw [min_eq_left h, hpow, min_eq_left h']
    · have h' : 1 ≤ v₀ ^ (p / (2 - p)) := by
        rw [← hpow]
        exact Real.one_le_rpow h hp0.le
      rw [min_eq_right h, Real.one_rpow, min_eq_right h']
  rwa [hmin] at ht

/-! ### Section 2: Auxiliary helpers for limit states and global minimality -/

private lemma exists_upper_bound_of_tendsto {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 c)) :
    ∃ M : ℝ, ∀ j : ℕ, f j ≤ M := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hf.eventually (Iio_mem_nhds (lt_add_one c)))
  have hfin : ∀ k : ℕ, ∃ B : ℝ, ∀ j < k, f j ≤ B := by
    intro k
    induction k with
    | zero => exact ⟨0, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (f k), fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact (hB j hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨B, hB⟩ := hfin N₀
  refine ⟨max (c + 1) B, fun j => ?_⟩
  by_cases hj : N₀ ≤ j
  · exact (hN₀ j hj).le.trans (le_max_left _ _)
  · exact (hB j (lt_of_not_ge hj)).trans (le_max_right _ _)

private lemma params_admissible_newton {N : ℕ} {p q₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2) (hq₀ : 2 * p ≤ q₀) :
    (Parameters.mk N 2 p q₀).IsAdmissible := by
  have hN1 : 1 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hp0 : 0 < p := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  refine ⟨hN1, by norm_num, hN2, ?_, ?_⟩
  · have heq : ((N : ℝ) + 2) / (N : ℝ) = 1 + 2 / (N : ℝ) := by field_simp [hNr.ne']
    linarith
  · have hlt : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < 2 * p := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact hlt.trans_le hq₀

private lemma abs_clamp_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    |max (-R) (min R t)| ≤ |t| ∧ |max (-R) (min R t)| ≤ R := by
  constructor
  · rcases le_total t R with htR | hRt
    · rw [min_eq_right htR]
      rcases le_total (-R) t with hnt | htn
      · rw [max_eq_right hnt]
      · rw [max_eq_left htn, abs_neg, abs_of_nonneg hR, abs_of_nonpos (by linarith)]
        linarith
    · rw [min_eq_left hRt, max_eq_right (by linarith : -R ≤ R), abs_of_nonneg hR,
        abs_of_nonneg (hR.trans hRt)]
      exact hRt
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma memLp_of_integrable_absPow {N : ℕ} {r : ℝ} {u : Profile N}
    (hr : 0 < r) (hmeas : AEStronglyMeasurable u (lebesgue N))
    (hint : Integrable (fun x : Space N => |u x| ^ r) (lebesgue N)) :
    MemLp u (ENNReal.ofReal r) (lebesgue N) := by
  refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).mp ?_
  simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using hint

private lemma memLp_two_of_integrable_sq {N : ℕ} {u : Profile N}
    (hmeas : AEStronglyMeasurable u (lebesgue N))
    (hint : Integrable (fun x : Space N => |u x| ^ (2 : ℕ)) (lebesgue N)) :
    MemLp u 2 (lebesgue N) := by
  have h1 : Integrable (fun x : Space N => |u x| ^ (2 : ℝ)) (lebesgue N) :=
    hint.congr (Eventually.of_forall fun x => (Real.rpow_two |u x|).symm)
  have h2 := memLp_of_integrable_absPow (r := 2) zero_lt_two hmeas h1
  simpa only [ENNReal.ofReal_ofNat] using h2

private lemma restoredEnergy_tendsto {N p α₀ C₀ D₀ : ℝ}
    {α_seq C_seq D_seq : ℕ → ℝ}
    (hN : 0 < N) (hp : 0 < p) (hα₀ : 0 < α₀) (hC₀ : 0 < C₀) (hD₀ : 0 < D₀)
    (hα : Tendsto α_seq atTop (𝓝 α₀))
    (hC : Tendsto C_seq atTop (𝓝 C₀))
    (hD : Tendsto D_seq atTop (𝓝 D₀)) :
    Tendsto (fun j => TfcTf000.Restoration.restoredEnergy N (α_seq j) p (C_seq j) (D_seq j))
      atTop (𝓝 (TfcTf000.Restoration.restoredEnergy N α₀ p C₀ D₀)) := by
  unfold TfcTf000.Restoration.restoredEnergy TfcTf000.Restoration.restoringRatio
  have hsum : Tendsto (fun j => N + α_seq j) atTop (𝓝 (N + α₀)) :=
    tendsto_const_nhds.add hα
  have hsum_ne : N + α₀ ≠ 0 := (add_pos hN hα₀).ne'
  have hpref : Tendsto (fun j => α_seq j / (N + α_seq j) * C_seq j) atTop
      (𝓝 (α₀ / (N + α₀) * C₀)) :=
    (hα.div hsum hsum_ne).mul hC
  have hbase : Tendsto (fun j => 2 * p * N * C_seq j / ((N + α_seq j) * D_seq j)) atTop
      (𝓝 (2 * p * N * C₀ / ((N + α₀) * D₀))) :=
    (tendsto_const_nhds.mul hC).div (hsum.mul hD) (mul_ne_zero hsum_ne hD₀.ne')
  have hbase_pos : 0 < 2 * p * N * C₀ / ((N + α₀) * D₀) := by positivity
  have hexp : Tendsto (fun j => N / α_seq j) atTop (𝓝 (N / α₀)) :=
    tendsto_const_nhds.div hα hα₀.ne'
  exact hpref.mul (hbase.rpow hexp (Or.inl hbase_pos.ne'))

private lemma finite_q_truncation_limit {N : ℕ} {p α₀ q₀ E₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) (hq₀ : 2 * p ≤ q₀)
    {α_seq q_seq : ℕ → ℝ}
    (hα_mem : ∀ j, α₀ ≤ α_seq j ∧ α_seq j ≤ 2)
    (hα_lim : Tendsto α_seq atTop (𝓝 2))
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_lim : Tendsto q_seq atTop (𝓝 q₀))
    {u_seq : ℕ → Profile N}
    (hu_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (u_seq j))
    (hE_lim : Tendsto (fun j => energy ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)) atTop (𝓝 E₀))
    {w : Profile N} (hw : IsPohozaevCompetitor ⟨N, 2, p, q₀⟩ w) :
    E₀ ≤ energy ⟨N, 2, p, q₀⟩ w := by
  have hadm₀ : (Parameters.mk N 2 p q₀).IsAdmissible :=
    params_admissible_newton hN hp_lo hp_hi hq₀
  have hNr : 0 < (N : ℝ) := hadm₀.N_pos_real
  have hp0 : 0 < p := hadm₀.p_pos
  have hq₀_pos : 0 < q₀ := hadm₀.q_pos
  have hw_adm : AdmissibleFunction ⟨N, 2, p, q₀⟩ w := hw.1
  have hw_nz : NonzeroAE w := hw.2.1
  obtain ⟨Q_hi, hQ_hi⟩ := exists_upper_bound_of_tendsto hq_lim
  have hQ_hi_pos : 0 < Q_hi := lt_of_lt_of_le (by linarith [hq_ge 0]) (hQ_hi 0)
  let trunc : ℕ → Profile N := fun n =>
    (Metric.ball (0 : Space N) (n : ℝ)).indicator fun x => max (-(n : ℝ)) (min (n : ℝ) (w x))
  have htrunc_meas : ∀ n : ℕ, AEStronglyMeasurable (trunc n) (lebesgue N) := fun n => by
    have hc : Continuous (fun t : ℝ => max (-(n : ℝ)) (min (n : ℝ) t)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact (hc.comp_aestronglyMeasurable hw_adm.1.aestronglyMeasurable).indicator measurableSet_ball
  have htrunc_le_w : ∀ (n : ℕ) (x : Space N), |trunc n x| ≤ |w x| := fun n x => by
    dsimp only [trunc]
    by_cases hx : x ∈ Metric.ball (0 : Space N) (n : ℝ)
    · rw [indicator_of_mem hx]
      exact (abs_clamp_le (Nat.cast_nonneg n) (w x)).1
    · rw [indicator_of_notMem hx, abs_zero]
      exact abs_nonneg _
  have htrunc_le_n : ∀ (n : ℕ) (x : Space N), |trunc n x| ≤ (n : ℝ) * ballIndicator N (n : ℝ) x :=
    fun n x => by
      dsimp only [trunc, ballIndicator]
      by_cases hx : x ∈ Metric.ball (0 : Space N) (n : ℝ)
      · rw [indicator_of_mem hx, indicator_of_mem hx, mul_one]
        exact (abs_clamp_le (Nat.cast_nonneg n) (w x)).2
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, abs_zero, mul_zero]
  have htrunc_adm : ∀ (n : ℕ) (α q : ℝ), AdmissibleFunction ⟨N, α, p, q⟩ (trunc n) := fun n α q => by
    refine ⟨((ballIndicator_memLp N 2 (n : ℝ)).const_mul (n : ℝ)).mono' (htrunc_meas n)
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using htrunc_le_n n x),
      ((ballIndicator_memLp N (ENNReal.ofReal q) (n : ℝ)).const_mul (n : ℝ)).mono' (htrunc_meas n)
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using htrunc_le_n n x)⟩
  have htrunc_pt : ∀ x : Space N, Tendsto (fun n : ℕ => trunc n x) atTop (𝓝 (w x)) := fun x => by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max ‖x‖ |w x|)
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn => ?_
    have hn_gt : max ‖x‖ |w x| < (n : ℝ) := hN₀.trans_le (by exact_mod_cast hn)
    have hx_ball : x ∈ Metric.ball (0 : Space N) (n : ℝ) := by
      simpa only [Metric.mem_ball, dist_zero_right] using (le_max_left _ _).trans_lt hn_gt
    have hw_abs : |w x| < (n : ℝ) := (le_max_right _ _).trans_lt hn_gt
    have hw_bounds := abs_lt.mp hw_abs
    dsimp only [trunc]
    rw [indicator_of_mem hx_ball, min_eq_right hw_bounds.2.le, max_eq_right hw_bounds.1.le]
  -- Step A: as n → ∞, massL2, localLq q₀, and interaction at (2, q₀) converge to those of w
  have hmass_n : Tendsto (fun n : ℕ => massL2 (trunc n)) atTop (𝓝 (massL2 w)) := by
    unfold massL2
    refine tendsto_integral_of_dominated_convergence (fun x => |w x| ^ (2 : ℕ))
      (fun n => ((htrunc_meas n).norm.pow 2)) hw_adm.massL2_integrable
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (htrunc_le_w n x) 2)
      (Eventually.of_forall fun x => ((htrunc_pt x).abs.pow 2))
  have hlq_n : Tendsto (fun n : ℕ => localLq q₀ (trunc n)) atTop (𝓝 (localLq q₀ w)) := by
    unfold localLq absPow
    refine tendsto_integral_of_dominated_convergence (fun x => |w x| ^ q₀)
      (fun n => (Real.continuous_rpow_const hq₀_pos.le).comp_aestronglyMeasurable
        (htrunc_meas n).norm)
      (hw_adm.localLq_integrable hq₀_pos)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (htrunc_le_w n x) hq₀_pos.le)
      (Eventually.of_forall fun x =>
        ((Real.continuous_rpow_const hq₀_pos.le).tendsto |w x|).comp (htrunc_pt x).abs)
  have hC_n : Tendsto (fun n : ℕ => localEnergy ⟨N, 2, p, q₀⟩ (trunc n)) atTop
      (𝓝 (localEnergy ⟨N, 2, p, q₀⟩ w)) := by
    unfold localEnergy
    exact (hmass_n.div_const 2).add (hlq_n.div_const q₀)
  have hD_n : Tendsto (fun n : ℕ => interaction ⟨N, 2, p, q₀⟩ (trunc n)) atTop
      (𝓝 (interaction ⟨N, 2, p, q₀⟩ w)) := by
    simp_rw [(htrunc_adm _ 2 q₀).interaction_eq_coulomb hadm₀,
      hw_adm.interaction_eq_coulomb hadm₀]
    let hk : Measurable (fun z : Space N × Space N => rieszKernel N 2 (z.1 - z.2)) :=
      (rieszKernel_measurable N 2).comp (measurable_fst.sub measurable_snd)
    refine tendsto_integral_of_dominated_convergence
      (fun z : Space N × Space N => absPow p w z.1 * (rieszKernel N 2 (z.1 - z.2) * absPow p w z.2))
      (fun n => by
        have hρm : AEStronglyMeasurable (absPow p (trunc n)) (lebesgue N) := by
          change AEStronglyMeasurable (fun x => |trunc n x| ^ p) (lebesgue N)
          exact (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable (htrunc_meas n).norm
        exact hρm.comp_fst.mul (hk.aestronglyMeasurable.mul hρm.comp_snd))
      (hw_adm.coulomb_integrable hadm₀)
      (fun n => Eventually.of_forall fun z => by
        have hk_nn : 0 ≤ rieszKernel N 2 (z.1 - z.2) :=
          rieszKernel_nonneg hadm₀.alpha_pos hadm₀.alpha_lt_N _
        have h1 : absPow p (trunc n) z.1 ≤ absPow p w z.1 :=
          Real.rpow_le_rpow (abs_nonneg _) (htrunc_le_w n z.1) hp0.le
        have h2 : absPow p (trunc n) z.2 ≤ absPow p w z.2 :=
          Real.rpow_le_rpow (abs_nonneg _) (htrunc_le_w n z.2) hp0.le
        have hnn : 0 ≤ absPow p (trunc n) z.1 * (rieszKernel N 2 (z.1 - z.2) * absPow p (trunc n) z.2) :=
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (mul_nonneg hk_nn (Real.rpow_nonneg (abs_nonneg _) _))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hk_nn)
          (mul_nonneg hk_nn (Real.rpow_nonneg (abs_nonneg _) _))
          (Real.rpow_nonneg (abs_nonneg _) _))
      (Eventually.of_forall fun z => by
        have h1 : Tendsto (fun n : ℕ => absPow p (trunc n) z.1) atTop (𝓝 (absPow p w z.1)) :=
          ((Real.continuous_rpow_const hp0.le).tendsto |w z.1|).comp (htrunc_pt z.1).abs
        have h2 : Tendsto (fun n : ℕ => absPow p (trunc n) z.2) atTop (𝓝 (absPow p w z.2)) :=
          ((Real.continuous_rpow_const hp0.le).tendsto |w z.2|).comp (htrunc_pt z.2).abs
        exact h1.mul (tendsto_const_nhds.mul h2))
  -- Step B: for each n with NonzeroAE (trunc n), pass j → ∞
  obtain ⟨C_3, hC3_pos, h3reg⟩ := riesz_three_region_bound hN hα₀ hα₀2 (β := (N : ℝ) + 1) (by linarith)
  have hstep_n : ∀ n : ℕ, NonzeroAE (trunc n) →
      E₀ ≤ TfcTf000.Restoration.restoredEnergy (N : ℝ) 2 p
        (localEnergy ⟨N, 2, p, q₀⟩ (trunc n)) (interaction ⟨N, 2, p, q₀⟩ (trunc n)) := by
    intro n hnz_n
    -- localLq (q_seq j) (trunc n) → localLq q₀ (trunc n)
    have hlq_j : Tendsto (fun j => localLq (q_seq j) (trunc n)) atTop (𝓝 (localLq q₀ (trunc n))) := by
      let M_n : ℝ := max (n : ℝ) 1
      have hMn_ge1 : 1 ≤ M_n := le_max_right _ _
      have hdom_int : Integrable (fun x : Space N => M_n ^ Q_hi * ballIndicator N (n : ℝ) x) (lebesgue N) := by
        have hb1 : Integrable (ballIndicator N (n : ℝ)) (lebesgue N) :=
          memLp_one_iff_integrable.mp (ballIndicator_memLp N 1 (n : ℝ))
        exact hb1.const_mul (M_n ^ Q_hi)
      unfold localLq absPow
      refine tendsto_integral_of_dominated_convergence
        (fun x => M_n ^ Q_hi * ballIndicator N (n : ℝ) x)
        (fun j => (Real.continuous_rpow_const (show 0 ≤ q_seq j by linarith [hq_ge j])).comp_aestronglyMeasurable
          (htrunc_meas n).norm)
        hdom_int
        (fun j => Eventually.of_forall fun x => by
          have hqj_pos : 0 < q_seq j := by linarith [hq_ge j]
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          by_cases hx : x ∈ Metric.ball (0 : Space N) (n : ℝ)
          · have hle_Mn : |trunc n x| ≤ M_n := by
              have h1 := htrunc_le_n n x
              simp only [ballIndicator, indicator_of_mem hx, mul_one] at h1
              exact h1.trans (le_max_left _ _)
            simp only [ballIndicator, indicator_of_mem hx, mul_one]
            calc
              |trunc n x| ^ q_seq j ≤ M_n ^ q_seq j :=
                Real.rpow_le_rpow (abs_nonneg _) hle_Mn hqj_pos.le
              _ ≤ M_n ^ Q_hi := Real.rpow_le_rpow_of_exponent_le hMn_ge1 (hQ_hi j)
          · have hz : trunc n x = 0 := by simp [trunc, hx]
            simp [hz, ballIndicator, hx, Real.zero_rpow hqj_pos.ne'])
        (Eventually.of_forall fun x => by
          by_cases hx0 : trunc n x = 0
          · refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
            have hqj_pos : 0 < q_seq j := by linarith [hq_ge j]
            simp [hx0, Real.zero_rpow hqj_pos.ne', Real.zero_rpow hq₀_pos.ne']
          · exact (continuousAt_const.rpow continuousAt_id
              (Or.inl (abs_pos.mpr hx0).ne')).tendsto.comp hq_lim)
    have hC_j : Tendsto (fun j => localEnergy ⟨N, α_seq j, p, q_seq j⟩ (trunc n)) atTop
        (𝓝 (localEnergy ⟨N, 2, p, q₀⟩ (trunc n))) := by
      unfold localEnergy
      exact tendsto_const_nhds.add (hlq_j.div hq_lim hq₀_pos.ne')
    -- interaction ⟨N, α_seq j, p, q_seq j⟩ (trunc n) → interaction ⟨N, 2, p, q₀⟩ (trunc n)
    let f : Space N → ℝ := absPow p (trunc n)
    have hf_meas : AEStronglyMeasurable f (lebesgue N) := by
      change AEStronglyMeasurable (fun x => |trunc n x| ^ p) (lebesgue N)
      exact (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable (htrunc_meas n).norm
    let C_n : ℝ := (n : ℝ) ^ p * (1 + (n : ℝ)) ^ ((N : ℝ) + 1)
    have hCn_nn : 0 ≤ C_n := by dsimp only [C_n]; positivity
    have hf_bd : ∀ y : Space N, |f y| ≤ C_n * decay ((N : ℝ) + 1) y := fun y => by
      dsimp only [f, absPow]
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      by_cases hy : y ∈ Metric.ball (0 : Space N) (n : ℝ)
      · have hyn : ‖y‖ < (n : ℝ) := by simpa only [Metric.mem_ball, dist_zero_right] using hy
        have hle_n : |trunc n y| ≤ (n : ℝ) := by
          have h1 := htrunc_le_n n y
          simpa only [ballIndicator, indicator_of_mem hy, mul_one] using h1
        have hpow_le : |trunc n y| ^ p ≤ (n : ℝ) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hle_n hp0.le
        have hdec : (1 + (n : ℝ)) ^ (-((N : ℝ) + 1)) ≤ decay ((N : ℝ) + 1) y :=
          Real.rpow_le_rpow_of_nonpos (bracket_pos y) (by linarith) (by linarith)
        have h1le : 1 ≤ (1 + (n : ℝ)) ^ ((N : ℝ) + 1) * decay ((N : ℝ) + 1) y := by
          have hmul := mul_le_mul_of_nonneg_left hdec
            (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ)) ((N : ℝ) + 1))
          rwa [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (n : ℝ)), add_neg_cancel,
            Real.rpow_zero] at hmul
        calc
          |trunc n y| ^ p ≤ (n : ℝ) ^ p * 1 := by linarith
          _ ≤ (n : ℝ) ^ p * ((1 + (n : ℝ)) ^ ((N : ℝ) + 1) * decay ((N : ℝ) + 1) y) :=
                mul_le_mul_of_nonneg_left h1le (Real.rpow_nonneg (Nat.cast_nonneg n) p)
          _ = C_n * decay ((N : ℝ) + 1) y := by dsimp only [C_n]; ring
      · have hz : trunc n y = 0 := by simp [trunc, hy]
        rw [hz, abs_zero, Real.zero_rpow hp0.ne']
        exact mul_nonneg hCn_nn (decay_nonneg _ y)
    have hD_j : Tendsto (fun j => interaction ⟨N, α_seq j, p, q_seq j⟩ (trunc n)) atTop
        (𝓝 (interaction ⟨N, 2, p, q₀⟩ (trunc n))) := by
      have hdom_int : Integrable (fun x : Space N =>
          (C_3 * C_n * (n : ℝ) ^ p) * ballIndicator N (n : ℝ) x) (lebesgue N) := by
        have hb1 : Integrable (ballIndicator N (n : ℝ)) (lebesgue N) :=
          memLp_one_iff_integrable.mp (ballIndicator_memLp N 1 (n : ℝ))
        exact hb1.const_mul _
      unfold interaction
      refine tendsto_integral_of_dominated_convergence
        (fun x => (C_3 * C_n * (n : ℝ) ^ p) * ballIndicator N (n : ℝ) x)
        (fun j => by
          have hcont_pot : Continuous (potential ⟨N, α_seq j, p, q_seq j⟩ (trunc n)) :=
            riesz_potential_continuous hN hα₀ hα₀2 (hα_mem j).1 (hα_mem j).2
              (by linarith : (N : ℝ) < (N : ℝ) + 1) hCn_nn hf_meas hf_bd
          exact hcont_pot.aestronglyMeasurable.mul hf_meas)
        hdom_int
        (fun j => Eventually.of_forall fun x => by
          have hpot_bd := (h3reg (α_seq j) (hα_mem j).1 (hα_mem j).2 C_n hCn_nn f hf_meas hf_bd x).2
          have hN2_nn : 0 ≤ (N : ℝ) - 2 := by
            have : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
            linarith
          have hpot_le : |potential ⟨N, α_seq j, p, q_seq j⟩ (trunc n) x| ≤ C_3 * C_n :=
            hpot_bd.trans (by
              calc C_3 * C_n * decay ((N : ℝ) - 2) x ≤ C_3 * C_n * 1 :=
                    mul_le_mul_of_nonneg_left (decay_le_one hN2_nn x) (mul_nonneg hC3_pos.le hCn_nn)
                _ = C_3 * C_n := mul_one _)
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hx : x ∈ Metric.ball (0 : Space N) (n : ℝ)
          · have hle_n : |trunc n x| ≤ (n : ℝ) := by
              have h1 := htrunc_le_n n x
              simpa only [ballIndicator, indicator_of_mem hx, mul_one] using h1
            have hf_le : |absPow p (trunc n) x| ≤ (n : ℝ) ^ p := by
              unfold absPow
              rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
              exact Real.rpow_le_rpow (abs_nonneg _) hle_n hp0.le
            simp only [ballIndicator, indicator_of_mem hx, mul_one]
            exact mul_le_mul hpot_le hf_le (abs_nonneg _) (mul_nonneg hC3_pos.le hCn_nn)
          · have hz : trunc n x = 0 := by simp [trunc, hx]
            simp [absPow, hz, ballIndicator, hx, Real.zero_rpow hp0.ne'])
        (Eventually.of_forall fun x => by
          have hpot_tend : Tendsto (fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (trunc n) x) atTop
              (𝓝 (potential ⟨N, 2, p, q₀⟩ (trunc n) x)) :=
            riesz_potential_pass hN hα₀ hα₀2 (by linarith : (N : ℝ) < (N : ℝ) + 1) hCn_nn
              hα_mem hα_lim (f_seq := fun _ => f) (fun _ => hf_meas) (fun _ => hf_bd)
              (Eventually.of_forall fun _ => tendsto_const_nhds) x
          exact hpot_tend.mul tendsto_const_nhds)
    have hrest_j := restoredEnergy_tendsto hNr hp0 zero_lt_two
      ((htrunc_adm n 2 q₀).localEnergy_pos hadm₀ hnz_n)
      ((htrunc_adm n 2 q₀).interaction_pos hadm₀ hnz_n) hα_lim hC_j hD_j
    exact le_of_tendsto_of_tendsto hE_lim hrest_j
      (Eventually.of_forall fun j => (hu_gs j).le_restored_energy (htrunc_adm n _ _) hnz_n)
  -- Step C: eventually NonzeroAE (trunc n), pass n → ∞
  have hmass_w_pos : 0 < massL2 w := hw_adm.massL2_pos hw_nz
  have hev_nz : ∀ᶠ n in atTop, NonzeroAE (trunc n) := by
    filter_upwards [hmass_n.eventually (Ioi_mem_nhds hmass_w_pos)] with n hn
    intro hz
    have h0 : massL2 (trunc n) = 0 := by
      unfold massL2
      have hae : (fun x : Space N => |trunc n x| ^ (2 : ℕ)) =ᵐ[lebesgue N] fun _ => (0 : ℝ) := by
        filter_upwards [hz] with x hx
        simp [hx]
      rw [integral_congr_ae hae, integral_zero]
    linarith [hn]
  have hrest_n := restoredEnergy_tendsto hNr hp0 zero_lt_two
    (hw_adm.localEnergy_pos hadm₀ hw_nz) (hw_adm.interaction_pos hadm₀ hw_nz)
    (tendsto_const_nhds (x := (2 : ℝ))) hC_n hD_n
  have hle_rest : E₀ ≤ TfcTf000.Restoration.restoredEnergy (N : ℝ) 2 p
      (localEnergy ⟨N, 2, p, q₀⟩ w) (interaction ⟨N, 2, p, q₀⟩ w) := by
    refine ge_of_tendsto hrest_n ?_
    filter_upwards [hev_nz] with n hn
    exact hstep_n n hn
  rwa [hw.restoredEnergy_eq_energy hadm₀] at hle_rest

/-! ### Section 3: Finite-q Newton ground-state recovery and common limit -/

private lemma finite_q_moment_limits {N : ℕ} {p σ q₀ M_V M_u C_ρ C_u : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hσ0 : 0 < σ) (hβ : (N : ℝ) + 2 < σ * (p / (2 - p))) (hq₀ : 2 * p ≤ q₀)
    (hMV_pos : 0 < M_V)
    {α_seq q_seq : ℕ → ℝ}
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_lim : Tendsto q_seq atTop (𝓝 q₀))
    {u_seq : ℕ → Profile N} {V₀ : Space N → ℝ}
    (hV₀_cont : Continuous V₀)
    (hV₀_fun : potential ⟨N, 2, p, q₀⟩ (fun x => invG p q₀ (V₀ x)) = V₀)
    (hV_cont : ∀ j, Continuous (potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)))
    (hV_bd : ∀ j x, 0 < potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j) x ∧
      potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j) x ≤ M_V)
    (hu_bd : ∀ j x, 0 < invG p (q_seq j) (potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j) x) ∧
      invG p (q_seq j) (potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j) x) ≤ M_u)
    (hu_ae : ∀ j, u_seq j =ᵐ[lebesgue N] fun x =>
      invG p (q_seq j) (potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j) x))
    (hρ_ae : ∀ j, absPow p (u_seq j) =ᵐ[lebesgue N] fun x =>
      reactF p (q_seq j) (potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j) x))
    (hρ_env : ∀ j x, reactF p (q_seq j) (potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j) x) ≤
      C_ρ * decay (σ * (p / (2 - p))) x)
    (hu_env : ∀ j x, (invG p (q_seq j) (potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j) x)) ^ (2 : ℕ) ≤
      C_u * decay (2 * σ / (2 - p)) x)
    (hpt : ∀ x : Space N,
      Tendsto (fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j) x) atTop (𝓝 (V₀ x))) :
    let u₀ : Profile N := fun x => invG p q₀ (V₀ x)
    AdmissibleFunction ⟨N, 2, p, q₀⟩ u₀ ∧
    Tendsto (fun j => massL2 (u_seq j)) atTop (𝓝 (massL2 u₀)) ∧
    Tendsto (fun j => localLq (q_seq j) (u_seq j)) atTop (𝓝 (localLq q₀ u₀)) ∧
    Tendsto (fun j => interaction ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)) atTop
      (𝓝 (interaction ⟨N, 2, p, q₀⟩ u₀)) := by
  dsimp only
  have hadm₀ : (Parameters.mk N 2 p q₀).IsAdmissible :=
    params_admissible_newton hN hp_lo hp_hi hq₀
  have hp1 : 1 < p := hadm₀.p_gt_one
  have hp0 : 0 < p := hadm₀.p_pos
  have ha : 0 < 2 - p := sub_pos.mpr hp_hi
  have hpq₀ : p < q₀ := hadm₀.q_gt_p
  have hq₀_pos : 0 < q₀ := hadm₀.q_pos
  have hq₀_gt2 : 2 < q₀ := hadm₀.q_gt_two
  have hpq : ∀ j, p < q_seq j := fun j => by linarith [hq_ge j]
  let β : ℝ := σ * (p / (2 - p))
  have hβ_gtN : (N : ℝ) < β := by dsimp only [β]; linarith
  have h2σ_gtN : (N : ℝ) < 2 * σ / (2 - p) := by
    have hlt : β < 2 * σ / (2 - p) := by
      dsimp only [β]
      rw [mul_div_assoc', div_lt_div_iff_of_pos_right ha]
      nlinarith
    exact hβ_gtN.trans hlt
  let V_u : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)
  let u₀ : Profile N := fun x => invG p q₀ (V₀ x)
  have hu₀_cont : Continuous u₀ := (invG_continuous hp_hi hpq₀).comp hV₀_cont
  have hu₀_nn : ∀ x : Space N, 0 ≤ u₀ x := fun x => invG_nonneg hp_hi hpq₀ (V₀ x)
  have hu_pt : ∀ x : Space N, Tendsto (fun j => invG p (q_seq j) (V_u j x)) atTop (𝓝 (u₀ x)) :=
    fun x => invG_tendsto_finite hp1 hp_hi hq₀ hq_ge hq_lim (fun j => (hV_bd j x).1.le) (hpt x)
  have hf_pt : ∀ x : Space N,
      Tendsto (fun j => reactF p (q_seq j) (V_u j x)) atTop (𝓝 (absPow p u₀ x)) := fun x => by
    have h1 := reactF_tendsto_finite hp1 hp_hi hq₀ hq_ge hq_lim (fun j => (hV_bd j x).1.le) (hpt x)
    have heq : reactF p q₀ (V₀ x) = absPow p u₀ x := by
      unfold reactF absPow u₀
      rw [abs_of_nonneg (invG_nonneg hp_hi hpq₀ (V₀ x))]
    rwa [heq] at h1
  have h2σ_int : Integrable (fun x : Space N => C_u * decay (2 * σ / (2 - p)) x) (lebesgue N) :=
    (decay_integrable h2σ_gtN).const_mul C_u
  have hu₀_sq_le : ∀ x : Space N, |u₀ x| ^ (2 : ℕ) ≤ C_u * decay (2 * σ / (2 - p)) x := fun x => by
    rw [abs_of_nonneg (hu₀_nn x)]
    exact le_of_tendsto ((hu_pt x).pow 2) (Eventually.of_forall fun j => hu_env j x)
  have hmass_lim : Tendsto (fun j => massL2 (u_seq j)) atTop (𝓝 (massL2 u₀)) := by
    have hcongr : ∀ j, massL2 (u_seq j) =
        ∫ x : Space N, (invG p (q_seq j) (V_u j x)) ^ (2 : ℕ) ∂lebesgue N := fun j => by
      rw [massL2_congr_ae (hu_ae j)]
      unfold massL2
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [V_u]
      rw [abs_of_nonneg (hu_bd j x).1.le]
    have hu₀_mass : massL2 u₀ = ∫ x : Space N, (u₀ x) ^ (2 : ℕ) ∂lebesgue N := by
      unfold massL2
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [abs_of_nonneg (hu₀_nn x)]
    simp_rw [hcongr]
    rw [hu₀_mass]
    refine tendsto_integral_of_dominated_convergence
      (fun x => C_u * decay (2 * σ / (2 - p)) x)
      (fun j => (((invG_continuous hp_hi (hpq j)).comp (hV_cont j)).pow 2).aestronglyMeasurable)
      h2σ_int
      (fun j => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hu_env j x)
      (Eventually.of_forall fun x => (hu_pt x).pow 2)
  obtain ⟨Q_hi, hQ_hi⟩ := exists_upper_bound_of_tendsto hq_lim
  let M_u1 : ℝ := max M_u 1
  have hMu1_ge1 : 1 ≤ M_u1 := le_max_right _ _
  have hMu_le_Mu1 : M_u ≤ M_u1 := le_max_left _ _
  have hq_pow_dom : ∀ (s q : ℝ), 0 ≤ s → s ≤ M_u → 2 ≤ q → q ≤ Q_hi →
      s ^ q ≤ M_u1 ^ (Q_hi - 2) * s ^ (2 : ℕ) := fun s q hs hsM hq2 hqQ => by
    rcases hs.eq_or_lt with rfl | hs_pos
    · rw [Real.zero_rpow (by linarith), zero_pow (by decide), mul_zero]
    · have hsplit : s ^ q = s ^ (q - 2) * s ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs_pos]
        congr 1; ring
      rw [hsplit]
      have h1 : s ^ (q - 2) ≤ M_u1 ^ (q - 2) :=
        Real.rpow_le_rpow hs_pos.le (hsM.trans hMu_le_Mu1) (by linarith)
      have h2 : M_u1 ^ (q - 2) ≤ M_u1 ^ (Q_hi - 2) :=
        Real.rpow_le_rpow_of_exponent_le hMu1_ge1 (by linarith)
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg s)
  have hlq_lim : Tendsto (fun j => localLq (q_seq j) (u_seq j)) atTop (𝓝 (localLq q₀ u₀)) := by
    have hcongr : ∀ j, localLq (q_seq j) (u_seq j) =
        ∫ x : Space N, (invG p (q_seq j) (V_u j x)) ^ (q_seq j) ∂lebesgue N := fun j => by
      rw [localLq_congr_ae (hu_ae j)]
      unfold localLq absPow
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [V_u]
      rw [abs_of_nonneg (hu_bd j x).1.le]
    have hu₀_lq : localLq q₀ u₀ = ∫ x : Space N, (u₀ x) ^ q₀ ∂lebesgue N := by
      unfold localLq absPow
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [abs_of_nonneg (hu₀_nn x)]
    simp_rw [hcongr]
    rw [hu₀_lq]
    refine tendsto_integral_of_dominated_convergence
      (fun x => M_u1 ^ (Q_hi - 2) * (C_u * decay (2 * σ / (2 - p)) x))
      (fun j => (((invG_continuous hp_hi (hpq j)).comp (hV_cont j)).rpow_const
        (fun _ => Or.inr (show 0 ≤ q_seq j by linarith [hq_ge j]))).aestronglyMeasurable)
      (h2σ_int.const_mul _)
      (fun j => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hu_bd j x).1.le _)]
        have h1 := hq_pow_dom (invG p (q_seq j) (V_u j x)) (q_seq j)
          (hu_bd j x).1.le (hu_bd j x).2 (by linarith [hq_ge j]) (hQ_hi j)
        exact h1.trans (mul_le_mul_of_nonneg_left (hu_env j x)
          (Real.rpow_nonneg (zero_le_one.trans hMu1_ge1) _)))
      (Eventually.of_forall fun x => by
        rcases (hu₀_nn x).eq_or_lt with hx0 | hx_pos
        · rw [← hx0, Real.zero_rpow hq₀_pos.ne']
          refine squeeze_zero (fun j => Real.rpow_nonneg (hu_bd j x).1.le _)
            (fun j => hq_pow_dom (invG p (q_seq j) (V_u j x)) (q_seq j)
              (hu_bd j x).1.le (hu_bd j x).2 (by linarith [hq_ge j]) (hQ_hi j)) ?_
          have hsq0 : Tendsto (fun j => (invG p (q_seq j) (V_u j x)) ^ (2 : ℕ)) atTop (𝓝 0) := by
            simpa only [← hx0, zero_pow (by decide : (2 : ℕ) ≠ 0)] using (hu_pt x).pow 2
          simpa only [mul_zero] using hsq0.const_mul (M_u1 ^ (Q_hi - 2))
        · exact (hu_pt x).rpow hq_lim (Or.inl hx_pos.ne'))
  have hD_lim : Tendsto (fun j => interaction ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)) atTop
      (𝓝 (interaction ⟨N, 2, p, q₀⟩ u₀)) := by
    have hcongr : ∀ j, interaction ⟨N, α_seq j, p, q_seq j⟩ (u_seq j) =
        ∫ x : Space N, V_u j x * reactF p (q_seq j) (V_u j x) ∂lebesgue N := fun j => by
      unfold interaction
      refine integral_congr_ae ?_
      filter_upwards [hρ_ae j] with x hx
      dsimp only [V_u]
      rw [hx]
    have hu₀_D : interaction ⟨N, 2, p, q₀⟩ u₀ = ∫ x : Space N, V₀ x * absPow p u₀ x ∂lebesgue N := by
      unfold interaction
      rw [hV₀_fun]
    simp_rw [hcongr]
    rw [hu₀_D]
    refine tendsto_integral_of_dominated_convergence
      (fun x => M_V * (C_ρ * decay β x))
      (fun j => (hV_cont j).aestronglyMeasurable.mul
        ((reactF_continuous hp0 hp_hi (hpq j)).comp (hV_cont j)).aestronglyMeasurable)
      (((decay_integrable hβ_gtN).const_mul C_ρ).const_mul M_V)
      (fun j => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV_bd j x).1.le,
          abs_of_nonneg (reactF_nonneg hp_hi (hpq j) (V_u j x))]
        exact mul_le_mul (hV_bd j x).2 (hρ_env j x)
          (reactF_nonneg hp_hi (hpq j) (V_u j x)) hMV_pos.le)
      (Eventually.of_forall fun x => (hpt x).mul (hf_pt x))
  have hu₀_adm : AdmissibleFunction ⟨N, 2, p, q₀⟩ u₀ := by
    refine ⟨memLp_two_of_integrable_sq hu₀_cont.aestronglyMeasurable
        (h2σ_int.mono' (hu₀_cont.norm.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact hu₀_sq_le x)),
      memLp_of_integrable_absPow hq₀_pos hu₀_cont.aestronglyMeasurable ?_⟩
    have hu₀_le_Mu : ∀ x : Space N, u₀ x ≤ M_u := fun x =>
      le_of_tendsto (hu_pt x) (Eventually.of_forall fun j => (hu_bd j x).2)
    have hq₀_le_Q : q₀ ≤ Q_hi := le_of_tendsto hq_lim (Eventually.of_forall hQ_hi)
    refine (h2σ_int.const_mul (M_u1 ^ (Q_hi - 2))).mono'
      ((Real.continuous_rpow_const hq₀_pos.le).comp hu₀_cont.abs).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg (hu₀_nn x)]
        have h1 := hq_pow_dom (u₀ x) q₀ (hu₀_nn x) (hu₀_le_Mu x) hq₀_gt2.le hq₀_le_Q
        have h2 := hu₀_sq_le x
        rw [abs_of_nonneg (hu₀_nn x)] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (zero_le_one.trans hMu1_ge1) _)))
  exact ⟨hu₀_adm, hmass_lim, hlq_lim, hD_lim⟩

theorem finite_q_single_limit {N : ℕ} {p α₀ σ q₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2)
    (hσ0 : 0 < σ) (hσm : σ < (N : ℝ) - 2)
    (hβ : (N : ℝ) + 2 < σ * (p / (2 - p)))
    (hq₀ : 2 * p ≤ q₀)
    {α_seq q_seq : ℕ → ℝ}
    (hα_mem : ∀ j, α₀ ≤ α_seq j ∧ α_seq j ≤ 2)
    (hα_lim : Tendsto α_seq atTop (𝓝 2))
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_lim : Tendsto q_seq atTop (𝓝 q₀))
    {u_seq : ℕ → Profile N}
    (hu_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (u_seq j))
    (hu_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (u_seq j)) :
    let V_u : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)
    ∃ (φ : ℕ → ℕ) (u₀ : Profile N),
      StrictMono φ ∧
      IsGroundState ⟨N, 2, p, q₀⟩ u₀ ∧
      Nonempty (TfcTf000.RadialBoundary.WeakRadialWitness u₀) ∧
      let V₀ := potential ⟨N, 2, p, q₀⟩ u₀
      Continuous V₀ ∧
      (∀ x : Space N, 0 < V₀ x) ∧
      u₀ = (fun x => invG p q₀ (V₀ x)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
        (1 + ‖x‖) ^ σ * |V_u (φ j) x - V₀ x| < ε) ∧
      (∀ x : Space N, Tendsto (fun j => V_u (φ j) x) atTop (𝓝 (V₀ x))) := by
  dsimp only
  have hadm₀ : (Parameters.mk N 2 p q₀).IsAdmissible :=
    params_admissible_newton hN hp_lo hp_hi hq₀
  have hp1 : 1 < p := hadm₀.p_gt_one
  have hp0 : 0 < p := hadm₀.p_pos
  have hpq₀ : p < q₀ := hadm₀.q_gt_p
  have hq₀_pos : 0 < q₀ := hadm₀.q_pos
  have hpq : ∀ j, p < q_seq j := fun j => by linarith [hq_ge j]
  let β : ℝ := σ * (p / (2 - p))
  have hβ_gtN : (N : ℝ) < β := by dsimp only [β]; linarith
  obtain ⟨c_mom, _, hc_mom, _, hmom⟩ := uniform_moments hN hp_lo hp_hi hα₀ hα₀2
  obtain ⟨M_V, M_u, _, _, C_ρ, C_u,
    hMV_pos, _, _, _, hCρ_pos, _, henv⟩ :=
    uniform_ground_envelopes hN hp_lo hp_hi hα₀ hα₀2 hσ0 hσm
  let V_u : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)
  let f_seq : ℕ → Space N → ℝ := fun j x => reactF p (q_seq j) (V_u j x)
  have hE_all := fun j => henv (α_seq j) (q_seq j) (hα_mem j).1 (hα_mem j).2 (hq_ge j)
    (u_seq j) (hu_gs j) (hu_rad j)
  have hf_meas : ∀ j, AEStronglyMeasurable (f_seq j) (lebesgue N) := fun j =>
    ((reactF_continuous hp0 hp_hi (hpq j)).comp (hE_all j).1).aestronglyMeasurable
  have hf_rad : ∀ j x y, ‖x‖ = ‖y‖ → f_seq j x = f_seq j y := fun j x y hxy => by
    dsimp only [f_seq, V_u]
    rw [(hE_all j).2.1 x y hxy]
  have hf_bd : ∀ j y, |f_seq j y| ≤ C_ρ * decay β y := fun j y => by
    rw [abs_of_nonneg ((hE_all j).2.2.2.2.1 y).1.le]
    exact (hE_all j).2.2.2.2.2.2.2.2.2.1 y
  obtain ⟨_, φ, V₀, _, hφ_mono, hV₀_cont, hV₀_rad, _, _, _, _, _, hX_ev, _, hpt_tend⟩ :=
    riesz_weighted_compactness hN hα₀ hα₀2 hσ0 hσm hβ_gtN hCρ_pos.le
      α_seq hα_mem f_seq hf_meas hf_rad hf_bd
  have hV_eq_dp : ∀ j x, V_u j x = TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (f_seq j) x :=
    fun j x => (hE_all j).2.2.2.2.2.2.2.1 x
  have hX_ev' : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
      (1 + ‖x‖) ^ σ * |V_u (φ j) x - V₀ x| < ε := by
    intro ε hε
    filter_upwards [hX_ev ε hε] with j hj x
    rw [hV_eq_dp (φ j) x]
    exact hj x
  have hpt_tend' : ∀ x : Space N, Tendsto (fun j => V_u (φ j) x) atTop (𝓝 (V₀ x)) := fun x =>
    (hpt_tend x).congr fun j => (hV_eq_dp (φ j) x).symm
  have hV₀_nn : ∀ x : Space N, 0 ≤ V₀ x := fun x =>
    ge_of_tendsto (hpt_tend' x) (Eventually.of_forall fun j => ((hE_all (φ j)).2.2.1 x).1.le)
  let u₀ : Profile N := fun x => invG p q₀ (V₀ x)
  have hu₀_nn : ∀ x : Space N, 0 ≤ u₀ x := fun x => invG_nonneg hp_hi hpq₀ (V₀ x)
  have hαφ_lim : Tendsto (fun j => α_seq (φ j)) atTop (𝓝 2) := hα_lim.comp hφ_mono.tendsto_atTop
  have hqφ_lim : Tendsto (fun j => q_seq (φ j)) atTop (𝓝 q₀) := hq_lim.comp hφ_mono.tendsto_atTop
  have hu_pt : ∀ x : Space N,
      Tendsto (fun j => invG p (q_seq (φ j)) (V_u (φ j) x)) atTop (𝓝 (u₀ x)) := fun x =>
    invG_tendsto_finite hp1 hp_hi hq₀ (fun j => hq_ge (φ j)) hqφ_lim
      (fun j => ((hE_all (φ j)).2.2.1 x).1.le) (hpt_tend' x)
  have hf_pt : ∀ x : Space N,
      Tendsto (fun j => f_seq (φ j) x) atTop (𝓝 (absPow p u₀ x)) := fun x => by
    have h1 := reactF_tendsto_finite hp1 hp_hi hq₀ (fun j => hq_ge (φ j)) hqφ_lim
      (fun j => ((hE_all (φ j)).2.2.1 x).1.le) (hpt_tend' x)
    have heq : reactF p q₀ (V₀ x) = absPow p u₀ x := by
      unfold reactF absPow u₀
      rw [abs_of_nonneg (invG_nonneg hp_hi hpq₀ (V₀ x))]
    rwa [heq] at h1
  have hV₀_eq_pot : ∀ x : Space N, V₀ x = potential ⟨N, 2, p, q₀⟩ u₀ x := fun x => by
    have hpass := riesz_potential_pass hN hα₀ hα₀2 hβ_gtN hCρ_pos.le
      (fun j => hα_mem (φ j)) hαφ_lim
      (f_seq := fun j => f_seq (φ j)) (fun j => hf_meas (φ j)) (fun j => hf_bd (φ j))
      (Eventually.of_forall hf_pt) x
    have hpass' : Tendsto (fun j => V_u (φ j) x) atTop (𝓝 (potential ⟨N, 2, p, q₀⟩ u₀ x)) :=
      hpass.congr fun j => (hV_eq_dp (φ j) x).symm
    exact tendsto_nhds_unique (hpt_tend' x) hpass'
  have hV₀_fun : potential ⟨N, 2, p, q₀⟩ u₀ = V₀ := funext fun x => (hV₀_eq_pot x).symm
  obtain ⟨hu₀_adm, hmass_lim, hlq_lim, hD_lim⟩ :=
    finite_q_moment_limits hN hp_lo hp_hi hσ0 hβ hq₀ hMV_pos
      (fun j => hq_ge (φ j)) hqφ_lim hV₀_cont hV₀_fun
      (fun j => (hE_all (φ j)).1)
      (fun j => (hE_all (φ j)).2.2.1)
      (fun j => (hE_all (φ j)).2.2.2.1)
      (fun j => (hE_all (φ j)).2.2.2.2.2.1)
      (fun j => (hE_all (φ j)).2.2.2.2.2.2.1)
      (fun j => (hE_all (φ j)).2.2.2.2.2.2.2.2.2.1)
      (fun j => (hE_all (φ j)).2.2.2.2.2.2.2.2.2.2)
      hpt_tend'
  have hmass_u₀_pos : 0 < massL2 u₀ := by
    have hge : c_mom ≤ massL2 u₀ := ge_of_tendsto hmass_lim
      (Eventually.of_forall fun j =>
        (hmom (α_seq (φ j)) (q_seq (φ j)) (hα_mem (φ j)).1 (hα_mem (φ j)).2 (hq_ge (φ j))
          (u_seq (φ j)) (hu_gs (φ j))).1)
    exact hc_mom.trans_le hge
  have hu₀_nz : NonzeroAE u₀ := by
    intro hz
    have h0 : massL2 u₀ = 0 := hu₀_adm.massL2_eq_zero_iff.mpr hz
    linarith
  have hu₀_eq : SatisfiesEquation ⟨N, 2, p, q₀⟩ u₀ := by
    refine Eventually.of_forall fun x => ?_
    rw [hV₀_fun]
    rcases (hu₀_nn x).eq_or_lt with hx0 | hx_pos
    · rw [← hx0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), add_zero, mul_zero]
    · have hfwd : (u₀ x) ^ (2 - p) + (u₀ x) ^ (q₀ - p) = V₀ x := fwd_invG hp_hi hpq₀ (hV₀_nn x)
      rw [← hfwd, add_mul, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      have e1 : 2 - p + (p - 1) = 1 := by ring
      have e2 : q₀ - p + (p - 1) = q₀ - 1 := by ring
      rw [e1, e2, Real.rpow_one]
  have hu₀_sol : IsSolution ⟨N, 2, p, q₀⟩ u₀ :=
    ⟨hu₀_adm, Eventually.of_forall hu₀_nn, hu₀_nz, hu₀_eq⟩
  have hV₀_pos : ∀ x : Space N, 0 < V₀ x := fun x => by
    rw [hV₀_eq_pot x]
    exact hu₀_sol.potential_pos hadm₀ x
  have hu₀_poh : pohozaev ⟨N, 2, p, q₀⟩ u₀ = 0 := by
    have hp1_t : Tendsto (fun j => (N : ℝ) * massL2 (u_seq (φ j)) / 2) atTop
        (𝓝 ((N : ℝ) * massL2 u₀ / 2)) :=
      (hmass_lim.const_mul (N : ℝ)).div_const 2
    have hp2_t : Tendsto (fun j => (N : ℝ) * localLq (q_seq (φ j)) (u_seq (φ j)) / (q_seq (φ j)))
        atTop (𝓝 ((N : ℝ) * localLq q₀ u₀ / q₀)) :=
      (hlq_lim.const_mul (N : ℝ)).div hqφ_lim hq₀_pos.ne'
    have hp3_t : Tendsto (fun j => ((N : ℝ) + α_seq (φ j)) *
        interaction ⟨N, α_seq (φ j), p, q_seq (φ j)⟩ (u_seq (φ j)) / (2 * p)) atTop
        (𝓝 (((N : ℝ) + 2) * interaction ⟨N, 2, p, q₀⟩ u₀ / (2 * p))) :=
      (((tendsto_const_nhds (x := (N : ℝ))).add hαφ_lim).mul hD_lim).div_const (2 * p)
    have hpoh_tend : Tendsto (fun j => pohozaev ⟨N, α_seq (φ j), p, q_seq (φ j)⟩ (u_seq (φ j)))
        atTop (𝓝 (pohozaev ⟨N, 2, p, q₀⟩ u₀)) := (hp1_t.add hp2_t).sub hp3_t
    have hpoh_zero : Tendsto (fun j => pohozaev ⟨N, α_seq (φ j), p, q_seq (φ j)⟩ (u_seq (φ j)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun j => ((hu_gs (φ j)).isPohozaevCompetitor.2.2).symm
    exact tendsto_nhds_unique hpoh_tend hpoh_zero
  have hu₀_comp : IsPohozaevCompetitor ⟨N, 2, p, q₀⟩ u₀ := ⟨hu₀_adm, hu₀_nz, hu₀_poh⟩
  have hE_lim : Tendsto (fun j => energy ⟨N, α_seq (φ j), p, q_seq (φ j)⟩ (u_seq (φ j)))
      atTop (𝓝 (energy ⟨N, 2, p, q₀⟩ u₀)) := by
    have he1 : Tendsto (fun j => massL2 (u_seq (φ j)) / 2) atTop (𝓝 (massL2 u₀ / 2)) :=
      hmass_lim.div_const 2
    have he2 : Tendsto (fun j => localLq (q_seq (φ j)) (u_seq (φ j)) / (q_seq (φ j)))
        atTop (𝓝 (localLq q₀ u₀ / q₀)) := hlq_lim.div hqφ_lim hq₀_pos.ne'
    have he3 : Tendsto (fun j => interaction ⟨N, α_seq (φ j), p, q_seq (φ j)⟩ (u_seq (φ j)) / (2 * p))
        atTop (𝓝 (interaction ⟨N, 2, p, q₀⟩ u₀ / (2 * p))) := hD_lim.div_const (2 * p)
    exact (he1.add he2).sub he3
  have hu₀_min : ∀ w : Profile N, IsPohozaevCompetitor ⟨N, 2, p, q₀⟩ w →
      energy ⟨N, 2, p, q₀⟩ u₀ ≤ energy ⟨N, 2, p, q₀⟩ w := fun w hw =>
    finite_q_truncation_limit hN hp_lo hp_hi hα₀ hα₀2 hq₀
      (fun j => hα_mem (φ j)) hαφ_lim (fun j => hq_ge (φ j)) hqφ_lim
      (fun j => hu_gs (φ j)) hE_lim hw
  have hu₀_gs : IsGroundState ⟨N, 2, p, q₀⟩ u₀ := ⟨hadm₀, hu₀_sol, hu₀_comp, hu₀_min⟩
  let e₁ : Space N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hw₀ : TfcTf000.RadialBoundary.WeakRadialWitness u₀ := by
    refine ⟨fun r => u₀ (r • e₁), ?_, fun r _ => hu₀_nn (r • e₁), ?_⟩
    · intro r₁ hr₁ r₂ hr₂ hr12
      have h1 : 0 < r₁ := hr₁
      have h2 : 0 < r₂ := hr₂
      have heq_j : ∀ (j : ℕ) (r : ℝ), 0 < r →
          invG p (q_seq (φ j)) (V_u (φ j) (r • e₁)) = (hu_rad (φ j)).radial r := fun j r hr => by
        have hnorm : ‖r • e₁‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, he₁, mul_one]
        have hVpos : 0 < V_u (φ j) (r • e₁) := ((hE_all (φ j)).2.2.1 (r • e₁)).1
        have hbi := (TfcTf000.OriginalPositiveInverse.ground_radial_inverse_p_lt_two
          (hu_rad (φ j)) (hu_gs (φ j)) hp_hi (by rwa [hnorm])).symm
        rw [hnorm] at hbi
        rw [invG_eq_branchInverse hp_hi (hpq (φ j)) hVpos.le]
        exact hbi
      refine le_of_tendsto_of_tendsto (hu_pt (r₂ • e₁)) (hu_pt (r₁ • e₁)) (Eventually.of_forall fun j => ?_)
      dsimp only
      rw [heq_j j r₁ h1, heq_j j r₂ h2]
      exact (hu_rad (φ j)).antitone h1 h2 hr12
    · refine Eventually.of_forall fun x => ?_
      dsimp only [u₀]
      have hnorm : ‖‖x‖ • e₁‖ = ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), he₁, mul_one]
      rw [hV₀_rad x (‖x‖ • e₁) hnorm.symm]
  refine ⟨φ, u₀, hφ_mono, hu₀_gs, ⟨hw₀⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hV₀_fun]
  · intro x; rw [hV₀_fun]; exact hV₀_pos x
  · rw [hV₀_fun]
  · intro ε hε; rw [hV₀_fun]; exact hX_ev' ε hε
  · intro x; rw [hV₀_fun]; exact hpt_tend' x

theorem finite_q_pair_limit {N : ℕ} {p α₀ σ q₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2)
    (hσ0 : 0 < σ) (hσm : σ < (N : ℝ) - 2)
    (hβ : (N : ℝ) + 2 < σ * (p / (2 - p)))
    (hq₀ : 2 * p ≤ q₀)
    {α_seq q_seq : ℕ → ℝ}
    (hα_mem : ∀ j, α₀ ≤ α_seq j ∧ α_seq j ≤ 2)
    (hα_lim : Tendsto α_seq atTop (𝓝 2))
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_lim : Tendsto q_seq atTop (𝓝 q₀))
    {u_seq w_seq : ℕ → Profile N}
    (hu_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (u_seq j))
    (hu_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (u_seq j))
    (hw_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (w_seq j))
    (hw_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (w_seq j)) :
    let V_u : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)
    let V_w : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (w_seq j)
    ∃ (φ : ℕ → ℕ) (u₀ : Profile N),
      StrictMono φ ∧
      IsGroundState ⟨N, 2, p, q₀⟩ u₀ ∧
      Nonempty (TfcTf000.RadialBoundary.WeakRadialWitness u₀) ∧
      let V₀ := potential ⟨N, 2, p, q₀⟩ u₀
      Continuous V₀ ∧
      (∀ x : Space N, 0 < V₀ x) ∧
      u₀ = (fun x => invG p q₀ (V₀ x)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
        (1 + ‖x‖) ^ σ * |V_u (φ j) x - V₀ x| < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
        (1 + ‖x‖) ^ σ * |V_w (φ j) x - V₀ x| < ε) ∧
      (∀ x : Space N, Tendsto (fun j => V_u (φ j) x) atTop (𝓝 (V₀ x))) ∧
      (∀ x : Space N, Tendsto (fun j => V_w (φ j) x) atTop (𝓝 (V₀ x))) := by
  dsimp only
  have h1 := finite_q_single_limit hN hp_lo hp_hi hα₀ hα₀2 hσ0 hσm hβ hq₀
    hα_mem hα_lim hq_ge hq_lim hu_gs hu_rad
  rcases h1 with ⟨φ₁, u₀, hφ₁, hu₀_gs, ⟨wu₀⟩, hV₀_cont, hV₀_pos, hu₀_eq, hXu, hptu⟩
  have hα₁_lim : Tendsto (fun j => α_seq (φ₁ j)) atTop (𝓝 2) :=
    hα_lim.comp hφ₁.tendsto_atTop
  have hq₁_lim : Tendsto (fun j => q_seq (φ₁ j)) atTop (𝓝 q₀) :=
    hq_lim.comp hφ₁.tendsto_atTop
  have h2 := finite_q_single_limit hN hp_lo hp_hi hα₀ hα₀2 hσ0 hσm hβ hq₀
    (α_seq := fun j => α_seq (φ₁ j)) (q_seq := fun j => q_seq (φ₁ j))
    (fun j => hα_mem (φ₁ j)) hα₁_lim
    (fun j => hq_ge (φ₁ j)) hq₁_lim
    (u_seq := fun j => w_seq (φ₁ j))
    (fun j => hw_gs (φ₁ j)) (fun j => hw_rad (φ₁ j))
  rcases h2 with ⟨φ₂, w₀, hφ₂, hw₀_gs, ⟨ww₀⟩, _, _, _, hXw, hptw⟩
  have hae : u₀ =ᵐ[lebesgue N] w₀ :=
    @newton_ground_eq_ae_weakRadial ⟨N, 2, p, q₀⟩ u₀ w₀ hu₀_gs hw₀_gs hN rfl hp_hi wu₀ ww₀
  have hpot_eq : ∀ x : Space N, potential ⟨N, 2, p, q₀⟩ w₀ x = potential ⟨N, 2, p, q₀⟩ u₀ x :=
    fun x => (@potential_congr_ae ⟨N, 2, p, q₀⟩ u₀ w₀ hae x).symm
  have hXu' : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
      (1 + ‖x‖) ^ σ * |potential ⟨N, α_seq ((φ₁ ∘ φ₂) j), p, q_seq ((φ₁ ∘ φ₂) j)⟩
        (u_seq ((φ₁ ∘ φ₂) j)) x - potential ⟨N, 2, p, q₀⟩ u₀ x| < ε := fun ε hε =>
    hφ₂.tendsto_atTop.eventually (hXu ε hε)
  have hXw' : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
      (1 + ‖x‖) ^ σ * |potential ⟨N, α_seq ((φ₁ ∘ φ₂) j), p, q_seq ((φ₁ ∘ φ₂) j)⟩
        (w_seq ((φ₁ ∘ φ₂) j)) x - potential ⟨N, 2, p, q₀⟩ u₀ x| < ε := by
    intro ε hε
    filter_upwards [hXw ε hε] with j hj x
    simpa only [Function.comp_apply, hpot_eq x] using hj x
  have hptu' : ∀ x : Space N,
      Tendsto (fun j => potential ⟨N, α_seq ((φ₁ ∘ φ₂) j), p, q_seq ((φ₁ ∘ φ₂) j)⟩
        (u_seq ((φ₁ ∘ φ₂) j)) x) atTop (𝓝 (potential ⟨N, 2, p, q₀⟩ u₀ x)) := fun x =>
    (hptu x).comp hφ₂.tendsto_atTop
  have hptw' : ∀ x : Space N,
      Tendsto (fun j => potential ⟨N, α_seq ((φ₁ ∘ φ₂) j), p, q_seq ((φ₁ ∘ φ₂) j)⟩
        (w_seq ((φ₁ ∘ φ₂) j)) x) atTop (𝓝 (potential ⟨N, 2, p, q₀⟩ u₀ x)) := fun x => by
    simpa only [Function.comp_apply, hpot_eq x] using hptw x
  exact ⟨φ₁ ∘ φ₂, u₀, hφ₁.comp hφ₂, hu₀_gs, ⟨wu₀⟩, hV₀_cont, hV₀_pos, hu₀_eq,
    hXu', hXw', hptu', hptw'⟩

/-! ### Section 4: Infinite-q hard-cap field recovery and common limit -/

theorem infinite_q_single_limit {N : ℕ} {p α₀ σ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2)
    (hσ0 : 0 < σ) (hσm : σ < (N : ℝ) - 2)
    (hβ : (N : ℝ) + 2 < σ * (p / (2 - p)))
    {α_seq q_seq : ℕ → ℝ}
    (hα_mem : ∀ j, α₀ ≤ α_seq j ∧ α_seq j ≤ 2)
    (hα_lim : Tendsto α_seq atTop (𝓝 2))
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_top : Tendsto q_seq atTop atTop)
    {u_seq : ℕ → Profile N}
    (hu_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (u_seq j))
    (hu_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (u_seq j)) :
    let V_u : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)
    ∃ (φ : ℕ → ℕ) (V_star : Space N → ℝ),
      StrictMono φ ∧
      TF026.HardCap.field N p V_star ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
        (1 + ‖x‖) ^ σ * |V_u (φ j) x - V_star x| < ε) ∧
      (∀ x : Space N, Tendsto (fun j => V_u (φ j) x) atTop (𝓝 (V_star x))) := by
  dsimp only
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp1 : 1 < p := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  have hp0 : 0 < p := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp_hi
  have hpq : ∀ j, p < q_seq j := fun j => by linarith [hq_ge j]
  let β : ℝ := σ * (p / (2 - p))
  have hβ_gtN : (N : ℝ) < β := by dsimp only [β]; linarith
  have h2σ_gtN : (N : ℝ) < 2 * σ / (2 - p) := by
    have hlt : β < 2 * σ / (2 - p) := by
      dsimp only [β]
      rw [mul_div_assoc', div_lt_div_iff_of_pos_right ha]
      nlinarith
    exact hβ_gtN.trans hlt
  obtain ⟨c_mom, _, hc_mom, _, hmom⟩ := uniform_moments hN hp_lo hp_hi hα₀ hα₀2
  obtain ⟨M_V, _, _, _, C_ρ, C_u,
    hMV_pos, _, _, _, hCρ_pos, hCu_pos, henv⟩ :=
    uniform_ground_envelopes hN hp_lo hp_hi hα₀ hα₀2 hσ0 hσm
  let V_u : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)
  let f_seq : ℕ → Space N → ℝ := fun j x => reactF p (q_seq j) (V_u j x)
  have hE_all := fun j => henv (α_seq j) (q_seq j) (hα_mem j).1 (hα_mem j).2 (hq_ge j)
    (u_seq j) (hu_gs j) (hu_rad j)
  have hf_meas : ∀ j, AEStronglyMeasurable (f_seq j) (lebesgue N) := fun j =>
    ((reactF_continuous hp0 hp_hi (hpq j)).comp (hE_all j).1).aestronglyMeasurable
  have hf_rad : ∀ j x y, ‖x‖ = ‖y‖ → f_seq j x = f_seq j y := fun j x y hxy => by
    dsimp only [f_seq, V_u]
    rw [(hE_all j).2.1 x y hxy]
  have hf_bd : ∀ j y, |f_seq j y| ≤ C_ρ * decay β y := fun j y => by
    rw [abs_of_nonneg ((hE_all j).2.2.2.2.1 y).1.le]
    exact (hE_all j).2.2.2.2.2.2.2.2.2.1 y
  obtain ⟨_, φ, V_star, _, hφ_mono, hV_cont, hV_rad, _, _, _, _, _, hX_ev, _, hpt_tend⟩ :=
    riesz_weighted_compactness hN hα₀ hα₀2 hσ0 hσm hβ_gtN hCρ_pos.le
      α_seq hα_mem f_seq hf_meas hf_rad hf_bd
  have hV_eq_dp : ∀ j x, V_u j x = TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (f_seq j) x :=
    fun j x => (hE_all j).2.2.2.2.2.2.2.1 x
  have hX_ev' : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
      (1 + ‖x‖) ^ σ * |V_u (φ j) x - V_star x| < ε := by
    intro ε hε
    filter_upwards [hX_ev ε hε] with j hj x
    rw [hV_eq_dp (φ j) x]
    exact hj x
  have hpt_tend' : ∀ x : Space N, Tendsto (fun j => V_u (φ j) x) atTop (𝓝 (V_star x)) := fun x => by
    simpa only [← hV_eq_dp] using hpt_tend x
  have hαφ_lim : Tendsto (α_seq ∘ φ) atTop (𝓝 2) := hα_lim.comp hφ_mono.tendsto_atTop
  have hqφ_top : Tendsto (q_seq ∘ φ) atTop atTop := hq_top.comp hφ_mono.tendsto_atTop
  have hV_nn : ∀ x : Space N, 0 ≤ V_star x := fun x =>
    ge_of_tendsto (hpt_tend' x) (Eventually.of_forall fun j => ((hE_all (φ j)).2.2.1 x).1.le)
  have hV_bdd : ∀ x : Space N, V_star x ≤ M_V := fun x =>
    le_of_tendsto (hpt_tend' x) (Eventually.of_forall fun j => ((hE_all (φ j)).2.2.1 x).2)
  let src : Space N → ℝ := fun x => min ((V_star x) ^ (p / (2 - p))) 1
  have hf_pt : ∀ x : Space N, Tendsto (fun j => f_seq (φ j) x) atTop (𝓝 (src x)) := fun x =>
    reactF_tendsto_top hp1 hp_hi (fun j => hq_ge (φ j)) hqφ_top
      (fun j => ((hE_all (φ j)).2.2.1 x).1.le) (hpt_tend' x)
  have hsrc_int : Integrable src volume := by
    have hsrc_cont : Continuous src :=
      (hV_cont.rpow_const fun _ => Or.inr (div_pos hp0 ha).le).min continuous_const
    have hsrc_bd : ∀ y : Space N, |src y| ≤ C_ρ * decay β y := fun y => by
      have hsrc_nn : 0 ≤ src y := le_min (Real.rpow_nonneg (hV_nn y) _) zero_le_one
      rw [abs_of_nonneg hsrc_nn]
      exact le_of_tendsto (hf_pt y)
        (Eventually.of_forall fun j => (hE_all (φ j)).2.2.2.2.2.2.2.2.2.1 y)
    refine ((decay_integrable hβ_gtN).const_mul C_ρ).mono' hsrc_cont.aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hsrc_bd y)
  have hV_nz : ∃ x : Space N, V_star x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmass_tend : Tendsto (fun j => massL2 (u_seq (φ j))) atTop
        (𝓝 (∫ x : Space N, (min ((V_star x) ^ (1 / (2 - p))) 1) ^ (2 : ℕ) ∂lebesgue N)) := by
      have hcongr : ∀ j, massL2 (u_seq (φ j)) =
          ∫ x : Space N, (invG p (q_seq (φ j)) (V_u (φ j) x)) ^ (2 : ℕ) ∂lebesgue N := fun j => by
        rw [massL2_congr_ae (hE_all (φ j)).2.2.2.2.2.1]
        unfold massL2
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [V_u]
        rw [abs_of_nonneg ((hE_all (φ j)).2.2.2.1 x).1.le]
      simp_rw [hcongr]
      refine tendsto_integral_of_dominated_convergence
        (fun x => C_u * decay (2 * σ / (2 - p)) x)
        (fun j => (((invG_continuous hp_hi (hpq (φ j))).comp (hE_all (φ j)).1).pow 2).aestronglyMeasurable)
        ((decay_integrable h2σ_gtN).const_mul C_u)
        (fun j => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (hE_all (φ j)).2.2.2.2.2.2.2.2.2.2 x)
        (Eventually.of_forall fun x =>
          (invG_tendsto_top hp1 hp_hi (fun j => hq_ge (φ j)) hqφ_top
            (fun j => ((hE_all (φ j)).2.2.1 x).1.le) (hpt_tend' x)).pow 2)
    have hzero_int : (∫ x : Space N, (min ((V_star x) ^ (1 / (2 - p))) 1) ^ (2 : ℕ) ∂lebesgue N) = 0 := by
      have h0 : (fun x : Space N => (min ((V_star x) ^ (1 / (2 - p))) 1) ^ (2 : ℕ)) = fun _ => 0 := by
        funext x
        rw [hall x, Real.zero_rpow (one_div_pos.mpr ha).ne', min_eq_left zero_le_one,
          zero_pow (by decide : (2 : ℕ) ≠ 0)]
      rw [h0, integral_zero]
    rw [hzero_int] at hmass_tend
    have hge : c_mom ≤ 0 := ge_of_tendsto hmass_tend
      (Eventually.of_forall fun j =>
        (hmom (α_seq (φ j)) (q_seq (φ j)) (hα_mem (φ j)).1 (hα_mem (φ j)).2 (hq_ge (φ j))
          (u_seq (φ j)) (hu_gs (φ j))).1)
    linarith
  have hV_eq_conv : ∀ x : Space N,
      V_star x = ∫ y : Space N,
        (if x - y = 0 then 0 else
          Real.Gamma (((N : ℝ) - 2) / 2) /
            (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ (2 : ℝ) * Real.Gamma ((2 : ℝ) / 2)) *
            ‖x - y‖ ^ ((2 : ℝ) - (N : ℝ))) * src y := fun x => by
    have hpass := riesz_potential_pass hN hα₀ hα₀2 hβ_gtN hCρ_pos.le
      (fun j => hα_mem (φ j)) hαφ_lim
      (f_seq := fun j => f_seq (φ j)) (fun j => hf_meas (φ j)) (fun j => hf_bd (φ j))
      (Eventually.of_forall hf_pt) x
    have hpass' : Tendsto (fun j => V_u (φ j) x) atTop
        (𝓝 (TfcTf000.SmallSetInteraction.densityPotential N 2 src x)) := by
      simpa only [← hV_eq_dp] using hpass
    have heq := tendsto_nhds_unique (hpt_tend' x) hpass'
    exact heq
  have hfield : TF026.HardCap.field N p V_star :=
    ⟨hV_cont, hV_rad, hV_nn, ⟨M_V, hV_bdd⟩, hV_nz, hsrc_int, hV_eq_conv⟩
  exact ⟨φ, V_star, hφ_mono, hfield, hX_ev', hpt_tend'⟩

theorem infinite_q_pair_limit {N : ℕ} {p α₀ σ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2)
    (hσ0 : 0 < σ) (hσm : σ < (N : ℝ) - 2)
    (hβ : (N : ℝ) + 2 < σ * (p / (2 - p)))
    {α_seq q_seq : ℕ → ℝ}
    (hα_mem : ∀ j, α₀ ≤ α_seq j ∧ α_seq j ≤ 2)
    (hα_lim : Tendsto α_seq atTop (𝓝 2))
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_top : Tendsto q_seq atTop atTop)
    {u_seq w_seq : ℕ → Profile N}
    (hu_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (u_seq j))
    (hu_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (u_seq j))
    (hw_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (w_seq j))
    (hw_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (w_seq j)) :
    let V_u : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)
    let V_w : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (w_seq j)
    ∃ (φ : ℕ → ℕ) (V_star : Space N → ℝ),
      StrictMono φ ∧
      TF026.HardCap.field N p V_star ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
        (1 + ‖x‖) ^ σ * |V_u (φ j) x - V_star x| < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
        (1 + ‖x‖) ^ σ * |V_w (φ j) x - V_star x| < ε) ∧
      (∀ x : Space N, Tendsto (fun j => V_u (φ j) x) atTop (𝓝 (V_star x))) ∧
      (∀ x : Space N, Tendsto (fun j => V_w (φ j) x) atTop (𝓝 (V_star x))) := by
  dsimp only
  obtain ⟨φ₁, V_star, hφ₁, hV_field, hXu, hptu⟩ :=
    infinite_q_single_limit hN hp_lo hp_hi hα₀ hα₀2 hσ0 hσm hβ
      hα_mem hα_lim hq_ge hq_top hu_gs hu_rad
  obtain ⟨φ₂, W_star, hφ₂, hW_field, hXw, hptw⟩ :=
    infinite_q_single_limit hN hp_lo hp_hi hα₀ hα₀2 hσ0 hσm hβ
      (fun j => hα_mem (φ₁ j)) (hα_lim.comp hφ₁.tendsto_atTop)
      (fun j => hq_ge (φ₁ j)) (hq_top.comp hφ₁.tendsto_atTop)
      (fun j => hw_gs (φ₁ j)) (fun j => hw_rad (φ₁ j))
  have huniq : V_star = W_star :=
    TF026.HardCap.unique_field hN hp_lo hp_hi V_star W_star hV_field hW_field
  subst huniq
  refine ⟨φ₁ ∘ φ₂, V_star, hφ₁.comp hφ₂, hV_field, ?_, hXw, ?_, hptw⟩
  · intro ε hε
    exact hφ₂.tendsto_atTop.eventually (hXu ε hε)
  · intro x
    exact (hptu x).comp hφ₂.tendsto_atTop

end TF026

end
