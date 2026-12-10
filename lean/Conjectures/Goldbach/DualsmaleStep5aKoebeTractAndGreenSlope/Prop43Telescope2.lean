import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.Prop43Telescope1

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

set_option maxHeartbeats 1600000 in

lemma coalescence_build_side_schedule
    {d : ℕ} (hd : 3 ≤ d) {P_poly : ℂ[X]} (_hP : IsNormalized d P_poly)
    {w v e z_i : ℂ} {t R T _a m r₀ E_fin L : ℝ}
    (ht : 0 < t) (hR : 1 ≤ R) (hT : 0 < T) (_ha : 0 < _a) (hm : 0 < m)
    (hr₀ : 0 < r₀) (hr₀_le : 16 * r₀ < R)
    (he : ‖e‖ = 1) (hv : v = w + (t : ℂ) * e)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hinj : InjOn φ (Metric.ball 0 1))
    (hinv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ ξ) = w + (t : ℂ) * ξ)
    (hend : Tendsto (fun s : ℝ => φ ((s : ℂ) * e)) (𝓝[<] 1) (𝓝 z_i))
    (hzi_far : 8 * R ≤ ‖z_i‖)
    (hcrit_sep : ∀ c ∈ Metric.ball (0 : ℂ) (2 * R), P_poly.derivative.eval c = 0 →
      (5 * Real.sqrt 2 * Real.log 32 + 1) * m < ‖P_poly.eval c - v‖)
    {P_ph : ℂ → ℝ} (hP_ph : IsSubharmonicPhase P_ph 0 (2 * R))
    (hP_pos0 : 0 < P_ph 0)
    (hH_disj_P : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), P_ph z * coalescenceH P_poly w e t T φ z = 0)
    (hN_disj_P : ∀ h' M', 0 < h' → h' ≤ m / (2 * R) → 0 < M' → M' ≤ m →
      ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), ‖z‖ * h' ≤ M' → P_ph z * switchingPhaseN P_poly v h' M' z = 0)
    (hNint_disj_P : ∀ S₁ : ℝ, r₀ ≤ S₁ → S₁ ≤ R →
      ∀ z ∈ Metric.ball (0 : ℂ) S₁, P_ph z * switchingPhaseN P_poly v ((m / 100) / S₁) (m / 100) z = 0)
    (hH_lo : (1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2 ≤ dirichletEnergy (coalescenceH P_poly w e t T φ) 0 r₀)
    (hNfin_hi : dirichletEnergy (switchingPhaseN P_poly v (m / (2 * R)) m) 0 (R / 16) ≤ E_fin)
    (hEfin_pos : 0 < E_fin)

    (hL_ge_logd : Real.log (d : ℝ) ≤ L)
    (hL_large : 10 ≤ L)
    (ht_small : 4 * t ≤ (m / 100) * L ^ 2)
    (hL4_big : 4 * ((48 * Real.pi / 7) * (2 * L) ^ 2) * 72 ≤
      ((1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2) * L ^ 4)
    (hd2_big : (m / 100) / ((d : ℝ) ^ 2) ≤ (m / (4 * R)) * r₀)
    (hX_m0 : (5 * Real.sqrt 2 * Real.log 32 + 1) * (m / 100) + m / 4 ≤ m) :
    ∃ S : SideSchedule 0 r₀ (R / 16) ((1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2),
      S.E 0 = max 1 ((48 * Real.pi / 7) * L ^ 12) ∧
      S.E 1 = max 1 ((48 * Real.pi / 7) * (2 * L) ^ 2) ∧
      S.E 2 = E_fin ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (S.Rad 0), S.active 0 = true →
        S.W 0 z = coalescenceH P_poly w e t T φ z) ∧
      (∀ j, S.active j = true → ∀ z ∈ Metric.ball (0 : ℂ) (S.Rad j), P_ph z * S.W j z = 0) ∧
      (∀ j, S.active j = true → ∀ z ∈ Metric.ball (0 : ℂ) (S.Rad j), 0 < S.W j z →
        ‖P_poly.eval z - v‖ < max (2 * t / T) ((5 * Real.sqrt 2 * Real.log 32 + 1) * m)) := by
  set c_min : ℝ := (1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2
  set H : ℂ → ℝ := coalescenceH P_poly w e t T φ
  set h₁ : ℝ := m / (2 * R)
  set Nfin : ℂ → ℝ := switchingPhaseN P_poly v h₁ m
  set m₀ : ℝ := m / 100
  have hR_pos : 0 < R := by linarith
  have hL_pos : 0 < L := by linarith
  have hcmin_pos : 0 < c_min := by
    dsimp [c_min]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  have hH_phase : IsSubharmonicPhase H 0 (2 * R) :=
    isSubharmonicPhase_coalescenceH ht hR_pos hT he hv hφ hinj hinv hend hzi_far
      (fun c hc hQc hPv => by
        have := hcrit_sep c hc hQc
        rw [hPv, sub_self, norm_zero] at this
        have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
        have hpos : 0 < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by positivity
        linarith)
  have hNfin_phase : IsSubharmonicPhase Nfin 0 (2 * R) :=
    isSubharmonicPhase_switchingN (by dsimp [h₁]; positivity) hm (by positivity)
      (by dsimp [h₁]; field_simp [hR_pos.ne']; linarith) hcrit_sep
  have hH_support : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), 0 < H z → ‖P_poly.eval z - v‖ ≤ 2 * t / T := by
    intro z _ hpos
    dsimp [H, coalescenceH] at hpos
    split_ifs at hpos with hzU
    · rcases hzU with ⟨ξ, hξ, rfl⟩
      have hξ_eq : (P_poly.eval (φ ξ) - w) / (t : ℂ) = ξ := by
        rw [hinv ξ hξ, add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
      rw [hξ_eq] at hpos
      have hgt : T < ((e + ξ) / (e - ξ)).re := by
        have := (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0); linarith
      have hbd := (coalescence_H_phase_bounds he (mem_ball_zero_iff.mp hξ) hT hgt).2
      rw [hinv ξ hξ, hv]
      have hsub : w + (t : ℂ) * ξ - (w + (t : ℂ) * e) = -((t : ℂ) * (e - ξ)) := by ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have := mul_le_mul_of_nonneg_left hbd ht.le
      have hrew : t * (2 / T) = 2 * t / T := by ring
      linarith
    · exact (lt_irrefl 0 hpos).elim

  have hH_support_lt : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), 0 < H z → ‖P_poly.eval z - v‖ < 2 * t / T := by
    intro z _ hpos
    dsimp [H, coalescenceH] at hpos
    split_ifs at hpos with hzU
    · rcases hzU with ⟨ξ, hξ, rfl⟩
      have hξ_eq : (P_poly.eval (φ ξ) - w) / (t : ℂ) = ξ := by
        rw [hinv ξ hξ, add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
      rw [hξ_eq] at hpos
      have hgt : T < ((e + ξ) / (e - ξ)).re := by
        have := (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0); linarith
      set T' := (T + ((e + ξ) / (e - ξ)).re) / 2
      have hT'pos : 0 < T' := by dsimp [T']; linarith
      have hbd := (coalescence_H_phase_bounds he (mem_ball_zero_iff.mp hξ) hT'pos (by dsimp [T']; linarith)).2
      rw [hinv ξ hξ, hv]
      have hsub : w + (t : ℂ) * ξ - (w + (t : ℂ) * e) = -((t : ℂ) * (e - ξ)) := by ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have hlt : 2 / T' < 2 / T := div_lt_div_of_pos_left (by norm_num) hT (by dsimp [T']; linarith)
      have h1 := mul_le_mul_of_nonneg_left hbd ht.le
      have h2 := mul_lt_mul_of_pos_left hlt ht
      have hrew : t * (2 / T) = 2 * t / T := by ring
      linarith
    · exact (lt_irrefl 0 hpos).elim
  have hN_support_lt : ∀ {h' M' S' : ℝ}, 0 < h' → 0 < M' → M' ≤ m → 0 < S' → h' * S' ≤ M' →
      ∀ z ∈ Metric.ball (0 : ℂ) S', 0 < switchingPhaseN P_poly v h' M' z →
        ‖P_poly.eval z - v‖ < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by
    intro h' M' S' hh' hM' hM'm hS' hbd' z hzB hzpos
    have hzS : ‖z‖ < S' := mem_ball_zero_iff.mp hzB
    have hzh : ‖z‖ * h' ≤ M' := by nlinarith
    have h1 := (switching_phase_N_bounds hh' hM' hzh (rfl : P_poly.eval z - z * P_poly.derivative.eval z = _)).1 hzpos
    have hstrict : ‖z * P_poly.derivative.eval z‖ < M' := by
      rw [norm_mul]
      have h2 : ‖z‖ * ‖P_poly.derivative.eval z‖ < S' * h' := by
        rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz0
        · rw [← hz0, zero_mul]; positivity
        · exact mul_lt_mul'' hzS h1.1 (norm_nonneg z) (norm_nonneg _)
      linarith
    have hFeq : P_poly.eval z - v = (P_poly.eval z - z * P_poly.derivative.eval z - v) + z * P_poly.derivative.eval z := by ring
    have htri : ‖P_poly.eval z - v‖ ≤ ‖P_poly.eval z - z * P_poly.derivative.eval z - v‖ + ‖z * P_poly.derivative.eval z‖ := by
      rw [hFeq]; exact norm_add_le _ _
    have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
    have hmul : (5 * Real.sqrt 2 * Real.log 32 + 1) * M' ≤ (5 * Real.sqrt 2 * Real.log 32 + 1) * m :=
      mul_le_mul_of_nonneg_left hM'm (by positivity)
    linarith [h1.2.1]

  by_cases hhit : ∃ z ∈ Metric.closedBall (0 : ℂ) (R / 4), L ^ 6 ≤ H z
  ·
    let HitSet : Set ℝ := {r ∈ Set.Icc r₀ (R / 4) | ∃ z ∈ Metric.closedBall (0 : ℂ) r, L ^ 6 ≤ H z}
    have hHit_ne : HitSet.Nonempty := ⟨R / 4, ⟨by linarith, le_rfl⟩, hhit⟩
    have hHit_bdd : BddBelow HitSet := ⟨r₀, fun r hr => hr.1.1⟩
    set ρ : ℝ := sInf HitSet
    have hρ_mem : ρ ∈ HitSet := by

      have hHit_closed : IsClosed HitSet := by
        rw [← isSeqClosed_iff_isClosed]
        intro rn r hrn hrlim
        have hr_Icc : r ∈ Set.Icc r₀ (R / 4) := isClosed_Icc.mem_of_tendsto hrlim (Eventually.of_forall fun n => (hrn n).1)
        choose zn hzn_cb hzn_ge using fun n => (hrn n).2
        have hzn_R4 : ∀ n, zn n ∈ Metric.closedBall (0 : ℂ) (R / 4) := fun n =>
          Metric.closedBall_subset_closedBall (hrn n).1.2 (hzn_cb n)
        obtain ⟨z₀, hz₀_R4, τ, hτ_mono, hzlim⟩ := (isCompact_closedBall (0 : ℂ) (R / 4)).tendsto_subseq hzn_R4
        have hz₀_r : z₀ ∈ Metric.closedBall (0 : ℂ) r := by
          rw [mem_closedBall_zero_iff]
          exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto z₀).comp hzlim)
            (hrlim.comp hτ_mono.tendsto_atTop) (Eventually.of_forall fun k => mem_closedBall_zero_iff.mp (hzn_cb (τ k)))
        have hHz₀ : L ^ 6 ≤ H z₀ := ge_of_tendsto
          ((hH_phase.continuousOn.continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hz₀_R4))).tendsto.comp hzlim)
          (Eventually.of_forall fun k => hzn_ge (τ k))
        exact ⟨hr_Icc, z₀, hz₀_r, hHz₀⟩
      exact hHit_closed.csInf_mem hHit_ne hHit_bdd
    have hρ_lo : r₀ ≤ ρ := hρ_mem.1.1
    have hρ_hi : ρ ≤ R / 4 := hρ_mem.1.2
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₀ hρ_lo

    have hH_le_L6 : r₀ < ρ → ∀ z ∈ Metric.ball (0 : ℂ) ρ, H z ≤ L ^ 6 := by
      intro hr0_lt z hz
      by_contra hgt; push_neg at hgt
      have hz_lt : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
      let r' := max r₀ ‖z‖
      have hr'_in : r' ∈ HitSet := ⟨⟨le_max_left _ _, max_le (by linarith) (hz_lt.le.trans hρ_hi)⟩,
        z, mem_closedBall_zero_iff.mpr (le_max_right _ _), hgt.le⟩
      exact not_lt_of_ge (csInf_le hHit_bdd hr'_in) (max_lt hr0_lt hz_lt)

    rcases hρ_mem.2 with ⟨z_star, hz_star_cb, hz_star_ge⟩
    have hz_star_pos : 0 < H z_star := lt_of_lt_of_le (by positivity) hz_star_ge
    have hz_star_U : z_star ∈ φ '' Metric.ball (0 : ℂ) 1 := by
      by_contra hnot; dsimp [H, coalescenceH] at hz_star_pos; rw [if_neg hnot] at hz_star_pos; exact lt_irrefl 0 hz_star_pos
    rcases hz_star_U with ⟨ξ₀, hξ₀, hφξ₀⟩
    have hξ₀_gt : L ^ 6 < ((e + ξ₀) / (e - ξ₀)).re := by
      dsimp [H, coalescenceH] at hz_star_ge
      rw [if_pos ⟨ξ₀, hξ₀, hφξ₀⟩, ← hφξ₀, hinv ξ₀ hξ₀, add_sub_cancel_left,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')] at hz_star_ge
      have h1 : L ^ 6 ≤ ((e + ξ₀) / (e - ξ₀)).re - T := (le_max_iff.mp hz_star_ge).resolve_right (not_le.mpr (by positivity))
      linarith
    have hξ₀_dist : ‖e - ξ₀‖ ≤ 2 / L ^ 6 := (coalescence_H_phase_bounds he (mem_ball_zero_iff.mp hξ₀) (by positivity) hξ₀_gt).2

    have hescape : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ < 1 ∧ 2 * ρ ≤ ‖φ (((1 - s₁ : ℝ) : ℂ) * ξ₀ + (s₁ : ℂ) * e)‖ := by
      by_contra hno; push_neg at hno
      let seq : ℕ → ℂ := fun n => φ (((1 - (1 - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ) * ξ₀ + ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * e)
      have hseq_cb : ∀ n, seq n ∈ Metric.closedBall (0 : ℂ) (2 * ρ) := fun n => by
        rw [mem_closedBall_zero_iff]
        exact (hno (1 - 1 / ((n : ℝ) + 2)) (by
          have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])).le
      obtain ⟨z_lim, hz_cb, τ, hτ_mono, hzlim⟩ := (isCompact_closedBall (0 : ℂ) (2 * ρ)).tendsto_subseq hseq_cb
      have hz_cl : z_lim ∈ closure (φ '' Metric.ball (0 : ℂ) 1) := by
        rw [mem_closure_iff_seq_limit]
        refine ⟨fun k => seq (τ k), fun k => ?_, hzlim⟩
        refine ⟨_, ?_, rfl⟩
        set s : ℝ := 1 - 1 / ((τ k : ℝ) + 2)
        have hs0 : 0 < s := by
          have : 1 / ((τ k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have hs1 : s < 1 := by linarith [show (0 : ℝ) < 1 / ((τ k : ℝ) + 2) by positivity]
        rw [mem_ball_zero_iff]
        have htri : ‖((1 - s : ℝ) : ℂ) * ξ₀ + (s : ℂ) * e‖ ≤ (1 - s) * ‖ξ₀‖ + s * ‖e‖ := by
          calc _ ≤ ‖((1 - s : ℝ) : ℂ) * ξ₀‖ + ‖(s : ℂ) * e‖ := norm_add_le _ _
            _ = (1 - s) * ‖ξ₀‖ + s * ‖e‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0.le]
        rw [he, mul_one] at htri
        nlinarith [mem_ball_zero_iff.mp hξ₀]
      have hz_ball : z_lim ∈ Metric.ball (0 : ℂ) (2 * R) :=
        closedBall_subset_ball (by linarith) hz_cb
      have hPz_eq : P_poly.eval z_lim = v := by
        have hP_lim : Tendsto (fun k => P_poly.eval (seq (τ k))) atTop (𝓝 (P_poly.eval z_lim)) :=
          (P_poly.continuous.tendsto z_lim).comp hzlim
        have hval_lim : Tendsto (fun k => P_poly.eval (seq (τ k))) atTop (𝓝 v) := by
          have h1 : Tendsto (fun k : ℕ => w + (t : ℂ) * (((1 / ((τ k : ℝ) + 2) : ℝ) : ℂ) * ξ₀ +
              ((1 - 1 / ((τ k : ℝ) + 2) : ℝ) : ℂ) * e)) atTop (𝓝 (w + (t : ℂ) * ((0 : ℂ) * ξ₀ + (1 : ℂ) * e))) := by
            have hinv0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((τ k : ℝ) + 2)) atTop (𝓝 0) :=
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                ((tendsto_add_atTop_nat 1).comp hτ_mono.tendsto_atTop)).congr
                (fun k => by dsimp only [Function.comp_def]; push_cast; ring_nf)
            exact tendsto_const_nhds.add (tendsto_const_nhds.mul
              (((Complex.continuous_ofReal.tendsto 0).comp hinv0).mul tendsto_const_nhds |>.add
                (((Complex.continuous_ofReal.tendsto 1).comp (by simpa using tendsto_const_nhds.sub hinv0)).mul tendsto_const_nhds)))
          rw [zero_mul, one_mul, zero_add, ← hv] at h1
          refine h1.congr fun k => ?_
          dsimp [seq]
          set s : ℝ := 1 - 1 / ((τ k : ℝ) + 2)
          have hmemB : ((1 - s : ℝ) : ℂ) * ξ₀ + (s : ℂ) * e ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff]
            have hs0 : 0 < s := by
              have : 1 / ((τ k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
              linarith
            have hs1 : s < 1 := by linarith [show (0 : ℝ) < 1 / ((τ k : ℝ) + 2) by positivity]
            have htri : ‖((1 - s : ℝ) : ℂ) * ξ₀ + (s : ℂ) * e‖ ≤ (1 - s) * ‖ξ₀‖ + s * ‖e‖ := by
              calc _ ≤ ‖((1 - s : ℝ) : ℂ) * ξ₀‖ + ‖(s : ℂ) * e‖ := norm_add_le _ _
                _ = (1 - s) * ‖ξ₀‖ + s * ‖e‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0.le]
            rw [he, mul_one] at htri; nlinarith [mem_ball_zero_iff.mp hξ₀]
          rw [hinv _ hmemB]; congr 2; dsimp [s]; push_cast; ring
        exact tendsto_nhds_unique hP_lim hval_lim
      exact closure_sheet_avoids_target_on_ball ht hR_pos he hv hφ hinv hend hzi_far
        (fun c hc hQc hPv => by
          have := hcrit_sep c hc hQc
          rw [hPv, sub_self, norm_zero] at this
          have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
          have hpos : 0 < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by positivity
          linarith) hz_cl hz_ball hPz_eq
    obtain ⟨y, hy_cb, hQy_pos, hQy_le, hPy_v⟩ :=
      coalescence_segment_small_deriv ht hρ_pos he hv hξ₀ hφ hinv
        (by rw [hφξ₀]; exact mem_closedBall_zero_iff.mp hz_star_cb) hescape
    have hQy_L6 : ‖P_poly.derivative.eval y‖ ≤ 2 * t / (ρ * L ^ 6) := by
      calc ‖P_poly.derivative.eval y‖ ≤ t * ‖e - ξ₀‖ / ρ := hQy_le
        _ ≤ t * (2 / L ^ 6) / ρ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hξ₀_dist ht.le) hρ_pos.le
        _ = 2 * t / (ρ * L ^ 6) := by ring
    have hPy_L6 : ‖P_poly.eval y - v‖ ≤ 2 * t / L ^ 6 :=
      hPy_v.trans (by
        have := mul_le_mul_of_nonneg_left hξ₀_dist ht.le
        have hrew : t * (2 / L ^ 6) = 2 * t / L ^ 6 := by ring
        linarith)
    have hL2_ge : 100 ≤ L ^ 2 := by nlinarith
    have hL4_ge : 10000 ≤ L ^ 4 := by
      have : L ^ 4 = (L ^ 2) ^ 2 := by ring
      nlinarith
    have hXy_L6 : ‖P_poly.eval y - y * P_poly.derivative.eval y - v‖ ≤ 6 * t / L ^ 6 := by
      have heq : P_poly.eval y - y * P_poly.derivative.eval y - v = (P_poly.eval y - v) - y * P_poly.derivative.eval y := by ring
      have htri := norm_sub_le (P_poly.eval y - v) (y * P_poly.derivative.eval y)
      rw [← heq] at htri
      have hyQ : ‖y * P_poly.derivative.eval y‖ ≤ 4 * t / L ^ 6 := by
        rw [norm_mul]
        calc ‖y‖ * ‖P_poly.derivative.eval y‖ ≤ (2 * ρ) * (2 * t / (ρ * L ^ 6)) :=
              mul_le_mul (mem_closedBall_zero_iff.mp hy_cb) hQy_L6 (norm_nonneg _) (by positivity)
          _ = 4 * t / L ^ 6 := by field_simp [hρ_pos.ne']; ring
      have hrew : 2 * t / L ^ 6 + 4 * t / L ^ 6 = 6 * t / L ^ 6 := by ring
      linarith

    by_cases hρ_big : R / L ^ 4 ≤ ρ
    ·
      have hQy_h1 : ‖P_poly.derivative.eval y‖ ≤ h₁ / 2 := by
        dsimp [h₁]
        have h1 : 2 * t / (ρ * L ^ 6) ≤ 2 * t / (R * L ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_right hρ_big (show (0 : ℝ) ≤ L ^ 6 by positivity)
          have hrew : R / L ^ 4 * L ^ 6 = R * L ^ 2 := by field_simp [hL_pos.ne']
          linarith
        have h2 : 2 * t / (R * L ^ 2) ≤ m / (4 * R) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have ht_sm' : 4 * t ≤ (m / 100) * L ^ 2 := ht_small
          nlinarith [ht_sm', hR_pos]
        have hrew : m / (2 * R) / 2 = m / (4 * R) := by ring
        linarith
      have hXy_m : ‖P_poly.eval y - y * P_poly.derivative.eval y - v‖ ≤ m := by
        have h1 : 6 * t / L ^ 6 ≤ m := by
          rw [div_le_iff₀ (by positivity)]
          have hL6 : L ^ 6 = L ^ 2 * L ^ 4 := by ring
          have ht_sm' : 4 * t ≤ (m / 100) * L ^ 2 := ht_small
          rw [hL6]; nlinarith
        linarith
      have hNfin_y : Real.log 2 / 2 ≤ Nfin y :=
        (switching_phase_N_bounds (by dsimp [h₁]; positivity) hm
          (by dsimp [h₁]; have := mem_closedBall_zero_iff.mp hy_cb; field_simp [hR_pos.ne']; nlinarith) rfl).2
          hQy_pos hQy_h1 hXy_m

      let act0 : Bool := decide (r₀ < min (R / 16) (ρ / 2))
      let act2 : Bool := decide (9 * ρ < R / 16)
      refine ⟨{
        W := fun j => if j = 0 then H else if j = 1 then Nfin else Nfin
        Rad := fun _ => 2 * R
        E := fun j => if j = 0 then max 1 ((48 * Real.pi / 7) * L ^ 12)
                      else if j = 1 then max 1 ((48 * Real.pi / 7) * (2 * L) ^ 2) else E_fin
        active := fun j => if j = 0 then act0 else if j = 1 then false else act2
        a := fun j => if j = 0 then r₀ else if j = 1 then r₀ else 9 * ρ
        b := fun j => if j = 0 then min (R / 16) (ρ / 2) else if j = 1 then r₀ else R / 16
        gap1 := (ρ / 2, 9 * ρ)
        gap2 := (r₀, r₀)
        hphase := fun j _ => by fin_cases j <;> simp [hH_phase, hNfin_phase]
        hrad := fun j hj => by
          fin_cases j <;> simp [act0, act2] at hj ⊢
          · exact Or.inl (by linarith)
          · linarith
        horder := fun j hj => by
          fin_cases j <;> simp [act0, act2] at hj ⊢
          · exact ⟨hj.1.le, hj.2.le⟩
          · exact ⟨by linarith, hj.le⟩
        hE_lo := fun j hj => by
          fin_cases j <;> simp [act0, act2] at hj ⊢
          · exact hH_lo
          · exact lemma_4_1_a_pos_support_lower hNfin_phase hP_ph
              (fun z hz => by
                rw [mul_comm]
                exact hN_disj_P h₁ m (by dsimp [h₁]; positivity) le_rfl hm le_rfl z hz
                  (by have := mem_ball_zero_iff.mp hz; rw [show h₁ = m / (2 * R) from rfl, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith))
              (by positivity) (by linarith)
              (by rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hy_cb; linarith)
              (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hNfin_y
              (mem_ball_self (by positivity)) hP_pos0
        hE_hi := fun j hj => by
          fin_cases j <;> simp [act0, act2] at hj ⊢
          · have hr0_lt_ρ : r₀ < ρ := by linarith [hj.2]
            have hmin_pos : 0 < min (R / 16) (ρ / 2) := lt_trans hr₀ (lt_min hj.1 hj.2)
            have hmin_lt : 2 * min (R / 16) (ρ / 2) < 2 * R := by have := min_le_left (R / 16) (ρ / 2); linarith
            have hcut := lemma_4_1_a_cutoff_upper hH_phase hmin_pos hmin_lt
            have havg := discAvgSq_le_sq_of_bound hH_phase (by positivity) hmin_lt (by positivity)
              (fun z hz => hH_le_L6 hr0_lt_ρ z (Metric.ball_subset_ball (by have := min_le_right (R / 16) (ρ / 2); linarith) hz))
            have h1 : dirichletEnergy H 0 (min (R / 16) (ρ / 2)) ≤ (48 * Real.pi / 7) * (L ^ 6) ^ 2 :=
              hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity))
            have hpow : (L ^ 6) ^ 2 = L ^ 12 := by ring
            rw [hpow] at h1; exact Or.inr h1
          · exact hNfin_hi
        hE_pos := fun j => by fin_cases j <;> simp [hEfin_pos, lt_of_lt_of_le zero_lt_one (le_max_left _ _)]
        hgap1_ok := ⟨by positivity, by linarith, by linarith⟩
        hgap2_ok := ⟨hr₀, le_rfl, by linarith⟩
        hcover := fun x hx => by
          by_cases h1 : x < ρ / 2
          · right; right; refine ⟨0, ?_, hx.1, lt_min hx.2 h1⟩
            simp [act0]; exact ⟨lt_trans hx.1 hx.2, lt_trans hx.1 h1⟩
          · by_cases h2 : x ≤ 9 * ρ
            · left; exact ⟨not_lt.mp h1, h2⟩
            · right; right; refine ⟨2, ?_, not_le.mp h2, hx.2⟩
              simp [act2]; exact lt_trans (not_le.mp h2) hx.2
      }, rfl, rfl, rfl, fun z _ _ => rfl, fun j hj z hz => by
        fin_cases j <;> simp [act0, act2] at hj ⊢
        · exact mul_eq_zero.mp (hH_disj_P z hz)
        · exact mul_eq_zero.mp (hN_disj_P h₁ m (by dsimp [h₁]; positivity) le_rfl hm le_rfl z hz
            (by have := mem_ball_zero_iff.mp hz; rw [show h₁ = m / (2 * R) from rfl, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)),
        fun j hj z hz hpos => by
          fin_cases j <;> simp [act0, act2] at hj ⊢
          · exact Or.inl (hH_support_lt z hz hpos)
          · exact Or.inr (hN_support_lt (by dsimp [h₁]; positivity) hm le_rfl (by positivity)
              (by dsimp only [h₁]; rw [div_mul_cancel₀ _ (by positivity)]) z hz hpos)⟩
    ·
      push_neg at hρ_big
      set S₁ : ℝ := ρ * L ^ 4
      have hS₁_lt_R : S₁ < R := by
        dsimp [S₁]; exact (lt_div_iff₀ (by positivity : (0 : ℝ) < L ^ 4)).mp hρ_big
      have hS₁_pos : 0 < S₁ := by dsimp [S₁]; positivity
      have hS₁_ge_r0 : r₀ ≤ S₁ := by
        dsimp [S₁]; have : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith); nlinarith
      set hint : ℝ := m₀ / S₁
      set Nint : ℂ → ℝ := switchingPhaseN P_poly v hint m₀
      have hNint_phase : IsSubharmonicPhase Nint 0 S₁ :=
        isSubharmonicPhase_switchingN (by dsimp [hint, m₀]; positivity) (by dsimp [m₀]; positivity) hS₁_pos
          (by dsimp [hint]; field_simp [hS₁_pos.ne']; rfl)
          (fun c hc hQc => by
            have h1 := hcrit_sep c (Metric.ball_subset_ball (by linarith) hc) hQc
            have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
            have hpos : 0 < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by positivity
            dsimp [m₀]; linarith)

      have hQy_hint : ‖P_poly.derivative.eval y‖ ≤ hint / 2 := by
        dsimp [hint, S₁]
        have h1 : 2 * t / (ρ * L ^ 6) ≤ m₀ / (ρ * L ^ 4) / 2 := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right (show 4 * t ≤ m₀ * L ^ 2 from ht_small) (show (0 : ℝ) ≤ ρ * L ^ 4 by positivity)
          have hL : 2 * t * (ρ * L ^ 4 * 2) = 4 * t * (ρ * L ^ 4) := by ring
          have hR : m₀ * (ρ * L ^ 6) = m₀ * L ^ 2 * (ρ * L ^ 4) := by ring
          linarith
        exact hQy_L6.trans h1
      have hXy_m0 : ‖P_poly.eval y - y * P_poly.derivative.eval y - v‖ ≤ m₀ := by
        have h1 : 6 * t / L ^ 6 ≤ m₀ := by
          rw [div_le_iff₀ (by positivity)]
          have h1a : 6 * t ≤ 2 * (m₀ * L ^ 2) := by linarith [show 4 * t ≤ m₀ * L ^ 2 from ht_small, ht]
          have h1b : 2 * (m₀ * L ^ 2) ≤ m₀ * L ^ 2 * L ^ 4 := by
            have hnn : 0 ≤ m₀ * L ^ 2 := by dsimp [m₀]; positivity
            have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ L ^ 4 by linarith [hL4_ge]) hnn
            linarith
          have hL6 : m₀ * L ^ 6 = m₀ * L ^ 2 * L ^ 4 := by ring
          linarith
        exact hXy_L6.trans h1
      have hNint_y : Real.log 2 / 2 ≤ Nint y :=
        (switching_phase_N_bounds (by dsimp [hint, m₀]; positivity) (by dsimp [m₀]; positivity)
          (by
            dsimp [hint, S₁]; have := mem_closedBall_zero_iff.mp hy_cb
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            have hm0_pos : 0 < m₀ := by dsimp [m₀]; positivity
            have h2le : 2 * ρ ≤ ρ * L ^ 4 := by
              have := mul_le_mul_of_nonneg_left hL4_ge hρ_pos.le
              linarith
            exact (mul_le_mul_of_nonneg_right (this.trans h2le) hm0_pos.le).trans (le_of_eq (mul_comm _ _))) rfl).2
          hQy_pos hQy_hint hXy_m0
      have h9ρ_lt_S18 : 9 * ρ < S₁ / 8 := by
        dsimp [S₁]
        have := mul_le_mul_of_nonneg_left hL4_ge hρ_pos.le
        linarith
      have hNint_lo_9ρ : c_min ≤ dirichletEnergy Nint 0 (9 * ρ) :=
        lemma_4_1_a_pos_support_lower hNint_phase (hP_ph.mono_radius (by linarith))
          (fun z hz => by rw [mul_comm]; exact hNint_disj_P S₁ hS₁_ge_r0 hS₁_lt_R.le z hz)
          (by positivity) (by linarith)
          (by rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hy_cb; linarith)
          (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hNint_y
          (mem_ball_self (by positivity)) hP_pos0

      have hNint_S18 : c_min * (L ^ 4 / 72) ≤ dirichletEnergy Nint 0 (S₁ / 8) := by
        have h1 := lemma_4_1_b_one_phase_growth hNint_phase (hP_ph.mono_radius (by linarith))
          (fun z hz => by rw [mul_comm]; exact hNint_disj_P S₁ hS₁_ge_r0 hS₁_lt_R.le z hz)
          (by positivity) h9ρ_lt_S18.le (by linarith)
          (lt_of_lt_of_le hcmin_pos hNint_lo_9ρ) ⟨0, mem_ball_self (by positivity), hP_pos0⟩
        have hrat : S₁ / 8 / (9 * ρ) = L ^ 4 / 72 := by dsimp [S₁]; field_simp [hρ_pos.ne']; ring
        rw [hrat] at h1
        have h2 := mul_le_mul_of_nonneg_left hNint_lo_9ρ (show (0 : ℝ) ≤ L ^ 4 / 72 by positivity)
        linarith

      have hNint_hit : ∃ z ∈ Metric.closedBall (0 : ℂ) (S₁ / 4), 2 * L ≤ Nint z := by
        by_contra hno; push_neg at hno
        have hcut := lemma_4_1_a_cutoff_upper hNint_phase (by positivity : 0 < S₁ / 8) (by linarith)
        have havg := discAvgSq_le_sq_of_bound hNint_phase (by positivity : 0 < 2 * (S₁ / 8)) (by linarith)
          (by positivity : 0 ≤ 2 * L) (fun z hz => (hno z (ball_subset_closedBall (by simpa [show 2 * (S₁ / 8) = S₁ / 4 by ring] using hz))).le)
        have h1 : dirichletEnergy Nint 0 (S₁ / 8) ≤ (48 * Real.pi / 7) * (2 * L) ^ 2 :=
          hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity))
        have h2 : c_min * L ^ 4 ≤ 72 * ((48 * Real.pi / 7) * (2 * L) ^ 2) := by linarith
        dsimp [c_min] at h2
        have hpos_rhs : 0 < (48 * Real.pi / 7) * (2 * L) ^ 2 := by positivity
        linarith [hL4_big]

      let SigSet : Set ℝ := {r ∈ Set.Icc (9 * ρ) (S₁ / 4) | ∃ z ∈ Metric.closedBall (0 : ℂ) r, 2 * L ≤ Nint z}
      have hSig_ne : SigSet.Nonempty := ⟨S₁ / 4, ⟨by linarith, le_rfl⟩, hNint_hit⟩
      have hSig_bdd : BddBelow SigSet := ⟨9 * ρ, fun r hr => hr.1.1⟩
      set σ : ℝ := sInf SigSet
      have hσ_mem : σ ∈ SigSet := by
        have hSig_closed : IsClosed SigSet := by
          rw [← isSeqClosed_iff_isClosed]
          intro rn r hrn hrlim
          have hr_Icc : r ∈ Set.Icc (9 * ρ) (S₁ / 4) := isClosed_Icc.mem_of_tendsto hrlim (Eventually.of_forall fun n => (hrn n).1)
          choose zn hzn_cb hzn_ge using fun n => (hrn n).2
          have hzn_S14 : ∀ n, zn n ∈ Metric.closedBall (0 : ℂ) (S₁ / 4) := fun n =>
            Metric.closedBall_subset_closedBall (hrn n).1.2 (hzn_cb n)
          obtain ⟨z₀, hz₀_S14, τ, hτ_mono, hzlim⟩ := (isCompact_closedBall (0 : ℂ) (S₁ / 4)).tendsto_subseq hzn_S14
          have hz₀_r : z₀ ∈ Metric.closedBall (0 : ℂ) r := by
            rw [mem_closedBall_zero_iff]
            exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto z₀).comp hzlim)
              (hrlim.comp hτ_mono.tendsto_atTop) (Eventually.of_forall fun k => mem_closedBall_zero_iff.mp (hzn_cb (τ k)))
          have hNz₀ : 2 * L ≤ Nint z₀ := ge_of_tendsto
            ((hNint_phase.continuousOn.continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hz₀_S14))).tendsto.comp hzlim)
            (Eventually.of_forall fun k => hzn_ge (τ k))
          exact ⟨hr_Icc, z₀, hz₀_r, hNz₀⟩
        exact hSig_closed.csInf_mem hSig_ne hSig_bdd
      have hσ_lo : 9 * ρ ≤ σ := hσ_mem.1.1
      have hσ_hi : σ ≤ S₁ / 4 := hσ_mem.1.2
      have hσ_pos : 0 < σ := by linarith
      have hNint_le_2L : 9 * ρ < σ → ∀ z ∈ Metric.ball (0 : ℂ) σ, Nint z ≤ 2 * L := by
        intro hlt z hz
        by_contra hgt; push_neg at hgt
        have hz_lt : ‖z‖ < σ := mem_ball_zero_iff.mp hz
        let r' := max (9 * ρ) ‖z‖
        have hr'_in : r' ∈ SigSet := ⟨⟨le_max_left _ _, max_le (by linarith) (hz_lt.le.trans hσ_hi)⟩,
          z, mem_closedBall_zero_iff.mpr (le_max_right _ _), hgt.le⟩
        exact not_lt_of_ge (csInf_le hSig_bdd hr'_in) (max_lt hlt hz_lt)

      rcases hσ_mem.2 with ⟨y₂, hy₂_cb, hy₂_ge⟩
      have hy₂_pos : 0 < Nint y₂ := lt_of_lt_of_le (by positivity) hy₂_ge
      have hy₂_bd := (switching_phase_N_bounds (by dsimp [hint, m₀]; positivity) (by dsimp [m₀]; positivity)
        (by
          dsimp [hint]
          have h1 := mem_closedBall_zero_iff.mp hy₂_cb
          have hm0_pos : 0 < m₀ := by dsimp [m₀]; positivity
          rw [mul_div_assoc', div_le_iff₀ hS₁_pos]
          exact (mul_le_mul_of_nonneg_right (show ‖y₂‖ ≤ S₁ by linarith [hσ_hi, hS₁_pos]) hm0_pos.le).trans (le_of_eq (mul_comm _ _))) rfl).1 hy₂_pos
      have hQy2_pos : 0 < ‖P_poly.derivative.eval y₂‖ := by
        by_contra h0; push_neg at h0
        have hQ0 : P_poly.derivative.eval y₂ = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
        have h1 := hcrit_sep y₂ (closedBall_subset_ball (by linarith) hy₂_cb) hQ0
        have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
        have hle : (5 * Real.sqrt 2 * Real.log 32 + 1) * (m / 100) ≤ (5 * Real.sqrt 2 * Real.log 32 + 1) * m :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        dsimp [m₀] at hy₂_bd; linarith [hy₂_bd.2.2, h1, hle]
      have hQy2_le : ‖P_poly.derivative.eval y₂‖ ≤ h₁ / 2 := by

        have hu_ge : 2 * L ≤ -Real.log (‖P_poly.derivative.eval y₂‖ / hint) := by
          dsimp [Nint, switchingPhaseN] at hy₂_ge
          have hZ_norm : ‖P_poly.derivative.eval y₂ / (hint : ℂ)‖ = ‖P_poly.derivative.eval y₂‖ / hint := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by dsimp [hint, m₀]; positivity)]
          have hZ1 : ‖P_poly.derivative.eval y₂ / (hint : ℂ)‖ < 1 := by
            rw [hZ_norm, div_lt_one (by dsimp [hint, m₀]; positivity)]; exact hy₂_bd.1
          rw [if_pos hZ1, hZ_norm] at hy₂_ge
          set S_exp : ℝ := Real.exp ((P_poly.eval y₂ - y₂ * P_poly.derivative.eval y₂ - v).re / (5 * m₀)) +
              Real.exp (-(P_poly.eval y₂ - y₂ * P_poly.derivative.eval y₂ - v).re / (5 * m₀)) +
              Real.exp ((P_poly.eval y₂ - y₂ * P_poly.derivative.eval y₂ - v).im / (5 * m₀)) +
              Real.exp (-(P_poly.eval y₂ - y₂ * P_poly.derivative.eval y₂ - v).im / (5 * m₀))
          have hge1 : 2 * L ≤ -Real.log (‖P_poly.derivative.eval y₂‖ / hint) -
              (-Real.log (‖P_poly.derivative.eval y₂‖ / hint) + 1 - ‖P_poly.derivative.eval y₂‖ / hint) / 32 * S_exp :=
            (le_max_iff.mp hy₂_ge).resolve_right (not_le_of_gt (by positivity))
          have hPsi_nn : 0 ≤ -Real.log (‖P_poly.derivative.eval y₂‖ / hint) + 1 - ‖P_poly.derivative.eval y₂‖ / hint :=
            (switchingPsi_subharmonic_bounds (div_pos hQy2_pos (by dsimp [hint, m₀]; positivity)) (hZ_norm ▸ hZ1).le).1
          have hS_nn : 0 ≤ S_exp := by dsimp [S_exp]; positivity
          have hterm_nn : 0 ≤ (-Real.log (‖P_poly.derivative.eval y₂‖ / hint) + 1 - ‖P_poly.derivative.eval y₂‖ / hint) / 32 * S_exp :=
            mul_nonneg (div_nonneg hPsi_nn (by norm_num)) hS_nn
          linarith
        have hlog_le : Real.log (‖P_poly.derivative.eval y₂‖ / hint) ≤ Real.log ((1 : ℝ) / (d : ℝ) ^ 2) := by
          rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, Real.log_pow]
          push_cast; linarith [hL_ge_logd]
        have hdiv_le : ‖P_poly.derivative.eval y₂‖ / hint ≤ 1 / (d : ℝ) ^ 2 :=
          (Real.log_le_log_iff (div_pos hQy2_pos (by dsimp [hint, m₀]; positivity)) (by positivity)).mp hlog_le
        have hQ_d2 : ‖P_poly.derivative.eval y₂‖ ≤ m₀ / ((d : ℝ) ^ 2 * S₁) := by
          have := (div_le_iff₀ (show 0 < hint by dsimp [hint, m₀]; positivity)).mp hdiv_le
          dsimp [hint] at this; field_simp [hS₁_pos.ne'] at this ⊢; linarith
        have hfinal : m₀ / ((d : ℝ) ^ 2 * S₁) ≤ m / (4 * R) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)).mp hd2_big
          have h2 : m / (4 * R) * r₀ * (d : ℝ) ^ 2 ≤ m / (4 * R) * S₁ * (d : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS₁_ge_r0 (show (0 : ℝ) ≤ m / (4 * R) by positivity)) (sq_nonneg (d : ℝ))
          have h3 : m / (4 * R) * S₁ * (d : ℝ) ^ 2 * (4 * R) = m * ((d : ℝ) ^ 2 * S₁) := by
            field_simp [hR_pos.ne']
          have h4 := mul_le_mul_of_nonneg_right (h1.trans h2) (show (0 : ℝ) ≤ 4 * R by positivity)
          dsimp [m₀] at h4 ⊢; linarith
        dsimp [h₁]; have hrew : m / (2 * R) / 2 = m / (4 * R) := by ring
        linarith
      have hXy2_m : ‖P_poly.eval y₂ - y₂ * P_poly.derivative.eval y₂ - v‖ ≤ m := by
        have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
        dsimp [m₀] at hy₂_bd hX_m0; linarith [hy₂_bd.2.1]
      have hNfin_y2 : Real.log 2 / 2 ≤ Nfin y₂ :=
        (switching_phase_N_bounds (by dsimp [h₁]; positivity) hm
          (by
            dsimp [h₁]; have h1 := mem_closedBall_zero_iff.mp hy₂_cb
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            exact (mul_le_mul_of_nonneg_right (show ‖y₂‖ ≤ 2 * R by linarith [hσ_hi, hS₁_lt_R]) hm.le).trans (le_of_eq (mul_comm _ _))) rfl).2
          hQy2_pos hQy2_le hXy2_m

      let act0 : Bool := decide (r₀ < min (R / 16) (ρ / 2))
      let act1 : Bool := decide (9 * ρ < min (R / 16) (σ / 2))
      let act2 : Bool := decide (9 * σ < R / 16)
      refine ⟨{
        W := fun j => if j = 0 then H else if j = 1 then Nint else Nfin
        Rad := fun j => if j = 0 then 2 * R else if j = 1 then S₁ else 2 * R
        E := fun j => if j = 0 then max 1 ((48 * Real.pi / 7) * L ^ 12)
                      else if j = 1 then max 1 ((48 * Real.pi / 7) * (2 * L) ^ 2) else E_fin
        active := fun j => if j = 0 then act0 else if j = 1 then act1 else act2
        a := fun j => if j = 0 then r₀ else if j = 1 then 9 * ρ else 9 * σ
        b := fun j => if j = 0 then min (R / 16) (ρ / 2) else if j = 1 then min (R / 16) (σ / 2) else R / 16
        gap1 := (ρ / 2, 9 * ρ)
        gap2 := (σ / 2, 9 * σ)
        hphase := fun j _ => by fin_cases j <;> simp [hH_phase, hNint_phase, hNfin_phase]
        hrad := fun j hj => by
          fin_cases j <;> simp at hj ⊢
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
          · linarith
        horder := fun j hj => by
          fin_cases j <;> simp [act0, act1, act2] at hj ⊢
          · exact ⟨hj.1.le, hj.2.le⟩
          · exact ⟨by linarith, hj.1.le, hj.2.le⟩
          · exact ⟨by linarith, hj.le⟩
        hE_lo := fun j hj => by
          fin_cases j <;> simp [act0, act1, act2] at hj ⊢
          · exact hH_lo
          · exact hNint_lo_9ρ
          · exact lemma_4_1_a_pos_support_lower hNfin_phase hP_ph
              (fun z hz => by
                have h := hN_disj_P h₁ m (by dsimp [h₁]; positivity) le_rfl hm le_rfl z hz
                  (by
                    have h1 : ‖z‖ < 2 * R := mem_ball_zero_iff.mp hz
                    dsimp only [h₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                    exact (mul_le_mul_of_nonneg_right h1.le hm.le).trans (le_of_eq (mul_comm _ _)))
                rwa [mul_comm] at h)
              (by positivity) (by linarith)
              (by rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hy₂_cb; linarith)
              (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hNfin_y2
              (mem_ball_self (by positivity)) hP_pos0
        hE_hi := fun j hj => by
          fin_cases j <;> simp [act0, act1, act2] at hj ⊢
          · have hr0_lt_ρ : r₀ < ρ := by linarith [hj.2]
            have hmin_pos : 0 < min (R / 16) (ρ / 2) := lt_trans hr₀ (lt_min hj.1 hj.2)
            have hmin_lt : 2 * min (R / 16) (ρ / 2) < 2 * R := by have := min_le_left (R / 16) (ρ / 2); linarith
            have hcut := lemma_4_1_a_cutoff_upper hH_phase hmin_pos hmin_lt
            have havg := discAvgSq_le_sq_of_bound hH_phase (by positivity) hmin_lt (by positivity)
              (fun z hz => hH_le_L6 hr0_lt_ρ z (Metric.ball_subset_ball (by have := min_le_right (R / 16) (ρ / 2); linarith) hz))
            have h1 := hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity))
            have hpow : (L ^ 6) ^ 2 = L ^ 12 := by ring
            rw [hpow] at h1; exact Or.inr h1
          · have h9ρ_lt_σ : 9 * ρ < σ := by linarith [hj.2]
            have hmin_pos : 0 < min (R / 16) (σ / 2) := lt_trans (by positivity) (lt_min hj.1 hj.2)
            have hmin_lt : 2 * min (R / 16) (σ / 2) < S₁ := by have := min_le_right (R / 16) (σ / 2); linarith
            have hcut := lemma_4_1_a_cutoff_upper hNint_phase hmin_pos hmin_lt
            have havg := discAvgSq_le_sq_of_bound hNint_phase (by positivity) hmin_lt (by positivity)
              (fun z hz => hNint_le_2L h9ρ_lt_σ z (Metric.ball_subset_ball (by have := min_le_right (R / 16) (σ / 2); linarith) hz))
            exact Or.inr (hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity)))
          · exact hNfin_hi
        hE_pos := fun j => by fin_cases j <;> simp [hEfin_pos, lt_of_lt_of_le zero_lt_one (le_max_left _ _)]
        hgap1_ok := ⟨by positivity, by linarith, by linarith⟩
        hgap2_ok := ⟨by positivity, by linarith, by linarith⟩
        hcover := fun x hx => by
          by_cases h1 : x < ρ / 2
          · right; right; refine ⟨0, ?_, hx.1, lt_min hx.2 h1⟩
            simp [act0]; exact ⟨lt_trans hx.1 hx.2, lt_trans hx.1 h1⟩
          · by_cases h2 : x ≤ 9 * ρ
            · left; exact ⟨not_lt.mp h1, h2⟩
            · by_cases h3 : x < σ / 2
              · right; right; refine ⟨1, ?_, not_le.mp h2, lt_min hx.2 h3⟩
                simp [act1]; exact ⟨lt_trans (not_le.mp h2) hx.2, lt_trans (not_le.mp h2) h3⟩
              · by_cases h4 : x ≤ 9 * σ
                · right; left; exact ⟨not_lt.mp h3, h4⟩
                · right; right; refine ⟨2, ?_, not_le.mp h4, hx.2⟩
                  simp [act2]; exact lt_trans (not_le.mp h4) hx.2
      }, rfl, rfl, rfl, fun z _ _ => rfl, fun j hj z hz => by
        fin_cases j <;> simp at hj ⊢
        · exact mul_eq_zero.mp (hH_disj_P z hz)
        · exact mul_eq_zero.mp (hNint_disj_P S₁ hS₁_ge_r0 hS₁_lt_R.le z hz)
        · exact mul_eq_zero.mp (hN_disj_P h₁ m (by dsimp [h₁]; positivity) le_rfl hm le_rfl z hz
            (by
              have h1 : ‖z‖ < 2 * R := mem_ball_zero_iff.mp hz
              dsimp only [h₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              exact (mul_le_mul_of_nonneg_right h1.le hm.le).trans (le_of_eq (mul_comm _ _)))),
        fun j hj z hz hpos => by
          fin_cases j <;> simp at hj ⊢
          · exact Or.inl (hH_support_lt z hz hpos)
          · exact Or.inr (hN_support_lt (by dsimp [hint, m₀]; positivity) (by dsimp [m₀]; positivity)
              (by dsimp [m₀]; linarith) hS₁_pos (by dsimp only [hint]; rw [div_mul_cancel₀ _ hS₁_pos.ne']) z hz hpos)
          · exact Or.inr (hN_support_lt (by dsimp [h₁]; positivity) hm le_rfl (by positivity)
              (by change m / (2 * R) * (2 * R) ≤ m; rw [div_mul_cancel₀ _ (by positivity)]) z hz hpos)⟩
  ·
    push_neg at hhit
    have hH_hi : dirichletEnergy H 0 (R / 16) ≤ max 1 ((48 * Real.pi / 7) * L ^ 12) := by
      have hcut := lemma_4_1_a_cutoff_upper hH_phase (by positivity : 0 < R / 16) (by linarith)
      have havg := discAvgSq_le_sq_of_bound hH_phase (by positivity : 0 < 2 * (R / 16)) (by linarith)
        (by positivity : 0 ≤ L ^ 6) (fun z hz => (hhit z (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))).le)
      have h1 := hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity))
      have hpow : (L ^ 6) ^ 2 = L ^ 12 := by ring
      rw [hpow] at h1; exact h1.trans (le_max_right _ _)
    refine ⟨{
      W := fun _ => H
      Rad := fun _ => 2 * R
      E := fun j => if j = 0 then max 1 ((48 * Real.pi / 7) * L ^ 12)
                    else if j = 1 then max 1 ((48 * Real.pi / 7) * (2 * L) ^ 2) else E_fin
      active := fun j => decide (j = 0)
      a := fun _ => r₀
      b := fun _ => R / 16
      gap1 := (r₀, r₀)
      gap2 := (r₀, r₀)
      hphase := fun _ _ => hH_phase
      hrad := fun _ _ => by linarith
      horder := fun _ _ => ⟨le_rfl, by linarith, le_rfl⟩
      hE_lo := fun _ _ => hH_lo
      hE_hi := fun j hj => by fin_cases j <;> simp at hj ⊢; exact le_max_iff.mp hH_hi
      hE_pos := fun j => by fin_cases j <;> simp [hEfin_pos, lt_of_lt_of_le zero_lt_one (le_max_left _ _)]
      hgap1_ok := ⟨hr₀, le_rfl, by linarith⟩
      hgap2_ok := ⟨hr₀, le_rfl, by linarith⟩
      hcover := fun x hx => Or.inr (Or.inr ⟨0, by simp, hx⟩)
    }, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ z hz => hH_disj_P z hz,
      fun _ _ z hz hpos => lt_of_lt_of_le (hH_support_lt z hz hpos) (le_max_left _ _)⟩

end DualSmale.Step5a
end
