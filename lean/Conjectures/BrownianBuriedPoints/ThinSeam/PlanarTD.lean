import Conjectures.BrownianBuriedPoints.ThinSeam.PlanarConn

namespace BrownianBuriedPointsThinSeam

noncomputable section

open Set Filter Topology
open scoped Classical

private lemma continuous_bhL : Continuous bhL := by
  refine continuous_pi fun n => ?_
  rw [continuous_discrete_rng]
  intro b
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.mem_of_superset ((isOpen_cyl x (n + 1)).mem_nhds (fun _ _ => rfl)) fun y hy => ?_
  have heq : bhL y n = bhL x n := by
    unfold bhL
    have hiff : (∃ i < n, y i = true) ↔ (∃ i < n, x i = true) :=
      exists_congr fun i => and_congr_right fun hi => by rw [hy i (Nat.lt_succ_of_lt hi)]
    rw [hy n (Nat.lt_succ_self n)]
    by_cases h1 : ∃ i < n, x i = true
    · have _h2 : ∃ i < n, y i = true := hiff.mpr h1
      split_ifs; rfl
    · have _h2 : ¬ ∃ i < n, y i = true := fun h => h1 (hiff.mp h)
      split_ifs; rfl
  exact heq.trans hx

private lemma bhL_invol (z : Cant) : bhL (bhL z) = z := by
  ext n
  have hsame : (∃ i < n, bhL z i = true) ↔ (∃ i < n, z i = true) := by
    constructor
    · rintro ⟨i, hi, hti⟩
      by_cases hprev : ∃ j < i, z j = true
      · obtain ⟨j, hj, hzj⟩ := hprev; exact ⟨j, lt_trans hj hi, hzj⟩
      · refine ⟨i, hi, ?_⟩
        unfold bhL at hti; simp only [hprev, ↓reduceIte] at hti; exact hti
    · rintro ⟨i, hi, hti⟩
      let m := Nat.find (⟨i, hti⟩ : ∃ j, z j = true)
      have hm_le : m ≤ i := Nat.find_min' _ hti
      have hm_lt : m < n := lt_of_le_of_lt hm_le hi
      have hm_true : z m = true := Nat.find_spec (⟨i, hti⟩ : ∃ j, z j = true)
      refine ⟨m, hm_lt, ?_⟩
      unfold bhL
      have hno : ¬ ∃ j < m, z j = true := fun ⟨j, hj, hzj⟩ => Nat.find_min _ hj hzj
      simp only [hno, ↓reduceIte]; exact hm_true
  unfold bhL
  split_ifs with h1 h2 h2
  · exact Bool.not_not (z n)
  · exact (h2 (hsame.mp h1)).elim
  · exact (h1 (hsame.mpr h2)).elim
  · rfl

private def pairKey (z : Cant) : ℝ := min (cEmb z) (cEmb (bhL z))

private lemma continuous_pairKey : Continuous pairKey :=
  continuous_cEmb.min (continuous_cEmb.comp continuous_bhL)

private lemma pairKey_bhL (z : Cant) : pairKey (bhL z) = pairKey z := by
  unfold pairKey; rw [bhL_invol, min_comm]

private lemma pairKey_eq_iff (z₁ z₂ : Cant) : pairKey z₁ = pairKey z₂ ↔ z₁ = z₂ ∨ z₁ = bhL z₂ := by
  constructor
  · intro heq
    unfold pairKey at heq
    rcases le_total (cEmb z₁) (cEmb (bhL z₁)) with h1 | h1 <;>
    rcases le_total (cEmb z₂) (cEmb (bhL z₂)) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2] at heq; exact Or.inl (cEmb_injective heq)
    · rw [min_eq_left h1, min_eq_right h2] at heq; exact Or.inr (cEmb_injective heq)
    · rw [min_eq_right h1, min_eq_left h2] at heq
      have h : bhL z₁ = z₂ := cEmb_injective heq
      exact Or.inr (by rw [← h, bhL_invol])
    · rw [min_eq_right h1, min_eq_right h2] at heq
      have h : bhL z₁ = bhL z₂ := cEmb_injective heq
      exact Or.inl (by rw [← bhL_invol z₁, h, bhL_invol])
  · rintro (rfl | rfl)
    · rfl
    · exact pairKey_bhL z₂

private lemma pairKey_lowerCantL (k : ℕ) (w : Cant) : pairKey (lowerCantL k w) = cEmb (lowerCantL k w) := by
  unfold pairKey
  rw [bhL_lowerCantL, min_eq_left]
  rw [cEmb_lowerCantL, cEmb_lowerCantR]
  have hpow : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
  have hc := cEmb_le_one w
  nlinarith

private lemma bhL_all_false : bhL (fun _ => false) = fun _ => false := by
  ext n
  have hno : ¬ ∃ i < n, (fun _ : ℕ => false) i = true := by rintro ⟨_, _, hc⟩; simp at hc
  unfold bhL; simp only [hno, ↓reduceIte]

private lemma pairKey_all_false : pairKey (fun _ => false) = 0 := by
  have h0 : cEmb (fun _ => false) = 0 := (tsum_congr fun n => by simp).trans tsum_zero
  unfold pairKey; rw [bhL_all_false, h0, min_self]

private lemma ΦB_im_eq_zero_imp (p : Strip) (him0 : (ΦB p).im = 0) : p.2.1 = 0 ∨ p.2.1 = 1 := by
  change rB p.1 p.2.1 * Real.sin (Real.pi * p.2.1) = 0 at him0
  have hsin0 : Real.sin (Real.pi * p.2.1) = 0 :=
    (mul_eq_zero.mp him0).resolve_left (by linarith [(rB_bounds p.1 p.2.1).1])
  by_contra hnot; push Not at hnot
  have hpos := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (lt_of_le_of_ne p.2.2.1 (Ne.symm hnot.1)))
    (by nlinarith [Real.pi_pos, lt_of_le_of_ne p.2.2.2 hnot.2])
  linarith

private lemma ψLow_im_eq_zero_imp (k : ℕ) (p : Strip) (him0 : (ψLow k p).im = 0) :
    p.2.1 = 0 ∨ p.2.1 = 1 := by
  change -(radK k p.1 * Real.sin (Real.pi * p.2.1)) = 0 at him0
  have hpow : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
  have hsin0 : Real.sin (Real.pi * p.2.1) = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp him0)).resolve_left
      (ne_of_gt (mul_pos (by linarith [(rBase_bounds p.1).1]) hpow))
  by_contra hnot; push Not at hnot
  have hpos := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (lt_of_le_of_ne p.2.2.1 (Ne.symm hnot.1)))
    (by nlinarith [Real.pi_pos, lt_of_le_of_ne p.2.2.2 hnot.2])
  linarith

private def B_up : Set ℂ := ΦB '' (V_strip ∪ P01_strip)

private lemma VP_no_half {p : Strip} (hp : p ∈ V_strip ∪ P01_strip) :
    p.2.1 < 1 / 2 ∨ 1 / 2 < p.2.1 := by
  have hb := y0_y1_bounds p.1
  rcases hp with (hlt | hgt) | (h0 | h1)
  · dsimp only [stripVal] at hlt; exact Or.inl (by linarith [hb.2.1, y0Lo_le_y0Hi p.1])
  · dsimp only [stripVal] at hgt; exact Or.inr (by linarith [hb.2.2.1, y1Lo_le_y1Hi p.1])
  · have h := (patchDplus_sub_box P₀ h0).2; dsimp only [stripVal, P₀] at h; exact Or.inl (by linarith [h.2])
  · have h := (patchDplus_sub_box P₁ h1).2; dsimp only [stripVal, P₁] at h; exact Or.inr (by linarith [h.1])

private def upKey (p : Strip) : ℝ :=
  if p.2.1 ≤ 1 / 2 then pairKey (consCant false p.1) else pairKey (consCant true (bhU p.1))

private lemma continuousOn_upKey : ContinuousOn upKey (V_strip ∪ P01_strip) := by
  intro p hp
  rcases VP_no_half hp with hlt | hgt
  · have hop : IsOpen { q : Strip | q.2.1 < 1 / 2 } :=
      isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)
    have hev : upKey =ᶠ[𝓝 p] fun q => pairKey (consCant false q.1) :=
      Filter.mem_of_superset (hop.mem_nhds hlt) fun q hq => by
        change q.2.1 < 1 / 2 at hq
        change (if q.2.1 ≤ 1 / 2 then pairKey (consCant false q.1) else pairKey (consCant true (bhU q.1))) =
          pairKey (consCant false q.1)
        have hle : q.2.1 ≤ 1 / 2 := le_of_lt hq; simp only [hle, ↓reduceIte]
    have hcons : Continuous (fun q : Strip => consCant false q.1) :=
      continuous_pi fun n => by
        cases n with
        | zero => exact continuous_const
        | succ m => exact (continuous_apply m).comp continuous_fst
    exact ((continuous_pairKey.comp hcons).continuousAt.congr hev.symm).continuousWithinAt
  · have hop : IsOpen { q : Strip | (1 / 2 : ℝ) < q.2.1 } :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    have hev : upKey =ᶠ[𝓝 p] fun q => pairKey (consCant true (bhU q.1)) :=
      Filter.mem_of_superset (hop.mem_nhds hgt) fun q hq => by
        change (1 / 2 : ℝ) < q.2.1 at hq
        change (if q.2.1 ≤ 1 / 2 then pairKey (consCant false q.1) else pairKey (consCant true (bhU q.1))) =
          pairKey (consCant true (bhU q.1))
        have hnle : ¬ q.2.1 ≤ 1 / 2 := not_le.mpr hq; simp only [hnle, ↓reduceIte]
    have hcons : Continuous (fun q : Strip => consCant true (bhU q.1)) :=
      continuous_pi fun n => by
        cases n with
        | zero => exact continuous_const
        | succ m => exact (continuous_of_discreteTopology (f := not)).comp ((continuous_apply m).comp continuous_fst)
    exact ((continuous_pairKey.comp hcons).continuousAt.congr hev.symm).continuousWithinAt

private def πB (z : B_plan) : ℝ :=
  if h : z.1 ∈ B_up then upKey h.choose
  else
    if h0 : z.1 = 0 then 0
    else
      have hU : z.1 ∈ ⋃ k : ℕ, ψLow k '' Set.univ := (z.2.resolve_left h).resolve_left h0
      cEmb (lowerCantL (Set.mem_iUnion.mp hU).choose (Set.mem_iUnion.mp hU).choose_spec.choose.1)

private lemma πB_on_Bup (p : Strip) (hp : p ∈ V_strip ∪ P01_strip) (hz : ΦB p ∈ B_plan) :
    πB ⟨ΦB p, hz⟩ = upKey p := by
  have hmem : ΦB p ∈ B_up := ⟨p, hp, rfl⟩
  unfold πB
  simp only [hmem, ↓reduceDIte]
  rw [ΦB_injective hmem.choose_spec.2]

private lemma πB_on_zero (hz : (0 : ℂ) ∈ B_plan) : πB ⟨0, hz⟩ = 0 := by
  by_cases hmem : (0 : ℂ) ∈ B_up
  · obtain ⟨p, hpVP, hp0⟩ := hmem
    have h0c : ΦB (fun _ => false, ⟨0, by norm_num, by norm_num⟩) = 0 := by
      rw [ΦB_at_zero]
      have : cEmb (consCant false (fun _ => false)) = 0 := (tsum_congr fun n => by
        cases n with | zero => simp [consCant] | succ _ => simp [consCant]).trans tsum_zero
      simp [this]
    have hpeq : p = (fun _ => false, ⟨0, by norm_num, by norm_num⟩) := ΦB_injective (hp0.trans h0c.symm)
    have hsub_eq : (⟨0, hz⟩ : B_plan) = ⟨ΦB p, hp0.symm ▸ hz⟩ := Subtype.ext hp0.symm
    rw [hsub_eq, πB_on_Bup p hpVP, hpeq]
    have hcf : consCant false (fun _ => false) = fun _ => false := by
      ext n; cases n with | zero => rfl | succ _ => rfl
    unfold upKey; simp [hcf, pairKey_all_false]
  · unfold πB; simp [hmem]

private lemma πB_on_low (k : ℕ) (p : Strip) (hz : ψLow k p ∈ B_plan) :
    πB ⟨ψLow k p, hz⟩ = cEmb (lowerCantL k p.1) := by
  by_cases hmem : ψLow k p ∈ B_up
  · obtain ⟨q, hqVP, hq⟩ := hmem
    have him0 : (ψLow k p).im = 0 := le_antisymm (ψLow_im_nonpos k p) (hq ▸ ΦB_im_nonneg q)
    have hp01 : p.2.1 = 0 ∨ p.2.1 = 1 := ψLow_im_eq_zero_imp k p him0
    have hq01 : q.2.1 = 0 ∨ q.2.1 = 1 := ΦB_im_eq_zero_imp q (by rw [hq, him0])
    have hsub_eq : (⟨ψLow k p, hz⟩ : B_plan) = ⟨ΦB q, hq.symm ▸ hz⟩ := Subtype.ext hq.symm
    rw [hsub_eq, πB_on_Bup q hqVP]
    rcases hq01 with hq0 | hq1
    · have hq_eq : q = (q.1, ⟨0, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext rfl hq0)
      rw [hq_eq, ΦB_at_zero] at hq
      have hle : q.2.1 ≤ 1 / 2 := by linarith
      have hup_q : upKey q = pairKey (consCant false q.1) := by unfold upKey; simp only [hle, ↓reduceIte]
      rw [hup_q]
      rcases hp01 with hp0 | hp1
      · have hp_eq : p = (p.1, ⟨0, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext rfl hp0)
        rw [hp_eq, ψLow_at_zero] at hq
        rw [cEmb_injective (Complex.ofReal_inj.mp hq), pairKey_lowerCantL]
      · have hp_eq : p = (p.1, ⟨1, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext rfl hp1)
        rw [hp_eq, ψLow_at_one] at hq
        rw [cEmb_injective (Complex.ofReal_inj.mp hq), ← bhL_lowerCantL, pairKey_bhL, pairKey_lowerCantL]
    · have hq_eq : q = (q.1, ⟨1, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext rfl hq1)
      rw [hq_eq, ΦB_at_one] at hq
      have hnle : ¬ q.2.1 ≤ 1 / 2 := by linarith
      have hup_q : upKey q = pairKey (consCant true (bhU q.1)) := by unfold upKey; simp only [hnle, ↓reduceIte]
      rw [hup_q]
      rcases hp01 with hp0 | hp1
      · have hp_eq : p = (p.1, ⟨0, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext rfl hp0)
        rw [hp_eq, ψLow_at_zero] at hq
        rw [cEmb_injective (Complex.ofReal_inj.mp hq), pairKey_lowerCantL]
      · have hp_eq : p = (p.1, ⟨1, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext rfl hp1)
        rw [hp_eq, ψLow_at_one] at hq
        rw [cEmb_injective (Complex.ofReal_inj.mp hq), ← bhL_lowerCantL, pairKey_bhL, pairKey_lowerCantL]
  · have hne0 : ψLow k p ≠ 0 := fun h0 => by
      have hre := (ψLow_re_bounds k p).1; rw [h0] at hre; simp at hre
      have : (0 : ℝ) < ((256 : ℝ) ^ (k + 1))⁻¹ := by positivity
      linarith
    unfold πB; simp only [hmem, hne0, ↓reduceDIte]
    have hlow_eq : ∀ (k' : ℕ) (q' : Strip), ψLow k' q' = ψLow k p →
        cEmb (lowerCantL k' q'.1) = cEmb (lowerCantL k p.1) := by
      intro k' q' hq'
      have hk_eq : k' = k := by by_contra hne; exact ψLow_disjoint_of_ne hne _ _ hq'
      subst hk_eq
      rw [ψLow_inj k' hq']
    have hU : ψLow k p ∈ ⋃ j : ℕ, ψLow j '' Set.univ := Set.mem_iUnion.mpr ⟨k, p, Set.mem_univ _, rfl⟩
    exact hlow_eq _ _ (Set.mem_iUnion.mp hU).choose_spec.choose_spec.2

private lemma isClosed_Ylow_inter_preimage_πB {F : Set ℝ} (hF : IsClosed F) :
    IsClosed (Subtype.val '' ((Subtype.val ⁻¹' Y_low : Set B_plan) ∩ πB ⁻¹' F)) := by
  let F2 : Set B_plan := Subtype.val ⁻¹' Y_low
  rw [← closure_subset_iff_isClosed]
  intro w hw_cl
  have hwY : w ∈ Y_low :=
    isCompact_Y_low.isClosed.closure_eq ▸ closure_mono (fun _ hz => by rcases hz with ⟨_, ⟨h, _⟩, rfl⟩; exact h) hw_cl
  by_cases hw0 : w = 0
  · subst hw0
    have h0F : (0 : ℝ) ∈ F := by
      rw [← hF.closure_eq, mem_closure_iff]
      intro O hO h0O
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO 0 h0O
      obtain ⟨M, hM⟩ := exists_pow_inv_256_lt 1 (ε / 2) (half_pos hε)
      let delta := ((256 : ℝ)⁻¹) ^ (M + 4)
      have hdelta : 0 < delta := by dsimp only [delta]; positivity
      obtain ⟨v, hvB, ⟨z, ⟨hzY, hzF⟩, rfl⟩⟩ := mem_closure_iff.mp hw_cl
        (Metric.ball 0 delta) Metric.isOpen_ball (Metric.mem_ball_self hdelta)
      refine ⟨πB z, hball ?_, hzF⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      rcases hzY with hz0 | hzU
      · have hz_eq : z = ⟨0, hz0 ▸ z.2⟩ := Subtype.ext hz0
        rw [hz_eq, πB_on_zero, abs_zero]; exact hε
      · obtain ⟨k, p, _, hpz⟩ := Set.mem_iUnion.mp hzU
        have hz_eq : z = ⟨ψLow k p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, πB_on_low]
        have hre := (ψLow_re_bounds k p).1
        rw [Metric.mem_ball, dist_zero_right] at hvB
        have hle_n : (ψLow k p).re ≤ ‖ψLow k p‖ := Complex.re_le_norm _
        rw [hpz] at hre hle_n
        have hbound : 255 * ((256 : ℝ)⁻¹) ^ (k + 1) < delta := lt_of_le_of_lt (le_trans hre hle_n) hvB
        have hk_ge : M + 3 ≤ k := by
          by_contra hlt
          have hpow : ((256 : ℝ)⁻¹) ^ (M + 4) ≤ ((256 : ℝ)⁻¹) ^ (k + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          have hpos : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
          dsimp only [delta] at hbound; linarith
        have hc_le : cEmb (lowerCantL k p.1) ≤ ((256 : ℝ)⁻¹) ^ k := by
          rw [cEmb_lowerCantL]
          have h1 := cEmb_le_one p.1
          have hpow : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
          have h256 : 256 * ((256 : ℝ)⁻¹) ^ (k + 1) = ((256 : ℝ)⁻¹) ^ k := by rw [pow_succ']; ring
          nlinarith
        have hlt := hM (k - 3) (by omega)
        rw [show k - 3 + 3 = k by omega, one_mul] at hlt
        rw [abs_of_nonneg (cEmb_nonneg _)]; linarith
    have h0B : (0 : ℂ) ∈ B_plan := Or.inr (Or.inl rfl)
    refine ⟨⟨0, h0B⟩, ⟨Or.inl rfl, ?_⟩, rfl⟩
    change πB ⟨0, h0B⟩ ∈ F; rw [πB_on_zero]; exact h0F
  · obtain ⟨k, p, _, rfl⟩ := Set.mem_iUnion.mp (hwY.resolve_left hw0)
    have hkF : cEmb (lowerCantL k p.1) ∈ F := by
      let Lk : Set ℂ := ψLow k '' { q : Strip | cEmb (lowerCantL k q.1) ∈ F }
      have hLk_cl : IsClosed Lk := by
        have hpre_cl : IsClosed { q : Strip | cEmb (lowerCantL k q.1) ∈ F } := by
          have hlc_cont : Continuous (fun q : Strip => lowerCantL k q.1) :=
            continuous_pi fun n => by
              unfold lowerCantL; split_ifs <;>
                [exact continuous_const; exact continuous_const; exact continuous_const;
                  exact (continuous_apply _).comp continuous_fst]
          exact hF.preimage (continuous_cEmb.comp hlc_cont)
        exact (hpre_cl.isCompact.image (continuous_ψLow k)).isClosed
      let delta := min (255 * ((256 : ℝ)⁻¹) ^ (k + 1) / 2)
        (min (254 * ((256 : ℝ)⁻¹) ^ (k + 1) / 2) (254 * ((256 : ℝ)⁻¹) ^ (k + 2) / 2))
      have hdelta : 0 < delta := by dsimp only [delta]; positivity
      have hball_sub : Metric.ball (ψLow k p) delta ∩ (Subtype.val '' (F2 ∩ πB ⁻¹' F)) ⊆ Lk := by
        rintro v ⟨hvB, z, ⟨hzY, hzF⟩, rfl⟩
        rcases hzY with hz0 | hzU
        · rw [Set.mem_singleton_iff] at hz0; rw [hz0, Metric.mem_ball, dist_zero_left] at hvB
          have h1 := (ψLow_re_bounds k p).1
          have h2 := Complex.re_le_norm (ψLow k p)
          have hd1 : delta ≤ 255 * ((256 : ℝ)⁻¹) ^ (k + 1) / 2 := min_le_left _ _
          linarith
        · obtain ⟨j, q, _, hqz⟩ := Set.mem_iUnion.mp hzU
          have hjk : j = k := by
            by_contra hne
            have hre_k := ψLow_re_bounds k p
            have hre_j := ψLow_re_bounds j q
            rw [Metric.mem_ball, Complex.dist_eq] at hvB
            have hre_dist : |(ψLow j q).re - (ψLow k p).re| < delta := by
              rw [← Complex.sub_re]; exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (hqz ▸ hvB)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hpow : ((256 : ℝ)⁻¹) ^ k ≤ ((256 : ℝ)⁻¹) ^ (j + 1) :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
              have h256 : 256 * ((256 : ℝ)⁻¹) ^ (k + 1) = ((256 : ℝ)⁻¹) ^ k := by rw [pow_succ']; ring
              have hd2 : delta ≤ 254 * ((256 : ℝ)⁻¹) ^ (k + 1) / 2 :=
                le_trans (min_le_right _ _) (min_le_left _ _)
              have hpow2 : ((256 : ℝ)⁻¹) ^ (k + 1) ≤ ((256 : ℝ)⁻¹) ^ (j + 1) :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
              have hpos_j : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (j + 1) := by positivity
              linarith [(abs_lt.mp hre_dist).2]
            · have hpow : ((256 : ℝ)⁻¹) ^ j ≤ ((256 : ℝ)⁻¹) ^ (k + 1) :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
              have h256 : 256 * ((256 : ℝ)⁻¹) ^ (j + 1) = ((256 : ℝ)⁻¹) ^ j := by rw [pow_succ']; ring
              have hd3 : delta ≤ 254 * ((256 : ℝ)⁻¹) ^ (k + 2) / 2 :=
                le_trans (min_le_right _ _) (min_le_right _ _)
              have hpow3 : ((256 : ℝ)⁻¹) ^ (k + 2) ≤ ((256 : ℝ)⁻¹) ^ (k + 1) :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
              have hpos_k : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
              linarith [(abs_lt.mp hre_dist).1]
          subst hjk
          refine ⟨q, ?_, hqz⟩
          have hz_eq : z = ⟨ψLow j q, hqz ▸ z.2⟩ := Subtype.ext hqz.symm
          change πB z ∈ F at hzF
          rw [hz_eq, πB_on_low] at hzF; exact hzF
      have hpLk : ψLow k p ∈ Lk := by
        rw [← hLk_cl.closure_eq, mem_closure_iff]
        intro O hO hpO
        obtain ⟨v, ⟨hvO, hvB⟩, hvS⟩ := mem_closure_iff.mp hw_cl
          (O ∩ Metric.ball (ψLow k p) delta) (hO.inter Metric.isOpen_ball) ⟨hpO, Metric.mem_ball_self hdelta⟩
        exact ⟨v, hvO, hball_sub ⟨hvB, hvS⟩⟩
      obtain ⟨q, hqF, hqp⟩ := hpLk
      rwa [← ψLow_inj k hqp]
    have hψY : ψLow k p ∈ Y_low := Or.inr (Set.mem_iUnion.mpr ⟨k, p, Set.mem_univ _, rfl⟩)
    have hψB : ψLow k p ∈ B_plan := Or.inr hψY
    refine ⟨⟨ψLow k p, hψB⟩, ⟨hψY, ?_⟩, rfl⟩
    change πB ⟨ψLow k p, hψB⟩ ∈ F; rw [πB_on_low]; exact hkF

private lemma continuous_πB : Continuous πB := by
  rw [continuous_iff_isClosed]
  intro F hF
  let F1 : Set B_plan := Subtype.val ⁻¹' B_up
  let F2 : Set B_plan := Subtype.val ⁻¹' Y_low
  have heq : πB ⁻¹' F = (F1 ∩ πB ⁻¹' F) ∪ (F2 ∩ πB ⁻¹' F) := by
    ext z; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, F1, F2]
    rcases z.2 with h1 | h2
    · exact ⟨fun h => Or.inl ⟨h1, h⟩, fun h => h.elim And.right And.right⟩
    · exact ⟨fun h => Or.inr ⟨h2, h⟩, fun h => h.elim And.right And.right⟩
  rw [heq]
  have hcl1 : IsClosed (F1 ∩ πB ⁻¹' F) := by
    have hsub_cl : IsClosed ((V_strip ∪ P01_strip) ∩ upKey ⁻¹' F) :=
      continuousOn_upKey.preimage_isClosed_of_isClosed isClosed_V_union_P01 hF
    have him_cl : IsClosed (ΦB '' ((V_strip ∪ P01_strip) ∩ upKey ⁻¹' F)) :=
      (hsub_cl.isCompact.image_of_continuousOn (continuousOn_ΦB.mono Set.inter_subset_left)).isClosed
    have hset : F1 ∩ πB ⁻¹' F = Subtype.val ⁻¹' (ΦB '' ((V_strip ∪ P01_strip) ∩ upKey ⁻¹' F)) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, F1]
      constructor
      · rintro ⟨⟨p, hpVP, hpz⟩, hzF⟩
        refine ⟨p, ⟨hpVP, ?_⟩, hpz⟩
        have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, πB_on_Bup p hpVP] at hzF; exact hzF
      · rintro ⟨p, ⟨hpVP, hpF⟩, hpz⟩
        refine ⟨⟨p, hpVP, hpz⟩, ?_⟩
        have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, πB_on_Bup p hpVP]; exact hpF
    rw [hset]; exact him_cl.preimage continuous_subtype_val
  have hcl2 : IsClosed (F2 ∩ πB ⁻¹' F) := by
    have hset : F2 ∩ πB ⁻¹' F = Subtype.val ⁻¹' (Subtype.val '' (F2 ∩ πB ⁻¹' F)) :=
      (Set.preimage_image_eq _ Subtype.val_injective).symm
    rw [hset]; exact (isClosed_Ylow_inter_preimage_πB hF).preimage continuous_subtype_val
  exact hcl1.union hcl2

private lemma πB_mem_cEmb (z : B_plan) : πB z ∈ cEmb '' Set.univ := by
  rcases z.2 with ⟨p, hpVP, hpz⟩ | (hz0 | hzU)
  · have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
    rw [hz_eq, πB_on_Bup p hpVP]
    unfold upKey pairKey
    split_ifs
    · rcases le_total (cEmb (consCant false p.1)) (cEmb (bhL (consCant false p.1))) with h | h
      · rw [min_eq_left h]; exact ⟨_, Set.mem_univ _, rfl⟩
      · rw [min_eq_right h]; exact ⟨_, Set.mem_univ _, rfl⟩
    · rcases le_total (cEmb (consCant true (bhU p.1))) (cEmb (bhL (consCant true (bhU p.1)))) with h | h
      · rw [min_eq_left h]; exact ⟨_, Set.mem_univ _, rfl⟩
      · rw [min_eq_right h]; exact ⟨_, Set.mem_univ _, rfl⟩
  · have hz_eq : z = ⟨0, hz0 ▸ z.2⟩ := Subtype.ext hz0
    rw [hz_eq, πB_on_zero]
    exact ⟨fun _ => false, Set.mem_univ _, (tsum_congr fun n => by simp).trans tsum_zero⟩
  · obtain ⟨k, p, _, hpz⟩ := Set.mem_iUnion.mp hzU
    have hz_eq : z = ⟨ψLow k p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
    rw [hz_eq, πB_on_low]
    exact ⟨lowerCantL k p.1, Set.mem_univ _, rfl⟩

private lemma isTotallyDisconnected_cEmb_univ : IsTotallyDisconnected (cEmb '' Set.univ) := by
  intro t ht hpre a ha b hb
  have hemb := continuous_cEmb.isClosedEmbedding cEmb_injective
  have ht_rg : t ⊆ Set.range cEmb := fun y hy => by obtain ⟨x, _, rfl⟩ := ht hy; exact ⟨x, rfl⟩
  have hpre' : IsPreconnected (cEmb ⁻¹' t) :=
    hemb.isEmbedding.isInducing.isPreconnected_image.mp
      ((Set.image_preimage_eq_iff.mpr ht_rg).symm ▸ hpre)
  obtain ⟨x1, rfl⟩ := ht_rg ha
  obtain ⟨x2, rfl⟩ := ht_rg hb
  exact congrArg cEmb (isTotallyDisconnected_cant _ (Set.subset_univ _) hpre' ha hb)

private lemma ΦB_mem_base_of_mem_CB_J {p : Strip} (hpVP : p ∈ V_strip ∪ P01_strip)
    (hp : ΦB p ∈ (C_plan ∩ B_plan) ∪ (A_plan ∩ B_plan)) :
    stripVal p ∈ X_core ∪ (Set.univ ×ˢ ({0, 1} : Set ℝ)) ∪ patchJ P₀ ∪ patchJ P₁ := by
  rcases hp with ⟨hzC, _⟩ | hzJ
  · rcases hzC with ((((⟨q, ⟨hqX, hqU⟩, hq⟩ | ⟨q, ⟨hqX, _⟩, hq⟩) | ⟨q, hqS, hq⟩) | h0) | hU)
    · obtain ⟨rfl, _⟩ := (ΦA_eq_ΦB_iff (Or.inl hqU) hpVP).mp hq
      exact Or.inl (Or.inl (Or.inl hqX))
    · exact Or.inl (Or.inl (Or.inl (ΦB_injective hq ▸ hqX)))
    · have hqP : q ∈ P01_strip := by
        rcases hqS with h | h; exact Or.inl (patchS_sub_Dplus _ h); exact Or.inr (patchS_sub_Dplus _ h)
      obtain ⟨rfl, hqJ⟩ := (ΦA_eq_ΦB_iff (Or.inr hqP) hpVP).mp hq
      rcases hqJ with h0' | h1'; exact Or.inl (Or.inr h0'); exact Or.inr h1'
    · rw [Set.mem_singleton_iff] at h0
      have hp01 := ΦB_im_eq_zero_imp p (by rw [h0]; simp)
      exact Or.inl (Or.inl (Or.inr ⟨Set.mem_univ _, hp01⟩))
    · obtain ⟨j, q, _, hq⟩ := Set.mem_iUnion.mp hU
      have hp01 := ΦB_im_eq_zero_imp p (le_antisymm (hq ▸ ψLow_im_nonpos j q) (ΦB_im_nonneg p))
      exact Or.inl (Or.inl (Or.inr ⟨Set.mem_univ _, hp01⟩))
  · rw [A_inter_B_plan_eq] at hzJ
    obtain ⟨q, hqJ, hq⟩ := hzJ
    have hqP : q ∈ P01_strip := by
      rcases hqJ with (h | h) | (h | h)
      · exact Or.inl (patchD_sub_Dplus _ h)
      · exact Or.inl (patchS_sub_Dplus _ h)
      · exact Or.inr (patchD_sub_Dplus _ h)
      · exact Or.inr (patchS_sub_Dplus _ h)
    obtain ⟨rfl, _⟩ := (ΦA_eq_ΦB_iff (Or.inr hqP) hpVP).mp hq
    rcases hqJ with h0 | h1; exact Or.inl (Or.inr h0); exact Or.inr h1

private lemma td_CB_case_zero {s : Set ℂ}
    (hs : s ⊆ (C_plan ∩ B_plan) ∪ (A_plan ∩ B_plan)) (hpre : IsPreconnected s)
    (hsB : s ⊆ B_plan) (hall0 : ∀ z (hz : z ∈ s), πB ⟨z, hsB hz⟩ = 0) : s.Subsingleton := by
  have hs_sub : s ⊆ ΦB '' (V_strip ∪ P01_strip) := by
    intro z hz
    have hcz : πB ⟨z, hsB hz⟩ = 0 := hall0 z hz
    rcases hsB hz with ⟨p, hpVP, hpz⟩ | (hz0 | hzU)
    · exact ⟨p, hpVP, hpz⟩
    · rw [Set.mem_singleton_iff] at hz0; subst hz0
      let p0 : Strip := (fun _ => false, ⟨0, by norm_num, by norm_num⟩)
      refine ⟨p0, Or.inl (Or.inl (lt_trans (by norm_num : (0 : ℝ) < 1 / 5) (y0_y1_bounds _).1)), ?_⟩
      rw [ΦB_at_zero]
      have : cEmb (consCant false (fun _ => false)) = 0 := (tsum_congr fun n => by
        cases n with | zero => simp [consCant] | succ _ => simp [consCant]).trans tsum_zero
      simp [this]
    · exfalso
      obtain ⟨k, p, _, hpz⟩ := Set.mem_iUnion.mp hzU
      have hz_eq : (⟨z, hsB hz⟩ : B_plan) = ⟨ψLow k p, hpz ▸ hsB hz⟩ := Subtype.ext hpz.symm
      rw [hz_eq, πB_on_low, cEmb_lowerCantL] at hcz
      have hpow : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
      nlinarith [cEmb_nonneg p.1]
  have : CompactSpace (V_strip ∪ P01_strip : Set Strip) :=
    isCompact_iff_compactSpace.mp isClosed_V_union_P01.isCompact
  let gB : (V_strip ∪ P01_strip : Set Strip) → ℂ := fun p => ΦB p.1
  have hgB_emb := (continuousOn_iff_continuous_domRestrict.mp continuousOn_ΦB).isClosedEmbedding
    (fun a b h => Subtype.ext (ΦB_injective h))
  have hs_rg : s ⊆ Set.range gB := fun z hz => by
    obtain ⟨p, hpVP, rfl⟩ := hs_sub hz; exact ⟨⟨p, hpVP⟩, rfl⟩
  let sB' : Set (V_strip ∪ P01_strip : Set Strip) := gB ⁻¹' s
  have hsB'_pre : IsPreconnected sB' :=
    hgB_emb.isEmbedding.isInducing.isPreconnected_image.mp
      ((Set.image_preimage_eq_iff.mpr hs_rg).symm ▸ hpre)
  have hsub := isTotallyDisconnected_X_core_union_J01 _ (by
    rintro _ ⟨⟨p, hpVP⟩, hps, rfl⟩
    exact ΦB_mem_base_of_mem_CB_J hpVP (hs hps))
    (hsB'_pre.image _ (continuous_stripVal.comp continuous_subtype_val).continuousOn)
  intro z₁ hz₁ z₂ hz₂
  obtain ⟨u₁, hu₁⟩ := hs_rg hz₁
  obtain ⟨u₂, hu₂⟩ := hs_rg hz₂
  rw [← hu₁, ← hu₂]
  exact congrArg ΦB (stripVal_injective (hsub ⟨u₁, by change gB u₁ ∈ s; rwa [hu₁], rfl⟩ ⟨u₂, by change gB u₂ ∈ s; rwa [hu₂], rfl⟩))

private def xL_kw (k : ℕ) (w : Cant) : Cant :=
  if k = 0 then fun n => !(lowerCantL k w (n + 1)) else fun n => lowerCantL k w (n + 1)

private def xR_kw (k : ℕ) (w : Cant) : Cant :=
  if k = 0 then fun n => !(lowerCantR k w (n + 1)) else fun n => lowerCantR k w (n + 1)

private lemma cons_xL_kw (k : ℕ) (w : Cant) :
    (if k = 0 then consCant true (bhU (xL_kw k w)) else consCant false (xL_kw k w)) = lowerCantL k w := by
  ext n; cases k with
  | zero =>
    simp only [↓reduceIte, xL_kw]
    cases n with
    | zero => simp [consCant, lowerCantL]
    | succ m => simp [consCant, bhU]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, xL_kw]
    cases n with
    | zero => simp [consCant, lowerCantL]
    | succ r => rfl

private lemma cons_xR_kw (k : ℕ) (w : Cant) :
    (if k = 0 then consCant true (bhU (xR_kw k w)) else consCant false (xR_kw k w)) = lowerCantR k w := by
  ext n; cases k with
  | zero =>
    simp only [↓reduceIte, xR_kw]
    cases n with
    | zero => simp [consCant, lowerCantR]
    | succ m => simp [consCant, bhU]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, xR_kw]
    cases n with
    | zero => simp [consCant, lowerCantR]
    | succ r => rfl

private lemma xL_ne_xR_kw (k : ℕ) (w : Cant) : xL_kw k w ≠ xR_kw k w := by
  intro heq
  have h1 : lowerCantL k w = lowerCantR k w := by rw [← cons_xL_kw, ← cons_xR_kw, heq]
  have := congrFun h1 (k + 1)
  simp [lowerCantL, lowerCantR] at this

private def D_side (k : ℕ) : Set Strip :=
  if k = 0 then { p : Strip | p ∈ V_strip ∪ P01_strip ∧ 1 / 2 < p.2.1 }
  else { p : Strip | p ∈ V_strip ∪ P01_strip ∧ p.2.1 < 1 / 2 }

private lemma isClosed_D_side (k : ℕ) : IsClosed (D_side k) := by
  unfold D_side; split_ifs
  · have heq : { p : Strip | p ∈ V_strip ∪ P01_strip ∧ 1 / 2 < p.2.1 } =
        (V_strip ∪ P01_strip) ∩ { p : Strip | 1 / 2 ≤ p.2.1 } := by
      ext p; simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, le_of_lt h2⟩
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
        change 1 / 2 ≤ p.2.1 at h2
        rcases VP_no_half h1 with hlt | hgt; linarith; exact hgt
    rw [heq]; exact isClosed_V_union_P01.inter (isClosed_Ici.preimage (continuous_subtype_val.comp continuous_snd))
  · have heq : { p : Strip | p ∈ V_strip ∪ P01_strip ∧ p.2.1 < 1 / 2 } =
        (V_strip ∪ P01_strip) ∩ { p : Strip | p.2.1 ≤ 1 / 2 } := by
      ext p; simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, le_of_lt h2⟩
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
        change p.2.1 ≤ 1 / 2 at h2
        rcases VP_no_half h1 with hlt | hgt; exact hlt; linarith
    rw [heq]; exact isClosed_V_union_P01.inter (isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd))

private def ArcL_kw (k : ℕ) (w : Cant) : Set ℂ := ΦB '' { p : Strip | p.1 = xL_kw k w ∧ p ∈ D_side k }
private def ArcR_kw (k : ℕ) (w : Cant) : Set ℂ := ΦB '' { p : Strip | p.1 = xR_kw k w ∧ p ∈ D_side k }
private def ArcM_kw (k : ℕ) (w : Cant) : Set ℂ := ψLow k '' { p : Strip | p.1 = w }
private def F_kw (k : ℕ) (w : Cant) : Set ℂ := ArcL_kw k w ∪ ArcM_kw k w ∪ ArcR_kw k w

private def γ_kw (k : ℕ) (w : Cant) (z : F_kw k w) : ℝ :=
  if hL : z.1 ∈ ArcL_kw k w then
    if k = 0 then hL.choose.2.1 - 1 else -hL.choose.2.1
  else if hM : z.1 ∈ ArcM_kw k w then hM.choose.2.1
  else
    have hR : z.1 ∈ ArcR_kw k w := (z.2.resolve_left (fun h => h.elim hL hM))
    if k = 0 then 2 - hR.choose.2.1 else 1 + hR.choose.2.1

private lemma γ_kw_L (k : ℕ) (w : Cant) (p : Strip) (hp : p.1 = xL_kw k w ∧ p ∈ D_side k)
    (hz : ΦB p ∈ F_kw k w) :
    γ_kw k w ⟨ΦB p, hz⟩ = if k = 0 then p.2.1 - 1 else -p.2.1 := by
  have hmem : ΦB p ∈ ArcL_kw k w := ⟨p, hp, rfl⟩
  unfold γ_kw; simp only [hmem, ↓reduceDIte]
  rw [ΦB_injective hmem.choose_spec.2]

private lemma γ_kw_M (k : ℕ) (w : Cant) (p : Strip) (hp : p.1 = w) (hz : ψLow k p ∈ F_kw k w) :
    γ_kw k w ⟨ψLow k p, hz⟩ = p.2.1 := by
  by_cases hL : ψLow k p ∈ ArcL_kw k w
  · obtain ⟨q, ⟨hqx, hqD⟩, hq⟩ := hL
    have him0 : (ψLow k p).im = 0 := le_antisymm (ψLow_im_nonpos k p) (hq ▸ ΦB_im_nonneg q)
    have hp01 := ψLow_im_eq_zero_imp k p him0
    have hq01 := ΦB_im_eq_zero_imp q (by rw [hq, him0])
    have hsub_eq : (⟨ψLow k p, hz⟩ : F_kw k w) = ⟨ΦB q, hq.symm ▸ hz⟩ := Subtype.ext hq.symm
    rw [hsub_eq, γ_kw_L k w q ⟨hqx, hqD⟩]
    by_cases hk0 : k = 0
    · have hq1 : q.2.1 = 1 := by
        unfold D_side at hqD; simp only [hk0, ↓reduceIte] at hqD
        rcases hq01 with h | h; linarith [hqD.2]; exact h
      have hq_eq : q = (xL_kw k w, ⟨1, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hqx hq1)
      rw [hq_eq, ΦB_at_one] at hq
      have hcl : consCant true (bhU (xL_kw k w)) = lowerCantL k w := by simpa [hk0] using cons_xL_kw k w
      rw [hcl] at hq
      rcases hp01 with hp0 | hp1
      · simp [hk0, hq1, hp0]
      · exfalso
        have hp_eq : p = (w, ⟨1, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hp hp1)
        rw [hp_eq, ψLow_at_one] at hq
        have := congrFun (cEmb_injective (Complex.ofReal_inj.mp hq)) (k + 1)
        simp [lowerCantL, lowerCantR] at this
    · have hq0 : q.2.1 = 0 := by
        unfold D_side at hqD; simp only [hk0, ↓reduceIte] at hqD
        rcases hq01 with h | h; exact h; linarith [hqD.2]
      have hq_eq : q = (xL_kw k w, ⟨0, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hqx hq0)
      rw [hq_eq, ΦB_at_zero] at hq
      have hcl : consCant false (xL_kw k w) = lowerCantL k w := by simpa [hk0] using cons_xL_kw k w
      rw [hcl] at hq
      rcases hp01 with hp0 | hp1
      · simp [hk0, hq0, hp0]
      · exfalso
        have hp_eq : p = (w, ⟨1, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hp hp1)
        rw [hp_eq, ψLow_at_one] at hq
        have := congrFun (cEmb_injective (Complex.ofReal_inj.mp hq)) (k + 1)
        simp [lowerCantL, lowerCantR] at this
  · have hM : ψLow k p ∈ ArcM_kw k w := ⟨p, hp, rfl⟩
    unfold γ_kw; simp only [hL, hM, ↓reduceDIte]
    rw [ψLow_inj k hM.choose_spec.2]

private lemma γ_kw_R (k : ℕ) (w : Cant) (p : Strip) (hp : p.1 = xR_kw k w ∧ p ∈ D_side k)
    (hz : ΦB p ∈ F_kw k w) :
    γ_kw k w ⟨ΦB p, hz⟩ = if k = 0 then 2 - p.2.1 else 1 + p.2.1 := by
  have hnotL : ΦB p ∉ ArcL_kw k w := by
    rintro ⟨q, ⟨hqx, _⟩, hq⟩
    exact xL_ne_xR_kw k w (hqx.symm.trans ((congrArg Prod.fst (ΦB_injective hq)).trans hp.1))
  by_cases hM : ΦB p ∈ ArcM_kw k w
  · obtain ⟨q, hqw, hq⟩ := hM
    have him0 : (ψLow k q).im = 0 := le_antisymm (ψLow_im_nonpos k q) (hq.symm ▸ ΦB_im_nonneg p)
    have hq01 := ψLow_im_eq_zero_imp k q him0
    have hp01 := ΦB_im_eq_zero_imp p (by rw [← hq, him0])
    have hsub_eq : (⟨ΦB p, hz⟩ : F_kw k w) = ⟨ψLow k q, hq.symm ▸ hz⟩ := Subtype.ext hq.symm
    rw [hsub_eq, γ_kw_M k w q hqw]
    by_cases hk0 : k = 0
    · have hp1 : p.2.1 = 1 := by
        have hD := hp.2; unfold D_side at hD; simp only [hk0, ↓reduceIte] at hD
        rcases hp01 with h | h; linarith [hD.2]; exact h
      have hp_eq : p = (xR_kw k w, ⟨1, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hp.1 hp1)
      rw [hp_eq, ΦB_at_one] at hq
      have hcr : consCant true (bhU (xR_kw k w)) = lowerCantR k w := by simpa [hk0] using cons_xR_kw k w
      rw [hcr] at hq
      rcases hq01 with hq0 | hq1
      · exfalso
        have hq_eq : q = (w, ⟨0, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hqw hq0)
        rw [hq_eq, ψLow_at_zero] at hq
        have := congrFun (cEmb_injective (Complex.ofReal_inj.mp hq)) (k + 1)
        simp [lowerCantL, lowerCantR] at this
      · simp [hk0, hp1, hq1]; norm_num
    · have hp0 : p.2.1 = 0 := by
        have hD := hp.2; unfold D_side at hD; simp only [hk0, ↓reduceIte] at hD
        rcases hp01 with h | h; exact h; linarith [hD.2]
      have hp_eq : p = (xR_kw k w, ⟨0, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hp.1 hp0)
      rw [hp_eq, ΦB_at_zero] at hq
      have hcr : consCant false (xR_kw k w) = lowerCantR k w := by simpa [hk0] using cons_xR_kw k w
      rw [hcr] at hq
      rcases hq01 with hq0 | hq1
      · exfalso
        have hq_eq : q = (w, ⟨0, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hqw hq0)
        rw [hq_eq, ψLow_at_zero] at hq
        have := congrFun (cEmb_injective (Complex.ofReal_inj.mp hq)) (k + 1)
        simp [lowerCantL, lowerCantR] at this
      · simp [hk0, hp0, hq1]
  · have hR : ΦB p ∈ ArcR_kw k w := ⟨p, hp, rfl⟩
    unfold γ_kw; simp only [hnotL, hM, ↓reduceDIte]
    rw [ΦB_injective hR.choose_spec.2]

private lemma continuous_γ_kw (k : ℕ) (w : Cant) : Continuous (γ_kw k w) := by
  rw [continuous_iff_isClosed]
  intro F hF
  let FL : Set (F_kw k w) := Subtype.val ⁻¹' ArcL_kw k w
  let FM : Set (F_kw k w) := Subtype.val ⁻¹' ArcM_kw k w
  let FR : Set (F_kw k w) := Subtype.val ⁻¹' ArcR_kw k w
  have heq : γ_kw k w ⁻¹' F = (FL ∩ γ_kw k w ⁻¹' F) ∪ (FM ∩ γ_kw k w ⁻¹' F) ∪ (FR ∩ γ_kw k w ⁻¹' F) := by
    ext z; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, FL, FM, FR]
    rcases z.2 with (hL | hM) | hR
    · exact ⟨fun h => Or.inl (Or.inl ⟨hL, h⟩), fun h => h.elim (fun h' => h'.elim And.right And.right) And.right⟩
    · exact ⟨fun h => Or.inl (Or.inr ⟨hM, h⟩), fun h => h.elim (fun h' => h'.elim And.right And.right) And.right⟩
    · exact ⟨fun h => Or.inr ⟨hR, h⟩, fun h => h.elim (fun h' => h'.elim And.right And.right) And.right⟩
  rw [heq]
  have h1 : IsClosed (FL ∩ γ_kw k w ⁻¹' F) := by
    let gL : Strip → ℝ := fun p => if k = 0 then p.2.1 - 1 else -p.2.1
    have hgL : Continuous gL := by unfold gL; split_ifs <;> fun_prop
    have hdom_cl : IsClosed ({ p : Strip | p.1 = xL_kw k w ∧ p ∈ D_side k } ∩ gL ⁻¹' F) :=
      ((isClosed_singleton.preimage continuous_fst).inter (isClosed_D_side k)).inter (hF.preimage hgL)
    have him_cl : IsClosed (ΦB '' ({ p : Strip | p.1 = xL_kw k w ∧ p ∈ D_side k } ∩ gL ⁻¹' F)) :=
      (hdom_cl.isCompact.image_of_continuousOn (continuousOn_ΦB.mono fun p hp => by
        have := hp.1.2; unfold D_side at this; split_ifs at this <;> exact this.1)).isClosed
    have hset : FL ∩ γ_kw k w ⁻¹' F = Subtype.val ⁻¹' (ΦB '' ({ p : Strip | p.1 = xL_kw k w ∧ p ∈ D_side k } ∩ gL ⁻¹' F)) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, FL]
      constructor
      · rintro ⟨⟨p, hp, hpz⟩, hzF⟩
        refine ⟨p, ⟨hp, ?_⟩, hpz⟩
        have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_L k w p hp] at hzF; exact hzF
      · rintro ⟨p, ⟨hp, hpF⟩, hpz⟩
        refine ⟨⟨p, hp, hpz⟩, ?_⟩
        have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_L k w p hp]; exact hpF
    rw [hset]; exact him_cl.preimage continuous_subtype_val
  have h2 : IsClosed (FM ∩ γ_kw k w ⁻¹' F) := by
    have hdom_cl : IsClosed ({ p : Strip | p.1 = w } ∩ (fun p : Strip => p.2.1) ⁻¹' F) :=
      (isClosed_singleton.preimage continuous_fst).inter (hF.preimage (continuous_subtype_val.comp continuous_snd))
    have him_cl : IsClosed (ψLow k '' ({ p : Strip | p.1 = w } ∩ (fun p : Strip => p.2.1) ⁻¹' F)) :=
      (hdom_cl.isCompact.image (continuous_ψLow k)).isClosed
    have hset : FM ∩ γ_kw k w ⁻¹' F = Subtype.val ⁻¹' (ψLow k '' ({ p : Strip | p.1 = w } ∩ (fun p : Strip => p.2.1) ⁻¹' F)) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, FM]
      constructor
      · rintro ⟨⟨p, hp, hpz⟩, hzF⟩
        refine ⟨p, ⟨hp, ?_⟩, hpz⟩
        have hz_eq : z = ⟨ψLow k p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_M k w p hp] at hzF; exact hzF
      · rintro ⟨p, ⟨hp, hpF⟩, hpz⟩
        refine ⟨⟨p, hp, hpz⟩, ?_⟩
        have hz_eq : z = ⟨ψLow k p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_M k w p hp]; exact hpF
    rw [hset]; exact him_cl.preimage continuous_subtype_val
  have h3 : IsClosed (FR ∩ γ_kw k w ⁻¹' F) := by
    let gR : Strip → ℝ := fun p => if k = 0 then 2 - p.2.1 else 1 + p.2.1
    have hgR : Continuous gR := by unfold gR; split_ifs <;> fun_prop
    have hdom_cl : IsClosed ({ p : Strip | p.1 = xR_kw k w ∧ p ∈ D_side k } ∩ gR ⁻¹' F) :=
      ((isClosed_singleton.preimage continuous_fst).inter (isClosed_D_side k)).inter (hF.preimage hgR)
    have him_cl : IsClosed (ΦB '' ({ p : Strip | p.1 = xR_kw k w ∧ p ∈ D_side k } ∩ gR ⁻¹' F)) :=
      (hdom_cl.isCompact.image_of_continuousOn (continuousOn_ΦB.mono fun p hp => by
        have := hp.1.2; unfold D_side at this; split_ifs at this <;> exact this.1)).isClosed
    have hset : FR ∩ γ_kw k w ⁻¹' F = Subtype.val ⁻¹' (ΦB '' ({ p : Strip | p.1 = xR_kw k w ∧ p ∈ D_side k } ∩ gR ⁻¹' F)) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, FR]
      constructor
      · rintro ⟨⟨p, hp, hpz⟩, hzF⟩
        refine ⟨p, ⟨hp, ?_⟩, hpz⟩
        have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_R k w p hp] at hzF; exact hzF
      · rintro ⟨p, ⟨hp, hpF⟩, hpz⟩
        refine ⟨⟨p, hp, hpz⟩, ?_⟩
        have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_R k w p hp]; exact hpF
    rw [hset]; exact him_cl.preimage continuous_subtype_val
  exact (h1.union h2).union h3

private lemma injective_γ_kw (k : ℕ) (w : Cant) : Function.Injective (γ_kw k w) := by
  have hLM : ∀ (pa pb : Strip), (pa.1 = xL_kw k w ∧ pa ∈ D_side k) → pb.1 = w →
      (if k = 0 then pa.2.1 - 1 else -pa.2.1) = pb.2.1 → ΦB pa = ψLow k pb := by
    intro pa pb hpa hpb hγeq
    have hle0 : (if k = 0 then pa.2.1 - 1 else -pa.2.1) ≤ 0 := by split_ifs <;> linarith [pa.2.2.1, pa.2.2.2]
    have hpb0 : pb.2.1 = 0 := le_antisymm (by linarith) pb.2.2.1
    have hpb_eq' : pb = (w, ⟨0, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hpb hpb0)
    rw [hpb_eq', ψLow_at_zero]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte] at hγeq
      have hpa1 : pa.2.1 = 1 := by linarith
      have hpa_eq' : pa = (xL_kw k w, ⟨1, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hpa.1 hpa1)
      rw [hpa_eq', ΦB_at_one]
      have hcl : consCant true (bhU (xL_kw k w)) = lowerCantL k w := by simpa [hk0] using cons_xL_kw k w
      rw [hcl]
    · simp only [hk0, ↓reduceIte] at hγeq
      have hpa0 : pa.2.1 = 0 := by linarith
      have hpa_eq' : pa = (xL_kw k w, ⟨0, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hpa.1 hpa0)
      rw [hpa_eq', ΦB_at_zero]
      have hcl : consCant false (xL_kw k w) = lowerCantL k w := by simpa [hk0] using cons_xL_kw k w
      rw [hcl]
  have hMR : ∀ (pa pb : Strip), pa.1 = w → (pb.1 = xR_kw k w ∧ pb ∈ D_side k) →
      pa.2.1 = (if k = 0 then 2 - pb.2.1 else 1 + pb.2.1) → ψLow k pa = ΦB pb := by
    intro pa pb hpa hpb hγeq
    have hge1 : 1 ≤ (if k = 0 then 2 - pb.2.1 else 1 + pb.2.1) := by split_ifs <;> linarith [pb.2.2.1, pb.2.2.2]
    have hpa1 : pa.2.1 = 1 := le_antisymm pa.2.2.2 (by linarith)
    have hpa_eq' : pa = (w, ⟨1, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hpa hpa1)
    rw [hpa_eq', ψLow_at_one]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte] at hγeq
      have hpb1 : pb.2.1 = 1 := by linarith
      have hpb_eq' : pb = (xR_kw k w, ⟨1, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hpb.1 hpb1)
      rw [hpb_eq', ΦB_at_one]
      have hcr : consCant true (bhU (xR_kw k w)) = lowerCantR k w := by simpa [hk0] using cons_xR_kw k w
      rw [hcr]
    · simp only [hk0, ↓reduceIte] at hγeq
      have hpb0 : pb.2.1 = 0 := by linarith
      have hpb_eq' : pb = (xR_kw k w, ⟨0, by norm_num, by norm_num⟩) := stripVal_injective (Prod.ext hpb.1 hpb0)
      rw [hpb_eq', ΦB_at_zero]
      have hcr : consCant false (xR_kw k w) = lowerCantR k w := by simpa [hk0] using cons_xR_kw k w
      rw [hcr]
  intro a b hγeq
  rcases a.2 with (⟨pa, hpa, hpa_eq⟩ | ⟨pa, hpa, hpa_eq⟩) | ⟨pa, hpa, hpa_eq⟩ <;>
  rcases b.2 with (⟨pb, hpb, hpb_eq⟩ | ⟨pb, hpb, hpb_eq⟩) | ⟨pb, hpb, hpb_eq⟩
  · have ha : a = ⟨ΦB pa, hpa_eq ▸ a.2⟩ := Subtype.ext hpa_eq.symm
    have hb : b = ⟨ΦB pb, hpb_eq ▸ b.2⟩ := Subtype.ext hpb_eq.symm
    rw [ha, hb, γ_kw_L k w pa hpa, γ_kw_L k w pb hpb] at hγeq
    have ht : pa.2.1 = pb.2.1 := by split_ifs at hγeq <;> linarith
    exact Subtype.ext (hpa_eq.symm.trans ((congrArg ΦB (stripVal_injective (Prod.ext (hpa.1.trans hpb.1.symm) ht))).trans hpb_eq))
  · have ha : a = ⟨ΦB pa, hpa_eq ▸ a.2⟩ := Subtype.ext hpa_eq.symm
    have hb : b = ⟨ψLow k pb, hpb_eq ▸ b.2⟩ := Subtype.ext hpb_eq.symm
    rw [ha, hb, γ_kw_L k w pa hpa, γ_kw_M k w pb hpb] at hγeq
    exact Subtype.ext (hpa_eq.symm.trans ((hLM pa pb hpa hpb hγeq).trans hpb_eq))
  · exfalso
    have ha : a = ⟨ΦB pa, hpa_eq ▸ a.2⟩ := Subtype.ext hpa_eq.symm
    have hb : b = ⟨ΦB pb, hpb_eq ▸ b.2⟩ := Subtype.ext hpb_eq.symm
    rw [ha, hb, γ_kw_L k w pa hpa, γ_kw_R k w pb hpb] at hγeq
    have h1 : (if k = 0 then pa.2.1 - 1 else -pa.2.1) ≤ 0 := by split_ifs <;> linarith [pa.2.2.1, pa.2.2.2]
    have h2 : 1 ≤ (if k = 0 then 2 - pb.2.1 else 1 + pb.2.1) := by split_ifs <;> linarith [pb.2.2.1, pb.2.2.2]
    linarith
  · have ha : a = ⟨ψLow k pa, hpa_eq ▸ a.2⟩ := Subtype.ext hpa_eq.symm
    have hb : b = ⟨ΦB pb, hpb_eq ▸ b.2⟩ := Subtype.ext hpb_eq.symm
    rw [ha, hb, γ_kw_M k w pa hpa, γ_kw_L k w pb hpb] at hγeq
    exact Subtype.ext (hpa_eq.symm.trans ((hLM pb pa hpb hpa hγeq.symm).symm.trans hpb_eq))
  · have ha : a = ⟨ψLow k pa, hpa_eq ▸ a.2⟩ := Subtype.ext hpa_eq.symm
    have hb : b = ⟨ψLow k pb, hpb_eq ▸ b.2⟩ := Subtype.ext hpb_eq.symm
    rw [ha, hb, γ_kw_M k w pa hpa, γ_kw_M k w pb hpb] at hγeq
    exact Subtype.ext (hpa_eq.symm.trans ((congrArg (ψLow k) (stripVal_injective (Prod.ext (hpa.trans hpb.symm) hγeq))).trans hpb_eq))
  · have ha : a = ⟨ψLow k pa, hpa_eq ▸ a.2⟩ := Subtype.ext hpa_eq.symm
    have hb : b = ⟨ΦB pb, hpb_eq ▸ b.2⟩ := Subtype.ext hpb_eq.symm
    rw [ha, hb, γ_kw_M k w pa hpa, γ_kw_R k w pb hpb] at hγeq
    exact Subtype.ext (hpa_eq.symm.trans ((hMR pa pb hpa hpb hγeq).trans hpb_eq))
  · exfalso
    have ha : a = ⟨ΦB pa, hpa_eq ▸ a.2⟩ := Subtype.ext hpa_eq.symm
    have hb : b = ⟨ΦB pb, hpb_eq ▸ b.2⟩ := Subtype.ext hpb_eq.symm
    rw [ha, hb, γ_kw_R k w pa hpa, γ_kw_L k w pb hpb] at hγeq
    have h1 : 1 ≤ (if k = 0 then 2 - pa.2.1 else 1 + pa.2.1) := by split_ifs <;> linarith [pa.2.2.1, pa.2.2.2]
    have h2 : (if k = 0 then pb.2.1 - 1 else -pb.2.1) ≤ 0 := by split_ifs <;> linarith [pb.2.2.1, pb.2.2.2]
    linarith
  · have ha : a = ⟨ΦB pa, hpa_eq ▸ a.2⟩ := Subtype.ext hpa_eq.symm
    have hb : b = ⟨ψLow k pb, hpb_eq ▸ b.2⟩ := Subtype.ext hpb_eq.symm
    rw [ha, hb, γ_kw_R k w pa hpa, γ_kw_M k w pb hpb] at hγeq
    exact Subtype.ext (hpa_eq.symm.trans ((hMR pb pa hpb hpa hγeq.symm).symm.trans hpb_eq))
  · have ha : a = ⟨ΦB pa, hpa_eq ▸ a.2⟩ := Subtype.ext hpa_eq.symm
    have hb : b = ⟨ΦB pb, hpb_eq ▸ b.2⟩ := Subtype.ext hpb_eq.symm
    rw [ha, hb, γ_kw_R k w pa hpa, γ_kw_R k w pb hpb] at hγeq
    have ht : pa.2.1 = pb.2.1 := by split_ifs at hγeq <;> linarith
    exact Subtype.ext (hpa_eq.symm.trans ((congrArg ΦB (stripVal_injective (Prod.ext (hpa.1.trans hpb.1.symm) ht))).trans hpb_eq))

private lemma fiber_subset_F_kw {s : Set ℂ} (hsB : s ⊆ B_plan) (k : ℕ) (w : Cant)
    (hall : ∀ z (hz : z ∈ s), πB ⟨z, hsB hz⟩ = cEmb (lowerCantL k w)) : s ⊆ F_kw k w := by
  intro z hz
  have hcz : πB ⟨z, hsB hz⟩ = cEmb (lowerCantL k w) := hall z hz
  rcases hsB hz with ⟨p, hpVP, hpz⟩ | (hz0 | hzU)
  · have hz_eq : (⟨z, hsB hz⟩ : B_plan) = ⟨ΦB p, hpz ▸ hsB hz⟩ := Subtype.ext hpz.symm
    rw [hz_eq, πB_on_Bup p hpVP, ← pairKey_lowerCantL k w] at hcz
    unfold upKey at hcz
    split_ifs at hcz with hle
    · rw [pairKey_eq_iff, bhL_lowerCantL] at hcz
      have hk_ne0 : k ≠ 0 := by
        intro hk0; subst hk0
        rcases hcz with h | h
        · have := congrFun h 0; simp [consCant, lowerCantL] at this
        · have := congrFun h 0; simp [consCant, lowerCantR] at this
      have hp_side : p ∈ D_side k := by
        unfold D_side; simp only [hk_ne0, ↓reduceIte]
        exact ⟨hpVP, (VP_no_half hpVP).resolve_right (by linarith)⟩
      rcases hcz with hL | hR
      · left; left; refine ⟨p, ⟨?_, hp_side⟩, hpz⟩
        ext n; simp only [xL_kw, hk_ne0, ↓reduceIte]; exact congrFun hL (n + 1)
      · right; refine ⟨p, ⟨?_, hp_side⟩, hpz⟩
        ext n; simp only [xR_kw, hk_ne0, ↓reduceIte]; exact congrFun hR (n + 1)
    · rw [pairKey_eq_iff, bhL_lowerCantL] at hcz
      have hk0 : k = 0 := by
        by_contra hne
        rcases hcz with h | h
        · have := congrFun h 0; simp [consCant, lowerCantL, Nat.pos_of_ne_zero hne] at this
        · have := congrFun h 0; simp [consCant, lowerCantR, Nat.pos_of_ne_zero hne] at this
      have hp_side : p ∈ D_side k := by
        unfold D_side; simp only [hk0, ↓reduceIte]
        exact ⟨hpVP, lt_of_not_ge hle⟩
      rcases hcz with hL | hR
      · left; left; refine ⟨p, ⟨?_, hp_side⟩, hpz⟩
        subst hk0; ext n; simp only [xL_kw, ↓reduceIte]
        have := congrFun hL (n + 1); simp only [consCant, bhU] at this
        rw [← this, Bool.not_not]
      · right; refine ⟨p, ⟨?_, hp_side⟩, hpz⟩
        subst hk0; ext n; simp only [xR_kw, ↓reduceIte]
        have := congrFun hR (n + 1); simp only [consCant, bhU] at this
        rw [← this, Bool.not_not]
  · exfalso
    have hz_eq : (⟨z, hsB hz⟩ : B_plan) = ⟨0, hz0 ▸ hsB hz⟩ := Subtype.ext hz0
    rw [hz_eq, πB_on_zero, cEmb_lowerCantL] at hcz
    have hpow : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
    nlinarith [cEmb_nonneg w]
  · obtain ⟨j, q, _, hqz⟩ := Set.mem_iUnion.mp hzU
    have hz_eq : (⟨z, hsB hz⟩ : B_plan) = ⟨ψLow j q, hqz ▸ hsB hz⟩ := Subtype.ext hqz.symm
    rw [hz_eq, πB_on_low] at hcz
    have hlc : lowerCantL j q.1 = lowerCantL k w := cEmb_injective hcz
    have hjk : j = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := congrFun hlc j; simp [lowerCantL, hlt] at this
      · have := congrFun hlc k; simp [lowerCantL, hgt] at this
    subst hjk
    have hqw : q.1 = w := by
      ext n
      have := congrFun hlc (n + (j + 2))
      have h1 : ¬ n + (j + 2) < j := by omega
      have h2 : ¬ n + (j + 2) = j := by omega
      have h3 : ¬ n + (j + 2) = j + 1 := by omega
      have h4 : n + (j + 2) - (j + 2) = n := by omega
      simpa [lowerCantL, h1, h2, h3, h4] using this
    exact Or.inl (Or.inr ⟨q, hqw, hqz⟩)

private lemma td_CB_case_kw {s : Set ℂ}
    (hs : s ⊆ (C_plan ∩ B_plan) ∪ (A_plan ∩ B_plan)) (hpre : IsPreconnected s)
    (hsB : s ⊆ B_plan) (k : ℕ) (w : Cant)
    (hall : ∀ z (hz : z ∈ s), πB ⟨z, hsB hz⟩ = cEmb (lowerCantL k w)) : s.Subsingleton := by
  have hs_cov : s ⊆ F_kw k w := fiber_subset_F_kw hsB k w hall
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  let sF : Set (F_kw k w) := Subtype.val ⁻¹' s
  have hsF_pre : IsPreconnected sF :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      (by rwa [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hs_cov])
  let t1 := γ_kw k w ⟨z₁, hs_cov hz₁⟩
  let t2 := γ_kw k w ⟨z₂, hs_cov hz₂⟩
  have ht_ne : t1 ≠ t2 := fun h => hne (congrArg Subtype.val (injective_γ_kw k w h))
  let a := min t1 t2
  let b := max t1 t2
  have hab : a < b := by rcases lt_or_gt_of_ne ht_ne with h | h <;> simp [a, b, le_of_lt h, h]
  have ha_mem : a ∈ γ_kw k w '' sF := by
    dsimp only [a]; rcases le_total t1 t2 with h | h
    · rw [min_eq_left h]; exact ⟨⟨z₁, hs_cov hz₁⟩, hz₁, rfl⟩
    · rw [min_eq_right h]; exact ⟨⟨z₂, hs_cov hz₂⟩, hz₂, rfl⟩
  have hb_mem : b ∈ γ_kw k w '' sF := by
    dsimp only [b]; rcases le_total t1 t2 with h | h
    · rw [max_eq_right h]; exact ⟨⟨z₂, hs_cov hz₂⟩, hz₂, rfl⟩
    · rw [max_eq_left h]; exact ⟨⟨z₁, hs_cov hz₁⟩, hz₁, rfl⟩
  have hIcc : Set.Icc a b ⊆ γ_kw k w '' sF :=
    (hsF_pre.image (γ_kw k w) (continuous_γ_kw k w).continuousOn).Icc_subset ha_mem hb_mem
  have ha_ge : -1 < a := by
    obtain ⟨z, _, hz⟩ := ha_mem
    rcases z.2 with (⟨p, hp, hpz⟩ | ⟨p, hp, hpz⟩) | ⟨p, hp, hpz⟩
    · have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
      rw [← hz, hz_eq, γ_kw_L k w p hp]
      have hD := hp.2; unfold D_side at hD; split_ifs at hD ⊢ <;> linarith [hD.2]
    · have hz_eq : z = ⟨ψLow k p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
      rw [← hz, hz_eq, γ_kw_M k w p hp]; linarith [p.2.2.1]
    · have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
      rw [← hz, hz_eq, γ_kw_R k w p hp]
      have hD := hp.2; unfold D_side at hD; split_ifs at hD ⊢ <;> linarith [hD.2, p.2.2.1, p.2.2.2]
  have hb_le : b < 2 := by
    obtain ⟨z, _, hz⟩ := hb_mem
    rcases z.2 with (⟨p, hp, hpz⟩ | ⟨p, hp, hpz⟩) | ⟨p, hp, hpz⟩
    · have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
      rw [← hz, hz_eq, γ_kw_L k w p hp]; split_ifs <;> linarith [p.2.2.1, p.2.2.2]
    · have hz_eq : z = ⟨ψLow k p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
      rw [← hz, hz_eq, γ_kw_M k w p hp]; linarith [p.2.2.2]
    · have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
      rw [← hz, hz_eq, γ_kw_R k w p hp]
      have hD := hp.2; unfold D_side at hD; split_ifs at hD ⊢ <;> linarith [hD.2, p.2.2.1]
  have hD_sub : ∀ p, p ∈ D_side k → p ∈ V_strip ∪ P01_strip := fun p hp => by
    unfold D_side at hp; split_ifs at hp <;> exact hp.1
  by_cases h1 : a < 0
  · let u := a; let v := min b 0
    have huv : u < v := lt_min hab h1
    have hseg : {xL_kw k w} ×ˢ (if k = 0 then Set.Ioo (u + 1) (v + 1) else Set.Ioo (-v) (-u)) ⊆
        X_core ∪ (Set.univ ×ˢ ({0, 1} : Set ℝ)) ∪ patchJ P₀ ∪ patchJ P₁ := by
      rintro ⟨x', y⟩ ⟨hx', hy⟩
      rw [Set.mem_singleton_iff] at hx'; dsimp only at hx'; subst x'
      let t := if k = 0 then y - 1 else -y
      have ht_uv : t ∈ Set.Ioo u v := by
        dsimp only [t]; split_ifs at hy ⊢ <;> constructor <;> linarith [hy.1, hy.2]
      have ht_neg : t < 0 := lt_of_lt_of_le ht_uv.2 (min_le_right _ _)
      obtain ⟨z, hzs, hzt⟩ := hIcc ⟨le_of_lt ht_uv.1, le_of_lt (lt_of_lt_of_le ht_uv.2 (min_le_left _ _))⟩
      rcases z.2 with (⟨p, hp, hpz⟩ | ⟨p, hp, hpz⟩) | ⟨p, hp, hpz⟩
      · have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_L k w p hp] at hzt
        have hpy : p.2.1 = y := by dsimp only [t] at hzt; split_ifs at hzt <;> linarith
        rw [← (Prod.ext hp.1 hpy : stripVal p = (xL_kw k w, y))]
        exact ΦB_mem_base_of_mem_CB_J (hD_sub p hp.2) (hs (hpz ▸ hzs))
      · exfalso
        have hz_eq : z = ⟨ψLow k p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_M k w p hp] at hzt; linarith [p.2.2.1]
      · exfalso
        have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_R k w p hp] at hzt
        have hge1 : 1 ≤ (if k = 0 then 2 - p.2.1 else 1 + p.2.1) := by split_ifs <;> linarith [p.2.2.1, p.2.2.2]
        linarith
    have hpre_seg : IsPreconnected ({xL_kw k w} ×ˢ (if k = 0 then Set.Ioo (u + 1) (v + 1) else Set.Ioo (-v) (-u))) := by
      split_ifs <;> exact isPreconnected_singleton.prod isPreconnected_Ioo
    have hsub := isTotallyDisconnected_X_core_union_J01 _ hseg hpre_seg
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte] at hsub
      have hm1 : (xL_kw 0 w, (u + v) / 2 + 1) ∈ {xL_kw 0 w} ×ˢ Set.Ioo (u + 1) (v + 1) := ⟨rfl, by linarith, by linarith⟩
      have hm2 : (xL_kw 0 w, (u + 3 * v) / 4 + 1) ∈ {xL_kw 0 w} ×ˢ Set.Ioo (u + 1) (v + 1) := ⟨rfl, by linarith, by linarith⟩
      linarith [congrArg Prod.snd (hsub hm1 hm2)]
    · simp only [hk0, ↓reduceIte] at hsub
      have hm1 : (xL_kw k w, -(u + v) / 2) ∈ {xL_kw k w} ×ˢ Set.Ioo (-v) (-u) := ⟨rfl, by linarith, by linarith⟩
      have hm2 : (xL_kw k w, -(u + 3 * v) / 4) ∈ {xL_kw k w} ×ˢ Set.Ioo (-v) (-u) := ⟨rfl, by linarith, by linarith⟩
      linarith [congrArg Prod.snd (hsub hm1 hm2)]
  · by_cases h2 : a < 1
    · let u := a; let v := min b 1
      have huv : u < v := lt_min hab h2
      have hu_ge0 : 0 ≤ u := not_lt.mp h1
      have hv_le1 : v ≤ 1 := min_le_right _ _
      refine fiber_not_sub_X_core (x := w) (u := (u + v) / 2) (v := (u + 3 * v) / 4) (by linarith) (by linarith) (by linarith) ?_
      rintro ⟨x', y⟩ ⟨hx', hy⟩
      rw [Set.mem_singleton_iff] at hx'; dsimp only at hx'; subst x'
      have hy_01 : 0 < y ∧ y < 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      obtain ⟨z, hzs, hzt⟩ := hIcc ⟨by linarith [hy.1], le_trans (le_of_lt (by linarith [hy.2] : y < v)) (min_le_left _ _)⟩
      rcases z.2 with (⟨p, hp, hpz⟩ | ⟨p, hp, hpz⟩) | ⟨p, hp, hpz⟩
      · exfalso
        have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_L k w p hp] at hzt
        have hle0 : (if k = 0 then p.2.1 - 1 else -p.2.1) ≤ 0 := by split_ifs <;> linarith [p.2.2.1, p.2.2.2]
        linarith [hy_01.1]
      · have hz_eq : z = ⟨ψLow k p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_M k w p hp] at hzt
        rw [← (Prod.ext hp hzt : stripVal p = (w, y))]
        have hp_im_neg : (ψLow k p).im < 0 := by
          change -(radK k p.1 * Real.sin (Real.pi * p.2.1)) < 0
          have hpow : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
          have hr : 0 < radK k p.1 := mul_pos (by linarith [(rBase_bounds p.1).1]) hpow
          have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hzt ▸ hy_01.1))
            (by nlinarith [Real.pi_pos, hzt ▸ hy_01.2])
          linarith [mul_pos hr hsin]
        have hps : ψLow k p ∈ s := by change z.1 ∈ s at hzs; rwa [← hpz] at hzs
        rcases hs hps with ⟨hzC, _⟩ | hzJ
        · rcases hzC with ((((⟨q, ⟨_, hqU⟩, hq⟩ | ⟨q, _, hq⟩) | ⟨q, hqS, hq⟩) | h0) | hU)
          · linarith [ΦA_im_pos (Or.inl hqU), hp_im_neg, congrArg Complex.im hq]
          · linarith [ΦB_im_nonneg q, hp_im_neg, congrArg Complex.im hq]
          · have hqP : q ∈ P01_strip := by
              rcases hqS with h | h; exact Or.inl (patchS_sub_Dplus _ h); exact Or.inr (patchS_sub_Dplus _ h)
            linarith [ΦA_im_pos (Or.inr hqP), hp_im_neg, congrArg Complex.im hq]
          · rw [Set.mem_singleton_iff] at h0; rw [h0] at hp_im_neg; simp at hp_im_neg
          · obtain ⟨j, q, hqX, hq⟩ := Set.mem_iUnion.mp hU
            have hjk : j = k := by by_contra hne; exact ψLow_disjoint_of_ne hne q p hq
            subst hjk; exact ψLow_inj j hq ▸ hqX
        · rw [A_inter_B_plan_eq] at hzJ
          obtain ⟨q, hqJ, hq⟩ := hzJ
          have hqP : q ∈ P01_strip := by
            rcases hqJ with (h | h) | (h | h)
            · exact Or.inl (patchD_sub_Dplus _ h)
            · exact Or.inl (patchS_sub_Dplus _ h)
            · exact Or.inr (patchD_sub_Dplus _ h)
            · exact Or.inr (patchS_sub_Dplus _ h)
          linarith [ΦA_im_pos (Or.inr hqP), hp_im_neg, congrArg Complex.im hq]
      · exfalso
        have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
        rw [hz_eq, γ_kw_R k w p hp] at hzt
        have hge1 : 1 ≤ (if k = 0 then 2 - p.2.1 else 1 + p.2.1) := by split_ifs <;> linarith [p.2.2.1, p.2.2.2]
        linarith [hy_01.2]
    · have ha_ge1 : 1 ≤ a := not_lt.mp h2
      have hseg : {xR_kw k w} ×ˢ (if k = 0 then Set.Ioo (2 - b) (2 - a) else Set.Ioo (a - 1) (b - 1)) ⊆
          X_core ∪ (Set.univ ×ˢ ({0, 1} : Set ℝ)) ∪ patchJ P₀ ∪ patchJ P₁ := by
        rintro ⟨x', y⟩ ⟨hx', hy⟩
        rw [Set.mem_singleton_iff] at hx'; subst hx'
        let t := if k = 0 then 2 - y else 1 + y
        have ht_ab : t ∈ Set.Ioo a b := by
          dsimp only [t]; split_ifs at hy ⊢ <;> constructor <;> linarith [hy.1, hy.2]
        have ht_gt1 : 1 < t := lt_of_le_of_lt ha_ge1 ht_ab.1
        obtain ⟨z, hzs, hzt⟩ := hIcc ⟨le_of_lt ht_ab.1, le_of_lt ht_ab.2⟩
        rcases z.2 with (⟨p, hp, hpz⟩ | ⟨p, hp, hpz⟩) | ⟨p, hp, hpz⟩
        · exfalso
          have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
          rw [hz_eq, γ_kw_L k w p hp] at hzt
          have hle0 : (if k = 0 then p.2.1 - 1 else -p.2.1) ≤ 0 := by split_ifs <;> linarith [p.2.2.1, p.2.2.2]
          linarith
        · exfalso
          have hz_eq : z = ⟨ψLow k p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
          rw [hz_eq, γ_kw_M k w p hp] at hzt; linarith [p.2.2.2]
        · have hz_eq : z = ⟨ΦB p, hpz ▸ z.2⟩ := Subtype.ext hpz.symm
          rw [hz_eq, γ_kw_R k w p hp] at hzt
          have hpy : p.2.1 = y := by dsimp only [t] at hzt; split_ifs at hzt <;> linarith
          rw [← (Prod.ext hp.1 hpy : stripVal p = (xR_kw k w, y))]
          exact ΦB_mem_base_of_mem_CB_J (hD_sub p hp.2) (hs (hpz ▸ hzs))
      have hpre_seg : IsPreconnected ({xR_kw k w} ×ˢ (if k = 0 then Set.Ioo (2 - b) (2 - a) else Set.Ioo (a - 1) (b - 1))) := by
        split_ifs <;> exact isPreconnected_singleton.prod isPreconnected_Ioo
      have hsub := isTotallyDisconnected_X_core_union_J01 _ hseg hpre_seg
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte] at hsub
        have hm1 : (xR_kw 0 w, 2 - (a + b) / 2) ∈ {xR_kw 0 w} ×ˢ Set.Ioo (2 - b) (2 - a) := ⟨rfl, by linarith, by linarith⟩
        have hm2 : (xR_kw 0 w, 2 - (a + 3 * b) / 4) ∈ {xR_kw 0 w} ×ˢ Set.Ioo (2 - b) (2 - a) := ⟨rfl, by linarith, by linarith⟩
        linarith [congrArg Prod.snd (hsub hm1 hm2)]
      · simp only [hk0, ↓reduceIte] at hsub
        have hm1 : (xR_kw k w, (a + b) / 2 - 1) ∈ {xR_kw k w} ×ˢ Set.Ioo (a - 1) (b - 1) := ⟨rfl, by linarith, by linarith⟩
        have hm2 : (xR_kw k w, (a + 3 * b) / 4 - 1) ∈ {xR_kw k w} ×ˢ Set.Ioo (a - 1) (b - 1) := ⟨rfl, by linarith, by linarith⟩
        linarith [congrArg Prod.snd (hsub hm1 hm2)]

lemma isTotallyDisconnected_CB_J_plan :
    IsTotallyDisconnected ((C_plan ∩ B_plan) ∪ (A_plan ∩ B_plan)) := by
  intro s hs hpre z₁ hz₁ z₂ hz₂
  have hsB : s ⊆ B_plan := fun z hz => (hs hz).elim And.right And.right
  let s' : Set B_plan := Subtype.val ⁻¹' s
  have hs'_pre : IsPreconnected s' :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      (by rwa [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsB])
  have hπ_sub : (πB '' s').Subsingleton :=
    isTotallyDisconnected_cEmb_univ _ (by rintro _ ⟨z, _, rfl⟩; exact πB_mem_cEmb z)
      (hs'_pre.image πB continuous_πB.continuousOn)
  let c := πB ⟨z₁, hsB hz₁⟩
  have hall_c : ∀ z (hz : z ∈ s), πB ⟨z, hsB hz⟩ = c := fun z hz =>
    hπ_sub ⟨⟨z, hsB hz⟩, hz, rfl⟩ ⟨⟨z₁, hsB hz₁⟩, hz₁, rfl⟩
  by_cases hc0 : c = 0
  · exact td_CB_case_zero hs hpre hsB (fun z hz => (hall_c z hz).trans hc0) hz₁ hz₂
  · have hpair : ∃ u : Cant, c = pairKey u := by
      rcases hsB hz₁ with ⟨p, hpVP, hpz⟩ | (h0 | hU)
      · have hz_eq : (⟨z₁, hsB hz₁⟩ : B_plan) = ⟨ΦB p, hpz ▸ hsB hz₁⟩ := Subtype.ext hpz.symm
        have hc1 : c = upKey p := by dsimp only [c]; rw [hz_eq, πB_on_Bup p hpVP]
        unfold upKey at hc1; split_ifs at hc1
        · exact ⟨consCant false p.1, hc1⟩
        · exact ⟨consCant true (bhU p.1), hc1⟩
      · exfalso; have hz_eq : (⟨z₁, hsB hz₁⟩ : B_plan) = ⟨0, h0 ▸ hsB hz₁⟩ := Subtype.ext h0
        exact hc0 (by dsimp only [c]; rw [hz_eq, πB_on_zero])
      · obtain ⟨k', p, _, hpz⟩ := Set.mem_iUnion.mp hU
        have hz_eq : (⟨z₁, hsB hz₁⟩ : B_plan) = ⟨ψLow k' p, hpz ▸ hsB hz₁⟩ := Subtype.ext hpz.symm
        exact ⟨lowerCantL k' p.1, by dsimp only [c]; rw [hz_eq, πB_on_low, pairKey_lowerCantL]⟩
    obtain ⟨u, hu⟩ := hpair
    have hu_ne : ∃ n : ℕ, u n ≠ false := by
      by_contra hall; push Not at hall
      rw [show u = fun _ => false from funext hall, pairKey_all_false] at hu; exact hc0 hu
    let ku := Nat.find hu_ne
    have hku_true : u ku = true := by
      have hsp : u ku ≠ false := Nat.find_spec hu_ne
      cases h : u ku
      · exact (hsp h).elim
      · rfl
    have hku_lt : ∀ i < ku, u i = false := fun i hi => not_not.mp (Nat.find_min hu_ne hi)
    have hex_kw : ∃ (k : ℕ) (w : Cant), c = cEmb (lowerCantL k w) := by
      cases hu1 : u (ku + 1)
      · let w : Cant := fun n => u (n + (ku + 2))
        have hu_eq : lowerCantL ku w = u := by
          ext n; unfold lowerCantL; split_ifs with ha hb hc
          · exact (hku_lt n ha).symm
          · subst hb; exact hku_true.symm
          · subst hc; exact hu1.symm
          · dsimp only [w]; congr 1; omega
        exact ⟨ku, w, by rw [hu, ← hu_eq, pairKey_lowerCantL]⟩
      · let w : Cant := fun n => !(u (n + (ku + 2)))
        have hu_eq : lowerCantR ku w = u := by
          ext n; unfold lowerCantR; split_ifs with ha hb hc
          · exact (hku_lt n ha).symm
          · subst hb; exact hku_true.symm
          · subst hc; exact hu1.symm
          · dsimp only [w]; simp only [Bool.not_not]; congr 1; omega
        exact ⟨ku, w, by rw [hu, ← hu_eq, ← bhL_lowerCantL, pairKey_bhL, pairKey_lowerCantL]⟩
    obtain ⟨k, w, hckw⟩ := hex_kw
    exact td_CB_case_kw hs hpre hsB k w (fun z hz => (hall_c z hz).trans hckw) hz₁ hz₂

end

end BrownianBuriedPointsThinSeam
