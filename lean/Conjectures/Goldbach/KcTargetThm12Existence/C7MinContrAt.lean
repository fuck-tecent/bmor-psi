import Conjectures.Goldbach.KcTargetThm12Existence.MinContrAt
import Conjectures.Goldbach.KcTargetThm12Existence.GramRows
import Conjectures.Goldbach.KcTargetThm12Existence.MomentBudget
import Conjectures.Goldbach.KcTargetThm12Existence.C7Step
import Conjectures.Goldbach.KcTargetThm12Existence.C7ExplicitMoment
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorContrBridge

open scoped BigOperators
namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

theorem R_le {ϱ L : ℝ} (hL : 1 ≤ L) (hϱ : 0 ≤ ϱ) :
    (((2 ^ ⌊ϱ * Real.log L / Real.log 2⌋₊ : ℕ) : ℝ)) ≤ L ^ ϱ := by
  have hp : 0 < L := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 ≤ ϱ * Real.log L / Real.log 2 :=
    div_nonneg (mul_nonneg hϱ (Real.log_nonneg hL)) hl2.le
  push_cast
  calc (2 : ℝ) ^ ⌊ϱ * Real.log L / Real.log 2⌋₊
      = (2 : ℝ) ^ ((⌊ϱ * Real.log L / Real.log 2⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (ϱ * Real.log L / Real.log 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht)
    _ = L ^ ϱ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hp]
      congr 1
      field_simp

theorem lam_sum_le {lam : ℕ → ℝ} {k : ℕ} (h0 : 0 ≤ lam 1)
    (h7 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ n, 1 ≤ n → n ≤ k → ∑ i ∈ Finset.range n, lam (i + 1) ≤ 2 * lam n := by
  intro n hn hnk
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      linarith
    · have ih' := ih hpos (by omega)
      have h7' := h7 n hpos (by omega)
      have hnn : 0 ≤ lam n := by
        have hmono : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ lam j := by
          intro j hj hjn
          induction j with
          | zero => omega
          | succ j ihj =>
            rcases Nat.eq_zero_or_pos j with rfl | hjp
            · simpa using h0
            · have := h7 j hjp (by omega)
              linarith [ihj hjp (by omega)]
        exact hmono n hpos le_rfl
      rw [Finset.sum_range_succ]
      linarith

theorem rpow_of_le_log {L B x : ℝ} (hL : 0 < L) (hx : B * Real.log L ≤ x) (c : ℝ) (hc : 0 < c) :
    Real.exp (-x / c) ≤ L ^ (-B / c) := by
  rw [Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  have : -x / c ≤ -(B * Real.log L) / c := div_le_div_of_nonneg_right (by linarith) hc.le
  calc -x / c ≤ -(B * Real.log L) / c := this
    _ = Real.log L * (-B / c) := by ring

end

end KcThm26.CM
namespace KcThm26

open CM Classical ChowlaRUON ChowlaRMC Filter

set_option maxHeartbeats 1400000 in
theorem minContrAt_strong {θ₂ ζ ι ϱ E₀ : ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2)
    (hι : 0 < ι) (hιϱ : θ₂ + ι < ϱ) (hϱ : ϱ < 1 - θ₂)
    (hE₀ : 0 < E₀) (hgap : E₀ < ι * (k : ℝ) / 2)
    (hgap' : E₀ < ι * (k : ℝ) - ϱ) (η ψ : ℝ → ℝ)
    (hη : IsBump η) (hψ : IsCutoff ψ) :
    MinContrAt θ₂ ζ ι ϱ E₀ (E₀ + 2) k η ψ := by
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, hψe, hψb⟩ := hψ
  have hϱ0 : 0 < ϱ := by linarith
  have hι1 : ι < 1 := by linarith
  have hϱ1 : ϱ < 1 := by linarith
  let t := (E₀ + min (ι * (k : ℝ) / 2) (ι * (k : ℝ) - ϱ)) / 2
  have ht' : E₀ < t := by dsimp only [t]; linarith [lt_min hgap hgap']
  have ht : 0 < t := hE₀.trans ht'
  have htu : t ≤ ι * (k : ℝ) / 2 := by
    dsimp only [t]
    linarith [min_le_left (ι * (k : ℝ) / 2) (ι * (k : ℝ) - ϱ)]
  have htρ : t ≤ ι * (k : ℝ) - ϱ := by
    dsimp only [t]
    linarith [min_le_right (ι * (k : ℝ) / 2) (ι * (k : ℝ) - ϱ)]
  let c := 1 + 3 * (E₀ + 2) + 2 * (k : ℝ)
  have hc : 0 < c := by unfold c; positivity
  let B := 400 * (k : ℝ) + 4 * (2 * (k : ℝ) + t) + 5 * (2 * (k : ℝ) + 2 * t) +
    5 * (2 * E₀ + 2 * c + 5) + 10 * (E₀ + 2) + (2 * E₀ + 2 * c + 6) + 1
  have hB : 0 < B := by unfold B; positivity
  have hBraw₁ : 4 * (2 * (k : ℝ) + t) ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hBraw₂ : 5 * (2 * (k : ℝ) + 2 * t) ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hBexp : 2 * E₀ + 2 * c + 6 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hBmaj : 5 * (2 * E₀ + 2 * c + 5) ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hBunl : 10 * (E₀ + 2) ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hB400 : 400 * (k : ℝ) ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨Y₀, Q, hY₀, hQ, hGram⟩ := CM.MomentParams.exists_strong_gram_row
  let Jc := (180 : ℝ) ^ k
  let U := Jc * (33 + (2 * (k : ℝ) + 100))
  let V := Jc * (2 * (4 * (10 ^ 12 + 1) * (30 : ℝ) ^ k + 33))
  let W := 33 * (90 : ℝ) ^ k
  let KC := Jc * (2 * (k : ℝ) + 100) + 2 * (Real.sqrt V * Real.sqrt U) +
    (2 * (Real.sqrt W * Real.sqrt U) + 2 * (30 : ℝ) ^ k * Real.sqrt Q)
  have hevK : ∀ᶠ L : ℝ in atTop, KC * L ^ (-t) ≤ L ^ (-E₀) / 3 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      (tendsto_rpow_atTop (sub_pos.mpr ht')).eventually_ge_atTop (3 * KC)] with L hL hlarge
    have hL0 : 0 < L := by linarith
    have he : L ^ (-t) * L ^ (t - E₀) = L ^ (-E₀) := by
      rw [← Real.rpow_add hL0]
      congr 1
      ring
    calc
      _ ≤ (L ^ (t - E₀) / 3) * L ^ (-t) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [← he]; ring
  refine ⟨B + 2, ?_⟩
  intro B₀ hB₀ hB₁ δ _hδ _hδ'
  have hB₀B : B + 2 ≤ B₀ := hB₁
  obtain ⟨Ns, hNs4, hstep⟩ := strong_moment_step hE₀ hk1 η ψ hηb hψs hψ0 hψe hψb
  have hLt : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevx : ∀ᶠ x : ℝ in atTop,
      Real.exp 20 ≤ x ∧ 2 * (k : ℝ) ≤ x ^ (1 - ϱ) ∧ 8 ≤ x ^ (1 - θ₂) :=
    (eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - ϱ)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop _))
  have hevY := (tendsto_rpow_atTop hB).eventually_ge_atTop Y₀
  have hevB := KCSevenMoment.eventually_overlap_budget hk1 hι1 hϱ1 hB400
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp (hLt.eventually (hevx.and (hevK.and (hevY.and hevB))))
  refine ⟨1, one_pos, max (max Ns Ne) 4, le_max_right _ _, ?_⟩
  intro N hN lam hF
  have hNs : Ns ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hN3 : 3 ≤ N := by omega
  obtain ⟨⟨hL20, hLϱ, hLθ⟩, hKC, hYL, hOverlap⟩ :=
    hNe N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hB0 : 0 < B₀ := by linarith
  have hB2 : (2 : ℝ) ≤ B₀ := hB₀
  obtain ⟨h40, hlamk, hHsub⟩ := MinRed.family_large hF hB2 hθ₂' hL20
  intro L J R P V_i V isProdCard M₁ M₂ Y D hM₁ hM₂ hMN hY1 hNY hAYne hD1 hDlo hDhi s hs t₀ ht₀ r hr
  intro A_Y m_arc H_min_rel κ_J distInt isProdOn goodState W_bound C_set r_rel W_box relStates
    validLoop M_R
  have hLbig : (1296 : ℝ) ≤ L := le_trans MinRed.exp_twenty_ge hL20
  have hLtwo : 2 ≤ L := by linarith only [hLbig]
  have hLpos : 0 < L := (by norm_num : (0 : ℝ) < 2).trans_le hLtwo
  have hL1 : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 2).trans hLtwo
  -- the scales
  have hlam1 := MinRed.lam_one_pos hF hB0 hN3
  have hle1 := MinRed.lam_one_le hF hB0 hN3
  have h7 := MinRed.lam_seven_le hF hB0 hN3
  have hmono := MinRed.lam_mono hF hB0 hN3
  have hlamk' : lam k ≤ L ^ θ₂ := hF.2.1
  have hNexp : Real.exp L = (N : ℝ) := Real.exp_log (by positivity)
  have hg : GoodScale N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hcond : ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) := by
        intro i hi
        have h7' := h7 (i + 1) (j + 1) (by omega) (by omega) (by omega)
        have hpos := lt_of_lt_of_le hlam1 (hle1 (i + 1) (by omega) (by omega))
        linarith
      unfold sc
      exact ite_eq_left hcond
    · rw [← hNexp]
      apply Real.exp_le_exp.mpr
      have := hmono (j + 1) k (by omega) (by omega) le_rfl
      linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hF hB0 hN3 hij
  have hv : ∀ j ∈ Finset.range k, (1 : ℝ) / 30 ≤ Vj lam N j := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have h := ((MinRed.Vi_bounds hF hB0 hN4 h40 hlamk hHsub).1 ⟨j, hjk⟩).1
    have h2 := Vj_eq hg ⟨j, hjk⟩
    simp only at h2
    rw [h2]
    exact h
  have hR : (R : ℝ) ≤ L ^ ϱ := R_le hL1 hϱ0.le
  have hsplitϱ : L ^ (1 - ϱ) * L ^ ϱ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hm : ((k * (2 * R) : ℕ) : ℝ) ≤ L := by
    push_cast
    calc (k : ℝ) * (2 * R) = 2 * k * R := by ring
      _ ≤ 2 * k * L ^ ϱ := by gcongr
      _ ≤ L ^ (1 - ϱ) * L ^ ϱ := by gcongr
      _ = L := hsplitϱ
  have hJ1 : L ^ ι ≤ (J : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  let PP : CM.MomentParams := ⟨lam, J, R, E₀ + 2, k, η, ψ, N, Finset.range k, M₁, M₂, Y, D, s, t₀, r⟩
  have hfs : lam 1 ≤ PP.firstScale := by
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold CM.MomentParams.firstScale
    rw [dite_eq_left hne]
    apply Finset.le_inf'
    intro j hj
    have hjk := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hg.1 j hjk]
    exact hle1 (j + 1) (by omega) (by omega)
  have hfsB : B₀ * Real.log L ≤ PP.firstScale := hF.1.trans hfs
  have h40' : 40 ≤ PP.firstScale := h40.trans hfs

  let m := k * (2 * R)
  have hmρ : (m : ℝ) ≤ 2 * (k : ℝ) * L ^ ϱ := by
    calc
      _ = 2 * (k : ℝ) * (R : ℝ) := by dsimp only [m]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)
  have hslot : L ^ (ι * (k : ℝ)) ≤ (PP.slotNumber : ℝ) := by
    rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
    change (L ^ ι) ^ k ≤ (↑((J + 1) ^ k : ℕ) : ℝ)
    push_cast
    exact pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hJ1 k
  have hScaleB : B * Real.log L ≤ PP.firstScale :=
    (mul_le_mul_of_nonneg_right (by linarith only [hB₀B]) (Real.log_nonneg hL1)).trans hfsB
  have hexpB : Real.exp (-PP.firstScale) ≤ L ^ (-B) := by
    simpa only [div_one] using rpow_of_le_log hLpos hScaleB 1 one_pos
  have he' : 2 * Real.exp (-PP.firstScale) ≤
      ChowlaRUON.LL N ^ (-2 * E₀ - 2 * (1 + 3 * (E₀ + 2) + 2 * (k : ℝ)) - 5) := by
    have h1 := rpow_of_le_log hLpos hfsB 1 one_pos
    rw [div_one, div_one] at h1
    change _ ≤ L ^ _
    calc 2 * Real.exp (-PP.firstScale) ≤ L * L ^ (-B₀) :=
          mul_le_mul hLtwo h1 (by positivity) hLpos.le
      _ = L ^ (1 + -B₀) := by rw [Real.rpow_add hLpos, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by
        change 1 + -B₀ ≤ -2 * E₀ - 2 * c - 5
        linarith only [hBexp, hB₀B])
  -- size of Y
  obtain ⟨a, ha⟩ := hAYne
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (MinRed.inA_iff_prod hdisj a).mp haY.2
  have hfm : ∀ i : Fin k, (1 ≤ f i ∧ f i ≤ N) ∧ Nat.Prime (f i) ∧ ¬ (f i ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (f i : ℝ) ∧ (f i : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
    fun i => MinRed.mem_markSet.mp (hf i)
  have hapos : 0 < a := by
    rw [hfa]
    exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
  have hYlow : L ^ (B₀ - 2) ≤ (Y : ℝ) := by
    let i0 : Fin k := ⟨0, by omega⟩
    have hdvd : f i0 ∣ a := by rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hle : (f i0 : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have hlt : Real.exp (lam 1) < (f i0 : ℝ) := by simpa using (hfm i0).2.2.2.1
    have hexp : L ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have hbase := hF.1
      change B₀ * Real.log L ≤ lam 1 at hbase
      linarith only [hbase]
    have ha4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
    have hsq : L ^ B₀ = L ^ (B₀ - 2) * L ^ (2 : ℝ) := by
      rw [← Real.rpow_add hLpos]; ring_nf
    have hL2 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hLtwo 2
    have hpos : 0 ≤ L ^ (B₀ - 2) := Real.rpow_nonneg hLpos.le _
    have h4 := mul_le_mul_of_nonneg_left hL2 hpos
    linarith only [h4, hsq, hexp, hlt, hle, ha4]
  have hYup : (Y : ℝ) ≤ Real.exp (4 * L ^ θ₂) := by
    have hYa : (Y : ℝ) ≤ a := by exact_mod_cast haIcc.1
    have hprod : (a : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]
      push_cast
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => (hfm i).2.2.2.2)
    rw [← Real.exp_sum, Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum]
      at hprod
    have hsum := lam_sum_le hlam1.le hF.2.2 k hk1 le_rfl
    calc (Y : ℝ) ≤ a := hYa
      _ ≤ _ := hprod
      _ ≤ Real.exp (4 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith only [hsum, hlamk'])
  have hθsplit : L ^ (1 - θ₂) * L ^ θ₂ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hθ8 : 8 * L ^ θ₂ ≤ L := by
    calc 8 * L ^ θ₂ ≤ L ^ (1 - θ₂) * L ^ θ₂ := by gcongr
      _ = L := hθsplit
  have hY5 : ChowlaRUON.LL N ^ (5 * (2 * E₀ + 2 * (1 + 3 * (E₀ + 2) + 2 * (k : ℝ)) + 5)) ≤ (Y : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (show 5 * (2 * E₀ + 2 * c + 5) ≤ B₀ - 2 by linarith only [hBmaj, hB₀B])).trans hYlow
  have hY10 : ChowlaRUON.LL N ^ (10 * (E₀ + 2)) ≤ (Y : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hBunl, hB₀B])).trans hYlow
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hlogY : Real.log (Y : ℝ) ≤ 2 * ChowlaRUON.LL N := by
    have hylog := Real.log_le_log hYpos hYup
    rw [Real.log_exp] at hylog
    change _ ≤ 2 * L
    linarith only [hylog, hθ8, hLpos]
  have hYH : 4 * Y ≤ N := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      calc
        (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 :=
          mul_le_mul he1 he1 (by norm_num) (Real.exp_nonneg _)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have : (4 : ℝ) * Y ≤ N := by
      calc (4 : ℝ) * Y ≤ Real.exp 2 * Real.exp (4 * L ^ θ₂) := by gcongr
        _ = Real.exp (2 + 4 * L ^ θ₂) := (Real.exp_add _ _).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith only [hθ8, hLbig])
        _ = N := hNexp
    exact_mod_cast this
  have hsc : ScaleConditions lam N k (Finset.range k) M₁ M₂ Y D s t₀ r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  have hYB : L ^ B ≤ (Y : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hB₀B])).trans hYlow
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (by positivity)
  have hJup : (J : ℝ) + 1 ≤ 2 * L ^ ι := by
    linarith only [hJle, Real.one_le_rpow hL1 hι.le]
  have hJsmall : (J : ℝ) * Real.exp (-PP.firstScale) ≤ 1 := by
    calc
      _ ≤ L ^ ι * L ^ (-B) := mul_le_mul hJle hexpB (by positivity) (by positivity)
      _ = L ^ (ι - B) := by rw [sub_eq_add_neg, Real.rpow_add hLpos]
      _ ≤ _ := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by
        have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith only [hι1, hB400, hk])
  have hOverlap' : (m : ℝ) ^ k *
      ((Y : ℝ) ^ (-1 / 5 : ℝ) + (PP.slotNumber : ℝ) * (Y : ℝ) ^ (-1 / 200 : ℝ) +
        (2 : ℝ) ^ k * ((J : ℝ) * Real.exp (-PP.firstScale))) ≤ 1 := by
    have h := hOverlap (Y : ℝ) (m : ℝ) ((J : ℝ) + 1) (Real.exp (-PP.firstScale))
      (by linarith only [hYB, Real.rpow_nonneg hLpos.le B]) (by positivity) hmρ
      (le_add_of_nonneg_left (Nat.cast_nonneg J)) hJup (Real.exp_nonneg _) hexpB
    refine le_trans ?_ h
    have he : (PP.slotNumber : ℝ) = ((J : ℝ) + 1) ^ k := by
      change (↑((J + 1) ^ k : ℕ) : ℝ) = _
      push_cast
      rfl
    rw [he]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  have hJn : PP.Jp.Nonempty := Finset.card_pos.mp (by
    change 0 < (Finset.range k).card
    rw [Finset.card_range]
    omega)
  have hlast : PP.Jp.max' hJn < k := Finset.mem_range.mp (Finset.max'_mem _ hJn)
  have hmark : 16 ≤ Real.exp (PP.logScale (PP.Jp.max' hJn)) := by
    have hfirst_le := PP.firstScale_le (Finset.max'_mem _ hJn)
    linarith only [h40', hfirst_le, Real.add_one_le_exp (PP.logScale (PP.Jp.max' hJn))]
  have hGram' := fun (n : PP.Memory) (row : PP.StoreRow) =>
    hGram PP m n row (hYL.trans hYB) hN4 hYH hD1 (zero_lt_one.trans_le hs.1)
      rfl hJn hmark hlam1.le
      (fun i hi => hF.2.2 (i + 1) (Nat.succ_pos i) ((Nat.succ_le_of_lt hi).trans_lt hlast))
      hJsmall hOverlap'
  have hRawC := PP.c7RawNorm_le_of_scales ht htu htρ hBraw₁ hBraw₂ hQ.le m hLtwo hm hmρ
    hslot hScaleB hYB (Finset.card_range _) hv
  have hRaw : PP.c7RawNorm m (Q * (Y : ℝ)) ≤ LL N ^ (-E₀) / 3 := hRawC.trans hKC
  have hbound := hstep lam J R N hNs (Finset.range k) M₁ M₂ Y D s t₀ r hsc hv hm h40' he'
    hY5 hY10 hlogY hYH PP.strongGood (Q * (Y : ℝ)) (by positivity) hGram' hRaw
  have hAY : A_Y = PP.active := AY_eq hg hdisj Y
  have hVV : V = VV lam N (Finset.range k) := (VV_eq hg).symm
  have hκ : κ_J = PP.κ := by
    simp only [κ_J, CM.MomentParams.κ]
    rw [hVV]
  have hZ : ∀ U : Finset (Fin k), (Finset.Icc 1 N).filter (isProdOn U) =
      PP.productsOn (U.map Fin.valEmbedding) := by
    intro U
    ext n
    simp only [Finset.mem_filter, CM.MomentParams.productsOn]
    exact and_congr_right (fun _ => prodOn_iff hg U n)
  let GS (cc : ℕ) (r' : ℝ) : Prop :=
    ∀ b ∈ PP.divisors cc, ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ (49 / 100 : ℝ)⌋₊,
      (Y : ℝ) ^ (-51 / 100 : ℝ) < ChowlaRUON.distInt ((l : ℝ) * ((cc / b : ℕ) : ℝ) * r')
  have hYr1 : 1 ≤ (Y : ℝ) := by exact_mod_cast hY1
  have hgood : ∀ cc ρ, goodState cc ρ ↔ GS cc ρ ∧ PP.good cc ρ := by
    intro cc ρ
    simp only [goodState, CM.MomentParams.good, GS, CM.MomentParams.divisors]
    rw [hAY]
    refine and_congr_right (fun hStrong => ?_)
    have hWeak : ∀ b ∈ cc.divisors.filter (fun b => b ∈ PP.active ∧ D ≤ cc / b ∧ cc / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ (1 / 5 : ℝ)⌋₊,
        (Y : ℝ) ^ (-7 / 10 : ℝ) < ChowlaRUON.distInt ((l : ℝ) * ((cc / b : ℕ) : ℝ) * ρ) := by
      intro b hb l hl
      obtain ⟨hl₁, hl₂⟩ := Finset.mem_Icc.mp hl
      have hpow : (Y : ℝ) ^ (1 / 5 : ℝ) ≤ (Y : ℝ) ^ (49 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hYr1 (by norm_num)
      have hf := Nat.floor_le_floor hpow
      have h := hStrong b hb l (Finset.mem_Icc.mpr ⟨hl₁, hl₂.trans hf⟩)
      exact (Real.rpow_le_rpow_of_exponent_le hYr1 (by norm_num)).trans_lt h
    rw [and_iff_right hWeak]
    refine Iff.trans ?_ (forall_fin_subsets _)
    refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
    have hmax := max'_map_val I hI hI.map
    have hlamI : lam ((I.max' hI : ℕ) + 1) = PP.logScale ((I.max' hI : Fin k) : ℕ) :=
      (hg.1 _ (I.max' hI).2).symm
    have hsd : PP.Jp \ I.map Fin.valEmbedding = (Finset.univ \ I).map Fin.valEmbedding :=
      (sdiff_map I).symm
    have hVo : VV PP.lam PP.H ((Finset.univ \ I).map Fin.valEmbedding) =
        ∏ i ∈ Finset.univ \ I, V_i i := VV_map hg _
    have her : (I.map Fin.valEmbedding).erase ((I.max' hI : Fin k) : ℕ) =
        (I.erase (I.max' hI)).map Fin.valEmbedding := (erase_map I _).symm
    rw [hmax, hsd, hVo, ← hlamI]
    apply iff_of_eq
    congr 2
    rw [hZ, hZ]
    ext T
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    rw [CM.MomentParams.exceptional, her, ← hlamI]
    exact Iff.rfl
  have hcset : ∀ cc, cc ∈ C_set ↔ cc ∈ PP.cset := by
    intro cc
    simp only [C_set, CM.MomentParams.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iff hg (J + 1) cc)
  have hstates : relStates = PP.states.filter (fun u => GS u.2 (ChowlaRUON.rrel r u.1)) := by
    ext u
    simp only [relStates, CM.MomentParams.states, Finset.mem_filter, Finset.mem_product]
    rw [hcset u.2, hgood]
    change (_ ∧ (GS u.2 _ ∧ PP.good u.2 _)) ↔ ((_ ∧ PP.good u.2 _) ∧ GS u.2 _)
    tauto
  have hmoment : M_R = PP.maskedMoment PP.strongGood (2 * R) := by
    change M_R = PP.maskedMoment (fun u => GS u.val.2 (ChowlaRUON.rrel r u.val.1)) (2 * R)
    have hH : H_min_rel = ChowlaRUON.Hrel PP.ψ PP.level PP.Y := rfl
    refine PP.c7_named_moment (fun u => GS u.2 (ChowlaRUON.rrel r u.1)) (2 * R)
      relStates A_Y V κ_J H_min_rel ?_ hAY hVV hκ hH
    refine hstates.trans ?_
    exact (Finset.filter_congr_decidable PP.states
      (fun u => GS u.2 (ChowlaRUON.rrel r u.1)) (fun _ => Classical.propDecidable _)).symm
  have hexpo : (-((2 * R : ℕ) : ℝ) * E₀) = -(2 * (R : ℝ)) * E₀ := by push_cast; ring
  rw [hexpo] at hbound
  rw [one_mul, hmoment]
  exact hbound
end KcThm26
