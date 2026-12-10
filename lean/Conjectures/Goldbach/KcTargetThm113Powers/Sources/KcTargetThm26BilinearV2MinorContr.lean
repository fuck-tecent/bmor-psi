import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorInterface
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorRedMarks
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorContrBridge

-- Adapted from lean/Conjectures/Goldbach/KcTargetThm26BilinearV2/Minor/Contr.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

/-! Block B-Min-A: `KcThm26.minContr : MinContrStmt` (Proposition 7.3 / Appendix A).
The moment bound is `KcThm26.CM.moment_step` (forked from the verified module
Conjectures.Goldbach.ChowlaRelativeMomentContraction, see Minor/Contr/*); here we check its
numerical hypotheses for an admissible family and translate the `Fin k`-indexed statement. -/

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

open CM Classical

set_option maxHeartbeats 4000000 in
theorem minContr : MinContrStmt := by
  intro θ₂ ζ ι ϱ hθ₂ hθ₂' hθζ hζ hι hιϱ hϱ E₀ hE₀ η ψ hη hψ
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, hψe, hψb⟩ := hψ
  have hϱ0 : 0 < ϱ := by linarith
  refine ⟨E₀ + 2, by linarith, ⌈(2 * E₀ + 16) / ι⌉₊, Nat.ceil_pos.mpr (by positivity), ?_⟩
  intro k hk
  have hιk : 2 * E₀ + 16 ≤ ι * k := by
    have h := (Nat.ceil_le.mp hk)
    rw [div_le_iff₀ hι] at h
    linarith
  have hk1 : 1 ≤ k := le_trans (Nat.ceil_pos.mpr (by positivity)) hk
  let c := 1 + 3 * (E₀ + 2) + 2 * (k : ℝ)
  have hc : 0 < c := by positivity
  refine ⟨4 * (2 * k + 2 * E₀ + 10) + 5 * (2 * E₀ + 2 * c + 5) + 10 * (E₀ + 2) +
    (2 * E₀ + 2 * c + 6) + 2, ?_⟩
  intro B₀ hB₀ hB₁ δ _hδ _hδ'
  obtain ⟨Ns, hNs4, hstep⟩ := moment_step (E := E₀) hE₀ (k := k) η ψ hηb hψs hψ0 hψe hψb
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevx : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp 20 ≤ x ∧ 2 * (k : ℝ) ≤ x ^ (1 - ϱ) ∧ 8 ≤ x ^ (1 - θ₂) :=
    (Filter.eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - ϱ)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop _))
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually hevx)
  refine ⟨1, one_pos, max (max Ns Ne) 4, le_max_right _ _, ?_⟩
  intro N hN lam hF
  have hNs : Ns ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hN3 : 3 ≤ N := by omega
  obtain ⟨hL20, hLϱ, hLθ⟩ := hNe N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hB0 : 0 < B₀ := by linarith
  have hB2 : (2 : ℝ) ≤ B₀ := hB₀
  obtain ⟨h40, hlamk, hHsub⟩ := MinRed.family_large hF hB2 (by linarith) hL20
  intro L J R P V_i V isProdCard M₁ M₂ Y D hM₁ hM₂ hMN hY1 hNY hAYne hD1 hDlo hDhi s hs t₀ ht₀ r hr
  intro A_Y m_arc H_min_rel κ_J distInt isProdOn goodState W_bound C_set r_rel W_box relStates
    validLoop M_R
  have hLbig : (1296 : ℝ) ≤ L := le_trans MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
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
      exact if_pos hcond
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
  have hslot : ((k * (2 * R) : ℕ) : ℝ) / (((J : ℝ) + 1) ^ k) ≤ L ^ (-2 * E₀ - 9) := by
    have hX : L ^ (ι * k) ≤ ((J : ℝ) + 1) ^ k := by
      rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hJ1 k
    have hX2 : L ^ (2 * E₀ + 16) ≤ ((J : ℝ) + 1) ^ k :=
      (Real.rpow_le_rpow_of_exponent_le hL1 hιk).trans hX
    calc _ ≤ L / L ^ (2 * E₀ + 16) := div_le_div₀ hLpos.le hm (by positivity) hX2
      _ = L ^ (1 - (2 * E₀ + 16)) := by rw [Real.rpow_sub hLpos, Real.rpow_one]
      _ ≤ L ^ (-2 * E₀ - 9) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  let PP : MomentParams := ⟨lam, J, R, E₀ + 2, k, η, ψ, N, Finset.range k, M₁, M₂, Y, D, s, t₀, r⟩
  have hfs : lam 1 ≤ PP.firstScale := by
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold MomentParams.firstScale
    rw [dif_pos hne]
    apply Finset.le_inf'
    intro j hj
    have hjk := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hg.1 j hjk]
    exact hle1 (j + 1) (by omega) (by omega)
  have hfsB : B₀ * Real.log L ≤ PP.firstScale := hF.1.trans hfs
  have h40' : 40 ≤ PP.firstScale := h40.trans hfs
  have hcdef : c = 1 + 3 * (E₀ + 2) + 2 * (k : ℝ) := rfl
  have he : 100 * ChowlaRUON.LL N ^ (2 * (k : ℝ)) * Real.exp (-PP.firstScale / 4) ≤
      ChowlaRUON.LL N ^ (-(2 * E₀ + 9)) := by
    have h1 := rpow_of_le_log hLpos hfsB 4 (by norm_num)
    change 100 * L ^ (2 * (k : ℝ)) * _ ≤ L ^ _
    calc 100 * L ^ (2 * (k : ℝ)) * Real.exp (-PP.firstScale / 4)
        ≤ L * L ^ (2 * (k : ℝ)) * L ^ (-B₀ / 4) := by
          gcongr
          linarith
      _ = L ^ (1 + 2 * (k : ℝ) + -B₀ / 4) := by
          rw [Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have he' : 2 * Real.exp (-PP.firstScale) ≤
      ChowlaRUON.LL N ^ (-2 * E₀ - 2 * (1 + 3 * (E₀ + 2) + 2 * (k : ℝ)) - 5) := by
    have h1 := rpow_of_le_log hLpos hfsB 1 one_pos
    rw [div_one, div_one] at h1
    change _ ≤ L ^ _
    calc 2 * Real.exp (-PP.firstScale) ≤ L * L ^ (-B₀) := by
          gcongr
          linarith
      _ = L ^ (1 + -B₀) := by rw [Real.rpow_add hLpos, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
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
      have := hF.1
      change B₀ * Real.log L ≤ lam 1 at this
      linarith
    have ha4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
    have hsq : L ^ B₀ = L ^ (B₀ - 2) * L ^ (2 : ℝ) := by
      rw [← Real.rpow_add hLpos]; ring_nf
    have hL2 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have hpos : 0 ≤ L ^ (B₀ - 2) := Real.rpow_nonneg hLpos.le _
    have h4 := mul_le_mul_of_nonneg_left hL2 hpos
    linarith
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
      _ ≤ Real.exp (4 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
  have hθsplit : L ^ (1 - θ₂) * L ^ θ₂ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hθ8 : 8 * L ^ θ₂ ≤ L := by
    calc 8 * L ^ θ₂ ≤ L ^ (1 - θ₂) * L ^ θ₂ := by gcongr
      _ = L := hθsplit
  have hY5 : ChowlaRUON.LL N ^ (5 * (2 * E₀ + 2 * (1 + 3 * (E₀ + 2) + 2 * (k : ℝ)) + 5)) ≤ (Y : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)).trans hYlow
  have hY10 : ChowlaRUON.LL N ^ (10 * (E₀ + 2)) ≤ (Y : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)).trans hYlow
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hlogY : Real.log (Y : ℝ) ≤ 2 * ChowlaRUON.LL N := by
    have := Real.log_le_log hYpos hYup
    rw [Real.log_exp] at this
    change _ ≤ 2 * L
    linarith
  have hYH : 4 * Y ≤ N := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have : (4 : ℝ) * Y ≤ N := by
      calc (4 : ℝ) * Y ≤ Real.exp 2 * Real.exp (4 * L ^ θ₂) := by gcongr
        _ = Real.exp (2 + 4 * L ^ θ₂) := (Real.exp_add _ _).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
        _ = N := hNexp
    exact_mod_cast this
  have hsc : ScaleConditions lam N k (Finset.range k) M₁ M₂ Y D s t₀ r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  have hbound := hstep lam J R N hNs (Finset.range k) M₁ M₂ Y D s t₀ r hsc hv hm hslot h40' he he'
    hY5 hY10 hlogY hYH
  have hAY : A_Y = PP.active := AY_eq hg hdisj Y
  have hVV : V = VV lam N (Finset.range k) := (VV_eq hg).symm
  have hκ : κ_J = PP.κ := by
    simp only [κ_J, MomentParams.κ]
    rw [hVV]
  have hZ : ∀ U : Finset (Fin k), (Finset.Icc 1 N).filter (isProdOn U) =
      PP.productsOn (U.map Fin.valEmbedding) := by
    intro U
    ext n
    simp only [Finset.mem_filter, MomentParams.productsOn]
    exact and_congr_right (fun _ => prodOn_iff hg U n)
  have hgood : ∀ cc ρ, goodState cc ρ ↔ PP.good cc ρ := by
    intro cc ρ
    simp only [goodState, MomentParams.good]
    rw [hAY]
    refine and_congr Iff.rfl ?_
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
    rw [MomentParams.exceptional, her, ← hlamI]
    exact Iff.rfl
  have hcset : ∀ cc, cc ∈ C_set ↔ cc ∈ PP.cset := by
    intro cc
    simp only [C_set, MomentParams.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iff hg (J + 1) cc)
  have hstates : relStates = PP.states := by
    ext u
    simp only [relStates, MomentParams.states, Finset.mem_filter, Finset.mem_product]
    rw [hcset u.2, hgood]
    exact Iff.rfl
  have hmoment : M_R = PP.moment (2 * R) := by
    unfold M_R MomentParams.moment
    apply Finset.sum_congr
    · ext γ
      rw [Finset.mem_filter, Finset.mem_filter, hstates]
      refine and_congr_right (fun _ => ?_)
      simp only [validLoop, MomentParams.allowed, hAY]
      have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * R + 1)) = 0 := Fin.ext (by simp)
      rw [hzero]
      exact Iff.rfl
    intro γ _
    rw [hκ]
    apply congrArg (fun a : ℂ => (PP.κ : ℂ) *
      (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [MomentParams.edge, hVV]
    rfl
  have hexpo : (-((2 * R : ℕ) : ℝ) * E₀) = -(2 * (R : ℝ)) * E₀ := by push_cast; ring
  rw [hexpo] at hbound
  rw [one_mul, hmoment]
  exact hbound

end KcThm26
