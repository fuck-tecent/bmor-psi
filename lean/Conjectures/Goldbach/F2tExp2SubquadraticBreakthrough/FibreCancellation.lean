import Conjectures.Goldbach.F2tExp2SubquadraticBreakthrough.FibreCancellationBase

namespace F2tQ4b1

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2B
open Char2Chowla.Part27b2C
open scoped Classical

section FibreAvgBounds

set_option maxHeartbeats 800000 in
theorem direct_fibre_avg_bound {K m J0 : ℕ} {M w : Fin K → F2Poly}
    (hg : GoodFibreTuple K m J0 M w) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    (|((∑ u : Polynomial.degreeLT F2 m,
        ∏ k : Fin K, muK ((u.1 + w k) ^ 2 + Polynomial.X * (M k) ^ 2) : ℤ) : ℝ)| / (2 : ℝ) ^ m) ^
      (2 ^ (60 * K + 4)) ≤
      (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  set R := commonR J0 M
  set kOf : F2Poly → Fin K := fun P =>
    if hex : ∃ k : Fin K, P ∈ irredSuppK (sqfreePartK (M k))
    then Classical.choose hex else ⟨0, by have := hg.hK1; omega⟩
  set compM : F2Poly → F2Poly := fun P => M (kOf P)
  set compU : F2Poly → Finset F2Poly := fun P =>
    (Finset.univ.filter (fun j : Fin K => M j = M (kOf P))).image (fun j => w j)
  obtain ⟨m_box, Qstar, Bs, hmb_lo, hmb_hi, hBs_pos, hBs_le, hQmon, hQsqf, hQdegA, hQdegB,
    hQdeg_lt, hQdeg1, hcopRQ, hBs_props, hBs_pw, hsupp, hQcase⟩ := choose_qstar_and_bins hg
  have hBs_mon : ∀ B ∈ Bs, B.Monic := fun B hB => (hBs_props B hB).1
  have hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar := fun B hB => (hBs_props B hB).2.2.1
  obtain ⟨hB_cards, hB_gt⟩ := common_bins_sum_cards_le hg hQmon hBs_mon hBs_pw hsupp
  obtain ⟨hQ_good, hB_U⟩ := common_hQ_good hg false hQmon hBs_mon hsupp
  set Bnd : ℝ := ((2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 * (m : ℝ) *
      (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ))) ^ ((1 : ℝ) / ((2 : ℝ) ^ (60 * K + 4)))
  set Target : ℝ := (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ))
  have hTarget_nn : 0 ≤ Target := by positivity
  -- Prove avg <= Bnd via coset averaging; actually prove |avg|^(2^(60*K+4)) <= Target directly using rpow!
  have hBnd_pow : Bnd ^ (2 ^ (60 * K + 4)) = Target := by
    dsimp only [Bnd]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTarget_nn]
    have hne : (2 : ℝ) ^ (60 * K + 4) ≠ 0 := by positivity
    rw [show (1 : ℝ) / (2 : ℝ) ^ (60 * K + 4) * ((2 ^ (60 * K + 4) : ℕ) : ℝ) = 1 by
      push_cast; field_simp [hne], Real.rpow_one]
  have havg_le_Bnd : |((∑ u : Polynomial.degreeLT F2 m,
        ∏ k : Fin K, muK ((u.1 + w k) ^ 2 + Polynomial.X * (M k) ^ 2) : ℤ) : ℝ)| / (2 : ℝ) ^ m ≤ Bnd := by
    rw [Int.cast_sum]
    refine abs_sum_degreeLT_le_subBox_avg (m_box := m_box) (by omega)
      (fun u => ∏ k : Fin K, muK ((u + w k) ^ 2 + Polynomial.X * (M k) ^ 2)) Bnd (fun top => ?_)
    set α := (m_box + 1) / 2
    set β := m_box / 2
    have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
    have hαβ : α + β = m_box := by dsimp only [α, β]; omega
    set x0 := splitPairK (top.1 * Polynomial.X ^ m_box)
    -- Obtain constant sign eps_k for each k on this coset
    have hsign_of : ∀ k : Fin K, ∃ ε : ℤ, |ε| = 1 ∧ ∀ x ∈ subBoxK α β x0,
        muK ((frobNormMapK x + w k) ^ 2 + Polynomial.X * (M k) ^ 2) =
          ε * chiSingleHcanK (M k) (w k) x *
            ∏ P ∈ irredSuppK (sqfreePartK (M k)), chiMultiPK (M k) {w k} P x := by
      intro k
      set Fbase := top.1 * Polynomial.X ^ m_box + w k
      have hFb_deg : Fbase.natDegree ≤ m := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hg.hw_deg k))
        by_cases ht0 : top.1 = 0
        · rw [ht0, zero_mul, Polynomial.natDegree_zero]; omega
        · rw [Polynomial.natDegree_mul ht0 (pow_ne_zero m_box Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
          have hlt := natDegree_lt_of_mem_degreeLTK top.2 ht0
          omega
      have h400J : 400 * J0 ≤ m := le_trans (by nlinarith [hg.hK1]) hg.hm
      have hMd1 : 1 ≤ (M k).natDegree := by have := hg.hM_lo k; have := hg.hJ0; omega
      have hmbox_le : m_box ≤ (M k).natDegree := by have := hg.hM_lo k; omega
      have hdeg_sum : Fbase.natDegree + m_box ≤ 2 * (M k).natDegree := by have := hg.hM_lo k; omega
      obtain ⟨ε, hε1, hε_eq⟩ := muK_frob_coset_sign_F2 (hg.hM_mon k) hMd1 hmbox_le hdeg_sum
      refine ⟨ε, hε1, fun x hx => ?_⟩
      refine single_crt_split_of_sign_K (hg.hM_mon k) x ε (fun W hcop hW => ?_)
      have hrem_mem : frobNormMapK x + top.1 * Polynomial.X ^ m_box ∈ Polynomial.degreeLT F2 m_box := by
        have hx0 : x + x0 ∈ subBoxK α β 0 := by
          rw [mem_subBoxK_iff] at hx ⊢; simpa using hx
        have h1 := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mp hx0
        rw [hαβ, frobNormMapK_add, frobNormMapK_splitPairK] at h1
        exact h1
      have heq_F : frobNormMapK x + w k = Fbase + (frobNormMapK x + top.1 * Polynomial.X ^ m_box) := by
        dsimp only [Fbase]
        have h2 := add_self_polyK (K := F2) (top.1 * Polynomial.X ^ m_box)
        calc frobNormMapK x + w k = (top.1 * Polynomial.X ^ m_box + top.1 * Polynomial.X ^ m_box) + (frobNormMapK x + w k) := by rw [h2, zero_add]
          _ = _ := by ring
      rw [heq_F] at hcop hW ⊢
      exact hε_eq _ hrem_mem W hcop hW
    let εof : Fin K → ℤ := fun k => Classical.choose (hsign_of k)
    have hε_abs : ∀ k, |εof k| = 1 := fun k => (Classical.choose_spec (hsign_of k)).1
    have hε_eq : ∀ k, ∀ x ∈ subBoxK α β x0,
        muK ((frobNormMapK x + w k) ^ 2 + Polynomial.X * (M k) ^ 2) =
          εof k * chiSingleHcanK (M k) (w k) x *
            ∏ P ∈ irredSuppK (sqfreePartK (M k)), chiMultiPK (M k) {w k} P x :=
      fun k => (Classical.choose_spec (hsign_of k)).2
    let εtot : ℤ := ∏ k : Fin K, εof k
    have hεtot : |εtot| = 1 := by
      dsimp only [εtot]; rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun k _ => hε_abs k)
    let fR : (F2Poly × F2Poly) → ℤ := fun x =>
      ∏ k : Fin K, chiSingleHcanK (M k) (w k) x *
        ∏ P ∈ (irredSuppK (sqfreePartK (M k))).filter (fun P => P ∣ R), chiMultiPK (M k) {w k} P x
    have hfR_abs : ∀ x, |fR x| ≤ 1 := fun x => by
      dsimp only [fR]
      refine abs_finset_prod_le_one_int Finset.univ _ (fun k _ => ?_)
      rw [abs_mul]
      have h1 := abs_chiSingleHcanK_le_one (M k) (w k) x
      have h2 := abs_finset_prod_le_one_int ((irredSuppK (sqfreePartK (M k))).filter (fun P => P ∣ R))
        (fun P => chiMultiPK (M k) {w k} P x) (fun P _ => abs_chiMultiPK_le_one _ _ _ _)
      nlinarith [abs_nonneg (chiSingleHcanK (M k) (w k) x),
        abs_nonneg (∏ P ∈ (irredSuppK (sqfreePartK (M k))).filter (fun P => P ∣ R), chiMultiPK (M k) {w k} P x)]
    have hfR_inv : ∀ x t1 t2, fR (x.1 + R * t1, x.2 + R * t2) = fR x := fun x t1 t2 => by
      dsimp only [fR]
      refine Finset.prod_congr rfl (fun k _ => congrArg₂ (· * ·) ?_ ?_)
      · exact chiSingleHcanK_periodic (sqfullPartK_dvd_commonR J0 M k) x (R * t1, R * t2)
          (dvd_mul_right R t1) (dvd_mul_right R t2)
      · refine Finset.prod_congr rfl (fun P hP => ?_)
        have hPR := (Finset.mem_filter.mp hP).2
        have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
        rw [chiMultiPK_modByMonic _ _ hPm, chiMultiPK_modByMonic _ _ hPm x]
        refine congrArg (chiMultiPK (M k) {w k} P) (Prod.ext ?_ ?_)
        · exact modByMonic_eq_of_dvd_sub_F2 hPm (by rw [add_sub_cancel_left]; exact dvd_trans hPR (dvd_mul_right R t1))
        · exact modByMonic_eq_of_dvd_sub_F2 hPm (by rw [add_sub_cancel_left]; exact dvd_trans hPR (dvd_mul_right R t2))
    let data : FibreSplitDataK F2 :=
      { α := α
        β := β
        hbal := hbal
        x₀ := x0
        L := K
        t := Bs.length
        j₀ := J0
        R := R
        B := fun r => Bs[r.1]
        Qstar := Qstar
        fR := fR
        compM := compM
        compU := compU
        hRm := commonR_monic J0 M
        hRdegA := by have := commonR_deg_le hg; dsimp only [α, R]; omega
        hRdegB := by have := commonR_deg_le hg; dsimp only [β, R]; omega
        hfR_abs := hfR_abs
        hfR_inv := hfR_inv
        hBm := fun r => hBs_mon Bs[r.1] (List.getElem_mem r.2)
        hBdeg := fun r => by rw [hαβ]; exact (hBs_props Bs[r.1] (List.getElem_mem r.2)).2.1
        hQmon := hQmon
        hQsqf := hQsqf
        hQdegA := hQdegA
        hQdegB := hQdegB
        hQdeg_lt := by rw [hαβ]; exact hQdeg_lt
        hQdeg1 := hQdeg1
        hcopRQ := hcopRQ
        hcopBQ := fun r => (hBs_props Bs[r.1] (List.getElem_mem r.2)).2.2.1
        hQ_good := hQ_good
        hB_U := hB_U }
    have hsum_eq : (∑ x ∈ subBoxK α β x0, ∏ k : Fin K, muK ((frobNormMapK x + w k) ^ 2 + Polynomial.X * (M k) ^ 2)) =
        εtot * subBoxSumQuadK data (fun _ => 1) := by
      unfold subBoxSumQuadK
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.prod_congr rfl (fun k _ => hε_eq k x hx)]
      simp_rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (M _))) (fun P => P ∣ R)]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hgrp := group_nonR_chiMultiPK hg false hQmon hBs_mon hBs_pw hBsQ hsupp x
      dsimp only [data, fR, εtot, R, kOf, compM, compU] at hgrp ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hgrp
      rw [Finset.prod_mul_distrib, hgrp]; ring
    have hvdc := prop_multifibre_vdc_quad_F2 data hBs_pos (fun _ => 1)
      (fun x δ1 δ2 δ3 => by simp [deltaList_cons, deltaList_nil, deltaOne])
    have herr := vdc_error_terms_bound hg data rfl rfl hBs_le (by dsimp only [data, FibreSplitDataK.mBox]; omega)
      (by dsimp only [data, FibreSplitDataK.mBox]; have := hg.hm; omega) (commonR_deg_le hg) hB_gt hB_cards
      (by dsimp only [data, FibreSplitDataK.mBox, FibreSplitDataK.omegaStar]; rw [hαβ]; exact hQcase)
    have hbox_le1 : |(subBoxSumQuadK data (fun _ => 1) : ℝ)| / (2 : ℝ) ^ m_box ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : |(subBoxSumQuadK data (fun _ => 1) : ℝ)| ≤ ∑ _x ∈ subBoxK α β x0, (1 : ℝ) := by
        unfold subBoxSumQuadK; push_cast
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
        have hterm : |data.fR x * (1 : ℤ) * (∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x) *
            chiProdK data.compM data.compU data.Qstar x| ≤ 1 := by
          rw [mul_one, abs_mul, abs_mul]
          have h1 := data.hfR_abs x
          have h2 : |∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x| ≤ 1 :=
            abs_finset_prod_le_one_int Finset.univ _ (fun r _ =>
              abs_finset_prod_le_one_int _ _ (fun P _ => abs_chiMultiPK_le_one _ _ _ _))
          have h3 : |chiProdK data.compM data.compU data.Qstar x| ≤ 1 :=
            abs_finset_prod_le_one_int _ _ (fun P _ => abs_chiMultiPK_le_one _ _ _ _)
          have h12 : |data.fR x| * |∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x| ≤ 1 := by
            nlinarith [abs_nonneg (data.fR x), abs_nonneg (∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x)]
          nlinarith [abs_nonneg (chiProdK data.compM data.compU data.Qstar x)]
        exact_mod_cast hterm
      refine h1.trans_eq ?_
      rw [Finset.sum_const, card_subBoxK, nsmul_eq_mul, mul_one, hαβ]
      have hq : qK F2 = 2 := by unfold qK; norm_num
      rw [hq]; norm_cast
    have hk_le : 2 ^ data.kSteps ≤ 2 ^ (60 * K + 4) :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [data, FibreSplitDataK.kSteps]; omega)
    have hpow_le : (|(subBoxSumQuadK data (fun _ => 1) : ℝ)| / (2 : ℝ) ^ m_box) ^ (2 ^ (60 * K + 4)) ≤ Target := by
      have hm_eq : data.mBox = m_box := hαβ
      rw [hm_eq] at hvdc
      exact (pow_le_pow_of_le_one (by positivity) hbox_le1 hk_le).trans (hvdc.trans herr)
    have hle_Bnd : |(subBoxSumQuadK data (fun _ => 1) : ℝ)| / (2 : ℝ) ^ m_box ≤ Bnd := by
      rw [← hBnd_pow] at hpow_le
      exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ (60 * K + 4) ≠ 0) (by positivity) hpow_le
    rw [← Int.cast_sum, hsum_eq, Int.cast_mul, abs_mul, show |(εtot : ℝ)| = 1 by exact_mod_cast hεtot, one_mul]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m_box)).mp hle_Bnd
  calc _ ≤ Bnd ^ (2 ^ (60 * K + 4)) := pow_le_pow_left₀ (by positivity) havg_le_Bnd _
    _ = Target := hBnd_pow

set_option maxHeartbeats 800000 in
theorem tdual_fibre_avg_bound {K m J0 : ℕ} {M w : Fin K → F2Poly}
    (hg : GoodFibreTuple K m J0 M w) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    (|((∑ u : Polynomial.degreeLT F2 m,
        ∏ k : Fin K, muK ((M k) ^ 2 + Polynomial.X * (u.1 + w k) ^ 2) : ℤ) : ℝ)| / (2 : ℝ) ^ (m + 1)) ^
      (2 ^ (60 * K + 4)) ≤
      (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  set R := commonR J0 M
  set kOf : F2Poly → Fin K := fun P =>
    if hex : ∃ k : Fin K, P ∈ irredSuppK (sqfreePartK (M k))
    then Classical.choose hex else ⟨0, by have := hg.hK1; omega⟩
  set compM : F2Poly → F2Poly := fun P => M (kOf P)
  set compU : F2Poly → Finset F2Poly := fun P =>
    (Finset.univ.filter (fun j : Fin K => M j = M (kOf P))).image (fun j => Polynomial.X * w j)
  obtain ⟨m_box, Qstar, Bs, hmb_lo, hmb_hi, hBs_pos, hBs_le, hQmon, hQsqf, hQdegA, hQdegB,
    hQdeg_lt, hQdeg1, hcopRQ, hBs_props, hBs_pw, hsupp, hQcase⟩ := choose_qstar_and_bins hg
  have hBs_mon : ∀ B ∈ Bs, B.Monic := fun B hB => (hBs_props B hB).1
  have hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar := fun B hB => (hBs_props B hB).2.2.1
  obtain ⟨hB_cards, hB_gt⟩ := common_bins_sum_cards_le hg hQmon hBs_mon hBs_pw hsupp
  obtain ⟨hQ_good, hB_U⟩ := common_hQ_good hg true hQmon hBs_mon hsupp
  set Target : ℝ := (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ))
  have hTarget_nn : 0 ≤ Target := by positivity
  set Bnd : ℝ := Target ^ ((1 : ℝ) / ((2 : ℝ) ^ (60 * K + 4)))
  have hBnd_pow : Bnd ^ (2 ^ (60 * K + 4)) = Target := by
    dsimp only [Bnd]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTarget_nn]
    have hne : (2 : ℝ) ^ (60 * K + 4) ≠ 0 := by positivity
    rw [show (1 : ℝ) / (2 : ℝ) ^ (60 * K + 4) * ((2 ^ (60 * K + 4) : ℕ) : ℝ) = 1 by
      push_cast; field_simp [hne], Real.rpow_one]
  set m_in := m_box - 1
  have h400J : 400 * J0 ≤ m := le_trans (by nlinarith [hg.hK1]) hg.hm
  have hm_box_pos : 1 ≤ m_box := by have := hg.hJ0; omega
  have hmin_add : m_in + 1 = m_box := by dsimp only [m_in]; omega
  have havg_le_2Bnd : |((∑ u : Polynomial.degreeLT F2 m,
        ∏ k : Fin K, muK ((M k) ^ 2 + Polynomial.X * (u.1 + w k) ^ 2) : ℤ) : ℝ)| / (2 : ℝ) ^ m ≤ 2 * Bnd := by
    rw [Int.cast_sum]
    refine abs_sum_degreeLT_le_subBox_avg (m_box := m_in) (by omega)
      (fun u => ∏ k : Fin K, muK ((M k) ^ 2 + Polynomial.X * (u + w k) ^ 2)) (2 * Bnd) (fun top => ?_)
    set α0 := (m_in + 1) / 2
    set β0 := m_in / 2
    have hbal0 : α0 = β0 ∨ α0 = β0 + 1 := by dsimp only [α0, β0]; omega
    have hαβ0 : α0 + β0 = m_in := by dsimp only [α0, β0]; omega
    set α := β0 + 1
    set β := α0
    have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β, α0, β0]; omega
    have hαβ : α + β = m_box := by dsimp only [α, β]; omega
    have hα_eq : α = (m_box + 1) / 2 := by dsimp only [α, β0, m_in]; omega
    have hβ_eq : β = m_box / 2 := by dsimp only [β, α0, m_in]; omega
    set x0 := splitPairK (top.1 * Polynomial.X ^ m_in)
    set x0' : F2Poly × F2Poly := (Polynomial.X * x0.2, x0.1)
    -- Rewrite sum over subBoxK α0 β0 x0 as sum over subBoxK α β x0' with indX
    have hrew_tdual :
        (∑ x ∈ subBoxK α0 β0 x0, ∏ k : Fin K, muK ((M k) ^ 2 + Polynomial.X * (frobNormMapK x + w k) ^ 2)) =
        ∑ x' ∈ subBoxK α β x0',
          (if Polynomial.X ∣ x'.1 then (1 : ℤ) else 0) *
            ∏ k : Fin K, muK ((M k) ^ 2 + Polynomial.X * (frobNormMapK (x'.2, x'.1 /ₘ Polynomial.X) + w k) ^ 2) := by
      have h1 := sum_subBoxK_tdual_eq (α := α0) (β := β0) x0
        (fun x' => ∏ k : Fin K, muK ((M k) ^ 2 + Polynomial.X * (frobNormMapK (x'.2, x'.1 /ₘ Polynomial.X) + w k) ^ 2))
      rw [← h1]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hdivX : (Polynomial.X * x.2) /ₘ Polynomial.X = x.2 := by
        have h := Polynomial.modByMonic_add_div (Polynomial.X * x.2) Polynomial.X
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd Polynomial.monic_X).mpr (dvd_mul_right _ _), zero_add] at h
        exact mul_left_cancel₀ Polynomial.X_ne_zero h
      rw [hdivX]
    -- Per-factor CRT decomposition for both Type-1 and Type-2
    have hXpr : Prime (Polynomial.X : F2Poly) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X
    have hfac_of : ∀ k : Fin K,
        ∃ (ε : ℤ) (fRk : (F2Poly × F2Poly) → ℤ) (fQk : (F2Poly × F2Poly) → ℤ),
          |ε| = 1 ∧ (∀ x', |fRk x'| ≤ 1) ∧
          (∀ x' t1 t2, fRk (x'.1 + R * t1, x'.2 + R * t2) = fRk x') ∧
          (∀ x' δ1 δ2 δ3, deltaList [δ1, δ2, δ3] fQk x' = 1) ∧
          (∀ x' ∈ subBoxK α β x0', Polynomial.X ∣ x'.1 →
            muK ((M k) ^ 2 + Polynomial.X * (frobNormMapK (x'.2, x'.1 /ₘ Polynomial.X) + w k) ^ 2) =
              ε * fRk x' * fQk x' *
                ∏ P ∈ (irredSuppK (sqfreePartK (M k))).filter (fun P => ¬ (P ∣ R)),
                  chiMultiPK (M k) {Polynomial.X * w k} P x') := by
      intro k
      by_cases hXM : Polynomial.X ∣ M k
      · -- Type-2: M k = X * Mt
        set Mt := M k /ₘ Polynomial.X
        have hM_eq : M k = Polynomial.X * Mt := by
          have h := Polynomial.modByMonic_add_div (M k) Polynomial.X
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd Polynomial.monic_X).mpr hXM, zero_add] at h
          exact h.symm
        have hMtm : Mt.Monic := monic_of_ne_zero_F2 (fun h0 => (hg.hM_mon k).ne_zero (by rw [hM_eq, h0, mul_zero]))
        have hMt_deg : Mt.natDegree = (M k).natDegree - 1 := by
          have h := congrArg Polynomial.natDegree hM_eq
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hMtm.ne_zero, Polynomial.natDegree_X] at h; omega
        set Fbase := top.1 * Polynomial.X ^ m_in + w k
        have hFb_deg : Fbase.natDegree ≤ m := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hg.hw_deg k))
          by_cases ht0 : top.1 = 0
          · rw [ht0, zero_mul, Polynomial.natDegree_zero]; omega
          · rw [Polynomial.natDegree_mul ht0 (pow_ne_zero m_in Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
            have hlt := natDegree_lt_of_mem_degreeLTK top.2 ht0; omega
        have hMd1 : 1 ≤ Mt.natDegree := by have := hg.hM_lo k; have := hg.hJ0; omega
        have hmin_le : m_in ≤ Mt.natDegree := by have := hg.hM_lo k; omega
        have hdeg_sum : Fbase.natDegree + m_in ≤ 2 * Mt.natDegree := by
          have := hg.hM_lo k; have := hg.hJ0; have := hg.hK1; omega
        obtain ⟨ε0, hε0, hε0_eq⟩ := muK_frob_coset_sign_F2 hMtm hMd1 hmin_le hdeg_sum
        let indNoX : (F2Poly × F2Poly) → ℤ := fun x' => if ¬ (Polynomial.X ∣ x'.2 + split0K (w k)) then 1 else 0
        let fRk : (F2Poly × F2Poly) → ℤ := fun x' =>
          indNoX x' * chiSingleHcanK Mt (w k) (x'.2, x'.1 /ₘ Polynomial.X) *
            ∏ P ∈ (irredSuppK (sqfreePartK Mt)).filter (fun P => P ∣ R),
              chiMultiPK Mt {w k} P (x'.2, x'.1 /ₘ Polynomial.X)
        let fQk : (F2Poly × F2Poly) → ℤ := fun x' =>
          ∏ P ∈ (irredSuppK (sqfreePartK Mt)).filter (fun P => ¬ (P ∣ R)),
            quadPhaseLocal P Mt (w k) x'
        refine ⟨-ε0, fRk, fQk, by rw [abs_neg]; exact hε0, ?_, ?_, ?_, ?_⟩
        · intro x'; dsimp only [fRk, indNoX]
          have h1 : |(if ¬ Polynomial.X ∣ x'.2 + split0K (w k) then (1 : ℤ) else 0)| ≤ 1 := by split_ifs <;> norm_num
          have h2 := abs_chiSingleHcanK_le_one Mt (w k) (x'.2, x'.1 /ₘ Polynomial.X)
          have h3 := abs_finset_prod_le_one_int ((irredSuppK (sqfreePartK Mt)).filter (fun P => P ∣ R))
            (fun P => chiMultiPK Mt {w k} P (x'.2, x'.1 /ₘ Polynomial.X)) (fun P _ => abs_chiMultiPK_le_one _ _ _ _)
          rw [abs_mul, abs_mul]
          have h12 : |(if ¬ Polynomial.X ∣ x'.2 + split0K (w k) then (1 : ℤ) else 0)| *
              |chiSingleHcanK Mt (w k) (x'.2, x'.1 /ₘ Polynomial.X)| ≤ 1 := by
            nlinarith [abs_nonneg (if ¬ Polynomial.X ∣ x'.2 + split0K (w k) then (1 : ℤ) else 0),
              abs_nonneg (chiSingleHcanK Mt (w k) (x'.2, x'.1 /ₘ Polynomial.X))]
          nlinarith [abs_nonneg (∏ P ∈ (irredSuppK (sqfreePartK Mt)).filter (fun P => P ∣ R),
            chiMultiPK Mt {w k} P (x'.2, x'.1 /ₘ Polynomial.X))]
        · intro x' t1 t2
          have hXR : Polynomial.X ∣ R := dvd_trans ⟨Polynomial.X, sq _⟩ (X_sq_dvd_commonR J0 M)
          have hX2R : Polynomial.X ^ 2 ∣ R := X_sq_dvd_commonR J0 M
          obtain ⟨R1, hR1⟩ := hXR
          have hdiv_shift : (x'.1 + R * t1) /ₘ Polynomial.X = x'.1 /ₘ Polynomial.X + R1 * t1 := by
            have h1 := Polynomial.modByMonic_add_div x'.1 Polynomial.X
            have h2 := Polynomial.modByMonic_add_div (x'.1 + R * t1) Polynomial.X
            have hmod_eq : (x'.1 + R * t1) %ₘ Polynomial.X = x'.1 %ₘ Polynomial.X :=
              modByMonic_eq_of_dvd_sub_F2 Polynomial.monic_X
                (by rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left ⟨R1, hR1⟩ t1)
            rw [hmod_eq] at h2
            apply mul_left_cancel₀ Polynomial.X_ne_zero
            calc Polynomial.X * ((x'.1 + R * t1) /ₘ Polynomial.X)
                = (x'.1 + R * t1) - x'.1 %ₘ Polynomial.X := by linear_combination h2
              _ = (x'.1 - x'.1 %ₘ Polynomial.X) + Polynomial.X * (R1 * t1) := by rw [hR1]; ring
              _ = Polynomial.X * (x'.1 /ₘ Polynomial.X) + Polynomial.X * (R1 * t1) := by linear_combination -h1
              _ = Polynomial.X * (x'.1 /ₘ Polynomial.X + R1 * t1) := by ring
          dsimp only [fRk, indNoX]
          rw [hdiv_shift]
          have hind_eq : (Polynomial.X ∣ x'.2 + R * t2 + split0K (w k)) ↔ Polynomial.X ∣ x'.2 + split0K (w k) := by
            have hrew : x'.2 + R * t2 + split0K (w k) = (x'.2 + split0K (w k)) + R * t2 := by ring
            rw [hrew]
            exact ⟨fun h => by
              have hsub : x'.2 + split0K (w k) = (x'.2 + split0K (w k) + R * t2) - R * t2 := by ring
              rw [hsub]; exact dvd_sub h (dvd_mul_of_dvd_left ⟨R1, hR1⟩ t2),
              fun h => dvd_add h (dvd_mul_of_dvd_left ⟨R1, hR1⟩ t2)⟩
          have hsqf_R1 : sqfullPartK Mt ∣ R1 := by
            have hd := X_mul_sqfullPartK_divX_dvd_commonR J0 M k hM_eq hMtm
            rw [show commonR J0 M = R from rfl, hR1] at hd
            exact (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hd
          have hchi_eq : chiSingleHcanK Mt (w k) (x'.2 + R * t2, x'.1 /ₘ Polynomial.X + R1 * t1) =
              chiSingleHcanK Mt (w k) (x'.2, x'.1 /ₘ Polynomial.X) :=
            chiSingleHcanK_periodic (R := sqfullPartK Mt) dvd_rfl (x'.2, x'.1 /ₘ Polynomial.X) (R * t2, R1 * t1)
              (dvd_mul_of_dvd_left (dvd_trans hsqf_R1 ⟨Polynomial.X, by rw [hR1]; ring⟩) t2)
              (dvd_mul_of_dvd_left hsqf_R1 t1)
          have hprod_eq : (∏ P ∈ (irredSuppK (sqfreePartK Mt)).filter (fun P => P ∣ R),
              chiMultiPK Mt {w k} P (x'.2 + R * t2, x'.1 /ₘ Polynomial.X + R1 * t1)) =
              ∏ P ∈ (irredSuppK (sqfreePartK Mt)).filter (fun P => P ∣ R),
                chiMultiPK Mt {w k} P (x'.2, x'.1 /ₘ Polynomial.X) := by
            refine Finset.prod_congr rfl (fun P hP => ?_)
            have hPR := (Finset.mem_filter.mp hP).2
            have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
            have hPpr := prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
            have hPR1 : P ∣ R1 := by
              by_cases hPX : P = Polynomial.X
              · subst hPX
                have hX2 : Polynomial.X * Polynomial.X ∣ Polynomial.X * R1 := by
                  rw [← sq, ← hR1]; exact hX2R
                exact (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hX2
              · rw [hR1] at hPR
                rcases hPpr.dvd_or_dvd hPR with h1 | h2
                · exact absurd (monic_prime_dvd_prime_eq hPm Polynomial.monic_X hPpr hXpr h1) hPX
                · exact h2
            rw [chiMultiPK_modByMonic _ _ hPm, chiMultiPK_modByMonic _ _ hPm (x'.2, x'.1 /ₘ Polynomial.X)]
            refine congrArg (chiMultiPK Mt {w k} P) (Prod.ext ?_ ?_)
            · exact modByMonic_eq_of_dvd_sub_F2 hPm (by rw [add_sub_cancel_left]; exact dvd_trans hPR (dvd_mul_right R t2))
            · exact modByMonic_eq_of_dvd_sub_F2 hPm (by rw [add_sub_cancel_left]; exact dvd_trans hPR1 (dvd_mul_right R1 t1))
          simp only [hind_eq, hchi_eq, hprod_eq]
        · intro x' δ1 δ2 δ3
          dsimp only [fQk]
          rw [deltaList_finset_prod]
          exact Finset.prod_eq_one (fun P _ => deltaList_three_quadPhaseLocal P Mt (w k) x' δ1 δ2 δ3)
        · intro x' hx' hXx'
          set x : F2Poly × F2Poly := (x'.2, x'.1 /ₘ Polynomial.X)
          have hx'_eq : (Polynomial.X * x.2, x.1) = x' := by
            apply Prod.ext
            · have h := Polynomial.modByMonic_add_div x'.1 Polynomial.X
              rwa [(Polynomial.modByMonic_eq_zero_iff_dvd Polynomial.monic_X).mpr hXx', zero_add] at h
            · rfl
          have hX_iff : Polynomial.X ∣ frobNormMapK x + w k ↔ Polynomial.X ∣ x'.2 + split0K (w k) := by
            have hsp : frobNormMapK x + w k = (x'.2 + split0K (w k)) ^ 2 + Polynomial.X * (x.2 + split1K (w k)) ^ 2 := by
              unfold frobNormMapK; rw [CharTwo.add_sq, CharTwo.add_sq]
              conv_lhs => rw [frobenius_split_exists_K (w k)]
              dsimp only [x]; ring
            rw [hsp]
            constructor
            · intro hd
              have hsq : Polynomial.X ∣ (x'.2 + split0K (w k)) ^ 2 := by
                have hrew : (x'.2 + split0K (w k)) ^ 2 = ((x'.2 + split0K (w k)) ^ 2 +
                    Polynomial.X * (x.2 + split1K (w k)) ^ 2) - Polynomial.X * (x.2 + split1K (w k)) ^ 2 := by ring
                rw [hrew]; exact dvd_sub hd (dvd_mul_right _ _)
              exact hXpr.dvd_of_dvd_pow hsq
            · intro hd
              exact dvd_add (dvd_trans hd ⟨_, sq _⟩) (dvd_mul_right _ _)
          rw [muK_tdual_type2 hM_eq]
          have hcrt : muK ((frobNormMapK x + w k) ^ 2 + Polynomial.X * Mt ^ 2) =
              ε0 * chiSingleHcanK Mt (w k) x *
                ∏ P ∈ irredSuppK (sqfreePartK Mt), chiMultiPK Mt {w k} P x := by
            refine single_crt_split_of_sign_K hMtm x ε0 (fun W hcop hW => ?_)
            have hx_box : x ∈ subBoxK α0 β0 x0 := by
              rw [mem_subBoxK_iff] at hx' ⊢
              refine ⟨hx'.2, ?_⟩
              have hXmul : Polynomial.X * (x.2 + x0.2) = x'.1 + x0'.1 := by
                have h := congrArg Prod.fst hx'_eq; dsimp only [x0'] at *; rw [← h]; ring
              rw [Polynomial.mem_degreeLT]
              by_cases h0 : x.2 + x0.2 = 0
              · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
              · rw [Polynomial.degree_eq_natDegree h0]
                have hlt := natDegree_lt_of_mem_degreeLTK (hXmul.symm ▸ hx'.1) (mul_ne_zero Polynomial.X_ne_zero h0)
                rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X] at hlt
                exact WithBot.coe_lt_coe.mpr (show (x.2 + x0.2).natDegree < β0 by dsimp only [α] at hlt; omega)
            have hrem_mem : frobNormMapK x + top.1 * Polynomial.X ^ m_in ∈ Polynomial.degreeLT F2 m_in := by
              have hx0 : x + x0 ∈ subBoxK α0 β0 0 := by rw [mem_subBoxK_iff] at hx_box ⊢; simpa using hx_box
              have h1 := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal0 _).mp hx0
              rw [hαβ0, frobNormMapK_add, frobNormMapK_splitPairK] at h1
              exact h1
            have heq_F : frobNormMapK x + w k = Fbase + (frobNormMapK x + top.1 * Polynomial.X ^ m_in) := by
              dsimp only [Fbase]
              have h2 := add_self_polyK (K := F2) (top.1 * Polynomial.X ^ m_in)
              calc frobNormMapK x + w k = (top.1 * Polynomial.X ^ m_in + top.1 * Polynomial.X ^ m_in) + (frobNormMapK x + w k) := by rw [h2, zero_add]
                _ = _ := by ring
            rw [heq_F] at hcop hW ⊢
            exact hε0_eq _ hrem_mem W hcop hW
          rw [hcrt, ← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK Mt)) (fun P => P ∣ R)]
          have htrans : (∏ P ∈ (irredSuppK (sqfreePartK Mt)).filter (fun P => ¬ (P ∣ R)), chiMultiPK Mt {w k} P x) =
              fQk x' * ∏ P ∈ (irredSuppK (sqfreePartK Mt)).filter (fun P => ¬ (P ∣ R)),
                chiMultiPK (M k) {Polynomial.X * w k} P x' := by
            dsimp only [fQk]; rw [mul_comm, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun P hP => ?_)
            have hm1 := Finset.mem_filter.mp hP
            have hPm := monic_of_mem_irredSuppK hm1.1
            have hPpr := prime_of_mem_irredSuppK hm1.1
            have hPX : P ≠ Polynomial.X := fun h => hm1.2 (h ▸ dvd_trans ⟨Polynomial.X, sq _⟩ (X_sq_dvd_commonR J0 M))
            have hmem := mem_irredSuppK_sqfreePartK.mp hm1.1
            have hP1 : P ∣ Mt := (dvd_iff_multK_pos hPm hPpr hMtm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hmem.1)
            have hP2 : ¬ P ^ 2 ∣ Mt := fun hsq => by
              have hm1' := hmem.2
              have hm2 := (pow_dvd_iff_multK_le hPm hPpr hMtm.ne_zero 2).mp hsq; omega
            have ht := chiMultiPK_tdual_eq hPm hPX hP1 hP2 (w := w k) x
            rwa [← hM_eq, hx'_eq] at ht
          have hsupp_eq : (irredSuppK (sqfreePartK Mt)).filter (fun P => ¬ (P ∣ R)) =
              (irredSuppK (sqfreePartK (M k))).filter (fun P => ¬ (P ∣ R)) := by
            ext P; simp only [Finset.mem_filter, mem_irredSuppK_sqfreePartK]
            constructor
            · rintro ⟨⟨hP1, hmult1⟩, hnd⟩
              have hPm := monic_of_mem_irredSuppK hP1; have hPpr := prime_of_mem_irredSuppK hP1
              have hPX : P ≠ Polynomial.X := fun h => hnd (h ▸ dvd_trans ⟨Polynomial.X, sq _⟩ (X_sq_dvd_commonR J0 M))
              have hPM := dvd_trans ((dvd_iff_multK_pos hPm hPpr hMtm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP1))
                (hM_eq ▸ dvd_mul_left Mt _)
              have hcopX : IsCoprime (P ^ multK (M k) P) Polynomial.X :=
                (hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
                  hPX (monic_prime_dvd_prime_eq hPm Polynomial.monic_X hPpr hXpr hd))).pow_left
              have hle1 : multK Mt P ≤ multK (M k) P := by
                rw [← pow_dvd_iff_multK_le hPm hPpr (hg.hM_mon k).ne_zero]
                exact dvd_trans ((pow_dvd_iff_multK_le hPm hPpr hMtm.ne_zero _).mpr le_rfl) (hM_eq ▸ dvd_mul_left Mt _)
              have hle2 : multK (M k) P ≤ multK Mt P := by
                rw [← pow_dvd_iff_multK_le hPm hPpr hMtm.ne_zero]
                exact hcopX.dvd_of_dvd_mul_left (hM_eq ▸ (pow_dvd_iff_multK_le hPm hPpr (hg.hM_mon k).ne_zero _).mpr le_rfl)
              exact ⟨⟨(mem_irredSuppK_iff (hg.hM_mon k).ne_zero).mpr ⟨hPm, hPpr.irreducible, hPM⟩, by omega⟩, hnd⟩
            · rintro ⟨⟨hP1, hmult1⟩, hnd⟩
              have hPm := monic_of_mem_irredSuppK hP1; have hPpr := prime_of_mem_irredSuppK hP1
              have hPX : P ≠ Polynomial.X := fun h => hnd (h ▸ dvd_trans ⟨Polynomial.X, sq _⟩ (X_sq_dvd_commonR J0 M))
              have hcopX : IsCoprime P Polynomial.X := hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
                hPX (monic_prime_dvd_prime_eq hPm Polynomial.monic_X hPpr hXpr hd))
              have hPMt : P ∣ Mt := hcopX.dvd_of_dvd_mul_left
                (hM_eq ▸ (dvd_iff_multK_pos hPm hPpr (hg.hM_mon k).ne_zero).mpr (multK_pos_of_mem_irredSuppK hP1))
              have hle1 : multK Mt P ≤ multK (M k) P := by
                rw [← pow_dvd_iff_multK_le hPm hPpr (hg.hM_mon k).ne_zero]
                exact dvd_trans ((pow_dvd_iff_multK_le hPm hPpr hMtm.ne_zero _).mpr le_rfl) (hM_eq ▸ dvd_mul_left Mt _)
              have hpos : 1 ≤ multK Mt P := (dvd_iff_multK_pos hPm hPpr hMtm.ne_zero).mp hPMt
              exact ⟨⟨(mem_irredSuppK_iff hMtm.ne_zero).mpr ⟨hPm, hPpr.irreducible, hPMt⟩, by omega⟩, hnd⟩
          rw [htrans, hsupp_eq]
          dsimp only [fRk, indNoX]; simp only [hX_iff]; ring
      · -- Type-1: ¬ (X ∣ M k)
        set Fbase := Polynomial.X * (top.1 * Polynomial.X ^ m_in + w k)
        have hFb_deg : Fbase.natDegree ≤ m + 1 := by
          have h1 : (top.1 * Polynomial.X ^ m_in + w k).natDegree ≤ m := by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hg.hw_deg k))
            by_cases ht0 : top.1 = 0
            · rw [ht0, zero_mul, Polynomial.natDegree_zero]; omega
            · rw [Polynomial.natDegree_mul ht0 (pow_ne_zero m_in Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
              have hlt := natDegree_lt_of_mem_degreeLTK top.2 ht0; omega
          exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
        have hMd1 : 1 ≤ (M k).natDegree := by have := hg.hM_lo k; have := hg.hJ0; omega
        have hmbox_le : m_box ≤ (M k).natDegree := by have := hg.hM_lo k; omega
        have hdeg_sum : Fbase.natDegree + m_box ≤ 2 * (M k).natDegree := by
          have := hg.hM_lo k; have := hg.hJ0; have := hg.hK1; omega
        obtain ⟨ε0, hε0, hε0_eq⟩ := muK_frob_coset_sign_F2 (hg.hM_mon k) hMd1 hmbox_le hdeg_sum
        let fRk : (F2Poly × F2Poly) → ℤ := fun x' =>
          chiSingleHcanK (M k) (Polynomial.X * w k) x' *
            ∏ P ∈ (irredSuppK (sqfreePartK (M k))).filter (fun P => P ∣ R),
              chiMultiPK (M k) {Polynomial.X * w k} P x'
        refine ⟨-ε0, fRk, fun _ => 1, by rw [abs_neg]; exact hε0, ?_, ?_,
          fun x' δ1 δ2 δ3 => by simp [deltaList_cons, deltaList_nil, deltaOne], ?_⟩
        · intro x'; dsimp only [fRk]; rw [abs_mul]
          have h1 := abs_chiSingleHcanK_le_one (M k) (Polynomial.X * w k) x'
          have h2 := abs_finset_prod_le_one_int ((irredSuppK (sqfreePartK (M k))).filter (fun P => P ∣ R))
            (fun P => chiMultiPK (M k) {Polynomial.X * w k} P x') (fun P _ => abs_chiMultiPK_le_one _ _ _ _)
          nlinarith [abs_nonneg (chiSingleHcanK (M k) (Polynomial.X * w k) x'),
            abs_nonneg (∏ P ∈ (irredSuppK (sqfreePartK (M k))).filter (fun P => P ∣ R),
              chiMultiPK (M k) {Polynomial.X * w k} P x')]
        · intro x' t1 t2; dsimp only [fRk]
          refine congrArg₂ (· * ·)
            (chiSingleHcanK_periodic (sqfullPartK_dvd_commonR J0 M k) x' (R * t1, R * t2)
              (dvd_mul_right R t1) (dvd_mul_right R t2))
            (Finset.prod_congr rfl (fun P hP => by
              have hPR := (Finset.mem_filter.mp hP).2
              have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
              rw [chiMultiPK_modByMonic _ _ hPm, chiMultiPK_modByMonic _ _ hPm x']
              exact congrArg (chiMultiPK (M k) {Polynomial.X * w k} P) (Prod.ext
                (modByMonic_eq_of_dvd_sub_F2 hPm (by rw [add_sub_cancel_left]; exact dvd_trans hPR (dvd_mul_right R t1)))
                (modByMonic_eq_of_dvd_sub_F2 hPm (by rw [add_sub_cancel_left]; exact dvd_trans hPR (dvd_mul_right R t2))))))
        · intro x' hx' hXx'
          have hXfrob : Polynomial.X * frobNormMapK (x'.2, x'.1 /ₘ Polynomial.X) = frobNormMapK x' := by
            have hXdiv : Polynomial.X * (x'.1 /ₘ Polynomial.X) = x'.1 := by
              have h := Polynomial.modByMonic_add_div x'.1 Polynomial.X
              rwa [(Polynomial.modByMonic_eq_zero_iff_dvd Polynomial.monic_X).mpr hXx', zero_add] at h
            unfold frobNormMapK
            calc Polynomial.X * (x'.2 ^ 2 + Polynomial.X * (x'.1 /ₘ Polynomial.X) ^ 2)
                = (Polynomial.X * (x'.1 /ₘ Polynomial.X)) ^ 2 + Polynomial.X * x'.2 ^ 2 := by ring
              _ = x'.1 ^ 2 + Polynomial.X * x'.2 ^ 2 := by rw [hXdiv]
          rw [muK_tdual_type1 hXM, mul_add, hXfrob]
          have hcrt : muK ((frobNormMapK x' + Polynomial.X * w k) ^ 2 + Polynomial.X * (M k) ^ 2) =
              ε0 * chiSingleHcanK (M k) (Polynomial.X * w k) x' *
                ∏ P ∈ irredSuppK (sqfreePartK (M k)), chiMultiPK (M k) {Polynomial.X * w k} P x' := by
            refine single_crt_split_of_sign_K (hg.hM_mon k) x' ε0 (fun W hcop hW => ?_)
            have hrem_mem : frobNormMapK x' + Polynomial.X * (top.1 * Polynomial.X ^ m_in) ∈ Polynomial.degreeLT F2 m_box := by
              have hx0'_frob : frobNormMapK x0' = Polynomial.X * (top.1 * Polynomial.X ^ m_in) := by
                dsimp only [x0', x0]
                have h := frobNormMapK_splitPairK (top.1 * Polynomial.X ^ m_in)
                unfold frobNormMapK at h ⊢
                calc (Polynomial.X * (splitPairK (top.1 * Polynomial.X ^ m_in)).2) ^ 2 +
                      Polynomial.X * (splitPairK (top.1 * Polynomial.X ^ m_in)).1 ^ 2
                    = Polynomial.X * ((splitPairK (top.1 * Polynomial.X ^ m_in)).1 ^ 2 +
                        Polynomial.X * (splitPairK (top.1 * Polynomial.X ^ m_in)).2 ^ 2) := by ring
                  _ = Polynomial.X * (top.1 * Polynomial.X ^ m_in) := by rw [h]
              have hx0 : x' + x0' ∈ subBoxK α β 0 := by rw [mem_subBoxK_iff] at hx' ⊢; simpa using hx'
              have h1 := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mp hx0
              rw [hαβ, frobNormMapK_add, hx0'_frob] at h1
              exact h1
            have heq_F : frobNormMapK x' + Polynomial.X * w k =
                Fbase + (frobNormMapK x' + Polynomial.X * (top.1 * Polynomial.X ^ m_in)) := by
              dsimp only [Fbase]; rw [mul_add]
              have h2 := add_self_polyK (K := F2) (Polynomial.X * (top.1 * Polynomial.X ^ m_in))
              calc frobNormMapK x' + Polynomial.X * w k
                  = (Polynomial.X * (top.1 * Polynomial.X ^ m_in) + Polynomial.X * (top.1 * Polynomial.X ^ m_in)) +
                      (frobNormMapK x' + Polynomial.X * w k) := by rw [h2, zero_add]
                _ = _ := by ring
            rw [heq_F] at hcop hW ⊢
            exact hε0_eq _ hrem_mem W hcop hW
          rw [hcrt, ← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (M k))) (fun P => P ∣ R)]
          dsimp only [fRk]; ring
    let εof : Fin K → ℤ := fun k => Classical.choose (hfac_of k)
    let fRof : Fin K → (F2Poly × F2Poly) → ℤ := fun k => Classical.choose (Classical.choose_spec (hfac_of k))
    let fQof : Fin K → (F2Poly × F2Poly) → ℤ := fun k =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hfac_of k)))
    have hspec : ∀ k : Fin K,
        |εof k| = 1 ∧ (∀ x', |fRof k x'| ≤ 1) ∧
        (∀ x' t1 t2, fRof k (x'.1 + R * t1, x'.2 + R * t2) = fRof k x') ∧
        (∀ x' δ1 δ2 δ3, deltaList [δ1, δ2, δ3] (fQof k) x' = 1) ∧
        (∀ x' ∈ subBoxK α β x0', Polynomial.X ∣ x'.1 →
          muK ((M k) ^ 2 + Polynomial.X * (frobNormMapK (x'.2, x'.1 /ₘ Polynomial.X) + w k) ^ 2) =
            εof k * fRof k x' * fQof k x' *
              ∏ P ∈ (irredSuppK (sqfreePartK (M k))).filter (fun P => ¬ (P ∣ R)),
                chiMultiPK (M k) {Polynomial.X * w k} P x') :=
      fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfac_of k)))
    let εtot : ℤ := ∏ k : Fin K, εof k
    have hεtot : |εtot| = 1 := by
      dsimp only [εtot]; rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun k _ => (hspec k).1)
    let fR : (F2Poly × F2Poly) → ℤ := fun x' =>
      (if Polynomial.X ∣ x'.1 then (1 : ℤ) else 0) * ∏ k : Fin K, fRof k x'
    let fQuad : (F2Poly × F2Poly) → ℤ := fun x' => ∏ k : Fin K, fQof k x'
    have hfR_abs : ∀ x', |fR x'| ≤ 1 := fun x' => by
      dsimp only [fR]; rw [abs_mul]
      have h1 : |(if Polynomial.X ∣ x'.1 then (1 : ℤ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have h2 := abs_finset_prod_le_one_int Finset.univ (fun k => fRof k x') (fun k _ => (hspec k).2.1 x')
      nlinarith [abs_nonneg (if Polynomial.X ∣ x'.1 then (1 : ℤ) else 0), abs_nonneg (∏ k : Fin K, fRof k x')]
    have hfR_inv : ∀ x' t1 t2, fR (x'.1 + R * t1, x'.2 + R * t2) = fR x' := fun x' t1 t2 => by
      have hXR : Polynomial.X ∣ R := dvd_trans ⟨Polynomial.X, sq _⟩ (X_sq_dvd_commonR J0 M)
      have hind : (Polynomial.X ∣ x'.1 + R * t1) ↔ Polynomial.X ∣ x'.1 :=
        ⟨fun h => by
          have hsub : x'.1 = (x'.1 + R * t1) - R * t1 := by ring
          rw [hsub]; exact dvd_sub h (dvd_mul_of_dvd_left hXR t1),
         fun h => dvd_add h (dvd_mul_of_dvd_left hXR t1)⟩
      dsimp only [fR]
      rw [Finset.prod_congr rfl (fun k _ => (hspec k).2.2.1 x' t1 t2)]
      simp only [hind]
    have hfQ3 : ∀ x' δ1 δ2 δ3, deltaList [δ1, δ2, δ3] fQuad x' = 1 := fun x' δ1 δ2 δ3 => by
      dsimp only [fQuad]; rw [deltaList_finset_prod]
      exact Finset.prod_eq_one (fun k _ => (hspec k).2.2.2.1 x' δ1 δ2 δ3)
    let data : FibreSplitDataK F2 :=
      { α := α
        β := β
        hbal := hbal
        x₀ := x0'
        L := K
        t := Bs.length
        j₀ := J0
        R := R
        B := fun r => Bs[r.1]
        Qstar := Qstar
        fR := fR
        compM := compM
        compU := compU
        hRm := commonR_monic J0 M
        hRdegA := by have := commonR_deg_le hg; dsimp only [R]; rw [hα_eq]; omega
        hRdegB := by have := commonR_deg_le hg; dsimp only [R]; rw [hβ_eq]; omega
        hfR_abs := hfR_abs
        hfR_inv := hfR_inv
        hBm := fun r => hBs_mon Bs[r.1] (List.getElem_mem r.2)
        hBdeg := fun r => by rw [hαβ]; exact (hBs_props Bs[r.1] (List.getElem_mem r.2)).2.1
        hQmon := hQmon
        hQsqf := hQsqf
        hQdegA := by rw [hα_eq]; exact hQdegA
        hQdegB := by rw [hβ_eq]; exact hQdegB
        hQdeg_lt := by rw [hαβ]; exact hQdeg_lt
        hQdeg1 := hQdeg1
        hcopRQ := hcopRQ
        hcopBQ := fun r => (hBs_props Bs[r.1] (List.getElem_mem r.2)).2.2.1
        hQ_good := hQ_good
        hB_U := hB_U }
    have hsum_eq : (∑ x ∈ subBoxK α0 β0 x0, ∏ k : Fin K, muK ((M k) ^ 2 + Polynomial.X * (frobNormMapK x + w k) ^ 2)) =
        εtot * subBoxSumQuadK data fQuad := by
      rw [hrew_tdual]; unfold subBoxSumQuadK; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x' hx' => ?_)
      by_cases hXx' : Polynomial.X ∣ x'.1
      · rw [ite_eq_left hXx', one_mul, Finset.prod_congr rfl (fun k _ => (hspec k).2.2.2.2 x' hx' hXx')]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have hgrp := group_nonR_chiMultiPK hg true hQmon hBs_mon hBs_pw hBsQ hsupp x'
        dsimp only [data, fR, fQuad, εtot, R, kOf, compM, compU] at hgrp ⊢
        simp only [↓reduceIte] at hgrp
        rw [ite_eq_left hXx', one_mul, hgrp]; ring
      · rw [ite_eq_right hXx', zero_mul]
        dsimp only [data, fR]; rw [ite_eq_right hXx']; simp
    have hvdc := prop_multifibre_vdc_quad_F2 data hBs_pos fQuad hfQ3
    have herr := vdc_error_terms_bound hg data rfl rfl hBs_le (by dsimp only [data, FibreSplitDataK.mBox]; omega)
      (by dsimp only [data, FibreSplitDataK.mBox]; have := hg.hm; omega) (commonR_deg_le hg) hB_gt hB_cards
      (by dsimp only [data, FibreSplitDataK.mBox, FibreSplitDataK.omegaStar]; rw [hαβ]; exact hQcase)
    have hbox_le1 : |(subBoxSumQuadK data fQuad : ℝ)| / (2 : ℝ) ^ m_box ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : |(subBoxSumQuadK data fQuad : ℝ)| ≤ ∑ _x ∈ subBoxK α β x0', (1 : ℝ) := by
        unfold subBoxSumQuadK; push_cast
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x' _ => ?_))
        have hfQ_le1 : |fQuad x'| ≤ 1 := by
          dsimp only [fQuad]
          refine abs_finset_prod_le_one_int Finset.univ (fun k => fQof k x') (fun k _ => ?_)
          -- Note: every fQof k is either 1 or prod of quadPhaseLocal (each |.| = 1)
          have h1' : |fQof k x'| ≤ 1 := by
            -- Actually |deltaList [0,0,0] fQof k x'| = 1 => |fQof k x' ^ 8| = 1 => |fQof k x'| = 1!
            have h0 := (hspec k).2.2.2.1 x' 0 0 0
            simp only [deltaList_cons, deltaList_nil, deltaOne, add_zero] at h0
            have habs : |(fQof k x') ^ 8| = 1 := by
              have heq : fQof k x' * fQof k x' * (fQof k x' * fQof k x') *
                  (fQof k x' * fQof k x' * (fQof k x' * fQof k x')) = (fQof k x') ^ 8 := by ring
              rw [← heq, h0]; norm_num
            rw [abs_pow] at habs
            by_contra hgt; push Not at hgt
            have h2 : (2 : ℤ) ≤ |fQof k x'| := by omega
            have h28 : (2 : ℤ) ^ 8 ≤ |fQof k x'| ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
            omega
          exact h1'
        have hterm : |data.fR x' * fQuad x' * (∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x') *
            chiProdK data.compM data.compU data.Qstar x'| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_mul]
          have h1 := data.hfR_abs x'
          have h2 : |∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x'| ≤ 1 :=
            abs_finset_prod_le_one_int Finset.univ _ (fun r _ =>
              abs_finset_prod_le_one_int _ _ (fun P _ => abs_chiMultiPK_le_one _ _ _ _))
          have h3 : |chiProdK data.compM data.compU data.Qstar x'| ≤ 1 :=
            abs_finset_prod_le_one_int _ _ (fun P _ => abs_chiMultiPK_le_one _ _ _ _)
          have h1q : |data.fR x'| * |fQuad x'| ≤ 1 := by nlinarith [abs_nonneg (data.fR x'), abs_nonneg (fQuad x')]
          have h12 : |data.fR x'| * |fQuad x'| * |∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x'| ≤ 1 := by
            nlinarith [mul_nonneg (abs_nonneg (data.fR x')) (abs_nonneg (fQuad x')),
              abs_nonneg (∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x')]
          nlinarith [abs_nonneg (chiProdK data.compM data.compU data.Qstar x')]
        exact_mod_cast hterm
      refine h1.trans_eq ?_
      rw [Finset.sum_const, card_subBoxK, nsmul_eq_mul, mul_one, hαβ]
      have hq : qK F2 = 2 := by unfold qK; norm_num
      rw [hq]; norm_cast
    have hk_le : 2 ^ data.kSteps ≤ 2 ^ (60 * K + 4) :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [data, FibreSplitDataK.kSteps]; omega)
    have hpow_le : (|(subBoxSumQuadK data fQuad : ℝ)| / (2 : ℝ) ^ m_box) ^ (2 ^ (60 * K + 4)) ≤ Target := by
      have hm_eq : data.mBox = m_box := hαβ
      rw [hm_eq] at hvdc
      exact (pow_le_pow_of_le_one (by positivity) hbox_le1 hk_le).trans (hvdc.trans herr)
    have hle_Bnd : |(subBoxSumQuadK data fQuad : ℝ)| / (2 : ℝ) ^ m_box ≤ Bnd := by
      rw [← hBnd_pow] at hpow_le
      exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ (60 * K + 4) ≠ 0) (by positivity) hpow_le
    rw [← Int.cast_sum, hsum_eq, Int.cast_mul, abs_mul, show |(εtot : ℝ)| = 1 by exact_mod_cast hεtot, one_mul]
    have h2m : (2 : ℝ) ^ m_box = 2 * (2 : ℝ) ^ m_in := by rw [← hmin_add, pow_succ']
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m_box)).mp hle_Bnd
    rw [h2m] at hmul; linarith
  have havg_le_Bnd : |((∑ u : Polynomial.degreeLT F2 m,
        ∏ k : Fin K, muK ((M k) ^ 2 + Polynomial.X * (u.1 + w k) ^ 2) : ℤ) : ℝ)| / (2 : ℝ) ^ (m + 1) ≤ Bnd := by
    rw [pow_succ, ← div_div]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  calc _ ≤ Bnd ^ (2 ^ (60 * K + 4)) := pow_le_pow_left₀ (by positivity) havg_le_Bnd _
    _ = Target := hBnd_pow

end FibreAvgBounds

end F2tQ4b1
