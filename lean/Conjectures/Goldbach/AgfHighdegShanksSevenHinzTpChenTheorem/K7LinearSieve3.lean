import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Mertens
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7LinearSieve1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7LinearSieve2

/-
Adapted from Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LinearSieve3
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/
open NumberField CMGold

namespace Shanks7

noncomputable section

open scoped BigOperators
open Finset Filter Topology
open Classical

/-- Core induction step for `A⁺`: gives stronger `0.96` error coefficient whenever `s' ≥ 3` and `p^3 < D`. -/
private lemma linear_sieve_core_plus (L_M CM C u D z' : ℝ) (ω : (𝓞 K7) → ℝ)
    (n : ℕ) (L' : List (𝓞 K7))
    (hLM : 1 ≤ L_M) (hC1 : 1 ≤ C) (hC_step : 10 ^ 8 * L_M * Real.exp 3 + 1 ≤ C)
    (hu_ge100 : 100 ≤ u) (hu_sq : u ^ 2 = Real.log D) (hCM_nn : 0 ≤ CM)
    (hε₁_le : L_M / u ≤ 1 / 20000)
    (hu_exp : 2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u)
    (hinv_u_le : 1 / u ≤ (Real.log D) ^ (-(1 / 10 : ℝ)))
    (hlen' : L'.length ≤ n + 1) (hz₁' : Real.exp u < z') (hz'D : z' ≤ D)
    (hs'3 : 3 ≤ Real.log D / Real.log z')
    (hLg : ∀ p ∈ L', 2 ≤ CMGold.nrm p) (hω : ∀ p ∈ L', 0 ≤ ω p ∧ ω p < 1)
    (hsort' : L'.Pairwise (fun a b => CMGold.nrm b ≤ CMGold.nrm a))
    (hL'z : ∀ p ∈ L', (CMGold.nrm p : ℝ) ≤ z') (hL'3 : ∀ p ∈ L', (CMGold.nrm p : ℝ) ^ 3 < D)
    (hMert' : ∀ L'' : List (𝓞 K7), L''.Sublist L' → ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L''.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁))
    (htot' : ∀ L'' : List (𝓞 K7), L''.Sublist L' → ∀ z₁ : ℝ, 2 ≤ z₁ → (∀ p ∈ L'', (CMGold.nrm p : ℝ) ≤ z₁) →
      (L''.map (fun p => (1 - ω p)⁻¹)).prod ≤ CM * Real.log z₁)
    (ih : ∀ L_k : List (𝓞 K7), L_k.length ≤ n →
      (∀ p ∈ L_k, 2 ≤ CMGold.nrm p) → (∀ p ∈ L_k, 0 ≤ ω p ∧ ω p < 1) →
      L_k.Pairwise (fun a b => CMGold.nrm b ≤ CMGold.nrm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L_k.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁)) →
      ∀ (D₁ z₁ : ℝ), 2 ≤ z₁ → z₁ ≤ D₁ → (∀ p ∈ L_k, (CMGold.nrm p : ℝ) ≤ z₁) →
        sieveAPlus ω D₁ L_k ≤ sieveV ω L_k * (sievePhi (Real.log D₁ / Real.log z₁) +
          C * (Real.log D₁) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D₁ / Real.log z₁)) ∧
        sieveAMinus ω D₁ L_k ≤ sieveV ω L_k * (sievePsi (Real.log D₁ / Real.log z₁) +
          C * (Real.log D₁) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D₁ / Real.log z₁))) :
    sieveAPlus ω D L' ≤ sieveV ω L' * (sievePhi (Real.log D / Real.log z') +
      (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z')) := by
  have hu_pos : 0 < u := by linarith only [hu_ge100]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set z₁ : ℝ := Real.exp u
  have hlogz₁ : Real.log z₁ = u := Real.log_exp u
  have hz₁_ge2 : 2 ≤ z₁ := by
    have := Real.add_one_le_exp u; dsimp only [z₁]; linarith only [this, hu_ge100]
  have hz'2 : 2 ≤ z' := le_trans hz₁_ge2 hz₁'.le
  have hD_pos : 0 < D := by linarith only [hz'2, hz'D]
  have hlogD : 0 < Real.log D := by rw [← hu_sq]; positivity
  have _hlogz' : 0 < Real.log z' := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz'2)
  set s' : ℝ := Real.log D / Real.log z'
  have hH'_eq : sieveHPlus s' = Real.exp (-s') := by
    unfold sieveHPlus
    by_cases h : s' ≤ 3
    · rw [ite_eq_left h, le_antisymm h hs'3]; norm_num
    · rw [ite_eq_right h]
  set L_hi := L'.filter (fun p => decide (z₁ ≤ (CMGold.nrm p : ℝ)))
  set L_tail := L'.filter (fun p => decide ((CMGold.nrm p : ℝ) < z₁))
  have hsplit : L' = L_hi ++ L_tail := list_eq_filter_append_of_pairwise L' z₁ hsort'
  have hV'_pos : 0 < sieveV ω L' := sieveV_pos ω L' fun p hp => (hω p hp).2
  have hhi_sub : L_hi.Sublist L' := List.filter_sublist
  have _htail_bd := (linear_sieve_tail_helper L_M CM C u D z' ω L' hLM hC1 hu_ge100 hu_sq hCM_nn
    hε₁_le hu_exp hinv_u_le hz₁' hz'D hLg hω hsort' hL'z hMert' htot').1
  rw [hsplit, sieveAPlus_append_of_lt ω D L_hi L_tail (fun p hp => hL'3 p (List.mem_filter.1 hp).1)]
  have hper_k : ∀ k ∈ Finset.range L_hi.length,
      ω (L_hi.getD k 1) * sieveAMinus ω (D / (CMGold.nrm (L_hi.getD k 1) : ℝ)) (L_hi.drop (k + 1) ++ L_tail) ≤
      ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
        sievePsi (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1) +
      (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ)) *
        (ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sieveHMinus (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    set pk := L_hi.getD k 1
    have hpk_hi : pk ∈ L_hi := by dsimp only [pk]; rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
    have hpk_L' : pk ∈ L' := (List.mem_filter.1 hpk_hi).1
    have hpk_ge : z₁ ≤ (CMGold.nrm pk : ℝ) := of_decide_eq_true (List.mem_filter.1 hpk_hi).2
    have hpk_le : (CMGold.nrm pk : ℝ) ≤ z' := hL'z pk hpk_L'
    have hpk_pos : (0 : ℝ) < (CMGold.nrm pk : ℝ) := by linarith only [hz₁_ge2, hpk_ge]
    have hlog_pk : 0 < Real.log (CMGold.nrm pk : ℝ) := lt_of_lt_of_le (by rw [hlogz₁]; exact hu_pos)
      (Real.log_le_log (by linarith only [hz₁_ge2]) hpk_ge)
    set L_k := L_hi.drop (k + 1) ++ L_tail
    have hLk_sub : L_k.Sublist L' := by
      rw [hsplit]; exact (List.drop_sublist (k + 1) L_hi).append (List.Sublist.refl L_tail)
    have hLk_len : L_k.length ≤ n := by
      have h1 : L'.length = L_hi.length + L_tail.length := by rw [hsplit, List.length_append]
      have h2 : L_k.length = (L_hi.length - (k + 1)) + L_tail.length := by simp [L_k]
      omega
    have hpk_D : (CMGold.nrm pk : ℝ) ≤ D / (CMGold.nrm pk : ℝ) := by
      rw [le_div_iff₀ hpk_pos]
      have h3 := hL'3 pk hpk_L'
      have h2 : (2 : ℝ) ≤ (CMGold.nrm pk : ℝ) := le_trans hz₁_ge2 hpk_ge
      have hcube : (CMGold.nrm pk : ℝ) ^ 3 = (CMGold.nrm pk : ℝ) * (CMGold.nrm pk : ℝ) ^ 2 := by ring
      nlinarith only [h3, h2, hcube, sq_nonneg (CMGold.nrm pk : ℝ)]
    have hLk_le : ∀ q ∈ L_k, (CMGold.nrm q : ℝ) ≤ (CMGold.nrm pk : ℝ) := by
      intro q hq
      rcases List.mem_append.1 hq with hq_hi | hq_tail
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_hi
        have hj_hi : k + 1 + j < L_hi.length := by simp only [List.length_drop] at hj; omega
        have hget : (L_hi.drop (k + 1))[j]'hj = L_hi[k + 1 + j]'hj_hi := List.getElem_drop
        rw [hget]
        have hpw := (List.pairwise_iff_getElem.1 (hsort'.filter _)) k (k + 1 + j) hk' hj_hi (by omega)
        change (CMGold.nrm (L_hi[k + 1 + j]'hj_hi) : ℝ) ≤ (CMGold.nrm (L_hi.getD k 1) : ℝ)
        rw [List.getD_eq_getElem _ _ hk']; exact_mod_cast hpw
      · have hlt : (CMGold.nrm q : ℝ) < z₁ := of_decide_eq_true (List.mem_filter.1 hq_tail).2
        linarith only [hlt, hpk_ge]
    have hih_k := (ih L_k hLk_len (fun q hq => hLg q (hLk_sub.subset hq))
      (fun q hq => hω q (hLk_sub.subset hq)) (hsort'.sublist hLk_sub)
      (hMert' L_k hLk_sub) (D / (CMGold.nrm pk : ℝ)) (CMGold.nrm pk : ℝ)
      (le_trans hz₁_ge2 hpk_ge) hpk_D hLk_le).2
    set tk : ℝ := Real.log D / Real.log (CMGold.nrm pk : ℝ)
    have htk_ge : 3 ≤ tk := le_trans hs'3 (div_le_div_of_nonneg_left hlogD.le hlog_pk
      (Real.log_le_log (by linarith only [hz₁_ge2, hpk_ge]) hpk_le))
    have hsk_eq : Real.log (D / (CMGold.nrm pk : ℝ)) / Real.log (CMGold.nrm pk : ℝ) = tk - 1 := by
      rw [Real.log_div hD_pos.ne' hpk_pos.ne', sub_div, div_self hlog_pk.ne']
    have hlogDk_eq : Real.log (D / (CMGold.nrm pk : ℝ)) = Real.log D * ((tk - 1) / tk) := by
      rw [Real.log_div hD_pos.ne' hpk_pos.ne']
      dsimp only [tk]; field_simp [hlogD.ne', hlog_pk.ne']
    have hrpow_k : (Real.log (D / (CMGold.nrm pk : ℝ))) ^ (-(1 / 10 : ℝ)) ≤
        (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ) := by
      rw [hlogDk_eq, Real.mul_rpow hlogD.le (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])),
        Real.rpow_neg (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])),
        ← Real.inv_rpow (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])), inv_div]
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])) ?_ (by norm_num))
        (Real.rpow_nonneg hlogD.le _)
      rw [div_le_iff₀ (by linarith only [htk_ge])]; linarith only [htk_ge]
    rw [hsk_eq] at hih_k
    have hV_k_nn : 0 ≤ sieveV ω L_k := (sieveV_pos ω L_k fun q hq => (hω q (hLk_sub.subset hq)).2).le
    have hωpk_nn : 0 ≤ ω pk := (hω pk hpk_L').1
    have hstep1 := mul_le_mul_of_nonneg_left hih_k hωpk_nn
    have hstep2 : ω pk * (sieveV ω L_k * (sievePsi (tk - 1) + C * (Real.log (D / (CMGold.nrm pk : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHMinus (tk - 1))) ≤
        ω pk * sieveV ω L_k * sievePsi (tk - 1) +
        (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ)) * (ω pk * sieveV ω L_k * sieveHMinus (tk - 1)) := by
      have hm1 : C * (Real.log (D / (CMGold.nrm pk : ℝ))) ^ (-(1 / 10 : ℝ)) ≤
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrpow_k (by linarith only [hC1] : 0 ≤ C)
        linarith only [this]
      have hm2 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (mul_nonneg hωpk_nn hV_k_nn) (sieveHMinus_pos (tk - 1)).le)
      rw [show ω pk * (sieveV ω L_k * (sievePsi (tk - 1) + C * (Real.log (D / (CMGold.nrm pk : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHMinus (tk - 1))) =
          ω pk * sieveV ω L_k * sievePsi (tk - 1) +
          (C * (Real.log (D / (CMGold.nrm pk : ℝ))) ^ (-(1 / 10 : ℝ))) * (ω pk * sieveV ω L_k * sieveHMinus (tk - 1)) by ring]
      linarith only [hm2]
    exact hstep1.trans hstep2
  have hsum_le : ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveAMinus ω (D / (CMGold.nrm (L_hi.getD k 1) : ℝ)) (L_hi.drop (k + 1) ++ L_tail) ≤
      (∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sievePsi (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1)) +
      (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ)) *
        ∑ k ∈ Finset.range L_hi.length,
          ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
            sieveHMinus (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hper_k
  have hMert_hi : ∀ w₁ : ℝ, z₁ ≤ w₁ → w₁ ≤ z' →
      ((L_hi.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z'))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z' / Real.log w₁) * (1 + L_M / Real.log w₁) :=
    fun w₁ hw₁ hz₁w => hMert' L_hi hhi_sub w₁ z' (le_trans hz₁_ge2 hw₁) hz₁w
  have hst1 := sieve_stieltjes_step ω L_hi L_tail L_M D z₁ z' (by linarith only [hLM]) hz₁_ge2 hz₁'.le hz'D
    (fun p hp => (hω p (hsplit ▸ hp)).1) (fun p hp => (hω p (hsplit ▸ hp)).2)
    (hsort'.filter _) (fun p hp => ⟨of_decide_eq_true (List.mem_filter.1 hp).2, hL'z p (List.mem_filter.1 hp).1⟩)
    hMert_hi (fun t => sievePsi (t - 1))
    (fun t ht => sievePsi_nonneg (by linarith only [ht, hs'3]))
    (fun x hx y hy hxy => sievePsi_antitone
      (Set.mem_Ici.2 (by linarith only [show s' ≤ x from hx, hs'3]))
      (Set.mem_Ici.2 (by linarith only [show s' ≤ y from hy, hs'3])) (by linarith only [hxy]))
    (continuousOn_const.sub (sievef_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => show 1 ≤ t - 1 by linarith only [show s' ≤ t from ht, hs'3]))
    (sievePhi s') (fun M hM => by
      have := integral_sievePsi_le (by linarith only [hs'3]) hM
      rw [one_div, inv_mul_le_iff₀ (by linarith only [hs'3])]; linarith only [this])
  have hst2 := sieve_stieltjes_step ω L_hi L_tail L_M D z₁ z' (by linarith only [hLM]) hz₁_ge2 hz₁'.le hz'D
    (fun p hp => (hω p (hsplit ▸ hp)).1) (fun p hp => (hω p (hsplit ▸ hp)).2)
    (hsort'.filter _) (fun p hp => ⟨of_decide_eq_true (List.mem_filter.1 hp).2, hL'z p (List.mem_filter.1 hp).1⟩)
    hMert_hi (fun t => sieveHMinus (t - 1))
    (fun _ _ => (sieveHMinus_pos _).le)
    (fun x hx y hy hxy => sieveHMinus_antitone
      (Set.mem_Ici.2 (by linarith only [show s' ≤ x from hx, hs'3]))
      (Set.mem_Ici.2 (by linarith only [show s' ≤ y from hy, hs'3])) (by linarith only [hxy]))
    (sieveHMinus_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => show 1 ≤ t - 1 by linarith only [show s' ≤ t from ht, hs'3])
    ((Real.exp 1 / 3) * sieveHPlus s') (fun M hM => integral_sieveHMinus_le hs'3 hM)
  rw [← hsplit, hlogz₁] at hst1 hst2
  have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have herr_psi : (L_M / u) * (sievePhi s' + sievePsi (s' - 1)) ≤
      (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-s') := by
    have h1 := (sievePhi_sievePsi_le_exp (by linarith only [hs'3] : 1 ≤ s')).1
    have h2 := (sievePhi_sievePsi_le_exp (by linarith only [hs'3] : 1 ≤ s' - 1)).2
    have hexp1 : Real.exp (-(s' - 1)) = Real.exp 1 * Real.exp (-s') := by rw [← Real.exp_add]; ring_nf
    have hsum_ps : sievePhi s' + sievePsi (s' - 1) ≤ 20000 * Real.exp (-s') := by
      rw [hexp1] at h2; nlinarith only [h1, h2, he_lt, Real.exp_pos (-s')]
    have hLM_C : 20000 * L_M ≤ (1 / 1000 : ℝ) * C := by
      have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
      nlinarith only [hC_step, he3, hLM]
    calc (L_M / u) * (sievePhi s' + sievePsi (s' - 1))
        ≤ (L_M / u) * (20000 * Real.exp (-s')) := mul_le_mul_of_nonneg_left hsum_ps (by positivity)
      _ = (20000 * L_M) * (1 / u) * Real.exp (-s') := by ring
      _ ≤ ((1 / 1000 : ℝ) * C) * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-s') :=
          mul_le_mul_of_nonneg_right (mul_le_mul hLM_C hinv_u_le (by positivity) (by positivity)) (Real.exp_pos _).le
  have herr_H : (3 / 2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * ((Real.exp 1 / 3) * sieveHPlus s') +
      (L_M / u) * sieveHMinus (s' - 1)) ≤ (955 / 1000 : ℝ) * sieveHPlus s' := by
    have hr3 := rpow_three_halves_le
    have hr3_nn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 / 10 : ℝ) := by positivity
    have hHm : sieveHMinus (s' - 1) = Real.exp 1 * sieveHPlus s' := by
      rw [hH'_eq]; unfold sieveHMinus; rw [← Real.exp_add]; ring_nf
    rw [hHm]
    have hbr : (1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1 ≤ 91 / 100 := by
      nlinarith only [hε₁_le, he_lt, Real.exp_pos (1 : ℝ)]
    have hmul_H : (1 + L_M / u) * ((Real.exp 1 / 3) * sieveHPlus s') + (L_M / u) * (Real.exp 1 * sieveHPlus s') =
        ((1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1) * sieveHPlus s' := by ring
    rw [hmul_H]
    have hprod : (3 / 2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1) ≤ 955 / 1000 := by
      nlinarith only [hr3, hr3_nn, hbr, (by positivity : 0 ≤ (1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1)]
    calc (3 / 2 : ℝ) ^ (1 / 10 : ℝ) * (((1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1) * sieveHPlus s')
        = ((3 / 2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1)) * sieveHPlus s' := by ring
      _ ≤ (955 / 1000 : ℝ) * sieveHPlus s' := mul_le_mul_of_nonneg_right hprod (sieveHPlus_pos (by linarith only [hs'3])).le
  have hst1' : ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sievePsi (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1) ≤
      sieveV ω L' * (sievePhi s' + (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') := by
    refine hst1.trans (mul_le_mul_of_nonneg_left ?_ hV'_pos.le)
    rw [hH'_eq]; linarith only [herr_psi]
  have hst2' : (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ)) *
      ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sieveHMinus (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1) ≤
      sieveV ω L' * ((955 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') := by
    have h1 := mul_le_mul_of_nonneg_left hst2 (by positivity : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ))
    have h2 : (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ)) *
        (sieveV ω L' * ((1 + L_M / u) * ((Real.exp 1 / 3) * sieveHPlus s') + (L_M / u) * sieveHMinus (s' - 1))) =
        sieveV ω L' * (C * (Real.log D) ^ (-(1 / 10 : ℝ)) *
          ((3 / 2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * ((Real.exp 1 / 3) * sieveHPlus s') +
            (L_M / u) * sieveHMinus (s' - 1)))) := by ring
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hV'_pos.le)
    have h3 := mul_le_mul_of_nonneg_left herr_H (by positivity : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)))
    linarith only [h3]
  have htail_bd' : sieveAPlus ω D L_tail ≤
      sieveV ω L' * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') := by
    rwa [hH'_eq]
  have hcomb : sieveV ω L' * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') +
      (sieveV ω L' * (sievePhi s' + (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') +
        sieveV ω L' * ((955 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s')) ≤
      sieveV ω L' * (sievePhi s' + (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') := by
    have hnn : 0 ≤ sieveV ω L' * (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') :=
      mul_nonneg hV'_pos.le (mul_nonneg (by positivity) (sieveHPlus_pos (by linarith only [hs'3])).le)
    linarith only [hnn]
  rw [← hsplit]
  change _ ≤ sieveV ω L' * (sievePhi s' + (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s')
  linarith only [htail_bd', hsum_le, hst1', hst2', hcomb]

/-- Core induction step for `A⁻`: whenever `s' ≥ 2` and `p^2 < D`. -/
private lemma linear_sieve_core_minus (L_M CM C u D z' : ℝ) (ω : (𝓞 K7) → ℝ)
    (n : ℕ) (L : List (𝓞 K7))
    (hLM : 1 ≤ L_M) (hC1 : 1 ≤ C) (hC_step : 10 ^ 8 * L_M * Real.exp 3 + 1 ≤ C)
    (hu_ge100 : 100 ≤ u) (hu_sq : u ^ 2 = Real.log D) (hCM_nn : 0 ≤ CM)
    (hε₁_le : L_M / u ≤ 1 / 20000)
    (hu_exp : 2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u)
    (hinv_u_le : 1 / u ≤ (Real.log D) ^ (-(1 / 10 : ℝ)))
    (hlen : L.length ≤ n + 1) (hz₁' : Real.exp u < z') (hz'D : z' ≤ D)
    (hs'2 : 2 ≤ Real.log D / Real.log z')
    (hLg : ∀ p ∈ L, 2 ≤ CMGold.nrm p) (hω : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1)
    (hsort : L.Pairwise (fun a b => CMGold.nrm b ≤ CMGold.nrm a))
    (hLz' : ∀ p ∈ L, (CMGold.nrm p : ℝ) ≤ z') (hL2 : ∀ p ∈ L, (CMGold.nrm p : ℝ) ^ 2 < D)
    (hMert_sub : ∀ L'' : List (𝓞 K7), L''.Sublist L → ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L''.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁))
    (htot_mert : ∀ L'' : List (𝓞 K7), L''.Sublist L → ∀ z₁ : ℝ, 2 ≤ z₁ → (∀ p ∈ L'', (CMGold.nrm p : ℝ) ≤ z₁) →
      (L''.map (fun p => (1 - ω p)⁻¹)).prod ≤ CM * Real.log z₁)
    (ih : ∀ L_k : List (𝓞 K7), L_k.length ≤ n →
      (∀ p ∈ L_k, 2 ≤ CMGold.nrm p) → (∀ p ∈ L_k, 0 ≤ ω p ∧ ω p < 1) →
      L_k.Pairwise (fun a b => CMGold.nrm b ≤ CMGold.nrm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L_k.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁)) →
      ∀ (D₁ z₁ : ℝ), 2 ≤ z₁ → z₁ ≤ D₁ → (∀ p ∈ L_k, (CMGold.nrm p : ℝ) ≤ z₁) →
        sieveAPlus ω D₁ L_k ≤ sieveV ω L_k * (sievePhi (Real.log D₁ / Real.log z₁) +
          C * (Real.log D₁) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D₁ / Real.log z₁)) ∧
        sieveAMinus ω D₁ L_k ≤ sieveV ω L_k * (sievePsi (Real.log D₁ / Real.log z₁) +
          C * (Real.log D₁) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D₁ / Real.log z₁))) :
    sieveAMinus ω D L ≤ sieveV ω L * (sievePsi (Real.log D / Real.log z') +
      C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z')) := by
  have hu_pos : 0 < u := by linarith only [hu_ge100]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set z₁ : ℝ := Real.exp u
  have hlogz₁ : Real.log z₁ = u := Real.log_exp u
  have hz₁_ge2 : 2 ≤ z₁ := by
    have := Real.add_one_le_exp u; dsimp only [z₁]; linarith only [this, hu_ge100]
  have hz'2 : 2 ≤ z' := le_trans hz₁_ge2 hz₁'.le
  have hD_pos : 0 < D := by linarith only [hz'2, hz'D]
  have hlogD : 0 < Real.log D := by rw [← hu_sq]; positivity
  have _hlogz' : 0 < Real.log z' := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz'2)
  have hV_pos : 0 < sieveV ω L := sieveV_pos ω L fun p hp => (hω p hp).2
  set s' : ℝ := Real.log D / Real.log z'
  set L_hi := L.filter (fun p => decide (z₁ ≤ (CMGold.nrm p : ℝ)))
  set L_tail := L.filter (fun p => decide ((CMGold.nrm p : ℝ) < z₁))
  have hsplit : L = L_hi ++ L_tail := list_eq_filter_append_of_pairwise L z₁ hsort
  have hhi_sub : L_hi.Sublist L := List.filter_sublist
  have htail_bd := (linear_sieve_tail_helper L_M CM C u D z' ω L hLM hC1 hu_ge100 hu_sq hCM_nn
    hε₁_le hu_exp hinv_u_le hz₁' hz'D hLg hω hsort hLz' hMert_sub htot_mert).2
  rw [hsplit, sieveAMinus_append_of_lt ω D L_hi L_tail (fun p hp => hL2 p (List.mem_filter.1 hp).1)]
  have hper_k : ∀ k ∈ Finset.range L_hi.length,
      ω (L_hi.getD k 1) * sieveAPlus ω (D / (CMGold.nrm (L_hi.getD k 1) : ℝ)) (L_hi.drop (k + 1) ++ L_tail) ≤
      ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
        sievePhi (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1) +
      (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ)) *
        (ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sieveHPlus (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    set pk := L_hi.getD k 1
    have hpk_hi : pk ∈ L_hi := by dsimp only [pk]; rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
    have hpk_L : pk ∈ L := (List.mem_filter.1 hpk_hi).1
    have hpk_ge : z₁ ≤ (CMGold.nrm pk : ℝ) := of_decide_eq_true (List.mem_filter.1 hpk_hi).2
    have hpk_le : (CMGold.nrm pk : ℝ) ≤ z' := hLz' pk hpk_L
    have hpk_pos : (0 : ℝ) < (CMGold.nrm pk : ℝ) := by linarith only [hz₁_ge2, hpk_ge]
    have hlog_pk : 0 < Real.log (CMGold.nrm pk : ℝ) := lt_of_lt_of_le (by rw [hlogz₁]; exact hu_pos)
      (Real.log_le_log (by linarith only [hz₁_ge2]) hpk_ge)
    set L_k := L_hi.drop (k + 1) ++ L_tail
    have hLk_sub : L_k.Sublist L := by
      rw [hsplit]; exact (List.drop_sublist (k + 1) L_hi).append (List.Sublist.refl L_tail)
    have hLk_len : L_k.length ≤ n := by
      have h1 : L.length = L_hi.length + L_tail.length := by rw [hsplit, List.length_append]
      have h2 : L_k.length = (L_hi.length - (k + 1)) + L_tail.length := by simp [L_k]
      omega
    have hpk_D : (CMGold.nrm pk : ℝ) ≤ D / (CMGold.nrm pk : ℝ) := by
      rw [le_div_iff₀ hpk_pos]; have h2 := hL2 pk hpk_L; nlinarith only [h2]
    have hLk_le : ∀ q ∈ L_k, (CMGold.nrm q : ℝ) ≤ (CMGold.nrm pk : ℝ) := by
      intro q hq
      rcases List.mem_append.1 hq with hq_hi | hq_tail
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_hi
        have hj_hi : k + 1 + j < L_hi.length := by simp only [List.length_drop] at hj; omega
        have hget : (L_hi.drop (k + 1))[j]'hj = L_hi[k + 1 + j]'hj_hi := List.getElem_drop
        rw [hget]
        have hpw := (List.pairwise_iff_getElem.1 (hsort.filter _)) k (k + 1 + j) hk' hj_hi (by omega)
        change (CMGold.nrm (L_hi[k + 1 + j]'hj_hi) : ℝ) ≤ (CMGold.nrm (L_hi.getD k 1) : ℝ)
        rw [List.getD_eq_getElem _ _ hk']; exact_mod_cast hpw
      · have hlt : (CMGold.nrm q : ℝ) < z₁ := of_decide_eq_true (List.mem_filter.1 hq_tail).2
        linarith only [hlt, hpk_ge]
    have hih_k := (ih L_k hLk_len (fun q hq => hLg q (hLk_sub.subset hq))
      (fun q hq => hω q (hLk_sub.subset hq)) (hsort.sublist hLk_sub)
      (hMert_sub L_k hLk_sub) (D / (CMGold.nrm pk : ℝ)) (CMGold.nrm pk : ℝ)
      (le_trans hz₁_ge2 hpk_ge) hpk_D hLk_le).1
    set tk : ℝ := Real.log D / Real.log (CMGold.nrm pk : ℝ)
    have htk_ge : 2 ≤ tk := le_trans hs'2 (div_le_div_of_nonneg_left hlogD.le hlog_pk
      (Real.log_le_log (by linarith only [hz₁_ge2, hpk_ge]) hpk_le))
    have hsk_eq : Real.log (D / (CMGold.nrm pk : ℝ)) / Real.log (CMGold.nrm pk : ℝ) = tk - 1 := by
      rw [Real.log_div hD_pos.ne' hpk_pos.ne', sub_div, div_self hlog_pk.ne']
    have hlogDk_eq : Real.log (D / (CMGold.nrm pk : ℝ)) = Real.log D * ((tk - 1) / tk) := by
      rw [Real.log_div hD_pos.ne' hpk_pos.ne']
      dsimp only [tk]; field_simp [hlogD.ne', hlog_pk.ne']
    have hrpow_k : (Real.log (D / (CMGold.nrm pk : ℝ))) ^ (-(1 / 10 : ℝ)) ≤
        (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ) := by
      rw [hlogDk_eq, Real.mul_rpow hlogD.le (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])),
        Real.rpow_neg (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])),
        ← Real.inv_rpow (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])), inv_div]
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])) ?_ (by norm_num))
        (Real.rpow_nonneg hlogD.le _)
      rw [div_le_iff₀ (by linarith only [htk_ge])]; linarith only [htk_ge]
    rw [hsk_eq] at hih_k
    have hV_k_nn : 0 ≤ sieveV ω L_k := (sieveV_pos ω L_k fun q hq => (hω q (hLk_sub.subset hq)).2).le
    have hωpk_nn : 0 ≤ ω pk := (hω pk hpk_L).1
    have hstep1 := mul_le_mul_of_nonneg_left hih_k hωpk_nn
    have hstep2 : ω pk * (sieveV ω L_k * (sievePhi (tk - 1) + C * (Real.log (D / (CMGold.nrm pk : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHPlus (tk - 1))) ≤
        ω pk * sieveV ω L_k * sievePhi (tk - 1) +
        (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ)) * (ω pk * sieveV ω L_k * sieveHPlus (tk - 1)) := by
      have hm1 : C * (Real.log (D / (CMGold.nrm pk : ℝ))) ^ (-(1 / 10 : ℝ)) ≤
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrpow_k (by linarith only [hC1] : 0 ≤ C)
        linarith only [this]
      have hm2 := mul_le_mul_of_nonneg_right hm1
        (mul_nonneg (mul_nonneg hωpk_nn hV_k_nn) (sieveHPlus_pos (show (1 : ℝ) ≤ tk - 1 by linarith only [htk_ge])).le)
      rw [show ω pk * (sieveV ω L_k * (sievePhi (tk - 1) + C * (Real.log (D / (CMGold.nrm pk : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHPlus (tk - 1))) =
          ω pk * sieveV ω L_k * sievePhi (tk - 1) +
          (C * (Real.log (D / (CMGold.nrm pk : ℝ))) ^ (-(1 / 10 : ℝ))) * (ω pk * sieveV ω L_k * sieveHPlus (tk - 1)) by ring]
      linarith only [hm2]
    exact hstep1.trans hstep2
  have hsum_le : ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveAPlus ω (D / (CMGold.nrm (L_hi.getD k 1) : ℝ)) (L_hi.drop (k + 1) ++ L_tail) ≤
      (∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sievePhi (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1)) +
      (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ)) *
        ∑ k ∈ Finset.range L_hi.length,
          ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
            sieveHPlus (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hper_k
  have hMert_hi : ∀ w₁ : ℝ, z₁ ≤ w₁ → w₁ ≤ z' →
      ((L_hi.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z'))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z' / Real.log w₁) * (1 + L_M / Real.log w₁) :=
    fun w₁ hw₁ hz₁w => hMert_sub L_hi hhi_sub w₁ z' (le_trans hz₁_ge2 hw₁) hz₁w
  have hst1 := sieve_stieltjes_step ω L_hi L_tail L_M D z₁ z' (by linarith only [hLM]) hz₁_ge2 hz₁'.le hz'D
    (fun p hp => (hω p (hsplit ▸ hp)).1) (fun p hp => (hω p (hsplit ▸ hp)).2)
    (hsort.filter _) (fun p hp => ⟨of_decide_eq_true (List.mem_filter.1 hp).2, hLz' p (List.mem_filter.1 hp).1⟩)
    hMert_hi (fun t => sievePhi (t - 1))
    (fun t ht => sievePhi_nonneg (by linarith only [ht, hs'2]))
    (fun x hx y hy hxy => sievePhi_antitone
      (Set.mem_Ici.2 (by linarith only [show s' ≤ x from hx, hs'2]))
      (Set.mem_Ici.2 (by linarith only [show s' ≤ y from hy, hs'2])) (by linarith only [hxy]))
    ((sieveF_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => show 1 ≤ t - 1 by linarith only [show s' ≤ t from ht, hs'2]).sub continuousOn_const)
    (sievePsi s') (fun M hM => by
      have := integral_sievePhi_le hs'2 hM
      rw [one_div, inv_mul_le_iff₀ (by linarith only [hs'2])]; linarith only [this])
  have hst2 := sieve_stieltjes_step ω L_hi L_tail L_M D z₁ z' (by linarith only [hLM]) hz₁_ge2 hz₁'.le hz'D
    (fun p hp => (hω p (hsplit ▸ hp)).1) (fun p hp => (hω p (hsplit ▸ hp)).2)
    (hsort.filter _) (fun p hp => ⟨of_decide_eq_true (List.mem_filter.1 hp).2, hLz' p (List.mem_filter.1 hp).1⟩)
    hMert_hi (fun t => sieveHPlus (t - 1))
    (fun t ht => (sieveHPlus_pos (by linarith only [ht, hs'2])).le)
    (fun x hx y hy hxy => sieveHPlus_antitone
      (Set.mem_Ici.2 (by linarith only [show s' ≤ x from hx, hs'2]))
      (Set.mem_Ici.2 (by linarith only [show s' ≤ y from hy, hs'2])) (by linarith only [hxy]))
    (sieveHPlus_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => show 1 ≤ t - 1 by linarith only [show s' ≤ t from ht, hs'2])
    ((81 / 100 : ℝ) * sieveHMinus s') (fun M hM => integral_sieveHPlus_le hs'2 hM)
  rw [← hsplit, hlogz₁] at hst1 hst2
  have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have herr_phi : (L_M / u) * (sievePsi s' + sievePhi (s' - 1)) ≤
      (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-s') := by
    have h1 := (sievePhi_sievePsi_le_exp (by linarith only [hs'2] : 1 ≤ s')).2
    have h2 := (sievePhi_sievePsi_le_exp (by linarith only [hs'2] : 1 ≤ s' - 1)).1
    have hexp1 : Real.exp (-(s' - 1)) = Real.exp 1 * Real.exp (-s') := by rw [← Real.exp_add]; ring_nf
    have hsum_ps : sievePsi s' + sievePhi (s' - 1) ≤ 20000 * Real.exp (-s') := by
      rw [hexp1] at h2; nlinarith only [h1, h2, he_lt, Real.exp_pos (-s')]
    have hLM_C : 20000 * L_M ≤ (1 / 1000 : ℝ) * C := by
      have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
      nlinarith only [hC_step, he3, hLM]
    calc (L_M / u) * (sievePsi s' + sievePhi (s' - 1))
        ≤ (L_M / u) * (20000 * Real.exp (-s')) := mul_le_mul_of_nonneg_left hsum_ps (by positivity)
      _ = (20000 * L_M) * (1 / u) * Real.exp (-s') := by ring
      _ ≤ ((1 / 1000 : ℝ) * C) * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-s') :=
          mul_le_mul_of_nonneg_right (mul_le_mul hLM_C hinv_u_le (by positivity) (by positivity)) (Real.exp_pos _).le
  have hHp_le : sieveHPlus (s' - 1) ≤ 9 * sieveHMinus s' := by
    unfold sieveHPlus sieveHMinus
    by_cases hs4 : s' - 1 ≤ 3
    · rw [ite_eq_left hs4]
      have hdiv : 3 / (s' - 1) ≤ 3 := div_le_self (by norm_num) (by linarith only [hs'2])
      have hexp3 : Real.exp (-3) ≤ 3 * Real.exp (-s') := by
        have h1 : Real.exp (-3) = Real.exp (s' - 3) * Real.exp (-s') := by rw [← Real.exp_add]; ring_nf
        have h2 : Real.exp (s' - 3) ≤ 3 :=
          (show Real.exp (s' - 3) ≤ Real.exp 1 from Real.exp_le_exp.2 (by linarith only [hs4])).trans
            (by linarith only [he_lt])
        rw [h1]; nlinarith only [h2, Real.exp_pos (-s')]
      nlinarith only [hdiv, hexp3, Real.exp_pos (-3 : ℝ)]
    · rw [ite_eq_right hs4]
      have h1 : Real.exp (-(s' - 1)) = Real.exp 1 * Real.exp (-s') := by rw [← Real.exp_add]; ring_nf
      rw [h1]; nlinarith only [he_lt, Real.exp_pos (-s')]
  have herr_H : (2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * ((81 / 100 : ℝ) * sieveHMinus s') +
      (L_M / u) * sieveHPlus (s' - 1)) ≤ (9 / 10 : ℝ) * sieveHMinus s' := by
    have hr2 := rpow_two_le
    have hstep1 : (1 + L_M / u) * ((81 / 100 : ℝ) * sieveHMinus s') + (L_M / u) * sieveHPlus (s' - 1) ≤
        (82 / 100 : ℝ) * sieveHMinus s' := by
      have h1 := mul_le_mul_of_nonneg_left hHp_le (by positivity : 0 ≤ L_M / u)
      nlinarith only [h1, hε₁_le, sieveHMinus_pos s']
    have hnn1 : 0 ≤ (1 + L_M / u) * ((81 / 100 : ℝ) * sieveHMinus s') :=
      mul_nonneg (by positivity) (mul_nonneg (by norm_num) (sieveHMinus_pos s').le)
    have hnn2 : 0 ≤ (L_M / u) * sieveHPlus (s' - 1) :=
      mul_nonneg (by positivity) (sieveHPlus_pos (by linarith only [hs'2])).le
    have hmul := mul_le_mul hr2 hstep1 (by linarith only [hnn1, hnn2]) (by norm_num)
    nlinarith only [hmul, sieveHMinus_pos s']
  have hst1' : ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sievePhi (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1) ≤
      sieveV ω L * (sievePsi s' + (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') := by
    refine hst1.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
    unfold sieveHMinus; linarith only [herr_phi]
  have hst2' : (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ)) *
      ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sieveHPlus (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) - 1) ≤
      sieveV ω L * ((9 / 10 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') := by
    have h1 := mul_le_mul_of_nonneg_left hst2 (by positivity : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ))
    have h2 : (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ)) *
        (sieveV ω L * ((1 + L_M / u) * ((81 / 100 : ℝ) * sieveHMinus s') + (L_M / u) * sieveHPlus (s' - 1))) =
        sieveV ω L * (C * (Real.log D) ^ (-(1 / 10 : ℝ)) *
          ((2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * ((81 / 100 : ℝ) * sieveHMinus s') +
            (L_M / u) * sieveHPlus (s' - 1)))) := by ring
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
    have h3 := mul_le_mul_of_nonneg_left herr_H (by positivity : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)))
    linarith only [h3]
  have hcomb : sieveV ω L * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') +
      (sieveV ω L * (sievePsi s' + (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') +
        sieveV ω L * ((9 / 10 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s')) ≤
      sieveV ω L * (sievePsi s' + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') := by
    have hnn : 0 ≤ sieveV ω L * (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') :=
      mul_nonneg hV_pos.le (mul_nonneg (by positivity) (sieveHMinus_pos _).le)
    linarith only [hnn]
  rw [← hsplit]
  change _ ≤ sieveV ω L * (sievePsi s' + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s')
  unfold sieveHMinus at hst1' hst2' hcomb ⊢
  linarith only [htail_bd, hsum_le, hst1', hst2', hcomb]

/-- Main Rosser–Iwaniec linear sieve induction under one-sided Mertens bound `Ω₂(1, L_M)`. -/
theorem linear_sieve_main_bounds (L_M : ℝ) (hLM : 1 ≤ L_M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ω : (𝓞 K7) → ℝ) (L : List (𝓞 K7)),
      (∀ p ∈ L, 2 ≤ CMGold.nrm p) →
      (∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1) →
      L.Pairwise (fun a b => CMGold.nrm b ≤ CMGold.nrm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁)) →
      ∀ (D z : ℝ), 2 ≤ z → z ≤ D → (∀ p ∈ L, (CMGold.nrm p : ℝ) ≤ z) →
        sieveAPlus ω D L ≤ sieveV ω L * (sievePhi (Real.log D / Real.log z) +
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z)) ∧
        sieveAMinus ω D L ≤ sieveV ω L * (sievePsi (Real.log D / Real.log z) +
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z)) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let CM : ℝ := (1 + L_M / Real.log 2) / Real.log 2
  have hCM : 1 ≤ CM := by
    dsimp only [CM]
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
    rw [one_le_div hlog2]; linarith only [hlog2_le1, (by positivity : 0 ≤ L_M / Real.log 2)]
  have hev_exp : ∀ᶠ u : ℝ in atTop,
      2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 21
    have hpos : (0 : ℝ) < (2000 * Real.exp 4 * CM ^ 9)⁻¹ := by positivity
    have h2 := h1.eventually (gt_mem_nhds hpos)
    filter_upwards [h2, eventually_ge_atTop (1 : ℝ)] with u hu _
    have hu_lt : u ^ 21 * Real.exp (-u) < (2000 * Real.exp 4 * CM ^ 9)⁻¹ := hu
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos u)] at hu_lt
    have hmul := mul_le_mul_of_nonneg_left hu_lt.le (by positivity : 0 ≤ 2000 * Real.exp 4 * CM ^ 9)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
    linarith only [hmul]
  rw [Filter.eventually_atTop] at hev_exp
  obtain ⟨u1, hu1⟩ := hev_exp
  let u0 : ℝ := max (max u1 100) (20000 * L_M)
  have hu0_ge100 : 100 ≤ u0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hu0_LM : 20000 * L_M ≤ u0 := le_max_right _ _
  let D0 : ℝ := Real.exp (u0 ^ 2)
  have hlogD0 : Real.log D0 = u0 ^ 2 := Real.log_exp _
  have hlogD0_pos : 0 < Real.log D0 := by rw [hlogD0]; positivity
  have _hD0_ge2 : 2 ≤ D0 := by
    have h2 : (2 : ℝ) ≤ u0 ^ 2 := by nlinarith only [hu0_ge100]
    have h1 := Real.add_one_le_exp (u0 ^ 2)
    dsimp only [D0]; linarith only [h1, h2]
  let S0 : ℝ := Real.log D0 / Real.log 2
  have _hS0_pos : 0 < S0 := div_pos hlogD0_pos hlog2
  let M0 : ℝ := (CM * Real.log D0) ^ 2
  let C_base : ℝ := M0 * (Real.log D0) ^ (1 / 10 : ℝ) * Real.exp (max S0 3) + 1
  let C_step : ℝ := 10 ^ 8 * L_M * Real.exp 3 + 1
  let C : ℝ := max C_base C_step
  have hC1 : 1 ≤ C := le_trans (by dsimp only [C_step]; linarith only [(by positivity : 0 ≤ 10 ^ 8 * L_M * Real.exp 3)]) (le_max_right _ _)
  have hC_step : 10 ^ 8 * L_M * Real.exp 3 + 1 ≤ C := le_max_right _ _
  refine ⟨C, hC1, ?_⟩
  intro ω L
  suffices hstrong : ∀ n : ℕ, ∀ L : List (𝓞 K7), L.length ≤ n →
      (∀ p ∈ L, 2 ≤ CMGold.nrm p) →
      (∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1) →
      L.Pairwise (fun a b => CMGold.nrm b ≤ CMGold.nrm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁)) →
      ∀ (D z : ℝ), 2 ≤ z → z ≤ D → (∀ p ∈ L, (CMGold.nrm p : ℝ) ≤ z) →
        sieveAPlus ω D L ≤ sieveV ω L * (sievePhi (Real.log D / Real.log z) +
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z)) ∧
        sieveAMinus ω D L ≤ sieveV ω L * (sievePsi (Real.log D / Real.log z) +
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z)) by
    exact hstrong L.length L le_rfl
  intro n
  induction n with
  | zero =>
    intro L hlen _ _ _ _ D z hz hzD _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    have hlogz : 0 < Real.log z := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz)
    have hlogD : 0 < Real.log D := lt_of_lt_of_le hlogz (Real.log_le_log (by linarith only [hz]) hzD)
    have hs1 : 1 ≤ Real.log D / Real.log z := (one_le_div hlogz).2 (Real.log_le_log (by linarith only [hz]) hzD)
    simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus, sieveG, sieveV, sub_self, one_mul]
    have hphi := sievePhi_nonneg hs1
    have hpsi := sievePsi_nonneg hs1
    have hp1 : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z) :=
      mul_nonneg (mul_nonneg (by linarith only [hC1]) (Real.rpow_nonneg hlogD.le _)) (sieveHPlus_pos hs1).le
    have hp2 : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z) :=
      mul_nonneg (mul_nonneg (by linarith only [hC1]) (Real.rpow_nonneg hlogD.le _)) (sieveHMinus_pos _).le
    exact ⟨by linarith only [hphi, hp1], by linarith only [hpsi, hp2]⟩
  | succ n ih =>
    intro L hlen hLg hω hsort hMert D z hz hzD hLz
    have hD_pos : 0 < D := by linarith only [hz, hzD]
    have hlogz : 0 < Real.log z := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz)
    have hlogD : 0 < Real.log D := lt_of_lt_of_le hlogz (Real.log_le_log (by linarith only [hz]) hzD)
    set s : ℝ := Real.log D / Real.log z
    have hs1 : 1 ≤ s := (one_le_div hlogz).2 (Real.log_le_log (by linarith only [hz]) hzD)
    have hV_pos : 0 < sieveV ω L := sieveV_pos ω L fun p hp => (hω p hp).2
    have hω0 : ∀ p ∈ L, 0 ≤ ω p := fun p hp => (hω p hp).1
    have hω1 : ∀ p ∈ L, ω p ≤ 1 := fun p hp => (hω p hp).2.le
    have hLp1 : ∀ p ∈ L, 1 ≤ CMGold.nrm p ∧ (CMGold.nrm p : ℝ) ≤ z := fun p hp => ⟨by have := hLg p hp; omega, hLz p hp⟩
    have hMert_sub : ∀ L' : List (𝓞 K7), L'.Sublist L → ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L'.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁) := by
      intro L' hsub w₁ z₁ hw₁ hz₁
      have hsub_f : (L'.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).Sublist
          (L.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))) := hsub.filter _
      have hge1 : ∀ p ∈ L.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁)),
          1 ≤ (1 - ω p)⁻¹ := fun p hp => by
        have hpL := (List.mem_filter.1 hp).1
        exact one_le_inv₀ (by linarith only [(hω p hpL).2]) |>.2 (by linarith only [(hω p hpL).1])
      exact (list_prod_le_of_sublist hsub_f hge1).trans (hMert w₁ z₁ hw₁ hz₁)
    have htot_mert : ∀ L' : List (𝓞 K7), L'.Sublist L → ∀ z' : ℝ, 2 ≤ z' → (∀ p ∈ L', (CMGold.nrm p : ℝ) ≤ z') →
        (L'.map (fun p => (1 - ω p)⁻¹)).prod ≤ CM * Real.log z' := by
      intro L' hsub z' hz' hL'z
      have hfilt : L'.filter (fun p => decide (2 ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z')) = L' := by
        rw [List.filter_eq_self]
        intro p hp
        rw [decide_eq_true_eq]
        exact ⟨by exact_mod_cast hLg p (hsub.subset hp), hL'z p hp⟩
      have hm := hMert_sub L' hsub 2 z' le_rfl hz'
      rw [hfilt] at hm
      dsimp only [CM]
      have hrew : (Real.log z' / Real.log 2) * (1 + L_M / Real.log 2) =
          (1 + L_M / Real.log 2) / Real.log 2 * Real.log z' := by ring
      linarith only [hm, hrew]
    -- Case 0: D < D0 (handled uniformly by C_base via α = 0 Rankin bound)
    by_cases hDsmall : D < D0
    · have hlogD_le : Real.log D ≤ Real.log D0 := Real.log_le_log hD_pos hDsmall.le
      have hrk := sieveAPlus_AMinus_rankin ω z 0 (by linarith only [hz]) le_rfl L hω0 hω1 hLp1 D hD_pos
      simp only [Real.rpow_zero, mul_one] at hrk
      have hprod_le : (L.map (fun p => 1 + ω p)).prod / sieveV ω L ≤ M0 := by
        have h1 := rankin_prod_zero_div_sieveV_le ω L hω0 (fun p hp => (hω p hp).2)
        have h2 := htot_mert L (List.Sublist.refl L) z hz hLz
        have h3 : CM * Real.log z ≤ CM * Real.log D0 :=
          mul_le_mul_of_nonneg_left (le_trans (Real.log_le_log (by linarith only [hz]) hzD) hlogD_le) (by positivity)
        have hprod_nn : 0 ≤ (L.map (fun p => (1 - ω p)⁻¹)).prod := List.prod_nonneg fun y hy => by
          rcases List.mem_map.1 hy with ⟨p, hp, rfl⟩; exact inv_nonneg.2 (by linarith only [(hω p hp).2])
        exact h1.trans (pow_le_pow_left₀ hprod_nn (h2.trans h3) 2)
      have hM0_le_err : M0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s ∧
          M0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s := by
        have hs_le : s ≤ S0 := by
          dsimp only [s, S0]
          exact div_le_div₀ hlogD0_pos.le hlogD_le hlog2 (Real.log_le_log (by norm_num) hz)
        have hexp_ge : Real.exp (-max S0 3) ≤ sieveHPlus s ∧ Real.exp (-max S0 3) ≤ sieveHMinus s := by
          constructor
          · unfold sieveHPlus
            by_cases hs3 : s ≤ 3
            · rw [ite_eq_left hs3]
              have h1 : 1 ≤ 3 / s := (one_le_div (by linarith only [hs1])).2 hs3
              have h2 : Real.exp (-max S0 3) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith only [le_max_right S0 3])
              nlinarith only [h1, h2, Real.exp_pos (-3 : ℝ)]
            · rw [ite_eq_right hs3]
              exact Real.exp_le_exp.2 (by linarith only [hs_le, le_max_left S0 3])
          · exact Real.exp_le_exp.2 (by linarith only [hs_le, le_max_left S0 3])
        have hrpow_ge : (Real.log D0) ^ (-(1 / 10 : ℝ)) ≤ (Real.log D) ^ (-(1 / 10 : ℝ)) := by
          rw [Real.rpow_neg hlogD.le, Real.rpow_neg hlogD0_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hlogD _) (Real.rpow_le_rpow hlogD.le hlogD_le (by norm_num))
        have hCb : C_base ≤ C := le_max_left _ _
        have hM0_eq : M0 = (C_base - 1) * (Real.log D0) ^ (-(1 / 10 : ℝ)) * Real.exp (-max S0 3) := by
          dsimp only [C_base]
          have h1 : (Real.log D0) ^ (1 / 10 : ℝ) * (Real.log D0) ^ (-(1 / 10 : ℝ)) = 1 := by
            rw [← Real.rpow_add hlogD0_pos]; norm_num
          have h2 : Real.exp (max S0 3) * Real.exp (-max S0 3) = 1 := by
            rw [← Real.exp_add]; simp
          calc M0 = M0 * ((Real.log D0) ^ (1 / 10 : ℝ) * (Real.log D0) ^ (-(1 / 10 : ℝ))) *
                (Real.exp (max S0 3) * Real.exp (-max S0 3)) := by rw [h1, h2]; ring
            _ = (M0 * (Real.log D0) ^ (1 / 10 : ℝ) * Real.exp (max S0 3) + 1 - 1) *
                (Real.log D0) ^ (-(1 / 10 : ℝ)) * Real.exp (-max S0 3) := by ring
        have hC_ge : C_base - 1 ≤ C := by linarith only [hCb]
        have hC_nn : 0 ≤ C_base - 1 := by
          dsimp only [C_base, M0]; rw [add_sub_cancel_right]; positivity
        constructor
        · rw [hM0_eq]
          exact mul_le_mul (mul_le_mul hC_ge hrpow_ge (by positivity) (by positivity)) hexp_ge.1 (Real.exp_pos _).le (by positivity)
        · rw [hM0_eq]
          exact mul_le_mul (mul_le_mul hC_ge hrpow_ge (by positivity) (by positivity)) hexp_ge.2 (Real.exp_pos _).le (by positivity)
      have hA_le_M0 : sieveAPlus ω D L ≤ sieveV ω L * M0 ∧ sieveAMinus ω D L ≤ sieveV ω L * M0 := by
        have hdiv := (div_le_iff₀ hV_pos).1 hprod_le
        exact ⟨hrk.1.trans (by linarith only [hdiv]), hrk.2.trans (by linarith only [hdiv])⟩
      constructor
      · exact hA_le_M0.1.trans (mul_le_mul_of_nonneg_left
          (by linarith only [hM0_le_err.1, sievePhi_nonneg hs1]) hV_pos.le)
      · exact hA_le_M0.2.trans (mul_le_mul_of_nonneg_left
          (by linarith only [hM0_le_err.2, sievePsi_nonneg hs1]) hV_pos.le)
    -- Main large-D regime: D ≥ D0
    have hD_ge : D0 ≤ D := le_of_not_gt hDsmall
    set u : ℝ := Real.sqrt (Real.log D)
    have hu_ge : u0 ≤ u := by
      have hlog_ge : u0 ^ 2 ≤ Real.log D := by rw [← hlogD0]; exact Real.log_le_log (by positivity) hD_ge
      have := Real.sqrt_le_sqrt hlog_ge
      rwa [Real.sqrt_sq (by linarith only [hu0_ge100])] at this
    have hu_ge100 : 100 ≤ u := le_trans hu0_ge100 hu_ge
    have hu_pos : 0 < u := by linarith only [hu_ge100]
    have hu_sq : u ^ 2 = Real.log D := Real.sq_sqrt hlogD.le
    have hu_exp : 2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u :=
      hu1 u (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu_ge)
    set z₁ : ℝ := Real.exp u
    have hlogz₁ : Real.log z₁ = u := Real.log_exp u
    have hz₁_ge2 : 2 ≤ z₁ := by
      have := Real.add_one_le_exp u
      dsimp only [z₁]; linarith only [this, hu_ge100]
    have hε₁_le : L_M / u ≤ 1 / 20000 := by
      rw [div_le_iff₀ hu_pos]; linarith only [hu_ge, hu0_LM]
    have hrpow_u_le : (Real.log D) ^ (1 / 10 : ℝ) ≤ u := by
      rw [← hu_sq, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
      calc u ^ ((2 : ℝ) * (1 / 10)) ≤ u ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hu_ge100]) (by norm_num)
        _ = u := Real.rpow_one u
    have hinv_u_le : 1 / u ≤ (Real.log D) ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg hlogD.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlogD _) hrpow_u_le
    -- Case 1: z ≤ z₁ (so s ≥ u ≥ 100 > 3, directly closed by linear_sieve_rankin_tail!)
    by_cases hz_le : z ≤ z₁
    · have htail := linear_sieve_rankin_tail L_M CM u D z ω L hu_ge100 hu_sq (by linarith only [hCM])
        hu_exp hz hz_le hD_pos hLg hω hLz (htot_mert L (List.Sublist.refl L) z hz hLz)
      have hlogz_le : Real.log z ≤ u := by rw [← hlogz₁]; exact Real.log_le_log (by linarith only [hz]) hz_le
      have hs_ge_u : u ≤ s := by
        dsimp only [s]; rw [le_div_iff₀ hlogz, ← hu_sq]; nlinarith only [hlogz_le, hu_pos]
      have hs_gt3 : ¬ s ≤ 3 := by linarith only [hs_ge_u, hu_ge100]
      have hH_eq : sieveHPlus s = Real.exp (-s) := by unfold sieveHPlus; rw [ite_eq_right hs_gt3]
      have hcoeff : 1 / (2000 * u ^ 3) ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) := by
        have h1 : 1 / (2000 * u ^ 3) ≤ 1 / u :=
          one_div_le_one_div_of_le hu_pos (by nlinarith only [hu_ge100, sq_nonneg u])
        exact (h1.trans hinv_u_le).trans (by
          have := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hlogD.le (-(1 / 10 : ℝ)))
          linarith only [this])
      have hneg_eq : -Real.log D / Real.log z = -s := by dsimp only [s]; ring
      rw [hneg_eq] at htail
      constructor
      · refine htail.1.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
        rw [hH_eq]
        have := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (-s)).le
        linarith only [this, sievePhi_nonneg hs1]
      · refine htail.2.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
        have := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (-s)).le
        unfold sieveHMinus; linarith only [this, sievePsi_nonneg hs1]
    -- Case 2 & 3: z₁ < z (so s < u)
    have hz₁_lt : z₁ < z := lt_of_not_ge hz_le
    constructor
    · by_cases hs3 : 3 ≤ s
      · by_cases hall3 : ∀ p ∈ L, (CMGold.nrm p : ℝ) ^ 3 < D
        · have hcore := linear_sieve_core_plus L_M CM C u D z ω n L hLM hC1 hC_step hu_ge100 hu_sq
            (by linarith only [hCM]) hε₁_le hu_exp hinv_u_le hlen hz₁_lt hzD hs3 hLg hω hsort hLz
            hall3 hMert_sub htot_mert ih
          refine hcore.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
          have hnn : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s :=
            mul_nonneg (by positivity) (sieveHPlus_pos hs1).le
          linarith only [hnn]
        · -- Equality boundary: s = 3 and some p ∈ L has (CMGold.nrm p)^3 = D
          push Not at hall3
          obtain ⟨p0, hp0L, hp0_ge⟩ := hall3
          have hD_le_z3 : D ≤ z ^ 3 := hp0_ge.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hLz p0 hp0L) 3)
          have hs_le3 : s ≤ 3 := by
            dsimp only [s]; rw [div_le_iff₀ hlogz]
            have := Real.log_le_log hD_pos hD_le_z3
            rw [Real.log_pow] at this; push_cast at this; linarith only [this]
          have hs_eq3 : s = 3 := le_antisymm hs_le3 hs3
          set L' := L.filter (fun p => decide ((CMGold.nrm p : ℝ) ^ 3 < D))
          set L_top := L.filter (fun p => decide (D ≤ (CMGold.nrm p : ℝ) ^ 3))
          have hG_eq : sieveGPlus ω D L = sieveGPlus ω D L' := sieveGPlus_eq_filter_cube ω D L hsort
          have hL'_sub : L'.Sublist L := List.filter_sublist
          have hcore := linear_sieve_core_plus L_M CM C u D z ω n L' hLM hC1 hC_step hu_ge100 hu_sq
            (by linarith only [hCM]) hε₁_le hu_exp hinv_u_le
            (le_trans (List.Sublist.length_le hL'_sub) hlen) hz₁_lt hzD hs3
            (fun p hp => hLg p (hL'_sub.subset hp)) (fun p hp => hω p (hL'_sub.subset hp))
            (hsort.sublist hL'_sub) (fun p hp => hLz p (hL'_sub.subset hp))
            (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2)
            (fun L'' hsub'' => hMert_sub L'' (hsub''.trans hL'_sub))
            (fun L'' hsub'' => htot_mert L'' (hsub''.trans hL'_sub)) ih
          have hG'_le : sieveGPlus ω D L' ≤ sieveV ω L' * (sieveF s +
              (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
            unfold sieveAPlus sievePhi at hcore; linarith only [hcore]
          have hD_eq : D = z ^ 3 := by
            have hl : Real.log D = Real.log (z ^ 3) := by
              rw [Real.log_pow]; push_cast; dsimp only [s] at hs_eq3
              have := (div_eq_iff hlogz.ne').1 hs_eq3; linarith only [this]
            exact Real.log_injOn_pos hD_pos (show (0 : ℝ) < z ^ 3 by positivity) hl
          have hLsplit : L = L_top ++ L' := by
            have h1 := list_eq_filter_append_of_pairwise L z hsort
            have hfeq1 : L_top = L.filter (fun p => decide (z ≤ (CMGold.nrm p : ℝ))) := by
              dsimp only [L_top]; congr 1; ext p; simp only [decide_eq_decide]
              constructor
              · intro h; by_contra hlt; push Not at hlt
                have : (CMGold.nrm p : ℝ) ^ 3 < z ^ 3 := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num)
                linarith only [h, hD_eq, this]
              · intro h; rw [hD_eq]; exact pow_le_pow_left₀ (by linarith only [hz]) h 3
            have hfeq2 : L' = L.filter (fun p => decide ((CMGold.nrm p : ℝ) < z)) := by
              dsimp only [L']; congr 1; ext p; simp only [decide_eq_decide]
              constructor
              · intro h; by_contra hge; push Not at hge
                have : z ^ 3 ≤ (CMGold.nrm p : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith only [hz]) hge 3
                linarith only [h, hD_eq, this]
              · intro h; rw [hD_eq]; exact pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by norm_num)
            rw [hfeq1, hfeq2]; exact h1
          have hVratio : sieveV ω L' / sieveV ω L ≤ 1 + 3 * L_M / Real.log D := by
            have hVeq : sieveV ω L = sieveV ω L_top * sieveV ω L' := by rw [hLsplit, sieveV_append]
            have hV'_pos : 0 < sieveV ω L' := sieveV_pos ω L' fun p hp => (hω p (hL'_sub.subset hp)).2
            rw [hVeq, mul_comm (sieveV ω L_top), div_mul_eq_div_div, div_self hV'_pos.ne', one_div,
              inv_sieveV_eq_prod]
            have htop_sub : L_top.Sublist L := List.filter_sublist
            have hfilt : L_top.filter (fun p => decide (z ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z)) = L_top := by
              rw [List.filter_eq_self]; intro p hp; rw [decide_eq_true_eq]
              have hp3 : D ≤ (CMGold.nrm p : ℝ) ^ 3 := of_decide_eq_true (List.mem_filter.1 hp).2
              have hz_le_p : z ≤ (CMGold.nrm p : ℝ) := by
                by_contra hlt; push Not at hlt
                have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
                linarith only [hp3, hD_eq, this]
              exact ⟨hz_le_p, hLz p (htop_sub.subset hp)⟩
            have hm := hMert_sub L_top htop_sub z z hz le_rfl
            rw [hfilt, div_self hlogz.ne', one_mul] at hm
            have hlogz_eq : Real.log z = Real.log D / 3 := by
              dsimp only [s] at hs_eq3; rw [div_eq_iff hlogz.ne'] at hs_eq3; linarith only [hs_eq3]
            rw [hlogz_eq] at hm
            have hrew : 1 + L_M / (Real.log D / 3) = 1 + 3 * L_M / Real.log D := by field_simp [hlogD.ne']
            linarith only [hm, hrew]
          have hV'_le : sieveV ω L' ≤ sieveV ω L * (1 + 3 * L_M / Real.log D) := by
            linarith only [(div_le_iff₀ hV_pos).1 hVratio]
          have h3LM_small : 3 * L_M / Real.log D ≤ 1 / 1000 := by
            rw [div_le_iff₀ hlogD, ← hu_sq]
            nlinarith only [hu_ge, hu0_ge100, hu0_LM, hLM]
          have hF3_le : sieveF s ≤ 4 / 3 := by
            rw [hs_eq3, sieveF_Icc_one_three (by norm_num) le_rfl]
            have := sieveConst_bounds.2; linarith only [this]
          have h3LM_F : (3 * L_M / Real.log D) * sieveF s ≤ (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s := by
            have hH3 : sieveHPlus s = Real.exp (-3) := by rw [hs_eq3]; unfold sieveHPlus; norm_num
            rw [hH3]
            have hlog_inv : 1 / Real.log D ≤ (Real.log D) ^ (-(1 / 10 : ℝ)) :=
              (one_div_le_one_div_of_le hu_pos (by rw [← hu_sq]; nlinarith only [hu_ge100])).trans hinv_u_le
            have hC_ge : 4 * L_M * Real.exp 3 ≤ (1 / 1000 : ℝ) * C := by
              nlinarith only [hC_step, hLM, Real.exp_pos (3 : ℝ)]
            have hexp3 : Real.exp 3 * Real.exp (-3) = 1 := by rw [← Real.exp_add]; simp
            calc (3 * L_M / Real.log D) * sieveF s
                ≤ (3 * L_M / Real.log D) * (4 / 3) := mul_le_mul_of_nonneg_left hF3_le (by positivity)
              _ = (4 * L_M) * (1 / Real.log D) * (Real.exp 3 * Real.exp (-3)) := by rw [hexp3]; ring
              _ = (4 * L_M * Real.exp 3) * (1 / Real.log D) * Real.exp (-3) := by ring
              _ ≤ ((1 / 1000 : ℝ) * C) * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-3) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hC_ge hlog_inv (by positivity) (by positivity)) (Real.exp_pos _).le
          have hG_final : sieveGPlus ω D L ≤ sieveV ω L * (sieveF s + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
            rw [hG_eq]
            refine hG'_le.trans ((mul_le_mul_of_nonneg_right hV'_le (by
              have hFnn : 0 ≤ sieveF s := by have := sievePhi_nonneg hs1; unfold sievePhi at this; linarith only [this]
              have hHnn : 0 ≤ (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s :=
                mul_nonneg (by positivity) (sieveHPlus_pos hs1).le
              linarith only [hFnn, hHnn])).trans ?_)
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hV_pos.le
            have hHnn : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s :=
              mul_nonneg (by positivity) (sieveHPlus_pos hs1).le
            nlinarith only [h3LM_small, h3LM_F, hHnn]
          unfold sieveAPlus sievePhi; linarith only [hG_final]
      · -- Case 2: 1 ≤ s < 3 (scale from z' = D^(1/3)!)
        have hs_lt3 : s < 3 := lt_of_not_ge hs3
        set z' : ℝ := D ^ (1 / 3 : ℝ)
        have hz'_pos : 0 < z' := Real.rpow_pos_of_pos hD_pos _
        have hlogz' : Real.log z' = Real.log D / 3 := by
          dsimp only [z']; rw [Real.log_rpow hD_pos]; ring
        have hz₁_lt_z' : z₁ < z' := by
          rw [← Real.log_lt_log_iff (by positivity) hz'_pos, hlogz₁, hlogz', ← hu_sq]
          nlinarith only [hu_ge100]
        have hz'_lt_z : z' < z := by
          rw [← Real.log_lt_log_iff hz'_pos (by linarith only [hz]), hlogz']
          dsimp only [s] at hs_lt3; rw [div_lt_iff₀ hlogz] at hs_lt3; linarith only [hs_lt3]
        have hs'_eq3 : Real.log D / Real.log z' = 3 := by rw [hlogz']; field_simp [hlogD.ne']
        have hz'3 : z' ^ 3 = D := by
          dsimp only [z']
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le,
            show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        set L' := L.filter (fun p => decide ((CMGold.nrm p : ℝ) ^ 3 < D))
        set L_top := L.filter (fun p => decide (D ≤ (CMGold.nrm p : ℝ) ^ 3))
        have hG_eq : sieveGPlus ω D L = sieveGPlus ω D L' := sieveGPlus_eq_filter_cube ω D L hsort
        have hL'_sub : L'.Sublist L := List.filter_sublist
        have hL'_le : ∀ p ∈ L', (CMGold.nrm p : ℝ) ≤ z' := fun p hp => by
          have hp3 : (CMGold.nrm p : ℝ) ^ 3 < D := of_decide_eq_true (List.mem_filter.1 hp).2
          have hr := Real.rpow_le_rpow (by positivity) hp3.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
          exact hr
        have hcore := linear_sieve_core_plus L_M CM C u D z' ω n L' hLM hC1 hC_step hu_ge100 hu_sq
          (by linarith only [hCM]) hε₁_le hu_exp hinv_u_le
          (le_trans (List.Sublist.length_le hL'_sub) hlen) hz₁_lt_z' (le_trans hz'_lt_z.le hzD)
          (le_of_eq hs'_eq3.symm)
          (fun p hp => hLg p (hL'_sub.subset hp)) (fun p hp => hω p (hL'_sub.subset hp))
          (hsort.sublist hL'_sub) hL'_le
          (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2)
          (fun L'' hsub'' => hMert_sub L'' (hsub''.trans hL'_sub))
          (fun L'' hsub'' => htot_mert L'' (hsub''.trans hL'_sub)) ih
        rw [hs'_eq3] at hcore
        have hG'_le : sieveGPlus ω D L' ≤ sieveV ω L' * (sieveF 3 +
            (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus 3) := by
          unfold sieveAPlus sievePhi at hcore; linarith only [hcore]
        have hLsplit : L = L_top ++ L' := by
          have hfeq1 : L_top = L.filter (fun p => decide (z' ≤ (CMGold.nrm p : ℝ))) := by
            dsimp only [L_top]; congr 1; ext p; simp only [decide_eq_decide]
            constructor
            · intro h; by_contra hlt; push Not at hlt
              have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
              linarith only [h, hz'3, this]
            · intro h; rw [← hz'3]; exact pow_le_pow_left₀ hz'_pos.le h 3
          have hfeq2 : L' = L.filter (fun p => decide ((CMGold.nrm p : ℝ) < z')) := by
            dsimp only [L']; congr 1; ext p; simp only [decide_eq_decide]
            constructor
            · intro h; by_contra hge; push Not at hge
              have := pow_le_pow_left₀ hz'_pos.le hge 3
              linarith only [h, hz'3, this]
            · intro h; rw [← hz'3]; exact pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
          rw [hfeq1, hfeq2]; exact list_eq_filter_append_of_pairwise L z' hsort
        have hVratio : sieveV ω L' / sieveV ω L ≤ (3 / s) * (1 + 3 * L_M / Real.log D) := by
          have hVeq : sieveV ω L = sieveV ω L_top * sieveV ω L' := by rw [hLsplit, sieveV_append]
          have hV'_pos : 0 < sieveV ω L' := sieveV_pos ω L' fun p hp => (hω p (hL'_sub.subset hp)).2
          rw [hVeq, mul_comm (sieveV ω L_top), div_mul_eq_div_div, div_self hV'_pos.ne', one_div,
            inv_sieveV_eq_prod]
          have htop_sub : L_top.Sublist L := List.filter_sublist
          have hfilt : L_top.filter (fun p => decide (z' ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z)) = L_top := by
            rw [List.filter_eq_self]; intro p hp; rw [decide_eq_true_eq]
            have hp3 : D ≤ (CMGold.nrm p : ℝ) ^ 3 := of_decide_eq_true (List.mem_filter.1 hp).2
            have hz'_le_p : z' ≤ (CMGold.nrm p : ℝ) := by
              by_contra hlt; push Not at hlt
              have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
              linarith only [hp3, hz'3, this]
            exact ⟨hz'_le_p, hLz p (htop_sub.subset hp)⟩
          have hm := hMert_sub L_top htop_sub z' z (le_trans hz₁_ge2 hz₁_lt_z'.le) hz'_lt_z.le
          rw [hfilt, hlogz'] at hm
          have hrew : (Real.log z / (Real.log D / 3)) * (1 + L_M / (Real.log D / 3)) =
              (3 / s) * (1 + 3 * L_M / Real.log D) := by dsimp only [s]; field_simp [hlogD.ne', hlogz.ne']
          linarith only [hm, hrew]
        have hV'_le : sieveV ω L' ≤ sieveV ω L * ((3 / s) * (1 + 3 * L_M / Real.log D)) := by
          linarith only [(div_le_iff₀ hV_pos).1 hVratio]
        have hF_scale : (3 / s) * sieveF 3 = sieveF s := by
          rw [sieveF_Icc_one_three (by norm_num) le_rfl, sieveF_Icc_one_three hs1 hs_lt3.le]; ring
        have hH_scale : (3 / s) * sieveHPlus 3 = sieveHPlus s := by
          unfold sieveHPlus; rw [ite_eq_left le_rfl, ite_eq_left hs_lt3.le]; ring
        have h3LM_small : 3 * L_M / Real.log D ≤ 1 / 1000 := by
          rw [div_le_iff₀ hlogD, ← hu_sq]; nlinarith only [hu_ge, hu0_ge100, hu0_LM, hLM]
        have h3LM_F : (3 * L_M / Real.log D) * sieveF s ≤ (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s := by
          rw [sieveF_Icc_one_three hs1 hs_lt3.le]
          have hHs : sieveHPlus s = (3 / s) * Real.exp (-3) := by unfold sieveHPlus; rw [ite_eq_left hs_lt3.le]
          rw [hHs]
          have hlog_inv : 1 / Real.log D ≤ (Real.log D) ^ (-(1 / 10 : ℝ)) :=
            (one_div_le_one_div_of_le hu_pos (by rw [← hu_sq]; nlinarith only [hu_ge100])).trans hinv_u_le
          have hC_ge : 4 * L_M * Real.exp 3 ≤ (1 / 1000 : ℝ) * C := by
            nlinarith only [hC_step, hLM, Real.exp_pos (3 : ℝ)]
          have hs_pos : 0 < s := by linarith only [hs1]
          have hexp3 : Real.exp 3 * Real.exp (-3) = 1 := by rw [← Real.exp_add]; simp
          calc (3 * L_M / Real.log D) * (sieveConst / s)
              ≤ (3 * L_M / Real.log D) * (4 / s) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sieveConst_bounds.2 hs_pos.le) (by positivity)
            _ = (4 * L_M) * (1 / Real.log D) * (3 / s) * (Real.exp 3 * Real.exp (-3)) := by rw [hexp3]; ring
            _ = (4 * L_M * Real.exp 3) * (1 / Real.log D) * ((3 / s) * Real.exp (-3)) := by ring
            _ ≤ ((1 / 1000 : ℝ) * C) * (Real.log D) ^ (-(1 / 10 : ℝ)) * ((3 / s) * Real.exp (-3)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hC_ge hlog_inv (by positivity) (by positivity)) (by positivity)
        have hG_final : sieveGPlus ω D L ≤ sieveV ω L * (sieveF s + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
          rw [hG_eq]
          refine hG'_le.trans ((mul_le_mul_of_nonneg_right hV'_le (by
            have hFnn : 0 ≤ sieveF 3 := by have := sievePhi_nonneg (by norm_num : (1 : ℝ) ≤ 3); unfold sievePhi at this; linarith only [this]
            have hHnn : 0 ≤ (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus 3 :=
              mul_nonneg (by positivity) (sieveHPlus_pos (by norm_num)).le
            linarith only [hFnn, hHnn])).trans ?_)
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hV_pos.le
          have hdist : ((3 / s) * (1 + 3 * L_M / Real.log D)) *
              (sieveF 3 + (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus 3) =
              (1 + 3 * L_M / Real.log D) * (((3 / s) * sieveF 3) +
                (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * ((3 / s) * sieveHPlus 3)) := by ring
          rw [hdist, hF_scale, hH_scale]
          have hHnn : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s :=
            mul_nonneg (by positivity) (sieveHPlus_pos hs1).le
          nlinarith only [h3LM_small, h3LM_F, hHnn]
        unfold sieveAPlus sievePhi; linarith only [hG_final]
    · -- Lower bound A⁻
      by_cases hall2 : ∀ p ∈ L, (CMGold.nrm p : ℝ) ^ 2 < D
      · by_cases hs2 : 2 ≤ s
        · exact linear_sieve_core_minus L_M CM C u D z ω n L hLM hC1 hC_step hu_ge100 hu_sq
            (by linarith only [hCM]) hε₁_le hu_exp hinv_u_le hlen hz₁_lt hzD hs2 hLg hω hsort hLz
            hall2 hMert_sub htot_mert ih
        · -- 1 ≤ s < 2: every p ∈ L has CMGold.nrm p ≤ D^(1/2), so reduce to z' = D^(1/2) (s' = 2)
          have hs_lt2 : s < 2 := lt_of_not_ge hs2
          set z' : ℝ := Real.sqrt D
          have hlogz' : Real.log z' = Real.log D / 2 := by
            dsimp only [z']; rw [Real.log_sqrt hD_pos.le]
          have hz₁_lt_z' : z₁ < z' := by
            rw [← Real.log_lt_log_iff (by positivity) (Real.sqrt_pos.2 hD_pos), hlogz₁, hlogz', ← hu_sq]
            nlinarith only [hu_ge100]
          have hz'_le_D : z' ≤ D := by
            dsimp only [z']; rw [Real.sqrt_le_iff]
            exact ⟨hD_pos.le, by nlinarith only [hz, hzD]⟩
          have hs'_eq2 : Real.log D / Real.log z' = 2 := by rw [hlogz']; field_simp [hlogD.ne']
          have hLz' : ∀ p ∈ L, (CMGold.nrm p : ℝ) ≤ z' := fun p hp => by
            dsimp only [z']; rw [Real.le_sqrt (Nat.cast_nonneg _) hD_pos.le]
            exact (hall2 p hp).le
          have hcm := linear_sieve_core_minus L_M CM C u D z' ω n L hLM hC1 hC_step hu_ge100 hu_sq
            (by linarith only [hCM]) hε₁_le hu_exp hinv_u_le hlen hz₁_lt_z' hz'_le_D
            (le_of_eq hs'_eq2.symm) hLg hω hsort hLz' hall2 hMert_sub htot_mert ih
          rw [hs'_eq2] at hcm
          refine hcm.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
          have hpsi_eq : sievePsi 2 = sievePsi s := by
            unfold sievePsi
            rw [sievef_Icc_one_two (by norm_num) le_rfl, sievef_Icc_one_two hs1 hs_lt2.le]
          have hHm_le : sieveHMinus 2 ≤ sieveHMinus s :=
            sieveHMinus_antitone hs1 (by norm_num) hs_lt2.le
          rw [hpsi_eq]
          have := mul_le_mul_of_nonneg_left hHm_le (by positivity : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)))
          linarith only [this]
      · -- Some p ∈ L has D ≤ (CMGold.nrm p)^2, so head of L has D ≤ (CMGold.nrm p_hd)^2, hence G⁻ = 0 and s ≤ 2!
        push Not at hall2
        obtain ⟨p0, hp0L, hp0_ge⟩ := hall2
        have hD_le_z2 : D ≤ z ^ 2 := hp0_ge.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hLz p0 hp0L) 2)
        have hs_le2 : s ≤ 2 := by
          dsimp only [s]; rw [div_le_iff₀ hlogz]
          have := Real.log_le_log hD_pos hD_le_z2
          rw [Real.log_pow] at this; push_cast at this; linarith only [this]
        cases L with
        | nil => simp at hp0L
        | cons p_hd L_tl =>
          have hhd_ge : D ≤ (CMGold.nrm p_hd : ℝ) ^ 2 := by
            rcases List.mem_cons.1 hp0L with rfl | htl
            · exact hp0_ge
            · have hge : CMGold.nrm p0 ≤ CMGold.nrm p_hd := (List.pairwise_cons.1 hsort).1 p0 htl
              exact hp0_ge.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hge) 2)
          have hG0 : sieveGMinus ω D (p_hd :: L_tl) = 0 := by
            simp only [sieveGMinus, sieveG, ite_eq_right (not_lt_of_ge hhd_ge)]
          have hA_eq : sieveAMinus ω D (p_hd :: L_tl) = sieveV ω (p_hd :: L_tl) := by
            unfold sieveAMinus; rw [hG0, sub_zero]
          have hpsi1 : sievePsi s = 1 := by
            unfold sievePsi; rw [sievef_Icc_one_two hs1 hs_le2, sub_zero]
          rw [hA_eq, hpsi1]
          have herr_nn : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s :=
            mul_nonneg (by positivity) (sieveHMinus_pos _).le
          nlinarith only [hV_pos, herr_nn]

/-! ### Section 5: Ready-to-Use Gaussian Linear Sieve API -/

/-- Sort a finite set of Gaussian integers in norm-descending order. -/
def sortPrimaryPrimes (P : Finset (𝓞 K7)) : List (𝓞 K7) :=
  P.toList.mergeSort (fun a b => decide (CMGold.nrm b ≤ CMGold.nrm a))

lemma sortPrimaryPrimes_perm (P : Finset (𝓞 K7)) : (sortPrimaryPrimes P).Perm P.toList :=
  List.mergeSort_perm P.toList _

lemma sortPrimaryPrimes_mem (P : Finset (𝓞 K7)) {p : (𝓞 K7)} :
    p ∈ sortPrimaryPrimes P ↔ p ∈ P := by
  rw [(sortPrimaryPrimes_perm P).mem_iff, Finset.mem_toList]

lemma sortPrimaryPrimes_nodup (P : Finset (𝓞 K7)) : (sortPrimaryPrimes P).Nodup :=
  (sortPrimaryPrimes_perm P).nodup_iff.2 P.nodup_toList

lemma sortPrimaryPrimes_pairwise (P : Finset (𝓞 K7)) :
    (sortPrimaryPrimes P).Pairwise (fun a b => CMGold.nrm b ≤ CMGold.nrm a) := by
  have h := List.pairwise_mergeSort (le := fun a b : (𝓞 K7) => decide (CMGold.nrm b ≤ CMGold.nrm a))
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (fun a b => by
      by_cases h : CMGold.nrm b ≤ CMGold.nrm a
      · simp [h]
      · have h' : CMGold.nrm a ≤ CMGold.nrm b := by omega
        simp [h'])
    P.toList
  exact h.imp fun hab => of_decide_eq_true hab

lemma sieveV_sortPrimaryPrimes (ω : (𝓞 K7) → ℝ) (P : Finset (𝓞 K7)) :
    sieveV ω (sortPrimaryPrimes P) = ∏ p ∈ P, (1 - ω p) := by
  rw [sieveV_eq_prod, ((sortPrimaryPrimes_perm P).map _).prod_eq]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Helper: Finset product monotonicity over subsets when all factors are `≥ 1`. -/
private lemma finset_prod_le_of_subset_one_le {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x := by
    have hge : ∀ x ∈ t \ s, 1 ≤ f x := fun x hx => hf x (Finset.mem_sdiff.1 hx).1
    generalize t \ s = u at hge ⊢
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u' ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := hge a (Finset.mem_insert_self a u')
      have hu1 := ih fun x hx => hge x (Finset.mem_insert_of_mem hx)
      nlinarith only [ha1, hu1]
  have hnn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => by linarith only [hf x (hst hx)]
  nlinarith only [h1, hnn]

/-- Real-interval Mertens product upper bound (`Ω₂(1, L_M)`) for any subset of odd-norm primary primes. -/
private lemma shanks_mertens_list_bound :
    ∃ L_M : ℝ, 1 ≤ L_M ∧ ∀ (P : Finset (𝓞 K7)),
      (∀ p ∈ P, IsPrimaryPrime p ∧ 3 ≤ CMGold.nrm p) →
      ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        (((sortPrimaryPrimes P).filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map
            (fun p => (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁) := by
  obtain ⟨L₀, hL₀, hmert⟩ := kMertens_prod_upper
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let L_M : ℝ := 40 * (L₀ + 10) / Real.log 2
  have hLM1 : 1 ≤ L_M := by
    dsimp only [L_M]
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
    rw [one_le_div hlog2]; linarith only [hL₀, hlog2_le1]
  refine ⟨L_M, hLM1, fun P hP w₁ z₁ hw₁ hz₁ => ?_⟩
  set w : ℕ := ⌊w₁⌋₊
  set z : ℕ := ⌊z₁⌋₊ + 1
  have hw2 : 2 ≤ w := Nat.le_floor (by simpa using hw₁)
  have hwz : w ≤ z := by have := Nat.floor_mono hz₁; omega
  have hlogw₁ : 0 < Real.log w₁ := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hw₁)
  have hlogz₁ : 0 < Real.log z₁ := lt_of_lt_of_le hlogw₁ (Real.log_le_log (by linarith only [hw₁]) hz₁)
  have hlogw : 0 < Real.log (w : ℝ) := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hw2))
  -- Compare filtered list product to Finset product over (kPrimeAnnulus w z).filter (5 ≤ CMGold.nrm ·)
  set Lf := (sortPrimaryPrimes P).filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))
  have hLf_nd : Lf.Nodup := (sortPrimaryPrimes_nodup P).filter _
  have hLf_prod : (Lf.map (fun p => (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹)).prod =
      ∏ p ∈ Lf.toFinset, (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹ := by
    rw [← List.prod_toFinset _ hLf_nd]
  have hsub_ann : Lf.toFinset ⊆ kPrimeAnnulus w z := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter, sortPrimaryPrimes_mem, decide_eq_true_eq] at hp
    rcases hp with ⟨hpP, hlo, hhi⟩
    have hpp := hP p hpP
    refine Finset.mem_filter.2 ⟨mem_kPrimaryPrimes.2 ⟨hpp.1, ?_⟩, ?_⟩
    · have : CMGold.nrm p ≤ ⌊z₁⌋₊ := Nat.le_floor hhi; omega
    · exact Nat.floor_le_of_le hlo
  have hprod_le_ann : ∏ p ∈ Lf.toFinset, (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹ ≤
      ∏ p ∈ kPrimeAnnulus w z, (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹ := by
    refine finset_prod_le_of_subset_one_le hsub_ann _ fun p hp => ?_
    have h5 : (3 : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast nrm_prime_ge_three (mem_kPrimeAnnulus.1 hp).1.2
    have hinv : 1 / ((CMGold.nrm p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [h5])
    have hinv_nn : 0 ≤ 1 / ((CMGold.nrm p : ℝ) - 1) := div_nonneg zero_le_one (by linarith only [h5])
    exact (one_le_inv₀ (by linarith only [hinv])).2 (by linarith only [hinv_nn])
  have hm := hmert w z hw2 hwz
  -- Compare (log z / log w) * (1 + L₀ / log w) to (log z₁ / log w₁) * (1 + L_M / log w₁)
  have hlogw_ge : Real.log w₁ / 2 ≤ Real.log (w : ℝ) := by
    have hw_sq : w₁ ≤ (w : ℝ) ^ 2 := by
      have h1 : w₁ < (w : ℝ) + 1 := Nat.lt_floor_add_one w₁
      have h2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
      nlinarith only [h1, h2]
    have h := Real.log_le_log (by linarith only [hw₁]) hw_sq
    rw [Real.log_pow] at h; push_cast at h; linarith only [h]
  have hlogw_ratio : Real.log w₁ / Real.log (w : ℝ) ≤ 1 + 2 / Real.log w₁ := by
    have h1 : Real.log w₁ - Real.log (w : ℝ) ≤ 1 / (w : ℝ) := by
      rw [← Real.log_div (by linarith only [hw₁]) (by positivity)]
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hw₁]) (by positivity : (0 : ℝ) < (w : ℝ)))
      have hlt : w₁ ≤ (w : ℝ) + 1 := (Nat.lt_floor_add_one w₁).le
      have hb : w₁ / (w : ℝ) - 1 ≤ 1 / (w : ℝ) := by
        rw [sub_le_iff_le_add, div_add_one (by positivity : (w : ℝ) ≠ 0),
          div_le_div_iff_of_pos_right (by positivity)]
        linarith only [hlt]
      linarith only [ha, hb]
    have h2 : 1 / (w : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ w)) (by positivity)
    rw [div_le_iff₀ hlogw]
    have hmul : 1 ≤ (2 / Real.log w₁) * Real.log (w : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogw_ge (by positivity : 0 ≤ 2 / Real.log w₁)
      have heq : 2 / Real.log w₁ * (Real.log w₁ / 2) = 1 := by field_simp [hlogw₁.ne']
      linarith only [this, heq]
    linarith only [h1, h2, hmul]
  have hlogz_ratio : Real.log (z : ℝ) / Real.log z₁ ≤ 1 + 1 / Real.log w₁ := by
    have h1 : Real.log (z : ℝ) - Real.log z₁ ≤ 1 / z₁ := by
      rw [← Real.log_div (by positivity) (by linarith only [hw₁, hz₁])]
      have ha := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (z : ℝ)) (by linarith only [hw₁, hz₁] : (0 : ℝ) < z₁))
      have hz_le : (z : ℝ) ≤ z₁ + 1 := by
        have := Nat.floor_le (by linarith only [hw₁, hz₁] : 0 ≤ z₁)
        dsimp only [z]; push_cast; linarith only [this]
      have hb : (z : ℝ) / z₁ - 1 ≤ 1 / z₁ := by
        rw [sub_le_iff_le_add, div_add_one (by linarith only [hw₁, hz₁] : z₁ ≠ 0),
          div_le_div_iff_of_pos_right (by linarith only [hw₁, hz₁])]
        linarith only [hz_le]
      linarith only [ha, hb]
    have h2 : 1 / z₁ ≤ 1 := div_le_one_of_le₀ (by linarith only [hw₁, hz₁]) (by linarith only [hw₁, hz₁])
    rw [div_le_iff₀ hlogz₁]
    have h3 : 1 ≤ (1 / Real.log w₁) * Real.log z₁ := by
      rw [one_div, inv_mul_eq_div, one_le_div hlogw₁]; exact Real.log_le_log (by linarith only [hw₁]) hz₁
    linarith only [h1, h2, h3]
  have hL₀_le : L₀ / Real.log (w : ℝ) ≤ 2 * L₀ / Real.log w₁ := by
    calc L₀ / Real.log (w : ℝ) ≤ L₀ / (Real.log w₁ / 2) :=
          div_le_div_of_nonneg_left (by linarith only [hL₀]) (by positivity) hlogw_ge
      _ = 2 * L₀ / Real.log w₁ := by ring
  have hcomb : (1 + 1 / Real.log w₁) * (1 + 2 / Real.log w₁) * (1 + 2 * L₀ / Real.log w₁) ≤ 1 + L_M / Real.log w₁ := by
    have hinv_le : 1 / Real.log w₁ ≤ 1 / Real.log 2 :=
      one_div_le_one_div_of_le hlog2 (Real.log_le_log (by norm_num) hw₁)
    set t : ℝ := 1 / Real.log w₁
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 / Real.log 2 := hinv_le
    have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith only [Real.exp_one_lt_d9, hsq, Real.exp_pos (1 / 2 : ℝ)]
      have hl := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at hl
    have ht_le2 : t ≤ 2 := ht_le.trans (by rw [div_le_iff₀ hlog2]; linarith only [hlog2_ge])
    have hexp : (1 + t) * (1 + 2 * t) * (1 + 2 * L₀ * t) =
        1 + (3 + 2 * L₀ + (2 + 6 * L₀) * t + 4 * L₀ * t ^ 2) * t := by ring
    have hcoef : 3 + 2 * L₀ + (2 + 6 * L₀) * t + 4 * L₀ * t ^ 2 ≤ L_M := by
      dsimp only [L_M]
      have h40 : 40 * (L₀ + 10) ≤ 40 * (L₀ + 10) / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        have hle1 : Real.log (2 : ℝ) ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
        nlinarith only [hle1, hL₀]
      have htsq : t ^ 2 ≤ 4 := by nlinarith only [ht_pos, ht_le2]
      have hlt_bound : 3 + 2 * L₀ + (2 + 6 * L₀) * t + 4 * L₀ * t ^ 2 ≤ 3 + 2 * L₀ + (2 + 6 * L₀) * 2 + 4 * L₀ * 4 := by
        nlinarith only [ht_le2, htsq, hL₀, ht_pos]
      linarith only [h40, hlt_bound, hL₀]
    have hrew1 : 1 + 2 * L₀ / Real.log w₁ = 1 + 2 * L₀ * t := by dsimp only [t]; ring
    have hrew2 : 1 + 2 / Real.log w₁ = 1 + 2 * t := by dsimp only [t]; ring
    have hrew3 : 1 + L_M / Real.log w₁ = 1 + L_M * t := by dsimp only [t]; ring
    rw [hrew1, hrew2, hrew3, hexp]
    nlinarith only [hcoef, ht_pos]
  rw [hLf_prod]
  refine (hprod_le_ann.trans hm).trans ?_
  have hfac_eq : Real.log (z : ℝ) / Real.log (w : ℝ) =
      (Real.log z₁ / Real.log w₁) * ((Real.log (z : ℝ) / Real.log z₁) * (Real.log w₁ / Real.log (w : ℝ))) := by
    field_simp [hlogw₁.ne', hlogz₁.ne', hlogw.ne']
  rw [hfac_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hlogz₁.le hlogw₁.le)
  calc (Real.log (z : ℝ) / Real.log z₁) * (Real.log w₁ / Real.log (w : ℝ)) * (1 + L₀ / Real.log (w : ℝ))
      ≤ (1 + 1 / Real.log w₁) * (1 + 2 / Real.log w₁) * (1 + 2 * L₀ / Real.log w₁) :=
        mul_le_mul (mul_le_mul hlogz_ratio hlogw_ratio (by positivity) (by positivity))
          (by linarith only [hL₀_le]) (by positivity) (by positivity)
    _ ≤ 1 + L_M / Real.log w₁ := hcomb

/-- Helper: `d ∈ subProds 1 (sortPrimaryPrimes P)` is primary, squarefree, and all its prime factors lie in `P`. -/
private lemma mem_subProds_one_spec (P : Finset (𝓞 K7))
    (hP : ∀ p ∈ P, IsPrimaryPrime p) {d : (𝓞 K7)}
    (hd : d ∈ subProds 1 (sortPrimaryPrimes P)) :
    IsPrimary d ∧ kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ P := by
  have hL : ∀ p ∈ sortPrimaryPrimes P, IsPrimaryPrime p := fun p hp => hP p ((sortPrimaryPrimes_mem P).1 hp)
  have hnd : (sortPrimaryPrimes P).Nodup := sortPrimaryPrimes_nodup P
  have hsf : ∀ (d0 : (𝓞 K7)) (hd0 : IsPrimary d0) (hsf0 : kSquarefree d0)
      (L : List (𝓞 K7)), (∀ p ∈ L, IsPrimaryPrime p) → L.Nodup →
      (∀ p ∈ L, p ∉ kPrimeFactors d0) →
      ∀ d ∈ subProds d0 L, kSquarefree d := by
    intro d0 hd0 hsf0 L hLp hndL hdisj
    induction L generalizing d0 with
    | nil =>
      intro d hd; simp only [subProds, Finset.mem_singleton] at hd; subst hd; exact hsf0
    | cons p L ih =>
      intro d hd
      have hpp := hLp p (by simp)
      have hL' : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => hLp q (by simp [hq])
      have hp_not_L := (List.nodup_cons.1 hndL).1
      have hnd' := (List.nodup_cons.1 hndL).2
      have hdisj' : ∀ q ∈ L, q ∉ kPrimeFactors d0 := fun q hq => hdisj q (by simp [hq])
      simp only [subProds, Finset.mem_union] at hd
      rcases hd with h1 | h2
      · exact ih d0 hd0 hsf0 hL' hnd' hdisj' d h1
      · have hd0p : IsPrimary (primary (d0 * p)) :=
          isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
        have hsf_p : kSquarefree (primary (d0 * p)) := by
          refine ⟨isPrimary_ne_zero hd0p, fun q hq => ?_⟩
          have hqp := (mem_kPrimeFactors.1 hq).2.1
          rw [kPrimeFactors_primary, kPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
            kPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hq
          rw [kVal_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1)) hqp.2,
            kVal_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1) hqp.2]
          rcases hq with hq1 | hq2
          · have hneq : q ≠ p := fun heq => hdisj p (by simp) (heq ▸ hq1)
            have hv1 := hsf0.2 q hq1
            have hv2 : kVal p q = 0 := kVal_eq_zero_of_not_mem (isPrimary_ne_zero hpp.1) hqp
              (by rw [kPrimeFactors_prime hpp, Finset.mem_singleton]; exact hneq)
            omega
          · subst hq2
            have hv1 : kVal d0 q = 0 := kVal_eq_zero_of_not_mem (isPrimary_ne_zero hd0) hqp (hdisj q (by simp))
            have hv2 : kVal q q = 1 := kVal_self_of_prime hqp.2
            omega
        have hdisj_p : ∀ q ∈ L, q ∉ kPrimeFactors (primary (d0 * p)) := by
          intro q hq hmem
          rw [kPrimeFactors_primary, kPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
            kPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hmem
          rcases hmem with h1' | h2'
          · exact hdisj' q hq h1'
          · subst h2'; exact hp_not_L hq
        exact ih (primary (d0 * p)) hd0p hsf_p hL' hnd' hdisj_p d h2
  have h1 := mem_subProds_iff 1 isPrimary_one (sortPrimaryPrimes P) hL d hd
  refine ⟨h1.1, hsf 1 isPrimary_one ⟨one_ne_zero, fun p hp => by simp [kPrimeFactors_one] at hp⟩
    (sortPrimaryPrimes P) hL hnd (fun _ _ => by simp [kPrimeFactors_one]) d hd, fun p hp => ?_⟩
  have hmem := h1.2.2 hp
  rw [kPrimeFactors_one, Finset.empty_union, List.mem_toFinset, sortPrimaryPrimes_mem] at hmem
  exact hmem

/-- Gaussian Rosser–Iwaniec linear sieve upper bound for odd-norm primary primes with density `1 / kPhi d`. -/
theorem shanks_linear_sieve_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {α : Type*} (I : Finset α) (elem : α → (𝓞 K7))
      (P : Finset (𝓞 K7)) (X D z : ℝ),
      0 ≤ X → 2 ≤ z → z ≤ D →
      (∀ p ∈ P, IsPrimaryPrime p ∧ 3 ≤ CMGold.nrm p ∧ (CMGold.nrm p : ℝ) ≤ z) →
      ((I.filter (fun x => ∀ p ∈ P, ¬ p ∣ elem x)).card : ℝ) ≤
        X * (∏ p ∈ P, (1 - 1 / ((CMGold.nrm p : ℝ) - 1))) *
          (sieveF (Real.log D / Real.log z) +
            C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z)) +
        ∑ d ∈ (kPrimaryBall ⌊D⌋₊).filter (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ P),
          |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (kPhi d : ℝ)| := by
  obtain ⟨L_M, hLM, hmert⟩ := shanks_mertens_list_bound
  obtain ⟨C, hC, hmain⟩ := linear_sieve_main_bounds L_M hLM
  refine ⟨C, hC, fun {α} I elem P X D z hX hz hzD hP => ?_⟩
  let L := sortPrimaryPrimes P
  let ω : (𝓞 K7) → ℝ := fun d => if d = 0 then 0 else 1 / (kPhi d : ℝ)
  have hL_pp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).1
  have hL_g5 : ∀ p ∈ L, 3 ≤ CMGold.nrm p := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).2.1
  have hL_z : ∀ p ∈ L, (CMGold.nrm p : ℝ) ≤ z := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).2.2
  have hω_p : ∀ p ∈ L, ω p = 1 / ((CMGold.nrm p : ℝ) - 1) := by
    intro p hp
    have hpp := hL_pp p hp
    have h5 := hL_g5 p hp
    dsimp only [ω]
    rw [ite_eq_right (isPrimary_ne_zero hpp.1), kPhi_prime hpp.2, Nat.cast_sub (by omega), Nat.cast_one]
  have hω_bd : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1 := by
    intro p hp
    rw [hω_p p hp]
    have h5 : (3 : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast hL_g5 p hp
    exact ⟨div_nonneg zero_le_one (by linarith only [h5]), (div_lt_one (by linarith only [h5])).2 (by linarith only [h5])⟩
  have hω_mul : ∀ d p : (𝓞 K7), IsPrimary d → IsPrimaryPrime p → p ∉ kPrimeFactors d →
      ω (primary (d * p)) = ω d * ω p := by
    intro d p hd hpp hnot
    have hd0 := isPrimary_ne_zero hd
    have hp0 := isPrimary_ne_zero hpp.1
    have hdp0 : primary (d * p) ≠ 0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hd0 hp0))
    have hcop : kCoprime d p := ⟨hd0, hp0, Finset.disjoint_right.2 fun q hq => by
      rw [kPrimeFactors_prime hpp, Finset.mem_singleton] at hq; rwa [hq]⟩
    dsimp only [ω]
    rw [ite_eq_right hdp0, ite_eq_right hd0, ite_eq_right hp0, kPhi_primary, kPhi_mul_of_kCoprime hcop, Nat.cast_mul]
    ring
  have hMert_L : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁) := by
    intro w₁ z₁ hw₁ hz₁
    have hcongr : (L.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹) =
        (L.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹) :=
      List.map_congr_left fun p hp => by rw [hω_p p (List.mem_filter.1 hp).1]
    rw [hcongr]
    exact hmert P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) w₁ z₁ hw₁ hz₁
  -- Connect Finset sift count to sieveUpperSum
  have hsift := (sieveUpperLower_sift_bounds I (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) elem D 1
    isPrimary_one L hL_pp (sortPrimaryPrimes_nodup P) (fun _ _ => by simp [kPrimeFactors_one])).1
  have hLHS : ∑ x ∈ I.filter (fun x => (1 : (𝓞 K7)) ∣ elem x ∧ ∀ p ∈ L, ¬ p ∣ elem x), (1 : ℝ) =
      ((I.filter (fun x => ∀ p ∈ P, ¬ p ∣ elem x)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast congrArg Finset.card (by
      ext x; simp only [Finset.mem_filter, one_dvd, true_and, L, sortPrimaryPrimes_mem])
  rw [hLHS] at hsift
  let r : (𝓞 K7) → ℝ := fun d => ((I.filter (fun x => d ∣ elem x)).card : ℝ) - X * ω d
  have hA_eq : (fun d => ∑ x ∈ I.filter (fun x => d ∣ elem x), (1 : ℝ)) = fun d => X * ω d + r d := by
    ext d; simp [r]
  rw [hA_eq, (sieveUpperLower_linear X ω r D 1 L).1,
    (sieveUpperLower_eq_mul_G ω hω_mul D 1 isPrimary_one L hL_pp (sortPrimaryPrimes_nodup P)
      (fun _ _ => by simp [kPrimeFactors_one])).1] at hsift
  have hω1 : ω 1 = 1 := by simp [ω, kPhi_one]
  rw [hω1, one_mul] at hsift
  have hrem := (abs_sieveUpperLower_le r D (by linarith only [hz, hzD]) 1 isPrimary_one L hL_pp
    (sortPrimaryPrimes_nodup P) (fun _ _ => by simp [kPrimeFactors_one])).1
  have hrem_sub : (subProds 1 L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm (1 : (𝓞 K7)) : ℝ) * D) ⊆
      (kPrimaryBall ⌊D⌋₊).filter (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ P) := by
    intro d hd
    rcases Finset.mem_filter.1 hd with ⟨hsp, hlt⟩
    rw [nrm_one, Nat.cast_one, one_mul] at hlt
    rcases mem_subProds_one_spec P (fun p hp => (hP p hp).1) hsp with ⟨hdp, hsf, hpf⟩
    exact Finset.mem_filter.2 ⟨mem_kPrimaryBall.2 ⟨hdp, Nat.le_floor hlt.le⟩, hsf, hpf⟩
  have hrem_le : sieveUpperSum r D 1 L ≤
      ∑ d ∈ (kPrimaryBall ⌊D⌋₊).filter (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ P),
        |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (kPhi d : ℝ)| := by
    refine (le_abs_self _).trans (hrem.trans ?_)
    have hcongr : ∑ d ∈ (subProds 1 L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm (1 : (𝓞 K7)) : ℝ) * D), |r d| =
        ∑ d ∈ (subProds 1 L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm (1 : (𝓞 K7)) : ℝ) * D),
          |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (kPhi d : ℝ)| := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 := isPrimary_ne_zero (mem_subProds_one_spec P (fun p hp => (hP p hp).1) (Finset.mem_filter.1 hd).1).1
      dsimp only [r, ω]; rw [ite_eq_right hd0]; ring_nf
    rw [hcongr]
    exact Finset.sum_le_sum_of_subset_of_nonneg hrem_sub fun _ _ _ => abs_nonneg _
  have hG_bd := (hmain ω L (fun p hp => by have := hL_g5 p hp; omega) hω_bd
    (sortPrimaryPrimes_pairwise P) hMert_L D z hz hzD hL_z).1
  have hG_le : sieveGPlus ω D L ≤ sieveV ω L * (sieveF (Real.log D / Real.log z) +
      C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z)) := by
    unfold sieveAPlus sievePhi at hG_bd; linarith only [hG_bd]
  have hV_eq : sieveV ω L = ∏ p ∈ P, (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) := by
    rw [sieveV_sortPrimaryPrimes]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hω_p p ((sortPrimaryPrimes_mem P).2 hp)]
  rw [hV_eq] at hG_le
  have hX_G := mul_le_mul_of_nonneg_left hG_le hX
  linarith only [hsift, hX_G, hrem_le]

/-- Gaussian Rosser–Iwaniec linear sieve lower bound for odd-norm primary primes with density `1 / kPhi d`. -/
theorem shanks_linear_sieve_lower :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {α : Type*} (I : Finset α) (elem : α → (𝓞 K7))
      (P : Finset (𝓞 K7)) (X D z : ℝ),
      0 ≤ X → 2 ≤ z → z ≤ D →
      (∀ p ∈ P, IsPrimaryPrime p ∧ 3 ≤ CMGold.nrm p ∧ (CMGold.nrm p : ℝ) ≤ z) →
      X * (∏ p ∈ P, (1 - 1 / ((CMGold.nrm p : ℝ) - 1))) *
          (sievef (Real.log D / Real.log z) -
            C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z)) -
        ∑ d ∈ (kPrimaryBall ⌊D⌋₊).filter (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ P),
          |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (kPhi d : ℝ)| ≤
      ((I.filter (fun x => ∀ p ∈ P, ¬ p ∣ elem x)).card : ℝ) := by
  obtain ⟨L_M, hLM, hmert⟩ := shanks_mertens_list_bound
  obtain ⟨C, hC, hmain⟩ := linear_sieve_main_bounds L_M hLM
  refine ⟨C, hC, fun {α} I elem P X D z hX hz hzD hP => ?_⟩
  let L := sortPrimaryPrimes P
  let ω : (𝓞 K7) → ℝ := fun d => if d = 0 then 0 else 1 / (kPhi d : ℝ)
  have hL_pp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).1
  have hL_g5 : ∀ p ∈ L, 3 ≤ CMGold.nrm p := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).2.1
  have hL_z : ∀ p ∈ L, (CMGold.nrm p : ℝ) ≤ z := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).2.2
  have hω_p : ∀ p ∈ L, ω p = 1 / ((CMGold.nrm p : ℝ) - 1) := by
    intro p hp
    have hpp := hL_pp p hp
    have h5 := hL_g5 p hp
    dsimp only [ω]
    rw [ite_eq_right (isPrimary_ne_zero hpp.1), kPhi_prime hpp.2, Nat.cast_sub (by omega), Nat.cast_one]
  have hω_bd : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1 := by
    intro p hp
    rw [hω_p p hp]
    have h5 : (3 : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast hL_g5 p hp
    exact ⟨div_nonneg zero_le_one (by linarith only [h5]), (div_lt_one (by linarith only [h5])).2 (by linarith only [h5])⟩
  have hω_mul : ∀ d p : (𝓞 K7), IsPrimary d → IsPrimaryPrime p → p ∉ kPrimeFactors d →
      ω (primary (d * p)) = ω d * ω p := by
    intro d p hd hpp hnot
    have hd0 := isPrimary_ne_zero hd
    have hp0 := isPrimary_ne_zero hpp.1
    have hdp0 : primary (d * p) ≠ 0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hd0 hp0))
    have hcop : kCoprime d p := ⟨hd0, hp0, Finset.disjoint_right.2 fun q hq => by
      rw [kPrimeFactors_prime hpp, Finset.mem_singleton] at hq; rwa [hq]⟩
    dsimp only [ω]
    rw [ite_eq_right hdp0, ite_eq_right hd0, ite_eq_right hp0, kPhi_primary, kPhi_mul_of_kCoprime hcop, Nat.cast_mul]
    ring
  have hMert_L : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁) := by
    intro w₁ z₁ hw₁ hz₁
    have hcongr : (L.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹) =
        (L.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹) :=
      List.map_congr_left fun p hp => by rw [hω_p p (List.mem_filter.1 hp).1]
    rw [hcongr]
    exact hmert P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) w₁ z₁ hw₁ hz₁
  have hsift := (sieveUpperLower_sift_bounds I (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) elem D 1
    isPrimary_one L hL_pp (sortPrimaryPrimes_nodup P) (fun _ _ => by simp [kPrimeFactors_one])).2
  have hRHS : ∑ x ∈ I.filter (fun x => (1 : (𝓞 K7)) ∣ elem x ∧ ∀ p ∈ L, ¬ p ∣ elem x), (1 : ℝ) =
      ((I.filter (fun x => ∀ p ∈ P, ¬ p ∣ elem x)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast congrArg Finset.card (by
      ext x; simp only [Finset.mem_filter, one_dvd, true_and, L, sortPrimaryPrimes_mem])
  rw [hRHS] at hsift
  let r : (𝓞 K7) → ℝ := fun d => ((I.filter (fun x => d ∣ elem x)).card : ℝ) - X * ω d
  have hA_eq : (fun d => ∑ x ∈ I.filter (fun x => d ∣ elem x), (1 : ℝ)) = fun d => X * ω d + r d := by
    ext d; simp [r]
  rw [hA_eq, (sieveUpperLower_linear X ω r D 1 L).2,
    (sieveUpperLower_eq_mul_G ω hω_mul D 1 isPrimary_one L hL_pp (sortPrimaryPrimes_nodup P)
      (fun _ _ => by simp [kPrimeFactors_one])).2] at hsift
  have hω1 : ω 1 = 1 := by simp [ω, kPhi_one]
  rw [hω1, one_mul] at hsift
  have hrem := (abs_sieveUpperLower_le r D (by linarith only [hz, hzD]) 1 isPrimary_one L hL_pp
    (sortPrimaryPrimes_nodup P) (fun _ _ => by simp [kPrimeFactors_one])).2
  have hrem_sub : (subProds 1 L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm (1 : (𝓞 K7)) : ℝ) * D) ⊆
      (kPrimaryBall ⌊D⌋₊).filter (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ P) := by
    intro d hd
    rcases Finset.mem_filter.1 hd with ⟨hsp, hlt⟩
    rw [nrm_one, Nat.cast_one, one_mul] at hlt
    rcases mem_subProds_one_spec P (fun p hp => (hP p hp).1) hsp with ⟨hdp, hsf, hpf⟩
    exact Finset.mem_filter.2 ⟨mem_kPrimaryBall.2 ⟨hdp, Nat.le_floor hlt.le⟩, hsf, hpf⟩
  have hrem_ge : -(∑ d ∈ (kPrimaryBall ⌊D⌋₊).filter (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ P),
        |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (kPhi d : ℝ)|) ≤ sieveLowerSum r D 1 L := by
    have h1 : |sieveLowerSum r D 1 L| ≤
        ∑ d ∈ (kPrimaryBall ⌊D⌋₊).filter (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ P),
          |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (kPhi d : ℝ)| := by
      refine hrem.trans ?_
      have hcongr : ∑ d ∈ (subProds 1 L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm (1 : (𝓞 K7)) : ℝ) * D), |r d| =
          ∑ d ∈ (subProds 1 L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm (1 : (𝓞 K7)) : ℝ) * D),
            |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (kPhi d : ℝ)| := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 := isPrimary_ne_zero (mem_subProds_one_spec P (fun p hp => (hP p hp).1) (Finset.mem_filter.1 hd).1).1
        dsimp only [r, ω]; rw [ite_eq_right hd0]; ring_nf
      rw [hcongr]
      exact Finset.sum_le_sum_of_subset_of_nonneg hrem_sub fun _ _ _ => abs_nonneg _
    exact (abs_le.1 h1).1
  have hG_bd := (hmain ω L (fun p hp => by have := hL_g5 p hp; omega) hω_bd
    (sortPrimaryPrimes_pairwise P) hMert_L D z hz hzD hL_z).2
  have hG_ge : sieveV ω L * (sievef (Real.log D / Real.log z) -
      C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z)) ≤ sieveGMinus ω D L := by
    unfold sieveAMinus sievePsi at hG_bd; linarith only [hG_bd]
  have hV_eq : sieveV ω L = ∏ p ∈ P, (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) := by
    rw [sieveV_sortPrimaryPrimes]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hω_p p ((sortPrimaryPrimes_mem P).2 hp)]
  rw [hV_eq] at hG_ge
  have hX_G := mul_le_mul_of_nonneg_left hG_ge hX
  linarith only [hsift, hX_G, hrem_ge]

end

end Shanks7
