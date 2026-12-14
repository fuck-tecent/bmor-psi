import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BombieriVinogradov3
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BilinearBV
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7ChenDefs

/-!
# Bombieri-Vinogradov on `boxW w` in `𝓞 K7`, Part 5: Chen Switched Bilinear Term `shanks_bv_chen_bilinear`

This module proves `shanks_bv_chen_bilinear` on `chenPairs w z y` inside `boxW w` (`IsBalancedTP w`)
for `N(w)^(1/10) ≤ z`, `y ≤ N(w)^(9/10)`, and primary moduli up to `√(N w) / (log (N w))^B`:
1. Expresses `((chenPairs w z y).filter (fun t => P t.2)).card` as the bilinear convolution sum
   `∑ n ∈ (boxW w).filter P, (kConv α_chen β_chen n).re` where `α_chen` is the `IsChenBimoduleK y`
   indicator (`N(w)^(1/5) ≤ N(m) ≤ N(w)^(9/10)`) and `β_chen` is the prime-annulus indicator
   (`Prime k ∧ z ≤ N(k) < y`).
2. Applies `shanks_bilinear_bv` on `boxW w` with `δ = 1 / 10`, discharging the Siegel-Walfisz
   hypothesis directly via `embBox_sw_prime_annulus_nonprincipal`.
3. Bounds the non-coprime main-term discrepancy `¬ IsCoprime t.2 d` (`t ∈ chenPairs w z y`) by
   noting every prime divisor of `t.2` has norm `≥ z ≥ N(w)^(1/10)`, giving `O(N(w)^(37/40) * (log N(w))^4)`.
-/

open NumberField Finset CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

private lemma boxWXtilde_le_nrm (w : 𝓞 K7) : boxWXtilde w ≤ CMGold.nrm w := by
  unfold boxWXtilde
  refine Nat.ceil_le.2 ?_
  have hfrac : (5001 / 10000 : ℝ) ^ 3 ≤ 1 := by norm_num
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hfrac

private lemma exists_log_rpow_le_rpow_chen (P : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x → (Real.log x) ^ P ≤ x ^ s := by
  have hev := ((isLittleO_log_rpow_rpow_atTop P hs).bound zero_lt_one).and
    (Filter.eventually_ge_atTop (2 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  refine ⟨max 2 X0, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨hb, hx2⟩ := hX0 x ((le_max_right _ _).trans hx)
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hx_pos : 0 < x := by linarith
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le P),
    Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le s)] at hb
  exact hb

private lemma nrm_eq_of_prime_dvd_prime {p q : 𝓞 K7} (hp : Prime p) (hq : Prime q) (hd : p ∣ q) :
    CMGold.nrm p = CMGold.nrm q := by
  rcases hd with ⟨c, hc⟩
  have hcu : IsUnit c := (hq.irreducible.isUnit_or_isUnit hc).resolve_left hp.not_isUnit
  rw [hc, CMGold.nrm_mul, (isUnit_iff_nrm_eq_one c).1 hcu, mul_one]

set_option maxHeartbeats 1200000 in
/-- Non-coprime pairs `t ∈ chenPairs w z y` (`¬ IsCoprime t.2 d`) share a prime factor of norm `≥ z`
with `d`, contributing `O((N(w) / z + N(w)^(2/3)) * N(w)^(1/40) * (log Q + 1)^4)`. -/
private lemma chenPairs_noncoprime_bv_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {w : 𝓞 K7}, IsBalancedTP w → 2 ≤ CMGold.nrm w →
      ∀ {Q z y : ℕ}, 1 ≤ Q → 1 ≤ z → z < y →
        ∑ d ∈ kPrimaryBall Q,
            (((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ) ≤
          C * ((CMGold.nrm w : ℝ) / (z : ℝ) + (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ))) *
            (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) * (Real.log (Q : ℝ) + 1) ^ 4 := by
  obtain ⟨C_τ, hC_τ1, htau⟩ := kTau_le_rpow (1 / (40 : ℝ)) (by norm_num)
  have hC_τ : 0 < C_τ := zero_lt_one.trans_le hC_τ1
  have hcmin := cmin7_pos
  have hcmax : 0 < cmax7 := zero_lt_one.trans_le one_le_cmax7
  have hkb := kBallConst_pos
  let C_w : ℝ := ((2 / 10000 : ℝ) * cmax7) / cmin7
  let C_box : ℝ := 1 + 500 * (2 + C_w ^ 2)
  let C_tot : ℝ := C_box * C_τ * (2 * kBallConst) ^ 4
  refine ⟨C_tot, by dsimp [C_tot, C_box, C_w]; positivity, ?_⟩
  intro w hw hnw2 Q z y hQ hz1 hzy
  let Xw : ℝ := (CMGold.nrm w : ℝ)
  have hXw_ge2 : (2 : ℝ) ≤ Xw := by dsimp [Xw]; exact_mod_cast hnw2
  have hXw_pos : 0 < Xw := by linarith
  let S : ℝ := Xw ^ (1 / (3 : ℝ))
  have hS2 : S ^ 2 = Xw ^ (2 / (3 : ℝ)) := by
    dsimp [S]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXw_pos.le]; norm_num
  have hS2_ge1 : (1 : ℝ) ≤ Xw ^ (2 / (3 : ℝ)) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  -- Step 1: Bound `((boxW w).filter (fun n => p ∣ n)).card` for `IsPrimary p` with `z ≤ nrm p`
  have hcard_p_dvd : ∀ p : 𝓞 K7, IsPrimary p → z ≤ CMGold.nrm p →
      (((boxW w).filter (fun n => p ∣ n)).card : ℝ) ≤
        C_box * (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ))) := by
    intro p hpp hzp
    have hp_pos : ∀ v, 0 < realVal p v := realVal_pos_of_isPrimary hpp
    have hp0 : p ≠ 0 := isPrimary_ne_zero hpp
    have hnp_pos : (0 : ℝ) < (CMGold.nrm p : ℝ) := by exact_mod_cast (nrm_pos_iff p).2 hp0
    have hbij : ((boxW w).filter (fun n => p ∣ n)).card = (rescaledBoxW w p).card := by
      symm
      refine Finset.card_bij (fun l _ => p * l) ?_ ?_ ?_
      · intro l hl
        exact Finset.mem_filter.2 ⟨(mem_rescaledBoxW_iff hp_pos).1 hl, dvd_mul_right p l⟩
      · intro l1 _ l2 _ heq; exact mul_left_cancel₀ hp0 heq
      · intro n hn
        rcases Finset.mem_filter.1 hn with ⟨hnB, hpn⟩
        refine ⟨kDiv n p, (mem_rescaledBoxW_iff hp_pos).2 ?_, mul_kDiv hpn⟩
        rwa [mul_kDiv hpn]
    rw [hbij]
    let S_p : ℝ := C_w * S / (CMGold.nrm p : ℝ) ^ (1 / (3 : ℝ))
    have hSp_nn : 0 ≤ S_p := by dsimp [S_p, C_w]; positivity
    have hLU_p : ∀ v,
        boxWLo w v / realVal p v ≤ boxWHi w v / realVal p v ∧
          boxWHi w v / realVal p v - boxWLo w v / realVal p v ≤ S_p := by
      intro v
      have hsub : boxWHi w v / realVal p v - boxWLo w v / realVal p v =
          (boxWHi w v - boxWLo w v) / realVal p v := by field_simp [(hp_pos v).ne']
      refine ⟨div_le_div_of_nonneg_right (boxW_coord_bounds hw v).2.1 (hp_pos v).le, ?_⟩
      rw [hsub]
      have hw_diff : boxWHi w v - boxWLo w v ≤ ((2 / 10000 : ℝ) * cmax7) * S := by
        have h1 := (hw.2 v).2
        unfold boxWHi boxWLo; nlinarith
      have hp_lo := (realVal_bounds_of_isPrimary hpp v).1
      calc (boxWHi w v - boxWLo w v) / realVal p v
          ≤ (((2 / 10000 : ℝ) * cmax7) * S) / (cmin7 * (CMGold.nrm p : ℝ) ^ (1 / (3 : ℝ))) :=
            div_le_div₀ (by positivity) hw_diff (by positivity) hp_lo
        _ = S_p := by dsimp [S_p, C_w]; rw [← div_div]; ring
    have happ := (abs_le.1 (card_embBox_approx hSp_nn hLU_p)).2
    have hvol_p :
        (∏ v : InfinitePlace K7, (boxWHi w v / realVal p v - boxWLo w v / realVal p v)) / 7 ≤
          Xw / (z : ℝ) := by
      have hsub : ∀ v, boxWHi w v / realVal p v - boxWLo w v / realVal p v =
          (boxWHi w v - boxWLo w v) / realVal p v := fun v => by field_simp [(hp_pos v).ne']
      simp_rw [hsub, Finset.prod_div_distrib, prod_realVal_of_pos hp_pos,
        prod_boxW_width hw.1, div_div]
      have h1 : ((2 / 10000 : ℝ) ^ 3 * Xw) / ((CMGold.nrm p : ℝ) * 7) ≤ Xw / (CMGold.nrm p : ℝ) := by
        have hfrac : (2 / 10000 : ℝ) ^ 3 ≤ 7 := by norm_num
        rw [div_le_div_iff₀ (by positivity) hnp_pos]
        nlinarith [hXw_pos.le, hnp_pos.le, hfrac]
      have hzp_r : (z : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast hzp
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
      exact h1.trans (div_le_div_of_nonneg_left hXw_pos.le hz_pos hzp_r)
    have hSp_sq : 500 * (1 + S_p ^ 2) ≤ 500 * (2 + C_w ^ 2) * Xw ^ (2 / (3 : ℝ)) := by
      have h1 : S_p ^ 2 ≤ C_w ^ 2 * S ^ 2 := by
        dsimp [S_p]
        rw [div_pow, mul_pow]
        refine div_le_self (by positivity) (one_le_pow₀ ?_)
        exact Real.one_le_rpow (by exact_mod_cast (nrm_pos_iff p).2 hp0) (by norm_num)
      rw [hS2] at h1
      nlinarith [h1, hS2_ge1, sq_nonneg C_w]
    have hXz_nn : 0 ≤ Xw / (z : ℝ) := by positivity
    unfold rescaledBoxW
    dsimp [C_box]
    nlinarith only [happ, hvol_p, hSp_sq, hXz_nn, hS2_ge1, sq_nonneg C_w]
  -- Step 2: For each `d ∈ kPrimaryBall Q`, bound non-coprime `chenPairs`
  have hper_d : ∀ d ∈ kPrimaryBall Q,
      (((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ) ≤
        (C_box * C_τ) * (kTau d : ℝ) *
          (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ))) * Xw ^ (1 / (40 : ℝ)) := by
    intro d hd
    have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hd).1
    -- Every `t ∈ chenPairs w z y` with `¬ IsCoprime t.2 d` has `t.1 ∈ kDivisors t.2` and
    -- `∃ p ∈ (kPrimeFactors d).filter (z ≤ nrm ·), p ∣ t.2`
    let P_d := (kPrimeFactors d).filter (fun p => z ≤ CMGold.nrm p)
    have hcov :
        (chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d) ⊆
          P_d.biUnion (fun p =>
            ((boxW w).filter (fun n => p ∣ n)).biUnion (fun n =>
              (kDivisors n).image (fun m => (m, n)))) := by
      intro t ht
      rcases Finset.mem_filter.1 ht with ⟨htC, hnot_cop⟩
      unfold chenPairs at htC
      rcases Finset.mem_filter.1 htC with ⟨htP, hchen_m, k, hpk, hzk, _hky, htn⟩
      rcases Finset.mem_product.1 htP with ⟨hmB, hnB⟩
      have hpm : IsPrimary t.1 := (mem_kPrimaryBall.1 hmB).1
      have hn0 : t.2 ≠ 0 := by
        intro h0
        obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
        have hpos := boxW_pos hw.1 hnB v0
        rw [h0] at hpos; simp at hpos
      have hm_div : t.1 ∈ kDivisors t.2 := mem_kDivisors.2 ⟨hn0, hpm, ⟨k, htn⟩⟩
      have hnot_kcop : ¬ kCoprime t.2 d :=
        mt (kCoprime_iff_isCoprime hn0 hd0).1 hnot_cop
      unfold kCoprime at hnot_kcop
      have hnot_disj : ¬ Disjoint (kPrimeFactors t.2) (kPrimeFactors d) :=
        fun h => hnot_kcop ⟨hn0, hd0, h⟩
      rw [Finset.not_disjoint_iff] at hnot_disj
      obtain ⟨p, hpn, hpd⟩ := hnot_disj
      rcases mem_kPrimeFactors.1 hpn with ⟨_, hpp, hp_dvd_n⟩
      -- Show `z ≤ CMGold.nrm p` from `t.2 = t.1 * k` and `t.1 = primary (q₂ * q₃)`
      have hzp : z ≤ CMGold.nrm p := by
        rcases hchen_m with ⟨_, q₂, q₃, hq₂, hq₃, hyq₂, hq₂q₃, hm_eq⟩
        have hdvd_prod : p ∣ (q₂ * q₃) * k := by
          have hass : Associated t.1 (q₂ * q₃) := hm_eq ▸ primary_associated (q₂ * q₃)
          have hass_mk : Associated t.2 ((q₂ * q₃) * k) := htn ▸ hass.mul_right k
          exact hp_dvd_n.trans hass_mk.dvd
        rcases hpp.2.dvd_or_dvd hdvd_prod with hp_q23 | hp_k
        · rcases hpp.2.dvd_or_dvd hp_q23 with hp_q2 | hp_q3
          · rw [nrm_eq_of_prime_dvd_prime hpp.2 hq₂.2 hp_q2]
            exact hzy.le.trans hyq₂
          · rw [nrm_eq_of_prime_dvd_prime hpp.2 hq₃.2 hp_q3]
            exact (hzy.le.trans hyq₂).trans hq₂q₃
        · rw [nrm_eq_of_prime_dvd_prime hpp.2 hpk hp_k]
          exact hzk
      refine Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hpd, hzp⟩, ?_⟩
      refine Finset.mem_biUnion.2 ⟨t.2, Finset.mem_filter.2 ⟨hnB, hp_dvd_n⟩, ?_⟩
      exact Finset.mem_image.2 ⟨t.1, hm_div, Prod.ext rfl rfl⟩
    have htau_n : ∀ n ∈ boxW w, ((kDivisors n).card : ℝ) ≤ C_τ * Xw ^ (1 / (40 : ℝ)) := by
      intro n hn
      have hn0 : n ≠ 0 := by
        intro h0
        obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
        have hpos := boxW_pos hw.1 hn v0
        rw [h0] at hpos; simp at hpos
      have hn_le : (CMGold.nrm n : ℝ) ≤ Xw :=
        Nat.cast_le.2 ((boxW_nrm_bounds hw.1 hn).2.trans (boxWXtilde_le_nrm w))
      change (kTau n : ℝ) ≤ _
      exact (htau n hn0).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le (by norm_num))
          hC_τ.le)
    have hPd_le : (P_d.card : ℝ) ≤ (kTau d : ℝ) := by
      dsimp [P_d]
      unfold kTau kPrimeFactors
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
    have hnat_le :
        ((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card ≤
          ∑ p ∈ P_d, ∑ n ∈ (boxW w).filter (fun n => p ∣ n), (kDivisors n).card := by
      refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun p _ => Finset.card_biUnion_le.trans ?_
      exact Finset.sum_le_sum fun n _ => Finset.card_image_le
    calc (((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ)
        ≤ ∑ p ∈ P_d, ∑ n ∈ (boxW w).filter (fun n => p ∣ n), ((kDivisors n).card : ℝ) := by
          exact_mod_cast hnat_le
      _ ≤ ∑ p ∈ P_d,
            (((boxW w).filter (fun n => p ∣ n)).card : ℝ) * (C_τ * Xw ^ (1 / (40 : ℝ))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          calc ∑ n ∈ (boxW w).filter (fun n => p ∣ n), ((kDivisors n).card : ℝ)
              ≤ ∑ _n ∈ (boxW w).filter (fun n => p ∣ n), (C_τ * Xw ^ (1 / (40 : ℝ))) :=
                Finset.sum_le_sum fun n hn => htau_n n (Finset.mem_filter.1 hn).1
            _ = (((boxW w).filter (fun n => p ∣ n)).card : ℝ) * (C_τ * Xw ^ (1 / (40 : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _p ∈ P_d,
            (C_box * (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ)))) * (C_τ * Xw ^ (1 / (40 : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_filter.1 hp with ⟨hpd, hzp⟩
          exact mul_le_mul_of_nonneg_right
            (hcard_p_dvd p (mem_kPrimeFactors.1 hpd).2.1.1 hzp) (by positivity)
      _ = (P_d.card : ℝ) *
            ((C_box * (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ)))) * (C_τ * Xw ^ (1 / (40 : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (kTau d : ℝ) *
            ((C_box * (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ)))) * (C_τ * Xw ^ (1 / (40 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hPd_le (by dsimp [C_box]; positivity)
      _ = (C_box * C_τ) * (kTau d : ℝ) *
            (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ))) * Xw ^ (1 / (40 : ℝ)) := by ring
  -- Step 3: Divide by `kPhi d` and sum over `d ∈ kPrimaryBall Q`
  have hsum_d_tau :
      ∑ d ∈ kPrimaryBall Q, (kTau d : ℝ) / (kPhi d : ℝ) ≤
        (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 4 := by
    have hle : ∑ d ∈ kPrimaryBall Q, (kTau d : ℝ) / (kPhi d : ℝ) ≤
        ∑ d ∈ kPrimaryBall Q, ((kTau d : ℝ) ^ 2) / (CMGold.nrm d : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hd).1
      have hn0 : (0 : ℝ) < (CMGold.nrm d : ℝ) := by exact_mod_cast (nrm_pos_iff d).2 hd0
      have h1 := div_le_div_of_nonneg_right (nrm_div_kPhi_le_kTau hd0) hn0.le
      have hlhs : ((CMGold.nrm d : ℝ) / (kPhi d : ℝ)) / (CMGold.nrm d : ℝ) =
          (1 : ℝ) / (kPhi d : ℝ) := by field_simp [hn0.ne']
      rw [hlhs] at h1
      calc (kTau d : ℝ) / (kPhi d : ℝ) = (kTau d : ℝ) * ((1 : ℝ) / (kPhi d : ℝ)) := by ring
        _ ≤ (kTau d : ℝ) * ((kTau d : ℝ) / (CMGold.nrm d : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = ((kTau d : ℝ) ^ 2) / (CMGold.nrm d : ℝ) := by ring
    exact hle.trans (sum_kTau_pow_div_nrm_le 2 hQ)
  calc ∑ d ∈ kPrimaryBall Q,
          (((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ)
      ≤ ∑ d ∈ kPrimaryBall Q,
          ((C_box * C_τ) * (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ))) * Xw ^ (1 / (40 : ℝ))) *
            ((kTau d : ℝ) / (kPhi d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hphi_pos : (0 : ℝ) < (kPhi d : ℝ) :=
          by exact_mod_cast kPhi_pos (isPrimary_ne_zero (mem_kPrimaryBall.1 hd).1)
        have h := div_le_div_of_nonneg_right (hper_d d hd) hphi_pos.le
        exact h.trans_eq (by ring)
    _ = ((C_box * C_τ) * (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ))) * Xw ^ (1 / (40 : ℝ))) *
          ∑ d ∈ kPrimaryBall Q, (kTau d : ℝ) / (kPhi d : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((C_box * C_τ) * (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ))) * Xw ^ (1 / (40 : ℝ))) *
          (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 4 :=
        mul_le_mul_of_nonneg_left hsum_d_tau (by dsimp [C_box]; positivity)
    _ = C_tot * (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ))) *
          Xw ^ (1 / (40 : ℝ)) * (Real.log (Q : ℝ) + 1) ^ 4 := by dsimp [C_tot]; ring

set_option maxHeartbeats 2000000 in
/-- Bombieri-Vinogradov theorem for Chen's switched bilinear term `chenPairs w z y` inside `boxW w`
(`IsBalancedTP w`) for `N(w)^(1/10) ≤ z` and `y ≤ N(w)^(9/10)`. -/
theorem shanks_bv_chen_bilinear (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ w : 𝓞 K7, IsBalancedTP w → 2 ≤ CMGold.nrm w →
      ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.sqrt (CMGold.nrm w : ℝ) / (Real.log (CMGold.nrm w : ℝ)) ^ B →
      ∀ z y : ℕ, (CMGold.nrm w : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ) →
        (y : ℝ) ≤ (CMGold.nrm w : ℝ) ^ (9 / 10 : ℝ) →
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
            ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ)| ≤
          C * (CMGold.nrm w : ℝ) / (Real.log (CMGold.nrm w : ℝ)) ^ A := by
  have hcmin := cmin7_pos
  have hcmax : 0 < cmax7 := zero_lt_one.trans_le one_le_cmax7
  have hlo := c_lo_boxW_pos
  have hhi := one_le_c_hi_boxW
  have hkb := kBallConst_pos
  obtain ⟨B_bilin, E_bilin, hB_pos, hE_pos, h_bilin_gen⟩ :=
    shanks_bilinear_bv A (1 / (10 : ℝ)) c_lo_boxW c_hi_boxW 1 1
      hA (by norm_num) (by norm_num) hlo hhi le_rfl le_rfl
  let c_lo_sw : ℝ := c_lo_boxW / (2 * cmax7)
  let c_hi_sw : ℝ := max 1 (2 * c_hi_boxW / cmin7)
  have hlo_sw : 0 < c_lo_sw := by dsimp [c_lo_sw]; positivity
  have hhi_sw : 1 ≤ c_hi_sw := le_max_left 1 _
  obtain ⟨C_sw0, hC_sw0, hsw_ann⟩ :=
    embBox_sw_prime_annulus_nonprincipal hlo_sw hhi_sw E_bilin (B_bilin + 1) hE_pos (by linarith)
  let C_sw : ℝ := max 1 (C_sw0 * (10 : ℝ) ^ E_bilin)
  have hC_sw_ge1 : 1 ≤ C_sw := le_max_left 1 _
  obtain ⟨C_bilin, hC_bilin, h_bilin⟩ := h_bilin_gen C_sw hC_sw_ge1
  obtain ⟨C_nc, hC_nc, hnoncop⟩ := chenPairs_noncoprime_bv_bound
  obtain ⟨X_poly, hX_poly2, hpoly_le⟩ :=
    exists_log_rpow_le_rpow_chen (A + 4) (s := 3 / (40 : ℝ)) (by norm_num)
  let S_sw_thr : ℝ := Real.exp (10 * max 4 ((10 : ℝ) ^ B_bilin))
  let S0 : ℝ := max (max 16 (X_poly ^ (1 / (3 : ℝ)))) S_sw_thr
  have hS0_ge16 : 16 ≤ S0 := (le_max_left _ _).trans (le_max_left _ _)
  let X_max : ℝ := S0 ^ 3
  have hX_max_ge8 : 8 ≤ X_max :=
    (by norm_num : (8 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hS0_ge16 3)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let Q_max_small : ℝ := Real.sqrt X_max / (Real.log (2 : ℝ)) ^ B_bilin
  let C_small : ℝ :=
    (kBallConst * Q_max_small) * (4 * kBallConst ^ 2 * X_max ^ 2) * (Real.log X_max) ^ A / 2 + 1
  have hC_small_pos : 0 < C_small := by
    dsimp [C_small, Q_max_small]
    have hlogX_pos : 0 < Real.log X_max := Real.log_pos (by linarith)
    positivity
  let C_large : ℝ := (3 : ℝ) ^ A * C_bilin + 32 * C_nc
  have hC_large_pos : 0 < C_large := by dsimp [C_large]; positivity
  refine ⟨B_bilin, max C_small C_large, hB_pos, hC_small_pos.trans_le (le_max_left _ _), ?_⟩
  intro w hw hnw2 Q hQ hQ_le z y hz_lo _hy_hi
  let Xw : ℝ := (CMGold.nrm w : ℝ)
  have hXw_ge2 : (2 : ℝ) ≤ Xw := by dsimp [Xw]; exact_mod_cast hnw2
  have hXw_pos : 0 < Xw := by linarith
  have hlogX_pos : 0 < Real.log Xw := Real.log_pos (by linarith)
  have hdenA_pos : 0 < (Real.log Xw) ^ A := Real.rpow_pos_of_pos hlogX_pos A
  -- Degenerate case `y ≤ z`: `chenPairs w z y = ∅`
  by_cases hzy : z < y
  · have hz1 : 1 ≤ z := by
      have h1 : (1 : ℝ) ≤ Xw ^ (1 / (10 : ℝ)) := Real.one_le_rpow (by linarith) (by norm_num)
      have h2 : (1 : ℝ) ≤ (z : ℝ) := h1.trans hz_lo
      exact_mod_cast h2
    let S : ℝ := Xw ^ (1 / (3 : ℝ))
    have hS3 : S ^ 3 = Xw := cube_rpow_one_third hXw_pos.le
    by_cases hS_small : S < S0
    · -- Small-`S` regime (`Xw ≤ X_max`)
      have hXw_le_max : Xw ≤ X_max := by
        rw [← hS3]
        exact pow_le_pow_left₀ (by positivity) hS_small.le 3
      have hlogX_ge2 : Real.log (2 : ℝ) ≤ Real.log Xw := Real.log_le_log (by norm_num) hXw_ge2
      have hlogX_le_max : Real.log Xw ≤ Real.log X_max := Real.log_le_log hXw_pos hXw_le_max
      have hQ_le_max : (Q : ℝ) ≤ Q_max_small := by
        refine hQ_le.trans ?_
        dsimp [Q_max_small]
        exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hXw_le_max)
          (Real.rpow_pos_of_pos hlog2_pos B_bilin)
          (Real.rpow_le_rpow hlog2_pos.le hlogX_ge2 hB_pos.le)
      have hchen_card : ((chenPairs w z y).card : ℝ) ≤ kBallConst ^ 2 * X_max ^ 2 := by
        have hbox_card : ((boxW w).card : ℝ) ≤ kBallConst * X_max := by
          have hinj : Set.InjOn primary (boxW w : Set (𝓞 K7)) :=
            primary_injOn_embBox
              (fun v => by have := hw.1 v; unfold boxWLo; positivity)
              (fun v => by unfold boxWLo boxWHi; linarith [hw.1 v])
          have hsub_p : (boxW w).image primary ⊆ kPrimaryBall (boxWXtilde w) := by
            intro a ha
            rcases Finset.mem_image.1 ha with ⟨n, hn, rfl⟩
            have hn0 : n ≠ 0 := by
              intro h0
              obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
              have hpos := boxW_pos hw.1 hn v0
              rw [h0] at hpos; simp at hpos
            refine mem_kPrimaryBall.2 ⟨isPrimary_primary hn0, ?_⟩
            rw [nrm_primary]
            exact (boxW_nrm_bounds hw.1 hn).2
          have hc_nat : (boxW w).card ≤ (kPrimaryBall (boxWXtilde w)).card := by
            rw [← Finset.card_image_of_injOn hinj]
            exact Finset.card_le_card hsub_p
          calc ((boxW w).card : ℝ)
              ≤ ((kPrimaryBall (boxWXtilde w)).card : ℝ) := by exact_mod_cast hc_nat
            _ ≤ kBallConst * (boxWXtilde w : ℝ) := card_kPrimaryBall_le _
            _ ≤ kBallConst * Xw :=
                mul_le_mul_of_nonneg_left (Nat.cast_le.2 (boxWXtilde_le_nrm w)) hkb.le
            _ ≤ kBallConst * X_max := mul_le_mul_of_nonneg_left hXw_le_max hkb.le
        have hball_card : ((kPrimaryBall (boxWXtilde w)).card : ℝ) ≤ kBallConst * X_max :=
          (card_kPrimaryBall_le _).trans
            (mul_le_mul_of_nonneg_left
              ((Nat.cast_le.2 (boxWXtilde_le_nrm w)).trans hXw_le_max)
              hkb.le)
        have hc_prod : (chenPairs w z y).card ≤
            (kPrimaryBall (boxWXtilde w)).card * (boxW w).card := by
          unfold chenPairs
          rw [← Finset.card_product]
          exact Finset.card_filter_le _ _
        calc ((chenPairs w z y).card : ℝ)
            ≤ ((kPrimaryBall (boxWXtilde w)).card : ℝ) * ((boxW w).card : ℝ) := by
              exact_mod_cast hc_prod
          _ ≤ (kBallConst * X_max) * (kBallConst * X_max) :=
              mul_le_mul hball_card hbox_card (Nat.cast_nonneg _) (by positivity)
          _ = kBallConst ^ 2 * X_max ^ 2 := by ring
      have hper_d : ∀ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
            ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ)| ≤
            4 * kBallConst ^ 2 * X_max ^ 2 := by
        intro d hd
        have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
        have hphi1 : (1 : ℝ) ≤ (kPhi d : ℝ) := by exact_mod_cast kPhi_pos hd0
        have hc1 : (((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) ≤
            ((chenPairs w z y).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        have hc2 : ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ) ≤ ((chenPairs w z y).card : ℝ) :=
          div_le_self (Nat.cast_nonneg _) hphi1
        have htri := abs_sub (((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ)
          (((chenPairs w z y).card : ℝ) / (kPhi d : ℝ))
        have hnn1 : 0 ≤ (((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) :=
          Nat.cast_nonneg _
        have hnn2 : 0 ≤ ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2] at htri
        have : (0 : ℝ) ≤ kBallConst ^ 2 * X_max ^ 2 := by positivity
        linarith only [htri, hc1, hc2, hchen_card, this]
      have hsum_small :
          ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
              |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
                ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ)| ≤
            (kBallConst * Q_max_small) * (4 * kBallConst ^ 2 * X_max ^ 2) := by
        calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
                |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
                  ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ)|
            ≤ ∑ _d ∈ kPrimaryBall Q, (4 * kBallConst ^ 2 * X_max ^ 2) :=
              (Finset.sum_le_sum hper_d).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity))
          _ = ((kPrimaryBall Q).card : ℝ) * (4 * kBallConst ^ 2 * X_max ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (kBallConst * (Q : ℝ)) * (4 * kBallConst ^ 2 * X_max ^ 2) :=
              mul_le_mul_of_nonneg_right (card_kPrimaryBall_le Q) (by positivity)
          _ ≤ (kBallConst * Q_max_small) * (4 * kBallConst ^ 2 * X_max ^ 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hQ_le_max hkb.le) (by positivity)
      have hpowA_le : (Real.log Xw) ^ A ≤ (Real.log X_max) ^ A :=
        Real.rpow_le_rpow hlogX_pos.le hlogX_le_max hA.le
      have hbound_small :
          (kBallConst * Q_max_small) * (4 * kBallConst ^ 2 * X_max ^ 2) ≤
            C_small * Xw / (Real.log Xw) ^ A := by
        rw [le_div_iff₀ hdenA_pos]
        have hM_nn : 0 ≤ (kBallConst * Q_max_small) * (4 * kBallConst ^ 2 * X_max ^ 2) := by
          dsimp [Q_max_small]; positivity
        calc (kBallConst * Q_max_small) * (4 * kBallConst ^ 2 * X_max ^ 2) * (Real.log Xw) ^ A
            ≤ (kBallConst * Q_max_small) * (4 * kBallConst ^ 2 * X_max ^ 2) * (Real.log X_max) ^ A :=
              mul_le_mul_of_nonneg_left hpowA_le hM_nn
          _ = (((kBallConst * Q_max_small) * (4 * kBallConst ^ 2 * X_max ^ 2) *
                (Real.log X_max) ^ A) / 2) * 2 := by ring
          _ ≤ C_small * Xw := by
              refine mul_le_mul ?_ hXw_ge2 (by norm_num) hC_small_pos.le
              dsimp [C_small]; linarith
      exact (hsum_small.trans hbound_small).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hXw_pos.le) hdenA_pos.le)
    · -- Large-`S` regime (`S0 ≤ S`)
      have hS0_le : S0 ≤ S := not_lt.1 hS_small
      have hS_ge16 : (16 : ℝ) ≤ S := hS0_ge16.trans hS0_le
      have hS_ge2 : (2 : ℝ) ≤ S := by linarith
      have hS_pos : 0 < S := by linarith
      have hS_sw_le : S_sw_thr ≤ S := (le_max_right _ _).trans hS0_le
      have hXw_poly_le : X_poly ≤ Xw := by
        have h1 : X_poly ^ (1 / (3 : ℝ)) ≤ S :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans hS0_le
        have h2 : (X_poly ^ (1 / (3 : ℝ))) ^ 3 ≤ S ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1 3
        rwa [cube_rpow_one_third (by linarith), hS3] at h2
      have hlogS_ge40 : (40 : ℝ) ≤ Real.log S := by
        have h1 : 10 * max 4 ((10 : ℝ) ^ B_bilin) ≤ Real.log S := by
          have h := Real.log_le_log (Real.exp_pos _) hS_sw_le
          rwa [Real.log_exp] at h
        have h2 : (4 : ℝ) ≤ max 4 ((10 : ℝ) ^ B_bilin) := le_max_left _ _
        linarith
      have hlogS_ge1 : 1 ≤ Real.log S := by linarith
      have hlogS_pos : 0 < Real.log S := by linarith
      have hlogX_eq : Real.log Xw = 3 * Real.log S := by
        rw [← hS3, Real.log_pow]; push_cast; rfl
      have hlogX_ge_S : Real.log S ≤ Real.log Xw := by linarith
      have hsqrt_Xw : Real.sqrt Xw = S ^ (3 / (2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← hS3, ← Real.rpow_natCast S 3, ← Real.rpow_mul hS_pos.le]
        norm_num
      have hQ_le_S : (Q : ℝ) ≤ S ^ (3 / (2 : ℝ)) / (Real.log S) ^ B_bilin := by
        rw [← hsqrt_Xw]
        exact hQ_le.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
          (Real.rpow_pos_of_pos hlogS_pos B_bilin)
          (Real.rpow_le_rpow hlogS_pos.le hlogX_ge_S hB_pos.le))
      have hQ_le_Xw : (Q : ℝ) ≤ Xw := by
        have h1 : (Q : ℝ) ≤ Real.sqrt Xw :=
          hQ_le.trans (div_le_self (Real.sqrt_nonneg _)
            (Real.one_le_rpow (hlogS_ge1.trans hlogX_ge_S) hB_pos.le))
        have h2 : Real.sqrt Xw ≤ Xw := by
          have hsq : Real.sqrt Xw * 1 ≤ Real.sqrt Xw * Real.sqrt Xw :=
            mul_le_mul_of_nonneg_left
              ((by rw [Real.one_le_sqrt]; linarith : (1 : ℝ) ≤ Real.sqrt Xw))
              (Real.sqrt_nonneg _)
          rwa [mul_one, Real.mul_self_sqrt hXw_pos.le] at hsq
        exact h1.trans h2
      -- Bilinear weights `α_chen`, `β_chen`
      let α_chen : 𝓞 K7 → ℂ := fun m =>
        if IsChenBimoduleK y m ∧ CMGold.nrm m ≤ boxWXtilde w / z then 1 else 0
      let β_chen : 𝓞 K7 → ℂ := fun k =>
        if Prime k ∧ z ≤ CMGold.nrm k ∧ CMGold.nrm k < y then 1 else 0
      -- Bijection between `(chenPairs w z y).filter (fun t => P t.2)` and `kConv α_chen β_chen`
      have hchen_eq_conv : ∀ (P : 𝓞 K7 → Prop) [DecidablePred P],
          (((chenPairs w z y).filter (fun t => P t.2)).card : ℝ) =
            ∑ n ∈ (boxW w).filter P, (kConv α_chen β_chen n).re := by
        intro P _
        let S_sigma := ((boxW w).filter P).sigma (fun n =>
          (kDivisors n).filter (fun m =>
            IsChenBimoduleK y m ∧ CMGold.nrm m ≤ boxWXtilde w / z ∧
              Prime (kDiv n m) ∧ z ≤ CMGold.nrm (kDiv n m) ∧ CMGold.nrm (kDiv n m) < y))
        have hconv_sum :
            ∑ n ∈ (boxW w).filter P, (kConv α_chen β_chen n).re = (S_sigma.card : ℝ) := by
          dsimp [S_sigma]
          rw [Finset.card_sigma, Nat.cast_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          unfold kConv
          rw [Complex.re_sum]
          have hrhs_card :
              (((kDivisors n).filter (fun m =>
                IsChenBimoduleK y m ∧ CMGold.nrm m ≤ boxWXtilde w / z ∧
                  Prime (kDiv n m) ∧ z ≤ CMGold.nrm (kDiv n m) ∧
                  CMGold.nrm (kDiv n m) < y)).card : ℝ) =
              ∑ m ∈ kDivisors n,
                if IsChenBimoduleK y m ∧ CMGold.nrm m ≤ boxWXtilde w / z ∧
                  Prime (kDiv n m) ∧ z ≤ CMGold.nrm (kDiv n m) ∧
                  CMGold.nrm (kDiv n m) < y
                then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hrhs_card]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp [α_chen, β_chen]
          by_cases h1 : IsChenBimoduleK y m ∧ CMGold.nrm m ≤ boxWXtilde w / z
          · by_cases h2 : Prime (kDiv n m) ∧ z ≤ CMGold.nrm (kDiv n m) ∧ CMGold.nrm (kDiv n m) < y
            · have hall : IsChenBimoduleK y m ∧ CMGold.nrm m ≤ boxWXtilde w / z ∧
                  Prime (kDiv n m) ∧ z ≤ CMGold.nrm (kDiv n m) ∧ CMGold.nrm (kDiv n m) < y :=
                ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2⟩
              rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hall, one_mul, Complex.one_re]
            · have hnot : ¬ (IsChenBimoduleK y m ∧ CMGold.nrm m ≤ boxWXtilde w / z ∧
                  Prime (kDiv n m) ∧ z ≤ CMGold.nrm (kDiv n m) ∧ CMGold.nrm (kDiv n m) < y) :=
                fun h => h2 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
              rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hnot, mul_zero, Complex.zero_re]
          · have hnot : ¬ (IsChenBimoduleK y m ∧ CMGold.nrm m ≤ boxWXtilde w / z ∧
                Prime (kDiv n m) ∧ z ≤ CMGold.nrm (kDiv n m) ∧ CMGold.nrm (kDiv n m) < y) :=
              fun h => h1 ⟨h.1, h.2.1⟩
            rw [ite_eq_right h1, ite_eq_right hnot, zero_mul, Complex.zero_re]
        rw [hconv_sum]
        congr 1
        refine Finset.card_bij (fun t _ => ⟨t.2, t.1⟩) ?_ ?_ ?_
        · intro t ht
          rcases Finset.mem_filter.1 ht with ⟨htC, hPt⟩
          unfold chenPairs at htC
          rcases Finset.mem_filter.1 htC with ⟨htProd, hcm, k, hpk, hzk, hky, htn⟩
          rcases Finset.mem_product.1 htProd with ⟨hmB, hnB⟩
          have hpm : IsPrimary t.1 := (mem_kPrimaryBall.1 hmB).1
          have hm0 : t.1 ≠ 0 := isPrimary_ne_zero hpm
          have hn0 : t.2 ≠ 0 := by
            intro h0
            obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
            have hpos := boxW_pos hw.1 hnB v0
            rw [h0] at hpos; simp at hpos
          have hk_eq : kDiv t.2 t.1 = k := by rw [htn, kDiv_mul_left hm0]
          have hm_le_div : CMGold.nrm t.1 ≤ boxWXtilde w / z := by
            rw [Nat.le_div_iff_mul_le hz1]
            calc CMGold.nrm t.1 * z ≤ CMGold.nrm t.1 * CMGold.nrm k := Nat.mul_le_mul_left _ hzk
              _ = CMGold.nrm t.2 := by rw [← CMGold.nrm_mul, ← htn]
              _ ≤ boxWXtilde w := (boxW_nrm_bounds hw.1 hnB).2
          refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨hnB, hPt⟩,
            Finset.mem_filter.2 ⟨mem_kDivisors.2 ⟨hn0, hpm, ⟨k, htn⟩⟩,
              hcm, hm_le_div, ?_⟩⟩
          rw [hk_eq]
          exact ⟨hpk, hzk, hky⟩
        · intro t1 _ t2 _ heq
          have h2 : t1.2 = t2.2 := congrArg Sigma.fst heq
          have h1 : t1.1 = t2.1 := by
            cases t1; cases t2
            injection heq
          exact Prod.ext h1 h2
        · intro p hp
          rcases Finset.mem_sigma.1 hp with ⟨hnP, hmF⟩
          rcases Finset.mem_filter.1 hnP with ⟨hnB, hPn⟩
          rcases Finset.mem_filter.1 hmF with ⟨hmD, hcm, _hm_div, hpk, hzk, hky⟩
          rcases mem_kDivisors.1 hmD with ⟨hn0, hpm, hmn⟩
          have hm_le : CMGold.nrm p.2 ≤ boxWXtilde w :=
            (CMGold.nrm_le_of_dvd hn0 hmn).trans (boxW_nrm_bounds hw.1 hnB).2
          refine ⟨(p.2, p.1), Finset.mem_filter.2 ⟨?_, hPn⟩, ?_⟩
          · unfold chenPairs
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2
              ⟨mem_kPrimaryBall.2 ⟨hpm, hm_le⟩, hnB⟩,
              hcm, kDiv p.1 p.2, hpk, hzk, hky, (mul_kDiv hmn).symm⟩
          · cases p; rfl
      -- Hypotheses of `shanks_bilinear_bv` on `boxW w`
      have hLU_boxW : ∀ v, c_lo_boxW * S ≤ boxWLo w v ∧ boxWLo w v ≤ boxWHi w v ∧
          boxWHi w v ≤ (3 / 2 : ℝ) * boxWLo w v ∧ boxWHi w v ≤ c_hi_boxW * S := fun v => by
        obtain ⟨h1, h2, h3, h4⟩ := boxW_coord_bounds hw v
        have h0 : 0 < boxWLo w v := (mul_pos hlo hS_pos).trans_le h1
        exact ⟨h1, h2, by linarith, h4⟩
      have hα_bd : ∀ m, ‖α_chen m‖ ≤ 1 * (kTau m : ℝ) := by
        intro m; dsimp [α_chen]; rw [one_mul]
        by_cases hc : IsChenBimoduleK y m ∧ CMGold.nrm m ≤ boxWXtilde w / z
        · rw [ite_eq_left hc, norm_one]
          have hm0 : m ≠ 0 := isPrimary_ne_zero hc.1.1
          have h1 : (1 : 𝓞 K7) ∈ kDivisors m := mem_kDivisors.2 ⟨hm0, isPrimary_one, one_dvd m⟩
          exact_mod_cast (Finset.card_pos.2 ⟨1, h1⟩ : 1 ≤ kTau m)
        · rw [ite_eq_right hc, norm_zero]; exact Nat.cast_nonneg _
      have hα_supp : ∀ m, α_chen m ≠ 0 →
          S ^ (3 * (1 / (10 : ℝ))) ≤ (CMGold.nrm m : ℝ) ∧
            (CMGold.nrm m : ℝ) ≤ S ^ (3 * (1 - 1 / (10 : ℝ))) := by
        intro m hm_ne
        dsimp [α_chen] at hm_ne
        have hcond : IsChenBimoduleK y m ∧ CMGold.nrm m ≤ boxWXtilde w / z := by
          by_contra hc; exact hm_ne (ite_eq_right hc)
        rcases hcond with ⟨⟨_, q₂, q₃, _, _, hyq₂, hq₂q₃, hm_eq⟩, hm_hi⟩
        refine ⟨?_, ?_⟩
        · have hnm_ge : z * z ≤ CMGold.nrm m := by
            rw [hm_eq, nrm_primary, CMGold.nrm_mul]
            exact Nat.mul_le_mul (hzy.le.trans hyq₂) ((hzy.le.trans hyq₂).trans hq₂q₃)
          have hS310 : S ^ (3 * (1 / (10 : ℝ))) = Xw ^ (1 / (10 : ℝ)) := by
            dsimp [S]; rw [← Real.rpow_mul hXw_pos.le]; congr 1; norm_num
          rw [hS310]
          have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
          calc Xw ^ (1 / (10 : ℝ)) ≤ (z : ℝ) := hz_lo
            _ ≤ (z : ℝ) * (z : ℝ) := le_mul_of_one_le_right (by positivity) hz_ge1
            _ ≤ (CMGold.nrm m : ℝ) := by exact_mod_cast hnm_ge
        · have hS2710 : S ^ (3 * (1 - 1 / (10 : ℝ))) = Xw ^ (9 / (10 : ℝ)) := by
            dsimp [S]; rw [← Real.rpow_mul hXw_pos.le]; congr 1; norm_num
          rw [hS2710]
          have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
          calc (CMGold.nrm m : ℝ)
              ≤ ((boxWXtilde w / z : ℕ) : ℝ) := by exact_mod_cast hm_hi
            _ ≤ (boxWXtilde w : ℝ) / (z : ℝ) := Nat.cast_div_le
            _ ≤ Xw / Xw ^ (1 / (10 : ℝ)) :=
                div_le_div₀ hXw_pos.le (Nat.cast_le.2 (boxWXtilde_le_nrm w))
                  (Real.rpow_pos_of_pos hXw_pos _) hz_lo
            _ = Xw ^ (1 : ℝ) / Xw ^ (1 / (10 : ℝ)) := by rw [Real.rpow_one]
            _ = Xw ^ (9 / (10 : ℝ)) := by rw [← Real.rpow_sub hXw_pos]; norm_num
      have hβ_bd : ∀ k, ‖β_chen k‖ ≤ 1 * (Real.log S + 1) := by
        intro k; dsimp [β_chen]; rw [one_mul]
        split_ifs
        · rw [norm_one]; linarith
        · rw [norm_zero]; linarith
      have hβ_prime : ∀ k, β_chen k ≠ 0 → Prime k := by
        intro k hk; dsimp [β_chen] at hk
        by_contra hnp
        exact hk (ite_eq_right fun h => hnp h.1)
      have hβ_sw :
          ∀ S' : ℝ, S ^ (1 / (10 : ℝ)) ≤ S' → S' ≤ S → ∀ L' U' : InfinitePlace K7 → ℝ,
            (∀ v, c_lo_boxW / (2 * cmax7) * S' ≤ L' v ∧ L' v ≤ U' v ∧ U' v < 2 * L' v ∧
              U' v ≤ (2 * c_hi_boxW / cmin7) * S') →
            ∀ c : 𝓞 K7, c ≠ 0 → (CMGold.nrm c : ℝ) ≤ (Real.log S) ^ B_bilin →
            ∀ χ : CMGold.QChar c, χ ≠ 1 →
              ‖∑ k ∈ embBox L' U', β_chen k * CMGold.qCharEval χ k‖ ≤
                C_sw * S' ^ 3 / (Real.log S) ^ E_bilin := by
        intro S' hS'_lo _hS'_hi L' U' hLU' c hc0 hc_le χ hχ
        have hS10_pos : 0 < S ^ (1 / (10 : ℝ)) := Real.rpow_pos_of_pos hS_pos _
        have hlog_S10 : max 4 ((10 : ℝ) ^ B_bilin) ≤ Real.log (S ^ (1 / (10 : ℝ))) := by
          rw [Real.log_rpow hS_pos]
          have h1 : 10 * max 4 ((10 : ℝ) ^ B_bilin) ≤ Real.log S := by
            have h := Real.log_le_log (Real.exp_pos _) hS_sw_le
            rwa [Real.log_exp] at h
          linarith
        have hlogS'_ge : max 4 ((10 : ℝ) ^ B_bilin) ≤ Real.log S' :=
          hlog_S10.trans (Real.log_le_log hS10_pos hS'_lo)
        have hS'_ge2 : 2 ≤ S' := by
          have h4 : (4 : ℝ) ≤ Real.log S' := (le_max_left _ _).trans hlogS'_ge
          have hexp2 : (2 : ℝ) ≤ Real.exp 4 := by
            have := Real.add_one_le_exp (4 : ℝ); linarith
          have hS'_pos : 0 < S' := hS10_pos.trans_le hS'_lo
          have hexp_le : Real.exp 4 ≤ S' := by
            rw [← Real.exp_log hS'_pos]
            exact Real.exp_le_exp.2 h4
          exact hexp2.trans hexp_le
        have hlogS'_pos : 0 < Real.log S' :=
          (by norm_num : (0 : ℝ) < 4).trans_le ((le_max_left _ _).trans hlogS'_ge)
        have hlogS'_ge_10 : (1 / 10 : ℝ) * Real.log S ≤ Real.log S' := by
          have h := Real.log_le_log hS10_pos hS'_lo
          rwa [Real.log_rpow hS_pos] at h
        have hc_le_S' : (CMGold.nrm c : ℝ) ≤ (Real.log S') ^ (B_bilin + 1) := by
          have h1 : (Real.log S) ^ B_bilin ≤ (10 * Real.log S') ^ B_bilin :=
            Real.rpow_le_rpow hlogS_pos.le (by linarith only [hlogS'_ge_10]) hB_pos.le
          rw [Real.mul_rpow (by norm_num) hlogS'_pos.le] at h1
          have h2 : (10 : ℝ) ^ B_bilin ≤ Real.log S' := (le_max_right _ _).trans hlogS'_ge
          calc (CMGold.nrm c : ℝ)
              ≤ (Real.log S) ^ B_bilin := hc_le
            _ ≤ (10 : ℝ) ^ B_bilin * (Real.log S') ^ B_bilin := h1
            _ ≤ Real.log S' * (Real.log S') ^ B_bilin :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = (Real.log S') ^ (B_bilin + 1) := by
                have h1r : Real.log S' * (Real.log S') ^ B_bilin =
                    (Real.log S') ^ (1 : ℝ) * (Real.log S') ^ B_bilin := by
                  rw [Real.rpow_one]
                rw [h1r, ← Real.rpow_add hlogS'_pos]
                congr 1; ring
        have hLU'_sw : ∀ v, c_lo_sw * S' ≤ L' v ∧ L' v ≤ U' v ∧ U' v ≤ c_hi_sw * S' := fun v =>
          ⟨(hLU' v).1, (hLU' v).2.1,
            (hLU' v).2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by linarith))⟩
        have hsum_filt :
            ∑ k ∈ embBox L' U', β_chen k * CMGold.qCharEval χ k =
              ∑ k ∈ (embBox L' U').filter
                (fun k => Prime k ∧ z ≤ CMGold.nrm k ∧ CMGold.nrm k < y),
                CMGold.qCharEval χ k := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [β_chen]
          split_ifs <;> simp
        rw [hsum_filt]
        have hsw_val := hsw_ann hS'_ge2 hLU'_sw z y hc0 hc_le_S' χ hχ
        have hlog_pow_E : (Real.log S / 10) ^ E_bilin ≤ (Real.log S') ^ E_bilin :=
          Real.rpow_le_rpow (by positivity) (by linarith only [hlogS'_ge_10]) hE_pos.le
        calc ‖∑ k ∈ (embBox L' U').filter
                (fun k => Prime k ∧ z ≤ CMGold.nrm k ∧ CMGold.nrm k < y),
                CMGold.qCharEval χ k‖
            ≤ C_sw0 * S' ^ 3 / (Real.log S') ^ E_bilin := hsw_val
          _ ≤ C_sw0 * S' ^ 3 / (Real.log S / 10) ^ E_bilin :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_pow_E
          _ = (C_sw0 * (10 : ℝ) ^ E_bilin) * S' ^ 3 / (Real.log S) ^ E_bilin := by
              rw [Real.div_rpow hlogS_pos.le (by norm_num), div_div_eq_mul_div]
              ring
          _ ≤ C_sw * S' ^ 3 / (Real.log S) ^ E_bilin :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)) (by positivity)
      -- Apply `shanks_bilinear_bv` on `boxW w`
      have hbilin_res := h_bilin S hS_ge2 (boxWLo w) (boxWHi w) hLU_boxW Q hQ hQ_le_S
        α_chen β_chen hα_bd hα_supp hβ_bd hβ_prime hβ_sw w
      rw [hS3] at hbilin_res
      have hbilin_Xw :
          ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
              |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
                (((chenPairs w z y).filter (fun t => IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ)| ≤
            ((3 : ℝ) ^ A * C_bilin) * Xw / (Real.log Xw) ^ A := by
        have hstep1 :
            ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
                |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
                  (((chenPairs w z y).filter (fun t => IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ)| ≤
              C_bilin * Xw / (Real.log S) ^ A := by
          refine (Finset.sum_le_sum fun d _ => ?_).trans hbilin_res
          rw [hchen_eq_conv (fun n => d ∣ w - n), hchen_eq_conv (fun n => IsCoprime n d)]
          have hfilt_d : (embBox (boxWLo w) (boxWHi w)).filter
              (fun x => CMGold.qModMk d x = CMGold.qModMk d w) =
              (boxW w).filter (fun n => d ∣ w - n) := by
            ext n; simp only [boxW, Finset.mem_filter, eq_comm, CMGold.qModMk_eq_iff]
          have hre_eq :
              (kBilinCong (boxWLo w) (boxWHi w) α_chen β_chen d w -
                kBilinMain (boxWLo w) (boxWHi w) α_chen β_chen d).re =
              (∑ n ∈ (boxW w).filter (fun n => d ∣ w - n), (kConv α_chen β_chen n).re) -
                (∑ n ∈ (boxW w).filter (fun n => IsCoprime n d), (kConv α_chen β_chen n).re) /
                  (kPhi d : ℝ) := by
            unfold kBilinCong kBilinMain
            rw [hfilt_d, Complex.sub_re, Complex.re_sum]
            have hcast : (1 / (kPhi d : ℂ)) = (((1 : ℝ) / (kPhi d : ℝ) : ℝ) : ℂ) := by
              push_cast; rfl
            rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.re_sum]
            unfold boxW; ring
          rw [← hre_eq]
          exact Complex.abs_re_le_norm _
        refine hstep1.trans (le_of_eq ?_)
        have hlogA_eq : (Real.log Xw) ^ A = (3 : ℝ) ^ A * (Real.log S) ^ A := by
          rw [hlogX_eq, Real.mul_rpow (by norm_num) hlogS_pos.le]
        rw [hlogA_eq,
          show ((3 : ℝ) ^ A * C_bilin) * Xw = (3 : ℝ) ^ A * (C_bilin * Xw) by ring,
          mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) A).ne']
      -- Non-coprime contribution
      have hnc_Xw :
          ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
              (((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ) ≤
            (32 * C_nc) * Xw / (Real.log Xw) ^ A := by
        have h1 := (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun d => IsCoprime w d) (kPrimaryBall Q))
          (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
          (hnoncop hw hnw2 hQ hz1 hzy)
        have hXz : Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ)) ≤ 2 * Xw ^ (9 / (10 : ℝ)) := by
          have ha : Xw / (z : ℝ) ≤ Xw ^ (9 / (10 : ℝ)) := by
            calc Xw / (z : ℝ) ≤ Xw / Xw ^ (1 / (10 : ℝ)) :=
                  div_le_div_of_nonneg_left hXw_pos.le (Real.rpow_pos_of_pos hXw_pos _) hz_lo
              _ = Xw ^ (1 : ℝ) / Xw ^ (1 / (10 : ℝ)) := by rw [Real.rpow_one]
              _ = Xw ^ (9 / (10 : ℝ)) := by rw [← Real.rpow_sub hXw_pos]; norm_num
          have hb : Xw ^ (2 / (3 : ℝ)) ≤ Xw ^ (9 / (10 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith
        have hlogQ_Xw : (Real.log (Q : ℝ) + 1) ^ 4 ≤ 16 * (Real.log Xw) ^ 4 := by
          have hQp : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
          have hlq : Real.log (Q : ℝ) + 1 ≤ 2 * Real.log Xw := by
            have := Real.log_le_log hQp hQ_le_Xw
            have : (1 : ℝ) ≤ Real.log Xw := hlogS_ge1.trans hlogX_ge_S
            linarith
          exact (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg Q; positivity) hlq 4).trans_eq
            (by ring)
        have hpoly_Xw : (Real.log Xw) ^ 4 * (Real.log Xw) ^ A ≤ Xw ^ (3 / (40 : ℝ)) := by
          calc (Real.log Xw) ^ 4 * (Real.log Xw) ^ A
              = (Real.log Xw) ^ ((4 : ℕ) : ℝ) * (Real.log Xw) ^ A := by rw [Real.rpow_natCast]
            _ = (Real.log Xw) ^ (A + 4) := by
                rw [← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
            _ ≤ Xw ^ (3 / (40 : ℝ)) := hpoly_le Xw hXw_poly_le
        have hpow_tot : Xw ^ (9 / (10 : ℝ)) * Xw ^ (1 / (40 : ℝ)) * (Real.log Xw) ^ 4 ≤
            Xw / (Real.log Xw) ^ A := by
          rw [le_div_iff₀ hdenA_pos]
          calc Xw ^ (9 / (10 : ℝ)) * Xw ^ (1 / (40 : ℝ)) * (Real.log Xw) ^ 4 * (Real.log Xw) ^ A
              = Xw ^ (9 / (10 : ℝ)) * Xw ^ (1 / (40 : ℝ)) *
                  ((Real.log Xw) ^ 4 * (Real.log Xw) ^ A) := by ring
            _ ≤ Xw ^ (9 / (10 : ℝ)) * Xw ^ (1 / (40 : ℝ)) * Xw ^ (3 / (40 : ℝ)) :=
                mul_le_mul_of_nonneg_left hpoly_Xw (by positivity)
            _ = Xw ^ (1 : ℝ) := by
                rw [← Real.rpow_add hXw_pos, ← Real.rpow_add hXw_pos]; congr 1; norm_num
            _ = Xw := Real.rpow_one Xw
        calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
                (((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ)
            ≤ C_nc * (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ))) *
                Xw ^ (1 / (40 : ℝ)) * (Real.log (Q : ℝ) + 1) ^ 4 := h1
          _ ≤ C_nc * (2 * Xw ^ (9 / (10 : ℝ))) * Xw ^ (1 / (40 : ℝ)) * (16 * (Real.log Xw) ^ 4) := by
              have hm1 : C_nc * (Xw / (z : ℝ) + Xw ^ (2 / (3 : ℝ))) * Xw ^ (1 / (40 : ℝ)) ≤
                  C_nc * (2 * Xw ^ (9 / (10 : ℝ))) * Xw ^ (1 / (40 : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXz hC_nc.le) (by positivity)
              exact mul_le_mul hm1 hlogQ_Xw
                (by have := Real.log_natCast_nonneg Q; positivity) (by positivity)
          _ = (32 * C_nc) * (Xw ^ (9 / (10 : ℝ)) * Xw ^ (1 / (40 : ℝ)) * (Real.log Xw) ^ 4) := by ring
          _ ≤ (32 * C_nc) * (Xw / (Real.log Xw) ^ A) :=
              mul_le_mul_of_nonneg_left hpow_tot (by positivity)
          _ = (32 * C_nc) * Xw / (Real.log Xw) ^ A := by ring
      -- Combine `hbilin_Xw` and `hnc_Xw`
      have hsplit_d : ∀ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
              ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ)| ≤
            |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
                (((chenPairs w z y).filter (fun t => IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ)| +
              (((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ) := by
        intro d _
        have hcard : ((chenPairs w z y).card : ℝ) =
            (((chenPairs w z y).filter (fun t => IsCoprime t.2 d)).card : ℝ) +
              (((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ) := by
          exact_mod_cast (Finset.card_filter_add_card_filter_not
            (s := chenPairs w z y) (fun t => IsCoprime t.2 d)).symm
        rw [hcard, add_div, sub_add_eq_sub_sub]
        have h := abs_sub
          ((((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
            (((chenPairs w z y).filter (fun t => IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ))
          ((((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ))
        have hnc_nn : 0 ≤ (((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ) /
            (kPhi d : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rwa [abs_of_nonneg hnc_nn] at h
      have htot_large :
          ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
              |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
                ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ)| ≤
            C_large * Xw / (Real.log Xw) ^ A := by
        calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
                |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
                  ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ)|
            ≤ ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
                (|(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
                    (((chenPairs w z y).filter (fun t => IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ)| +
                  (((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ)) :=
              Finset.sum_le_sum hsplit_d
          _ = (∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
                |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
                  (((chenPairs w z y).filter (fun t => IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ)|) +
              (∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
                (((chenPairs w z y).filter (fun t => ¬ IsCoprime t.2 d)).card : ℝ) / (kPhi d : ℝ)) :=
              Finset.sum_add_distrib
          _ ≤ ((3 : ℝ) ^ A * C_bilin) * Xw / (Real.log Xw) ^ A +
                (32 * C_nc) * Xw / (Real.log Xw) ^ A :=
              (add_le_add hbilin_Xw hnc_Xw)
          _ = C_large * Xw / (Real.log Xw) ^ A := by dsimp [C_large]; ring
      exact htot_large.trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C_small C_large) hXw_pos.le) hdenA_pos.le)
  · -- `y ≤ z`: `chenPairs w z y = ∅`
    have hemp : chenPairs w z y = ∅ := by
      ext t
      simp only [chenPairs, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, k, _, hzk, hky, _⟩
      omega
    rw [hemp]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div, sub_self,
      abs_zero, Finset.sum_const_zero]
    exact div_nonneg
      (mul_nonneg (hC_small_pos.le.trans (le_max_left _ _)) hXw_pos.le) hdenA_pos.le

end Shanks7
end
