import Mathlib
import Main
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationHigherPowers.E


open Finset Real MeasureTheory
open SingleN2sMain
open scoped BigOperators
noncomputable section
namespace KcHP

-- @@ rep_model

lemma rep_model_norm_VS_le (X : ℕ) (θ : ℝ) (h0 : 0 < |θ|) (h1 : |θ| ≤ 1 / 2) :
    ‖VS X θ‖ ≤ 1 / (2 * |θ|) := by
  have hmul := ts_main_VS_mul X θ
  have hn1 : ‖VS X θ‖ * ‖e θ - 1‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    calc ‖e (((X : ℝ) + 1) * θ) - e θ‖ ≤ ‖e (((X : ℝ) + 1) * θ)‖ + ‖e θ‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_e, norm_e]; norm_num
  have hsq : ‖e θ - 1‖ ^ 2 = 4 * Real.sin (Real.pi * θ) ^ 2 := by
    have hc : (((‖e θ - 1‖ ^ 2 : ℝ)) : ℂ) = (((4 * Real.sin (Real.pi * θ) ^ 2 : ℝ)) : ℂ) := by
      rw [ts_main_four_sin_sq, Complex.ofReal_pow, ← Complex.mul_conj', map_sub, ← e_neg, map_one]
      have := ts_main_e_neg_mul θ
      linear_combination this
    exact_mod_cast hc
  have hsin_ge : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
    have harg_le : Real.pi * |θ| ≤ Real.pi / 2 := by nlinarith only [Real.pi_pos, h1]
    have habs_sin : |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * |θ|) := by
      rcases le_or_gt 0 θ with hge | hlt
      · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by linarith only [Real.pi_pos, abs_of_nonneg hge ▸ harg_le]))]
      · have hθneg : 0 < -θ := neg_pos.mpr hlt
        rw [abs_of_neg hlt, show Real.pi * θ = -(Real.pi * (-θ)) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by linarith only [Real.pi_pos, abs_of_neg hlt ▸ harg_le]))]
    rw [habs_sin]
    have hconc := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |θ|) harg_le
    have h2 : (2 / Real.pi) * (Real.pi * |θ|) = 2 * |θ| := by field_simp [Real.pi_ne_zero]
    rwa [h2] at hconc
  have hge : 4 * |θ| ≤ ‖e θ - 1‖ := by
    have hs2 : (2 * |θ|) ^ 2 ≤ Real.sin (Real.pi * θ) ^ 2 := by
      rw [← sq_abs (Real.sin _)]
      exact pow_le_pow_left₀ (by positivity) hsin_ge 2
    by_contra hlt0
    have hlt := not_le.mp hlt0
    have hn0 := norm_nonneg (e θ - 1)
    nlinarith
  have hpos : 0 < 2 * |θ| := by positivity
  rw [le_div_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left hge (norm_nonneg (VS X θ))
  nlinarith [norm_nonneg (VS X θ)]

lemma rep_model_norm_MS_le (X a q c r : ℕ) (hq : 1 ≤ q) (y : ℝ) :
    ‖MS X a q c r y‖ ≤
      (1 / (q : ℝ)) * (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * ‖VS X (y / (q : ℝ))‖ ^ 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold MS
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

lemma rep_model_S_bound {q r c R0 : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hrR : r ≤ R0) (hR0 : 2 ≤ R0)
    (hcr : Nat.Coprime c r) :
    (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * (r : ℝ) ^ 2 ≤
      12 * Real.log (q : ℝ) * (12 * Real.log (R0 : ℝ)) ^ 2 := by
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  by_cases hqr : Nat.Coprime q r
  · rw [comb_coef_sq_sum_coprime (by omega) hr hqr hcr]
    have hB : ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) ≤
        12 * Real.log (q : ℝ) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
        (fun _ _ _ => by positivity)) (sum_mu_sq_div_totient_le hq)
      have := Nat.mem_divisors.mp hu
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos this.1 (by omega), Nat.le_of_dvd (by omega) this.1⟩
    have hB0 : 0 ≤ ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hA : (ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 * (r : ℝ) ^ 2 ≤
        (12 * Real.log (R0 : ℝ)) ^ 2 := by
      by_cases hsq : Squarefree r
      · have hmu : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
        have htot : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
        have hrat := squarefree_div_totient_eq_sum hsq
        have hle : (r : ℝ) / (Nat.totient r : ℝ) ≤ 12 * Real.log (R0 : ℝ) := by
          rw [hrat]
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
            (fun _ _ _ => by positivity)) (sum_mu_sq_div_totient_le hR0)
          have := Nat.mem_divisors.mp hu
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos this.1 (by omega),
            (Nat.le_of_dvd (by omega) this.1).trans hrR⟩
        have h0 : 0 ≤ (r : ℝ) / (Nat.totient r : ℝ) := by positivity
        have : (ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 * (r : ℝ) ^ 2 =
            ((r : ℝ) / (Nat.totient r : ℝ)) ^ 2 := by rw [hmu]; field_simp
        rw [this]
        exact pow_le_pow_left₀ h0 hle 2
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          zero_mul]
        positivity
    calc (ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 *
          (∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)) * (r : ℝ) ^ 2
        = ((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 * (r : ℝ) ^ 2) *
          (∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)) := by ring
      _ ≤ (12 * Real.log (R0 : ℝ)) ^ 2 * (12 * Real.log (q : ℝ)) :=
          mul_le_mul hA hB hB0 (sq_nonneg _)
      _ = 12 * Real.log (q : ℝ) * (12 * Real.log (R0 : ℝ)) ^ 2 := by ring
  · have h0 : ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [combCoef_eq_zero_of_not_coprime (by omega) hr hcr hqr j]; ring
    rw [h0, zero_mul]
    positivity

lemma rep_model_MS_sup {X a q c r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) {K y : ℝ} (hK : 0 < K)
    (hy1 : 1 / (2 * (r : ℝ) * K) ≤ |y|) (hy2 : |y| ≤ 1) :
    ‖MS X a q c r y‖ ≤
      (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * (q : ℝ) * (r : ℝ) ^ 2 * K ^ 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hy0 : 0 < |y| := lt_of_lt_of_le (by positivity) hy1
  have hS0 : 0 ≤ ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have habs : |y / (q : ℝ)| = |y| / (q : ℝ) := by rw [abs_div, abs_of_pos hqpos]
  have hθ0 : 0 < |y / (q : ℝ)| := by rw [habs]; positivity
  have hθ1 : |y / (q : ℝ)| ≤ 1 / 2 := by
    rw [habs, div_le_iff₀ hqpos]; linarith
  have hV := rep_model_norm_VS_le X (y / (q : ℝ)) hθ0 hθ1
  have hV2 : ‖VS X (y / (q : ℝ))‖ ≤ (q : ℝ) * (r : ℝ) * K := by
    refine hV.trans ?_
    rw [habs, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ 2 * (r : ℝ) * K * |y| := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ) * K)).mp hy1
      linarith
    have : (q : ℝ) * (r : ℝ) * K * (2 * (|y| / (q : ℝ))) = 2 * (r : ℝ) * K * |y| := by
      field_simp
    rw [this]; exact h1
  have hV3 : ‖VS X (y / (q : ℝ))‖ ^ 2 ≤ ((q : ℝ) * (r : ℝ) * K) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hV2 2
  refine (rep_model_norm_MS_le X a q c r (by omega) y).trans ?_
  calc (1 / (q : ℝ)) * (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * ‖VS X (y / (q : ℝ))‖ ^ 2
      ≤ (1 / (q : ℝ)) * (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * ((q : ℝ) * (r : ℝ) * K) ^ 2 :=
        mul_le_mul_of_nonneg_left hV3 (by positivity)
    _ = (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * (q : ℝ) * (r : ℝ) ^ 2 * K ^ 2 := by
        field_simp

lemma rep_model_VS_periodic (X : ℕ) : Function.Periodic (fun θ : ℝ => ‖VS X θ‖ ^ 2) 1 := by
  intro θ
  simp only
  unfold VS
  congr 2
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_add, mul_one, show (n : ℝ) * θ + (n : ℝ) = (n : ℝ) * θ + ((n : ℤ) : ℝ) by push_cast; rfl,
    e_periodic]

lemma rep_model_integral_MS {X a q c r : ℕ} (hq : 2 ≤ q) (s wL wR : ℝ) (hw : wL ≤ wR)
    (hlen : wR - wL ≤ 1) :
    ∫ β in wL..wR, ‖MS X a q c r (β - s)‖ ≤
      (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * (X : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  set S := ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hVc : Continuous (fun θ : ℝ => ‖VS X θ‖ ^ 2) := (ts_fourier_continuous_VS X).norm.pow 2
  have hstep1 : ∫ β in wL..wR, ‖MS X a q c r (β - s)‖ ≤
      ∫ β in wL..wR, (1 / (q : ℝ)) * S * ‖VS X (β / (q : ℝ) - s / (q : ℝ))‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hw ?_ ?_ fun β _ => ?_
    · exact ((ts_fourier_continuous_MS X a q c r).comp (continuous_id.sub continuous_const)).norm.intervalIntegrable _ _
    · exact (continuous_const.mul (hVc.comp ((continuous_id.div_const _).sub continuous_const))).intervalIntegrable _ _
    · have := rep_model_norm_MS_le X a q c r (by omega) (β - s)
      rw [sub_div] at this
      exact this
  have hstep2 : ∫ β in wL..wR, (1 / (q : ℝ)) * S * ‖VS X (β / (q : ℝ) - s / (q : ℝ))‖ ^ 2 =
      (1 / (q : ℝ)) * S * ((q : ℝ) * ∫ θ in wL / (q : ℝ) - s / (q : ℝ)..wR / (q : ℝ) - s / (q : ℝ),
        ‖VS X θ‖ ^ 2) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have := intervalIntegral.integral_comp_div_sub (fun θ : ℝ => ‖VS X θ‖ ^ 2) (a := wL) (b := wR)
      hqpos.ne' (s / (q : ℝ))
    rw [this, smul_eq_mul]
  set A := wL / (q : ℝ) - s / (q : ℝ)
  set B := wR / (q : ℝ) - s / (q : ℝ)
  have hAB : A ≤ B := by
    simp only [A, B]; have := div_le_div_of_nonneg_right hw hqpos.le; linarith
  have hBA : B ≤ A + 1 := by
    simp only [A, B]
    have : wR / (q : ℝ) - wL / (q : ℝ) ≤ 1 := by
      rw [← sub_div, div_le_one hqpos]; linarith
    linarith
  have hmono : ∫ θ in A..B, ‖VS X θ‖ ^ 2 ≤ ∫ θ in A..A + 1, ‖VS X θ‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hAB hBA
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hVc.intervalIntegrable _ _)
  have hper : ∫ θ in A..A + 1, ‖VS X θ‖ ^ 2 = ∫ θ in (0 : ℝ)..1, ‖VS X θ‖ ^ 2 := by
    have h1 := (rep_model_VS_periodic X).intervalIntegral_add_eq A 0
    rw [zero_add] at h1
    exact h1
  have hfull := ts_fourier_integral_VS_sq_le X
  have hI : ∫ θ in A..B, ‖VS X θ‖ ^ 2 ≤ (X : ℝ) := by linarith
  rw [hstep2] at hstep1
  refine hstep1.trans ?_
  calc (1 / (q : ℝ)) * S * ((q : ℝ) * ∫ θ in A..B, ‖VS X θ‖ ^ 2)
      ≤ (1 / (q : ℝ)) * S * ((q : ℝ) * (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hqpos.le) (by positivity)
    _ = S * (X : ℝ) := by field_simp

lemma rep_model_cover : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (a b x : ℝ),
    L ≠ [] → (∀ t, L.head? = some t → t.2.2.1 = a) → (∀ t, L.getLast? = some t → t.2.2.2 = b) →
    L.IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1) → a ≤ x → x < b →
    ∃ t ∈ L, x ∈ Set.Ico t.2.2.1 t.2.2.2 := by
  intro L
  induction L with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons t ts ih =>
    intro a b x _ hhead hlast hchain hax hxb
    have ha : t.2.2.1 = a := hhead t rfl
    by_cases hxt : x < t.2.2.2
    · exact ⟨t, List.mem_cons_self, by rw [ha]; exact hax, hxt⟩
    · have hxt' : t.2.2.2 ≤ x := not_lt.mp hxt
      cases ts with
      | nil =>
        have hb : t.2.2.2 = b := hlast t rfl
        exact absurd (hb ▸ hxt') (not_le.mpr hxb)
      | cons t' rest =>
        have hrel := List.isChain_cons_cons.mp hchain
        obtain ⟨u, hu, hxu⟩ := ih t.2.2.2 b x (List.cons_ne_nil _ _)
          (fun w hw => by simp at hw; subst hw; exact hrel.1.symm)
          (fun w hw => hlast w (by rwa [List.getLast?_cons_cons])) hrel.2 hxt' hxb
        exact ⟨u, List.mem_cons_of_mem _ hu, hxu⟩

lemma rep_model_loc (X a q Q : ℕ) (hQ : 1 ≤ Q) (x : ℝ) :
    ∃ t ∈ fareyArcs Q, ∃ k : ℤ, x - (k : ℝ) ∈ Set.Ico t.2.2.1 t.2.2.2 ∧
      GMS X a q Q x = MS X a q t.1 t.2.1 (x - (k : ℝ) - (t.1 : ℝ) / (t.2.1 : ℝ)) := by
  have hp := fareyArcs_props hQ
  set k : ℤ := ⌊x + 1 / ((Q : ℝ) + 1)⌋ with hk
  have h1 := Int.floor_le (x + 1 / ((Q : ℝ) + 1))
  have h2 := Int.lt_floor_add_one (x + 1 / ((Q : ℝ) + 1))
  rw [← hk] at h1 h2
  obtain ⟨t, ht, hxt⟩ := rep_model_cover (fareyArcs Q) (-(1 / ((Q : ℝ) + 1))) (1 - 1 / ((Q : ℝ) + 1))
    (x - (k : ℝ)) hp.nonempty hp.head_left hp.last_right hp.chain (by linarith) (by linarith)
  refine ⟨t, ht, k, hxt, ?_⟩
  have hG : GMS X a q Q x = GMSbase X a q Q (x - (k : ℝ)) := by unfold GMS; rfl
  rw [hG, ts_fourier_GMSbase_eq_on_arc hQ ht hxt]

lemma rep_model_pw_or {α : Type*} (R : α → α → Prop) : ∀ (L : List α), L.Pairwise R →
    ∀ t ∈ L, ∀ s ∈ L, t = s ∨ R t s ∨ R s t := by
  intro L
  induction L with
  | nil => intro _ t ht; simp at ht
  | cons u us ih =>
    intro hpw t ht s hs
    have hc := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp ht with rfl | ht'
    · rcases List.mem_cons.mp hs with rfl | hs'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hc.1 s hs'))
    · rcases List.mem_cons.mp hs with rfl | hs'
      · exact Or.inr (Or.inr (hc.1 t ht'))
      · exact ih hc.2 t ht' s hs'

lemma rep_model_arc_len {Q : ℕ} (hQ : 1 ≤ Q) {t : ℕ × ℕ × ℝ × ℝ} (ht : t ∈ fareyArcs Q) :
    1 / ((Q : ℝ) * (Q : ℝ)) ≤ t.2.2.2 - t.2.2.1 := by
  have hv := (fareyArcs_props hQ).valid t ht
  have hr : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hv.1
  have hrQ : (t.2.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hv.2.1
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hlen : 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ≤ t.2.2.2 - t.2.2.1 := by
    have e1 := hv.2.2.2.2.1
    have e2 := hv.2.2.2.2.2.2.1
    have : 1 / ((t.2.1 : ℝ) * (Q : ℝ)) = 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) + 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
      field_simp; ring
    linarith
  refine le_trans ?_ hlen
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hrQ hQpos.le)

lemma rep_model_pairwise {Q : ℕ} (hQ : 1 ≤ Q) :
    (fareyArcs Q).Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) := by
  have hp := fareyArcs_props hQ
  have hpos_len : ∀ u ∈ fareyArcs Q, u.2.2.1 < u.2.2.2 := fun u hu => by
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have := rep_model_arc_len hQ hu
    have : (0 : ℝ) < 1 / ((Q : ℝ) * (Q : ℝ)) := by positivity
    linarith
  have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
      (∀ u ∈ L, u.2.2.1 < u.2.2.2) → L.IsChain (fun u v => u.2.2.2 = v.2.2.1) →
      L.Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) := by
    intro L
    induction L with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons u us ih =>
      intro hpl hc
      cases us with
      | nil => simp
      | cons v vs =>
        have hrel := List.isChain_cons_cons.mp hc
        have hpw := ih (fun w hw => hpl w (List.mem_cons_of_mem _ hw)) hrel.2
        rw [List.pairwise_cons]
        refine ⟨fun w hw => ?_, hpw⟩
        rcases List.mem_cons.mp hw with rfl | hws
        · exact le_of_eq hrel.1
        · have hvw := (List.pairwise_cons.mp hpw).1 w hws
          have hv := hpl v (List.mem_cons_of_mem _ List.mem_cons_self)
          linarith [hrel.1]
  exact haux (fareyArcs Q) hpos_len hp.chain

lemma rep_model_disj {Q : ℕ} (hQ : 1 ≤ Q) {t s : ℕ × ℕ × ℝ × ℝ} (ht : t ∈ fareyArcs Q)
    (hs : s ∈ fareyArcs Q) {k m : ℤ} (hne : ¬ (t = s ∧ k = m)) :
    t.2.2.2 + (k : ℝ) ≤ s.2.2.1 + (m : ℝ) ∨ s.2.2.2 + (m : ℝ) ≤ t.2.2.1 + (k : ℝ) := by
  have hp := fareyArcs_props hQ
  have hvt := hp.valid t ht
  have hvs := hp.valid s hs
  rcases lt_trichotomy k m with hkm | rfl | hkm
  · left
    have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
    linarith [hvt.2.2.2.2.2.2.2.2.2, hvs.2.2.2.2.2.2.2.2.1]
  · have hts : t ≠ s := fun h => hne ⟨h, rfl⟩
    rcases rep_model_pw_or _ (fareyArcs Q) (rep_model_pairwise hQ) t ht s hs with h | h | h
    · exact absurd h hts
    · left; linarith
    · right; linarith
  · right
    have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm
    linarith [hvs.2.2.2.2.2.2.2.2.2, hvt.2.2.2.2.2.2.2.2.1]

lemma rep_model_uniq {Q : ℕ} (hQ : 1 ≤ Q) {t s : ℕ × ℕ × ℝ × ℝ} (ht : t ∈ fareyArcs Q)
    (hs : s ∈ fareyArcs Q) {k m : ℤ} {x : ℝ} (hxt : x - (k : ℝ) ∈ Set.Ico t.2.2.1 t.2.2.2)
    (hxs : x - (m : ℝ) ∈ Set.Ico s.2.2.1 s.2.2.2) : t = s ∧ k = m := by
  by_contra hne
  rcases rep_model_disj hQ ht hs hne with h | h
  · linarith [hxt.2, hxs.1]
  · linarith [hxs.2, hxt.1]

lemma rep_model_core {Q : ℕ} (hQ : 1 ≤ Q) {c r : ℕ} (hr1 : 1 ≤ r) (hrQ : r ≤ Q) (hcr : c < r)
    (hcop : Nat.Coprime c r) (x : ℝ) (k : ℤ)
    (hx : |x - (k : ℝ) - (c : ℝ) / (r : ℝ)| < 1 / (2 * (r : ℝ) * (Q : ℝ))) :
    ∃ s ∈ fareyArcs Q, s.1 = c ∧ s.2.1 = r ∧ x - (k : ℝ) ∈ Set.Ico s.2.2.1 s.2.2.2 := by
  have hp := fareyArcs_props hQ
  obtain ⟨s, hs, hseq⟩ := List.mem_map.mp ((hp.mem_cr c r).mpr ⟨hr1, hrQ, hcr, hcop⟩)
  have hs1 : s.1 = c := (Prod.mk.inj hseq).1
  have hs2 : s.2.1 = r := (Prod.mk.inj hseq).2
  have hv := hp.valid s hs
  rw [hs1, hs2] at hv
  have hab := abs_lt.mp hx
  refine ⟨s, hs, hs1, hs2, ?_, ?_⟩
  · linarith [hv.2.2.2.2.1]
  · linarith [hv.2.2.2.2.2.2.1]

lemma rep_model_window {Q : ℕ} (hQ : 1 ≤ Q) {wL wR : ℝ}
    (hlen : wR - wL < 1 / ((Q : ℝ) * (Q : ℝ)))
    {t₁ t₂ t : ℕ × ℕ × ℝ × ℝ} (ht₁ : t₁ ∈ fareyArcs Q) (ht₂ : t₂ ∈ fareyArcs Q)
    (ht : t ∈ fareyArcs Q) {k₁ k₂ k : ℤ}
    (h₁ : wL - (k₁ : ℝ) ∈ Set.Ico t₁.2.2.1 t₁.2.2.2) (h₂ : wR - (k₂ : ℝ) ∈ Set.Ico t₂.2.2.1 t₂.2.2.2)
    {β : ℝ} (hβ1 : wL ≤ β) (hβ2 : β ≤ wR) (hβ : β - (k : ℝ) ∈ Set.Ico t.2.2.1 t.2.2.2) :
    (t = t₁ ∧ k = k₁) ∨ (t = t₂ ∧ k = k₂) := by
  by_contra hcon
  have hn1 : ¬ (t = t₁ ∧ k = k₁) := fun h => hcon (Or.inl h)
  have hn2 : ¬ (t = t₂ ∧ k = k₂) := fun h => hcon (Or.inr h)
  have hL := rep_model_arc_len hQ ht
  have hA : wL < t.2.2.1 + (k : ℝ) := by
    rcases rep_model_disj hQ ht ht₁ hn1 with h | h
    · linarith [hβ.2, h₁.1]
    · linarith [h₁.2]
  have hB : t.2.2.2 + (k : ℝ) ≤ wR := by
    rcases rep_model_disj hQ ht ht₂ hn2 with h | h
    · linarith [h₂.1]
    · linarith [hβ.1, h₂.2]
  linarith

lemma rep_model_y_le {Q : ℕ} (hQ : 1 ≤ Q) {t : ℕ × ℕ × ℝ × ℝ} (ht : t ∈ fareyArcs Q) {k : ℤ} {x : ℝ}
    (hx : x - (k : ℝ) ∈ Set.Ico t.2.2.1 t.2.2.2) :
    |x - (k : ℝ) - (t.1 : ℝ) / (t.2.1 : ℝ)| ≤ 1 := by
  have hv := (fareyArcs_props hQ).valid t ht
  have hr : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hv.1
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hle : 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  rw [abs_le]
  constructor
  · linarith [hv.2.2.2.2.2.1, hx.1]
  · linarith [hv.2.2.2.2.2.2.2.1, hx.2]

lemma rep_model_point (X a q Q Q' : ℕ) (hQ : 1 ≤ Q) (hQQ : Q ≤ Q') (P : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ c r : ℕ, 1 ≤ r → r ≤ Q' → Nat.Coprime c r → ∀ y : ℝ,
      1 / (2 * (r : ℝ) * (Q' : ℝ)) ≤ |y| → |y| ≤ 1 → ‖MS X a q c r y‖ ≤ P)
    (β : ℝ) {t' : ℕ × ℕ × ℝ × ℝ} (ht' : t' ∈ fareyArcs Q') {k' : ℤ}
    (hβ' : β - (k' : ℝ) ∈ Set.Ico t'.2.2.1 t'.2.2.2) :
    ‖GMS X a q Q β - GMS X a q Q' β‖ ≤ 2 * P +
      (if Q < t'.2.1 then (1 : ℝ) else 0) *
        ‖MS X a q t'.1 t'.2.1 (β - (k' : ℝ) - (t'.1 : ℝ) / (t'.2.1 : ℝ))‖ := by
  have hQ' : 1 ≤ Q' := le_trans hQ hQQ
  have hQr : (Q : ℝ) ≤ (Q' : ℝ) := by exact_mod_cast hQQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  obtain ⟨u, hu, m, hβu, hGu⟩ := rep_model_loc X a q Q' hQ' β
  obtain ⟨h1, h2⟩ := rep_model_uniq hQ' hu ht' hβu hβ'
  subst h1; subst h2
  obtain ⟨t, ht, k, hβt, hGt⟩ := rep_model_loc X a q Q hQ β
  rw [hGu, hGt]
  have hind0 : 0 ≤ (if Q < u.2.1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hextra0 : 0 ≤ (if Q < u.2.1 then (1 : ℝ) else 0) *
      ‖MS X a q u.1 u.2.1 (β - (m : ℝ) - (u.1 : ℝ) / (u.2.1 : ℝ))‖ :=
    mul_nonneg hind0 (norm_nonneg _)
  by_cases hsame : t.1 = u.1 ∧ t.2.1 = u.2.1 ∧ k = m
  · rw [hsame.1, hsame.2.1, hsame.2.2, sub_self, norm_zero]
    linarith
  · have hvt := (fareyArcs_props hQ).valid t ht
    have hvu := (fareyArcs_props hQ').valid u hu
    have hb1 : ‖MS X a q t.1 t.2.1 (β - (k : ℝ) - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ≤ P := by
      refine hP t.1 t.2.1 hvt.1 (le_trans hvt.2.1 hQQ) hvt.2.2.2.1 _ ?_ (rep_model_y_le hQ ht hβt)
      by_contra hlt0
      have hlt := not_le.mp hlt0
      obtain ⟨s, hs, hs1, hs2, hβs⟩ := rep_model_core hQ' hvt.1 (le_trans hvt.2.1 hQQ) hvt.2.2.1
        hvt.2.2.2.1 β k hlt
      obtain ⟨hsu, hkm⟩ := rep_model_uniq hQ' hs hu hβs hβu
      subst hsu
      exact hsame ⟨hs1.symm, hs2.symm, hkm⟩
    by_cases hr' : Q < u.2.1
    · rw [ts_main_if_pos hr', one_mul]
      calc ‖MS X a q t.1 t.2.1 (β - (k : ℝ) - (t.1 : ℝ) / (t.2.1 : ℝ)) -
            MS X a q u.1 u.2.1 (β - (m : ℝ) - (u.1 : ℝ) / (u.2.1 : ℝ))‖
          ≤ ‖MS X a q t.1 t.2.1 (β - (k : ℝ) - (t.1 : ℝ) / (t.2.1 : ℝ))‖ +
            ‖MS X a q u.1 u.2.1 (β - (m : ℝ) - (u.1 : ℝ) / (u.2.1 : ℝ))‖ := norm_sub_le _ _
        _ ≤ 2 * P + ‖MS X a q u.1 u.2.1 (β - (m : ℝ) - (u.1 : ℝ) / (u.2.1 : ℝ))‖ := by linarith
    · rw [ts_main_if_neg hr', zero_mul, add_zero]
      have hruQ : u.2.1 ≤ Q := not_lt.mp hr'
      have hb2 : ‖MS X a q u.1 u.2.1 (β - (m : ℝ) - (u.1 : ℝ) / (u.2.1 : ℝ))‖ ≤ P := by
        refine hP u.1 u.2.1 hvu.1 hvu.2.1 hvu.2.2.2.1 _ ?_ (rep_model_y_le hQ' hu hβu)
        by_contra hlt0
        have hlt := not_le.mp hlt0
        have hru : (0 : ℝ) < (u.2.1 : ℝ) := by exact_mod_cast hvu.1
        have hmono : 1 / (2 * (u.2.1 : ℝ) * (Q' : ℝ)) ≤ 1 / (2 * (u.2.1 : ℝ) * (Q : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hQr (by positivity))
        obtain ⟨s, hs, hs1, hs2, hβs⟩ := rep_model_core hQ hvu.1 hruQ hvu.2.2.1
          hvu.2.2.2.1 β m (lt_of_lt_of_le hlt hmono)
        obtain ⟨hst, hmk⟩ := rep_model_uniq hQ hs ht hβs hβt
        subst hst
        exact hsame ⟨hs1, hs2, hmk.symm⟩
      calc ‖MS X a q t.1 t.2.1 (β - (k : ℝ) - (t.1 : ℝ) / (t.2.1 : ℝ)) -
            MS X a q u.1 u.2.1 (β - (m : ℝ) - (u.1 : ℝ) / (u.2.1 : ℝ))‖
          ≤ ‖MS X a q t.1 t.2.1 (β - (k : ℝ) - (t.1 : ℝ) / (t.2.1 : ℝ))‖ +
            ‖MS X a q u.1 u.2.1 (β - (m : ℝ) - (u.1 : ℝ) / (u.2.1 : ℝ))‖ := norm_sub_le _ _
        _ ≤ 2 * P := by linarith


/-- Changing the Farey level from Q to Q' = floor (sqrt H / 4) >= Q changes the smoothed model by
at most C X log X (log H)^2 H / Q^2 (no primes, no GRH). Proof route (see PLAN.md): the Q'-arc of
every c/r with r <= Q lies inside its Q-arc, so the two models agree there. Elsewhere the point
lies in a Q'-arc of some c'/r' with r' > Q and in a Q-arc of some c/r at distance at least
1/(2 r Q') from c/r: there |MS(c,r)| <= (1/q) (sum_j combCoef^2) |VS|^2 with |VS(theta)| <= 1/(2|theta|),
which is at most 12 q Q'^2 log X (r/phi r)^2 <= C X log X (log H)^2; and the Q'-model is a peak of
total mass (sum_j combCoef(q,r',c',j)^2) X <= C X log X (log H)^2 / r'^2 in the window,
multiplied by phiHat <= 2 H. At most 2 Q'-arcs meet a window of length 1/H. -/
theorem rep_model_diff : ∃ C : ℝ, 0 < C ∧ ∀ (X a q H Q : ℕ) (α : ℝ),
    100000 ≤ X → 2 ≤ q → 400 ≤ H → 2000 * q * H ≤ X → 1 ≤ Q → 16 * Q ^ 2 ≤ H →
    ‖∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
      ((phiHat H η : ℝ) : ℂ) * (GMS X a q Q (α - η) - GMS X a q ⌊Real.sqrt (H : ℝ) / 4⌋₊ (α - η))‖ ≤
      C * (X : ℝ) * Real.log (X : ℝ) * (Real.log (H : ℝ)) ^ 2 * ((H : ℝ) / (Q : ℝ) ^ 2) := by
  refine ⟨10368, by norm_num, ?_⟩
  intro X a q H Q α hX hq hH hqHX hQ hQH
  set Q' : ℕ := ⌊Real.sqrt (H : ℝ) / 4⌋₊ with hQ'def
  have hHr : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have hXr : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQr : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hqHXr : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast hqHX
  have hQHr : 16 * (Q : ℝ) ^ 2 ≤ (H : ℝ) := by exact_mod_cast hQH
  have hsqrtH : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
  have hsq_sq : Real.sqrt (H : ℝ) ^ 2 = (H : ℝ) := Real.sq_sqrt hHpos.le
  have h20 : (20 : ℝ) ≤ Real.sqrt (H : ℝ) := (Real.le_sqrt (by norm_num) hHpos.le).mpr (by linarith)
  have h4Q : 4 * (Q : ℝ) ≤ Real.sqrt (H : ℝ) :=
    (Real.le_sqrt (by positivity) hHpos.le).mpr (by nlinarith only [hQHr])
  have hQQ' : Q ≤ Q' := Nat.le_floor (by linarith)
  have hQ'5 : 5 ≤ Q' := Nat.le_floor (by norm_num; linarith)
  have hQ'1 : 1 ≤ Q' := by omega
  have hQ'le : (Q' : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
  have hQ'r1 : (1 : ℝ) ≤ (Q' : ℝ) := by exact_mod_cast hQ'1
  have hQ'sq : (Q' : ℝ) ^ 2 ≤ (H : ℝ) / 16 := by
    have := pow_le_pow_left₀ (by positivity) hQ'le 2
    rw [div_pow, hsq_sq] at this
    linarith
  have hQ'H : (Q' : ℝ) ≤ (H : ℝ) := by
    have := le_self_pow₀ hQ'r1 (show (2 : ℕ) ≠ 0 by norm_num)
    linarith
  have hqX : (q : ℝ) ≤ (X : ℝ) := by nlinarith only [hqHXr, hqr, hHr]
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  have hlogH0 : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by linarith)
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hlogq : Real.log (q : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by linarith) hqX
  have hlogQ'0 : 0 ≤ Real.log (Q' : ℝ) := Real.log_nonneg hQ'r1
  have hlogQ' : Real.log (Q' : ℝ) ≤ Real.log (H : ℝ) := Real.log_le_log (by linarith) hQ'H
  set Λ : ℝ := 1728 * Real.log (X : ℝ) * (Real.log (H : ℝ)) ^ 2 with hΛdef
  have hΛ0 : 0 ≤ Λ := by positivity
  -- bound on (sum of combCoef^2) * r^2
  have hSr : ∀ c r : ℕ, 1 ≤ r → r ≤ Q' → Nat.Coprime c r →
      (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * (r : ℝ) ^ 2 ≤ Λ := by
    intro c r hr hrQ hcop
    refine (rep_model_S_bound hq hr hrQ (by omega) hcop).trans ?_
    have h1 : (12 * Real.log (Q' : ℝ)) ^ 2 ≤ (12 * Real.log (H : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc 12 * Real.log (q : ℝ) * (12 * Real.log (Q' : ℝ)) ^ 2
        ≤ 12 * Real.log (X : ℝ) * (12 * Real.log (H : ℝ)) ^ 2 :=
          mul_le_mul (by linarith) h1 (sq_nonneg _) (by positivity)
      _ = Λ := by rw [hΛdef]; ring
  set P : ℝ := Λ * (X : ℝ) with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hP : ∀ c r : ℕ, 1 ≤ r → r ≤ Q' → Nat.Coprime c r → ∀ y : ℝ,
      1 / (2 * (r : ℝ) * (Q' : ℝ)) ≤ |y| → |y| ≤ 1 → ‖MS X a q c r y‖ ≤ P := by
    intro c r hr hrQ hcop y hy1 hy2
    refine (rep_model_MS_sup hq hr (by positivity) hy1 hy2).trans ?_
    have hS := hSr c r hr hrQ hcop
    have hqQ : (q : ℝ) * (Q' : ℝ) ^ 2 ≤ (X : ℝ) := by nlinarith only [hQ'sq, hqHXr, hqr, hHr]
    calc (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * (q : ℝ) * (r : ℝ) ^ 2 * (Q' : ℝ) ^ 2
        = ((∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * (r : ℝ) ^ 2) * ((q : ℝ) * (Q' : ℝ) ^ 2) := by
          ring
      _ ≤ Λ * (X : ℝ) := mul_le_mul hS hqQ (by positivity) hΛ0
  -- the window
  set wL : ℝ := α - 1 / (2 * (H : ℝ)) with hwL
  set wR : ℝ := α + 1 / (2 * (H : ℝ)) with hwR
  have hwlen : wR - wL < 1 / ((Q' : ℝ) * (Q' : ℝ)) := by
    have : wR - wL = 1 / (H : ℝ) := by rw [hwL, hwR]; field_simp; ring
    rw [this]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    nlinarith only [hQ'sq, hHpos]
  have hwle : wL ≤ wR := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    linarith
  have hwlen1 : wR - wL ≤ 1 := by
    have : wR - wL = 1 / (H : ℝ) := by rw [hwL, hwR]; field_simp; ring
    rw [this, div_le_one hHpos]; linarith
  obtain ⟨t₁, ht₁, k₁, hw₁, -⟩ := rep_model_loc X a q Q' hQ'1 wL
  obtain ⟨t₂, ht₂, k₂, hw₂, -⟩ := rep_model_loc X a q Q' hQ'1 wR
  set g₁ : ℝ → ℝ := fun β => (if Q < t₁.2.1 then (1 : ℝ) else 0) *
    ‖MS X a q t₁.1 t₁.2.1 (β - (k₁ : ℝ) - (t₁.1 : ℝ) / (t₁.2.1 : ℝ))‖ with hg₁
  set g₂ : ℝ → ℝ := fun β => (if Q < t₂.2.1 then (1 : ℝ) else 0) *
    ‖MS X a q t₂.1 t₂.2.1 (β - (k₂ : ℝ) - (t₂.1 : ℝ) / (t₂.2.1 : ℝ))‖ with hg₂
  have hind0 : ∀ r : ℕ, 0 ≤ (if Q < r then (1 : ℝ) else 0) := fun r => by split_ifs <;> norm_num
  have hg₁0 : ∀ β, 0 ≤ g₁ β := fun β => mul_nonneg (hind0 _) (norm_nonneg _)
  have hg₂0 : ∀ β, 0 ≤ g₂ β := fun β => mul_nonneg (hind0 _) (norm_nonneg _)
  have hg₁c : Continuous g₁ := continuous_const.mul
    ((ts_fourier_continuous_MS X a q _ _).comp ((continuous_id.sub continuous_const).sub continuous_const)).norm
  have hg₂c : Continuous g₂ := continuous_const.mul
    ((ts_fourier_continuous_MS X a q _ _).comp ((continuous_id.sub continuous_const).sub continuous_const)).norm
  -- pointwise bound on the window
  have hpt : ∀ β, wL ≤ β → β ≤ wR →
      ‖GMS X a q Q β - GMS X a q Q' β‖ ≤ 2 * P + (g₁ β + g₂ β) := by
    intro β hβ1 hβ2
    obtain ⟨t, ht, k, hβt, -⟩ := rep_model_loc X a q Q' hQ'1 β
    have hb := rep_model_point X a q Q Q' hQ hQQ' P hP0 hP β ht hβt
    rcases rep_model_window hQ'1 hwlen ht₁ ht₂ ht hw₁ hw₂ hβ1 hβ2 hβt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2
      have := hg₂0 β
      simp only [hg₁] at hb ⊢
      linarith
    · subst h1; subst h2
      have := hg₁0 β
      simp only [hg₂] at hb ⊢
      linarith
  -- integral bound for each g
  have hgint : ∀ (t : ℕ × ℕ × ℝ × ℝ), t ∈ fareyArcs Q' → ∀ k : ℤ,
      ∫ β in wL..wR, (if Q < t.2.1 then (1 : ℝ) else 0) *
        ‖MS X a q t.1 t.2.1 (β - (k : ℝ) - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ≤ P / (Q : ℝ) ^ 2 := by
    intro t ht k
    rw [intervalIntegral.integral_const_mul]
    by_cases hr : Q < t.2.1
    · rw [ts_main_if_pos hr, one_mul]
      have hv := (fareyArcs_props hQ'1).valid t ht
      have heq : (fun β : ℝ => ‖MS X a q t.1 t.2.1 (β - (k : ℝ) - (t.1 : ℝ) / (t.2.1 : ℝ))‖) =
          fun β : ℝ => ‖MS X a q t.1 t.2.1 (β - ((k : ℝ) + (t.1 : ℝ) / (t.2.1 : ℝ)))‖ := by
        funext β; rw [sub_sub]
      rw [heq]
      refine (rep_model_integral_MS hq _ wL wR hwle hwlen1).trans ?_
      have hS := hSr t.1 t.2.1 hv.1 hv.2.1 hv.2.2.2.1
      have hrQ : (Q : ℝ) ^ 2 ≤ (t.2.1 : ℝ) ^ 2 := by
        have : (Q : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hr.le
        exact pow_le_pow_left₀ (by positivity) this 2
      have hS0 : 0 ≤ ∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hSQ : (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (Q : ℝ) ^ 2 ≤ Λ :=
        le_trans (mul_le_mul_of_nonneg_left hrQ hS0) hS
      rw [le_div_iff₀ (by positivity), hPdef]
      have hX0 : (0 : ℝ) ≤ (X : ℝ) := by positivity
      calc (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ) * (Q : ℝ) ^ 2
          = ((∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (Q : ℝ) ^ 2) * (X : ℝ) := by ring
        _ ≤ Λ * (X : ℝ) := mul_le_mul_of_nonneg_right hSQ hX0
    · rw [ts_main_if_neg hr, zero_mul]
      positivity
  have hI₁ := hgint t₁ ht₁ k₁
  have hI₂ := hgint t₂ ht₂ k₂
  -- main estimate
  have hab : (-1 / (2 * (H : ℝ))) ≤ 1 / (2 * (H : ℝ)) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  set G : ℝ → ℝ := fun η => phiHat H η * (2 * P) + 2 * (H : ℝ) * (g₁ (α - η) + g₂ (α - η)) with hGdef
  have hGc : Continuous G :=
    ((phiHat_continuous H).mul continuous_const).add (continuous_const.mul
      ((hg₁c.comp (continuous_const.sub continuous_id)).add (hg₂c.comp (continuous_const.sub continuous_id))))
  have hnorm : ‖∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
      ((phiHat H η : ℝ) : ℂ) * (GMS X a q Q (α - η) - GMS X a q Q' (α - η))‖ ≤
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), G η := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall fun η hη => ?_)
      (hGc.intervalIntegrable _ _)
    have h1 : wL ≤ α - η := by rw [hwL]; linarith [hη.2]
    have h2 : α - η ≤ wR := by
      rw [hwR]
      have := hη.1
      rw [neg_div] at this
      linarith
    have hb := hpt (α - η) h1 h2
    have hph0 := phiHat_nonneg H η
    have hph := phiHat_le H η
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hph0]
    simp only [hGdef]
    have hgs : 0 ≤ g₁ (α - η) + g₂ (α - η) := add_nonneg (hg₁0 _) (hg₂0 _)
    calc phiHat H η * ‖GMS X a q Q (α - η) - GMS X a q Q' (α - η)‖
        ≤ phiHat H η * (2 * P + (g₁ (α - η) + g₂ (α - η))) := mul_le_mul_of_nonneg_left hb hph0
      _ = phiHat H η * (2 * P) + phiHat H η * (g₁ (α - η) + g₂ (α - η)) := by ring
      _ ≤ phiHat H η * (2 * P) + 2 * (H : ℝ) * (g₁ (α - η) + g₂ (α - η)) := by
          have := mul_le_mul_of_nonneg_right hph hgs
          linarith
  have hGint : ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), G η =
      2 * P + 2 * (H : ℝ) * ((∫ β in wL..wR, g₁ β) + ∫ β in wL..wR, g₂ β) := by
    simp only [hGdef]
    have hi1 : IntervalIntegrable (fun η => phiHat H η * (2 * P)) volume
        (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))) :=
      ((phiHat_continuous H).mul continuous_const).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun η => 2 * (H : ℝ) * (g₁ (α - η) + g₂ (α - η))) volume
        (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))) :=
      (continuous_const.mul ((hg₁c.comp (continuous_const.sub continuous_id)).add
        (hg₂c.comp (continuous_const.sub continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const,
      integral_phiHat (by omega), one_mul, intervalIntegral.integral_const_mul]
    congr 2
    have hi3 : IntervalIntegrable (fun η => g₁ (α - η)) volume
        (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))) :=
      (hg₁c.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    have hi4 : IntervalIntegrable (fun η => g₂ (α - η)) volume
        (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))) :=
      (hg₂c.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi3 hi4, intervalIntegral.integral_comp_sub_left g₁ α,
      intervalIntegral.integral_comp_sub_left g₂ α]
    have e1 : α - 1 / (2 * (H : ℝ)) = wL := by rw [hwL]
    have e2 : α - -1 / (2 * (H : ℝ)) = wR := by rw [hwR, neg_div]; ring
    rw [e1, e2]
  have hR : (1 : ℝ) ≤ (H : ℝ) / (Q : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hQHr, hQr]
  have hfinal : 2 * P + 2 * (H : ℝ) * (P / (Q : ℝ) ^ 2 + P / (Q : ℝ) ^ 2) ≤
      10368 * (X : ℝ) * Real.log (X : ℝ) * (Real.log (H : ℝ)) ^ 2 * ((H : ℝ) / (Q : ℝ) ^ 2) := by
    have e : 2 * (H : ℝ) * (P / (Q : ℝ) ^ 2 + P / (Q : ℝ) ^ 2) = 4 * P * ((H : ℝ) / (Q : ℝ) ^ 2) := by
      ring
    have e2 : 10368 * (X : ℝ) * Real.log (X : ℝ) * (Real.log (H : ℝ)) ^ 2 * ((H : ℝ) / (Q : ℝ) ^ 2) =
        6 * P * ((H : ℝ) / (Q : ℝ) ^ 2) := by
      rw [hPdef, hΛdef]; ring
    rw [e, e2]
    nlinarith only [mul_le_mul_of_nonneg_left hR hP0, hP0]
  calc _ ≤ ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), G η := hnorm
    _ = 2 * P + 2 * (H : ℝ) * ((∫ β in wL..wR, g₁ β) + ∫ β in wL..wR, g₂ β) := hGint
    _ ≤ 2 * P + 2 * (H : ℝ) * (P / (Q : ℝ) ^ 2 + P / (Q : ℝ) ^ 2) := by
        have := add_le_add hI₁ hI₂
        have h2H : (0 : ℝ) ≤ 2 * (H : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left this h2H
        simp only [hg₁, hg₂] at this ⊢
        linarith
    _ ≤ _ := hfinal

-- @@ ts_sup

theorem ts_sup_int (X a q H Q : ℕ) (α u v : ℝ) :
    IntervalIntegrable (fun η : ℝ => ((phiHat H η : ℝ) : ℂ) * (GMS X a q Q (α - η) - GS X a q (α - η)))
      MeasureTheory.volume u v := by
  obtain ⟨B1, hB1, hB1'⟩ := ts_fourier_norm_GMS_le_const X a q Q
  obtain ⟨B2, hB2, hB2'⟩ := ts_fourier_norm_GS_le_const X a q
  have hsub : Measurable (fun η : ℝ => α - η) := measurable_const.sub measurable_id
  have hmeas : Measurable (fun η : ℝ => ((phiHat H η : ℝ) : ℂ) * (GMS X a q Q (α - η) - GS X a q (α - η))) :=
    (Complex.continuous_ofReal.comp (phiHat_continuous H)).measurable.mul
      (((ts_fourier_measurable_GMS X a q Q).comp hsub).sub
        ((ts_fourier_continuous_GS X a q).measurable.comp hsub))
  refine (intervalIntegrable_const (c := 2 * (H : ℝ) * (B1 + B2))).mono_fun' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun η => ?_)
  show ‖((phiHat H η : ℝ) : ℂ) * (GMS X a q Q (α - η) - GS X a q (α - η))‖ ≤ 2 * (H : ℝ) * (B1 + B2)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H η)]
  exact mul_le_mul (phiHat_le H η) ((norm_sub_le _ _).trans (add_le_add (hB1' _) (hB2' _)))
    (norm_nonneg _) (by positivity)

theorem ts_sup_diff (X a q H Q Q' : ℕ) (α : ℝ) :
    HS X a q H Q α - HS X a q H Q' α =
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
        ((phiHat H η : ℝ) : ℂ) * (GMS X a q Q (α - η) - GMS X a q Q' (α - η)) := by
  unfold HS
  rw [← intervalIntegral.integral_sub (ts_sup_int X a q H Q α _ _) (ts_sup_int X a q H Q' α _ _)]
  congr 1
  ext η
  ring

/-- Sup bound for the end-point-averaged smoothed sharp error (GRH, from Main).
REPAIRED: the statement is now about HSA (average of HS over the end point) and has the new
hypothesis H <= 64 Q^4 (the old statement, about HS with Q free, is false for small Q). -/
theorem hs_sup : ∃ C : ℝ, 0 < C ∧ ∀ (X a q H Q : ℕ) (α : ℝ),
    2000 ≤ X → 2 ≤ q → 400 ≤ H → (2000 * (q : ℝ) * (H : ℝ)) * (Real.log (H : ℝ)) ^ 2 ≤ (X : ℝ) →
    (Real.log (X : ℝ)) ^ 8 ≤ (H : ℝ) → (H : ℝ) ^ 2 ≤ (X : ℝ) → 1 ≤ Q → 16 * Q ^ 2 ≤ H →
    (H : ℝ) ≤ 64 * (Q : ℝ) ^ 4 →
    ‖HSA X a q H Q α‖ ≤
      C * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2 := by
  obtain ⟨C4, hC4, h4⟩ := rep_sup_level
  obtain ⟨C5, hC5, h5⟩ := rep_model_diff
  refine ⟨C4 + 32 * C5, by positivity, ?_⟩
  intro X a q H Q α hX hq hH h2000 hlog8 hH2 hQ1 h16 h64
  set Q' : ℕ := ⌊Real.sqrt (H : ℝ) / 4⌋₊ with hQ'
  set N : ℕ := X / 8 with hN
  have hHr : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have hXbig : (160000 : ℝ) ≤ (X : ℝ) := by nlinarith
  have hX5 : 100000 ≤ X := by
    have : (100000 : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast this
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlogH1 : 1 ≤ Real.log (H : ℝ) := by
    rw [Real.le_log_iff_exp_le hHpos]
    linarith [Real.exp_one_lt_d9]
  have hlogX1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hXpos]
    linarith [Real.exp_one_lt_d9]
  have hqH : 2000 * q * H ≤ X := by
    have h0 : (0 : ℝ) ≤ 2000 * (q : ℝ) * (H : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ (Real.log (H : ℝ)) ^ 2 := by nlinarith
    have h2 : (2000 * (q : ℝ) * (H : ℝ)) ≤ (X : ℝ) := le_trans (le_mul_of_one_le_right h0 h1) h2000
    exact_mod_cast h2
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  -- H / Q^2 <= 8 sqrt H
  have hsqrtH : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
  have hHsq : Real.sqrt (H : ℝ) ^ 2 = (H : ℝ) := Real.sq_sqrt hHpos.le
  have hsq8 : Real.sqrt (H : ℝ) ≤ 8 * (Q : ℝ) ^ 2 := by
    have h1 : Real.sqrt (H : ℝ) ^ 2 ≤ (8 * (Q : ℝ) ^ 2) ^ 2 := by rw [hHsq]; nlinarith
    exact (pow_le_pow_iff_left₀ hsqrtH (by positivity) (by norm_num)).1 h1
  have hHQ : (H : ℝ) / (Q : ℝ) ^ 2 ≤ 8 * Real.sqrt (H : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc (H : ℝ) = Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) := (Real.mul_self_sqrt hHpos.le).symm
      _ ≤ Real.sqrt (H : ℝ) * (8 * (Q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq8 hsqrtH
      _ = 8 * Real.sqrt (H : ℝ) * (Q : ℝ) ^ 2 := by ring
  -- decomposition of HSA
  have hdec : HSA X a q H Q α = HSA X a q H Q' α +
      ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i ∈ Finset.range N,
        ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
          ((phiHat H η : ℝ) : ℂ) * (GMS (X + i) a q Q (α - η) - GMS (X + i) a q Q' (α - η)) := by
    unfold HSA
    rw [← hN, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ts_sup_diff]
    ring
  have hterm : ∀ i ∈ Finset.range N,
      ‖∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
          ((phiHat H η : ℝ) : ℂ) * (GMS (X + i) a q Q (α - η) - GMS (X + i) a q Q' (α - η))‖ ≤
        32 * C5 * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2 := by
    intro i hi
    have hiN : i < N := Finset.mem_range.1 hi
    have hXi : X + i ≤ 2 * X := by omega
    have hXir : ((X + i : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hXi
    have hXi0 : (X : ℝ) ≤ ((X + i : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right X i)
    have hb := h5 (X + i) a q H Q α (by omega) hq hH (le_trans hqH (Nat.le_add_right _ _)) hQ1 h16
    have hlogXi : Real.log ((X + i : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have h1 : Real.log ((X + i : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log (by linarith) hXir
      have h2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
        Real.log_mul (by norm_num) hXpos.ne'
      have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hlogXi0 : 0 ≤ Real.log ((X + i : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    refine hb.trans ?_
    have hHQ0 : 0 ≤ (H : ℝ) / (Q : ℝ) ^ 2 := by positivity
    have hL2 : 0 ≤ (Real.log (H : ℝ)) ^ 2 := sq_nonneg _
    calc C5 * ((X + i : ℕ) : ℝ) * Real.log ((X + i : ℕ) : ℝ) * (Real.log (H : ℝ)) ^ 2 *
          ((H : ℝ) / (Q : ℝ) ^ 2)
        ≤ C5 * (2 * (X : ℝ)) * (2 * Real.log (X : ℝ)) * (Real.log (H : ℝ)) ^ 2 *
          (8 * Real.sqrt (H : ℝ)) := by gcongr
      _ = 32 * C5 * Real.sqrt (H : ℝ) * (X : ℝ) * Real.log (X : ℝ) * (Real.log (H : ℝ)) ^ 2 := by ring
      _ ≤ 32 * C5 * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2 := by
          have : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
          gcongr
  have havg : ‖((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i ∈ Finset.range N,
        ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
          ((phiHat H η : ℝ) : ℂ) * (GMS (X + i) a q Q (α - η) - GMS (X + i) a q Q' (α - η))‖ ≤
      32 * C5 * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hmain := h4 X a q H α hX5 hq hH h2000
  rw [← hQ'] at hmain
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  have hL2 : 1 ≤ (Real.log (H : ℝ)) ^ 2 := by nlinarith
  have hmain' : ‖HSA X a q H Q' α‖ ≤
      C4 * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2 := by
    refine hmain.trans ?_
    have h0 : 0 ≤ C4 * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    exact le_mul_of_one_le_right h0 hL2
  have e : (C4 + 32 * C5) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2 =
      C4 * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2 +
      32 * C5 * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2 := by ring
  rw [e]
  exact add_le_add hmain' havg

end KcHP
end
