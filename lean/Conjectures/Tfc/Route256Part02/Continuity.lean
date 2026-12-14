import Conjectures.Tfc.Route256Part02.Galerkin

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

namespace Route256Part02Helpers

lemma field5_zero : field5 0 = 0 := by
  refine field5_eq_of_graph5 ⟨?_, ?_⟩
  · intro i
    change ∫ t, (0 : ℝ) * UFun i.val t ∂mu = 0
    simp
  · intro j _
    have hns0 : nsFun (0 : FieldT) = fun _ => (0 : ℝ) := by
      ext t; exact src_zero t
    change ((j : ℝ) + 1) * (∫ t, (0 : ℝ) * UFun j t ∂mu) = ∫ t, nsFun (0 : FieldT) t * UFun j t ∂mu
    rw [hns0]
    simp

lemma galerkinSol_l2_lip (c₁ c₂ : Fin 5 → ℝ) (N : ℕ) :
    ∑ i : Fin (N + 1), (galerkinSol c₁ N i - galerkinSol c₂ N i) ^ 2 ≤
      50 * (dist c₁ c₂) ^ 2 := by
  set x := galerkinSol c₁ N
  set y := galerkinSol c₂ N
  set S : ℝ := ∑ i : Fin (N + 1), (x i - y i) ^ 2
  have hlow : ∑ i : Fin (N + 1), (if i.val < 5 then (x i - y i) ^ 2 else 0) ≤
      5 * (dist c₁ c₂) ^ 2 := by
    have hsub : ∑ i : Fin (N + 1), (if i.val < 5 then (x i - y i) ^ 2 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.val < 5), (x i - y i) ^ 2 := by
      rw [Finset.sum_filter]
    rw [hsub]
    let emb : Fin (N + 1) → Fin 5 := fun i => if h : i.val < 5 then ⟨i.val, h⟩ else ⟨0, by decide⟩
    have hinj : Set.InjOn emb (Finset.univ.filter (fun i : Fin (N + 1) => i.val < 5) : Set (Fin (N + 1))) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [emb, dif_pos ha, dif_pos hb, Fin.mk.injEq] at hab
      exact Fin.ext hab
    have hmap : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.val < 5), (x i - y i) ^ 2 =
        ∑ j ∈ (Finset.univ.filter (fun i : Fin (N + 1) => i.val < 5)).image emb, (c₁ j - c₂ j) ^ 2 := by
      rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [emb, dif_pos hi, x, y, galerkinSol_low c₁ N i hi, galerkinSol_low c₂ N i hi]
    rw [hmap]
    refine le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) ?_
    calc
      ∑ j : Fin 5, (c₁ j - c₂ j) ^ 2
        ≤ ∑ _ : Fin 5, (dist c₁ c₂) ^ 2 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by
            rw [← Real.dist_eq]
            exact dist_le_pi_dist c₁ c₂ j) 2
      _ = 5 * (dist c₁ c₂) ^ 2 := by simp
  have hhigh : ∑ i : Fin (N + 1), (if 5 ≤ i.val then (x i - y i) ^ 2 else 0) ≤
      (289 / 324 : ℝ) * S := by
    have hterm : ∑ i : Fin (N + 1), (if 5 ≤ i.val then (x i - y i) ^ 2 else 0) ≤
        (1 / 36 : ℝ) * ∑ j ∈ Finset.range (N + 1),
          (cfFun (fun t => nsFun (polyField N x) t - nsFun (polyField N y) t) j) ^ 2 := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hi : 5 ≤ i.val
      · rw [if_pos hi]
        have h1 : ((i.val : ℝ) + 1) * (x i - y i) =
            cfFun (fun t => nsFun (polyField N x) t - nsFun (polyField N y) t) i.val := by
          rw [mul_sub, galerkinSol_high c₁ N i hi, galerkinSol_high c₂ N i hi,
            cf_sub (continuous_ns (polyField N x)) (continuous_ns (polyField N y)) i.val]
        have hsq : ((i.val : ℝ) + 1) ^ 2 * (x i - y i) ^ 2 =
            (cfFun (fun t => nsFun (polyField N x) t - nsFun (polyField N y) t) i.val) ^ 2 := by
          rw [← mul_pow, h1]
        have hge : (36 : ℝ) ≤ ((i.val : ℝ) + 1) ^ 2 := by
          have : (6 : ℝ) ≤ (i.val : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ i.val + 1)
          nlinarith
        nlinarith [sq_nonneg (x i - y i)]
      · rw [if_neg hi]; positivity
    have hbes := bessel_cf (fun t => nsFun (polyField N x) t - nsFun (polyField N y) t)
      ((continuous_ns (polyField N x)).sub (continuous_ns (polyField N y))) (N + 1)
    have hlip : ∫ t, (nsFun (polyField N x) t - nsFun (polyField N y) t) ^ 2 ∂mu ≤
        (289 / 9 : ℝ) * ∫ t, (polyField N x t - polyField N y t) ^ 2 ∂mu := by
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_mu_of_continuous (((continuous_ns _).sub (continuous_ns _)).pow 2))
        (integrable_mu_of_continuous (continuous_const.mul (((polyField N x).continuous.sub (polyField N y).continuous).pow 2)))
        (fun t => ?_)
      have h := src_lip t (polyField N x t) (polyField N y t)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      linarith
    have hpoly : ∫ t, (polyField N x t - polyField N y t) ^ 2 ∂mu = S := by
      have hrew : (fun t => (polyField N x t - polyField N y t) ^ 2) =
          fun t => (∑ i : Fin (N + 1), (x i - y i) * UFun i.val t) ^ 2 := by
        ext t
        change ((∑ i : Fin (N + 1), x i * UFun i.val t) - (∑ i : Fin (N + 1), y i * UFun i.val t)) ^ 2 = _
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hrew, l2_poly_fin N (fun i => x i - y i)]
    calc
      ∑ i : Fin (N + 1), (if 5 ≤ i.val then (x i - y i) ^ 2 else 0)
        ≤ (1 / 36 : ℝ) * ((289 / 9 : ℝ) * S) := by linarith
      _ = (289 / 324 : ℝ) * S := by ring
  have hsp : S = (∑ i : Fin (N + 1), (if i.val < 5 then (x i - y i) ^ 2 else 0)) +
      (∑ i : Fin (N + 1), (if 5 ≤ i.val then (x i - y i) ^ 2 else 0)) := by
    dsimp only [S]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i.val < 5
    · rw [if_pos hi, if_neg (not_le.mpr hi), add_zero]
    · rw [if_neg hi, if_pos (not_lt.mp hi), zero_add]
  have hdn : 0 ≤ (dist c₁ c₂) ^ 2 := sq_nonneg _
  linarith

lemma polyField_norm_sub_le (c₁ c₂ : Fin 5 → ℝ) (N : ℕ) :
    ‖polyField N (galerkinSol c₁ N) - polyField N (galerkinSol c₂ N)‖ ≤
      8 * ((N : ℝ) + 2) ^ 2 * dist c₁ c₂ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  set x := galerkinSol c₁ N
  set y := galerkinSol c₂ N
  have hpt : |polyField N x t - polyField N y t| ≤
      ∑ i : Fin (N + 1), ((i.val : ℝ) + 1) * |x i - y i| := by
    change |(∑ i : Fin (N + 1), x i * UFun i.val t) - (∑ i : Fin (N + 1), y i * UFun i.val t)| ≤ _
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
    rw [show x i * UFun i.val t - y i * UFun i.val t = (x i - y i) * UFun i.val t by ring,
      abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_U_le i.val t) (abs_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N + 1)))
    (fun i => (i.val : ℝ) + 1) (fun i => |x i - y i|)
  have hsum_sq : ∑ i : Fin (N + 1), ((i.val : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 2) ^ 4 := by
    have h3 : ∑ i : Fin (N + 1), ((i.val : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 2) ^ 3 := by
      calc
        ∑ i : Fin (N + 1), ((i.val : ℝ) + 1) ^ 2
          ≤ ∑ _ : Fin (N + 1), ((N : ℝ) + 2) ^ 2 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            exact_mod_cast (by omega : i.val + 1 ≤ N + 2)
        _ = ((N : ℝ) + 1) * ((N : ℝ) + 2) ^ 2 := by simp
        _ ≤ ((N : ℝ) + 2) ^ 3 := by nlinarith
    have hge1 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 2) 3]
  have hlip := galerkinSol_l2_lip c₁ c₂ N
  have habs_sq : ∑ i : Fin (N + 1), |x i - y i| ^ 2 = ∑ i : Fin (N + 1), (x i - y i) ^ 2 :=
    Finset.sum_congr rfl (fun i _ => sq_abs _)
  rw [habs_sq] at hcs
  have hsq : (∑ i : Fin (N + 1), ((i.val : ℝ) + 1) * |x i - y i|) ^ 2 ≤
      (8 * ((N : ℝ) + 2) ^ 2 * dist c₁ c₂) ^ 2 := by
    have h1 := mul_le_mul hsum_sq hlip (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    have h2 : ((N : ℝ) + 2) ^ 4 * (50 * (dist c₁ c₂) ^ 2) ≤
        (8 * ((N : ℝ) + 2) ^ 2 * dist c₁ c₂) ^ 2 := by
      have hnn : 0 ≤ ((N : ℝ) + 2) ^ 4 * (dist c₁ c₂) ^ 2 := by positivity
      linarith [show (8 * ((N : ℝ) + 2) ^ 2 * dist c₁ c₂) ^ 2 =
        64 * (((N : ℝ) + 2) ^ 4 * (dist c₁ c₂) ^ 2) by ring]
    linarith
  have hnn1 : 0 ≤ ∑ i : Fin (N + 1), ((i.val : ℝ) + 1) * |x i - y i| :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hnn2 : 0 ≤ 8 * ((N : ℝ) + 2) ^ 2 * dist c₁ c₂ := by positivity
  change |polyField N x t - polyField N y t| ≤ _
  nlinarith

lemma continuous_field5 : Continuous field5 := by
  rw [Metric.continuous_iff]
  intro c₀ ε hε
  set R : ℝ := 5 * (‖c₀‖ + 1) ^ 2
  have hR_nn : 0 ≤ R := by positivity
  set M := Mbound R
  have hM_pos : 0 < M := Mbound_pos hR_nn
  obtain ⟨N, hN⟩ := exists_nat_gt (max 5 ((24 * M / ε) ^ 2) + 5)
  have hN5 : 5 ≤ N := by
    have : (5 : ℝ) < N := lt_of_le_of_lt (by linarith [le_max_left (5 : ℝ) ((24 * M / ε) ^ 2)]) hN
    exact_mod_cast this.le
  have hrate_lt : 4 * M / Real.sqrt ((N : ℝ) + 1) < ε / 3 := by
    have hrt_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_iff₀ hrt_pos]
    have h1 : (24 * M / ε) ^ 2 < (N : ℝ) + 1 := by
      have := le_max_right (5 : ℝ) ((24 * M / ε) ^ 2)
      linarith
    have h2 : 24 * M / ε < Real.sqrt ((N : ℝ) + 1) := (Real.lt_sqrt (by positivity)).mpr h1
    have h3 : 24 * M < Real.sqrt ((N : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h2
    linarith
  set δ := min 1 (ε / (3 * (8 * ((N : ℝ) + 2) ^ 2 + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ_pos, fun c hc => ?_⟩
  have hc₀_R : ∑ i : Fin 5, (c₀ i) ^ 2 ≤ R := by
    calc
      ∑ i : Fin 5, (c₀ i) ^ 2
        ≤ ∑ _ : Fin 5, (‖c₀‖ + 1) ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          have := norm_le_pi_norm c₀ i
          rw [Real.norm_eq_abs] at this
          linarith
      _ = R := by dsimp only [R]; simp
  have hc_R : ∑ i : Fin 5, (c i) ^ 2 ≤ R := by
    have hdist1 : dist c c₀ < 1 := lt_of_lt_of_le hc (min_le_left _ _)
    calc
      ∑ i : Fin 5, (c i) ^ 2
        ≤ ∑ _ : Fin 5, (‖c₀‖ + 1) ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          have h1 : |c i - c₀ i| < 1 := by
            rw [← Real.dist_eq]
            exact lt_of_le_of_lt (dist_le_pi_dist c c₀ i) hdist1
          have h2 : |c₀ i| ≤ ‖c₀‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm c₀ i
          have h3 := abs_sub_abs_le_abs_sub (c i) (c₀ i)
          linarith
      _ = R := by dsimp only [R]; simp
  have h1 := field5_rate c hc_R N hN5
  have h2 := field5_rate c₀ hc₀_R N hN5
  have h3 := polyField_norm_sub_le c c₀ N
  have hmid : 8 * ((N : ℝ) + 2) ^ 2 * dist c c₀ < ε / 3 := by
    have hδ2 : dist c c₀ < ε / (3 * (8 * ((N : ℝ) + 2) ^ 2 + 1)) :=
      lt_of_lt_of_le hc (min_le_right _ _)
    have hden : 0 < 3 * (8 * ((N : ℝ) + 2) ^ 2 + 1) := by positivity
    have hm1 : 8 * ((N : ℝ) + 2) ^ 2 * dist c c₀ <
        8 * ((N : ℝ) + 2) ^ 2 * (ε / (3 * (8 * ((N : ℝ) + 2) ^ 2 + 1))) :=
      mul_lt_mul_of_pos_left hδ2 (by positivity)
    have hm2 : 8 * ((N : ℝ) + 2) ^ 2 * (ε / (3 * (8 * ((N : ℝ) + 2) ^ 2 + 1))) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    linarith
  rw [dist_eq_norm]
  have htri : ‖field5 c - field5 c₀‖ ≤
      ‖field5 c - polyField N (galerkinSol c N)‖ +
      ‖polyField N (galerkinSol c N) - polyField N (galerkinSol c₀ N)‖ +
      ‖polyField N (galerkinSol c₀ N) - field5 c₀‖ := by
    have hsplit : field5 c - field5 c₀ =
        (field5 c - polyField N (galerkinSol c N)) +
        (polyField N (galerkinSol c N) - polyField N (galerkinSol c₀ N)) +
        (polyField N (galerkinSol c₀ N) - field5 c₀) := by abel
    rw [hsplit]
    exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev (field5 c) (polyField N (galerkinSol c N))] at htri
  linarith

lemma continuous_cf_ns_field5 (j : ℕ) :
    Continuous (fun c : Fin 5 → ℝ => cfFun (nsFun (field5 c)) j) := by
  have hlip : Continuous (fun W : FieldT => cfFun (nsFun W) j) := by
    rw [Metric.continuous_iff]
    intro W₀ ε hε
    refine ⟨ε / (6 * ((j : ℝ) + 1)), by positivity, fun W hW => ?_⟩
    rw [Real.dist_eq, ← cf_sub (continuous_ns W) (continuous_ns W₀) j]
    dsimp only [cfFun]
    have hbd : |∫ t, (nsFun W t - nsFun W₀ t) * UFun j t ∂mu| ≤
        ∫ t, |(nsFun W t - nsFun W₀ t) * UFun j t| ∂mu :=
      MeasureTheory.abs_integral_le_integral_abs
    have hpt : ∀ t : ISet, |(nsFun W t - nsFun W₀ t) * UFun j t| ≤
        6 * ‖W - W₀‖ * ((j : ℝ) + 1) := by
      intro t; rw [abs_mul]
      have h1 : |nsFun W t - nsFun W₀ t| ≤ 6 * ‖W - W₀‖ := by
        have hs := src_lip t (W t) (W₀ t)
        have hn : |W t - W₀ t| ≤ ‖W - W₀‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (W - W₀) t
        have hnn : 0 ≤ ‖W - W₀‖ := norm_nonneg _
        change |srcFun t (W t) - srcFun t (W₀ t)| ≤ _
        linarith
      exact mul_le_mul h1 (abs_U_le j t) (abs_nonneg _) (by positivity)
    have hint_le : ∫ t, |(nsFun W t - nsFun W₀ t) * UFun j t| ∂mu ≤
        6 * ‖W - W₀‖ * ((j : ℝ) + 1) := by
      calc
        ∫ t, |(nsFun W t - nsFun W₀ t) * UFun j t| ∂mu
          ≤ ∫ _ : ISet, 6 * ‖W - W₀‖ * ((j : ℝ) + 1) ∂mu :=
            integral_mono (integrable_mu_of_continuous ((((continuous_ns W).sub (continuous_ns W₀)).mul (continuous_U j)).abs))
              (integrable_mu_of_continuous continuous_const) hpt
        _ = 6 * ‖W - W₀‖ * ((j : ℝ) + 1) * ∫ _ : ISet, (1 : ℝ) ∂mu := by
            have : (fun _ : ISet => 6 * ‖W - W₀‖ * ((j : ℝ) + 1)) =
                fun _ => 6 * ‖W - W₀‖ * ((j : ℝ) + 1) * 1 := by ext; ring
            rw [this, integral_const_mul]
        _ = 6 * ‖W - W₀‖ * ((j : ℝ) + 1) := by rw [mu_univ_eq_one, mul_one]
    rw [dist_eq_norm] at hW
    have hlt : 6 * ‖W - W₀‖ * ((j : ℝ) + 1) < ε := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * ((j : ℝ) + 1))).mp hW
      linarith
    linarith
  exact hlip.comp continuous_field5

lemma continuous_residual5 : Continuous residual5 := by
  refine continuous_pi (fun i => ?_)
  dsimp only [residual5]
  exact ((continuous_cf_ns_field5 i.val).div_const ((i : ℝ) + 1)).sub (continuous_apply i)

/-! ### Section 5: Continuity of YY, A, and B -/

def phiV (v s : ℝ) : ℝ := s + v ^ 4 * s ^ 5

lemma strictMono_phiV (v : ℝ) : StrictMono (phiV v) := by
  intro a b hab
  dsimp only [phiV]
  have h5 : a ^ 5 ≤ b ^ 5 := by
    have : Odd (5 : ℕ) := by decide
    exact (this.strictMono_pow hab).le
  have hv4 : 0 ≤ v ^ 4 := by positivity
  nlinarith

lemma surjective_phiV (v : ℝ) : Function.Surjective (phiV v) := by
  intro y
  have hcont : Continuous (phiV v) := by unfold phiV; fun_prop
  have hv4 : 0 ≤ v ^ 4 := by positivity
  rcases le_total 0 y with hy | hy
  · have h0 : phiV v 0 = 0 := by simp [phiV]
    have h1 : y ≤ phiV v y := by
      dsimp only [phiV]
      have : 0 ≤ v ^ 4 * y ^ 5 := mul_nonneg hv4 (pow_nonneg hy 5)
      linarith
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hy hcont.continuousOn ⟨by linarith, h1⟩
    exact ⟨s, hs⟩
  · have h0 : phiV v 0 = 0 := by simp [phiV]
    have h1 : phiV v y ≤ y := by
      dsimp only [phiV]
      have hy5 : y ^ 5 ≤ 0 := by
        have : Odd (5 : ℕ) := by decide
        have := (this.strictMono_pow.monotone hy)
        simpa using this
      have : v ^ 4 * y ^ 5 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv4 hy5
      linarith
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hy hcont.continuousOn ⟨h1, by linarith⟩
    exact ⟨s, hs⟩

lemma phiV_inv (v y : ℝ) : phiV v (Function.invFun (phiV v) y) = y :=
  Function.rightInverse_invFun (surjective_phiV v) y

lemma abs_sub_le_abs_phiV_sub (v s₁ s₂ : ℝ) :
    |s₁ - s₂| ≤ |phiV v s₁ - phiV v s₂| := by
  have hmul : 0 ≤ (s₁ - s₂) * (s₁ ^ 5 - s₂ ^ 5) := by
    have hodd : Odd (5 : ℕ) := by decide
    rcases le_total s₁ s₂ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hodd.strictMono_pow.monotone h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hodd.strictMono_pow.monotone h))
  have hsq : (s₁ - s₂) ^ 2 ≤ (phiV v s₁ - phiV v s₂) ^ 2 := by
    dsimp only [phiV]
    have hv4 : 0 ≤ v ^ 4 := by positivity
    have hdiff : (s₁ + v ^ 4 * s₁ ^ 5 - (s₂ + v ^ 4 * s₂ ^ 5)) ^ 2 =
        (s₁ - s₂) ^ 2 + 2 * v ^ 4 * ((s₁ - s₂) * (s₁ ^ 5 - s₂ ^ 5)) +
        (v ^ 4 * (s₁ ^ 5 - s₂ ^ 5)) ^ 2 := by ring
    rw [hdiff]
    nlinarith [sq_nonneg (v ^ 4 * (s₁ ^ 5 - s₂ ^ 5))]
  rw [← sq_abs (s₁ - s₂), ← sq_abs (phiV v s₁ - phiV v s₂)] at hsq
  nlinarith [abs_nonneg (s₁ - s₂), abs_nonneg (phiV v s₁ - phiV v s₂)]

lemma abs_invFun_phiV_le (v y : ℝ) :
    |Function.invFun (phiV v) y| ≤ |y| := by
  have h := abs_sub_le_abs_phiV_sub v (Function.invFun (phiV v) y) 0
  rw [phiV_inv v y, show phiV v 0 = 0 by simp [phiV], sub_zero, sub_zero] at h
  exact h

lemma abs_invFun_phiV_sub_le (v y₁ y₂ : ℝ) :
    |Function.invFun (phiV v) y₁ - Function.invFun (phiV v) y₂| ≤ |y₁ - y₂| := by
  have h := abs_sub_le_abs_phiV_sub v (Function.invFun (phiV v) y₁) (Function.invFun (phiV v) y₂)
  rwa [phiV_inv v y₁, phiV_inv v y₂] at h

noncomputable abbrev YYFun (c : Fin 5 → ℝ) (t : ISet) : ℝ :=
  Function.invFun (fun s : ℝ => s + (vFun t) ^ 4 * s ^ 5) (field5 c t)

noncomputable abbrev AFun (c : Fin 5 → ℝ) : ℝ :=
  250 * Real.pi ^ 2 * ∫ t, vFun t * (YYFun c t) ^ 4 ∂mu

noncomputable abbrev BFun (c : Fin 5 → ℝ) : ℝ :=
  250 * Real.pi ^ 2 * ∫ t, (vFun t) ^ 5 * (YYFun c t) ^ 8 ∂mu

lemma continuous_YY_t (c : Fin 5 → ℝ) : Continuous (YYFun c) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set W := field5 c
  set s₀ := YYFun c t₀
  have hW_cont : ContinuousAt (fun t : ISet => W t) t₀ := W.continuous.continuousAt
  have hv4_cont : ContinuousAt (fun t : ISet => (vFun t) ^ 4) t₀ := by
    have : Continuous (fun t : ISet => (vFun t) ^ 4) := by dsimp only [vFun]; fun_prop
    exact this.continuousAt
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hW_cont (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hv4_cont (ε / (2 * (|s₀| ^ 5 + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
  have ht1 : dist (W t) (W t₀) < ε / 2 := h1 (lt_of_lt_of_le ht (min_le_left _ _))
  have ht2 : dist ((vFun t) ^ 4) ((vFun t₀) ^ 4) < ε / (2 * (|s₀| ^ 5 + 1)) :=
    h2 (lt_of_lt_of_le ht (min_le_right _ _))
  rw [Real.dist_eq] at ht1 ht2 ⊢
  have hstep := abs_sub_le_abs_phiV_sub (vFun t) (YYFun c t) s₀
  have hphi_eq : phiV (vFun t) (YYFun c t) - phiV (vFun t) s₀ =
      (W t - W t₀) + ((vFun t₀) ^ 4 - (vFun t) ^ 4) * s₀ ^ 5 := by
    have hinv1 : phiV (vFun t) (YYFun c t) = W t := phiV_inv (vFun t) (W t)
    have hinv0 : phiV (vFun t₀) s₀ = W t₀ := phiV_inv (vFun t₀) (W t₀)
    rw [hinv1, ← hinv0]
    dsimp only [phiV]
    ring
  rw [hphi_eq] at hstep
  have htri : |(W t - W t₀) + ((vFun t₀) ^ 4 - (vFun t) ^ 4) * s₀ ^ 5| ≤
      |W t - W t₀| + |(vFun t) ^ 4 - (vFun t₀) ^ 4| * |s₀| ^ 5 := by
    refine le_trans (abs_add_le _ _) (add_le_add le_rfl ?_)
    rw [abs_mul, abs_sub_comm, abs_pow]
  have hterm2 : |(vFun t) ^ 4 - (vFun t₀) ^ 4| * |s₀| ^ 5 < ε / 2 := by
    have hden : 0 < 2 * (|s₀| ^ 5 + 1) := by positivity
    have hle1 : |(vFun t) ^ 4 - (vFun t₀) ^ 4| * |s₀| ^ 5 ≤
        |(vFun t) ^ 4 - (vFun t₀) ^ 4| * (|s₀| ^ 5 + 1) := by
      nlinarith [abs_nonneg ((vFun t) ^ 4 - (vFun t₀) ^ 4)]
    have hlt2 : |(vFun t) ^ 4 - (vFun t₀) ^ 4| * (|s₀| ^ 5 + 1) < ε / 2 := by
      have := (lt_div_iff₀ hden).mp ht2
      linarith
    linarith
  linarith

lemma continuous_A_int : Continuous (fun c : Fin 5 → ℝ => ∫ t, vFun t * (YYFun c t) ^ 4 ∂mu) := by
  rw [Metric.continuous_iff]
  intro c₀ ε hε
  set M := ‖field5 c₀‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ, hc_cont⟩ := Metric.continuous_iff.mp continuous_field5 c₀
    (min 1 (ε / (4 * M ^ 3 + 1))) (lt_min zero_lt_one (by positivity))
  refine ⟨δ, hδ, fun c hc => ?_⟩
  have hW_lt : ‖field5 c - field5 c₀‖ < min 1 (ε / (4 * M ^ 3 + 1)) := by
    rw [← dist_eq_norm]; exact hc_cont c hc
  have hW_lt1 : ‖field5 c - field5 c₀‖ < 1 := lt_of_lt_of_le hW_lt (min_le_left _ _)
  have hW_ltε : ‖field5 c - field5 c₀‖ < ε / (4 * M ^ 3 + 1) := lt_of_lt_of_le hW_lt (min_le_right _ _)
  have hv_cont : Continuous vFun := (continuous_const.add continuous_subtype_val).div_const 2
  have hi1 : Integrable (fun t => vFun t * (YYFun c t) ^ 4) mu :=
    integrable_mu_of_continuous (hv_cont.mul ((continuous_YY_t c).pow 4))
  have hi2 : Integrable (fun t => vFun t * (YYFun c₀ t) ^ 4) mu :=
    integrable_mu_of_continuous (hv_cont.mul ((continuous_YY_t c₀).pow 4))
  rw [Real.dist_eq, ← integral_sub hi1 hi2]
  have hbd : |∫ t, (vFun t * (YYFun c t) ^ 4 - vFun t * (YYFun c₀ t) ^ 4) ∂mu| ≤
      ∫ t, |vFun t * (YYFun c t) ^ 4 - vFun t * (YYFun c₀ t) ^ 4| ∂mu :=
    MeasureTheory.abs_integral_le_integral_abs
  have hpt : ∀ t : ISet, |vFun t * (YYFun c t) ^ 4 - vFun t * (YYFun c₀ t) ^ 4| ≤
      4 * M ^ 3 * ‖field5 c - field5 c₀‖ := by
    intro t
    have hv_nn : 0 ≤ vFun t := by dsimp only [vFun]; linarith [t.property.1]
    have hv_le1 : vFun t ≤ 1 := by dsimp only [vFun]; linarith [t.property.2]
    set a := YYFun c t
    set b := YYFun c₀ t
    have hb_le : |b| ≤ M := by
      have h1 : |b| ≤ |field5 c₀ t| := abs_invFun_phiV_le (vFun t) (field5 c₀ t)
      have h2 : |field5 c₀ t| ≤ ‖field5 c₀‖ := ContinuousMap.norm_coe_le_norm (field5 c₀) t
      linarith
    have hab_le : |a - b| ≤ ‖field5 c - field5 c₀‖ :=
      le_trans (abs_invFun_phiV_sub_le (vFun t) (field5 c t) (field5 c₀ t))
        (ContinuousMap.norm_coe_le_norm (field5 c - field5 c₀) t)
    have ha_le : |a| ≤ M := by
      have h1 : |a| ≤ |field5 c t| := abs_invFun_phiV_le (vFun t) (field5 c t)
      have h2 : |field5 c t| ≤ ‖field5 c‖ := ContinuousMap.norm_coe_le_norm (field5 c) t
      have h3 : ‖field5 c‖ ≤ ‖field5 c - field5 c₀‖ + ‖field5 c₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (field5 c - field5 c₀) (field5 c₀)
      linarith
    have hpow : |a ^ 4 - b ^ 4| ≤ 4 * M ^ 3 * |a - b| := by
      have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
      rw [hfac, abs_mul]
      have hsum : |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| ≤ 4 * M ^ 3 := by
        have ht1 : |a ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha_le 3
        have ht2 : |a ^ 2 * b| ≤ M ^ 3 := by
          rw [abs_mul, abs_pow]
          have h2 : |a| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha_le 2
          nlinarith [mul_le_mul h2 hb_le (abs_nonneg _) (by positivity)]
        have ht3 : |a * b ^ 2| ≤ M ^ 3 := by
          rw [abs_mul, abs_pow]
          have h2 : |b| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb_le 2
          nlinarith [mul_le_mul ha_le h2 (by positivity) hM_pos.le]
        have ht4 : |b ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb_le 3
        have htri1 := abs_add_le (a ^ 3 + a ^ 2 * b + a * b ^ 2) (b ^ 3)
        have htri2 := abs_add_le (a ^ 3 + a ^ 2 * b) (a * b ^ 2)
        have htri3 := abs_add_le (a ^ 3) (a ^ 2 * b)
        linarith
      calc
        |a - b| * |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3|
          ≤ |a - b| * (4 * M ^ 3) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ = 4 * M ^ 3 * |a - b| := by ring
    rw [← mul_sub, abs_mul, abs_of_nonneg hv_nn]
    calc
      vFun t * |a ^ 4 - b ^ 4| ≤ 1 * (4 * M ^ 3 * |a - b|) :=
        mul_le_mul hv_le1 hpow (abs_nonneg _) zero_le_one
      _ = 4 * M ^ 3 * |a - b| := one_mul _
      _ ≤ 4 * M ^ 3 * ‖field5 c - field5 c₀‖ := mul_le_mul_of_nonneg_left hab_le (by positivity)
  have hint_le : ∫ t, |vFun t * (YYFun c t) ^ 4 - vFun t * (YYFun c₀ t) ^ 4| ∂mu ≤
      4 * M ^ 3 * ‖field5 c - field5 c₀‖ := by
    calc
      ∫ t, |vFun t * (YYFun c t) ^ 4 - vFun t * (YYFun c₀ t) ^ 4| ∂mu
        ≤ ∫ _ : ISet, 4 * M ^ 3 * ‖field5 c - field5 c₀‖ ∂mu :=
          integral_mono (integrable_mu_of_continuous
            (((hv_cont.mul ((continuous_YY_t c).pow 4)).sub (hv_cont.mul ((continuous_YY_t c₀).pow 4))).abs))
            (integrable_mu_of_continuous continuous_const) hpt
      _ = 4 * M ^ 3 * ‖field5 c - field5 c₀‖ * ∫ _ : ISet, (1 : ℝ) ∂mu := by
          have : (fun _ : ISet => 4 * M ^ 3 * ‖field5 c - field5 c₀‖) =
              fun _ => 4 * M ^ 3 * ‖field5 c - field5 c₀‖ * 1 := by ext; ring
          rw [this, integral_const_mul]
      _ = 4 * M ^ 3 * ‖field5 c - field5 c₀‖ := by rw [mu_univ_eq_one, mul_one]
  have hlt : 4 * M ^ 3 * ‖field5 c - field5 c₀‖ < ε := by
    have hden : 0 < 4 * M ^ 3 + 1 := by positivity
    have h1 : 4 * M ^ 3 * ‖field5 c - field5 c₀‖ ≤ 4 * M ^ 3 * (ε / (4 * M ^ 3 + 1)) :=
      mul_le_mul_of_nonneg_left hW_ltε.le (by positivity)
    have h2 : 4 * M ^ 3 * (ε / (4 * M ^ 3 + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    linarith
  linarith

lemma continuous_A : Continuous AFun :=
  continuous_const.mul continuous_A_int

lemma continuous_B_int : Continuous (fun c : Fin 5 → ℝ => ∫ t, (vFun t) ^ 5 * (YYFun c t) ^ 8 ∂mu) := by
  rw [Metric.continuous_iff]
  intro c₀ ε hε
  set M := ‖field5 c₀‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ, hc_cont⟩ := Metric.continuous_iff.mp continuous_field5 c₀
    (min 1 (ε / (8 * M ^ 7 + 1))) (lt_min zero_lt_one (by positivity))
  refine ⟨δ, hδ, fun c hc => ?_⟩
  have hW_lt : ‖field5 c - field5 c₀‖ < min 1 (ε / (8 * M ^ 7 + 1)) := by
    rw [← dist_eq_norm]; exact hc_cont c hc
  have hW_lt1 : ‖field5 c - field5 c₀‖ < 1 := lt_of_lt_of_le hW_lt (min_le_left _ _)
  have hW_ltε : ‖field5 c - field5 c₀‖ < ε / (8 * M ^ 7 + 1) := lt_of_lt_of_le hW_lt (min_le_right _ _)
  have hv_cont : Continuous vFun := (continuous_const.add continuous_subtype_val).div_const 2
  have hi1 : Integrable (fun t => (vFun t) ^ 5 * (YYFun c t) ^ 8) mu :=
    integrable_mu_of_continuous ((hv_cont.pow 5).mul ((continuous_YY_t c).pow 8))
  have hi2 : Integrable (fun t => (vFun t) ^ 5 * (YYFun c₀ t) ^ 8) mu :=
    integrable_mu_of_continuous ((hv_cont.pow 5).mul ((continuous_YY_t c₀).pow 8))
  rw [Real.dist_eq, ← integral_sub hi1 hi2]
  have hbd : |∫ t, ((vFun t) ^ 5 * (YYFun c t) ^ 8 - (vFun t) ^ 5 * (YYFun c₀ t) ^ 8) ∂mu| ≤
      ∫ t, |(vFun t) ^ 5 * (YYFun c t) ^ 8 - (vFun t) ^ 5 * (YYFun c₀ t) ^ 8| ∂mu :=
    MeasureTheory.abs_integral_le_integral_abs
  have hpt : ∀ t : ISet, |(vFun t) ^ 5 * (YYFun c t) ^ 8 - (vFun t) ^ 5 * (YYFun c₀ t) ^ 8| ≤
      8 * M ^ 7 * ‖field5 c - field5 c₀‖ := by
    intro t
    have hv_nn : 0 ≤ vFun t := by dsimp only [vFun]; linarith [t.property.1]
    have hv_le1 : vFun t ≤ 1 := by dsimp only [vFun]; linarith [t.property.2]
    have hv5_nn : 0 ≤ (vFun t) ^ 5 := pow_nonneg hv_nn 5
    have hv5_le1 : (vFun t) ^ 5 ≤ 1 := pow_le_one₀ hv_nn hv_le1
    set a := YYFun c t
    set b := YYFun c₀ t
    have hb_le : |b| ≤ M := by
      have h1 : |b| ≤ |field5 c₀ t| := abs_invFun_phiV_le (vFun t) (field5 c₀ t)
      have h2 : |field5 c₀ t| ≤ ‖field5 c₀‖ := ContinuousMap.norm_coe_le_norm (field5 c₀) t
      linarith
    have hab_le : |a - b| ≤ ‖field5 c - field5 c₀‖ :=
      le_trans (abs_invFun_phiV_sub_le (vFun t) (field5 c t) (field5 c₀ t))
        (ContinuousMap.norm_coe_le_norm (field5 c - field5 c₀) t)
    have ha_le : |a| ≤ M := by
      have h1 : |a| ≤ |field5 c t| := abs_invFun_phiV_le (vFun t) (field5 c t)
      have h2 : |field5 c t| ≤ ‖field5 c‖ := ContinuousMap.norm_coe_le_norm (field5 c) t
      have h3 : ‖field5 c‖ ≤ ‖field5 c - field5 c₀‖ + ‖field5 c₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (field5 c - field5 c₀) (field5 c₀)
      linarith
    have hpow : |a ^ 8 - b ^ 8| ≤ 8 * M ^ 7 * |a - b| := by
      have hfac : a ^ 8 - b ^ 8 = (a ^ 4 - b ^ 4) * (a ^ 4 + b ^ 4) := by ring
      have hfac4 : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
      rw [hfac, hfac4, abs_mul, abs_mul]
      have hsum4 : |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| ≤ 4 * M ^ 3 := by
        have ht1 : |a ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha_le 3
        have ht2 : |a ^ 2 * b| ≤ M ^ 3 := by
          rw [abs_mul, abs_pow]
          have h2 : |a| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha_le 2
          nlinarith [mul_le_mul h2 hb_le (abs_nonneg _) (by positivity)]
        have ht3 : |a * b ^ 2| ≤ M ^ 3 := by
          rw [abs_mul, abs_pow]
          have h2 : |b| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb_le 2
          nlinarith [mul_le_mul ha_le h2 (by positivity) hM_pos.le]
        have ht4 : |b ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb_le 3
        have htri1 := abs_add_le (a ^ 3 + a ^ 2 * b + a * b ^ 2) (b ^ 3)
        have htri2 := abs_add_le (a ^ 3 + a ^ 2 * b) (a * b ^ 2)
        have htri3 := abs_add_le (a ^ 3) (a ^ 2 * b)
        linarith
      have hsum8 : |a ^ 4 + b ^ 4| ≤ 2 * M ^ 4 := by
        have ht1 : |a ^ 4| ≤ M ^ 4 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha_le 4
        have ht2 : |b ^ 4| ≤ M ^ 4 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb_le 4
        linarith [abs_add_le (a ^ 4) (b ^ 4)]
      have hprod : |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| * |a ^ 4 + b ^ 4| ≤ 8 * M ^ 7 := by
        calc
          |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| * |a ^ 4 + b ^ 4|
            ≤ (4 * M ^ 3) * (2 * M ^ 4) := mul_le_mul hsum4 hsum8 (abs_nonneg _) (by positivity)
          _ = 8 * M ^ 7 := by ring
      calc
        |a - b| * |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| * |a ^ 4 + b ^ 4|
          = |a - b| * (|a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| * |a ^ 4 + b ^ 4|) := by ring
        _ ≤ |a - b| * (8 * M ^ 7) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ = 8 * M ^ 7 * |a - b| := by ring
    rw [← mul_sub, abs_mul, abs_of_nonneg hv5_nn]
    calc
      (vFun t) ^ 5 * |a ^ 8 - b ^ 8| ≤ 1 * (8 * M ^ 7 * |a - b|) :=
        mul_le_mul hv5_le1 hpow (abs_nonneg _) zero_le_one
      _ = 8 * M ^ 7 * |a - b| := one_mul _
      _ ≤ 8 * M ^ 7 * ‖field5 c - field5 c₀‖ := mul_le_mul_of_nonneg_left hab_le (by positivity)
  have hint_le : ∫ t, |(vFun t) ^ 5 * (YYFun c t) ^ 8 - (vFun t) ^ 5 * (YYFun c₀ t) ^ 8| ∂mu ≤
      8 * M ^ 7 * ‖field5 c - field5 c₀‖ := by
    calc
      ∫ t, |(vFun t) ^ 5 * (YYFun c t) ^ 8 - (vFun t) ^ 5 * (YYFun c₀ t) ^ 8| ∂mu
        ≤ ∫ _ : ISet, 8 * M ^ 7 * ‖field5 c - field5 c₀‖ ∂mu :=
          integral_mono (integrable_mu_of_continuous
            ((((hv_cont.pow 5).mul ((continuous_YY_t c).pow 8)).sub ((hv_cont.pow 5).mul ((continuous_YY_t c₀).pow 8))).abs))
            (integrable_mu_of_continuous continuous_const) hpt
      _ = 8 * M ^ 7 * ‖field5 c - field5 c₀‖ * ∫ _ : ISet, (1 : ℝ) ∂mu := by
          have : (fun _ : ISet => 8 * M ^ 7 * ‖field5 c - field5 c₀‖) =
              fun _ => 8 * M ^ 7 * ‖field5 c - field5 c₀‖ * 1 := by ext; ring
          rw [this, integral_const_mul]
      _ = 8 * M ^ 7 * ‖field5 c - field5 c₀‖ := by rw [mu_univ_eq_one, mul_one]
  have hlt : 8 * M ^ 7 * ‖field5 c - field5 c₀‖ < ε := by
    have hden : 0 < 8 * M ^ 7 + 1 := by positivity
    have h1 : 8 * M ^ 7 * ‖field5 c - field5 c₀‖ ≤ 8 * M ^ 7 * (ε / (8 * M ^ 7 + 1)) :=
      mul_le_mul_of_nonneg_left hW_ltε.le (by positivity)
    have h2 : 8 * M ^ 7 * (ε / (8 * M ^ 7 + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    linarith
  linarith

lemma continuous_B : Continuous BFun :=
  continuous_const.mul continuous_B_int

/-! ### Section 6: Compactness of K0 -/

noncomputable def capConst : ℝ :=
  277719101830822407068413473217364339758390514616179200088 / (2 : ℝ) ^ 192

def legalFun (c : Fin 5 → ℝ) : Prop :=
  c ≠ 0 ∧ residual5 c = 0 ∧
    (∀ t : ISet, 0 ≤ field5 c t ∧ vFun t * field5 c t ≤ 3 ∧
      (1 - vFun t) * field5 c t ≤ 12 / 25) ∧
    BFun c = 2 * AFun c / 7

def K0Set : Set (Fin 5 → ℝ) :=
  {c | legalFun c ∧ AFun c ≤ 250 * Real.pi ^ 2 * capConst}

lemma norm_field5_ge_of_mem_K0 {c : Fin 5 → ℝ} (hc : c ∈ K0Set) :
    (1 / 3 : ℝ) < ‖field5 c‖ := by
  rcases hc with ⟨⟨hne, hres, hband, _⟩, _⟩
  set W := field5 c
  have hG : graph5 c W := field5_spec c
  -- For EVERY j : ℕ, (j + 1) * cf W j = cf (ns W) j
  have hall : ∀ j : ℕ, ((j : ℝ) + 1) * cfFun W j = cfFun (nsFun W) j := by
    intro j
    by_cases hj : j < 5
    · have hri := congr_fun hres ⟨j, hj⟩
      dsimp only [residual5, Pi.zero_apply] at hri
      have hcf : cfFun W j = c ⟨j, hj⟩ := hG.1 ⟨j, hj⟩
      have hne0 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hdiv : cfFun (nsFun W) j / ((j : ℝ) + 1) = cfFun W j := by
        rw [hcf]; linarith
      rw [mul_comm]
      exact ((div_eq_iff hne0).mp hdiv).symm
    · exact hG.2 j (not_lt.mp hj)
  -- Show ∫ (W t)^2 ∂mu > 0 since c ≠ 0
  have hint_pos : 0 < ∫ t, (W t) ^ 2 ∂mu := by
    have hnn : 0 ≤ ∫ t, (W t) ^ 2 ∂mu := integral_nonneg (fun _ => sq_nonneg _)
    by_contra hle
    have hzero : ∫ t, (W t) ^ 2 ∂mu = 0 := le_antisymm (not_lt.mp hle) hnn
    have hW0 : W = 0 := field_eq_zero_of_l2_zero W hzero
    apply hne
    ext i
    rw [← hG.1 i, hW0]
    change ∫ t, (0 : ℝ) * UFun i.val t ∂mu = 0
    simp
  -- Pointwise unclamped cubic bound: 0 <= ns W t <= 5 * (W t)^3 <= 5 * ‖W‖^2 * W t
  have hns_le : ∀ t : ISet, (nsFun W t) ^ 2 ≤ 25 * ‖W‖ ^ 4 * (W t) ^ 2 := by
    intro t
    obtain ⟨hWnn, hvW, h1vW⟩ := hband t
    have hv_nn : 0 ≤ vFun t := by dsimp only [vFun]; linarith [t.property.1]
    have hv_le1 : vFun t ≤ 1 := by dsimp only [vFun]; linarith [t.property.2]
    by_cases hv0 : vFun t = 0
    · have h0 : nsFun W t = 0 := by simp [nsFun, srcFun, hv0]
      rw [h0, zero_pow two_ne_zero]
      positivity
    · have hv_pos : 0 < vFun t := lt_of_le_of_ne hv_nn (Ne.symm hv0)
      have hb_pos : 0 < bOfV (vFun t) := bOfV_pos hv_pos hv_le1
      set z := vFun t * W t
      have hz_nn : 0 ≤ z := mul_nonneg hv_nn hWnn
      have hz_le_b : z ≤ bOfV (vFun t) := by
        dsimp only [bOfV]
        split_ifs with hv1
        · exact hvW
        · refine le_min hvW ?_
          have h1v : 0 < 1 - vFun t := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm hv1)))
          rw [le_div_iff₀ h1v]
          have : z * (1 - vFun t) = vFun t * ((1 - vFun t) * W t) := by dsimp only [z]; ring
          rw [this]
          nlinarith
      have hclamp : max (-bOfV (vFun t)) (min (bOfV (vFun t)) z) = z := by
        rw [min_eq_right hz_le_b, max_eq_right (by linarith)]
      have hns_eq : nsFun W t = 5 / (vFun t) ^ 2 * (wFun z) ^ 3 := by
        dsimp only [nsFun, srcFun]
        rw [if_neg hv0, hclamp]
        ring
      have hy_nn : 0 ≤ wFun z := by
        have hmono : wFun 0 ≤ wFun z := (w_strictMono.monotone) hz_nn
        rwa [w_zero] at hmono
      have hy_le : wFun z ≤ z := by
        have hgw : wFun z + (wFun z) ^ 5 = z := w_spec z
        have h5 : 0 ≤ (wFun z) ^ 5 := pow_nonneg hy_nn 5
        linarith
      have hns_nn : 0 ≤ nsFun W t := by rw [hns_eq]; positivity
      have hns_cub : nsFun W t ≤ 5 * (W t) ^ 3 := by
        rw [hns_eq]
        have hy3 : (wFun z) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hy_nn hy_le 3
        calc
          5 / (vFun t) ^ 2 * (wFun z) ^ 3
            ≤ 5 / (vFun t) ^ 2 * z ^ 3 := mul_le_mul_of_nonneg_left hy3 (by positivity)
          _ = 5 * vFun t * (W t) ^ 3 := by dsimp only [z]; field_simp [hv_pos.ne']
          _ ≤ 5 * 1 * (W t) ^ 3 := by nlinarith [pow_nonneg hWnn 3]
          _ = 5 * (W t) ^ 3 := by ring
      have hWt_le : W t ≤ ‖W‖ := by
        have := ContinuousMap.norm_coe_le_norm W t
        rw [Real.norm_eq_abs, abs_of_nonneg hWnn] at this
        exact this
      have hW2_le : (W t) ^ 2 ≤ ‖W‖ ^ 2 := pow_le_pow_left₀ hWnn hWt_le 2
      have hns_lin : nsFun W t ≤ 5 * ‖W‖ ^ 2 * W t := by
        calc
          nsFun W t ≤ 5 * (W t) ^ 3 := hns_cub
          _ = 5 * (W t) ^ 2 * W t := by ring
          _ ≤ 5 * ‖W‖ ^ 2 * W t := by nlinarith
      have hsq := pow_le_pow_left₀ hns_nn hns_lin 2
      linarith [show (5 * ‖W‖ ^ 2 * W t) ^ 2 = 25 * ‖W‖ ^ 4 * (W t) ^ 2 by ring]
  -- Apply Parseval to get ∫ W^2 ≤ 25 * ‖W‖^4 * ∫ W^2
  have hP := parseval_field W
  have hbd : ∀ M : ℕ, ∑ j ∈ Finset.range M, (cfFun W j) ^ 2 ≤
      25 * ‖W‖ ^ 4 * ∫ t, (W t) ^ 2 ∂mu := by
    intro M
    have h1 : ∑ j ∈ Finset.range M, (cfFun W j) ^ 2 ≤
        ∑ j ∈ Finset.range M, (cfFun (nsFun W) j) ^ 2 := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hj1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        nlinarith
      have hsq : ((j : ℝ) + 1) ^ 2 * (cfFun W j) ^ 2 = (cfFun (nsFun W) j) ^ 2 := by
        rw [← mul_pow, hall j]
      nlinarith [sq_nonneg (cfFun W j)]
    have hbes := bessel_cf (nsFun W) (continuous_ns W) M
    have hint : ∫ t, (nsFun W t) ^ 2 ∂mu ≤ 25 * ‖W‖ ^ 4 * ∫ t, (W t) ^ 2 ∂mu := by
      rw [← integral_const_mul]
      exact integral_mono (integrable_mu_of_continuous ((continuous_ns W).pow 2))
        (integrable_mu_of_continuous (continuous_const.mul (W.continuous.pow 2))) hns_le
    linarith
  have hlim : ∫ t, (W t) ^ 2 ∂mu ≤ 25 * ‖W‖ ^ 4 * ∫ t, (W t) ^ 2 ∂mu := by
    have htend : Tendsto (fun M => ∑ j ∈ Finset.range M, (cfFun W j) ^ 2) atTop
        (𝓝 (∫ t, (W t) ^ 2 ∂mu)) := by
      simpa [hP.2] using hP.1.hasSum.tendsto_sum_nat
    exact le_of_tendsto htend (Filter.Eventually.of_forall hbd)
  have h25 : 1 ≤ 25 * ‖W‖ ^ 4 := by nlinarith
  by_contra hle
  push Not at hle
  have h4 : ‖W‖ ^ 4 ≤ (1 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg W) hle 4
  norm_num at h4
  linarith

lemma isClosed_K0 : IsClosed K0Set := by
  have hres_cl : IsClosed {c : Fin 5 → ℝ | residual5 c = 0} :=
    isClosed_eq continuous_residual5 continuous_const
  have hband_cl : IsClosed {c : Fin 5 → ℝ | ∀ t : ISet,
      0 ≤ field5 c t ∧ vFun t * field5 c t ≤ 3 ∧ (1 - vFun t) * field5 c t ≤ 12 / 25} := by
    have hrew : {c : Fin 5 → ℝ | ∀ t : ISet,
        0 ≤ field5 c t ∧ vFun t * field5 c t ≤ 3 ∧ (1 - vFun t) * field5 c t ≤ 12 / 25} =
        ⋂ t : ISet, ({c : Fin 5 → ℝ | 0 ≤ field5 c t} ∩
          {c : Fin 5 → ℝ | vFun t * field5 c t ≤ 3} ∩
          {c : Fin 5 → ℝ | (1 - vFun t) * field5 c t ≤ 12 / 25}) := by
      ext c; simp [and_assoc]
    rw [hrew]
    refine isClosed_iInter (fun t => ?_)
    have hev : Continuous (fun c : Fin 5 → ℝ => field5 c t) := by
      have heval : Continuous (fun W : FieldT => W t) := by
        rw [Metric.continuous_iff]
        intro W₀ ε hε
        refine ⟨ε, hε, fun W hW => ?_⟩
        rw [Real.dist_eq]
        have h1 : |W t - W₀ t| ≤ ‖W - W₀‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (W - W₀) t
        rw [dist_eq_norm] at hW
        exact lt_of_le_of_lt h1 hW
      exact heval.comp continuous_field5
    refine ((isClosed_le continuous_const hev).inter
      (isClosed_le (continuous_const.mul hev) continuous_const)).inter
      (isClosed_le (continuous_const.mul hev) continuous_const)
  have hBA_cl : IsClosed {c : Fin 5 → ℝ | BFun c = 2 * AFun c / 7} :=
    isClosed_eq continuous_B ((continuous_const.mul continuous_A).div_const 7)
  have hAcap_cl : IsClosed {c : Fin 5 → ℝ | AFun c ≤ 250 * Real.pi ^ 2 * capConst} :=
    isClosed_le continuous_A continuous_const
  have hnorm_cl : IsClosed {c : Fin 5 → ℝ | (1 / 3 : ℝ) ≤ ‖field5 c‖} :=
    isClosed_le continuous_const (continuous_norm.comp continuous_field5)
  have hK0_eq : K0Set =
      {c : Fin 5 → ℝ | (1 / 3 : ℝ) ≤ ‖field5 c‖} ∩
      {c : Fin 5 → ℝ | residual5 c = 0} ∩
      {c : Fin 5 → ℝ | ∀ t : ISet, 0 ≤ field5 c t ∧ vFun t * field5 c t ≤ 3 ∧
        (1 - vFun t) * field5 c t ≤ 12 / 25} ∩
      {c : Fin 5 → ℝ | BFun c = 2 * AFun c / 7} ∩
      {c : Fin 5 → ℝ | AFun c ≤ 250 * Real.pi ^ 2 * capConst} := by
    ext c
    simp only [K0Set, legalFun, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · intro hc
      have hgt := norm_field5_ge_of_mem_K0 hc
      exact ⟨⟨⟨⟨hgt.le, hc.1.2.1⟩, hc.1.2.2.1⟩, hc.1.2.2.2⟩, hc.2⟩
    · rintro ⟨⟨⟨⟨hge, hres⟩, hband⟩, hBA⟩, hcap⟩
      have hcne : c ≠ 0 := by
        intro hc0
        rw [hc0, field5_zero, norm_zero] at hge
        norm_num at hge
      exact ⟨⟨hcne, hres, hband, hBA⟩, hcap⟩
  rw [hK0_eq]
  exact (((hnorm_cl.inter hres_cl).inter hband_cl).inter hBA_cl).inter hAcap_cl

lemma K0_subset_box : K0Set ⊆ Set.pi Set.univ (fun _ : Fin 5 => Set.Icc (-(87 / 5) : ℝ) (87 / 5)) := by
  intro c hc i _
  have hband := hc.1.2.2.1
  have hG := field5_spec c
  have hW_bd : ∀ t : ISet, |field5 c t| ≤ 87 / 25 := by
    intro t
    obtain ⟨hnn, hvW, h1vW⟩ := hband t
    rw [abs_of_nonneg hnn]
    linarith
  have hci : |c i| ≤ 87 / 5 := by
    rw [← hG.1 i]
    dsimp only [cfFun]
    have h1 : |∫ t, field5 c t * UFun i.val t ∂mu| ≤ ∫ t, |field5 c t * UFun i.val t| ∂mu :=
      MeasureTheory.abs_integral_le_integral_abs
    have hi_le : ((i.val : ℝ) + 1) ≤ 5 := by exact_mod_cast (by omega : i.val + 1 ≤ 5)
    have hpt : ∀ t : ISet, |field5 c t * UFun i.val t| ≤ 87 / 5 := by
      intro t
      rw [abs_mul]
      have hU : |UFun i.val t| ≤ 5 := le_trans (abs_U_le i.val t) hi_le
      calc
        |field5 c t| * |UFun i.val t| ≤ (87 / 25 : ℝ) * 5 :=
          mul_le_mul (hW_bd t) hU (abs_nonneg _) (by norm_num)
        _ = 87 / 5 := by norm_num
    have hint : ∫ t, |field5 c t * UFun i.val t| ∂mu ≤ 87 / 5 := by
      calc
        ∫ t, |field5 c t * UFun i.val t| ∂mu
          ≤ ∫ _ : ISet, (87 / 5 : ℝ) ∂mu :=
            integral_mono (integrable_mu_of_continuous (((field5 c).continuous.mul (continuous_U i.val)).abs))
              (integrable_mu_of_continuous continuous_const) hpt
        _ = (87 / 5 : ℝ) * ∫ _ : ISet, (1 : ℝ) ∂mu := by
            have : (fun _ : ISet => (87 / 5 : ℝ)) = fun _ => (87 / 5 : ℝ) * 1 := by ext; ring
            rw [this, integral_const_mul]
        _ = 87 / 5 := by rw [mu_univ_eq_one, mul_one]
    linarith
  exact abs_le.mp hci

lemma isCompact_K0 : IsCompact K0Set :=
  (isCompact_univ_pi (fun _ : Fin 5 => isCompact_Icc)).of_isClosed_subset isClosed_K0 K0_subset_box

end Route256Part02Helpers
