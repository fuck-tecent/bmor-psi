import Mathlib
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.RankinCover

open Finset BigOperators

namespace Merikoski4

/-!
Asymptotic instantiation of `exists_rankin_cover_of_blocks` for all sufficiently large `X`.
-/

/-- Extract `m` distinct elements from any `Finset ℕ` of cardinality `≥ m`. -/
lemma exists_inj_fin_of_card_ge {S : Finset ℕ} {m : ℕ} (hcard : m ≤ S.card) :
    ∃ f : Fin m → ℕ, Function.Injective f ∧ ∀ k : Fin m, f k ∈ S := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have heq : Fintype.card (Fin m) = Fintype.card T := by simp [hTcard]
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq heq
  exact ⟨fun k => (e k).1, fun k1 k2 h => e.injective (Subtype.ext h), fun k => hTsub (e k).2⟩

/-- Elementary log domination: for any `C > 0` and `k : ℕ`, `(log t)^k ≤ C * t^(1/4)` for large `t`. -/
lemma eventually_log_pow_le_rpow {C α : ℝ} (hC : 0 < C) (hα : 0 < α) (k : ℕ) :
    ∃ T0 : ℝ, 100 ≤ T0 ∧ ∀ t : ℝ, T0 ≤ t → (Real.log t) ^ k ≤ C * t ^ α := by
  set β : ℝ := α / (2 * ((k : ℝ) + 1))
  have hβ : 0 < β := by dsimp only [β]; positivity
  set B : ℝ := max 1 ((1 / β) ^ k / C)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  refine ⟨max 100 (B ^ ((α / 2)⁻¹)), le_max_left _ _, fun t ht => ?_⟩
  have ht100 : (100 : ℝ) ≤ t := (le_max_left _ _).trans ht
  have htpos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlog_le : Real.log t ≤ (1 / β) * t ^ β := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos htpos β)
    rw [Real.log_rpow htpos β] at h1
    have h2 : β * Real.log t ≤ t ^ β := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hβ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, ← one_div] at h3
    exact h3
  have hkβ : β * (k : ℝ) ≤ α / 2 := by
    dsimp only [β]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hpow : (Real.log t) ^ k ≤ (1 / β) ^ k * t ^ (α / 2) := by
    calc (Real.log t) ^ k ≤ ((1 / β) * t ^ β) ^ k := pow_le_pow_left₀ (Real.log_nonneg ht1) hlog_le k
      _ = (1 / β) ^ k * (t ^ β) ^ k := mul_pow _ _ _
      _ = (1 / β) ^ k * t ^ (β * (k : ℝ)) := by rw [← Real.rpow_natCast (t ^ β) k, ← Real.rpow_mul htpos.le]
      _ ≤ (1 / β) ^ k * t ^ (α / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hkβ) (by positivity)
  have hB_le : (1 / β) ^ k / C ≤ t ^ (α / 2) := (le_max_right _ _).trans <| by
    have h1 : B ^ ((α / 2)⁻¹) ≤ t := (le_max_right _ _).trans ht
    calc B = (B ^ ((α / 2)⁻¹)) ^ (α / 2) := by
          rw [← Real.rpow_mul hBpos.le, inv_mul_cancel₀ (by positivity), Real.rpow_one]
      _ ≤ t ^ (α / 2) := Real.rpow_le_rpow (Real.rpow_nonneg hBpos.le _) h1 (by positivity)
  have h1 : (1 / β) ^ k ≤ C * t ^ (α / 2) := by rwa [div_le_iff₀' hC] at hB_le
  calc (Real.log t) ^ k ≤ (1 / β) ^ k * t ^ (α / 2) := hpow
    _ ≤ (C * t ^ (α / 2)) * t ^ (α / 2) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg htpos.le _)
    _ = C * t ^ α := by rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring

/-- Bound `eulerInv ((Icc 2 z).filter Nat.Prime) ≤ C_e * log z` for all `z ≥ 4`, via Mertens 3rd theorem. -/
lemma exists_eulerInv_prime_le :
    ∃ C_e : ℝ, 1 ≤ C_e ∧ ∀ z : ℕ, 4 ≤ z →
      eulerInv ((Finset.Icc 2 z).filter Nat.Prime) ≤ C_e * Real.log (z : ℝ) := by
  have hlim := ChenMertens.mertens_third_asymptotic
  rw [Metric.tendsto_nhds] at hlim
  obtain ⟨Z0, hZ0⟩ := Filter.eventually_atTop.mp (hlim (Real.exp (-Real.eulerMascheroniConstant) / 2)
    (div_pos (Real.exp_pos _) two_pos))
  set N0 := max 4 (Nat.ceil Z0 + 1)
  -- For `z ≤ N0`, bound `eulerInv ((Icc 2 z).filter Prime)` by `eulerInv ((Icc 2 N0).filter Prime)`.
  set C_small := eulerInv ((Finset.Icc 2 N0).filter Nat.Prime)
  set C_big := 4 * Real.exp Real.eulerMascheroniConstant
  refine ⟨max 1 (max C_small C_big), le_max_left _ _, fun z hz => ?_⟩
  have hzR : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz_ge1 : (1 : ℝ) ≤ Real.log (z : ℝ) := by
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_two_gt_d9]
    exact h4.trans (Real.log_le_log (by norm_num) hzR)
  by_cases hbig : N0 ≤ z
  · have hz_geZ0 : Z0 ≤ ((z + 1 : ℕ) : ℝ) := by
      have h1 : Nat.ceil Z0 ≤ z := (le_max_right 4 _).trans hbig |> fun h => by omega
      exact (Nat.le_ceil Z0).trans (by exact_mod_cast (show Nat.ceil Z0 ≤ z + 1 by omega))
    have hdist := hZ0 ((z + 1 : ℕ) : ℝ) hz_geZ0
    rw [Real.dist_eq, abs_lt] at hdist
    have hset : (Finset.range (Nat.ceil ((z + 1 : ℕ) : ℝ))).filter Nat.Prime =
        (Finset.Icc 2 z).filter Nat.Prime := by
      rw [Nat.ceil_natCast]; ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2.two_le, by omega⟩, h2⟩
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h3⟩
    rw [hset] at hdist
    have hprod_ge : Real.exp (-Real.eulerMascheroniConstant) / 2 ≤
        Real.log ((z + 1 : ℕ) : ℝ) * ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
      linarith [hdist.1]
    have hprod_pos : 0 < ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
      refine Finset.prod_pos fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have heu_eq : eulerInv ((Finset.Icc 2 z).filter Nat.Prime) =
        (∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ)))⁻¹ := by
      unfold eulerInv; rw [Finset.prod_inv_distrib]
    rw [heu_eq]
    have hlog_ratio : Real.log ((z + 1 : ℕ) : ℝ) ≤ 2 * Real.log (z : ℝ) := by
      have hz2 : ((z + 1 : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by push_cast; nlinarith
      have h1 := Real.log_le_log (by positivity) hz2
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hinv_le : (∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ)))⁻¹ ≤
        2 * Real.exp Real.eulerMascheroniConstant * Real.log ((z + 1 : ℕ) : ℝ) := by
      rw [inv_le_iff_one_le_mul₀' hprod_pos]
      have hexp_mul : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h1 := mul_le_mul_of_nonneg_left hprod_ge (show (0 : ℝ) ≤ 2 * Real.exp Real.eulerMascheroniConstant by positivity)
      have hre1 : 2 * Real.exp Real.eulerMascheroniConstant * (Real.exp (-Real.eulerMascheroniConstant) / 2) = 1 := by
        linarith [hexp_mul]
      linarith [h1, hre1, show 2 * Real.exp Real.eulerMascheroniConstant *
        (Real.log ((z + 1 : ℕ) : ℝ) * ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ))) =
        2 * Real.exp Real.eulerMascheroniConstant * Real.log ((z + 1 : ℕ) : ℝ) *
          ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ)) by ring]
    have h2 : 2 * Real.exp Real.eulerMascheroniConstant * Real.log ((z + 1 : ℕ) : ℝ) ≤
        C_big * Real.log (z : ℝ) := by
      dsimp only [C_big]
      have := mul_le_mul_of_nonneg_left hlog_ratio (show (0 : ℝ) ≤ 2 * Real.exp Real.eulerMascheroniConstant by positivity)
      linarith
    have h3 : C_big ≤ max 1 (max C_small C_big) := (le_max_right _ _).trans (le_max_right _ _)
    exact hinv_le.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (by linarith)))
  · have hz_le : z ≤ N0 := by omega
    have hsub : (Finset.Icc 2 z).filter Nat.Prime ⊆ (Finset.Icc 2 N0).filter Nat.Prime := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hI, hpp⟩
      rcases Finset.mem_Icc.mp hI with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans hz_le⟩, hpp⟩
    have heu_le : eulerInv ((Finset.Icc 2 z).filter Nat.Prime) ≤ C_small := by
      dsimp only [C_small]; unfold eulerInv
      rw [← Finset.prod_sdiff hsub]
      refine le_mul_of_one_le_left (eulerInv_pos fun p hp => (Finset.mem_filter.mp hp).2).le ?_
      calc
        (1 : ℝ) = ∏ _p ∈ ((Finset.Icc 2 N0).filter Nat.Prime) \ ((Finset.Icc 2 z).filter Nat.Prime), (1 : ℝ) := by
          simp
        _ ≤ ∏ p ∈ ((Finset.Icc 2 N0).filter Nat.Prime) \ ((Finset.Icc 2 z).filter Nat.Prime), (1 - 1 / (p : ℝ))⁻¹ :=
          TZPS.prod_le_prod_nonneg (fun _ _ => zero_le_one) fun p hp => by
            have hpp := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
            have hpos : 0 < 1 - 1 / (p : ℝ) := by
              have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
              linarith
            have h1p : 0 < 1 / (p : ℝ) := by positivity
            rw [one_le_inv₀ hpos]; linarith
    have hCs_nn : 0 ≤ C_small := (eulerInv_pos fun p hp => (Finset.mem_filter.mp hp).2).le
    have h1 : C_small ≤ C_small * Real.log (z : ℝ) := le_mul_of_one_le_right hCs_nn hlogz_ge1
    have h2 : C_small ≤ max 1 (max C_small C_big) := (le_max_left _ _).trans (le_max_right _ _)
    exact heu_le.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith)))

/-- Helper: `Real.log (Real.log t) ≤ t ^ α` eventually, via `eventually_log_pow_le_rpow`. -/
lemma eventually_prime_recip_between {C_target : ℝ} :
    ∃ D0 : ℕ, 1000 ≤ D0 ∧ ∀ D : ℕ, D0 ≤ D →
      let z0 : ℕ := ⌊(Real.log (D : ℝ)) ^ 2⌋₊
      let z1 : ℕ := ⌊Real.exp (Real.log (D : ℝ) / (12 * Real.log (Real.log (D : ℝ))))⌋₊
      2 ≤ z0 ∧ z0 < z1 ∧ z1 ≤ D / 2 ∧
        C_target ≤ ∑ p ∈ (Finset.Ioc z0 z1).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  obtain ⟨M, C, hC, hmert⟩ := ChenMertens.mertens_reciprocal_sum
  set T : ℝ := max 10 (C_target + 2 * C + 10)
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  -- Choose `D0` large enough that `log D` dominates `(log log D)^3 * exp(T)`!
  obtain ⟨L0, hL0_100, hL0⟩ := eventually_log_pow_le_rpow
    (C := (1 : ℝ) / (48 * Real.exp T)) (α := 1 / 2) (by positivity) (by norm_num) 2
  set D0 : ℕ := max 1000 (Nat.ceil (Real.exp (max L0 (Real.exp (max 100 (Real.exp T))))))
  refine ⟨D0, le_max_left _ _, fun D hD => ?_⟩
  have hD1000 : 1000 ≤ D := (le_max_left _ _).trans hD
  have hDR : (1000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1000
  set L : ℝ := Real.log (D : ℝ)
  have hL_ge : max L0 (Real.exp (max 100 (Real.exp T))) ≤ L := by
    have h1 : Real.exp (max L0 (Real.exp (max 100 (Real.exp T)))) ≤ (D : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1000 _).trans hD)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL_geL0 : L0 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_ge100 : (100 : ℝ) ≤ L := hL0_100.trans hL_geL0
  have hlogL_ge100 : (100 : ℝ) ≤ Real.log L := by
    have h1 : Real.exp (max 100 (Real.exp T)) ≤ L := (le_max_right _ _).trans hL_ge
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    exact (le_max_left _ _).trans h2
  have hlogL_pos : 0 < Real.log L := by linarith
  have hL_sq : (Real.log L) ^ 2 ≤ (1 / (48 * Real.exp T)) * L ^ (1 / 2 : ℝ) := hL0 L hL_geL0
  have hL_half_le : L ^ (1 / 2 : ℝ) ≤ L := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have harg_ge : 4 * Real.exp T * Real.log L ≤ L / (12 * Real.log L) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (48 * Real.exp T) * (Real.log L) ^ 2 ≤ L ^ (1 / 2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hL_sq (show (0 : ℝ) ≤ 48 * Real.exp T by positivity)
      have hre : (48 * Real.exp T) * (1 / (48 * Real.exp T) * L ^ (1 / 2 : ℝ)) = L ^ (1 / 2 : ℝ) := by
        field_simp [(Real.exp_pos T).ne']
      linarith
    have h2 : 4 * Real.exp T * Real.log L * (12 * Real.log L) = 48 * Real.exp T * (Real.log L) ^ 2 := by ring
    linarith
  have harg_ge10 : (10 : ℝ) ≤ L / (12 * Real.log L) := by
    have h1 : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp hT_pos.le
    nlinarith
  set z0 : ℕ := ⌊L ^ 2⌋₊
  set z1 : ℕ := ⌊Real.exp (L / (12 * Real.log L))⌋₊
  have hz0_ge : (2 : ℕ) ≤ z0 := Nat.le_floor (by norm_num; nlinarith)
  have hz0_le : (z0 : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
  have hz0_gt : L ^ 2 - 1 < (z0 : ℝ) := Nat.sub_one_lt_floor _
  have hz1_gt : Real.exp (L / (12 * Real.log L)) - 1 < (z1 : ℝ) := Nat.sub_one_lt_floor _
  have hz1_le : (z1 : ℝ) ≤ Real.exp (L / (12 * Real.log L)) := Nat.floor_le (Real.exp_pos _).le
  have hexp_ge_2L2 : 2 * L ^ 2 ≤ Real.exp (L / (12 * Real.log L)) := by
    have hlog2L2 : Real.log (2 * L ^ 2) ≤ 3 * Real.log L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast
      have hlog2 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have h1 : 3 * Real.log L ≤ L / (12 * Real.log L) := by
      have : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp hT_pos.le
      nlinarith
    calc 2 * L ^ 2 = Real.exp (Real.log (2 * L ^ 2)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (L / (12 * Real.log L)) := Real.exp_le_exp.mpr (by linarith)
  have hz0_lt_z1 : z0 < z1 := by
    have hR : (z0 : ℝ) < (z1 : ℝ) := by nlinarith
    exact_mod_cast hR
  have hz1_le_D2 : z1 ≤ D / 2 := by
    have h1 : L / (12 * Real.log L) ≤ L - Real.log 4 := by
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have hdiv_le : L / (12 * Real.log L) ≤ L / 2 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      linarith
    have hexp_le : Real.exp (L / (12 * Real.log L)) ≤ (D : ℝ) / 4 := by
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_sub, Real.exp_log (by linarith : (0 : ℝ) < (D : ℝ)), Real.exp_log (by norm_num)] at h2
      exact h2
    have hR : (z1 : ℝ) ≤ (D : ℝ) / 4 := hz1_le.trans hexp_le
    have h4 : 4 * z1 ≤ D := by
      have : (4 : ℝ) * (z1 : ℝ) ≤ (D : ℝ) := by linarith
      exact_mod_cast this
    omega
  refine ⟨hz0_ge, hz0_lt_z1, hz1_le_D2, ?_⟩
  -- Apply `hmert` at `z1` and `z0`
  have hz0_ge2 : (2 : ℝ) ≤ (z0 : ℝ) := by exact_mod_cast hz0_ge
  have hz1_ge2 : (2 : ℝ) ≤ (z1 : ℝ) := by exact_mod_cast (hz0_ge.trans hz0_lt_z1.le)
  have hm0 := hmert (z0 : ℝ) hz0_ge2
  have hm1 := hmert (z1 : ℝ) hz1_ge2
  rw [Nat.floor_natCast] at hm0 hm1
  have hdiff_sum : (∑ p ∈ (Finset.Ioc z0 z1).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ (Finset.range (z1 + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (∑ p ∈ (Finset.range (z0 + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
    have hdisj : Disjoint ((Finset.range (z0 + 1)).filter Nat.Prime) ((Finset.Ioc z0 z1).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
    have hunion : (Finset.range (z1 + 1)).filter Nat.Prime =
        (Finset.range (z0 + 1)).filter Nat.Prime ∪ (Finset.Ioc z0 z1).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; by_cases hp : p ≤ z0
        · exact Or.inl ⟨by omega, h2⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩) <;> exact ⟨by omega, h2⟩
    rw [hunion, Finset.sum_union hdisj]; ring
  rw [hdiff_sum]
  rw [abs_le] at hm0 hm1
  have hlogz0_ge1 : (1 : ℝ) ≤ Real.log (z0 : ℝ) := by
    have h4 : (4 : ℝ) ≤ (z0 : ℝ) := by nlinarith
    have hl4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
    exact hl4.trans (Real.log_le_log (by norm_num) h4)
  have hlogz1_ge1 : (1 : ℝ) ≤ Real.log (z1 : ℝ) := hlogz0_ge1.trans (Real.log_le_log (by linarith) (by exact_mod_cast hz0_lt_z1.le))
  have hC0 : C / Real.log (z0 : ℝ) ≤ C := div_le_self hC.le hlogz0_ge1
  have hC1 : C / Real.log (z1 : ℝ) ≤ C := div_le_self hC.le hlogz1_ge1
  -- Show `log(log z1) - log(log z0) ≥ T`
  have hlogz0_le : Real.log (z0 : ℝ) ≤ 2 * Real.log L := by
    calc Real.log (z0 : ℝ) ≤ Real.log (L ^ 2) := Real.log_le_log (by linarith) hz0_le
      _ = 2 * Real.log L := by rw [Real.log_pow]; push_cast; ring
  have hlogz1_ge : 2 * Real.exp T * Real.log L ≤ Real.log (z1 : ℝ) := by
    have hz1_half : Real.exp (L / (12 * Real.log L)) / 2 ≤ (z1 : ℝ) := by
      have hexp2 : (2 : ℝ) ≤ Real.exp (L / (12 * Real.log L)) := by nlinarith
      linarith
    have hlog_half : L / (12 * Real.log L) - Real.log 2 ≤ Real.log (z1 : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hz1_half
      rwa [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp hT_pos.le
    nlinarith
  have hlog_ratio : T ≤ Real.log (Real.log (z1 : ℝ)) - Real.log (Real.log (z0 : ℝ)) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have hdiv : Real.exp T ≤ Real.log (z1 : ℝ) / Real.log (z0 : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      calc Real.exp T * Real.log (z0 : ℝ) ≤ Real.exp T * (2 * Real.log L) :=
            mul_le_mul_of_nonneg_left hlogz0_le (Real.exp_pos T).le
        _ = 2 * Real.exp T * Real.log L := by ring
        _ ≤ Real.log (z1 : ℝ) := hlogz1_ge
    have h1 := Real.log_le_log (Real.exp_pos T) hdiv
    rwa [Real.log_exp] at h1
  have hT_ge : C_target + 2 * C ≤ T := by
    have : C_target + 2 * C + 10 ≤ T := le_max_right _ _
    linarith
  linarith

set_option maxHeartbeats 1600000 in
/-- Main asymptotic Rankin 4-block covering theorem:
Given strictly increasing `β : Fin 4 → ℝ`, `ε > 0`, and `m ≥ 1`, for all sufficiently large `X`,
there exist 4 disjoint blocks of `m` primes in `(β'_r log X, (β'_r + ε') log X)`, `Wbad`, and `v0`
such that `W' = primorial D * Wbad ≤ X^(7 * 10⁻⁸)` covers all `t ∈ [1, Hmax] \ H` while keeping
all `v0 + h` coprime to `W'` and all `{n + h}` pairwise coprime outside `W'`. -/
theorem exists_rankin_four_block_cover (β : Fin 4 → ℝ)
    (hβ : ∀ i j : Fin 4, i < j → β i < β j)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) (hm : 1 ≤ m) :
    let β' : Fin 4 → ℝ := fun r => β r - β 0 + 1
    let B : ℝ := β' 3 + 1
    let gapMin : ℝ := min (β' 1 - β' 0) (min (β' 2 - β' 1) (β' 3 - β' 2))
    let ε' : ℝ := min (ε / 4) (min (gapMin / 4) ((10 : ℝ)⁻¹ ^ 8 / 2))
    ∃ X0 : ℕ, 1000 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      let D : ℕ := ⌊(10 : ℝ)⁻¹ ^ 8 * Real.log (X : ℝ)⌋₊
      let Hmax : ℕ := ⌊B * Real.log (X : ℝ)⌋₊
      ∃ (h : Fin 4 → Fin m → ℕ) (Wbad v0 : ℕ),
        let W' : ℕ := TZPS.primorial D * Wbad
        100 ≤ D ∧ D ≤ Hmax ∧ v0 < W' ∧ 2 ∣ W' ∧ 3 ∣ W' ∧
        (W' : ℝ) ≤ (X : ℝ) ^ ((7 : ℝ) / (10 ^ 8 : ℝ)) ∧
        Wbad ≤ (Hmax + 1) ^ ((4 * m) ^ 2) ∧
        (∀ p ∈ Wbad.primeFactors, D < p ∧ p ≤ Hmax) ∧
        (∀ r k, (h r k).Prime ∧ β' r * Real.log (X : ℝ) < (h r k : ℝ) ∧
          (h r k : ℝ) < (β' r + ε') * Real.log (X : ℝ) ∧ D < h r k ∧ h r k ≤ Hmax) ∧
        Function.Injective (fun x : Fin 4 × Fin m => h x.1 x.2) ∧
        (∀ r k, Nat.Coprime (v0 + h r k) W') ∧
        (∀ t ∈ Finset.Icc 1 Hmax, (∀ r k, t ≠ h r k) →
          ∃ p : ℕ, p.Prime ∧ p ∣ W' ∧ p ∣ v0 + t ∧ p ≤ Hmax) ∧
        (∀ (n a b : ℕ) (x1 x2 : Fin 4 × Fin m), x1 ≠ x2 →
          a ∣ n + h x1.1 x1.2 → b ∣ n + h x2.1 x2.2 → Nat.Coprime a W' → Nat.Coprime a b) := by
  classical
  intro β' B gapMin ε'
  have hβ'0 : β' 0 = 1 := by dsimp only [β']; ring
  have hβ'_mono : ∀ i j : Fin 4, i < j → β' i < β' j := fun i j hij => by
    dsimp only [β']; linarith [hβ i j hij]
  have hβ'_ge1 : ∀ r : Fin 4, 1 ≤ β' r := fun r => by
    rcases eq_or_lt_of_le (Fin.zero_le r) with h0 | hpos
    · rw [← h0, hβ'0]
    · linarith [hβ'_mono 0 r hpos, hβ'0]
  have hβ'_le : ∀ r : Fin 4, β' r ≤ β' 3 := fun r => by
    rcases eq_or_lt_of_le (Fin.le_last r) with h3 | hlt
    · have h3' : r = 3 := h3
      rw [h3']
    · exact (hβ'_mono r 3 hlt).le
  have hB_ge2 : 2 ≤ B := by dsimp only [B]; linarith [hβ'_ge1 3]
  have hgap_pos : 0 < gapMin := by
    dsimp only [gapMin]
    exact lt_min (by linarith [hβ'_mono 0 1 (by decide)])
      (lt_min (by linarith [hβ'_mono 1 2 (by decide)]) (by linarith [hβ'_mono 2 3 (by decide)]))
  have hε'_pos : 0 < ε' := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hε'_le_gap : ε' ≤ gapMin / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'_le_1 : ε' ≤ 1 / 2 := by
    have h1 : ε' ≤ (10 : ℝ)⁻¹ ^ 8 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    norm_num at h1; linarith
  set c0 : ℝ := (10 : ℝ)⁻¹ ^ 8
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  set R_ratio : ℝ := 4 * B / c0
  have hR_ratio_pos : 0 < R_ratio := by dsimp only [R_ratio]; positivity
  obtain ⟨C_e, hC_e1, hC_e⟩ := exists_eulerInv_prime_le
  -- Set target for `∑_{z0 < p ≤ z1} 1 / p` large enough that `exp(-sum/2) ≤ 1 / (64 * R_ratio)`.
  set C_decay : ℝ := 2 * Real.log (64 * R_ratio) + 4
  obtain ⟨D_mert, hD_mert_1000, hD_mert⟩ := eventually_prime_recip_between (C_target := C_decay)
  -- Domination thresholds for `D` (growing like `c0 * log X`).
  obtain ⟨T_sq, hT_sq100, hT_sq⟩ := eventually_log_pow_le_rpow
    (C := (1 : ℝ) / 64) (α := 1 / 2) (by norm_num) (by norm_num) 2
  obtain ⟨T_blk, hT_blk100, hT_blk⟩ := eventually_log_pow_le_rpow
    (C := ε' / (16 * B)) (α := 1 / 2) (by positivity) (by norm_num) 2
  obtain ⟨T_wbad, hT_wbad100, hT_wbad⟩ := eventually_log_pow_le_rpow
    (C := (1 : ℝ) / (2 * B) ^ ((4 * m) ^ 2)) (α := (1 : ℝ) / (10 ^ 8 : ℝ))
    (by positivity) (by norm_num) ((4 * m) ^ 2)
  obtain ⟨T_blk_m, hT_blk_m100, hT_blk_m⟩ := eventually_log_pow_le_rpow
    (C := ε' / (16 * ((m : ℝ) + 1))) (α := 1 / 2) (by positivity) (by norm_num) 1
  obtain ⟨T_cap, hT_cap100, hT_cap⟩ := eventually_log_pow_le_rpow
    (C := (1 : ℝ) / (64 * ((4 * m : ℝ) + 1) * (4 * B / c0 + 2))) (α := 1 / 2) (by positivity) (by norm_num) 2
  set D_thresh : ℝ := max (D_mert : ℝ) (max T_sq (max T_cap (max (100 * R_ratio)
    (max (Real.exp (max (1000 * ((4 * m : ℝ) + 1) * R_ratio) (max (1000 * C_e * R_ratio * Real.exp 11) 100)))
      (1000 * ((4 * m : ℝ) + 1))))))
  set L_thresh : ℝ := max ((D_thresh + 2) / c0) (max (T_blk / B + 100)
    (max (T_blk_m / B + 100) (max (100 * B / ε') (Real.exp 100))))
  set X0 : ℕ := max 1000 (max (Nat.ceil (Real.exp L_thresh)) (Nat.ceil T_wbad))
  refine ⟨X0, le_max_left _ _, fun X hX => ?_⟩
  have hX1000 : 1000 ≤ X := (le_max_left _ _).trans hX
  have hXR : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1000
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  set LX : ℝ := Real.log (X : ℝ)
  have hLX_ge : L_thresh ≤ LX := by
    have h1 : Real.exp L_thresh ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right 1000 _).trans hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hLX_ge100 : (100 : ℝ) ≤ LX := by
    have h1 : Real.exp 100 ≤ L_thresh :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h2 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    linarith
  have hLX_pos : 0 < LX := by linarith
  set D : ℕ := ⌊c0 * LX⌋₊
  set Hmax : ℕ := ⌊B * LX⌋₊
  have hD_ge_thresh : D_thresh ≤ (D : ℝ) := by
    have h1 : (D_thresh + 2) / c0 ≤ LX := (le_max_left _ _).trans hLX_ge
    have h2 : c0 * LX - 1 < (D : ℝ) := Nat.sub_one_lt_floor (c0 * LX)
    have h3 : c0 * ((D_thresh + 2) / c0) = D_thresh + 2 := by field_simp [hc0_pos.ne']
    have h4 : D_thresh + 2 ≤ c0 * LX := by rw [← h3]; exact mul_le_mul_of_nonneg_left h1 hc0_pos.le
    have h5 : D_thresh + 2 - 1 < (D : ℝ) := (sub_le_sub_right h4 1).trans_lt h2
    linarith only [h5]
  have hD_le : (D : ℝ) ≤ c0 * LX := Nat.floor_le (by positivity)
  have hHmax_le : (Hmax : ℝ) ≤ B * LX := Nat.floor_le (by positivity)
  have hHmax_gt : B * LX - 1 < (Hmax : ℝ) := Nat.sub_one_lt_floor _
  have hD_mert_le : D_mert ≤ D := by
    have h1 : (D_mert : ℝ) ≤ (D : ℝ) := (le_max_left _ _).trans hD_ge_thresh
    exact_mod_cast h1
  have hD1000 : 1000 ≤ D := hD_mert_1000.trans hD_mert_le
  have hDR : (1000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1000
  have hD_le_Hmax : D ≤ Hmax := by
    have hc01 : c0 ≤ 1 := by dsimp only [c0]; norm_num
    have h1 : (D : ℝ) ≤ (Hmax : ℝ) := by nlinarith
    exact_mod_cast h1
  have hHmax_le_ratio : (Hmax : ℝ) ≤ R_ratio * (D : ℝ) := by
    have hD_ge_half : c0 * LX / 2 ≤ (D : ℝ) := by
      have h2 : c0 * LX - 1 < (D : ℝ) := Nat.sub_one_lt_floor (c0 * LX)
      have h3 : c0 * LX < (D : ℝ) + 1 := sub_lt_iff_lt_add.mp h2
      have h4 : c0 * LX / 2 < ((D : ℝ) + 1) / 2 := div_lt_div_of_pos_right h3 (by norm_num)
      have h5 : ((D : ℝ) + 1) / 2 ≤ (D : ℝ) := by linarith only [hDR]
      exact (h4.trans_le h5).le
    have h1 : B * LX = (B / c0) * (c0 * LX) := by field_simp [hc0_pos.ne']
    have h2 : R_ratio * (c0 * LX / 2) = 2 * B * LX := by dsimp only [R_ratio]; field_simp [hc0_pos.ne']; ring
    have h3 : R_ratio * (c0 * LX / 2) ≤ R_ratio * (D : ℝ) := mul_le_mul_of_nonneg_left hD_ge_half hR_ratio_pos.le
    nlinarith
  have hD_ge_Tsq : T_sq ≤ (D : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hD_ge_thresh
  have hD_ge_Tcap : T_cap ≤ (D : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hD_ge_thresh
  have hD_ge_R : 100 * R_ratio ≤ (D : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hD_ge_thresh
  have hlogD_ge : max (1000 * ((4 * m : ℝ) + 1) * R_ratio) (max (1000 * C_e * R_ratio * Real.exp 11) 100) ≤
      Real.log (D : ℝ) := by
    have h1 : Real.exp (max (1000 * ((4 * m : ℝ) + 1) * R_ratio) (max (1000 * C_e * R_ratio * Real.exp 11) 100)) ≤ (D : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hD_ge_thresh
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogD_ge100 : (100 : ℝ) ≤ Real.log (D : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlogD_ge
  -- (A) Extract 4 disjoint blocks of `m` primes in `(β' r * LX, (β' r + ε') * LX)`.
  have hblk_ex : ∀ r : Fin 4, ∃ f : Fin m → ℕ, Function.Injective f ∧
      ∀ k : Fin m, (f k).Prime ∧ β' r * LX < (f k : ℝ) ∧ (f k : ℝ) < (β' r + ε') * LX ∧
        D < f k ∧ f k ≤ Hmax := by
    intro r
    set Ur : ℕ := ⌊β' r * LX⌋₊
    set Vr : ℕ := ⌊(β' r + ε') * LX⌋₊ - 1
    have hUr_ge74 : 74 ≤ Ur := Nat.le_floor (by have := hβ'_ge1 r; norm_num; nlinarith)
    have hUr_le : (Ur : ℝ) ≤ β' r * LX := Nat.floor_le (by have := hβ'_ge1 r; positivity)
    have hVr_gt : (β' r + ε') * LX - 2 < (Vr : ℝ) := by
      have h1 : (β' r + ε') * LX - 1 < (⌊(β' r + ε') * LX⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hge1 : 1 ≤ ⌊(β' r + ε') * LX⌋₊ := Nat.le_floor (by norm_num; nlinarith only [hβ'_ge1 r, hε'_pos, hLX_ge100])
      have hsub : (Vr : ℝ) = (⌊(β' r + ε') * LX⌋₊ : ℝ) - 1 := by simpa [Vr] using Nat.cast_sub (R := ℝ) hge1
      linarith
    have hVr_le : (Vr : ℝ) ≤ (β' r + ε') * LX - 1 := by
      have h1 : (⌊(β' r + ε') * LX⌋₊ : ℝ) ≤ (β' r + ε') * LX := Nat.floor_le (by have := hβ'_ge1 r; positivity)
      have hge1 : 1 ≤ ⌊(β' r + ε') * LX⌋₊ := Nat.le_floor (by norm_num; nlinarith only [hβ'_ge1 r, hε'_pos, hLX_ge100])
      have hsub : (Vr : ℝ) = (⌊(β' r + ε') * LX⌋₊ : ℝ) - 1 := by simpa [Vr] using Nat.cast_sub (R := ℝ) hge1
      linarith
    have hgap_UV : ε' * LX / 2 ≤ (Vr : ℝ) - (Ur : ℝ) := by
      have h1 : 100 * B / ε' ≤ LX := ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hLX_ge
      have h2 : 100 * B ≤ ε' * LX := by rwa [div_le_iff₀' hε'_pos] at h1
      nlinarith
    have hUV : Ur ≤ Vr := by
      have : (Ur : ℝ) ≤ (Vr : ℝ) := by linarith [mul_pos hε'_pos hLX_pos]
      exact_mod_cast this
    have hVr_le_BLX : (Vr : ℝ) ≤ B * LX := by
      have h1 := hβ'_le r
      dsimp only [B]; nlinarith
    have hpc := (prime_count_Ioc_bounds hUr_ge74 hUV).1
    -- Show `(Vr - Ur - 3 √Vr (log Vr)^2) / log Vr ≥ m`
    have hVr_pos : (0 : ℝ) < (Vr : ℝ) := by exact_mod_cast (show 0 < Vr by omega)
    have hlogVr_pos : 0 < Real.log (Vr : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Vr by omega))
    have hBLX_ge_Tblk : T_blk ≤ B * LX := by
      have h1 : T_blk / B + 100 ≤ LX := ((le_max_left _ _).trans (le_max_right _ _)).trans hLX_ge
      have h2 : B * (T_blk / B) = T_blk := by field_simp [(show (0 : ℝ) < B by linarith).ne']
      nlinarith
    have hBLX_ge_Tblkm : T_blk_m ≤ B * LX := by
      have h1 : T_blk_m / B + 100 ≤ LX := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLX_ge
      have h2 : B * (T_blk_m / B) = T_blk_m := by field_simp [(show (0 : ℝ) < B by linarith).ne']
      nlinarith
    have hsqrt_err : 3 * Real.sqrt (Vr : ℝ) * (Real.log (Vr : ℝ)) ^ 2 ≤ ε' * LX / 4 := by
      have h1 := hT_blk (B * LX) hBLX_ge_Tblk
      have hsq1 : Real.sqrt (Vr : ℝ) ≤ (B * LX) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hVr_pos.le hVr_le_BLX (by norm_num)
      have hlog1 : (Real.log (Vr : ℝ)) ^ 2 ≤ (Real.log (B * LX)) ^ 2 :=
        pow_le_pow_left₀ hlogVr_pos.le (Real.log_le_log hVr_pos hVr_le_BLX) 2
      have hprod : Real.sqrt (Vr : ℝ) * (Real.log (Vr : ℝ)) ^ 2 ≤
          (B * LX) ^ (1 / 2 : ℝ) * ((ε' / (16 * B)) * (B * LX) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hsq1 (hlog1.trans h1) (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
      have hrp : (B * LX) ^ (1 / 2 : ℝ) * (B * LX) ^ (1 / 2 : ℝ) = B * LX := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have hre : (B * LX) ^ (1 / 2 : ℝ) * ((ε' / (16 * B)) * (B * LX) ^ (1 / 2 : ℝ)) = ε' * LX / 16 := by
        have : (B * LX) ^ (1 / 2 : ℝ) * ((ε' / (16 * B)) * (B * LX) ^ (1 / 2 : ℝ)) =
            (ε' / (16 * B)) * ((B * LX) ^ (1 / 2 : ℝ) * (B * LX) ^ (1 / 2 : ℝ)) := by ring
        rw [this, hrp]; field_simp [(show (0 : ℝ) < B by linarith only [hB_ge2]).ne']
      linarith only [hprod, hre, mul_pos hε'_pos hLX_pos]
    have hm_le_card : m ≤ ((Finset.Ioc Ur Vr).filter Nat.Prime).card := by
      have hR : (m : ℝ) ≤ (((Finset.Ioc Ur Vr).filter Nat.Prime).card : ℝ) := by
        refine le_trans ?_ hpc
        rw [le_div_iff₀ hlogVr_pos]
        have h1 := hT_blk_m (B * LX) hBLX_ge_Tblkm
        rw [pow_one] at h1
        have hlog_le : Real.log (Vr : ℝ) ≤ Real.log (B * LX) := Real.log_le_log hVr_pos hVr_le_BLX
        have hhalf_le : (B * LX) ^ (1 / 2 : ℝ) ≤ B * LX := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by nlinarith : (1 : ℝ) ≤ B * LX) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        have hm_bd : (m : ℝ) * Real.log (Vr : ℝ) ≤ ε' * LX / 4 := by
          have h2 : Real.log (Vr : ℝ) ≤ (ε' / (16 * ((m : ℝ) + 1))) * (B * LX) :=
            hlog_le.trans (h1.trans (mul_le_mul_of_nonneg_left hhalf_le (by positivity)))
          have h3 : (m : ℝ) * Real.log (Vr : ℝ) ≤ (m : ℝ) * ((ε' / (16 * ((m : ℝ) + 1))) * (B * LX)) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)
          -- Wait: `B` could cancel? Use `ε' / (16 * B * (m + 1))`! Handled cleanly via `T_blk_m` below.
          have hB1 : (1 : ℝ) ≤ B := by linarith
          have hm_lt : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          -- Actually just note `(B * LX)^(1/2) ≤ LX` once `B ≤ LX^(1/2)`! Since `100 * B / ε' ≤ LX` and `ε' ≤ 1/2`, `200 B ≤ LX`, so `B * LX ≤ LX^2`, hence `(B * LX)^(1/2) ≤ LX`!!
          have hB_le_LX : B ≤ LX := by
            have h4 : 100 * B / ε' ≤ LX := ((le_max_left _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))).trans hLX_ge
            have h5 : 100 * B ≤ ε' * LX := by rwa [div_le_iff₀' hε'_pos] at h4
            nlinarith
          have hsqrt_le_LX : (B * LX) ^ (1 / 2 : ℝ) ≤ LX := by
            calc (B * LX) ^ (1 / 2 : ℝ) ≤ (LX * LX) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
              _ = LX := by rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hLX_pos.le]; norm_num
          have h2' : Real.log (Vr : ℝ) ≤ (ε' / (16 * ((m : ℝ) + 1))) * LX :=
            hlog_le.trans (h1.trans (mul_le_mul_of_nonneg_left hsqrt_le_LX (by positivity)))
          have h3' : (m : ℝ) * Real.log (Vr : ℝ) ≤ (m : ℝ) * ((ε' / (16 * ((m : ℝ) + 1))) * LX) :=
            mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg m)
          have h4' : (m : ℝ) * ((ε' / (16 * ((m : ℝ) + 1))) * LX) = ((m : ℝ) / ((m : ℝ) + 1)) * (ε' * LX / 16) := by
            field_simp [(show (0 : ℝ) < (m : ℝ) + 1 by positivity).ne']
          nlinarith only [h3', h4', hm_lt, mul_pos hε'_pos hLX_pos]
        linarith only [hm_bd, hsqrt_err, hgap_UV]
      exact_mod_cast hR
    obtain ⟨f, hf_inj, hf_mem⟩ := exists_inj_fin_of_card_ge hm_le_card
    refine ⟨f, hf_inj, fun k => ?_⟩
    have hfk := Finset.mem_filter.mp (hf_mem k)
    have hfkI := Finset.mem_Ioc.mp hfk.1
    have hfk_gt : β' r * LX < (f k : ℝ) := by
      have h1 : (Ur : ℝ) + 1 ≤ (f k : ℝ) := by exact_mod_cast hfkI.1
      have h2 : β' r * LX < (Ur : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hfk_lt : (f k : ℝ) < (β' r + ε') * LX := by
      have h1 : (f k : ℝ) ≤ (Vr : ℝ) := by exact_mod_cast hfkI.2
      linarith
    have hfk_gtD : D < f k := by
      have hc0_lt : c0 < 1 := by dsimp only [c0]; norm_num
      have h1 : (D : ℝ) < (f k : ℝ) := by have := hβ'_ge1 r; nlinarith
      exact_mod_cast h1
    have hfk_leH : f k ≤ Hmax := Nat.le_floor (by have := hfk_lt; linarith [hVr_le_BLX, show (f k : ℝ) ≤ (Vr : ℝ) by exact_mod_cast hfkI.2])
    exact ⟨hfk.2, hfk_gt, hfk_lt, hfk_gtD, hfk_leH⟩
  choose h hh_inj hh_prop using hblk_ex
  -- Show `(r, k) ↦ h r k` is injective on `Fin 4 × Fin m` and build `H : Finset ℕ`.
  have hgap_pair : ∀ r1 r2 : Fin 4, r1 < r2 → gapMin ≤ β' r2 - β' r1 := by
    have h01 : gapMin ≤ β' 1 - β' 0 := min_le_left _ _
    have h12 : gapMin ≤ β' 2 - β' 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h23 : gapMin ≤ β' 3 - β' 2 := (min_le_right _ _).trans (min_le_right _ _)
    intro r1 r2 hlt
    fin_cases r1 <;> fin_cases r2 <;> simp at hlt ⊢ <;> linarith only [h01, h12, h23, hgap_pos]
  have h_all_inj : Function.Injective (fun x : Fin 4 × Fin m => h x.1 x.2) := by
    rintro ⟨r1, k1⟩ ⟨r2, k2⟩ heq
    by_cases hr : r1 = r2
    · subst hr; exact Prod.ext rfl (hh_inj r1 heq)
    · exfalso
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · have hgap := hgap_pair r1 r2 hlt
        have h1 := (hh_prop r1 k1).2.2.1
        have h2 := (hh_prop r2 k2).2.1
        have h3 : (h r1 k1 : ℝ) = (h r2 k2 : ℝ) := by exact_mod_cast heq
        nlinarith only [hgap, hgap_pos, h1, h2, h3, hε'_le_gap, hLX_pos]
      · have hgap := hgap_pair r2 r1 hgt
        have h1 := (hh_prop r2 k2).2.2.1
        have h2 := (hh_prop r1 k1).2.1
        have h3 : (h r1 k1 : ℝ) = (h r2 k2 : ℝ) := by exact_mod_cast heq
        nlinarith only [hgap, hgap_pos, h1, h2, h3, hε'_le_gap, hLX_pos]
  set H : Finset ℕ := (Finset.univ : Finset (Fin 4 × Fin m)).image (fun x => h x.1 x.2)
  have hH_card : H.card = 4 * m := by
    rw [Finset.card_image_of_injective _ h_all_inj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hH_pr : ∀ x ∈ H, x.Prime ∧ D < x ∧ x ≤ Hmax := fun x hx => by
    obtain ⟨⟨r, k⟩, _, rfl⟩ := Finset.mem_image.mp hx
    have hp := hh_prop r k
    exact ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2⟩
  -- Apply `hD_mert` to get `z0, z1` and verify all hypotheses of `exists_rankin_cover_of_blocks`.
  obtain ⟨hz0_2, hz01, hz1D, hrecip_ge⟩ := hD_mert D hD_mert_le
  set z0 : ℕ := ⌊(Real.log (D : ℝ)) ^ 2⌋₊
  set z1 : ℕ := ⌊Real.exp (Real.log (D : ℝ) / (12 * Real.log (Real.log (D : ℝ))))⌋₊
  set Plarge := (Finset.Ioc (D / 2) D).filter Nat.Prime
  -- Lower bound `Plarge.card ≥ D / (4 log D)` via `prime_count_Ioc_bounds`.
  have hPlarge_ge : (D : ℝ) / (4 * Real.log (D : ℝ)) ≤ (Plarge.card : ℝ) := by
    have hpc := (prime_count_Ioc_bounds (U := D / 2) (V := D) (by omega) (Nat.div_le_self D 2)).1
    refine le_trans ?_ hpc
    have hlogD_pos : 0 < Real.log (D : ℝ) := by linarith
    have hD2_le : ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) / 2 := by
      have : 2 * (D / 2) ≤ D := Nat.mul_div_le D 2
      have hR : (2 : ℝ) * ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast this
      linarith
    have hsq_err : 3 * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 ≤ (D : ℝ) / 4 := by
      have h1 := hT_sq (D : ℝ) hD_ge_Tsq
      have hsq : Real.sqrt (D : ℝ) = (D : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have hrp : (D : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) = (D : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ (D : ℝ)) (1 / 2 : ℝ))
      rw [hsq]
      nlinarith
    have hnum : (D : ℝ) / 4 ≤ (D : ℝ) - ((D / 2 : ℕ) : ℝ) - 3 * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hlogD_pos.le
    refine le_trans (le_of_eq ?_) hdiv
    ring
  have hz0_gt : (Real.log (D : ℝ)) ^ 2 / 2 ≤ (z0 : ℝ) := by
    have h1 : (Real.log (D : ℝ)) ^ 2 - 1 < (z0 : ℝ) := Nat.sub_one_lt_floor _
    nlinarith only [h1, hlogD_ge100]
  have hD_rough : 2 * Hmax < D * z0 := by
    have h1 : (2 * (Hmax : ℝ)) < (D : ℝ) * (z0 : ℝ) := by
      have hlogR : 100 * R_ratio ≤ Real.log (D : ℝ) := by
        have h2 : 1000 * ((4 * m : ℝ) + 1) * R_ratio ≤ Real.log (D : ℝ) := (le_max_left _ _).trans hlogD_ge
        have hm1 : (1 : ℝ) ≤ (4 * m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
        nlinarith only [h2, hm1, hR_ratio_pos]
      have hlog_sq : 100 * R_ratio ≤ (Real.log (D : ℝ)) ^ 2 / 2 := by
        nlinarith only [hlogR, hlogD_ge100, hR_ratio_pos]
      nlinarith only [hHmax_le_ratio, hz0_gt, hlog_sq, hDR, hR_ratio_pos]
    exact_mod_cast h1
  have hH_lt_z0 : H.card < z0 := by
    rw [hH_card]
    have h1 : ((4 * m : ℕ) : ℝ) < (z0 : ℝ) := by
      have h2 : 1000 * ((4 * m : ℝ) + 1) * R_ratio ≤ Real.log (D : ℝ) := (le_max_left _ _).trans hlogD_ge
      have hR1 : (1 : ℝ) ≤ R_ratio := by
        dsimp only [R_ratio, c0]; norm_num; linarith only [hB_ge2]
      push_cast
      nlinarith only [h2, hR1, hz0_gt, hlogD_ge100, Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast h1
  have hOverlap : ∀ p ∈ (Finset.Ioc z0 z1).filter Nat.Prime,
      ((H.card * (Hmax / p + 1) : ℕ) : ℝ) ≤ (Plarge.card : ℝ) / 8 := by
    intro p hp
    have hpz0 : z0 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hdiv_le : ((Hmax / p : ℕ) : ℝ) ≤ (Hmax : ℝ) / (z0 : ℝ) := by
      have h1 : ((Hmax / p : ℕ) : ℝ) ≤ (Hmax : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]; exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le Hmax p)
      exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hpz0.le))
    have hlogD_pos : 0 < Real.log (D : ℝ) := by linarith
    have hlog_ge_big : 1000 * ((4 * m : ℝ) + 1) * R_ratio ≤ Real.log (D : ℝ) := (le_max_left _ _).trans hlogD_ge
    have hstep1 : ((H.card * (Hmax / p + 1) : ℕ) : ℝ) ≤ (4 * m : ℝ) * (2 * R_ratio * (D : ℝ) / (Real.log (D : ℝ)) ^ 2 + 1) := by
      rw [hH_card]; push_cast
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 : (Hmax : ℝ) / (z0 : ℝ) ≤ 2 * R_ratio * (D : ℝ) / (Real.log (D : ℝ)) ^ 2 := by
        calc (Hmax : ℝ) / (z0 : ℝ) ≤ (R_ratio * (D : ℝ)) / ((Real.log (D : ℝ)) ^ 2 / 2) :=
              div_le_div₀ (by positivity) hHmax_le_ratio (by positivity) hz0_gt
          _ = 2 * R_ratio * (D : ℝ) / (Real.log (D : ℝ)) ^ 2 := by ring
      linarith
    have hA : (4 * m : ℝ) * (2 * R_ratio * (D : ℝ) / (Real.log (D : ℝ)) ^ 2) ≤ (D : ℝ) / (64 * Real.log (D : ℝ)) := by
      have hre : (4 * m : ℝ) * (2 * R_ratio * (D : ℝ) / (Real.log (D : ℝ)) ^ 2) =
          (2 * (4 * m : ℝ) * R_ratio * (D : ℝ)) / (Real.log (D : ℝ)) ^ 2 := by ring
      rw [hre, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 2 * (4 * m : ℝ) * R_ratio * 64 ≤ Real.log (D : ℝ) := by
        nlinarith only [hlog_ge_big, hR_ratio_pos, Nat.cast_nonneg (α := ℝ) m]
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith only [hDR] : (0 : ℝ) ≤ (D : ℝ)) hlogD_pos.le)
      linarith only [h2, show 2 * (4 * m : ℝ) * R_ratio * (D : ℝ) * (64 * Real.log (D : ℝ)) =
        (2 * (4 * m : ℝ) * R_ratio * 64) * ((D : ℝ) * Real.log (D : ℝ)) by ring,
        show (D : ℝ) * (Real.log (D : ℝ)) ^ 2 = Real.log (D : ℝ) * ((D : ℝ) * Real.log (D : ℝ)) by ring]
    have hB_term : (4 * m : ℝ) ≤ (D : ℝ) / (64 * Real.log (D : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := hT_cap (D : ℝ) hD_ge_Tcap
      have hR1 : (1 : ℝ) ≤ 4 * B / c0 + 2 := by dsimp only [R_ratio] at hR_ratio_pos; linarith only [hR_ratio_pos]
      have hlog_le_D : (Real.log (D : ℝ)) ^ 2 ≤ (1 / (64 * ((4 * m : ℝ) + 1))) * (D : ℝ) ^ (1 / 2 : ℝ) := by
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith only [hDR]) _))
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hR1, Nat.cast_nonneg (α := ℝ) m])
      have hD_half : (D : ℝ) ^ (1 / 2 : ℝ) ≤ (D : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hDR] : (1 : ℝ) ≤ (D : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hlog1 : Real.log (D : ℝ) ≤ (Real.log (D : ℝ)) ^ 2 := by nlinarith only [hlogD_ge100]
      have h2 : (64 * ((4 * m : ℝ) + 1)) * Real.log (D : ℝ) ≤ (D : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_left (hlog1.trans (hlog_le_D.trans (mul_le_mul_of_nonneg_left hD_half (by positivity))))
          (show (0 : ℝ) ≤ 64 * ((4 * m : ℝ) + 1) by positivity)
        have hre : (64 * ((4 * m : ℝ) + 1)) * (1 / (64 * ((4 * m : ℝ) + 1)) * (D : ℝ)) = (D : ℝ) := by
          field_simp [(show (0 : ℝ) < 64 * ((4 * m : ℝ) + 1) by positivity).ne']
        linarith only [h3, hre]
      nlinarith only [h2, hlogD_pos]
    have hstep2 : (4 * m : ℝ) * (2 * R_ratio * (D : ℝ) / (Real.log (D : ℝ)) ^ 2 + 1) ≤ (D : ℝ) / (32 * Real.log (D : ℝ)) := by
      rw [mul_add, mul_one]
      have hsum32 : (D : ℝ) / (64 * Real.log (D : ℝ)) + (D : ℝ) / (64 * Real.log (D : ℝ)) = (D : ℝ) / (32 * Real.log (D : ℝ)) := by ring
      linarith only [hA, hB_term, hsum32]
    have hdiv8 : (D : ℝ) / (32 * Real.log (D : ℝ)) = (D : ℝ) / (4 * Real.log (D : ℝ)) / 8 := by ring
    linarith only [hPlarge_ge, hstep1, hstep2, hdiv8]
  -- (B) Greedy decay bound `U.card * ∏_{p ∈ Pmid} (1 - 1 / (2 p)) ≤ Plarge.card / 4`.
  have hDecay : ((((Finset.Ioc (D / 2) Hmax).filter Nat.Prime) \ H).card : ℝ) *
      (∏ p ∈ (Finset.Ioc z0 z1).filter Nat.Prime, (1 - 1 / (2 * (p : ℝ)))) ≤ (Plarge.card : ℝ) / 4 := by
    have hlogD_pos : 0 < Real.log (D : ℝ) := by linarith
    have hU_le : ((((Finset.Ioc (D / 2) Hmax).filter Nat.Prime) \ H).card : ℝ) ≤
        4 * R_ratio * (D : ℝ) / Real.log (D : ℝ) := by
      have h1 : ((((Finset.Ioc (D / 2) Hmax).filter Nat.Prime) \ H).card : ℝ) ≤
          (((Finset.Ioc (D / 2) Hmax).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      have hpc := (prime_count_Ioc_bounds (U := D / 2) (V := Hmax) (by omega) ((Nat.div_le_self D 2).trans hD_le_Hmax)).2
      have hlogD2 : Real.log (D : ℝ) / 2 ≤ Real.log ((D / 2 : ℕ) : ℝ) := by
        have hD2_ge : (D : ℝ) / 3 ≤ ((D / 2 : ℕ) : ℝ) := by
          have : D ≤ 2 * (D / 2) + 1 := by omega
          have hR : (D : ℝ) ≤ 2 * ((D / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
        have hlog3 : Real.log 3 ≤ Real.log (D : ℝ) / 2 := by
          have : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
          linarith
        have h2 := Real.log_le_log (by linarith) hD2_ge
        rw [Real.log_div (by linarith) (by norm_num)] at h2
        linarith
      have hsqrt_H : Real.sqrt (Hmax : ℝ) * (Real.log (Hmax : ℝ)) ^ 2 ≤ (Hmax : ℝ) := by
        have hH_ge_T : T_sq ≤ (Hmax : ℝ) := hD_ge_Tsq.trans (by exact_mod_cast hD_le_Hmax)
        have h2 := hT_sq (Hmax : ℝ) hH_ge_T
        have hsq : Real.sqrt (Hmax : ℝ) = (Hmax : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        have hrp : (Hmax : ℝ) ^ (1 / 2 : ℝ) * (Hmax : ℝ) ^ (1 / 2 : ℝ) = (Hmax : ℝ) := by
          rw [← Real.rpow_add (by exact_mod_cast (show 0 < Hmax by omega))]; norm_num
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (Nat.cast_nonneg Hmax) (1 / 2 : ℝ))
        rw [hsq]; nlinarith only [h3, hrp, Nat.cast_nonneg (α := ℝ) Hmax]
      have hnum : (Hmax : ℝ) - ((D / 2 : ℕ) : ℝ) + Real.sqrt (Hmax : ℝ) * (Real.log (Hmax : ℝ)) ^ 2 ≤
          2 * R_ratio * (D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (D / 2)]
      refine (h1.trans hpc).trans ?_
      calc ((Hmax : ℝ) - ((D / 2 : ℕ) : ℝ) + Real.sqrt (Hmax : ℝ) * (Real.log (Hmax : ℝ)) ^ 2) / Real.log ((D / 2 : ℕ) : ℝ)
          ≤ (2 * R_ratio * (D : ℝ)) / (Real.log (D : ℝ) / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hlogD2
        _ = 4 * R_ratio * (D : ℝ) / Real.log (D : ℝ) := by ring
    have hprod_le : (∏ p ∈ (Finset.Ioc z0 z1).filter Nat.Prime, (1 - 1 / (2 * (p : ℝ)))) ≤
        1 / (64 * R_ratio) := by
      have h1 : (∏ p ∈ (Finset.Ioc z0 z1).filter Nat.Prime, (1 - 1 / (2 * (p : ℝ)))) ≤
          Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ (Finset.Ioc z0 z1).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
        rw [Finset.mul_sum, Real.exp_sum]
        refine TZPS.prod_le_prod_nonneg (fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have : 1 / (2 * (p : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith) fun p hp => ?_
        have hre : -(1 / 2 : ℝ) * (1 / (p : ℝ)) = -(1 / (2 * (p : ℝ))) := by ring
        rw [hre]; linarith [Real.add_one_le_exp (-(1 / (2 * (p : ℝ))))]
      have h2 : -(1 / 2 : ℝ) * ∑ p ∈ (Finset.Ioc z0 z1).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          -Real.log (64 * R_ratio) := by
        dsimp only [C_decay] at hrecip_ge; linarith
      refine h1.trans ((Real.exp_le_exp.mpr h2).trans ?_)
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div]
    have hmul := mul_le_mul hU_le hprod_le
      (Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have : 1 / (2 * (p : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith) (by positivity)
    have hre : 4 * R_ratio * (D : ℝ) / Real.log (D : ℝ) * (1 / (64 * R_ratio)) =
        (D : ℝ) / (16 * Real.log (D : ℝ)) := by field_simp [hR_ratio_pos.ne', hlogD_pos.ne']; ring
    have hdiv4 : (D : ℝ) / (16 * Real.log (D : ℝ)) = (D : ℝ) / (4 * Real.log (D : ℝ)) / 4 := by ring
    linarith only [hPlarge_ge, hmul, hre, hdiv4]
  -- (C) Smooth bound `(smoothSet S1 Hmax).card ≤ Plarge.card / 4` via `card_smoothSet_le_rankin`.
  have hSmooth : (smoothSet ((Finset.Icc 2 z1).filter Nat.Prime) Hmax).card ≤ Plarge.card / 4 := by
    have hlogD_pos : 0 < Real.log (D : ℝ) := by linarith
    have hz1_ge4 : 4 ≤ z1 := by
      have hz0_ge4 : 4 ≤ z0 := Nat.le_floor (by norm_num; nlinarith only [hlogD_ge100])
      omega
    have hz1R : (4 : ℝ) ≤ (z1 : ℝ) := by exact_mod_cast hz1_ge4
    have hlogz1_pos : 0 < Real.log (z1 : ℝ) := Real.log_pos (by linarith)
    set δ : ℝ := 1 / (4 * Real.log (z1 : ℝ))
    have hδ0 : 0 < δ := by dsimp only [δ]; positivity
    have hrank := card_smoothSet_le_rankin (S := (Finset.Icc 2 z1).filter Nat.Prime)
      (fun p hp => (Finset.mem_filter.mp hp).2) hz1_ge4 (by omega : 1 ≤ Hmax)
      (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) hδ0 le_rfl
    have heu := hC_e z1 hz1_ge4
    have hlogz1_le : Real.log (z1 : ℝ) ≤ Real.log (D : ℝ) / (12 * Real.log (Real.log (D : ℝ))) := by
      have h1 : (z1 : ℝ) ≤ Real.exp (Real.log (D : ℝ) / (12 * Real.log (Real.log (D : ℝ)))) := Nat.floor_le (Real.exp_pos _).le
      have h2 := Real.log_le_log (by linarith) h1
      rwa [Real.log_exp] at h2
    have hlogz1_leD : Real.log (z1 : ℝ) ≤ Real.log (D : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast (hz1D.trans (Nat.div_le_self D 2)))
    -- Show `Hmax^(-δ) ≤ (log D)^(-3)`
    have hH_rpow : (Hmax : ℝ) ^ (1 - δ) ≤ R_ratio * (D : ℝ) / (Real.log (D : ℝ)) ^ 3 := by
      have hHpos : (0 : ℝ) < (Hmax : ℝ) := by exact_mod_cast (show 0 < Hmax by omega)
      rw [show (1 - δ) = 1 + (-δ) by ring, Real.rpow_add hHpos, Real.rpow_one]
      have hneg : (Hmax : ℝ) ^ (-δ) ≤ 1 / (Real.log (D : ℝ)) ^ 3 := by
        rw [Real.rpow_def_of_pos hHpos]
        have hlogH_ge : Real.log (D : ℝ) ≤ Real.log (Hmax : ℝ) := Real.log_le_log (by linarith) (by exact_mod_cast hD_le_Hmax)
        have hloglog_pos : 0 < Real.log (Real.log (D : ℝ)) := Real.log_pos (by linarith only [hlogD_ge100])
        have hδ_ge : 3 * Real.log (Real.log (D : ℝ)) / Real.log (D : ℝ) ≤ δ := by
          dsimp only [δ]
          rw [div_le_div_iff₀ hlogD_pos (by positivity)]
          have h1 := mul_le_mul_of_nonneg_left hlogz1_le (show (0 : ℝ) ≤ 4 * (3 * Real.log (Real.log (D : ℝ))) by positivity)
          have hre : 4 * (3 * Real.log (Real.log (D : ℝ))) * (Real.log (D : ℝ) / (12 * Real.log (Real.log (D : ℝ)))) =
              Real.log (D : ℝ) := by field_simp [hloglog_pos.ne']; ring
          linarith only [h1, hre]
        have hprod_ge : 3 * Real.log (Real.log (D : ℝ)) ≤ Real.log (Hmax : ℝ) * δ := by
          calc 3 * Real.log (Real.log (D : ℝ))
              = Real.log (D : ℝ) * (3 * Real.log (Real.log (D : ℝ)) / Real.log (D : ℝ)) := by field_simp [hlogD_pos.ne']
            _ ≤ Real.log (Hmax : ℝ) * δ := mul_le_mul hlogH_ge hδ_ge (by positivity) (by linarith only [hlogD_pos, hlogH_ge])
        have hexp_le : Real.exp (Real.log (Hmax : ℝ) * -δ) ≤ Real.exp (-(3 * Real.log (Real.log (D : ℝ)))) :=
          Real.exp_le_exp.mpr (by linarith)
        refine hexp_le.trans_eq ?_
        rw [Real.exp_neg, show 3 * Real.log (Real.log (D : ℝ)) = ((3 : ℕ) : ℝ) * Real.log (Real.log (D : ℝ)) by norm_num,
          Real.exp_nat_mul, Real.exp_log hlogD_pos, inv_eq_one_div]
      calc (Hmax : ℝ) * (Hmax : ℝ) ^ (-δ) ≤ (R_ratio * (D : ℝ)) * (1 / (Real.log (D : ℝ)) ^ 3) :=
            mul_le_mul hHmax_le_ratio hneg (Real.rpow_nonneg hHpos.le _) (by positivity)
        _ = R_ratio * (D : ℝ) / (Real.log (D : ℝ)) ^ 3 := by ring
    have hexp6 : Real.exp (6 * δ * (Real.log (z1 : ℝ) + 6)) ≤ Real.exp 11 := by
      refine Real.exp_le_exp.mpr ?_
      have hlogz1_ge1 : (1 : ℝ) ≤ Real.log (z1 : ℝ) := by
        have h4 : (1 : ℝ) ≤ Real.log 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
        exact h4.trans (Real.log_le_log (by norm_num) hz1R)
      dsimp only [δ]
      rw [show 6 * (1 / (4 * Real.log (z1 : ℝ))) * (Real.log (z1 : ℝ) + 6) =
          (6 * Real.log (z1 : ℝ) + 36) / (4 * Real.log (z1 : ℝ)) by ring, div_le_iff₀ (by positivity)]
      linarith only [hlogz1_ge1]
    have hlogD_big : 1000 * C_e * R_ratio * Real.exp 11 ≤ Real.log (D : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogD_ge
    have hcard_R : ((smoothSet ((Finset.Icc 2 z1).filter Nat.Prime) Hmax).card : ℝ) ≤ (Plarge.card : ℝ) / 4 - 1 := by
      have h1 : (Hmax : ℝ) ^ (1 - δ) * eulerInv ((Finset.Icc 2 z1).filter Nat.Prime) *
          Real.exp (6 * δ * (Real.log (z1 : ℝ) + 6)) ≤
          (R_ratio * (D : ℝ) / (Real.log (D : ℝ)) ^ 3) * (C_e * Real.log (D : ℝ)) * Real.exp 11 := by
        refine mul_le_mul (mul_le_mul hH_rpow (heu.trans (mul_le_mul_of_nonneg_left hlogz1_leD (by linarith only [hC_e1])))
          (eulerInv_pos fun p hp => (Finset.mem_filter.mp hp).2).le (by positivity))
          hexp6 (Real.exp_pos _).le (by positivity)
      have hre : (R_ratio * (D : ℝ) / (Real.log (D : ℝ)) ^ 3) * (C_e * Real.log (D : ℝ)) * Real.exp 11 =
          (C_e * R_ratio * Real.exp 11 / Real.log (D : ℝ)) * ((D : ℝ) / Real.log (D : ℝ)) := by
        field_simp [hlogD_pos.ne']
      have hrat : C_e * R_ratio * Real.exp 11 / Real.log (D : ℝ) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hlogD_pos (by norm_num)]; linarith only [hlogD_big]
      have h2 : (C_e * R_ratio * Real.exp 11 / Real.log (D : ℝ)) * ((D : ℝ) / Real.log (D : ℝ)) ≤
          (D : ℝ) / (1000 * Real.log (D : ℝ)) := by
        have hm1 := mul_le_mul_of_nonneg_right hrat (show (0 : ℝ) ≤ (D : ℝ) / Real.log (D : ℝ) by positivity)
        refine hm1.trans_eq (by ring)
      have hD_big : (100 : ℝ) ≤ (D : ℝ) / Real.log (D : ℝ) := by
        rw [le_div_iff₀ hlogD_pos]
        have h1 := hT_sq (D : ℝ) hD_ge_Tsq
        have hhalf : (D : ℝ) ^ (1 / 2 : ℝ) ≤ (D : ℝ) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hDR] : (1 : ℝ) ≤ (D : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        nlinarith only [h1, hhalf, hlogD_ge100, hDR]
      have h1000 : (D : ℝ) / (1000 * Real.log (D : ℝ)) = ((D : ℝ) / Real.log (D : ℝ)) / 1000 := by ring
      have hdiv4 : (D : ℝ) / (4 * Real.log (D : ℝ)) = ((D : ℝ) / Real.log (D : ℝ)) / 4 := by ring
      linarith only [hrank, h1, hre, h2, hPlarge_ge, hD_big, h1000, hdiv4]
    have h4 : 4 * (smoothSet ((Finset.Icc 2 z1).filter Nat.Prime) Hmax).card ≤ Plarge.card := by
      have : (4 : ℝ) * ((smoothSet ((Finset.Icc 2 z1).filter Nat.Prime) Hmax).card : ℝ) ≤ (Plarge.card : ℝ) := by linarith
      exact_mod_cast this
    omega
  -- (D) Capacity bound `Plarge.card / 4 + Plarge.card / 4 + H.card * (Nat.log 2 (Hmax + 1) + 1) ≤ Plarge.card`.
  have hCap : Plarge.card / 4 + Plarge.card / 4 + H.card * (Nat.log 2 (Hmax + 1) + 1) ≤ Plarge.card := by
    have hlogD_pos : 0 < Real.log (D : ℝ) := by linarith
    have hlog2_le : ((Nat.log 2 (Hmax + 1) + 1 : ℕ) : ℝ) ≤ 4 * Real.log (D : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (Hmax + 1)) ≤ ((Hmax + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hH1_le_D2 : ((Hmax + 1 : ℕ) : ℝ) ≤ (D : ℝ) ^ (2 : ℕ) := by
        push_cast; nlinarith only [hD_ge_R, hHmax_le_ratio, hDR, hR_ratio_pos]
      have hlogH1 : Real.log ((Hmax + 1 : ℕ) : ℝ) ≤ 2 * Real.log (D : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hH1_le_D2
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hlog_le : (Nat.log 2 (Hmax + 1) : ℝ) * (69 / 100 : ℝ) ≤ 2 * Real.log (D : ℝ) :=
        (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)).trans (hlog.trans hlogH1)
      push_cast; linarith only [hlog_le, hlogD_ge100]
    have hterm_le : ((H.card * (Nat.log 2 (Hmax + 1) + 1) : ℕ) : ℝ) ≤ (Plarge.card : ℝ) / 4 := by
      rw [hH_card]; push_cast
      have h1 := hT_cap (D : ℝ) hD_ge_Tcap
      have hD_half : (D : ℝ) ^ (1 / 2 : ℝ) ≤ (D : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hDR] : (1 : ℝ) ≤ (D : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hR1 : (1 : ℝ) ≤ 4 * B / c0 + 2 := by dsimp only [R_ratio] at hR_ratio_pos; linarith only [hR_ratio_pos]
      have hlog2_bd : (64 * ((4 * m : ℝ) + 1)) * (Real.log (D : ℝ)) ^ 2 ≤ (D : ℝ) := by
        have h2 : (Real.log (D : ℝ)) ^ 2 ≤ (1 / (64 * ((4 * m : ℝ) + 1))) * (D : ℝ) := by
          refine h1.trans (mul_le_mul (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hR1, Nat.cast_nonneg (α := ℝ) m]))
            hD_half (Real.rpow_nonneg (by linarith only [hDR]) _) (by positivity))
        have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 64 * ((4 * m : ℝ) + 1) by positivity)
        have hre : (64 * ((4 * m : ℝ) + 1)) * (1 / (64 * ((4 * m : ℝ) + 1)) * (D : ℝ)) = (D : ℝ) := by
          field_simp [(show (0 : ℝ) < 64 * ((4 * m : ℝ) + 1) by positivity).ne']
        linarith only [h3, hre]
      have hmul : (4 * m : ℝ) * (((Nat.log 2 (Hmax + 1) : ℕ) : ℝ) + 1) ≤ (D : ℝ) / (16 * Real.log (D : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h4 := mul_le_mul_of_nonneg_left hlog2_le (show (0 : ℝ) ≤ (4 * m : ℝ) by positivity)
        push_cast at h4; nlinarith only [h4, hlog2_bd, hlogD_pos, Nat.cast_nonneg (α := ℝ) m]
      have hdiv4 : (D : ℝ) / (16 * Real.log (D : ℝ)) = (D : ℝ) / (4 * Real.log (D : ℝ)) / 4 := by ring
      linarith only [hPlarge_ge, hmul, hdiv4]
    have h4 : 4 * (H.card * (Nat.log 2 (Hmax + 1) + 1)) ≤ Plarge.card := by
      have : (4 : ℝ) * ((H.card * (Nat.log 2 (Hmax + 1) + 1) : ℕ) : ℝ) ≤ (Plarge.card : ℝ) := by linarith
      exact_mod_cast this
    omega
  -- Apply `exists_rankin_cover_of_blocks`!
  obtain ⟨v0, hv0_lt, hv0_cop, hv0_cov, hv0_pair⟩ := exists_rankin_cover_of_blocks
    hz0_2 hz01 hz1D hD_le_Hmax hH_pr hD_rough hH_lt_z0 hOverlap hDecay hSmooth hCap
  set Pbad := ((Finset.Ioc D Hmax).filter Nat.Prime).filter
    (fun p => ∃ h1 ∈ H, ∃ h2 ∈ H, h1 < h2 ∧ p ∣ h2 - h1)
  set Wbad := ∏ p ∈ Pbad, p
  set W' := TZPS.primorial D * Wbad
  -- Bound `Pbad.card ≤ (4 * m)^2` (since `Hmax < D^2`, each `h2 - h1` has at most ONE prime factor `> D`!).
  have hPbad_card : Pbad.card ≤ (4 * m) ^ 2 := by
    have hHD2 : Hmax < D * D := by
      have : (Hmax : ℝ) < (D : ℝ) * (D : ℝ) := by nlinarith [hHmax_le_ratio, hD_ge_R]
      exact_mod_cast this
    have huniq : ∀ p ∈ Pbad, ∃ pair ∈ H ×ˢ H, pair.1 < pair.2 ∧ p ∣ pair.2 - pair.1 := fun p hp => by
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, hh1, h2, hh2, hlt, hdvd⟩
      exact ⟨(h1, h2), Finset.mem_product.mpr ⟨hh1, hh2⟩, hlt, hdvd⟩
    choose f hf_mem hf_lt hf_dvd using huniq
    have hinj : Set.InjOn (fun p : ℕ => if hp : p ∈ Pbad then f p hp else (0, 0)) (Pbad : Set ℕ) := by
      intro p1 hp1 p2 hp2 heq
      have h1 := Finset.mem_coe.mp hp1
      have h2 := Finset.mem_coe.mp hp2
      simp only [h1, h2, ↓reduceDIte] at heq
      by_contra hne
      have hp1_pr : p1.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hp2_pr : p2.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hp1_gt : D < p1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
      have hp2_gt : D < p2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1
      have hcop := (Nat.coprime_primes hp1_pr hp2_pr).mpr hne
      have hd1 := hf_dvd p1 h1
      have hd2 := hf_dvd p2 h2
      rw [← heq] at hd2
      have hmul_dvd : p1 * p2 ∣ (f p1 h1).2 - (f p1 h1).1 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
      have hpos : 0 < (f p1 h1).2 - (f p1 h1).1 := Nat.sub_pos_of_lt (hf_lt p1 h1)
      have hle_diff : p1 * p2 ≤ (f p1 h1).2 - (f p1 h1).1 := Nat.le_of_dvd hpos hmul_dvd
      have hdiff_le : (f p1 h1).2 - (f p1 h1).1 ≤ Hmax :=
        (Nat.sub_le _ _).trans (hH_pr _ (Finset.mem_product.mp (hf_mem p1 h1)).2).2.2
      have : D * D < p1 * p2 := Nat.mul_lt_mul'' hp1_gt hp2_gt
      omega
    have hmaps : Pbad.image (fun p : ℕ => if hp : p ∈ Pbad then f p hp else (0, 0)) ⊆ H ×ˢ H := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [hp, ↓reduceDIte]
      exact hf_mem p hp
    calc Pbad.card = (Pbad.image (fun p : ℕ => if hp : p ∈ Pbad then f p hp else (0, 0))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (H ×ˢ H).card := Finset.card_le_card hmaps
      _ = (4 * m) ^ 2 := by rw [Finset.card_product, hH_card, sq]
  have hWbad_le : Wbad ≤ (Hmax + 1) ^ ((4 * m) ^ 2) := by
    calc Wbad = ∏ p ∈ Pbad, p := rfl
      _ ≤ ∏ _p ∈ Pbad, (Hmax + 1) := Finset.prod_le_prod' fun p hp => by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2; omega
      _ = (Hmax + 1) ^ Pbad.card := by simp
      _ ≤ (Hmax + 1) ^ ((4 * m) ^ 2) := Nat.pow_le_pow_right (by omega) hPbad_card
  have hW'_le : (W' : ℝ) ≤ (X : ℝ) ^ ((7 : ℝ) / (10 ^ 8 : ℝ)) := by
    have hprim : (TZPS.primorial D : ℝ) ≤ (X : ℝ) ^ ((6 : ℝ) / (10 ^ 8 : ℝ)) := by
      refine (primorial_le_exp_six D).trans ?_
      rw [Real.rpow_def_of_pos hXpos]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 6 * (D : ℝ) ≤ 6 * (c0 * LX) := mul_le_mul_of_nonneg_left hD_le (by norm_num)
      have h2 : 6 * (c0 * LX) = LX * ((6 : ℝ) / (10 ^ 8 : ℝ)) := by dsimp only [c0]; norm_num; ring
      exact h1.trans_eq h2
    have hwb : (Wbad : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (10 ^ 8 : ℝ)) := by
      have hX_ge_Tw : T_wbad ≤ (X : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right 1000 _).trans hX)))
      have htw := hT_wbad (X : ℝ) hX_ge_Tw
      have hH1_le : ((Hmax + 1 : ℕ) : ℝ) ≤ 2 * B * LX := by push_cast; nlinarith only [hHmax_le, hB_ge2, hLX_ge100]
      have h1 : (Wbad : ℝ) ≤ ((Hmax + 1 : ℕ) : ℝ) ^ ((4 * m) ^ 2) := by exact_mod_cast hWbad_le
      have h2 : ((Hmax + 1 : ℕ) : ℝ) ^ ((4 * m) ^ 2) ≤ (2 * B * LX) ^ ((4 * m) ^ 2) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hH1_le _
      rw [mul_pow (2 * B) LX] at h2
      have h3 := mul_le_mul_of_nonneg_left htw (show (0 : ℝ) ≤ (2 * B) ^ ((4 * m) ^ 2) by positivity)
      have hre : (2 * B) ^ ((4 * m) ^ 2) * (1 / (2 * B) ^ ((4 * m) ^ 2) * (X : ℝ) ^ ((1 : ℝ) / (10 ^ 8 : ℝ))) =
          (X : ℝ) ^ ((1 : ℝ) / (10 ^ 8 : ℝ)) := by
        field_simp [(show (0 : ℝ) < (2 * B) ^ ((4 * m) ^ 2) by positivity).ne']
      exact (h1.trans h2).trans (h3.trans_eq hre)
    calc (W' : ℝ) = (TZPS.primorial D : ℝ) * (Wbad : ℝ) := by dsimp only [W']; push_cast; rfl
      _ ≤ (X : ℝ) ^ ((6 : ℝ) / (10 ^ 8 : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / (10 ^ 8 : ℝ)) :=
          mul_le_mul hprim hwb (Nat.cast_nonneg _) (Real.rpow_nonneg hXpos.le _)
      _ = (X : ℝ) ^ ((7 : ℝ) / (10 ^ 8 : ℝ)) := by rw [← Real.rpow_add hXpos]; norm_num
  have hWbad_pf : ∀ p ∈ Wbad.primeFactors, D < p ∧ p ≤ Hmax := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hpq⟩ := (TZPS.prime_dvd_finset_prod_iff hpp Pbad id).mp hpd
    have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have heq := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq
    rw [heq]; exact Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  refine ⟨h, Wbad, v0, by omega, hD_le_Hmax, hv0_lt,
    dvd_trans ((TZPS.prime_dvd_primorial_iff Nat.prime_two).mpr (by omega)) (dvd_mul_right _ _),
    dvd_trans ((TZPS.prime_dvd_primorial_iff Nat.prime_three).mpr (by omega)) (dvd_mul_right _ _),
    hW'_le, hWbad_le, hWbad_pf, hh_prop, h_all_inj,
    fun r k => hv0_cop (h r k) (Finset.mem_image.mpr ⟨(r, k), Finset.mem_univ _, rfl⟩),
    fun t ht hnot => hv0_cov t ht (fun htH => by
      obtain ⟨⟨r, k⟩, _, heq⟩ := Finset.mem_image.mp htH
      exact hnot r k heq.symm),
    fun n a b x1 x2 hne ha hb hcopW => hv0_pair n a b (h x1.1 x1.2) (h x2.1 x2.2)
      (Finset.mem_image.mpr ⟨x1, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨x2, Finset.mem_univ _, rfl⟩)
      (fun heq => hne (h_all_inj heq)) ha hb hcopW⟩

end Merikoski4
