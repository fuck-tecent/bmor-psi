import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Cor106
import Conjectures.Goldbach.KcTargetThm16Interval.Inputs.VLower

/-!
Final deduction of Theorem 1.6 under Theorem 1.20(iii) (k > 6 + 4*(D + gamma))
from Corollary 10.6(ii) (Cor106.cor106_ii), Lemma 10.5 (Inputs.lem105_main_term),
and the boundary-strip sieve (Sieve.prime_pair_interval_sieve).
-/

namespace KcThm16

open Finset Filter Topology ArithmeticFunction KcThm16.MinRed KcThm16.TypeI
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

open Classical

set_option maxHeartbeats 2400000 in
/-- Theorem 1.6 under Theorem 1.20(iii) (`k > 6 + 4*(D + γ)`) from `GRHHyp` and `Prop103iiStmt`. -/
theorem thm16_interval_of_grh_and_103ii (hGRH : GRHHyp) (hP103 : Prop103iiStmt) :
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ (D γ : ℝ), 0 ≤ D → 0 < γ → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
      ∃ B : ℝ, 2 ≤ B ∧ ∀ c₁ : ℝ, 0 < c₁ → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ);
      let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
        L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
      let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
      let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) → c₁ * (N : ℝ) / L ^ D ≤ y - x →
        |(∑ a ∈ (Finset.Icc 1 N).filter inA,
            ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
              a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
          (Real.log 2) ^ k * S * (y - x)| ≤
          C₀ * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by
  rintro ⟨β₀, hβ₀, hzf⟩ D γ hD0 hγ0 k hk_gt
  have hk_ge7 : 7 ≤ k := by
    have : (6 : ℝ) < (k : ℝ) := by linarith
    have : 6 < k := by exact_mod_cast this
    omega
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Section 17.4 Part (iii) parameter choices
  set g : ℝ := ((k : ℝ) - 6 - 4 * (D + γ)) / 4
  have hg0 : 0 < g := by dsimp only [g]; linarith
  set C : ℝ := min (1 / 100 : ℝ) (g / 32)
  have hC0 : 0 < C := lt_min (by norm_num) (by positivity)
  have hC100 : C ≤ 1 / 100 := min_le_left _ _
  have hCg : C ≤ g / 32 := min_le_right _ _
  set ζ : ℝ := 1 - C
  have hζ1 : ζ < 1 := by dsimp only [ζ]; linarith
  set E : ℝ := 5 + 2 * (D + γ) + g / 2
  have hE0 : 0 < E := by dsimp only [E]; linarith
  set s : ℝ := min (1 / 4 : ℝ) (g / (2 * (k : ℝ)))
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs14 : s ≤ 1 / 4 := min_le_left _ _
  have hsk : s * (k : ℝ) ≤ g / 2 := by
    have h1 : s ≤ g / (2 * (k : ℝ)) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right h1 hk_pos.le
    calc s * (k : ℝ) ≤ g / (2 * (k : ℝ)) * (k : ℝ) := this
      _ = g / 2 := by field_simp [hk_pos.ne']
  set ι : ℝ := 1 - s
  set θ₂ : ℝ := s / 4
  set ϱ : ℝ := 1 - s / 2
  set γ₀ : ℝ := D + γ + 1
  have hθ₂0 : 0 < θ₂ := by dsimp only [θ₂]; linarith
  have hθ₂half : θ₂ < 1 / 2 := by dsimp only [θ₂]; linarith
  have hθζ : θ₂ < ζ := by dsimp only [θ₂, ζ]; linarith
  have hι0 : 0 < ι := by dsimp only [ι]; linarith
  have hθιϱ : θ₂ + ι < ϱ := by dsimp only [θ₂, ι, ϱ]; linarith
  have hϱ1 : ϱ < 1 - θ₂ := by dsimp only [θ₂, ϱ]; linarith
  have hECζ : 0 < E + 4 * C - 2 * ζ := by dsimp only [E, ζ]; linarith
  have hγ₀1 : 1 ≤ γ₀ := by dsimp only [γ₀]; linarith
  have hk_cond1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ) := by
    have h1 : 2 * (E + 4 * C - 2 * ζ) = 6 + 4 * (D + γ) + g + 12 * C := by dsimp only [E, ζ]; ring
    have h2 : (k : ℝ) = 6 + 4 * (D + γ) + 4 * g := by dsimp only [g]; ring
    have h3 : ι * (k : ℝ) = (k : ℝ) - s * (k : ℝ) := by dsimp only [ι]; ring
    linarith
  have hk_cond2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ) := by
    have h1 : ϱ < E + 4 * C - 2 * ζ := by dsimp only [ϱ, E, ζ]; linarith
    linarith
  -- Invoke Corollary 10.6(ii)
  obtain ⟨B₀', K_cor, hB₀', hK_cor, N₁, hcor⟩ :=
    cor106_ii hGRH hP103 hθ₂0 hθ₂half hθζ hζ1 hι0 hθιϱ hϱ1 hC0 hE0 hECζ hγ₀1 hk1 hk_cond1 hk_cond2
  -- Choose B ≥ max B₀' ((γ + 2) / (1 - max ((1+β₀)/2) (5/6)))
  set α_zf : ℝ := 1 - max ((1 + β₀) / 2) (5 / 6)
  have hα_pos : 0 < α_zf := by
    dsimp only [α_zf]
    have : max ((1 + β₀) / 2) (5 / 6) < 1 := max_lt (by linarith) (by norm_num)
    linarith
  set B : ℝ := max B₀' ((γ + 2) / α_zf)
  have hB_ge_B₀' : B₀' ≤ B := le_max_left _ _
  have hB2 : 2 ≤ B := hB₀'.trans hB_ge_B₀'
  have hB_cond : (1 - max ((1 + β₀) / 2) (5 / 6)) * B ≥ γ + 2 := by
    have h1 : (γ + 2) / α_zf ≤ B := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hα_pos.le
    calc γ + 2 = α_zf * ((γ + 2) / α_zf) := by field_simp [hα_pos.ne']
      _ ≤ α_zf * B := h2
  -- Invoke main-term Lemma 10.5 and upper-bound sieve
  obtain ⟨C_mt, hC_mt, N₂, hmt⟩ :=
    KcThm16.Inputs.lem105_main_term (rh_of_grh hGRH) β₀ hβ₀ hzf γ hγ0 B hB2 hB_cond k hk1
  obtain ⟨C_s, hC_s, N₃, _, hsieve⟩ := KcThm16.Sieve.prime_pair_interval_sieve
  refine ⟨B, hB2, fun c₁ hc₁ => ?_⟩
  set C₀ : ℝ := C_mt + 1 + (6 * C_s + 3) / c₁
  have hC₀_pos : 0 < C₀ := by positivity
  -- Threshold N₀
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      exact (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp hsq
    have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this
  set ε_save : ℝ := C + g / 4
  have hε_pos : 0 < ε_save := by positivity
  set K_Λ : ℝ := 2 * (k : ℝ) * (7 : ℝ) ^ k * B + 3
  have hK_Λ_pos : 0 < K_Λ := by positivity
  set K_interval : ℝ := (6 : ℝ) ^ k * K_cor * K_Λ
  have hev1 : ∀ᶠ N : ℕ in atTop,
      max (max N₁ N₂) (max N₃ 16) ≤ N ∧
      Real.exp 20 ≤ Real.log (N : ℝ) ∧
      (7 : ℝ) ^ (k - 1) * B * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ θ₂ ∧
      C_mt * Real.log (N : ℝ) ^ (-γ) ≤ 1 ∧
      4 * Real.log (N : ℝ) ^ (-(γ + 1)) ≤ c₁ := by
    have hlam_ev : ∀ᶠ N : ℕ in atTop,
        (7 : ℝ) ^ (k - 1) * B * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ θ₂ := by
      have ho := (isLittleO_log_rpow_atTop hθ₂0).bound
        (show (0 : ℝ) < 1 / ((7 : ℝ) ^ (k - 1) * B) by positivity)
      filter_upwards [hL_tend.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))] with N ⟨h1, hL1⟩
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
        abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at h1
      have hpos : (0 : ℝ) < (7 : ℝ) ^ (k - 1) * B := by positivity
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      calc (7 : ℝ) ^ (k - 1) * B * Real.log (Real.log (N : ℝ))
          ≤ (7 : ℝ) ^ (k - 1) * B * (1 / ((7 : ℝ) ^ (k - 1) * B) * Real.log (N : ℝ) ^ θ₂) := this
        _ = Real.log (N : ℝ) ^ θ₂ := by field_simp [hpos.ne']
    have hmt_ev : ∀ᶠ N : ℕ in atTop, C_mt * Real.log (N : ℝ) ^ (-γ) ≤ 1 := by
      have ht : Tendsto (fun N : ℕ => C_mt * Real.log (N : ℝ) ^ (-γ)) atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop hγ0).comp hL_tend).const_mul C_mt
      exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    have hstrip_ev : ∀ᶠ N : ℕ in atTop, 4 * Real.log (N : ℝ) ^ (-(γ + 1)) ≤ c₁ := by
      have ht : Tendsto (fun N : ℕ => 4 * Real.log (N : ℝ) ^ (-(γ + 1))) atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < γ + 1)).comp hL_tend).const_mul 4
      exact (ht.eventually (gt_mem_nhds hc₁)).mono fun _ h => h.le
    filter_upwards [eventually_ge_atTop _, hL_tend.eventually_ge_atTop (Real.exp 20),
      hlam_ev, hmt_ev, hstrip_ev] with N h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hev2 : ∀ᶠ N : ℕ in atTop,
      K_interval * (Real.log (Real.log (N : ℝ))) ^ 3 * Real.log (N : ℝ) ^ (-ε_save) ≤
        c₁ * (Real.log 2) ^ k / 2 ∧
      Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) ∧
      4 * Real.log (N : ℝ) ^ γ₀ * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) ∧
      (4 : ℝ) ≤ (c₁ / 2) * (N : ℝ) / Real.log (N : ℝ) ^ D ∧
      (4 : ℝ) ≤ Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) := by
    have hcor_ev : ∀ᶠ N : ℕ in atTop,
        K_interval * (Real.log (Real.log (N : ℝ))) ^ 3 * Real.log (N : ℝ) ^ (-ε_save) ≤
          c₁ * (Real.log 2) ^ k / 2 := by
      have ho := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hε_pos).bound
        (show (0 : ℝ) < (c₁ * (Real.log 2) ^ k / 2) / (K_interval) by positivity)
      filter_upwards [hL_tend.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))] with N ⟨h1, hL1⟩
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_ofNat,
        abs_of_nonneg (pow_nonneg (Real.log_nonneg hL1) 3),
        abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at h1
      have hLe_pos : 0 < Real.log (N : ℝ) ^ ε_save := Real.rpow_pos_of_pos hLpos _
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_iff₀ hLe_pos]
      have hpos : 0 < K_interval := by positivity
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      calc K_interval * Real.log (Real.log (N : ℝ)) ^ 3
          ≤ K_interval * ((c₁ * Real.log 2 ^ k / 2) / (K_interval) * Real.log (N : ℝ) ^ ε_save) := this
        _ = c₁ * Real.log 2 ^ k / 2 * Real.log (N : ℝ) ^ ε_save := by field_simp [hpos.ne']
    have hexp_ev : ∀ᶠ N : ℕ in atTop,
        Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have ho := ((tendsto_rpow_atTop (sub_pos.mpr (by linarith : θ₂ < 1))).comp hL_tend).eventually
        (eventually_ge_atTop (12 : ℝ))
      filter_upwards [eventually_ge_atTop 4, ho] with N hN h1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have h1' : 3 * Real.log (N : ℝ) ^ θ₂ ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le θ₂)
        dsimp only [Function.comp] at hmul
        rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
        linarith
      rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
    have hbdry_ev : ∀ᶠ N : ℕ in atTop,
        4 * Real.log (N : ℝ) ^ γ₀ * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have ho := (isLittleO_log_rpow_rpow_atTop γ₀ (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (by norm_num : (0 : ℝ) < 1 / 4)
      filter_upwards [eventually_ge_atTop 4, hexp_ev, tendsto_natCast_atTop_atTop.eventually ho] with N hN hexp h1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h1
      calc 4 * Real.log (N : ℝ) ^ γ₀ * Real.exp (3 * Real.log (N : ℝ) ^ θ₂)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
        _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hNpos]; norm_num
    have hlen_ev : ∀ᶠ N : ℕ in atTop,
        (4 : ℝ) ≤ (c₁ / 2) * (N : ℝ) / Real.log (N : ℝ) ^ D ∧
        (4 : ℝ) ≤ Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) := by
      have ho := (isLittleO_log_rpow_rpow_atTop γ₀ (by norm_num : (0 : ℝ) < 1)).bound
        (show (0 : ℝ) < min (c₁ / 8) (1 / 4) by positivity)
      filter_upwards [eventually_ge_atTop 4, hL_tend.eventually_ge_atTop 1,
        tendsto_natCast_atTop_atTop.eventually ho] with N hN hL1 h1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one,
        abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos hNpos] at h1
      have hLD_le : Real.log (N : ℝ) ^ D ≤ Real.log (N : ℝ) ^ γ₀ :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [γ₀]; linarith)
      have hLg_pos : 0 < Real.log (N : ℝ) ^ γ₀ := Real.rpow_pos_of_pos hLpos _
      have hLD_pos : 0 < Real.log (N : ℝ) ^ D := Real.rpow_pos_of_pos hLpos _
      have h1a : Real.log (N : ℝ) ^ γ₀ ≤ (c₁ / 8) * (N : ℝ) := h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hNpos.le)
      have h1b : Real.log (N : ℝ) ^ γ₀ ≤ (1 / 4) * (N : ℝ) := h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hNpos.le)
      constructor
      · rw [le_div_iff₀ hLD_pos]; linarith
      · rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, le_div_iff₀ hLg_pos]; linarith
    filter_upwards [hcor_ev, hexp_ev, hbdry_ev, hlen_ev] with N h1 h2 h3 ⟨h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨C₀, hC₀_pos, N₀, ?_⟩
  intro N hN hEven
  obtain ⟨⟨hNmax, hL20, hlam_hi, hmt_small, hstrip_small⟩,
    ⟨hcor_small, ha_N14, hbdry_N12, hlen4, hηN4⟩⟩ := hN₀ N hN
  dsimp only
  set L := Real.log (N : ℝ)
  set P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B))
  set inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)
  set S := KcThm16.Sval N
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNmax
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNmax
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNmax
  have hN16 : 16 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNmax
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hL20
  have hL_ge1 : 1 ≤ L := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 20) hL20
    rw [Real.log_exp] at this; linarith
  -- Match markSet / InA with P / inA via lam(i) = 7^(i - 1) * B * log L
  let lam : ℕ → ℝ := fun i => (7 : ℝ) ^ (i - 1) * B * Real.log L
  have hmark_eq : ∀ i : Fin k, markSet N k lam i = P i := by
    intro i
    have h1 : Real.exp (lam ((i : ℕ) + 1)) = L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) := by
      dsimp only [lam]
      rw [Nat.add_sub_cancel, Real.rpow_def_of_pos hLpos, Real.rpow_natCast]
      congr 1; ring
    have h2 : Real.exp (2 * lam ((i : ℕ) + 1)) = L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B) := by
      dsimp only [lam]
      rw [Nat.add_sub_cancel, Real.rpow_def_of_pos hLpos, Real.rpow_natCast]
      congr 1; ring
    ext ℓ
    simp only [markSet, P, Finset.mem_filter, h1, h2]
  have hinA_eq : InA N k lam = inA := by
    funext a; simp only [InA, inA, hmark_eq]
  have hFam_eq : (Finset.Icc 1 N).filter (InA N k lam) = (Finset.Icc 1 N).filter inA := by
    ext a; simp only [Finset.mem_filter, hinA_eq]
  have hFam : Family N k lam B₀' θ₂ := by
    refine ⟨?_, hlam_hi, ?_⟩
    · dsimp only [lam]; simp only [Nat.sub_self, pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_right hB_ge_B₀' (by linarith)
    · intro i hi1 hik
      dsimp only [lam]
      have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [hsub, pow_succ']; linarith
  obtain ⟨ha_props, _, _, hV_lo, hV_hi⟩ :=
    family_basic_bounds hk1 hB₀' hθ₂0 hθ₂half (by omega) hL20 hFam
  have hV_pos : 0 < Vmass N k lam := lt_of_lt_of_le (by positivity) hV_lo
  -- Main term evaluation from lem105_main_term
  have hmt_N : |(∑ a ∈ (Finset.Icc 1 N).filter inA,
        S * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ)) - (Real.log 2) ^ k * S| ≤
      C_mt * L ^ (-γ) * (Real.log 2) ^ k * S := hmt N hN2 hEven (by omega)
  have hS_pos : 0 < S := lt_of_lt_of_le (by norm_num) (Sval_ge_half N)
  have hSa_sum_eq : ∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ) =
      ∑ a ∈ (Finset.Icc 1 N).filter inA, S * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ) := rfl
  have hSa_sum_le : ∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ) ≤
      2 * (Real.log 2) ^ k * S := by
    rw [hSa_sum_eq]
    have h1 := (abs_le.mp hmt_N).2
    have h2 : C_mt * L ^ (-γ) * (Real.log 2) ^ k * S ≤ 1 * (Real.log 2) ^ k * S := by
      have hnn : 0 ≤ (Real.log 2) ^ k * S := by positivity
      calc C_mt * L ^ (-γ) * (Real.log 2) ^ k * S = (C_mt * L ^ (-γ)) * ((Real.log 2) ^ k * S) := by ring
        _ ≤ 1 * ((Real.log 2) ^ k * S) := mul_le_mul_of_nonneg_right hmt_small hnn
        _ = 1 * (Real.log 2) ^ k * S := by ring
    linarith only [h1, h2]
  -- Intro interval [x, y]
  intro x y hx0 hxy hyN hlen_xy
  set η : ℝ := L ^ (-γ₀)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hLpos _
  have hηN_le_len : 4 * (η * (N : ℝ)) ≤ y - x := by
    have h1 : 4 * L ^ (-γ₀) = (4 * L ^ (-(γ + 1))) / L ^ D := by
      dsimp only [γ₀]
      rw [show -(D + γ + 1) = -(γ + 1) - D by ring, Real.rpow_sub hLpos]
      ring
    calc 4 * (η * (N : ℝ)) = (4 * L ^ (-(γ + 1))) * (N : ℝ) / L ^ D := by
          dsimp only [η]; rw [show 4 * (L ^ (-γ₀) * (N : ℝ)) = (4 * L ^ (-γ₀)) * (N : ℝ) by ring, h1]; ring
      _ ≤ c₁ * (N : ℝ) / L ^ D := by gcongr
      _ ≤ y - x := hlen_xy
  have hηN_le_ratio : η * (N : ℝ) ≤ c₁⁻¹ * L ^ (-γ) * (y - x) := by
    have h1 : L ^ (-γ₀) ≤ L ^ (-γ) / L ^ D := by
      dsimp only [γ₀]
      rw [show -(D + γ + 1) = (-γ - 1) - D by ring, Real.rpow_sub hLpos]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hLpos D).le
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
    calc η * (N : ℝ) ≤ (L ^ (-γ) / L ^ D) * (N : ℝ) := mul_le_mul_of_nonneg_right h1 hNpos.le
      _ = c₁⁻¹ * L ^ (-γ) * (c₁ * (N : ℝ) / L ^ D) := by field_simp [hc₁.ne']
      _ ≤ c₁⁻¹ * L ^ (-γ) * (y - x) := by gcongr
  -- Define interior interval [x', y'] and integer endpoints u₁, u₂
  set x' : ℝ := max x (η * (N : ℝ))
  set y' : ℝ := min y ((1 - η) * (N : ℝ))
  have hx'_ge : η * (N : ℝ) ≤ x' := le_max_right _ _
  have hy'_le : y' ≤ (1 - η) * (N : ℝ) := min_le_right _ _
  have hx'_diff : x' - x ≤ η * (N : ℝ) := by
    have hηN_nn : 0 ≤ η * (N : ℝ) := mul_nonneg hη_pos.le hNpos.le
    rw [sub_le_iff_le_add]
    exact max_le (by linarith only [hηN_nn]) (by linarith only [hx0])
  have hy'_diff : y - y' ≤ η * (N : ℝ) := by
    have hηN_nn : 0 ≤ η * (N : ℝ) := mul_nonneg hη_pos.le hNpos.le
    rw [sub_le_iff_le_add]
    have h1 : y - η * (N : ℝ) ≤ y' := le_min (by linarith only [hηN_nn]) (by linarith only [hyN])
    linarith only [h1]
  have hlen_xy' : (1 / 2 : ℝ) * (y - x) ≤ y' - x' := by linarith only [hηN_le_len, hx'_diff, hy'_diff]
  have hlen_xy'_ge4 : 4 ≤ y' - x' := by
    have h1 : (c₁ / 2) * (N : ℝ) / L ^ D ≤ (1 / 2 : ℝ) * (y - x) := by
      have hm := mul_le_mul_of_nonneg_left hlen_xy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heq : (c₁ / 2) * (N : ℝ) / L ^ D = (1 / 2 : ℝ) * (c₁ * (N : ℝ) / L ^ D) := by ring
      rw [heq]; exact hm
    linarith only [h1, hlen_xy', hlen4]
  set u₁ : ℕ := Nat.ceil x'
  set u₂ : ℕ := Nat.floor y'
  have hu₁_lo : η * (N : ℝ) ≤ (u₁ : ℝ) := hx'_ge.trans (Nat.le_ceil x')
  have hu₁_hi : (u₁ : ℝ) < x' + 1 := Nat.ceil_lt_add_one (le_trans hx0 (le_max_left _ _))
  have hu₂_hi : (u₂ : ℝ) ≤ (1 - η) * (N : ℝ) := (Nat.floor_le (by linarith)).trans hy'_le
  have hu₂_lo : y' - 1 < (u₂ : ℝ) := by linarith [Nat.lt_floor_add_one y']
  have hu12 : u₁ ≤ u₂ := by
    have : (u₁ : ℝ) ≤ (u₂ : ℝ) := by linarith
    exact_mod_cast this
  have hu_len_le : ((u₂ - u₁ : ℕ) : ℝ) ≤ y - x := by
    rw [Nat.cast_sub hu12]
    have hx_le : x ≤ x' := le_max_left _ _
    have hy_le : y' ≤ y := min_le_left _ _
    have : (u₂ : ℝ) ≤ y' := Nat.floor_le (by linarith)
    have : x' ≤ (u₁ : ℝ) := Nat.le_ceil x'
    linarith
  have hu_len_diff : |((u₂ - u₁ : ℕ) : ℝ) - (y - x)| ≤ 3 * (η * (N : ℝ)) := by
    rw [Nat.cast_sub hu12, abs_le]
    have hx_le : x ≤ x' := le_max_left _ _
    have hy_le : y' ≤ y := min_le_left _ _
    have h2 : (u₂ : ℝ) ≤ y' := Nat.floor_le (by linarith)
    have h1 : x' ≤ (u₁ : ℝ) := Nat.le_ceil x'
    constructor <;> linarith
  -- Apply cor106_ii to [u₁, u₂] and multiply by V ≤ 1
  have hcor_int := hcor N hN1 hEven lam hFam u₁ u₂ hu₁_lo hu12 hu₂_hi
  dsimp only at hcor_int
  have hΛ_le : (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 ≤ K_Λ * Real.log L := by
    have hfirst : 0 < lam 1 := by
      simp only [lam, Nat.sub_self, pow_zero, one_mul]
      exact mul_pos (by linarith only [hB2]) (by linarith only [hlogL_ge1])
    have hlast : lam k ≤ (7 : ℝ) ^ k * B * Real.log L := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7) (Nat.sub_le k 1))
          (by linarith only [hB2])) (by linarith only [hlogL_ge1])
    have hsum_lam : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by
      calc ∑ i : Fin k, lam ((i : ℕ) + 1)
          ≤ ∑ _i : Fin k, ((7 : ℝ) ^ k * B * Real.log L) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle : (i : ℕ) + 1 ≤ k := i.isLt
            have hm := KcThm16.lam_mono hfirst hFam.2.2 (k - ((i : ℕ) + 1))
              ((i : ℕ) + 1) (by omega) (by omega)
            rw [Nat.add_sub_of_le hle] at hm
            exact hm.trans hlast
        _ = (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by simp; ring
    have hdiv : (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 ≤ 2 * (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by
      rw [div_le_iff₀ hlog2_pos]
      have hnn : 0 ≤ (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by positivity
      nlinarith only [hsum_lam, hlog2_gt_half, hnn]
    dsimp only [K_Λ]; nlinarith only [hdiv, hlogL_ge1]
  set Sum_int := ∑ a ∈ (Finset.Icc 1 N).filter inA,
      ∑ p ∈ (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
        Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  have hInt_err : |Sum_int - (∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ)| ≤
      L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by
    have hmulV := mul_le_mul_of_nonneg_left hcor_int hV_pos.le
    have hmulV_lhs : Vmass N k lam * |(Vmass N k lam)⁻¹ * ∑ a ∈ (Finset.Icc 1 N).filter (InA N k lam),
          ∑ p ∈ (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) -
          (Vmass N k lam)⁻¹ * (∑ a ∈ (Finset.Icc 1 N).filter (InA N k lam), KcThm16.Sa N a / (a : ℝ)) *
            ((u₂ - u₁ : ℕ) : ℝ)| =
        |Sum_int - (∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ)| := by
      have hVeq : Sum_int - (∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ) =
          Vmass N k lam * ((Vmass N k lam)⁻¹ * ∑ a ∈ (Finset.Icc 1 N).filter (InA N k lam),
            ∑ p ∈ (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
              Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) -
            (Vmass N k lam)⁻¹ * (∑ a ∈ (Finset.Icc 1 N).filter (InA N k lam), KcThm16.Sa N a / (a : ℝ)) *
              ((u₂ - u₁ : ℕ) : ℝ)) := by
        dsimp only [Sum_int]; rw [hFam_eq]; field_simp [hV_pos.ne']
      rw [hVeq, abs_mul, abs_of_pos hV_pos]
    rw [hmulV_lhs] at hmulV
    have hpow_split : L ^ (5 / 2 - C - E / 2) = L ^ (-γ) * L ^ (-D) * L ^ (-ε_save) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      congr 1; dsimp only [E, ε_save]; ring
    have hcor_bound : Vmass N k lam * (K_cor * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
          (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2) ≤
        L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by
      calc _ ≤ (6 : ℝ) ^ k * (K_cor * (K_Λ * Real.log L) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2) := by
            gcongr
        _ = (K_interval * (Real.log L) ^ 3 * L ^ (-ε_save)) * (L ^ (-γ) * ((N : ℝ) / L ^ D)) := by
            rw [hpow_split, Real.rpow_neg hLpos.le D, div_eq_mul_inv]
            dsimp only [K_interval]
            ring
        _ ≤ (c₁ * (Real.log 2) ^ k / 2) * (L ^ (-γ) * ((N : ℝ) / L ^ D)) :=
            mul_le_mul_of_nonneg_right hcor_small (by positivity)
        _ = (1 / 2 : ℝ) * L ^ (-γ) * (Real.log 2) ^ k * (c₁ * (N : ℝ) / L ^ D) := by ring
        _ ≤ S * L ^ (-γ) * (Real.log 2) ^ k * (y - x) := by
            have hS12 : (1 / 2 : ℝ) ≤ S := Sval_ge_half N
            gcongr
        _ = L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by ring
    exact hmulV.trans hcor_bound
  -- Boundary strip upper bound via prime_pair_interval_sieve
  set Sum_full := ∑ a ∈ (Finset.Icc 1 N).filter inA,
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
        a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  have hBdry_err : |Sum_full - Sum_int| ≤ 6 * C_s * c₁⁻¹ * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by
    have hper_a : ∀ a ∈ (Finset.Icc 1 N).filter inA,
        0 ≤ (∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
              a ∣ (N - p) ∧ ((N - p) / a).Prime), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
            (∑ p ∈ (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
              Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) ∧
        (∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
              a ∣ (N - p) ∧ ((N - p) / a).Prime), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
            (∑ p ∈ (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
              Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) ≤
          3 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
      intro a ha
      have ha_Fam : a ∈ (Finset.Icc 1 N).filter (InA N k lam) := by rwa [hFam_eq]
      have ⟨ha1, ha_exp, ha_cop, _⟩ := ha_props a ha_Fam
      have ha_sq : Squarefree a := (Finset.mem_filter.mp ha).2.1
      have ha_odd : Odd a := by
        rw [Nat.odd_iff]
        by_contra h0
        have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
        have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
        have := Nat.dvd_gcd h2a h2N
        rw [ha_cop.gcd_eq_one] at this; omega
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      have ha_N14' : (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := ha_exp.trans ha_N14
      set S_full := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
        a ∣ (N - p) ∧ ((N - p) / a).Prime)
      set S_int := (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime)
      have hsub_int : S_int ⊆ S_full := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_Icc] at hp
        have hpx : x ≤ (p : ℝ) :=
          (le_max_left x (η * (N : ℝ))).trans ((Nat.le_ceil x').trans (by exact_mod_cast hp.1.1))
        have hpy : (p : ℝ) ≤ y :=
          ((by exact_mod_cast hp.1.2 : (p : ℝ) ≤ (u₂ : ℝ)).trans (Nat.floor_le (by linarith))).trans
            (min_le_left y ((1 - η) * (N : ℝ)))
        have hp1 : 1 ≤ p := hp.2.1.one_le
        have hpN : p ≤ N := by exact_mod_cast (hpy.trans hyN)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hpN⟩, hp.2.1, hpx, hpy, hp.2.2.1, hp.2.2.2⟩
      have hterm_nn : ∀ p ∈ S_full, 0 ≤ Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) := fun p hp => by
        have h := (Finset.mem_filter.mp hp).2
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_le))
          (Real.log_nonneg (by exact_mod_cast h.2.2.2.2.one_le))
      have hterm_le : ∀ p ∈ S_full, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤ L ^ 2 := fun p hp => by
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        have h := (Finset.mem_filter.mp hp).2
        have h1 : Real.log (p : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast h.1.pos) (by exact_mod_cast hI.2)
        have hqN : (N - p) / a ≤ N := (Nat.div_le_self (N - p) a).trans (Nat.sub_le N p)
        have h2 : Real.log (((N - p) / a : ℕ) : ℝ) ≤ L :=
          Real.log_le_log (by exact_mod_cast h.2.2.2.2.pos) (by exact_mod_cast hqN)
        have h1nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast h.1.one_le)
        have h2nn : 0 ≤ Real.log (((N - p) / a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast h.2.2.2.2.one_le)
        rw [sq]; exact mul_le_mul h1 h2 h2nn hLpos.le
      rw [← Finset.sum_sdiff_eq_sub hsub_int]
      refine ⟨Finset.sum_nonneg fun p hp => hterm_nn p (Finset.sdiff_subset hp), ?_⟩
      -- Map S_full \ S_int injectively into two q-intervals via p ↦ (N - p) / a
      set M_η : ℕ := ⌊η * (N : ℝ)⌋₊
      set u_b : ℕ := (N - M_η) / a
      set v_b : ℕ := N / a
      set u_t : ℕ := 0
      set v_t : ℕ := M_η / a
      have hMη_le : (M_η : ℝ) ≤ η * (N : ℝ) := Nat.floor_le (by positivity)
      have hMη_gt : η * (N : ℝ) - 1 < (M_η : ℝ) := by linarith [Nat.lt_floor_add_one (η * (N : ℝ))]
      have hMη_leN : M_η ≤ N := by
        have hη1 : η ≤ 1 := by
          dsimp only [η]; rw [Real.rpow_neg hLpos.le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL_ge1 (by linarith))
        have : (M_η : ℝ) ≤ (N : ℝ) := hMη_le.trans (by nlinarith only [hη1, hNpos])
        exact_mod_cast this
      set Q_b := (Finset.Icc u_b v_b).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)
      set Q_t := (Finset.Icc u_t v_t).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)
      have hmaps : ∀ p ∈ S_full \ S_int, (N - p) / a ∈ Q_b ∪ Q_t := by
        intro p hp
        obtain ⟨hpF, hpNot⟩ := Finset.mem_sdiff.mp hp
        have ⟨hpI, hpr, hpx, hpy, hdvd, hqpr⟩ := Finset.mem_filter.mp hpF
        have hp_ltN : p < N := by
          have hpN : p ≤ N := (Finset.mem_Icc.mp hpI).2
          rcases eq_or_lt_of_le hpN with hpeq | hlt
          · exfalso
            have h2N : 2 ∣ p := hpeq ▸ even_iff_two_dvd.mp hEven
            have h2p : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2N
            omega
          · exact hlt
        have haq_lt : a * ((N - p) / a) < N := by
          have hp_pos : 0 < p := hpr.pos
          rw [Nat.mul_div_cancel' hdvd]; omega
        have hN_sub : N - a * ((N - p) / a) = p := by
          rw [Nat.mul_div_cancel' hdvd]; omega
        have hq_pred : ((N - p) / a).Prime ∧ a * ((N - p) / a) < N ∧ (N - a * ((N - p) / a)).Prime := by
          rw [hN_sub]; exact ⟨hqpr, haq_lt, hpr⟩
        have hnot_u : p < u₁ ∨ u₂ < p := by
          by_contra h; push Not at h
          exact hpNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2⟩, hpr, hdvd, hqpr⟩)
        rcases hnot_u with hlo | hhi
        · -- Bottom strip: p < u₁ = ceil(max x (η N)) and x ≤ p, so p < η N, hence p ≤ M_η
          have hp_lt_ηN : (p : ℝ) < η * (N : ℝ) := by
            by_contra hge; push Not at hge
            have hmax : x' ≤ (p : ℝ) := max_le hpx hge
            have : u₁ ≤ p := Nat.ceil_le.mpr hmax
            omega
          have hp_le_M : p ≤ M_η := Nat.le_floor hp_lt_ηN.le
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hq_pred⟩)
          · exact Nat.div_le_div_right (by omega)
          · exact Nat.div_le_div_right (Nat.sub_le N p)
        · -- Top strip: u₂ = floor(min y ((1-η) N)) < p ≤ y, so (1-η) N < p, hence N - p ≤ M_η
          have hp_gt : (1 - η) * (N : ℝ) < (p : ℝ) := by
            by_contra hle; push Not at hle
            have hmin : (p : ℝ) ≤ y' := le_min hpy hle
            have : p ≤ u₂ := Nat.le_floor hmin
            omega
          have hNp_le_M : N - p ≤ M_η := by
            have : ((N - p : ℕ) : ℝ) < η * (N : ℝ) := by
              rw [Nat.cast_sub hp_ltN.le]; linarith
            exact Nat.le_floor this.le
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, hq_pred⟩)
          exact Nat.div_le_div_right hNp_le_M
      have hinj : Set.InjOn (fun p => (N - p) / a) ((S_full \ S_int : Finset ℕ) : Set ℕ) := by
        intro p1 hp1 p2 hp2 heq
        have h1 := (Finset.mem_filter.mp (Finset.sdiff_subset hp1)).2
        have h2 := (Finset.mem_filter.mp (Finset.sdiff_subset hp2)).2
        have h1N : p1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.sdiff_subset hp1)).1).2
        have h2N : p2 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.sdiff_subset hp2)).1).2
        have hsub_eq : N - p1 = N - p2 := by
          dsimp only at heq
          rw [← Nat.mul_div_cancel' h1.2.2.2.1, ← Nat.mul_div_cancel' h2.2.2.2.1, heq]
        omega
      have hcard_sdiff : ((S_full \ S_int).card : ℝ) ≤ (Q_b.card : ℝ) + (Q_t.card : ℝ) := by
        have h1 : (S_full \ S_int).card ≤ (Q_b ∪ Q_t).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card fun q hq => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hmaps p hp
        exact_mod_cast h1.trans (Finset.card_union_le Q_b Q_t)
      -- Verify length bounds for Q_b and Q_t and apply prime_pair_interval_sieve
      have hη_over_a : 4 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ η * (N : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ ha_pos]
        have hLg_pos : 0 < L ^ γ₀ := Real.rpow_pos_of_pos hLpos _
        dsimp only [η]
        rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, le_div_iff₀ hLg_pos]
        have hNsplit : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        calc 4 * (N : ℝ) ^ ((1 : ℝ) / 2) * (a : ℝ) * L ^ γ₀
            ≤ (4 * L ^ γ₀ * Real.exp (3 * L ^ θ₂)) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
              have : 4 * (N : ℝ) ^ ((1 : ℝ) / 2) * (a : ℝ) * L ^ γ₀ =
                  (4 * L ^ γ₀ * (a : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 2) := by ring
              rw [this]; gcongr
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hbdry_N12 (by positivity)
          _ = (N : ℝ) := hNsplit
      have hN12_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hNpos.le]; exact_mod_cast hN16
      have hvb_sub_ub : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((v_b - u_b : ℕ) : ℝ) ∧
          ((v_b - u_b : ℕ) : ℝ) ≤ 2 * (η * (N : ℝ) / (a : ℝ)) := by
        have hub_le : u_b ≤ v_b := Nat.div_le_div_right (Nat.sub_le N M_η)
        rw [Nat.cast_sub hub_le]
        have hv_hi : (v_b : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self N a
        have hv_lo : (N : ℝ) / (a : ℝ) - 1 < (v_b : ℝ) := by
          have := Nat.lt_mul_div_succ N ha1
          have h1 : (N : ℝ) < (a : ℝ) * ((v_b : ℝ) + 1) := by exact_mod_cast this
          have h2 : (N : ℝ) / (a : ℝ) < (v_b : ℝ) + 1 := (div_lt_iff₀ ha_pos).mpr (by linarith only [h1])
          linarith only [h2]
        have hu_hi : (u_b : ℝ) ≤ ((N - M_η : ℕ) : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self (N - M_η) a
        have hu_lo : ((N - M_η : ℕ) : ℝ) / (a : ℝ) - 1 < (u_b : ℝ) := by
          have := Nat.lt_mul_div_succ (N - M_η) ha1
          have h1 : ((N - M_η : ℕ) : ℝ) < (a : ℝ) * ((u_b : ℝ) + 1) := by exact_mod_cast this
          have h2 : ((N - M_η : ℕ) : ℝ) / (a : ℝ) < (u_b : ℝ) + 1 := (div_lt_iff₀ ha_pos).mpr (by linarith only [h1])
          linarith only [h2]
        have hdiff_eq : (N : ℝ) / (a : ℝ) - ((N - M_η : ℕ) : ℝ) / (a : ℝ) = (M_η : ℝ) / (a : ℝ) := by
          rw [← sub_div, Nat.cast_sub hMη_leN]; ring
        have h1_a : (1 : ℝ) / (a : ℝ) ≤ 1 := by rw [div_le_one ha_pos]; exact_mod_cast ha1
        have hM_over_a_lo : η * (N : ℝ) / (a : ℝ) - 1 ≤ (M_η : ℝ) / (a : ℝ) := by
          have h1 : (η * (N : ℝ) - 1) / (a : ℝ) ≤ (M_η : ℝ) / (a : ℝ) :=
            div_le_div_of_nonneg_right hMη_gt.le ha_pos.le
          rw [sub_div] at h1; linarith
        have hM_over_a_hi : (M_η : ℝ) / (a : ℝ) ≤ η * (N : ℝ) / (a : ℝ) :=
          div_le_div_of_nonneg_right hMη_le ha_pos.le
        constructor <;> linarith
      have hvt_sub_ut : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((v_t - u_t : ℕ) : ℝ) ∧
          ((v_t - u_t : ℕ) : ℝ) ≤ η * (N : ℝ) / (a : ℝ) := by
        simp only [u_t, Nat.sub_zero]
        have hvt_hi : (v_t : ℝ) ≤ (M_η : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self M_η a
        have hvt_lo : (M_η : ℝ) / (a : ℝ) - 1 < (v_t : ℝ) := by
          have := Nat.lt_mul_div_succ M_η ha1
          have h1 : (M_η : ℝ) < (a : ℝ) * ((v_t : ℝ) + 1) := by exact_mod_cast this
          have h2 : (M_η : ℝ) / (a : ℝ) < (v_t : ℝ) + 1 := (div_lt_iff₀ ha_pos).mpr (by linarith only [h1])
          linarith only [h2]
        have h1_a : (1 : ℝ) / (a : ℝ) ≤ 1 := by rw [div_le_one ha_pos]; exact_mod_cast ha1
        have hM_over_a_lo : η * (N : ℝ) / (a : ℝ) - 1 ≤ (M_η : ℝ) / (a : ℝ) := by
          have h1 : (η * (N : ℝ) - 1) / (a : ℝ) ≤ (M_η : ℝ) / (a : ℝ) :=
            div_le_div_of_nonneg_right hMη_gt.le ha_pos.le
          rw [sub_div] at h1; linarith
        have hM_over_a_hi : (M_η : ℝ) / (a : ℝ) ≤ η * (N : ℝ) / (a : ℝ) :=
          div_le_div_of_nonneg_right hMη_le ha_pos.le
        constructor <;> linarith
      have hQb := hsieve N hN3 hEven a ha1 ha_odd ha_sq ha_cop ha_N14' u_b v_b
        (Nat.div_le_div_right (Nat.sub_le N M_η)) le_rfl hvb_sub_ub.1
      have hQt := hsieve N hN3 hEven a ha1 ha_odd ha_sq ha_cop ha_N14' u_t v_t
        (Nat.zero_le _) (Nat.div_le_div_right hMη_leN) hvt_sub_ut.1
      have hSa_nn : 0 ≤ KcThm16.Sa N a := by
        unfold KcThm16.Sa
        refine mul_nonneg hS_pos.le (Finset.prod_nonneg fun p hp => ?_)
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hne2 : p ≠ 2 := by
          intro h2; subst h2
          have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (even_iff_two_dvd.mp hEven)
          rw [ha_cop.gcd_eq_one] at this; omega
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
        exact div_nonneg (by linarith) (by linarith)
      have hQ_sum : ((Q_b.card : ℝ) + (Q_t.card : ℝ)) * L ^ 2 ≤
          3 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
        have h1 : (Q_b.card : ℝ) * L ^ 2 ≤ 2 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hQb (sq_nonneg L)
          rw [div_mul_cancel₀ _ (sq_pos_of_pos hLpos).ne'] at this
          calc (Q_b.card : ℝ) * L ^ 2 ≤ C_s * KcThm16.Sa N a * ((v_b - u_b : ℕ) : ℝ) := this
            _ ≤ C_s * KcThm16.Sa N a * (2 * (η * (N : ℝ) / (a : ℝ))) :=
                mul_le_mul_of_nonneg_left hvb_sub_ub.2 (mul_nonneg hC_s.le hSa_nn)
            _ = 2 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by ring
        have h2 : (Q_t.card : ℝ) * L ^ 2 ≤ C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hQt (sq_nonneg L)
          rw [div_mul_cancel₀ _ (sq_pos_of_pos hLpos).ne'] at this
          exact this.trans (mul_le_mul_of_nonneg_left hvt_sub_ut.2 (mul_nonneg hC_s.le hSa_nn))
        linarith
      calc ∑ p ∈ S_full \ S_int, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
          ≤ ∑ _p ∈ S_full \ S_int, L ^ 2 := Finset.sum_le_sum fun p hp => hterm_le p (Finset.sdiff_subset hp)
        _ = ((S_full \ S_int).card : ℝ) * L ^ 2 := by simp
        _ ≤ ((Q_b.card : ℝ) + (Q_t.card : ℝ)) * L ^ 2 := mul_le_mul_of_nonneg_right hcard_sdiff (sq_nonneg L)
        _ ≤ 3 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := hQ_sum
    have hdiff_nn : 0 ≤ Sum_full - Sum_int := by
      dsimp only [Sum_full, Sum_int]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun a ha => (hper_a a ha).1
    rw [abs_of_nonneg hdiff_nn]
    dsimp only [Sum_full, Sum_int]
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a ∈ (Finset.Icc 1 N).filter inA, 3 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) :=
          Finset.sum_le_sum fun a ha => (hper_a a ha).2
      _ = 3 * C_s * (η * (N : ℝ)) * ∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ 3 * C_s * (c₁⁻¹ * L ^ (-γ) * (y - x)) * (2 * (Real.log 2) ^ k * S) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hηN_le_ratio (by positivity)) hSa_sum_le
            (Finset.sum_nonneg fun a ha => by
              have ha_Fam : a ∈ (Finset.Icc 1 N).filter (InA N k lam) := by rwa [hFam_eq]
              have ha_cop := (ha_props a ha_Fam).2.2.1
              have hSa_nn : 0 ≤ KcThm16.Sa N a := by
                unfold KcThm16.Sa
                refine mul_nonneg hS_pos.le (Finset.prod_nonneg fun p hp => ?_)
                have hpr := Nat.prime_of_mem_primeFactors hp
                have hne2 : p ≠ 2 := by
                  intro h2; subst h2
                  have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (even_iff_two_dvd.mp hEven)
                  rw [ha_cop.gcd_eq_one] at this; omega
                have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
                exact div_nonneg (by linarith) (by linarith)
              exact div_nonneg hSa_nn (Nat.cast_nonneg a))
            (by positivity)
      _ = 6 * C_s * c₁⁻¹ * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by ring
  -- Main term perturbation error
  have hMT_err : |(∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ) -
        (Real.log 2) ^ k * S * (y - x)| ≤
      (C_mt + 3 * c₁⁻¹) * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by
    set SA := ∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ)
    have hrew : SA * ((u₂ - u₁ : ℕ) : ℝ) - (Real.log 2) ^ k * S * (y - x) =
        (SA - (Real.log 2) ^ k * S) * ((u₂ - u₁ : ℕ) : ℝ) +
          (Real.log 2) ^ k * S * (((u₂ - u₁ : ℕ) : ℝ) - (y - x)) := by ring
    rw [hrew]
    have h1 : |(SA - (Real.log 2) ^ k * S) * ((u₂ - u₁ : ℕ) : ℝ)| ≤
        C_mt * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (u₂ - u₁))]
      exact mul_le_mul hmt_N hu_len_le (Nat.cast_nonneg _) (by positivity)
    have h2 : |(Real.log 2) ^ k * S * (((u₂ - u₁ : ℕ) : ℝ) - (y - x))| ≤
        3 * c₁⁻¹ * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (Real.log 2) ^ k * S * |((u₂ - u₁ : ℕ) : ℝ) - (y - x)|
          ≤ (Real.log 2) ^ k * S * (3 * (η * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hu_len_diff (by positivity)
        _ ≤ (Real.log 2) ^ k * S * (3 * (c₁⁻¹ * L ^ (-γ) * (y - x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηN_le_ratio (by norm_num)) (by positivity)
        _ = 3 * c₁⁻¹ * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by ring
    calc _ ≤ |(SA - (Real.log 2) ^ k * S) * ((u₂ - u₁ : ℕ) : ℝ)| +
              |(Real.log 2) ^ k * S * (((u₂ - u₁ : ℕ) : ℝ) - (y - x))| := abs_add_le _ _
      _ ≤ C_mt * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) +
            3 * c₁⁻¹ * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := add_le_add h1 h2
      _ = (C_mt + 3 * c₁⁻¹) * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by ring
  -- Combine boundary, interior, and main-term errors
  have htri : |Sum_full - (Real.log 2) ^ k * S * (y - x)| ≤
      |Sum_full - Sum_int| +
      |Sum_int - (∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ)| +
      |(∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ) -
        (Real.log 2) ^ k * S * (y - x)| := by
    set A1 := Sum_full - Sum_int
    set A2 := Sum_int - (∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ)
    set A3 := (∑ a ∈ (Finset.Icc 1 N).filter inA, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ) -
        (Real.log 2) ^ k * S * (y - x)
    have heq : Sum_full - (Real.log 2) ^ k * S * (y - x) = A1 + A2 + A3 := by ring
    rw [heq]
    calc |A1 + A2 + A3| ≤ |A1 + A2| + |A3| := abs_add_le _ _
      _ ≤ |A1| + |A2| + |A3| := add_le_add (abs_add_le A1 A2) le_rfl
  have hC₀_eq : (6 * C_s * c₁⁻¹ + 1 + (C_mt + 3 * c₁⁻¹)) * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) =
      C₀ * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) := by
    dsimp only [C₀]; rw [div_eq_mul_inv]; ring
  change |Sum_full - (Real.log 2) ^ k * S * (y - x)| ≤ C₀ * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x)
  linarith only [htri, hBdry_err, hInt_err, hMT_err, hC₀_eq]

end

end KcThm16
