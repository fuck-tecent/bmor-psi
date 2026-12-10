import Mathlib
import Conjectures.Goldbach.KcTargetThm18SupIntervals.Defs
import Conjectures.Goldbach.KcTargetThm18SupIntervals.WeightedCor106
import Conjectures.Goldbach.KcTargetThm16Interval.Cor106
import Conjectures.Goldbach.KcTargetThm16Interval.Sieve
import Conjectures.Goldbach.KcTargetThm16Interval.Inputs.MainTerm
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Marks

/-!
Deduction of Theorem 1.8 (first assertion, supremum over multiplier-dependent intervals)
under `k > 6 + 4 * (D + γ)` from `WeightedCor106.weighted_cor106_intervals`,
`Sieve.prime_pair_interval_sieve`, and `Inputs.lem105_main_term`.
-/

noncomputable section

open Finset Filter Topology ArithmeticFunction KcThm16 KcThm16.MinRed
open scoped BigOperators Classical

namespace KcThm18

/-! ### Section 3: Final Theorem 1.8 (Supremum over multiplier-dependent intervals) -/

set_option maxHeartbeats 5000000 in
/-- First assertion of Theorem 1.8 (Karalis-Cleveland v4) under `k > 6 + 4 * (D + γ)`,
discharged from `GRHHyp`, `Prop103iWeightedStmt`, and `Lem109Stmt`. -/
theorem thm18_sup_intervals_of_grh
    (hGRH : GRHHyp) (h103w : Prop103iWeightedStmt) (h109 : Lem109Stmt) :
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ (D γ : ℝ), 0 ≤ D → 0 < γ → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
      ∃ B : ℝ, 2 ≤ B ∧ γ + 4 ≤ B ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ)
      let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
        L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B))
      let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)
      let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
      let R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
        a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
      let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ∀ J : ℕ → ℝ × ℝ, (∀ a ∈ (Finset.Icc 1 N).filter inA, 0 ≤ (J a).1 ∧ (J a).1 ≤ (J a).2 ∧ (J a).2 ≤ (N : ℝ)) →
        ∑ a ∈ (Finset.Icc 1 N).filter inA, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| ≤
          C₀ * (N : ℝ) / L ^ (D + γ) := by
  rintro ⟨β₀, hβ₀, hzf⟩ D γ hD0 hγ0 k hk_gt
  have hk_ge7 : 7 ≤ k := by
    have : (6 : ℝ) < (k : ℝ) := by linarith
    have : 6 < k := by exact_mod_cast this
    omega
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Sharp Section 17.4 Part (iii) parameters (matching IntervalDeduction, with γ₀ = D + γ + 2!)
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
  set γ₀ : ℝ := D + γ + 2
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
  -- Invoke weighted Corollary 10.6(ii) for multiplier-dependent intervals
  obtain ⟨B₀', K_cor, hB₀', hK_cor, N₁, hcor⟩ :=
    weighted_cor106_intervals hGRH h103w h109 ⟨β₀, hβ₀, hzf⟩
      hθ₂0 hθ₂half hθζ hζ1 hι0 hθιϱ hϱ1 hC0 hE0 hECζ hγ₀1 hk1 hk_cond1 hk_cond2
  set α_zf : ℝ := 1 - max ((1 + β₀) / 2) (5 / 6)
  have hα_pos : 0 < α_zf := by
    dsimp only [α_zf]; have : max ((1 + β₀) / 2) (5 / 6) < 1 := max_lt (by linarith) (by norm_num); linarith
  set B : ℝ := max B₀' ((γ + 2) / α_zf)
  have hB_ge_B₀' : B₀' ≤ B := le_max_left _ _
  have hB2 : 2 ≤ B := hB₀'.trans hB_ge_B₀'
  have hB_cond : (1 - max ((1 + β₀) / 2) (5 / 6)) * B ≥ γ + 2 := by
    have h1 : (γ + 2) / α_zf ≤ B := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hα_pos.le
    calc γ + 2 = α_zf * ((γ + 2) / α_zf) := by field_simp [hα_pos.ne']
      _ ≤ α_zf * B := h2
  obtain ⟨C_mt, hC_mt, N₂, hmt⟩ :=
    KcThm16.Inputs.lem105_main_term (rh_of_grh hGRH) β₀ hβ₀ hzf γ hγ0 B hB2 hB_cond k hk1
  obtain ⟨C_s, hC_s, N₃, _, hsieve⟩ := KcThm16.Sieve.prime_pair_interval_sieve
  set C₀ : ℝ := 2 + 40 * (C_s + 2) * (Real.log 2) ^ k
  have hC₀_pos : 0 < C₀ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  -- Eventual thresholds for N₀
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set ε_save : ℝ := C + g / 4
  have hε_pos : 0 < ε_save := by positivity
  set K_Λ : ℝ := 2 * (k : ℝ) * (7 : ℝ) ^ k * B + 3
  set K_int : ℝ := (6 : ℝ) ^ k * K_cor * K_Λ
  have hev : ∀ᶠ N : ℕ in atTop,
      max (max N₁ N₂) (max N₃ 64) ≤ N ∧
      Real.exp 20 ≤ Real.log (N : ℝ) ∧
      (7 : ℝ) ^ (k - 1) * B * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ θ₂ ∧
      C_mt * Real.log (N : ℝ) ^ (-γ) ≤ 1 ∧
      K_int * (Real.log (Real.log (N : ℝ))) ^ 3 * Real.log (N : ℝ) ^ (-ε_save) ≤ 1 ∧
      Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) ∧
      4 * Real.log (N : ℝ) ^ γ₀ * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) ∧
      4 * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 ≤
        (N : ℝ) / Real.log (N : ℝ) ^ (D + γ) ∧
      (4 : ℝ) ≤ Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) := by
    have hlam_ev : ∀ᶠ N : ℕ in atTop,
        (7 : ℝ) ^ (k - 1) * B * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ θ₂ := by
      have ho := (isLittleO_log_rpow_atTop hθ₂0).bound (show (0 : ℝ) < 1 / ((7 : ℝ) ^ (k - 1) * B) by positivity)
      filter_upwards [hL_tend.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))] with N ⟨h1, hL1⟩
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_of_nonneg (Real.log_nonneg hL1), Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _)] at h1
      have hpos : (0 : ℝ) < (7 : ℝ) ^ (k - 1) * B := by positivity
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      calc _ ≤ _ := this
        _ = Real.log (N : ℝ) ^ θ₂ := by field_simp [hpos.ne']
    have hmt_ev : ∀ᶠ N : ℕ in atTop, C_mt * Real.log (N : ℝ) ^ (-γ) ≤ 1 := by
      have ht : Tendsto (fun N : ℕ => C_mt * Real.log (N : ℝ) ^ (-γ)) atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop hγ0).comp hL_tend).const_mul C_mt
      exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    have hcor_ev : ∀ᶠ N : ℕ in atTop,
        K_int * (Real.log (Real.log (N : ℝ))) ^ 3 * Real.log (N : ℝ) ^ (-ε_save) ≤ 1 := by
      have ho := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hε_pos).bound (show (0 : ℝ) < 1 / K_int by positivity)
      filter_upwards [hL_tend.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))] with N ⟨h1, hL1⟩
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_ofNat,
        abs_of_nonneg (pow_nonneg (Real.log_nonneg hL1) 3),
        abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at h1
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
      have hpos : 0 < K_int := by positivity
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      calc _ ≤ _ := this
        _ = Real.log (N : ℝ) ^ ε_save := by field_simp [hpos.ne']
    have hexp_ev : ∀ᶠ N : ℕ in atTop, Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
      have ho := ((tendsto_rpow_atTop (sub_pos.mpr (by linarith : θ₂ < 1))).comp hL_tend).eventually_ge_atTop (24 : ℝ)
      filter_upwards [eventually_ge_atTop 4, ho] with N hN h1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le θ₂)
      dsimp only [Function.comp] at hm
      rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hm
      rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
    have hlog_pow : ∀ᶠ N : ℕ in atTop, 4 * Real.log (N : ℝ) ^ (γ₀ + 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (γ₀ + 2) (by norm_num : (0 : ℝ) < 1 / 8)).bound
        (by norm_num : (0 : ℝ) < 1 / 4)
      filter_upwards [eventually_ge_atTop 4, tendsto_natCast_atTop_atTop.eventually ho] with N hN h1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h1
      linarith
    filter_upwards [eventually_ge_atTop (max (max N₁ N₂) (max N₃ 64)), hL_tend.eventually_ge_atTop (Real.exp 20),
      hlam_ev, hmt_ev, hcor_ev, hexp_ev, hlog_pow] with N h1 h2 h3 h4 h5 h6 h7
    have h64 : 64 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans h1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) h2
    have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith [Real.add_one_le_exp (20 : ℝ)]
    have hN18_14 : (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hLγ_le : 4 * Real.log (N : ℝ) ^ γ₀ ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
      have : Real.log (N : ℝ) ^ γ₀ ≤ Real.log (N : ℝ) ^ (γ₀ + 2) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      linarith
    have hbd1 : 4 * Real.log (N : ℝ) ^ γ₀ * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h14 : (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hle : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      calc _ ≤ (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) := mul_le_mul hLγ_le h6 (Real.exp_pos _).le (by positivity)
        _ = (N : ℝ) ^ ((1 : ℝ) / 4) := h14
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := hle
    have hbd2 : 4 * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 ≤
        (N : ℝ) / Real.log (N : ℝ) ^ (D + γ) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos (D + γ))]
      have hLpow : Real.log (N : ℝ) ^ 2 * Real.log (N : ℝ) ^ (D + γ) = Real.log (N : ℝ) ^ γ₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]; dsimp [γ₀]; congr 1; push_cast; ring
      have hNpow : (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        nth_rw 2 [← Real.rpow_one (N : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      calc 4 * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 *
              Real.log (N : ℝ) ^ (D + γ)
          = (4 * Real.log (N : ℝ) ^ γ₀) * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.sqrt (N : ℝ) := by
            rw [← hLpow]; ring
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) * Real.sqrt (N : ℝ) := by gcongr
        _ ≤ (N : ℝ) := hNpow
    have hbd3 : (4 : ℝ) ≤ Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) := by
      rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos γ₀)]
      have : (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (N : ℝ) := by
        nth_rw 2 [← Real.rpow_one (N : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      linarith
    exact ⟨h1, h2, h3, h4, h5, h6.trans hN18_14, hbd1, hbd2, hbd3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  have hBγ4 : γ + 4 ≤ B := by
    have hα_le : α_zf ≤ 1 / 6 := by
      dsimp only [α_zf]; linarith [le_max_right ((1 + β₀) / 2) (5 / 6)]
    have h1 : (γ + 2) / α_zf ≤ B := le_max_right _ _
    have h2 : 6 * (γ + 2) ≤ (γ + 2) / α_zf := by
      rw [le_div_iff₀ hα_pos]; nlinarith only [hα_le, hγ0]
    linarith only [h1, h2, hγ0]
  refine ⟨B, hB2, hBγ4, C₀, hC₀_pos, N₀, ?_⟩
  intro N hN hEven
  obtain ⟨hNmax, hL20, hlam_top, hmt_small, hcor_small, hexp_14, hbdry, hshort_tot, h4_lo⟩ := hN₀ N hN
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hNmax
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hNmax
  have hN3 : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hNmax
  have hN64 : 64 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hNmax
  dsimp only
  set L := Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hL20
  have hL1 : 1 ≤ L := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hlogL1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 20) hL20
    rw [Real.log_exp] at this; linarith
  -- Connect polylogarithmic P / inA to KcThm16.markSet / InA with lam_poly
  let lam_poly : ℕ → ℝ := fun j => (7 : ℝ) ^ (j - 1) * B * Real.log L
  have hFam_poly : Family N k lam_poly B₀' θ₂ := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp [lam_poly]; simp only [pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_right hB_ge_B₀' (by linarith)
    · dsimp [lam_poly]; exact hlam_top
    · intro i hi _; dsimp [lam_poly]
      have hpow : (7 : ℝ) ^ i = 7 * (7 : ℝ) ^ (i - 1) := by
        cases i with | zero => omega | succ m => simp [pow_succ']
      rw [hpow]; linarith
  have hP_eq : ∀ i : Fin k,
      (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
        L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)) =
      markSet N k lam_poly i := by
    intro i; ext ℓ
    have heq1 : Real.log L * ((7 : ℝ) ^ (i : ℕ) * B) = (7 : ℝ) ^ (i : ℕ) * B * Real.log L := by ring
    have heq2 : Real.log L * (2 * (7 : ℝ) ^ (i : ℕ) * B) = 2 * ((7 : ℝ) ^ (i : ℕ) * B * Real.log L) := by ring
    simp only [markSet, Finset.mem_filter, lam_poly, Nat.add_sub_cancel, Real.rpow_natCast,
      Real.rpow_def_of_pos hLpos, heq1, heq2]
  set Fam := (Finset.Icc 1 N).filter (InA N k lam_poly)
  have hFam_eq : (Finset.Icc 1 N).filter (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
        L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)))).card = 1)) = Fam := by
    ext a; simp only [Fam, InA, Finset.mem_filter, hP_eq]
  rw [hFam_eq]
  -- Bounds on Vmass and Λsum for lam_poly
  have hfl := family_large hFam_poly hB₀' hθ₂half hL20
  have hVi := Vi_bounds hFam_poly (by linarith only [hB₀']) (by omega) hfl.1 hfl.2.1 hfl.2.2
  have hV_hi : Vmass N k lam_poly ≤ (6 : ℝ) ^ k := hVi.2.2
  have hV_pos : 0 < Vmass N k lam_poly := lt_of_lt_of_le (by positivity) hVi.2.1
  have hΛ_le : (∑ i : Fin k, lam_poly ((i : ℕ) + 1)) / Real.log 2 + 3 ≤ K_Λ * Real.log L := by
    have hsum : ∑ i : Fin k, lam_poly ((i : ℕ) + 1) ≤ (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by
      calc ∑ i : Fin k, lam_poly ((i : ℕ) + 1)
          ≤ ∑ _i : Fin k, (7 : ℝ) ^ k * B * Real.log L := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp [lam_poly]
            have hp : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            gcongr
        _ = (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by simp [nsmul_eq_mul]; ring
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hdiv : (∑ i : Fin k, lam_poly ((i : ℕ) + 1)) / Real.log 2 ≤ 2 * (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by
      rw [div_le_iff₀ (by linarith only [hlog2])]
      have hX_nn : 0 ≤ (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 2 * (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L by positivity)
      linarith only [hsum, hmul]
    have h3 : (3 : ℝ) ≤ 3 * Real.log L := by linarith only [hlogL1]
    have hK : K_Λ * Real.log L = 2 * (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L + 3 * Real.log L := by
      dsimp only [K_Λ]; ring
    linarith only [hdiv, h3, hK]
  -- Main term sum bound via lem105_main_term + Sval_le_linear_log
  have hmt_N := hmt N hN2 hEven (by omega)
  dsimp only at hmt_N
  have hsum_Sa_le : ∑ a ∈ Fam, KcThm16.Sa N a / (a : ℝ) ≤ 2 * (Real.log 2) ^ k * KcThm16.Sval N := by
    have hrew : (∑ a ∈ Fam, KcThm16.Sa N a / (a : ℝ)) =
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a => Squarefree a ∧ a.primeFactors.card = k ∧
          ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
            L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)))).card = 1)),
          KcThm16.Sa N a / (a : ℝ) := by rw [← hFam_eq]
    rw [hrew]
    have h1 : (∑ a ∈ (Finset.Icc 1 N).filter (fun a => Squarefree a ∧ a.primeFactors.card = k ∧
          ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
            L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)))).card = 1)),
          KcThm16.Sa N a / (a : ℝ)) - (Real.log 2) ^ k * KcThm16.Sval N ≤
        C_mt * L ^ (-γ) * (Real.log 2) ^ k * KcThm16.Sval N := (abs_le.mp hmt_N).2
    have hS_pos : 0 < (Real.log 2) ^ k * KcThm16.Sval N := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have := Sval_ge_half N
      positivity
    have h2 : C_mt * L ^ (-γ) * ((Real.log 2) ^ k * KcThm16.Sval N) ≤ (Real.log 2) ^ k * KcThm16.Sval N := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmt_small hS_pos.le
    have hassoc : C_mt * L ^ (-γ) * (Real.log 2) ^ k * KcThm16.Sval N =
        C_mt * L ^ (-γ) * ((Real.log 2) ^ k * KcThm16.Sval N) := by ring
    linarith only [h1, h2, hassoc]
  have hSval_le : KcThm16.Sval N ≤ 4 * L + 2 := Sval_le_linear_log (by omega)
  have hsum_Sa_log : ∑ a ∈ Fam, KcThm16.Sa N a / (a : ℝ) ≤ 10 * (Real.log 2) ^ k * L := by
    have h5L : KcThm16.Sval N ≤ 5 * L := by linarith only [hSval_le, hL20, Real.add_one_le_exp (20 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left h5L (show 0 ≤ 2 * (Real.log 2) ^ k by
      exact mul_nonneg zero_le_two (pow_nonneg (Real.log_pos (by norm_num)).le k))
    linarith only [hsum_Sa_le, hmul]
  -- Basic facts about a ∈ Fam for sieve
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam_poly i) (markSet N k lam_poly j) :=
    fun i j hij => markSet_disjoint hFam_poly (by linarith only [hB₀']) (by omega) hij
  have ha_sieve : ∀ a ∈ Fam, 1 ≤ a ∧ Odd a ∧ Squarefree a ∧ Nat.Coprime a N ∧ (a : ℝ) ≤ Real.exp (3 * L ^ θ₂) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hInA := (Finset.mem_filter.mp ha).2
    obtain ⟨f, hf, hfa⟩ := (inA_iff_prod hdisj a).mp hInA
    have hcop : Nat.Coprime a N := by
      rw [hfa]; apply Nat.coprime_prod_left_iff.mpr; intro i _
      have hfi := mem_markSet.mp (hf i)
      exact hfi.2.1.coprime_iff_not_dvd.mpr hfi.2.2.1
    have hodd : Odd a := by
      rw [Nat.odd_iff]
      by_contra he
      have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
      have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
      have h21 := Nat.dvd_gcd h2a h2N
      rw [hcop] at h21
      norm_num at h21
    have ha_le : (a : ℝ) ≤ Real.exp (3 * L ^ θ₂) := by
      rw [hfa, Nat.cast_prod]
      have hgeom : ∀ i : Fin k, lam_poly ((i : ℕ) + 1) ≤ (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) * lam_poly k := by
        intro i
        have hstep : ∀ d : ℕ, (i : ℕ) + 1 + d ≤ k →
            (7 : ℝ) ^ d * lam_poly ((i : ℕ) + 1) ≤ lam_poly ((i : ℕ) + 1 + d) := by
          intro d; induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            have h2 := hFam_poly.2.2 ((i : ℕ) + 1 + d) (by omega) (by omega)
            have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 7)
            rw [pow_succ', mul_assoc, ← Nat.add_assoc]; linarith only [h2, h3]
        have h := hstep (k - 1 - (i : ℕ)) (by omega)
        rw [show (i : ℕ) + 1 + (k - 1 - (i : ℕ)) = k by omega] at h
        rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith only [h]
      have hsum_pow : ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) ≤ 3 / 2 := by
        have hrew : ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) = ∑ j ∈ Finset.range k, (1 / 7 : ℝ) ^ j :=
          Finset.sum_bij (fun i _ => k - 1 - (i : ℕ)) (fun i _ => Finset.mem_range.mpr (by omega))
            (fun i₁ _ i₂ _ h => Fin.ext (by omega))
            (fun j hj => ⟨⟨k - 1 - j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ => rfl)
        rw [hrew, geom_sum_eq (by norm_num : (1 / 7 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 7 : ℝ) ^ k := pow_nonneg (by norm_num) k
        have heq : ((1 / 7 : ℝ) ^ k - 1) / (1 / 7 - 1) = (1 - (1 / 7 : ℝ) ^ k) * (7 / 6) := by ring
        linarith only [hnn, heq]
      have hlamk_nn : 0 ≤ lam_poly k := by dsimp [lam_poly]; positivity
      have hsum_lam : ∑ i : Fin k, 2 * lam_poly ((i : ℕ) + 1) ≤ 3 * L ^ θ₂ := by
        calc ∑ i : Fin k, 2 * lam_poly ((i : ℕ) + 1)
            ≤ ∑ i : Fin k, 2 * ((1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) * lam_poly k) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgeom i) (by norm_num)
          _ = 2 * lam_poly k * ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 2 * lam_poly k * (3 / 2) := mul_le_mul_of_nonneg_left hsum_pow (by positivity)
          _ = 3 * lam_poly k := by ring
          _ ≤ 3 * L ^ θ₂ := mul_le_mul_of_nonneg_left hFam_poly.2.1 (by norm_num)
      calc ∏ i : Fin k, (f i : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam_poly ((i : ℕ) + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => (mem_markSet.mp (hf i)).2.2.2.2
        _ = Real.exp (∑ i : Fin k, 2 * lam_poly ((i : ℕ) + 1)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (3 * L ^ θ₂) := Real.exp_le_exp.mpr hsum_lam
    exact ⟨ha1, hodd, hInA.1, hcop, ha_le⟩
  have hcard_Fam : (Fam.card : ℝ) ≤ Real.exp (3 * L ^ θ₂) := by
    have hsub : Fam ⊆ Finset.Icc 1 ⌊Real.exp (3 * L ^ θ₂)⌋₊ := fun a ha =>
      Finset.mem_Icc.mpr ⟨(ha_sieve a ha).1, Nat.le_floor (ha_sieve a ha).2.2.2.2⟩
    have hc : Fam.card ≤ ⌊Real.exp (3 * L ^ θ₂)⌋₊ := by
      have := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 _); omega
    exact (by exact_mod_cast hc : (Fam.card : ℝ) ≤ _).trans (Nat.floor_le (Real.exp_pos _).le)
  -- Now take any choice of intervals J : ℕ → ℝ × ℝ
  intro J hJ
  set R_fn := fun (a : ℕ) (x y : ℝ) =>
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
      a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  -- Edge cutoffs lo_cut = ⌈L^(-γ₀) * N⌉, hi_cut = ⌊(1 - L^(-γ₀)) * N⌋
  let lo_cut : ℕ := Nat.ceil (L ^ (-γ₀) * (N : ℝ))
  let hi_cut : ℕ := Nat.floor ((1 - L ^ (-γ₀)) * (N : ℝ))
  have hlo_ge : L ^ (-γ₀) * (N : ℝ) ≤ (lo_cut : ℝ) := Nat.le_ceil _
  have hhi_le : (hi_cut : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ) :=
    Nat.floor_le (by
      have hle1 : L ^ (-γ₀) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith only [hγ₀1])
      exact mul_nonneg (by linarith only [hle1]) hNpos.le)
  have hhi_expand : (1 - L ^ (-γ₀)) * (N : ℝ) = (N : ℝ) - L ^ (-γ₀) * (N : ℝ) := by ring
  have hhi_le_N : (hi_cut : ℝ) ≤ (N : ℝ) := by
    have hnn : 0 ≤ L ^ (-γ₀) * (N : ℝ) := by positivity
    linarith only [hhi_le, hhi_expand, hnn]
  have hlo_lt_hi : lo_cut ≤ hi_cut := by
    have h1 : (lo_cut : ℝ) ≤ L ^ (-γ₀) * (N : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (N : ℝ) - L ^ (-γ₀) * (N : ℝ) - 1 < (hi_cut : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((1 - L ^ (-γ₀)) * (N : ℝ))
      linarith only [hfl, hhi_expand]
    have h3 : 2 * L ^ (-γ₀) * (N : ℝ) + 2 < (N : ℝ) := by
      have hLγ_ge : 4 ≤ L ^ γ₀ := by
        have hL4 : (4 : ℝ) ≤ L := by linarith only [hL20, Real.add_one_le_exp (20 : ℝ)]
        have hLp : L ≤ L ^ γ₀ := by nth_rw 1 [← Real.rpow_one L]; exact Real.rpow_le_rpow_of_exponent_le hL1 hγ₀1
        linarith only [hL4, hLp]
      have hdiv : L ^ (-γ₀) * (N : ℝ) ≤ (N : ℝ) / 4 := by
        rw [Real.rpow_neg hLpos.le, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hNpos.le (by norm_num) hLγ_ge
      have hN64r : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
      linarith only [hdiv, hN64r]
    have hlt : (lo_cut : ℝ) < (hi_cut : ℝ) := by linarith only [h1, h2, h3]
    exact_mod_cast hlt.le
  -- Bound R_fn on ANY edge interval [0, lo_cut] or [hi_cut, N] via Sieve.prime_pair_interval_sieve!
  have hedge_R : ∀ a ∈ Fam, ∀ (x y : ℝ), 0 ≤ x → x ≤ y → y ≤ (N : ℝ) →
      y - x ≤ L ^ (-γ₀) * (N : ℝ) + 2 →
      R_fn a x y ≤ C_s * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ)) +
        2 * Real.sqrt (N : ℝ) * L ^ 2 := by
    intro a ha x y hx hxy hy hlen
    obtain ⟨ha1, hodd, hsqf, hcop, hale⟩ := ha_sieve a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    -- Map p ∈ [x, y] with a ∣ (N - p) to q = (N - p) / a ∈ Icc q_lo q_hi
    let q_lo : ℕ := (N - Nat.floor y) / a
    let q_hi : ℕ := min (N / a) ((N - Nat.ceil x) / a + 1)
    have hR_le_card : R_fn a x y ≤
        (((Finset.Icc q_lo q_hi).filter (fun q => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) * L ^ 2 := by
      let Sp := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
        a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
      let Sq := (Finset.Icc q_lo q_hi).filter (fun q => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)
      have hmaps : Set.MapsTo (fun p => (N - p) / a) (↑Sp : Set ℕ) (↑Sq : Set ℕ) := by
        intro p hp
        simp only [Finset.mem_coe, Sp, Sq, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        obtain ⟨⟨hp1, hpN⟩, hpr, hxp, hpy, hdvd, hqpr⟩ := hp
        have haq : a * ((N - p) / a) = N - p := Nat.mul_div_cancel' hdvd
        have hlt : a * ((N - p) / a) < N := by omega
        have hsub_eq : N - a * ((N - p) / a) = p := by omega
        have hq_lo : q_lo ≤ (N - p) / a := by
          have hp_fl : p ≤ Nat.floor y := Nat.le_floor hpy
          exact Nat.div_le_div_right (Nat.sub_le_sub_left hp_fl N)
        have hq_hi : (N - p) / a ≤ q_hi := by
          apply le_min
          · exact Nat.div_le_div_right (Nat.sub_le N p)
          · have hp_ce : Nat.ceil x ≤ p := Nat.ceil_le.mpr hxp
            exact (Nat.div_le_div_right (Nat.sub_le_sub_left hp_ce N)).trans (Nat.le_succ _)
        exact ⟨⟨hq_lo, hq_hi⟩, hqpr, hlt, by rw [hsub_eq]; exact hpr⟩
      have hinj : Set.InjOn (fun p => (N - p) / a) (↑Sp : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Sp, Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
        have h1 := Nat.mul_div_cancel' hp₁.2.2.2.2.1
        have h2 := Nat.mul_div_cancel' hp₂.2.2.2.2.1
        dsimp only at heq; rw [heq] at h1; omega
      have hcard : Sp.card ≤ Sq.card := Finset.card_le_card_of_injOn _ hmaps hinj
      calc R_fn a x y ≤ ∑ _p ∈ Sp, L ^ 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpI, hpr, _, _, hdvd, hqpr⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp1, hpN⟩ := Finset.mem_Icc.mp hpI
            have h1 : Real.log (p : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hpN)
            have h2 : Real.log (((N - p) / a : ℕ) : ℝ) ≤ L :=
              Real.log_le_log (by exact_mod_cast hqpr.pos) (by exact_mod_cast ((Nat.div_le_self _ _).trans (Nat.sub_le N p)))
            have h1nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
            have h2nn : 0 ≤ Real.log (((N - p) / a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hqpr.one_le)
            rw [sq]; exact mul_le_mul h1 h2 h2nn hLpos.le
        _ = (Sp.card : ℝ) * L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Sq.card : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg L)
    refine hR_le_card.trans ?_
    have hq_width : ((q_hi - q_lo : ℕ) : ℝ) ≤ 2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ) := by
      have h1 : (q_hi : ℝ) ≤ ((N - Nat.ceil x : ℕ) : ℝ) / (a : ℝ) + 1 := by
        have : q_hi ≤ (N - Nat.ceil x) / a + 1 := min_le_right _ _
        have hr : (q_hi : ℝ) ≤ (((N - Nat.ceil x) / a : ℕ) : ℝ) + 1 := by exact_mod_cast this
        have hdiv : (((N - Nat.ceil x) / a : ℕ) : ℝ) ≤ ((N - Nat.ceil x : ℕ) : ℝ) / (a : ℝ) := Nat.cast_div_le
        linarith only [hr, hdiv]
      have h2 : ((N - Nat.floor y : ℕ) : ℝ) / (a : ℝ) - 1 < (q_lo : ℝ) := by
        have hfl : ((N - Nat.floor y : ℕ) : ℝ) / (a : ℝ) < (q_lo : ℝ) + 1 := by
          rw [div_lt_iff₀ ha_pos]
          have hlt_nat : N - Nat.floor y < (q_lo + 1) * a := by
            dsimp only [q_lo]; rw [mul_comm]; exact Nat.lt_mul_div_succ (N - Nat.floor y) (by omega)
          exact_mod_cast hlt_nat
        linarith only [hfl]
      have hcx : Nat.ceil x ≤ N := Nat.ceil_le.mpr (hxy.trans hy)
      have hfy : Nat.floor y ≤ N := Nat.floor_le_of_le hy
      have hdiff_N : ((N - Nat.ceil x : ℕ) : ℝ) - ((N - Nat.floor y : ℕ) : ℝ) ≤ L ^ (-γ₀) * (N : ℝ) + 2 := by
        rw [Nat.cast_sub hcx, Nat.cast_sub hfy]
        have hx1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
        have hy1 : (Nat.floor y : ℝ) ≤ y := Nat.floor_le (hx.trans hxy)
        linarith only [hlen, hx1, hy1]
      have h3 : (2 : ℝ) + 2 / (a : ℝ) ≤ L ^ (-γ₀) * (N : ℝ) / (a : ℝ) := by
        have h4a : 4 * (a : ℝ) ≤ L ^ (-γ₀) * (N : ℝ) := by
          rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos γ₀)]
          have h1' : 4 * (a : ℝ) * L ^ γ₀ ≤ 4 * L ^ γ₀ * Real.exp (3 * L ^ θ₂) := by
            have hm := mul_le_mul_of_nonneg_left hale (by positivity : 0 ≤ 4 * L ^ γ₀)
            linarith only [hm]
          have hsqN : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
            nth_rw 2 [← Real.rpow_one (N : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega) (by norm_num)
          linarith only [h1', hbdry, hsqN]
        have h2a : 2 / (a : ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast ha1)
        rw [le_div_iff₀ ha_pos]
        have hmul := mul_le_mul_of_nonneg_right (show 2 + 2 / (a : ℝ) ≤ 4 by linarith only [h2a]) ha_pos.le
        linarith only [hmul, h4a]
      rcases le_or_gt q_hi q_lo with hle | hgt
      · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; positivity
      · rw [Nat.cast_sub hgt.le]
        have hsub : ((N - Nat.ceil x : ℕ) : ℝ) / (a : ℝ) - ((N - Nat.floor y : ℕ) : ℝ) / (a : ℝ) ≤
            (L ^ (-γ₀) * (N : ℝ) + 2) / (a : ℝ) := by
          rw [← sub_div]; exact div_le_div_of_nonneg_right hdiff_N ha_pos.le
        rw [add_div] at hsub
        have h2L : 2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ) = L ^ (-γ₀) * (N : ℝ) / (a : ℝ) + L ^ (-γ₀) * (N : ℝ) / (a : ℝ) := by ring
        linarith only [h1, h2, hsub, h3, h2L]
    have hSa_nn : 0 ≤ KcThm16.Sa N a := by
      unfold KcThm16.Sa
      refine mul_nonneg (by linarith only [Sval_ge_half N]) (Finset.prod_nonneg fun p hp => ?_)
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hnd : ¬ (p ∣ N) := fun hd => by
        have h1 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd
        rw [hcop] at h1; exact hpr.not_dvd_one h1
      have hne2 : p ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp hEven)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
      exact div_nonneg (by linarith only [hp3]) (by linarith only [hp3])
    rcases le_or_gt ((N : ℝ) ^ ((1 : ℝ) / 2)) ((q_hi - q_lo : ℕ) : ℝ) with hbig | hsmall
    · rcases le_or_gt q_lo q_hi with hqle | hqgt
      · have hs := hsieve N hN3 hEven a ha1 hodd hsqf hcop (hale.trans hexp_14) q_lo q_hi hqle (min_le_left _ _) hbig
        have hL2ne : L ^ 2 ≠ 0 := by positivity
        calc _ ≤ (C_s * KcThm16.Sa N a * ((q_hi - q_lo : ℕ) : ℝ) / L ^ 2) * L ^ 2 :=
              mul_le_mul_of_nonneg_right hs (sq_nonneg L)
          _ = C_s * KcThm16.Sa N a * ((q_hi - q_lo : ℕ) : ℝ) := by field_simp [hL2ne]
          _ ≤ C_s * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ)) := by gcongr
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
        positivity
    · have hcard_le : ((Finset.Icc q_lo q_hi).filter (fun q => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card ≤
          q_hi - q_lo + 1 := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      have hcard_r : (((Finset.Icc q_lo q_hi).filter (fun q => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) ≤
          2 * Real.sqrt (N : ℝ) := by
        have h1 : (((Finset.Icc q_lo q_hi).filter (fun q => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) ≤
            ((q_hi - q_lo : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
        rw [Real.sqrt_eq_rpow]
        have h1N : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.one_le_rpow (by exact_mod_cast show 1 ≤ N by omega) (by norm_num)
        linarith only [h1, hsmall, h1N]
      have h1 : (((Finset.Icc q_lo q_hi).filter (fun q => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) * L ^ 2 ≤
          2 * Real.sqrt (N : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_right hcard_r (sq_nonneg L)
      have hnn : 0 ≤ C_s * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ)) := by positivity
      linarith only [h1, hnn]
  -- Define clipped integer interior intervals (u a, v a) and optimal signs ε a ∈ {-1, 0, 1}
  let x_in : ℕ → ℝ := fun a => max (J a).1 (lo_cut : ℝ)
  let y_in : ℕ → ℝ := fun a => min (J a).2 (hi_cut : ℝ)
  let hasInt : ℕ → Prop := fun a => Nat.ceil (x_in a) ≤ Nat.floor (y_in a)
  let u_fn : ℕ → ℕ := fun a => if hasInt a then Nat.ceil (x_in a) else lo_cut
  let v_fn : ℕ → ℕ := fun a => if hasInt a then Nat.floor (y_in a) else lo_cut
  let R_int : ℕ → ℝ := fun a =>
    ∑ p ∈ (Finset.Icc (u_fn a) (v_fn a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  let diff_int : ℕ → ℝ := fun a => R_int a - KcThm16.Sa N a * ((v_fn a - u_fn a : ℕ) : ℝ) / (a : ℝ)
  let ε_fn : ℕ → ℝ := fun a => if hasInt a then (if 0 ≤ diff_int a then 1 else -1) else 0
  have huv_ok : ∀ a ∈ Fam, L ^ (-γ₀) * (N : ℝ) ≤ (u_fn a : ℝ) ∧ u_fn a ≤ v_fn a ∧
      (v_fn a : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ) := by
    intro a _
    dsimp only [u_fn, v_fn]
    split_ifs with h
    · have hu_lo : lo_cut ≤ Nat.ceil (x_in a) := by
        exact_mod_cast (le_max_right (J a).1 (lo_cut : ℝ)).trans (Nat.le_ceil _)
      have hv_hi : Nat.floor (y_in a) ≤ hi_cut := Nat.floor_le_of_le (min_le_right _ _)
      exact ⟨hlo_ge.trans (Nat.cast_le.mpr hu_lo), h, (Nat.cast_le.mpr hv_hi).trans hhi_le⟩
    · exact ⟨hlo_ge, le_rfl, (Nat.cast_le.mpr hlo_lt_hi).trans hhi_le⟩
  have hε_ok : ∀ a, |ε_fn a| ≤ 1 := fun a => by dsimp [ε_fn]; split_ifs <;> norm_num
  -- Apply weighted_cor106_intervals!
  have hcor_app := hcor N hN1 hEven lam_poly hFam_poly u_fn v_fn ε_fn huv_ok hε_ok
  dsimp only at hcor_app
  have hsum_int_bd : ∑ a ∈ Fam, (if hasInt a then |diff_int a| else 0) ≤ (N : ℝ) / L ^ (D + γ) := by
    have hsum_eq : ∑ a ∈ Fam, (if hasInt a then |diff_int a| else 0) =
        ∑ a ∈ Fam, ε_fn a * diff_int a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [ε_fn]
      split_ifs with h1 h2
      · rw [one_mul, abs_of_nonneg h2]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h2)]
      · rw [zero_mul]
    rw [hsum_eq]
    have hmul_V : |∑ a ∈ Fam, ε_fn a * diff_int a| ≤
        Vmass N k lam_poly * (K_cor * ((∑ i : Fin k, lam_poly ((i : ℕ) + 1)) / Real.log 2 + 3) *
          (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hV_pos.le)] at hcor_app
      have := mul_le_mul_of_nonneg_left hcor_app hV_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul] at this
    have hpow_exp : L ^ (5 / 2 - C - E / 2) = L ^ (-ε_save) / L ^ (D + γ) := by
      rw [← Real.rpow_sub hLpos]
      dsimp only [ε_save, E]; congr 1; ring
    have hle := (le_abs_self _).trans hmul_V
    refine hle.trans ?_
    calc Vmass N k lam_poly * (K_cor * ((∑ i : Fin k, lam_poly ((i : ℕ) + 1)) / Real.log 2 + 3) *
            (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2)
        ≤ (6 : ℝ) ^ k * (K_cor * (K_Λ * Real.log L) * (N : ℝ) *
            (L ^ (-ε_save) / L ^ (D + γ)) * (Real.log L) ^ 2) := by
          rw [← hpow_exp]; gcongr
      _ = (K_int * (Real.log L) ^ 3 * L ^ (-ε_save)) * ((N : ℝ) / L ^ (D + γ)) := by
          dsimp only [K_int]; ring
      _ ≤ 1 * ((N : ℝ) / L ^ (D + γ)) := mul_le_mul_of_nonneg_right hcor_small (by positivity)
      _ = (N : ℝ) / L ^ (D + γ) := one_mul _
  -- Relate each a ∈ Fam's full interval error to interior error + two edge slivers!
  have hper_a_full : ∀ a ∈ Fam,
      |R_fn a (J a).1 (J a).2 - KcThm16.Sa N a * ((J a).2 - (J a).1) / (a : ℝ)| ≤
      (if hasInt a then |diff_int a| else 0) +
      (2 * C_s + 4) * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ)) +
      4 * Real.sqrt (N : ℝ) * L ^ 2 := by
    intro a ha
    obtain ⟨hx0, hxy, hyN⟩ := hJ a ha
    have ha1 := (ha_sieve a ha).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hSa_nn : 0 ≤ KcThm16.Sa N a := by
      unfold KcThm16.Sa
      refine mul_nonneg (by linarith only [Sval_ge_half N]) (Finset.prod_nonneg fun p hp => ?_)
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hnd : ¬ (p ∣ N) := fun hd => by
        have h1 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd
        rw [(ha_sieve a ha).2.2.2.1] at h1; exact hpr.not_dvd_one h1
      have hne2 : p ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp hEven)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
      exact div_nonneg (by linarith only [hp3]) (by linarith only [hp3])
    -- Split R_fn a (J a).1 (J a).2 into interior [lo_cut, hi_cut] + left [0, lo_cut - 1] + right [hi_cut + 1, N]
    have hR_split : R_fn a (J a).1 (J a).2 - (if hasInt a then R_int a else 0) ≤
        R_fn a 0 (lo_cut : ℝ) + R_fn a (hi_cut : ℝ) (N : ℝ) ∧
        0 ≤ R_fn a (J a).1 (J a).2 - (if hasInt a then R_int a else 0) := by
      have hR_int_eq : (if hasInt a then R_int a else 0) =
          ∑ p ∈ ((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ (J a).1 ≤ (p : ℝ) ∧ (p : ℝ) ≤ (J a).2 ∧
            a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))).filter (fun p => lo_cut ≤ p ∧ p ≤ hi_cut),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) := by
        by_cases hI : hasInt a
        · rw [ite_eq_left hI]
          dsimp only [R_int, u_fn, v_fn]
          rw [ite_eq_left hI, ite_eq_left hI]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hp1, hp2⟩, hpr, hdvd, hq⟩
            have hx_le : x_in a ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hp1)
            have hy_ge : (p : ℝ) ≤ y_in a := (by exact_mod_cast hp2 : (p : ℝ) ≤ _).trans (Nat.floor_le (by
              have hxce : (x_in a) ≤ (Nat.ceil (x_in a) : ℝ) := Nat.le_ceil _
              have hcf : (Nat.ceil (x_in a) : ℝ) ≤ (Nat.floor (y_in a) : ℝ) := by exact_mod_cast hI
              by_contra hneg; push Not at hneg
              rw [Nat.floor_eq_zero.mpr (by linarith only [hneg]), Nat.cast_zero] at hcf
              have hlo_pos : (1 : ℝ) ≤ (lo_cut : ℝ) := by linarith only [hlo_ge, h4_lo]
              have hx1 : (1 : ℝ) ≤ x_in a := hlo_pos.trans (le_max_right _ _)
              linarith only [hxce, hcf, hx1]))
            have hlo_p : lo_cut ≤ p := by exact_mod_cast (le_max_right (J a).1 (lo_cut : ℝ)).trans hx_le
            have hp_hi : p ≤ hi_cut := by exact_mod_cast hy_ge.trans (min_le_right (J a).2 (hi_cut : ℝ))
            have hp_ge1 : 1 ≤ p := by
              have h1lo : (1 : ℝ) ≤ (lo_cut : ℝ) := by linarith only [hlo_ge, h4_lo]
              have h1lo' : 1 ≤ lo_cut := by exact_mod_cast h1lo
              exact h1lo'.trans hlo_p
            have hp_leN : p ≤ N := hp_hi.trans (by exact_mod_cast hhi_le_N)
            exact ⟨⟨⟨hp_ge1, hp_leN⟩, hpr, (le_max_left _ _).trans hx_le, hy_ge.trans (min_le_left _ _), hdvd, hq⟩, hlo_p, hp_hi⟩
          · rintro ⟨⟨_, hpr, hxp, hpy, hdvd, hq⟩, hlo_p, hp_hi⟩
            have hx_le : x_in a ≤ (p : ℝ) := max_le hxp (by exact_mod_cast hlo_p)
            have hy_ge : (p : ℝ) ≤ y_in a := le_min hpy (by exact_mod_cast hp_hi)
            exact ⟨⟨Nat.ceil_le.mpr hx_le, Nat.le_floor hy_ge⟩, hpr, hdvd, hq⟩
        · rw [ite_eq_right hI]
          symm
          refine Finset.sum_eq_zero fun p hp => ?_
          exfalso
          simp only [Finset.mem_filter] at hp
          have hx_le : x_in a ≤ (p : ℝ) := max_le hp.1.2.2.1 (by exact_mod_cast hp.2.1)
          have hy_ge : (p : ℝ) ≤ y_in a := le_min hp.1.2.2.2.1 (by exact_mod_cast hp.2.2)
          exact hI ((Nat.ceil_le.mpr hx_le).trans (Nat.le_floor hy_ge))
      rw [hR_int_eq]
      let Sfull := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ (J a).1 ≤ (p : ℝ) ∧ (p : ℝ) ≤ (J a).2 ∧
        a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
      let f : ℕ → ℝ := fun p => Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
      have hf_nn : ∀ p ∈ Sfull, 0 ≤ f p := fun p hp => by
        obtain ⟨_, hpr, _, _, _, hq⟩ := Finset.mem_filter.mp hp
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le))
          (Real.log_nonneg (by exact_mod_cast hq.one_le))
      have hdiff_eq : R_fn a (J a).1 (J a).2 - ∑ p ∈ Sfull.filter (fun p => lo_cut ≤ p ∧ p ≤ hi_cut), f p =
          ∑ p ∈ Sfull.filter (fun p => ¬ (lo_cut ≤ p ∧ p ≤ hi_cut)), f p := by
        have hpart := Finset.sum_filter_add_sum_filter_not Sfull (fun p => lo_cut ≤ p ∧ p ≤ hi_cut) f
        linarith only [hpart]
      rw [hdiff_eq]
      constructor
      · let SL := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ (0 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (lo_cut : ℝ) ∧
          a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
        let SR := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ (hi_cut : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ∧
          a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
        have hsub : Sfull.filter (fun p => ¬ (lo_cut ≤ p ∧ p ≤ hi_cut)) ⊆ SL ∪ SR := by
          intro p hp
          obtain ⟨hpF, hnot⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpI, hpr, _, _, hdvd, hq⟩ := Finset.mem_filter.mp hpF
          have hlr : p ≤ lo_cut ∨ hi_cut ≤ p := by omega
          rcases hlr with hL | hR
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpI, hpr, Nat.cast_nonneg p, by exact_mod_cast hL, hdvd, hq⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpI, hpr, by exact_mod_cast hR, by exact_mod_cast (Finset.mem_Icc.mp hpI).2, hdvd, hq⟩)
        have hf_nn' : ∀ p ∈ SL ∪ SR, 0 ≤ f p := fun p hp => by
          rcases Finset.mem_union.mp hp with h | h <;>
          · obtain ⟨_, hpr, _, _, _, hq⟩ := Finset.mem_filter.mp h
            exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le))
              (Real.log_nonneg (by exact_mod_cast hq.one_le))
        calc ∑ p ∈ Sfull.filter (fun p => ¬ (lo_cut ≤ p ∧ p ≤ hi_cut)), f p
            ≤ ∑ p ∈ SL ∪ SR, f p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hf_nn' p hp)
          _ ≤ (∑ p ∈ SL, f p) + (∑ p ∈ SR, f p) := by
              have hint_nn : 0 ≤ ∑ p ∈ SL ∩ SR, f p :=
                Finset.sum_nonneg fun p hp => hf_nn' p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1)
              have hui := Finset.sum_union_inter (s₁ := SL) (s₂ := SR) (f := f)
              linarith only [hint_nn, hui]
      · exact Finset.sum_nonneg fun p hp => hf_nn p (Finset.mem_filter.mp hp).1
    -- Length difference |((J a).2 - (J a).1) - (if hasInt a then v_fn a - u_fn a else 0)| ≤ 4 * L^(-γ₀) * N
    have hlen_diff : |((J a).2 - (J a).1) - (if hasInt a then ((v_fn a - u_fn a : ℕ) : ℝ) else 0)| ≤
        4 * L ^ (-γ₀) * (N : ℝ) := by
      have hlo_ub : (lo_cut : ℝ) ≤ L ^ (-γ₀) * (N : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hhi_lb : (N : ℝ) - (hi_cut : ℝ) ≤ L ^ (-γ₀) * (N : ℝ) + 1 := by
        have hfl := Nat.lt_floor_add_one ((1 - L ^ (-γ₀)) * (N : ℝ))
        linarith only [hfl, hhi_expand]
      have hclip_len : |((J a).2 - (J a).1) - max 0 (y_in a - x_in a)| ≤ 2 * L ^ (-γ₀) * (N : ℝ) + 2 := by
        have h1 : (x_in a) - (J a).1 ≤ (lo_cut : ℝ) := by
          dsimp [x_in]; rcases le_total (J a).1 (lo_cut : ℝ) with h | h
          · rw [max_eq_right h]; linarith only [hx0]
          · rw [max_eq_left h]; linarith only [Nat.cast_nonneg (α := ℝ) lo_cut]
        have h2 : (J a).2 - (y_in a) ≤ (N : ℝ) - (hi_cut : ℝ) := by
          dsimp [y_in]; rcases le_total (J a).2 (hi_cut : ℝ) with h | h
          · rw [min_eq_left h]; linarith only [hhi_le_N]
          · rw [min_eq_right h]; linarith only [hyN]
        have h3 : max 0 (y_in a - x_in a) ≤ (J a).2 - (J a).1 := by
          apply max_le (by linarith only [hxy])
          dsimp [x_in, y_in]; linarith only [le_max_left (J a).1 (lo_cut : ℝ), min_le_left (J a).2 (hi_cut : ℝ)]
        have h4 : (J a).2 - (J a).1 - max 0 (y_in a - x_in a) ≤ (lo_cut : ℝ) + ((N : ℝ) - (hi_cut : ℝ)) := by
          linarith only [h1, h2, le_max_right (0 : ℝ) (y_in a - x_in a)]
        rw [abs_of_nonneg (by linarith only [h3])]; linarith only [h4, hlo_ub, hhi_lb]
      have hint_len : |max 0 (y_in a - x_in a) - (if hasInt a then ((v_fn a - u_fn a : ℕ) : ℝ) else 0)| ≤ 2 := by
        by_cases hI : hasInt a
        · rw [ite_eq_left hI]; dsimp only [u_fn, v_fn]; rw [ite_eq_left hI, ite_eq_left hI, Nat.cast_sub hI]
          have h1 : x_in a ≤ (Nat.ceil (x_in a) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (x_in a) : ℝ) ≤ x_in a + 1 :=
            (Nat.ceil_lt_add_one (le_trans (Nat.cast_nonneg _) (le_max_right _ _))).le
          have h3 : (Nat.floor (y_in a) : ℝ) ≤ y_in a := Nat.floor_le (by
            by_contra hneg; push Not at hneg
            have hfl0 : Nat.floor (y_in a) = 0 := Nat.floor_eq_zero.mpr (by linarith only [hneg])
            have hce : (1 : ℝ) ≤ (Nat.ceil (x_in a) : ℝ) := by
              have hlo1 : (1 : ℝ) ≤ (lo_cut : ℝ) := by linarith only [hlo_ge, h4_lo]
              exact (hlo1.trans (le_max_right _ _)).trans h1
            have hcf : (Nat.ceil (x_in a) : ℝ) ≤ (Nat.floor (y_in a) : ℝ) := by exact_mod_cast hI
            rw [hfl0, Nat.cast_zero] at hcf; linarith only [hce, hcf])
          have h4 : y_in a - 1 ≤ (Nat.floor (y_in a) : ℝ) := by linarith only [Nat.lt_floor_add_one (y_in a)]
          have hyx : 0 ≤ y_in a - x_in a := by
            have hcf : (Nat.ceil (x_in a) : ℝ) ≤ (Nat.floor (y_in a) : ℝ) := by exact_mod_cast hI
            linarith only [h1, h3, hcf]
          rw [max_eq_right hyx, abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
        · rw [ite_eq_right hI, sub_zero, abs_of_nonneg (le_max_left _ _)]
          apply max_le (by norm_num)
          have hlt : Nat.floor (y_in a) < Nat.ceil (x_in a) := not_le.mp hI
          have hlt_r : (Nat.floor (y_in a) : ℝ) + 1 ≤ (Nat.ceil (x_in a) : ℝ) := by exact_mod_cast hlt
          have h2 : (Nat.ceil (x_in a) : ℝ) ≤ x_in a + 1 :=
            (Nat.ceil_lt_add_one (le_trans (Nat.cast_nonneg _) (le_max_right _ _))).le
          have h4 : y_in a - 1 ≤ (Nat.floor (y_in a) : ℝ) := by linarith only [Nat.lt_floor_add_one (y_in a)]
          linarith only [hlt_r, h2, h4]
      have htri := abs_sub_le ((J a).2 - (J a).1) (max 0 (y_in a - x_in a))
        (if hasInt a then ((v_fn a - u_fn a : ℕ) : ℝ) else 0)
      linarith only [htri, hclip_len, hint_len, h4_lo]
    -- Apply hedge_R to [0, lo_cut] and [hi_cut, N]
    have hL_edge := hedge_R a ha 0 (lo_cut : ℝ) le_rfl (Nat.cast_nonneg _)
      (le_trans (by exact_mod_cast hlo_lt_hi) hhi_le_N)
      (by have hce := (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ (-γ₀) * (N : ℝ))).le; linarith only [hce])
    have hR_edge := hedge_R a ha (hi_cut : ℝ) (N : ℝ) (Nat.cast_nonneg _)
      hhi_le_N le_rfl
      (by have hfl := Nat.lt_floor_add_one ((1 - L ^ (-γ₀)) * (N : ℝ)); linarith only [hfl, hhi_expand])
    have hR_abs : |R_fn a (J a).1 (J a).2 - (if hasInt a then R_int a else 0)| ≤
        2 * C_s * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ)) +
        4 * Real.sqrt (N : ℝ) * L ^ 2 := by
      rw [abs_of_nonneg hR_split.2]; linarith only [hR_split.1, hL_edge, hR_edge]
    have hM_abs : |KcThm16.Sa N a * ((J a).2 - (J a).1) / (a : ℝ) -
        (if hasInt a then KcThm16.Sa N a * ((v_fn a - u_fn a : ℕ) : ℝ) / (a : ℝ) else 0)| ≤
        4 * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ)) := by
      have heq : KcThm16.Sa N a * ((J a).2 - (J a).1) / (a : ℝ) -
          (if hasInt a then KcThm16.Sa N a * ((v_fn a - u_fn a : ℕ) : ℝ) / (a : ℝ) else 0) =
          (KcThm16.Sa N a / (a : ℝ)) *
            (((J a).2 - (J a).1) - (if hasInt a then ((v_fn a - u_fn a : ℕ) : ℝ) else 0)) := by
        split_ifs <;> ring
      rw [heq, abs_mul, abs_of_nonneg (div_nonneg hSa_nn ha_pos.le)]
      have h1 := mul_le_mul_of_nonneg_left hlen_diff (div_nonneg hSa_nn ha_pos.le)
      have h2 : (KcThm16.Sa N a / (a : ℝ)) * (4 * L ^ (-γ₀) * (N : ℝ)) ≤
          4 * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ)) := by
        have : 0 ≤ KcThm16.Sa N a * (L ^ (-γ₀) * (N : ℝ) / (a : ℝ)) := by positivity
        linarith [show (KcThm16.Sa N a / (a : ℝ)) * (4 * L ^ (-γ₀) * (N : ℝ)) =
            4 * (KcThm16.Sa N a * (L ^ (-γ₀) * (N : ℝ) / (a : ℝ))) by ring,
          show 4 * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ)) =
            8 * (KcThm16.Sa N a * (L ^ (-γ₀) * (N : ℝ) / (a : ℝ))) by ring]
      exact h1.trans h2
    have hdecomp : R_fn a (J a).1 (J a).2 - KcThm16.Sa N a * ((J a).2 - (J a).1) / (a : ℝ) =
        (if hasInt a then diff_int a else 0) +
        (R_fn a (J a).1 (J a).2 - (if hasInt a then R_int a else 0)) -
        (KcThm16.Sa N a * ((J a).2 - (J a).1) / (a : ℝ) -
          (if hasInt a then KcThm16.Sa N a * ((v_fn a - u_fn a : ℕ) : ℝ) / (a : ℝ) else 0)) := by
      dsimp only [diff_int]; split_ifs <;> ring
    rw [hdecomp]
    have htri : |(if hasInt a then diff_int a else 0) +
          (R_fn a (J a).1 (J a).2 - (if hasInt a then R_int a else 0)) -
          (KcThm16.Sa N a * ((J a).2 - (J a).1) / (a : ℝ) -
            (if hasInt a then KcThm16.Sa N a * ((v_fn a - u_fn a : ℕ) : ℝ) / (a : ℝ) else 0))| ≤
        |if hasInt a then diff_int a else 0| +
        |R_fn a (J a).1 (J a).2 - (if hasInt a then R_int a else 0)| +
        |KcThm16.Sa N a * ((J a).2 - (J a).1) / (a : ℝ) -
          (if hasInt a then KcThm16.Sa N a * ((v_fn a - u_fn a : ℕ) : ℝ) / (a : ℝ) else 0)| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hif_abs : |if hasInt a then diff_int a else 0| = if hasInt a then |diff_int a| else 0 := by
      split_ifs <;> simp
    rw [hif_abs] at htri
    linarith
  -- Sum hper_a_full over a ∈ Fam
  have hsum_edge1 : ∑ a ∈ Fam, (2 * C_s + 4) * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ)) ≤
      40 * (C_s + 2) * (Real.log 2) ^ k * ((N : ℝ) / L ^ (D + γ)) := by
    have heq : (∑ a ∈ Fam, (2 * C_s + 4) * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ))) =
        (2 * (2 * C_s + 4) * L ^ (-γ₀) * (N : ℝ)) * ∑ a ∈ Fam, KcThm16.Sa N a / (a : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [heq]
    have hL_step : L ^ (-γ₀) * L ≤ 1 / L ^ (D + γ) := by
      rw [one_div, ← Real.rpow_neg hLpos.le]
      nth_rw 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [γ₀]; linarith)
    calc (2 * (2 * C_s + 4) * L ^ (-γ₀) * (N : ℝ)) * ∑ a ∈ Fam, KcThm16.Sa N a / (a : ℝ)
        ≤ (2 * (2 * C_s + 4) * L ^ (-γ₀) * (N : ℝ)) * (10 * (Real.log 2) ^ k * L) :=
          mul_le_mul_of_nonneg_left hsum_Sa_log (by positivity)
      _ = 40 * (C_s + 2) * (Real.log 2) ^ k * (N : ℝ) * (L ^ (-γ₀) * L) := by ring
      _ ≤ 40 * (C_s + 2) * (Real.log 2) ^ k * (N : ℝ) * (1 / L ^ (D + γ)) := by gcongr
      _ = 40 * (C_s + 2) * (Real.log 2) ^ k * ((N : ℝ) / L ^ (D + γ)) := by ring
  have hsum_edge2 : ∑ _a ∈ Fam, (4 * Real.sqrt (N : ℝ) * L ^ 2) ≤ (N : ℝ) / L ^ (D + γ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (Fam.card : ℝ) * (4 * Real.sqrt (N : ℝ) * L ^ 2)
        ≤ Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_Fam (by positivity)
      _ = 4 * Real.exp (3 * L ^ θ₂) * Real.sqrt (N : ℝ) * L ^ 2 := by ring
      _ ≤ (N : ℝ) / L ^ (D + γ) := hshort_tot
  calc ∑ a ∈ Fam, |R_fn a (J a).1 (J a).2 - KcThm16.Sa N a * ((J a).2 - (J a).1) / (a : ℝ)|
      ≤ ∑ a ∈ Fam, ((if hasInt a then |diff_int a| else 0) +
          (2 * C_s + 4) * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ)) +
          4 * Real.sqrt (N : ℝ) * L ^ 2) := Finset.sum_le_sum hper_a_full
    _ = (∑ a ∈ Fam, (if hasInt a then |diff_int a| else 0)) +
        (∑ a ∈ Fam, (2 * C_s + 4) * KcThm16.Sa N a * (2 * L ^ (-γ₀) * (N : ℝ) / (a : ℝ))) +
        (∑ _a ∈ Fam, (4 * Real.sqrt (N : ℝ) * L ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ (N : ℝ) / L ^ (D + γ) +
        40 * (C_s + 2) * (Real.log 2) ^ k * ((N : ℝ) / L ^ (D + γ)) +
        (N : ℝ) / L ^ (D + γ) := add_le_add (add_le_add hsum_int_bd hsum_edge1) hsum_edge2
    _ = C₀ * (N : ℝ) / L ^ (D + γ) := by dsimp [C₀]; ring

end KcThm18
