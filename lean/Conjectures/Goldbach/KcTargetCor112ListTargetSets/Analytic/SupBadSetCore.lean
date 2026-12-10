import Mathlib
import Conjectures.Goldbach.KcTargetCor112ListTargetSets.Analytic.WeightedCor106

/-!
Core proof of the supremum-over-intervals bad-set reciprocal bound (Karalis-Cleveland
Theorem 1.8 / generalized `badSet_reciprocal_small`) under `KcThm16.GRHHyp`, using
`GoldbachCor112.cor106_ii_weighted` and `KcThm16.Sieve.prime_pair_interval_sieve`.
-/

namespace GoldbachCor112

open Finset Filter Topology ArithmeticFunction KcThm16 KcThm16.MinRed KcThm16.TypeI
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

open Classical

set_option maxHeartbeats 2400000 in
/-- General-`(D, β, γ, k)` supremum-over-intervals bad-set reciprocal bound under `KcThm16.GRHHyp`. -/
theorem sup_bad_set_reciprocal_small_of_grh (hGRH : KcThm16.GRHHyp)
    (D β γ : ℝ) (hD : 0 ≤ D) (hβ : 0 ≤ β) (hβγ : β < γ)
    (k : ℕ) (hk : 6 + 4 * (D + γ) < (k : ℝ)) :
    ∃ Bmark : ℝ, max 2 (γ + 2) ≤ Bmark ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ)
      let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ =>
        ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ L ^ ((7 : ℝ) ^ (i : ℕ) * Bmark) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * Bmark))
      let InA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1
      let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
      let R := fun (a : ℕ) (x y : ℝ) =>
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
          a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
          Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
      let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      let failsSup := fun a : ℕ =>
        ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ (N : ℝ) ∧
          L ^ (-(D + (γ - β) / 2)) * Sa a * (N : ℝ) / (a : ℝ) < |R a x y - Sa a * (y - x) / (a : ℝ)|
      ∑ a ∈ ((Finset.Icc 1 N).filter InA).filter failsSup, (1 : ℝ) / (a : ℝ) ≤
        L ^ (-((γ + β) / 2)) := by
  have hγ : 0 < γ := lt_of_le_of_lt hβ hβγ
  have hk_ge7 : 7 ≤ k := by
    have : (6 : ℝ) < (k : ℝ) := by linarith
    have : 6 < k := by exact_mod_cast this
    omega
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Analytic parameter choices matching Section 17.4 Part (iii)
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
  set δ_err : ℝ := D + (γ - β) / 2
  set δ_bad : ℝ := (γ + β) / 2
  set ε_save : ℝ := C + g / 4
  have hθ₂0 : 0 < θ₂ := by dsimp only [θ₂]; linarith
  have hθ₂half : θ₂ < 1 / 2 := by dsimp only [θ₂]; linarith
  have hθζ : θ₂ < ζ := by dsimp only [θ₂, ζ]; linarith
  have hι0 : 0 < ι := by dsimp only [ι]; linarith
  have hθιϱ : θ₂ + ι < ϱ := by dsimp only [θ₂, ι, ϱ]; linarith
  have hϱ1 : ϱ < 1 - θ₂ := by dsimp only [θ₂, ϱ]; linarith
  have hECζ : 0 < E + 4 * C - 2 * ζ := by dsimp only [E, ζ]; linarith
  have hγ₀1 : 1 ≤ γ₀ := by dsimp only [γ₀]; linarith
  have hε_save0 : 0 < ε_save := by dsimp only [ε_save]; linarith
  have hk_cond1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ) := by
    have h1 : 2 * (E + 4 * C - 2 * ζ) = 6 + 4 * (D + γ) + g + 12 * C := by dsimp only [E, ζ]; ring
    have h2 : (k : ℝ) = 6 + 4 * (D + γ) + 4 * g := by dsimp only [g]; ring
    have h3 : ι * (k : ℝ) = (k : ℝ) - s * (k : ℝ) := by dsimp only [ι]; ring
    linarith
  have hk_cond2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ) := by
    have h1 : ϱ < E + 4 * C - 2 * ζ := by dsimp only [ϱ, E, ζ]; linarith
    linarith
  -- Invoke weighted Corollary 10.6(ii) and upper-bound sieve
  obtain ⟨B₀', K_cor, hB₀', hK_cor, N₁, hcor⟩ :=
    cor106_ii_weighted hGRH hθ₂0 hθ₂half hθζ hζ1 hι0 hθιϱ hϱ1 hC0 hE0 hECζ hγ₀1 hk1 hk_cond1 hk_cond2
  obtain ⟨C_s, hC_s, N₃, _, hsieve⟩ := KcThm16.Sieve.prime_pair_interval_sieve
  set Bmark : ℝ := max (max B₀' 2) (γ + 2)
  have hBmark_ge : max 2 (γ + 2) ≤ Bmark :=
    max_le (le_trans (le_max_right B₀' 2) (le_max_left _ _)) (le_max_right _ _)
  have hB_ge_B₀' : B₀' ≤ Bmark := le_trans (le_max_left B₀' 2) (le_max_left _ _)
  have hB2 : 2 ≤ Bmark := hB₀'.trans hB_ge_B₀'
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
  set K_Λ : ℝ := 2 * (k : ℝ) * (7 : ℝ) ^ k * Bmark + 3
  have hKΛ_pos : 0 < K_Λ := by positivity
  set K_tot : ℝ := (6 : ℝ) ^ k * K_cor * K_Λ
  have hKtot_pos : 0 < K_tot := by positivity
  have hev_base : ∀ᶠ N : ℕ in atTop,
      max (max N₁ N₃) 1024 ≤ N ∧ Real.exp 20 ≤ Real.log (N : ℝ) :=
    (eventually_ge_atTop _).and (hL_tend.eventually_ge_atTop (Real.exp 20))
  have hev_lam : ∀ᶠ N : ℕ in atTop,
      (7 : ℝ) ^ (k - 1) * Bmark * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ θ₂ := by
    have h1 := (isLittleO_log_rpow_atTop hθ₂0).bound
      (show (0 : ℝ) < 1 / ((7 : ℝ) ^ (k - 1) * Bmark) by positivity)
    filter_upwards [hL_tend.eventually (h1.and (eventually_ge_atTop (Real.exp 1)))] with N ⟨h1', hLe⟩
    have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hLe
    have hlogL_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos 1) hLe; rw [Real.log_exp] at this; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogL_nn,
      abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at h1'
    have hpos : (0 : ℝ) < (7 : ℝ) ^ (k - 1) * Bmark := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1' hpos.le
    calc (7 : ℝ) ^ (k - 1) * Bmark * Real.log (Real.log (N : ℝ))
        ≤ (7 : ℝ) ^ (k - 1) * Bmark * (1 / ((7 : ℝ) ^ (k - 1) * Bmark) * Real.log (N : ℝ) ^ θ₂) := hmul
      _ = Real.log (N : ℝ) ^ θ₂ := by field_simp [hpos.ne']
  have hev_sieve : ∀ᶠ N : ℕ in atTop,
      Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) ∧
      4 * Real.log (N : ℝ) ^ γ₀ * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := ((tendsto_rpow_atTop (sub_pos.mpr (by linarith : θ₂ < 1))).comp hL_tend).eventually
      (eventually_ge_atTop (12 : ℝ))
    have h2 := (isLittleO_log_rpow_rpow_atTop γ₀ (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [eventually_ge_atTop 4, h1, tendsto_natCast_atTop_atTop.eventually h2] with N hN h1' h2'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h1'' : 3 * Real.log (N : ℝ) ^ θ₂ ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hLpos.le θ₂)
      dsimp only [Function.comp] at hmul
      rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
      linarith
    have hexp : Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h2'
    have hN12 : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hNpos]; norm_num
    refine ⟨hexp, ?_⟩
    calc 4 * Real.log (N : ℝ) ^ γ₀ * Real.exp (3 * Real.log (N : ℝ) ^ θ₂)
        ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul (by linarith) hexp (by positivity) (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) / 2) := hN12
  have hev_clip : ∀ᶠ N : ℕ in atTop,
      (3 * C_s + 3) * Real.log (N : ℝ) ^ (-γ₀) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) ^ (-δ_err) := by
    have hgap : 0 < γ₀ - δ_err := by dsimp only [γ₀, δ_err]; linarith
    have ht := ((tendsto_rpow_atTop hgap).comp hL_tend).eventually
      (eventually_ge_atTop (2 * (3 * C_s + 3)))
    filter_upwards [eventually_ge_atTop 4, ht] with N hN h1
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    dsimp only [Function.comp] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le (-γ₀))
    rw [← Real.rpow_add hLpos, show (γ₀ - δ_err) + -γ₀ = -δ_err by ring] at hmul
    linarith
  have hev_cor : ∀ᶠ N : ℕ in atTop,
      K_tot * (Real.log (Real.log (N : ℝ))) ^ 3 * Real.log (N : ℝ) ^ (-ε_save) ≤ (1 / 4 : ℝ) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hε_save0).bound
      (show (0 : ℝ) < 1 / (4 * K_tot) by positivity)
    filter_upwards [hL_tend.eventually (h1.and (eventually_ge_atTop (Real.exp 1)))] with N ⟨h1', hLe⟩
    have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hLe
    have hlogL_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos 1) hLe; rw [Real.log_exp] at this; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogL_nn _),
      abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at h1'
    have hL3 : (Real.log (Real.log (N : ℝ))) ^ 3 = (Real.log (Real.log (N : ℝ))) ^ (3 : ℝ) :=
      (Real.rpow_natCast _ 3).symm
    rw [hL3, Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    have hmul := mul_le_mul_of_nonneg_left h1' hKtot_pos.le
    calc K_tot * Real.log (Real.log (N : ℝ)) ^ (3 : ℝ)
        ≤ K_tot * (1 / (4 * K_tot) * Real.log (N : ℝ) ^ ε_save) := hmul
      _ = (1 / 4 : ℝ) * Real.log (N : ℝ) ^ ε_save := by field_simp [hKtot_pos.ne']
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hev_base.and (hev_lam.and (hev_sieve.and (hev_clip.and hev_cor))))
  refine ⟨Bmark, hBmark_ge, N₀, ?_⟩
  intro N hN hEven
  obtain ⟨⟨hNmax, hL20⟩, hlam_hi, ⟨ha_N14, hbdry_N12⟩, hclip_small, hcor_small⟩ := hN₀ N hN
  dsimp only
  set L := Real.log (N : ℝ)
  set P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ =>
    ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ L ^ ((7 : ℝ) ^ (i : ℕ) * Bmark) < (ℓ : ℝ) ∧
    (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * Bmark))
  set inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1
  set S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
  set R := fun (a : ℕ) (x y : ℝ) =>
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
      a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  set Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
  set failsSup := fun a : ℕ =>
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ (N : ℝ) ∧
      L ^ (-δ_err) * Sa a * (N : ℝ) / (a : ℝ) < |R a x y - Sa a * (y - x) / (a : ℝ)|
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hNmax)
  have hN3 : N₃ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hNmax)
  have hN1024 : 1024 ≤ N := le_trans (le_max_right _ _) hNmax
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hL20
  have hL_ge4 : 4 ≤ L := by linarith [exp_twenty_ge]
  have hL_ge1 : 1 ≤ L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 20) hL20
    rw [Real.log_exp] at this; linarith
  -- Match KcThm16.markSet / KcThm16.InA with P / inA via lam(j) = 7^(j - 1) * Bmark * log L
  let lam : ℕ → ℝ := fun j => (7 : ℝ) ^ (j - 1) * Bmark * Real.log L
  have hmark_eq : ∀ i : Fin k, KcThm16.markSet N k lam i = P i := by
    intro i
    have h1 : Real.exp (lam ((i : ℕ) + 1)) = L ^ ((7 : ℝ) ^ (i : ℕ) * Bmark) := by
      dsimp only [lam]
      rw [Nat.add_sub_cancel, Real.rpow_def_of_pos hLpos]
      congr 1; ring
    have h2 : Real.exp (2 * lam ((i : ℕ) + 1)) = L ^ (2 * (7 : ℝ) ^ (i : ℕ) * Bmark) := by
      dsimp only [lam]
      rw [Nat.add_sub_cancel, Real.rpow_def_of_pos hLpos]
      congr 1; ring
    ext ℓ
    simp only [KcThm16.markSet, P, Finset.mem_filter, h1, h2]
  have hinA_eq : KcThm16.InA N k lam = inA := by
    funext a; simp only [KcThm16.InA, inA, hmark_eq]
  have hFam_eq : (Finset.Icc 1 N).filter (KcThm16.InA N k lam) = (Finset.Icc 1 N).filter inA := by
    ext a; simp only [Finset.mem_filter, hinA_eq]
  have hFam : KcThm16.Family N k lam B₀' θ₂ := by
    refine ⟨?_, hlam_hi, ?_⟩
    · dsimp only [lam]; simp only [Nat.sub_self, pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_right hB_ge_B₀' (by linarith)
    · intro i hi1 hik
      dsimp only [lam]
      have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [hsub, pow_succ']; linarith
  obtain ⟨ha_props, _, _, hV_lo, hV_hi⟩ :=
    family_basic_bounds hk1 hB₀' hθ₂0 hθ₂half (by omega) hL20 hFam
  have hV_pos : 0 < KcThm16.Vmass N k lam := lt_of_lt_of_le (by positivity) hV_lo
  have hS_ge_half : (1 / 2 : ℝ) ≤ S := KcThm16.Sval_ge_half N
  have hS_pos : 0 < S := lt_of_lt_of_le (by norm_num) hS_ge_half
  have hSa_eq : ∀ a, Sa a = KcThm16.Sa N a := fun _ => rfl
  have hSa_ge_half : ∀ a ∈ (Finset.Icc 1 N).filter inA, (1 / 2 : ℝ) ≤ Sa a := by
    intro a ha
    have ha_Fam : a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam) := by rwa [hFam_eq]
    have ha_cop := (ha_props a ha_Fam).2.2.1
    have hprod_ge1 : (1 : ℝ) ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      refine Finset.one_le_prod₀ fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := by
        intro h2; subst h2
        have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (even_iff_two_dvd.mp hEven)
        rw [ha_cop.gcd_eq_one] at this; omega
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
      exact (one_le_div (by linarith)).mpr (by linarith)
    calc (1 / 2 : ℝ) ≤ S := hS_ge_half
      _ = S * 1 := (mul_one S).symm
      _ ≤ S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
          mul_le_mul_of_nonneg_left hprod_ge1 hS_pos.le
  -- Boundary strip parameter η = L^(-γ₀)
  set η : ℝ := L ^ (-γ₀)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hLpos _
  have hη_le_14 : η ≤ 1 / 4 := by
    dsimp only [η]
    rw [Real.rpow_neg hLpos.le, one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (4 : ℝ) ≤ L := hL_ge4
      _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ γ₀ := Real.rpow_le_rpow_of_exponent_le hL_ge1 hγ₀1
  have hN12_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hNpos.le]; exact_mod_cast (by omega : 16 ≤ N)
  have hηN_ge4 : 4 ≤ η * (N : ℝ) := by
    have h1 : 4 * L ^ γ₀ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (3 * L ^ θ₂) :=
        Real.one_le_exp (by positivity)
      calc 4 * L ^ γ₀ = 4 * L ^ γ₀ * 1 := by ring
        _ ≤ 4 * L ^ γ₀ * Real.exp (3 * L ^ θ₂) :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := hbdry_N12
    have hLg_pos : 0 < L ^ γ₀ := Real.rpow_pos_of_pos hLpos _
    dsimp only [η]
    rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, le_div_iff₀ hLg_pos]
    have hN12_leN : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    linarith
  -- Helper: per-a boundary clipping bound for ANY 0 ≤ x ≤ y ≤ N
  set R_int := fun (a u₁ u₂ : ℕ) =>
    ∑ p ∈ (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  have hclip_per_a : ∀ a ∈ (Finset.Icc 1 N).filter inA, ∀ x y : ℝ,
      0 ≤ x → x ≤ y → y ≤ (N : ℝ) →
      let u₁ := Nat.ceil (max x (η * (N : ℝ)))
      let u₂ := Nat.floor (min y ((1 - η) * (N : ℝ)))
      |(R a x y - Sa a * (y - x) / (a : ℝ)) -
        (R_int a u₁ u₂ - Sa a * ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ))| ≤
        (3 * C_s + 3) * Sa a * (η * (N : ℝ) / (a : ℝ)) := by
    intro a ha x y hx0 hxy hyN
    dsimp only
    set x' : ℝ := max x (η * (N : ℝ))
    set y' : ℝ := min y ((1 - η) * (N : ℝ))
    set u₁ : ℕ := Nat.ceil x'
    set u₂ : ℕ := Nat.floor y'
    have ha_Fam : a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam) := by rwa [hFam_eq]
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
    have hSa_nn : 0 ≤ Sa a := by linarith [hSa_ge_half a ha]
    have hy'_nn : 0 ≤ y' := le_min (hx0.trans hxy) (by nlinarith)
    -- Step A: |R a x y - R_int a u₁ u₂| ≤ 3 * C_s * Sa a * (η * N / a)
    have hR_diff : |R a x y - R_int a u₁ u₂| ≤ 3 * C_s * Sa a * (η * (N : ℝ) / (a : ℝ)) := by
      set S_full := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
        a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
      set S_int := (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime)
      have hsub_int : S_int ⊆ S_full := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_Icc] at hp
        have hpx : x ≤ (p : ℝ) :=
          (le_max_left x (η * (N : ℝ))).trans ((Nat.le_ceil x').trans (by exact_mod_cast hp.1.1))
        have hpy : (p : ℝ) ≤ y :=
          ((by exact_mod_cast hp.1.2 : (p : ℝ) ≤ (u₂ : ℝ)).trans (Nat.floor_le hy'_nn)).trans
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
        have h2nn : 0 ≤ Real.log (((N - p) / a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast h.2.2.2.2.one_le)
        rw [sq]; exact mul_le_mul h1 h2 h2nn hLpos.le
      have hsub_eq : R a x y - R_int a u₁ u₂ =
          ∑ p ∈ S_full \ S_int, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) :=
        (Finset.sum_sdiff_eq_sub hsub_int).symm
      rw [hsub_eq, abs_of_nonneg (Finset.sum_nonneg fun p hp => hterm_nn p (Finset.sdiff_subset hp))]
      set M_η : ℕ := ⌊η * (N : ℝ)⌋₊
      set u_b : ℕ := (N - M_η) / a
      set v_b : ℕ := N / a
      set u_t : ℕ := 0
      set v_t : ℕ := M_η / a
      have hMη_le : (M_η : ℝ) ≤ η * (N : ℝ) := Nat.floor_le (by positivity)
      have hMη_gt : η * (N : ℝ) - 1 < (M_η : ℝ) := by linarith [Nat.lt_floor_add_one (η * (N : ℝ))]
      have hMη_leN : M_η ≤ N := by
        have : (M_η : ℝ) ≤ (N : ℝ) := hMη_le.trans (by nlinarith)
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
        · have hp_lt_ηN : (p : ℝ) < η * (N : ℝ) := by
            by_contra hge; push Not at hge
            have hmax : x' ≤ (p : ℝ) := max_le hpx hge
            have : u₁ ≤ p := Nat.ceil_le.mpr hmax
            omega
          have hp_le_M : p ≤ M_η := Nat.le_floor hp_lt_ηN.le
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hq_pred⟩)
          · exact Nat.div_le_div_right (by omega)
          · exact Nat.div_le_div_right (Nat.sub_le N p)
        · have hp_gt : (1 - η) * (N : ℝ) < (p : ℝ) := by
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
      have h1_a : (1 : ℝ) / (a : ℝ) ≤ 1 := by rw [div_le_one ha_pos]; exact_mod_cast ha1
      have hM_over_a_lo : η * (N : ℝ) / (a : ℝ) - 1 ≤ (M_η : ℝ) / (a : ℝ) := by
        have h1 : (η * (N : ℝ) - 1) / (a : ℝ) ≤ (M_η : ℝ) / (a : ℝ) :=
          div_le_div_of_nonneg_right hMη_gt.le ha_pos.le
        rw [sub_div] at h1; linarith
      have hM_over_a_hi : (M_η : ℝ) / (a : ℝ) ≤ η * (N : ℝ) / (a : ℝ) :=
        div_le_div_of_nonneg_right hMη_le ha_pos.le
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
          have h2 : ((N - M_η : ℕ) : ℝ) / (a : ℝ) < (u_b : ℝ) + 1 :=
            (div_lt_iff₀ ha_pos).mpr (by linarith only [h1])
          linarith only [h2]
        have hdiff_eq : (N : ℝ) / (a : ℝ) - ((N - M_η : ℕ) : ℝ) / (a : ℝ) = (M_η : ℝ) / (a : ℝ) := by
          rw [← sub_div, Nat.cast_sub hMη_leN]; ring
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
        constructor <;> linarith
      have hQb := hsieve N hN3 hEven a ha1 ha_odd ha_sq ha_cop ha_N14' u_b v_b
        (Nat.div_le_div_right (Nat.sub_le N M_η)) le_rfl hvb_sub_ub.1
      have hQt := hsieve N hN3 hEven a ha1 ha_odd ha_sq ha_cop ha_N14' u_t v_t
        (Nat.zero_le _) (Nat.div_le_div_right hMη_leN) hvt_sub_ut.1
      have hQ_sum : ((Q_b.card : ℝ) + (Q_t.card : ℝ)) * L ^ 2 ≤
          3 * C_s * Sa a * (η * (N : ℝ) / (a : ℝ)) := by
        rw [hSa_eq a]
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
        _ ≤ 3 * C_s * Sa a * (η * (N : ℝ) / (a : ℝ)) := hQ_sum
    -- Step B: |((u₂ - u₁ : ℕ) : ℝ) - (y - x)| ≤ 3 * η * N (works whether u₁ ≤ u₂ or u₂ < u₁)
    have hlen_diff : |((u₂ - u₁ : ℕ) : ℝ) - (y - x)| ≤ 3 * (η * (N : ℝ)) := by
      have hx'_diff : x' - x ≤ η * (N : ℝ) := by
        rw [sub_le_iff_le_add]
        exact max_le (by linarith) (by linarith)
      have hy'_diff : y - y' ≤ η * (N : ℝ) := by
        rw [sub_le_iff_le_add]
        have h1 : y - η * (N : ℝ) ≤ y' := le_min (by linarith) (by linarith)
        linarith only [h1]
      have hx_le : x ≤ x' := le_max_left _ _
      have hy_le : y' ≤ y := min_le_left _ _
      have hu1_lo : x' ≤ (u₁ : ℝ) := Nat.le_ceil x'
      have hu1_hi : (u₁ : ℝ) < x' + 1 := Nat.ceil_lt_add_one (le_trans hx0 hx_le)
      have hu2_hi : (u₂ : ℝ) ≤ y' := Nat.floor_le hy'_nn
      have hu2_lo : y' - 1 < (u₂ : ℝ) := by linarith [Nat.lt_floor_add_one y']
      by_cases hu12 : u₁ ≤ u₂
      · rw [Nat.cast_sub hu12, abs_le]
        constructor <;> linarith
      · have hzero : u₂ - u₁ = 0 := Nat.sub_eq_zero_of_le (by omega)
        have hu_lt : (u₂ : ℝ) < (u₁ : ℝ) := by exact_mod_cast (by omega : u₂ < u₁)
        rw [hzero, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
        linarith
    -- Combine Step A and Step B
    have hrew : (R a x y - Sa a * (y - x) / (a : ℝ)) -
          (R_int a u₁ u₂ - Sa a * ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ)) =
        (R a x y - R_int a u₁ u₂) + (Sa a / (a : ℝ)) * (((u₂ - u₁ : ℕ) : ℝ) - (y - x)) := by ring
    rw [hrew]
    have hB : |(Sa a / (a : ℝ)) * (((u₂ - u₁ : ℕ) : ℝ) - (y - x))| ≤
        3 * Sa a * (η * (N : ℝ) / (a : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hSa_nn ha_pos.le)]
      calc (Sa a / (a : ℝ)) * |((u₂ - u₁ : ℕ) : ℝ) - (y - x)|
          ≤ (Sa a / (a : ℝ)) * (3 * (η * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hlen_diff (div_nonneg hSa_nn ha_pos.le)
        _ = 3 * Sa a * (η * (N : ℝ) / (a : ℝ)) := by ring
    calc _ ≤ |R a x y - R_int a u₁ u₂| +
              |(Sa a / (a : ℝ)) * (((u₂ - u₁ : ℕ) : ℝ) - (y - x))| := abs_add_le _ _
      _ ≤ 3 * C_s * Sa a * (η * (N : ℝ) / (a : ℝ)) + 3 * Sa a * (η * (N : ℝ) / (a : ℝ)) := by
          exact add_le_add hR_diff hB
      _ = (3 * C_s + 3) * Sa a * (η * (N : ℝ) / (a : ℝ)) := by ring
  -- Construct multiplier-dependent interior intervals [u₁_fn a, u₂_fn a] and signs σ a
  set Bad := ((Finset.Icc 1 N).filter inA).filter failsSup
  have hbad_data : ∀ a ∈ Bad,
      ∃ u₁ u₂ : ℕ, η * (N : ℝ) ≤ (u₁ : ℝ) ∧ u₁ ≤ u₂ ∧ (u₂ : ℝ) ≤ (1 - η) * (N : ℝ) ∧
        (1 / 2 : ℝ) * L ^ (-δ_err) * Sa a * (N : ℝ) / (a : ℝ) ≤
          |R_int a u₁ u₂ - Sa a * ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ)| := by
    intro a ha
    have haA : a ∈ (Finset.Icc 1 N).filter inA := (Finset.mem_filter.mp ha).1
    obtain ⟨x, y, hx0, hxy, hyN, hfail⟩ := (Finset.mem_filter.mp ha).2
    set u₁ := Nat.ceil (max x (η * (N : ℝ)))
    set u₂ := Nat.floor (min y ((1 - η) * (N : ℝ)))
    have ha_Fam : a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam) := by rwa [hFam_eq]
    have ha1 := (ha_props a ha_Fam).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hSa_nn : 0 ≤ Sa a := by linarith [hSa_ge_half a haA]
    have hclip := hclip_per_a a haA x y hx0 hxy hyN
    have hclip_half : (3 * C_s + 3) * Sa a * (η * (N : ℝ) / (a : ℝ)) ≤
        (1 / 2 : ℝ) * L ^ (-δ_err) * Sa a * (N : ℝ) / (a : ℝ) := by
      have hfac : (3 * C_s + 3) * Sa a * (η * (N : ℝ) / (a : ℝ)) =
          ((3 * C_s + 3) * L ^ (-γ₀)) * (Sa a * (N : ℝ) / (a : ℝ)) := by dsimp only [η]; ring
      have hfac2 : (1 / 2 : ℝ) * L ^ (-δ_err) * Sa a * (N : ℝ) / (a : ℝ) =
          ((1 / 2 : ℝ) * L ^ (-δ_err)) * (Sa a * (N : ℝ) / (a : ℝ)) := by ring
      rw [hfac, hfac2]
      exact mul_le_mul_of_nonneg_right hclip_small (by positivity)
    have hint_big : (1 / 2 : ℝ) * L ^ (-δ_err) * Sa a * (N : ℝ) / (a : ℝ) <
        |R_int a u₁ u₂ - Sa a * ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ)| := by
      have htri := abs_sub_abs_le_abs_sub
        (R a x y - Sa a * (y - x) / (a : ℝ))
        (R_int a u₁ u₂ - Sa a * ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ))
      have hclip' : |R a x y - Sa a * (y - x) / (a : ℝ) -
          (R_int a u₁ u₂ - Sa a * ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ))| ≤
          (3 * C_s + 3) * Sa a * (η * (N : ℝ) / (a : ℝ)) := hclip
      have hhalf : (1 / 2 : ℝ) * (L ^ (-δ_err) * Sa a * (N : ℝ) / (a : ℝ)) =
          (1 / 2 : ℝ) * L ^ (-δ_err) * Sa a * (N : ℝ) / (a : ℝ) := by ring
      linarith only [hfail, htri, hclip', hclip_half, hhalf]
    have hu12 : u₁ ≤ u₂ := by
      by_contra hlt
      push Not at hlt
      have hIcc_empty : Finset.Icc u₁ u₂ = ∅ := Finset.Icc_eq_empty_of_lt hlt
      have hR0 : R_int a u₁ u₂ = 0 := by dsimp only [R_int]; rw [hIcc_empty]; simp
      have hsub0 : u₂ - u₁ = 0 := Nat.sub_eq_zero_of_le hlt.le
      rw [hR0, hsub0, Nat.cast_zero, mul_zero, zero_div, sub_zero, abs_zero] at hint_big
      have hnn : 0 ≤ (1 / 2 : ℝ) * L ^ (-δ_err) * Sa a * (N : ℝ) / (a : ℝ) := by positivity
      linarith
    have hu1_lo : η * (N : ℝ) ≤ (u₁ : ℝ) := (le_max_right x (η * (N : ℝ))).trans (Nat.le_ceil _)
    have hy'_nn : 0 ≤ min y ((1 - η) * (N : ℝ)) := le_min (hx0.trans hxy) (by nlinarith)
    have hu2_hi : (u₂ : ℝ) ≤ (1 - η) * (N : ℝ) := (Nat.floor_le hy'_nn).trans (min_le_right _ _)
    exact ⟨u₁, u₂, hu1_lo, hu12, hu2_hi, hint_big.le⟩
  set u_def : ℕ := Nat.ceil (η * (N : ℝ))
  have hu_def_lo : η * (N : ℝ) ≤ (u_def : ℝ) := Nat.le_ceil _
  have hu_def_hi : (u_def : ℝ) ≤ (1 - η) * (N : ℝ) := by
    have hlt : (u_def : ℝ) < η * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    nlinarith
  let u₁_fn : ℕ → ℕ := fun a => if ha : a ∈ Bad then (hbad_data a ha).choose else u_def
  let u₂_fn : ℕ → ℕ := fun a => if ha : a ∈ Bad then (hbad_data a ha).choose_spec.choose else u_def
  have hu_all : ∀ a, L ^ (-γ₀) * (N : ℝ) ≤ (u₁_fn a : ℝ) ∧ u₁_fn a ≤ u₂_fn a ∧
      (u₂_fn a : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ) := by
    intro a
    by_cases ha : a ∈ Bad
    · dsimp only [u₁_fn, u₂_fn]
      rw [dite_eq_left ha, dite_eq_left ha]
      have hspec := (hbad_data a ha).choose_spec.choose_spec
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
    · dsimp only [u₁_fn, u₂_fn]
      rw [dite_eq_right ha, dite_eq_right ha]
      exact ⟨hu_def_lo, le_rfl, hu_def_hi⟩
  let σ : ℕ → ℝ := fun a =>
    if a ∈ Bad then
      if 0 ≤ R_int a (u₁_fn a) (u₂_fn a) - (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)
      then 1 else -1
    else 0
  have hσ_le : ∀ a, |σ a| ≤ 1 := fun a => by
    dsimp only [σ]; split_ifs <;> norm_num
  -- Apply cor106_ii_weighted and multiply by Vmass ≤ 6^k
  have hcor_w := hcor N hN1 hEven lam hFam u₁_fn u₂_fn hu_all σ hσ_le
  dsimp only at hcor_w
  have hΛ_le : (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 ≤ K_Λ * Real.log L := by
    have hsum_lam : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ (k : ℝ) * (7 : ℝ) ^ k * Bmark * Real.log L := by
      calc ∑ i : Fin k, lam ((i : ℕ) + 1)
          ≤ ∑ _i : Fin k, ((7 : ℝ) ^ k * Bmark * Real.log L) := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp only [lam]
            rw [Nat.add_sub_cancel]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7) (le_of_lt i.isLt))
                (by linarith only [hB2])) (by linarith only [hlogL_ge1])
        _ = (k : ℝ) * (7 : ℝ) ^ k * Bmark * Real.log L := by simp; ring
    have hdiv : (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 ≤
        2 * (k : ℝ) * (7 : ℝ) ^ k * Bmark * Real.log L := by
      rw [div_le_iff₀ hlog2_pos]
      have hnn : 0 ≤ (k : ℝ) * (7 : ℝ) ^ k * Bmark * Real.log L := by positivity
      nlinarith only [hsum_lam, hlog2_gt_half, hnn]
    dsimp only [K_Λ]; nlinarith only [hdiv, hlogL_ge1]
  have hpow_split : L ^ (5 / 2 - C - E / 2) = L ^ (-δ_err) * L ^ (-δ_bad) * L ^ (-ε_save) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    congr 1; dsimp only [E, δ_err, δ_bad, ε_save]; ring
  have hupper : |∑ a ∈ (Finset.Icc 1 N).filter inA,
        σ a * (R_int a (u₁_fn a) (u₂_fn a) - (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ))| ≤
      (1 / 4 : ℝ) * L ^ (-δ_err) * (N : ℝ) * L ^ (-δ_bad) := by
    have hmulV := mul_le_mul_of_nonneg_left hcor_w hV_pos.le
    have hmulV_lhs : KcThm16.Vmass N k lam * |(KcThm16.Vmass N k lam)⁻¹ *
          ∑ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), σ a * R_int a (u₁_fn a) (u₂_fn a) -
        (KcThm16.Vmass N k lam)⁻¹ *
          ∑ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
            σ a * (KcThm16.Sa N a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)| =
        |∑ a ∈ (Finset.Icc 1 N).filter inA,
          σ a * (R_int a (u₁_fn a) (u₂_fn a) - (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ))| := by
      have hrew : ∑ a ∈ (Finset.Icc 1 N).filter inA,
            σ a * (R_int a (u₁_fn a) (u₂_fn a) - (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)) =
          KcThm16.Vmass N k lam * ((KcThm16.Vmass N k lam)⁻¹ *
            ∑ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), σ a * R_int a (u₁_fn a) (u₂_fn a) -
          (KcThm16.Vmass N k lam)⁻¹ *
            ∑ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
              σ a * (KcThm16.Sa N a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)) := by
        rw [hFam_eq, ← mul_sub, ← Finset.sum_sub_distrib, mul_inv_cancel_left₀ hV_pos.ne']
        refine Finset.sum_congr rfl fun a _ => by rw [hSa_eq a]; ring
      rw [hrew, abs_mul, abs_of_pos hV_pos]
    rw [hmulV_lhs] at hmulV
    refine hmulV.trans ?_
    calc KcThm16.Vmass N k lam * (K_cor * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
            (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2)
        ≤ (6 : ℝ) ^ k * (K_cor * (K_Λ * Real.log L) * (N : ℝ) *
            L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2) := by gcongr
      _ = (K_tot * (Real.log L) ^ 3 * L ^ (-ε_save)) * (L ^ (-δ_err) * (N : ℝ) * L ^ (-δ_bad)) := by
            rw [hpow_split]; dsimp only [K_tot]; ring
      _ ≤ (1 / 4 : ℝ) * (L ^ (-δ_err) * (N : ℝ) * L ^ (-δ_bad)) :=
            mul_le_mul_of_nonneg_right hcor_small (by positivity)
      _ = (1 / 4 : ℝ) * L ^ (-δ_err) * (N : ℝ) * L ^ (-δ_bad) := by ring
  -- Lower bound the same sum over Bad
  have hlower : ((1 / 4 : ℝ) * L ^ (-δ_err) * (N : ℝ)) * ∑ a ∈ Bad, (1 : ℝ) / (a : ℝ) ≤
      ∑ a ∈ (Finset.Icc 1 N).filter inA,
        σ a * (R_int a (u₁_fn a) (u₂_fn a) - (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)) := by
    have hEqBad : ∑ a ∈ (Finset.Icc 1 N).filter inA,
          σ a * (R_int a (u₁_fn a) (u₂_fn a) - (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)) =
        ∑ a ∈ Bad, |R_int a (u₁_fn a) (u₂_fn a) - (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)| := by
      symm
      calc ∑ a ∈ Bad, |R_int a (u₁_fn a) (u₂_fn a) - (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)|
          = ∑ a ∈ Bad, σ a * (R_int a (u₁_fn a) (u₂_fn a) -
              (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            dsimp only [σ]; rw [ite_eq_left ha]
            split_ifs with hnn
            · rw [one_mul, abs_of_nonneg hnn]
            · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnn)]
        _ = ∑ a ∈ (Finset.Icc 1 N).filter inA,
              σ a * (R_int a (u₁_fn a) (u₂_fn a) - (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ hnot => ?_
            dsimp only [σ]; rw [ite_eq_right hnot, zero_mul]
    rw [hEqBad, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have haA : a ∈ (Finset.Icc 1 N).filter inA := (Finset.mem_filter.mp ha).1
    have hSa12 : (1 / 2 : ℝ) ≤ Sa a := hSa_ge_half a haA
    have ha_Fam : a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam) := by rwa [hFam_eq]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (ha_props a ha_Fam).1
    have hspec := (hbad_data a ha).choose_spec.choose_spec.2.2.2
    have hspec' : (1 / 2 : ℝ) * L ^ (-δ_err) * Sa a * (N : ℝ) / (a : ℝ) ≤
        |R_int a (u₁_fn a) (u₂_fn a) - (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)| := by
      dsimp only [u₁_fn, u₂_fn]
      rw [dite_eq_left ha, dite_eq_left ha]
      have heq : Sa a * ((Classical.choose (Classical.choose_spec (hbad_data a ha)) -
            Classical.choose (hbad_data a ha) : ℕ) : ℝ) / (a : ℝ) =
          (Sa a / (a : ℝ)) * ((Classical.choose (Classical.choose_spec (hbad_data a ha)) -
            Classical.choose (hbad_data a ha) : ℕ) : ℝ) := by ring
      rwa [heq] at hspec
    calc (1 / 4 : ℝ) * L ^ (-δ_err) * (N : ℝ) * (1 / (a : ℝ))
        = (1 / 2 : ℝ) * L ^ (-δ_err) * (1 / 2 : ℝ) * (N : ℝ) / (a : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) * L ^ (-δ_err) * Sa a * (N : ℝ) / (a : ℝ) := by gcongr
      _ ≤ |R_int a (u₁_fn a) (u₂_fn a) - (Sa a / (a : ℝ)) * ((u₂_fn a - u₁_fn a : ℕ) : ℝ)| := hspec'
  have hcomb : ((1 / 4 : ℝ) * L ^ (-δ_err) * (N : ℝ)) * ∑ a ∈ Bad, (1 : ℝ) / (a : ℝ) ≤
      ((1 / 4 : ℝ) * L ^ (-δ_err) * (N : ℝ)) * L ^ (-δ_bad) :=
    hlower.trans ((le_abs_self _).trans hupper)
  exact le_of_mul_le_mul_left hcomb (by positivity)

end

end GoldbachCor112
