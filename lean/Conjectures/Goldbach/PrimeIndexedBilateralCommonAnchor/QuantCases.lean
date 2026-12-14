import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionPipe
import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionSplit

/-!
Numerical hypotheses for an individual application of the one-step reduction.
The constants follow the community module OneStepReductionCore.
Here L is an independent majorant of log N.
-/

namespace BilateralAnchor
open MrtTt2018 Finset

def scaleReady (W M X₀ H d : ℕ) (c_e C_e ρ_min κ_min ε L : ℝ) : Prop :=
  let M₀ : ℝ := (3 / κ_min) ^ d
  let ε_tgt : ℝ := 3 * ε
  let c_II : ℝ := min (ε / (32 * (W : ℝ) * Real.exp 8)) (ε / (32 * 512))
  let c_δ : ℝ := min 1 (c_II / (144 * (W : ℝ)))
  let c_δmin : ℝ := (c_δ / 8) ^ 16 / (729 * (8 * M₀) ^ 16 * 64)
  let C_Mb : ℝ := max (2 : ℝ) (X₀ : ℝ) * (256 * (10000000000000000 : ℝ) / (c_δmin ^ 12 * c_δ))
  let C₀ : ℝ :=
      max (max (max (10000000000 : ℝ) ρ_min⁻¹) (max (((d + 1 : ℕ) : ℝ) * latConst (d + 1)) M₀))
        (max (max ((3 + 8 * Real.exp 8) / ε_tgt) (max c_δmin⁻¹ c_δ⁻¹))
          (max (max (max 1 (576 * (M : ℝ) * (W : ℝ) / c_II)) ((16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * 16))
            (max (50000 * max M₀ (M : ℝ) / c_II) ((4 : ℝ) ^ (d + 1)))))
  let C_p1 : ℝ :=
      ((((C₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d) * max (2 * (W : ℝ) * C_e) (Real.log (W : ℝ) + 8 * Real.exp 8 + 1)
  let C_p2 : ℝ :=
      8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (2 * ((C₀ ^ 4) ^ 10)) ^ (d + 1)
  let C_tail : ℝ := max (128 * (W : ℝ) * Real.exp 8 / ε + 1) (64 / ε + 1)
  let L_min : ℝ :=
      max (max 16 (Real.log ((2 * W : ℕ) : ℝ) + Real.log ((8 * M : ℕ) : ℝ) + 2))
        (max (max (8 * (W : ℝ) * C_Mb + 16 * (W : ℝ) + 1) (1 + Real.sqrt (300000 * (W : ℝ) / ε)))
          (max (128 * (W : ℝ) ^ 2 * 36 / c_II + 1) 1))
  let K_p1 : ℕ := 1600000 * pipeExpC d + 3
  let K_p2 : ℕ := 80000 * (d + 1)
  L_min ≤ L ∧ 16 / ε_tgt ≤ Real.sqrt (H : ℝ) ∧
  (C_p1 * L ^ K_p1 * Real.exp (-c_e * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) ≤ min (ε_tgt / 16) 1 ∧
    C_p1 * L ^ K_p1 ≤ Real.sqrt (H : ℝ)) ∧
  C_p2 * L ^ K_p2 ≤ Real.sqrt (H : ℝ) ∧ C_tail * L ^ 6006 ≤ Real.sqrt (H : ℝ)

end BilateralAnchor

/-!
# One-Step Reduction Case 1: Rough Model Large

Adapted from the Goldbach-Proofs community module
`Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionCase1`.
This version takes the rough and sieve cutoffs at `N`, assumes the sieve
level is at most `√H`, and uses an upper bound `L` for `log N`.

Handles the case where the Bohr-localized locally quadratic correlation with `lambdaQ (roughQ N)`
is at least `ε / 4`, using the Fundamental Lemma of the sieve (`lambdaQW_fl_approx`) to split into
Small-`d` Type I (`d ≤ min D D_cut`) and Large-`d` Type II (`D_cut < d ≤ D`, `k > D_cut`).
-/

namespace BilateralAnchor

open MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

set_option maxHeartbeats 600000 in
/-- Case 1 of the One-Step Reduction: if the Bohr-localized locally quadratic correlation with
`lambdaQ (roughQ N)` exceeds `ε / 4`, then either the Small-`d` Type I trigger or the dyadic
Type II trigger fires. -/
theorem lambdaQ_case_to_corr_le {W H P N b w D_cut : ℕ} [NeZero P]
    (hWpos : 1 ≤ W) (hW_eq : MrtTt2018.primorial w = W) (hH16 : 16 ≤ H)
    (hb1 : 1 ≤ b) (hb : b < W) (hN : N = W * H + b)
    (hDcut_1 : 1 ≤ D_cut) (hDcut2_H : D_cut * D_cut ≤ H)
    {L ε c_II : ℝ} (hL : Real.log (N : ℝ) ≤ L)
    (hSieve : (sieveD N : ℝ) ≤ Real.sqrt (H : ℝ)) (hL16 : (16 : ℝ) ≤ L)
    (hε : 0 < ε) (hcII_pos : 0 < c_II)
    (hcII_le1 : c_II ≤ ε / (32 * (W : ℝ) * Real.exp 8))
    (hDcut_sq : (D_cut : ℝ) * (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε) ≤ Real.sqrt (H : ℝ))
    (ψ : ZMod P → ℂ) (φ : ZMod P → ℝ) (t : ZMod P)
    (hψ_b : ∀ z, ‖ψ z‖ ≤ 1) (hF_ap_le1 : ∀ n, ‖F_ap W b H P ψ φ t n‖ ≤ 1)
    (hCase1 : ε / 4 ≤ ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
      (lambdaQ (roughQ N) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖)
    (hwt_b : ∀ d, |brunWtUpper ((Ioc w (roughQ N)).filter Nat.Prime) (brunK (roughQ N) (sieveD N)) d| ≤ 1)
    (hwt_supp : ∀ d,
      brunWtUpper ((Ioc w (roughQ N)).filter Nat.Prime) (brunK (roughQ N) (sieveD N)) d ≠ 0 →
      d ∣ (∏ p ∈ (Ioc w (roughQ N)).filter Nat.Prime, p) ∧ d ≤ sieveD N)
    (hsand : ∀ n,
      sieveTypeI ((Ioc w (roughQ N)).filter Nat.Prime)
        (brunWtLower ((Ioc w (roughQ N)).filter Nat.Prime) (brunK (roughQ N) (sieveD N))) (W * n + b) ≤
        lambdaQW (roughQ N) w b n ∧
      lambdaQW (roughQ N) w b n ≤
        sieveTypeI ((Ioc w (roughQ N)).filter Nat.Prime)
          (brunWtUpper ((Ioc w (roughQ N)).filter Nat.Prime) (brunK (roughQ N) (sieveD N))) (W * n + b))
    (hfl_err : (H : ℝ)⁻¹ * ∑ n ∈ Icc 1 H,
      (sieveTypeI ((Ioc w (roughQ N)).filter Nat.Prime)
        (brunWtUpper ((Ioc w (roughQ N)).filter Nat.Prime) (brunK (roughQ N) (sieveD N))) (W * n + b) -
       sieveTypeI ((Ioc w (roughQ N)).filter Nat.Prime)
        (brunWtLower ((Ioc w (roughQ N)).filter Nat.Prime) (brunK (roughQ N) (sieveD N))) (W * n + b)) ≤
      ε / (16 * (W : ℝ)))
    {Goal : Prop}
    (hTypeI_run : ∀ {D₁ : ℕ}, 1 ≤ D₁ → D₁ ≤ D_cut * D_cut →
      ∀ (wt_bd : ℕ → ℝ) {W_max η_I : ℝ}, 1 ≤ W_max → W_max ≤ 4 * L → 0 < η_I → c_II / L ^ 3 ≤ η_I →
      (∀ r ∈ Icc 1 D₁, wt_bd r ≤ W_max) → ∀ (lo hi : ℕ → ℕ),
      η_I * (H : ℝ) ≤ ∑ r ∈ Icc 1 D₁, wt_bd r * ‖∑ k ∈ Icc (lo r) (hi r), F_ap W b H P ψ φ t (r * k)‖ →
      Goal)
    (hTypeII_run : ∀ {j₁ j₂ ℓ₁ ℓ₂ : ℕ}, j₁ ≤ j₂ → ℓ₁ ≤ ℓ₂ → j₂ ≤ Nat.log 2 N → ℓ₂ ≤ Nat.log 2 N →
      D_cut / 2 ≤ 2 ^ j₁ → D_cut / 2 ≤ 2 ^ ℓ₁ →
      ∀ (α_j β_ℓ : ℕ → ℕ → ℂ),
      (∀ j ∈ Icc j₁ j₂, ∀ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ‖α_j j u‖ ≤ 1) →
      (∀ ℓ ∈ Icc ℓ₁ ℓ₂, ∀ v ∈ Icc (2 ^ ℓ) (2 * 2 ^ ℓ), ‖β_ℓ ℓ v‖ ≤ 1) →
      (c_II / L ^ 9) * (H : ℝ) ≤ ∑ j ∈ Icc j₁ j₂, ∑ ℓ ∈ Icc ℓ₁ ℓ₂,
        ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
          α_j j u * β_ℓ ℓ v * F_ap W b H P ψ φ t (u * v)‖ →
      Goal) :
    Goal := by
  classical
  have hWposR : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hWpos
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := by linarith only [hL16]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL16]
  have hN16 : 16 ≤ N := by rw [hN]; nlinarith
  set Q₁ := roughQ N
  set D := sieveD N
  set S_p := (Ioc w Q₁).filter Nat.Prime
  set P_I := ∏ p ∈ S_p, p
  set k := brunK Q₁ D
  have hSp : ∀ p ∈ S_p, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hQ_to_QW : ε / (4 * (W : ℝ)) ≤
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQW Q₁ w b h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ := by
    have hφW_pos : (0 : ℝ) < (Nat.totient W : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hWpos)
    have hφW_ge1 : (1 : ℝ) ≤ (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hWpos
    have hfac_eq :
        ((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQW Q₁ w b h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)) =
        (((Nat.totient W : ℝ) / (W : ℝ) : ℝ) : ℂ) *
          (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQ Q₁ (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      unfold lambdaQW; rw [hW_eq, Complex.ofReal_mul]; ring
    rw [hfac_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hφW_pos hWposR)]
    calc ε / (4 * (W : ℝ)) = (1 / (W : ℝ)) * (ε / 4) := by ring
      _ ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * _ :=
          mul_le_mul (div_le_div_of_nonneg_right hφW_ge1 hWposR.le) hCase1 (by positivity) (by positivity)
  have hsieve_lb : (ε / (8 * (W : ℝ))) * (H : ℝ) ≤
      ‖∑ h ∈ Icc 1 H, (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ := by
    have hdiff :
        ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
          ((sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - lambdaQW Q₁ w b h : ℝ) : ℂ) *
            ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ ≤ ε / (16 * (W : ℝ)) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
      calc _ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H,
              (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - sieveTypeI S_p (brunWtLower S_p k) (W * h + b)) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => by
              rw [norm_mul, norm_mul, norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs]
              have hnn : 0 ≤ sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - lambdaQW Q₁ w b h :=
                sub_nonneg.mpr (hsand h).2
              rw [abs_of_nonneg hnn]
              exact (mul_le_mul_of_nonneg_left (hψ_b _) hnn).trans (by rw [mul_one]; linarith [(hsand h).1])))
              (by positivity)
        _ ≤ ε / (16 * (W : ℝ)) := hfl_err
    have hrew :
        ((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)) =
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQW Q₁ w b h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) +
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
          ((sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - lambdaQW Q₁ w b h : ℝ) : ℂ) *
            ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) := by
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun h _ => by push_cast; ring
    have htri := norm_sub_le
      (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)))
      (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        ((sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - lambdaQW Q₁ w b h : ℝ) : ℂ) *
          ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)))
    have hsub :
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) -
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
          ((sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - lambdaQW Q₁ w b h : ℝ) : ℂ) *
            ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) =
        ((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQW Q₁ w b h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)) := by
      linear_combination hrew
    rw [hsub] at htri
    have havg : ε / (8 * (W : ℝ)) ≤
        ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ := by
      have h48 : ε / (4 * (W : ℝ)) = ε / (8 * (W : ℝ)) + 2 * (ε / (16 * (W : ℝ))) := by ring
      have h16p : 0 < ε / (16 * (W : ℝ)) := by positivity
      linarith only [hQ_to_QW, htri, hdiff, h48, h16p]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos] at havg
    have hm := mul_le_mul_of_nonneg_right havg hHpos.le
    rw [mul_comm (H : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hHpos.ne', mul_one] at hm
    exact hm
  rw [sieveTypeI_sum_eq_F_ap hWpos hb1 hb hN S_p hSp (brunWtUpper S_p k) hwt_supp ψ φ t] at hsieve_lb
  set M_Sp : ℝ := (P_I : ℝ) / (Nat.totient P_I : ℝ)
  have hM_Sp_ge1 : 1 ≤ M_Sp := prod_primes_div_totient_ge_one hSp
  have hM_Sp_ub : M_Sp ≤ Real.exp 8 * L ^ 3 := by
    have hQ₁2 : 2 ≤ Q₁ := roughQ_ge_two hN16
    have hM := prod_primes_div_totient_le (S := S_p) hQ₁2 fun _ hp =>
      ⟨(mem_filter.mp hp).2, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
    have hlogQ₁ : Real.log (Q₁ : ℝ) ≤ L := by
      have h1 : Real.log (Q₁ : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
        have hfl := Nat.floor_le (Real.exp_pos ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ))).le
        have hq : (Q₁ : ℝ) ≤ Real.exp (L ^ (1 / 10 : ℝ)) :=
          hfl.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) hL (by norm_num)))
        have := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q₁)) hq
        rwa [Real.log_exp] at this
      have h2 := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 10 : ℝ) ≤ 1)
      rw [Real.rpow_one] at h2; exact h1.trans h2
    exact hM.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q₁))) hlogQ₁ 3) (Real.exp_pos 8).le)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hM_Sp_ge1])] at hsieve_lb
  have hDsum_lb : (ε / (8 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) ≤
      ‖∑ d ∈ Icc 1 D, (if d ∣ P_I then (brunWtUpper S_p k d : ℂ) else 0) *
        ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k')‖ := by
    have h1 : (ε / (8 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) * M_Sp ≤ (ε / (8 * (W : ℝ))) * (H : ℝ) := by
      calc _ ≤ (ε / (8 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) * (Real.exp 8 * L ^ 3) :=
            mul_le_mul_of_nonneg_left hM_Sp_ub (by positivity)
        _ = (ε / (8 * (W : ℝ))) * (H : ℝ) := by field_simp [hWposR.ne', (Real.exp_pos 8).ne', hLpos.ne']
    exact le_of_mul_le_mul_left (by linarith [h1.trans hsieve_lb]) (by linarith only [hM_Sp_ge1] : 0 < M_Sp)
  let wtC : ℕ → ℂ := fun d => if d ∣ P_I then (brunWtUpper S_p k d : ℂ) else 0
  have hwtC_le1 : ∀ d, ‖wtC d‖ ≤ 1 := fun d => by
    dsimp [wtC]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hwt_b d
    · simp
  set D_sm := min D D_cut
  have hD1_pos : 1 ≤ D_sm := le_min (sieveD_ge_one (by omega)) hDcut_1
  have hsplit_D : ∑ d ∈ Icc 1 D, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k') =
      (∑ d ∈ Icc 1 D_sm, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k')) +
      (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k')) := by
    rw [← Finset.sum_union]
    · congr 1; ext d; simp only [mem_Icc, mem_Ioc, mem_union, D_sm]; omega
    · exact Finset.disjoint_left.mpr fun d h1 h2 => by
        have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; dsimp [D_sm] at *; omega
  rw [hsplit_D] at hDsum_lb
  by_cases hsm_big : (ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) ≤
      ‖∑ d ∈ Icc 1 D_sm, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k')‖
  · refine hTypeI_run hD1_pos ((min_le_right D D_cut).trans (Nat.le_mul_of_pos_right D_cut hDcut_1))
      (fun _ => 1) (W_max := 1) (η_I := ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3))
      le_rfl (by linarith only [hL16]) (by positivity) ?_ (fun _ _ => le_rfl)
      (fun _ => 1) (fun d => N / d) ?_
    · have h1 : c_II ≤ ε / (16 * (W : ℝ) * Real.exp 8) := hcII_le1.trans (div_le_div_of_nonneg_left hε.le
        (by positivity) (by linarith [show 0 < (W : ℝ) * Real.exp 8 by positivity]))
      calc c_II / L ^ 3 ≤ (ε / (16 * (W : ℝ) * Real.exp 8)) / L ^ 3 :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3) := by ring
    · exact hsm_big.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => by
        rw [one_mul, norm_mul]; exact (mul_le_mul_of_nonneg_right (hwtC_le1 d) (norm_nonneg _)).trans_eq (one_mul _)))
  · push Not at hsm_big
    have hlg_lb : (ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) ≤
        ‖∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k')‖ := by
      have htr := norm_add_le
        (∑ d ∈ Icc 1 D_sm, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k'))
        (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k'))
      have h816 : (ε / (8 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) =
          2 * ((ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ)) := by ring
      linarith only [hDsum_lb, hsm_big, htr, h816]
    have hD_gt_cut : D_cut < D := by
      by_contra hle; push Not at hle
      have hemp : Ioc D_cut D = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, norm_zero] at hlg_lb
      have hpos : 0 < (ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) := by positivity
      linarith only [hlg_lb, hpos]
    have hsplit_k : ∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k') =
        (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (min (N / d) D_cut), F_ap W b H P ψ φ t (d * k')) +
        (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Ioc D_cut (N / d), F_ap W b H P ψ φ t (d * k')) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_add, ← Finset.sum_union]
      · congr 2; ext k'; simp only [mem_Icc, mem_Ioc, mem_union]; omega
      · exact Finset.disjoint_left.mpr fun k' h1 h2 => by have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; omega
    have hktail : ‖∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (min (N / d) D_cut), F_ap W b H P ψ φ t (d * k')‖ ≤
        (ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) := by
      have hD_sq : (D : ℝ) ≤ Real.sqrt (H : ℝ) := hSieve
      have hstep1 : ‖∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (min (N / d) D_cut), F_ap W b H P ψ φ t (d * k')‖ ≤
          ∑ _d ∈ Ioc D_cut D, (D_cut : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => by
          rw [norm_mul]
          have hin : ‖∑ k' ∈ Icc 1 (min (N / d) D_cut), F_ap W b H P ψ φ t (d * k')‖ ≤ (D_cut : ℝ) :=
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hF_ap_le1 _)).trans (by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
              exact_mod_cast min_le_right (N / d) D_cut)
          exact (mul_le_mul (hwtC_le1 d) hin (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hstep2 : ∑ _d ∈ Ioc D_cut D, (D_cut : ℝ) ≤ (D : ℝ) * (D_cut : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : D - D_cut ≤ D)) (Nat.cast_nonneg _)
      refine (hstep1.trans hstep2).trans ?_
      rw [show (ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) =
          (H : ℝ) / (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε) by
            field_simp [hε.ne', hWposR.ne', (Real.exp_pos 8).ne', hLpos.ne'],
        le_div_iff₀ (by positivity)]
      calc (D : ℝ) * (D_cut : ℝ) * (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε)
          = (D : ℝ) * ((D_cut : ℝ) * (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε)) := by ring
        _ ≤ Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) := mul_le_mul hD_sq hDcut_sq (by positivity) (by positivity)
        _ = (H : ℝ) := Real.mul_self_sqrt hHpos.le
    rw [hsplit_k] at hlg_lb
    have hII_lb : (ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) ≤
        ‖∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Ioc D_cut (N / d), F_ap W b H P ψ φ t (d * k')‖ := by
      have htr := norm_add_le
        (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (min (N / d) D_cut), F_ap W b H P ψ φ t (d * k'))
        (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Ioc D_cut (N / d), F_ap W b H P ψ φ t (d * k'))
      have h1632 : (ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) =
          2 * ((ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ)) := by ring
      linarith only [hlg_lb, hktail, htr, h1632]
    have hDcut2_N : D_cut * D_cut ≤ N := hDcut2_H.trans (by rw [hN]; nlinarith)
    have hdyad := double_dyadic_Ioc_bound hDcut_1 hD_gt_cut.le hDcut2_N wtC (F_ap W b H P ψ φ t)
    have hD_leN : D ≤ N := by
      have h1 : (D : ℝ) ≤ (N : ℝ) := (Nat.floor_le (by positivity)).trans <| by
        have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N))
          (by norm_num : (1 / 100 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      exact_mod_cast h1
    have hcut_pow : D_cut / 2 ≤ 2 ^ Nat.log 2 D_cut := by
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D_cut
      rw [pow_succ, mul_comm] at h; omega
    have hη_weak : (c_II / L ^ 9) * (H : ℝ) ≤ (ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hHpos.le
      calc c_II / L ^ 9 ≤ (ε / (32 * (W : ℝ) * Real.exp 8)) / L ^ 3 :=
            div_le_div₀ (hcII_pos.le.trans hcII_le1) hcII_le1 (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
        _ = ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3) := by ring
    exact hTypeII_run (Nat.log_mono_right hD_gt_cut.le)
      (Nat.log_mono_right ((Nat.le_div_iff_mul_le hDcut_1).mpr hDcut2_N))
      (Nat.log_mono_right hD_leN) (Nat.log_mono_right (Nat.div_le_self N D_cut)) hcut_pow hcut_pow
      (fun j u => if u ∈ dyadicSlice D_cut D j then wtC u else 0)
      (fun ℓ v => if v ∈ dyadicSlice D_cut (N / D_cut) ℓ then (1 : ℂ) else 0)
      (fun j _ u _ => by by_cases h : u ∈ dyadicSlice D_cut D j <;> simp [h, hwtC_le1])
      (fun _ _ _ _ => by split_ifs <;> simp)
      (hη_weak.trans (hII_lb.trans hdyad))

end

end BilateralAnchor

/-!
# One-Step Reduction Case 2: Von Mangoldt Large

Adapted from the Goldbach-Proofs community module
`Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionCase2`.
This version uses an upper bound `L` for `log N` and truncates at `L ^ 8`
to allow correlations smaller than any fixed negative power of `log N`.

Handles the case where the Bohr-localized locally quadratic correlation with `vonMangoldt`
is at least `ε / 4`, using Vaughan's identity (`vaughan_typeI_typeII_split`) at `U = V = D_cut`
to split into Small-`d` Type I (`S₁` via Abel summation, `S₂`) and truncated dyadic Type II.
-/

namespace BilateralAnchor

open MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

set_option maxHeartbeats 600000 in
/-- Case 2 of the One-Step Reduction: if the Bohr-localized locally quadratic correlation with
`vonMangoldt` exceeds `ε / 4`, then either the Small-`d` Type I trigger or the dyadic
Type II trigger fires. -/
theorem vonMangoldt_case_to_corr_le {W H P N b D_cut : ℕ} [NeZero P]
    (hWpos : 1 ≤ W) (hH16 : 16 ≤ H) (hb1 : 1 ≤ b) (hb : b < W) (hN : N = W * H + b)
    (hDcut_1 : 1 ≤ D_cut) (hDcut2_H : D_cut * D_cut ≤ H)
    {L ε c_II : ℝ} (hL16 : (16 : ℝ) ≤ L)
    (hlogN_ge : 1 ≤ Real.log (N : ℝ)) (hlogN_le : Real.log (N : ℝ) ≤ L)
    (hε : 0 < ε) (hcII_pos : 0 < c_II)
    (hcII_le2 : c_II ≤ ε / (32 * 512))
    (hS0_bd : (D_cut : ℝ) * (2 * L) ≤ (ε / 32) * (H : ℝ))
    (hL_sq_T : 300000 * (W : ℝ) / ε ≤ L ^ 2)
    (ψ : ZMod P → ℂ) (φ : ZMod P → ℝ) (t : ZMod P)
    (hF_ap_le1 : ∀ n, ‖F_ap W b H P ψ φ t n‖ ≤ 1)
    (hCase2 : ε / 4 ≤ ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
      (ArithmeticFunction.vonMangoldt (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖)
    {Goal : Prop}
    (hTypeI_run : ∀ {D₁ : ℕ}, 1 ≤ D₁ → D₁ ≤ D_cut * D_cut →
      ∀ (wt_bd : ℕ → ℝ) {W_max η_I : ℝ}, 1 ≤ W_max → W_max ≤ 4 * L → 0 < η_I → c_II / L ^ 3 ≤ η_I →
      (∀ r ∈ Icc 1 D₁, wt_bd r ≤ W_max) → ∀ (lo hi : ℕ → ℕ),
      η_I * (H : ℝ) ≤ ∑ r ∈ Icc 1 D₁, wt_bd r * ‖∑ k ∈ Icc (lo r) (hi r), F_ap W b H P ψ φ t (r * k)‖ →
      Goal)
    (hTypeII_run : ∀ {j₁ j₂ ℓ₁ ℓ₂ : ℕ}, j₁ ≤ j₂ → ℓ₁ ≤ ℓ₂ → j₂ ≤ Nat.log 2 N → ℓ₂ ≤ Nat.log 2 N →
      D_cut / 2 ≤ 2 ^ j₁ → D_cut / 2 ≤ 2 ^ ℓ₁ →
      ∀ (α_j β_ℓ : ℕ → ℕ → ℂ),
      (∀ j ∈ Icc j₁ j₂, ∀ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ‖α_j j u‖ ≤ 1) →
      (∀ ℓ ∈ Icc ℓ₁ ℓ₂, ∀ v ∈ Icc (2 ^ ℓ) (2 * 2 ^ ℓ), ‖β_ℓ ℓ v‖ ≤ 1) →
      (c_II / L ^ 9) * (H : ℝ) ≤ ∑ j ∈ Icc j₁ j₂, ∑ ℓ ∈ Icc ℓ₁ ℓ₂,
        ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
          α_j j u * β_ℓ ℓ v * F_ap W b H P ψ φ t (u * v)‖ →
      Goal) :
    Goal := by
  classical
  have hWposR : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hWpos
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := by linarith only [hL16]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL16]
  have hlogN_two : Real.log (N : ℝ) ≤ 2 * L := by linarith only [hlogN_le, hL16]
  have hN16 : 16 ≤ N := by rw [hN]; nlinarith
  have hDcut2_N : D_cut * D_cut ≤ N := hDcut2_H.trans (by rw [hN]; nlinarith)
  have hlam_lb : (ε / 4) * (H : ℝ) ≤
      ‖∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * F_ap W b H P ψ φ t n‖ := by
    rw [sum_F_ap_eq hWpos hb1 hb hN ψ φ t (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos] at hCase2
    have hm := mul_le_mul_of_nonneg_right hCase2 hHpos.le
    rw [mul_comm (H : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hHpos.ne', mul_one] at hm
    exact hm
  have hvaugh := vaughan_typeI_typeII_split hDcut_1 hDcut_1 hDcut2_N (F_ap W b H P ψ φ t)
  have hS0 : ‖∑ n ∈ Icc 1 (min D_cut N), (ArithmeticFunction.vonMangoldt n : ℂ) * F_ap W b H P ψ φ t n‖ ≤
      (ε / 32) * (H : ℝ) := by
    calc _ ≤ ∑ _n ∈ Icc 1 (min D_cut N), (2 * L) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => by
            have hnI := mem_Icc.mp hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hL' : ArithmeticFunction.vonMangoldt n ≤ 2 * L :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                ((Real.log_le_log (Nat.cast_pos.mpr hnI.1) (by exact_mod_cast (hnI.2.trans (min_le_right _ _)))).trans hlogN_two)
            exact (mul_le_mul hL' (hF_ap_le1 n) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
      _ = ((Icc 1 (min D_cut N)).card : ℝ) * (2 * L) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D_cut : ℝ) * (2 * L) := mul_le_mul_of_nonneg_right
          (by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact_mod_cast min_le_left D_cut N) (by positivity)
      _ ≤ (ε / 32) * (H : ℝ) := hS0_bd
  by_cases hS1_big : (ε / 16) * (H : ℝ) ≤
      ‖∑ d ∈ Icc 1 D_cut, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k' ∈ Icc (D_cut / d + 1) (N / d), (Real.log (k' : ℝ) : ℂ) * F_ap W b H P ψ φ t (d * k')‖
  · let hi_s1 : ℕ → ℕ := fun d =>
      if hne : (Icc (D_cut / d + 1) (N / d)).Nonempty then
        (Finset.exists_max_image (Icc (D_cut / d + 1) (N / d))
          (fun t' => ‖∑ k' ∈ Icc (D_cut / d + 1) t', F_ap W b H P ψ φ t (d * k')‖) hne).choose
      else 0
    have habel : ∀ d ∈ Icc 1 D_cut,
        ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ k' ∈ Icc (D_cut / d + 1) (N / d), (Real.log (k' : ℝ) : ℂ) * F_ap W b H P ψ φ t (d * k')‖ ≤
        (4 * L) * ‖∑ k' ∈ Icc (D_cut / d + 1) (hi_s1 d), F_ap W b H P ψ φ t (d * k')‖ := by
      intro d _
      rw [norm_mul]
      have hmu1 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact abs_moebius_le_one d
      refine ((mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)).trans_eq (one_mul _)).trans ?_
      by_cases hne : (Icc (D_cut / d + 1) (N / d)).Nonempty
      · have hab : D_cut / d + 1 ≤ N / d := by obtain ⟨x, hx⟩ := hne; have := mem_Icc.mp hx; omega
        have hspec := (Finset.exists_max_image (Icc (D_cut / d + 1) (N / d))
          (fun t' => ‖∑ k' ∈ Icc (D_cut / d + 1) t', F_ap W b H P ψ φ t (d * k')‖) hne).choose_spec
        have hhi_eq : hi_s1 d = (Finset.exists_max_image (Icc (D_cut / d + 1) (N / d))
          (fun t' => ‖∑ k' ∈ Icc (D_cut / d + 1) t', F_ap W b H P ψ φ t (d * k')‖) hne).choose :=
          dite_eq_left hne
        have ha1 : 1 ≤ D_cut / d + 1 := Nat.succ_pos (D_cut / d)
        have hnd_pos : 1 ≤ N / d := ha1.trans hab
        have hlog_nd : Real.log ((N / d : ℕ) : ℝ) ≤ 2 * L :=
          (Real.log_le_log (Nat.cast_pos.mpr hnd_pos) (by exact_mod_cast Nat.div_le_self N d)).trans hlogN_two
        have hns := norm_sum_log_mul_le ha1 hab
          (fun k' => F_ap W b H P ψ φ t (d * k')) (norm_nonneg _) hspec.2
        rw [← hhi_eq] at hns
        exact hns.trans (mul_le_mul_of_nonneg_right (by linarith only [hlog_nd]) (norm_nonneg _))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
    refine hTypeI_run hDcut_1 (Nat.le_mul_of_pos_right D_cut hDcut_1)
      (fun _ => 4 * L) (W_max := 4 * L) (η_I := ε / 16)
      (by linarith only [hL16]) le_rfl (by positivity) ?_ (fun _ _ => le_rfl)
      (fun d => D_cut / d + 1) hi_s1 (hS1_big.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum habel)))
    calc c_II / L ^ 3 ≤ c_II := div_le_self hcII_pos.le (one_le_pow₀ hL1)
      _ ≤ ε / (32 * 512) := hcII_le2
      _ ≤ ε / 16 := by linarith only [hε]
  · by_cases hS2_big : (ε / 16) * (H : ℝ) ≤
        ‖∑ r ∈ Icc 1 (D_cut * D_cut), (vaughanConvCoeff D_cut D_cut r : ℂ) *
          ∑ k' ∈ Icc (D_cut / r + 1) (N / r), F_ap W b H P ψ φ t (r * k')‖
    · refine hTypeI_run (by nlinarith) le_rfl (fun _ => 2 * L) (W_max := 2 * L) (η_I := ε / 16)
        (by linarith only [hL16]) (by linarith only [hL16])
        (by positivity) ?_ (fun _ _ => le_rfl) (fun r => D_cut / r + 1) (fun r => N / r) ?_
      · calc c_II / L ^ 3 ≤ c_II := div_le_self hcII_pos.le (one_le_pow₀ hL1)
          _ ≤ ε / (32 * 512) := hcII_le2
          _ ≤ ε / 16 := by linarith only [hε]
      · exact hS2_big.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hrN : r ≤ N := (mem_Icc.mp hr).2.trans hDcut2_N
          have hconv : |vaughanConvCoeff D_cut D_cut r| ≤ 2 * L :=
            (abs_vaughanConvCoeff_le_log D_cut D_cut r).trans
              ((Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hr).1) (show (r : ℝ) ≤ (N : ℝ) by exact_mod_cast hrN)).trans hlogN_two)
          exact mul_le_mul_of_nonneg_right hconv (norm_nonneg _)))
    · push Not at hS1_big hS2_big
      have hTII_sum : (ε / 16) * (H : ℝ) ≤
          ∑ j ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
            ∑ ℓ ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
              ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                (if u ∈ dyadicSlice D_cut (N / D_cut) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0) *
                (if v ∈ dyadicSlice D_cut (N / D_cut) ℓ then (vaughanTypeIICoeff D_cut v : ℂ) else 0) *
                F_ap W b H P ψ φ t (u * v)‖ := by
        have hεH : 0 < ε * (H : ℝ) := mul_pos hε hHpos
        linarith only [hlam_lb, hvaugh, hS0, hS1_big, hS2_big, hεH]
      let T : ℝ := L ^ 8
      have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := hlogN_ge
      have hT_pos : 0 < T := by dsimp [T]; positivity
      have htail := vaughan_typeII_trunc_tail_le hDcut_1 hDcut_1 hN16 (F_ap W b H P ψ φ t) hF_ap_le1 hT_pos
      have htail_small : (9 * (Real.log (N : ℝ)) ^ 2) * (32 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 / T) ≤
          (ε / 32) * (H : ℝ) := by
        have hN2 : (N : ℝ) ≤ 2 * (W : ℝ) * (H : ℝ) := by
          rw [hN]; push_cast; have : (b : ℝ) ≤ (W : ℝ) := by exact_mod_cast hb.le
          nlinarith [show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)]
        have h1log : 1 + Real.log (N : ℝ) ≤ 2 * L := by linarith only [hL1, hlogN_le]
        have h1 : (9 * (Real.log (N : ℝ)) ^ 2) * (32 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 / T) ≤
            (9216 * (W : ℝ) / L ^ 2) * (H : ℝ) := by
          calc _ ≤ (9 * L ^ 2) *
                (32 * (2 * (W : ℝ) * (H : ℝ)) * (2 * L) ^ 4 / L ^ 8) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by linarith only [hlogN1]) hlogN_le 2) (by norm_num))
                  (div_le_div_of_nonneg_right
                    (mul_le_mul (mul_le_mul_of_nonneg_left hN2 (by norm_num))
                      (pow_le_pow_left₀ (by positivity) h1log 4) (by positivity) (by positivity)) hT_pos.le)
                  (by positivity) (by positivity)
            _ = (9216 * (W : ℝ) / L ^ 2) * (H : ℝ) := by
                field_simp [hLpos.ne']; ring
        have h2 : 9216 * (W : ℝ) / L ^ 2 ≤ ε / 32 := by
          rw [div_le_iff₀ (by positivity)]
          have hm := (div_le_iff₀ hε).mp hL_sq_T
          linarith only [hm, hWposR]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hHpos.le)
      let α_n : ℕ → ℕ → ℂ := fun j u =>
        ((Real.log (N : ℝ))⁻¹ : ℂ) *
          (if u ∈ dyadicSlice D_cut (N / D_cut) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0)
      let β_n : ℕ → ℕ → ℂ := fun ℓ v =>
        ((T⁻¹ : ℝ) : ℂ) * (if (v.divisors.card : ℝ) ≤ T then
          (if v ∈ dyadicSlice D_cut (N / D_cut) ℓ then (vaughanTypeIICoeff D_cut v : ℂ) else 0) else 0)
      have hnorm_pull :
          ∑ j ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
            ∑ ℓ ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
              ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                (if u ∈ dyadicSlice D_cut (N / D_cut) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0) *
                (if (v.divisors.card : ℝ) ≤ T then
                  (if v ∈ dyadicSlice D_cut (N / D_cut) ℓ then (vaughanTypeIICoeff D_cut v : ℂ) else 0) else 0) *
                F_ap W b H P ψ φ t (u * v)‖ =
          (Real.log (N : ℝ) * T) *
            ∑ j ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
              ∑ ℓ ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
                ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                  α_n j u * β_n ℓ v * F_ap W b H P ψ φ t (u * v)‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hln_ne : (Real.log (N : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith only [hlogN1] : Real.log (N : ℝ) ≠ 0)
        have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
        have hin : ∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
              (if u ∈ dyadicSlice D_cut (N / D_cut) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0) *
              (if (v.divisors.card : ℝ) ≤ T then
                (if v ∈ dyadicSlice D_cut (N / D_cut) ℓ then (vaughanTypeIICoeff D_cut v : ℂ) else 0) else 0) *
              F_ap W b H P ψ φ t (u * v) =
            ((Real.log (N : ℝ) * T : ℝ) : ℂ) *
              ∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                α_n j u * β_n ℓ v * F_ap W b H P ψ φ t (u * v) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          dsimp [α_n, β_n]; rw [Complex.ofReal_mul, Complex.ofReal_inv]
          field_simp [hln_ne, hT_ne]
        rw [hin, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith only [hlogN1]) hT_pos)]
      have htrunc_lb : (ε / 32) * (H : ℝ) ≤
          (Real.log (N : ℝ) * T) *
            ∑ j ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
              ∑ ℓ ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
                ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                  α_n j u * β_n ℓ v * F_ap W b H P ψ φ t (u * v)‖ := by
        rw [← hnorm_pull]; linarith only [hTII_sum, htail, htail_small]
      have hnorm_lb : (c_II / L ^ 9) * (H : ℝ) ≤
          ∑ j ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
            ∑ ℓ ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
              ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                α_n j u * β_n ℓ v * F_ap W b H P ψ φ t (u * v)‖ := by
        have hlnT : Real.log (N : ℝ) * T ≤ 512 * L ^ 9 := by
          calc Real.log (N : ℝ) * T ≤ L * L ^ 8 :=
                mul_le_mul_of_nonneg_right hlogN_le hT_pos.le
            _ = L ^ 9 := by ring
            _ ≤ 512 * L ^ 9 := le_mul_of_one_le_left (by positivity) (by norm_num)
        have h1 : (Real.log (N : ℝ) * T) * ((c_II / L ^ 9) * (H : ℝ)) ≤ (ε / 32) * (H : ℝ) := by
          calc (Real.log (N : ℝ) * T) * ((c_II / L ^ 9) * (H : ℝ))
              ≤ (512 * L ^ 9) * ((ε / (32 * 512) / L ^ 9) * (H : ℝ)) :=
                mul_le_mul hlnT (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcII_le2 (by positivity)) hHpos.le)
                  (by positivity) (by positivity)
            _ = (ε / 32) * (H : ℝ) := by field_simp [hLpos.ne']
        exact le_of_mul_le_mul_left (h1.trans htrunc_lb) (mul_pos (by linarith only [hlogN1]) hT_pos)
      have hcut_pow : D_cut / 2 ≤ 2 ^ Nat.log 2 D_cut := by
        have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D_cut
        rw [pow_succ, mul_comm] at h; omega
      have hD_le_ND : D_cut ≤ N / D_cut := (Nat.le_div_iff_mul_le hDcut_1).mpr hDcut2_N
      exact hTypeII_run (Nat.log_mono_right hD_le_ND) (Nat.log_mono_right hD_le_ND)
        (Nat.log_mono_right (Nat.div_le_self N D_cut)) (Nat.log_mono_right (Nat.div_le_self N D_cut))
        hcut_pow hcut_pow α_n β_n
        (fun j _ u _ => by
          dsimp [α_n]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith only [hlogN1])]
          split_ifs with hu
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hu1 : 1 ≤ u := by have := (mem_filter.mp hu).2.1; omega
            have huN : u ≤ N := (mem_filter.mp hu).2.2.trans (Nat.div_le_self N D_cut)
            have hle : ArithmeticFunction.vonMangoldt u ≤ Real.log (N : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (Nat.cast_pos.mpr hu1) (show (u : ℝ) ≤ (N : ℝ) by exact_mod_cast huN))
            exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (inv_mul_cancel₀ (by linarith only [hlogN1]))
          · rw [norm_zero, mul_zero]; exact zero_le_one)
        (fun ℓ _ v _ => by
          dsimp [β_n]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT_pos)]
          split_ifs with hvT hv
          · rw [Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left ((abs_vaughanTypeIICoeff_le_card_divisors D_cut v).trans hvT)
              (by positivity)).trans_eq (inv_mul_cancel₀ hT_pos.ne')
          · rw [norm_zero, mul_zero]; exact zero_le_one
          · rw [norm_zero, mul_zero]; exact zero_le_one)
        hnorm_lb

end

end BilateralAnchor
