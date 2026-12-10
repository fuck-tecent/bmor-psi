import Mathlib
import Conjectures.Goldbach.KcOmegaTargetBetahat.SieveBounds
import Conjectures.Goldbach.KcTargetLem169VaughanIdentityCutoffs

/-! Final Vaughan + Type I/II + Model + Edge + Two-Linear-Sieve assembly for
    `L-goldbach-kc-omega-target-betahat`. -/

namespace KcOmegaBH

open Complex Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

/-! ### 1. Vaughan identity wrapper and multinomial probability bounds -/

private theorem vaughan_FcM_eq {ζ η : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {N : ℕ}
    (hN3 : 3 ≤ N) (hev : Even N) (hV : (N : ℝ) ^ ((2 : ℝ) / 5) < η * (N : ℝ))
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (M : Finset ℕ) (c : ℕ → ℂ) :
    KcSieveInterior.Phi ζ N (FcM η N M c) =
      KcSieveInterior.T1 ζ N (FcM η N M c) -
      KcSieveInterior.T2 ζ N (FcM η N M c) +
      KcSieveInterior.T3 ζ N (FcM η N M c) := by
  refine Conjectures.Goldbach.KcTargetLem169VaughanIdentityCutoffs ζ hζ0 hζ1 N hN3 hev
    (FcM η N M c) fun v hv => ?_
  have hwin : KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N := by
    by_contra h
    exact hv (by unfold FcM; rw [if_neg h])
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  constructor
  · exact hV.trans_le ((Nat.le_ceil _).trans (by exact_mod_cast hwin.1))
  · have h1 : (KcSieveInterior.v0 η N : ℝ) ≤ (1 - η) * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) hN0.le)
    have h2 : (v : ℝ) ≤ (KcSieveInterior.v0 η N : ℝ) := by exact_mod_cast hwin.2
    nlinarith

private theorem multinomGood_bounds {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ0 : ∀ k < 7, θ k = 0) (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k)
    (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1)) :
    0 ≤ multinomGood r θ ∧ multinomGood r θ ≤ 1 := by
  have hterm_nn : ∀ v : Fin r → ℕ,
      0 ≤ multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v := fun v => by
    unfold multinomTerm
    have hθ_le : ∀ i : Fin r, 0 ≤ θ ((i : ℕ) + 1) - θ (i : ℕ) := fun i => by
      by_cases h6 : (i : ℕ) < 6
      · rw [hθ0 ((i : ℕ) + 1) (by omega), hθ0 (i : ℕ) (by omega)]; norm_num
      · by_cases heq : (i : ℕ) = 6
        · rw [heq, hθ0 6 (by norm_num), sub_zero]
          exact (hθ_pos 7 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)).le
        · linarith [hθ_mono (i : ℕ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    have h1θ : 0 ≤ 1 - θ r := by
      linarith [hθ_lt r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩), gamma_lt_half r]
    exact mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hθ_le i) _)) (pow_nonneg h1θ _)
  have hG0 : 0 ≤ multinomGood r θ := Finset.sum_nonneg fun v _ => by
    split_ifs <;> [exact hterm_nn v; exact le_rfl]
  have hB0 : 0 ≤ multinomBad r θ := Finset.sum_nonneg fun v _ => by
    split_ifs <;> [exact hterm_nn v; exact le_rfl]
  have hsum := multinomBad_add_multinomGood r θ (hθ0 0 (by norm_num))
  exact ⟨hG0, by linarith⟩

/-! ### 2. Asymptotic evaluation of `TmidM η N (Munion ...)` -/

private theorem TmidM_main_step {η τ G κ S N' Δ V W : ℝ}
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hτ : 0 < τ) (hS0 : 0 < S) (hN0 : 0 < N') (hW_pos : 0 < W)
    (hV_nn : 0 ≤ V) (hV_le : V ≤ (1 + τ / 8) * W) (hκ_abs : |κ| ≤ 2 * S)
    (hΔ_close : |Δ - (1 - 2 * η) * N'| ≤ 1) (hN_big : 64 * (1 + τ / 8) / τ ≤ N')
    (hKap : |κ - S| ≤ min (1 / 2) (τ / (16 * (1 + τ / 8))) * S)
    (hST : |V - G * W| ≤ (τ / 8) * W) :
    |κ * (Δ * V) - (1 - 2 * η) * G * S * N' * W| ≤ (τ / 4) * S * N' * W := by
  have h1 : |κ * (Δ * V) - κ * (((1 - 2 * η) * N') * V)| ≤ (τ / 32) * S * N' * W := by
    have heq : κ * (Δ * V) - κ * (((1 - 2 * η) * N') * V) = κ * (Δ - (1 - 2 * η) * N') * V := by ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg hV_nn]
    have hstep1 : |κ| * |Δ - (1 - 2 * η) * N'| * V ≤ (2 * S) * 1 * ((1 + τ / 8) * W) :=
      mul_le_mul (mul_le_mul hκ_abs hΔ_close (abs_nonneg _) (by positivity)) hV_le hV_nn (by positivity)
    have hN' : 2 * (1 + τ / 8) ≤ (τ / 32) * N' := by
      have := mul_le_mul_of_nonneg_left hN_big hτ.le
      have hrew : τ * (64 * (1 + τ / 8) / τ) = 64 * (1 + τ / 8) := by field_simp [hτ.ne']
      linarith
    have hstep2 : (2 * S) * 1 * ((1 + τ / 8) * W) ≤ (τ / 32) * S * N' * W := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN' hS0.le) hW_pos.le
      linarith
    exact hstep1.trans hstep2
  have h2 : |κ * (((1 - 2 * η) * N') * V) - S * (((1 - 2 * η) * N') * V)| ≤ (τ / 16) * S * N' * W := by
    have heq : κ * (((1 - 2 * η) * N') * V) - S * (((1 - 2 * η) * N') * V) = (κ - S) * ((1 - 2 * η) * N') * V := by ring
    have h12ηN : 0 ≤ (1 - 2 * η) * N' := by nlinarith
    have h12ηN_le : (1 - 2 * η) * N' ≤ N' := by nlinarith
    rw [heq, abs_mul, abs_mul, abs_of_nonneg h12ηN, abs_of_nonneg hV_nn]
    have hKap2 : |κ - S| ≤ (τ / (16 * (1 + τ / 8))) * S :=
      hKap.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hS0.le)
    have hstep : |κ - S| * ((1 - 2 * η) * N') * V ≤ ((τ / (16 * (1 + τ / 8))) * S) * N' * ((1 + τ / 8) * W) :=
      mul_le_mul (mul_le_mul hKap2 h12ηN_le h12ηN (by positivity)) hV_le hV_nn (by positivity)
    refine hstep.trans_eq ?_
    have h1t : (1 + τ / 8) ≠ 0 := by positivity
    field_simp [h1t]
  have h3 : |S * (((1 - 2 * η) * N') * V) - (1 - 2 * η) * G * S * N' * W| ≤ (τ / 8) * S * N' * W := by
    have heq : S * (((1 - 2 * η) * N') * V) - (1 - 2 * η) * G * S * N' * W = S * ((1 - 2 * η) * N') * (V - G * W) := by ring
    have hS12 : 0 ≤ S * ((1 - 2 * η) * N') := mul_nonneg hS0.le (mul_nonneg (by linarith) hN0.le)
    have hS12_le : S * ((1 - 2 * η) * N') ≤ S * N' := mul_le_mul_of_nonneg_left (by nlinarith) hS0.le
    rw [heq, abs_mul, abs_of_nonneg hS12]
    calc S * ((1 - 2 * η) * N') * |V - G * W|
        ≤ (S * N') * ((τ / 8) * W) := mul_le_mul hS12_le hST (abs_nonneg _) (by positivity)
      _ = (τ / 8) * S * N' * W := by ring
  have htri := (abs_sub_le _ _ _).trans (add_le_add h1 ((abs_sub_le _ _ _).trans (add_le_add h2 h3)))
  linarith [show 0 ≤ τ * S * N' * W by positivity]

private theorem TmidM_alg_step {ζ η τ G g_min : ℝ} {r N : ℕ} {M : Finset ℕ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hτ : 0 < τ)
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (hN10 : 10 ≤ N) (hev : Even N)
    (hL2 : 2 ≤ Real.log (N : ℝ)) (hll1 : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hV_gt : (N : ℝ) ^ ((2 : ℝ) / 5) < η * (N : ℝ))
    (hT12 : ‖(KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c1 N)) -
        KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c1 N))) -
        ((KcSieveInterior.kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ) *
          (KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c2 N)) -
            KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c2 N)))‖ ≤
      (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)))
    (hT3_1 : ‖KcSieveInterior.T3 ζ N (FcM η N M (KcSieveInterior.c1 N))‖ ≤
      ((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + g_min / 16)))
    (hT3_2 : ‖KcSieveInterior.T3 ζ N (FcM η N M (KcSieveInterior.c2 N))‖ ≤
      ((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + g_min / 16)))
    (hPhi2 : ‖KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N)) -
        ((((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ) *
          ∑ a ∈ M, (1 : ℝ) / (Nat.totient a : ℝ) : ℝ) : ℂ)‖ ≤ (N : ℝ) ^ ((3 : ℝ) / 5))
    (hLink : |TmidM η N M - Real.log (N : ℝ) * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N))).re| ≤
      (N : ℝ) ^ ((3 : ℝ) / 5))
    (hKap : |KcSieveInterior.kappa ζ N - Sval N| ≤ min (1 / 2) (τ / (16 * (1 + τ / 8))) * Sval N)
    (hSumTot : |∑ a ∈ M, (1 : ℝ) / (Nat.totient a : ℝ) -
        G * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)| ≤
      (τ / 8) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ))
    (hErr1 : (N : ℝ) ^ ((3 : ℝ) / 5) + (N : ℝ) * Real.log (N : ℝ) ^ (-(9 : ℝ)) +
        ((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(g_min / 16)) ≤
      (τ / 8) * (2 * C2) * (N : ℝ) / (Nat.factorial r : ℝ))
    (hErr2 : 2 * (((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + g_min / 16)) +
        (N : ℝ) ^ ((3 : ℝ) / 5)) ≤
      (τ / 8) * (N : ℝ) / (Nat.factorial r : ℝ))
    (hN_big : 64 * (1 + τ / 8) / τ ≤ (N : ℝ)) :
    |TmidM η N M - (1 - 2 * η) * G * Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r /
        (Nat.factorial r : ℝ)| ≤
      τ * Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hS0 : 0 < Sval N := Sval_pos N
  have hSge : 2 * C2 ≤ Sval N := Sval_ge_two_C2 N
  have hll_r : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ r := one_le_pow₀ hll1
  set L := Real.log (N : ℝ)
  set κ := KcSieveInterior.kappa ζ N
  set V := ∑ a ∈ M, (1 : ℝ) / (Nat.totient a : ℝ)
  set Δ := ((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ)
  set W := (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)
  have hW_pos : 0 < W := by dsimp [W]; positivity
  have hW_ge : 1 / (Nat.factorial r : ℝ) ≤ W := by
    dsimp [W]; exact div_le_div_of_nonneg_right hll_r (by positivity)
  have hκ_abs : |κ| ≤ 2 * Sval N := by
    have h1 : |κ - Sval N| ≤ (1 / 2) * Sval N :=
      hKap.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hS0.le)
    have h2 := abs_sub_abs_le_abs_sub κ (Sval N)
    rw [abs_of_pos hS0] at h2; linarith
  -- Step A: Combine Vaughan + Type I + Type II
  have hV1 := vaughan_FcM_eq hζ0 hζ1 (by omega) hev hV_gt hη hη4 M (KcSieveInterior.c1 N)
  have hV2 := vaughan_FcM_eq hζ0 hζ1 (by omega) hev hV_gt hη hη4 M (KcSieveInterior.c2 N)
  have hPhi_diff : |L * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N))).re -
      κ * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N))).re| ≤
      (N : ℝ) * L ^ (-(9 : ℝ)) + ((r : ℝ) + 1) * (N : ℝ) * L ^ (-(g_min / 16)) +
      (2 * Sval N) * (((r : ℝ) + 1) * (N : ℝ) * L ^ (-(1 / 2 + g_min / 16))) := by
    have hrew : ((L : ℝ) : ℂ) * KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N)) -
        ((κ : ℝ) : ℂ) * KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N)) =
        ((L : ℝ) : ℂ) * (((KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c1 N)) -
            KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c1 N))) -
            ((κ / L : ℝ) : ℂ) * (KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c2 N)) -
              KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c2 N)))) +
          KcSieveInterior.T3 ζ N (FcM η N M (KcSieveInterior.c1 N))) -
        ((κ : ℝ) : ℂ) * KcSieveInterior.T3 ζ N (FcM η N M (KcSieveInterior.c2 N)) := by
      rw [hV1, hV2]
      push_cast
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0.ne'
      field_simp [hLC]; ring
    have hre_eq : (((L : ℝ) : ℂ) * KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N)) -
        ((κ : ℝ) : ℂ) * KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N))).re =
        L * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N))).re -
        κ * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N))).re := by
      simp [Complex.sub_re, Complex.mul_re]
    have hbound1 : |L * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N))).re -
        κ * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N))).re| ≤
        L * (‖(KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c1 N)) -
            KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c1 N))) -
            ((κ / L : ℝ) : ℂ) * (KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c2 N)) -
              KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c2 N)))‖ +
          ‖KcSieveInterior.T3 ζ N (FcM η N M (KcSieveInterior.c1 N))‖) +
        |κ| * ‖KcSieveInterior.T3 ζ N (FcM η N M (KcSieveInterior.c2 N))‖ := by
      rw [← hre_eq]
      calc |(_ : ℂ).re| ≤ ‖((L : ℝ) : ℂ) * KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N)) -
              ((κ : ℝ) : ℂ) * KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N))‖ := Complex.abs_re_le_norm _
        _ ≤ ‖((L : ℝ) : ℂ) * (((KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c1 N)) -
              KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c1 N))) -
              ((κ / L : ℝ) : ℂ) * (KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c2 N)) -
                KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c2 N)))) +
              KcSieveInterior.T3 ζ N (FcM η N M (KcSieveInterior.c1 N)))‖ +
            ‖((κ : ℝ) : ℂ) * KcSieveInterior.T3 ζ N (FcM η N M (KcSieveInterior.c2 N))‖ := by
              rw [hrew]; exact norm_sub_le _ _
        _ ≤ L * (_ + _) + |κ| * _ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_pos hL0]
              exact add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) hL0.le) le_rfl
    have hL_pow1 : L * ((N : ℝ) * L ^ (-(10 : ℝ))) = (N : ℝ) * L ^ (-(9 : ℝ)) := by
      have : L * L ^ (-(10 : ℝ)) = L ^ (-(9 : ℝ)) := by
        rw [show L * L ^ (-(10 : ℝ)) = L ^ (1 : ℝ) * L ^ (-(10 : ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_add hL0]; norm_num
      calc L * ((N : ℝ) * L ^ (-(10 : ℝ))) = (N : ℝ) * (L * L ^ (-(10 : ℝ))) := by ring
        _ = _ := by rw [this]
    have hL_pow2 : L * (((r : ℝ) + 1) * (N : ℝ) * L ^ (-(1 + g_min / 16))) =
        ((r : ℝ) + 1) * (N : ℝ) * L ^ (-(g_min / 16)) := by
      have : L * L ^ (-(1 + g_min / 16)) = L ^ (-(g_min / 16)) := by
        rw [show L * L ^ (-(1 + g_min / 16)) = L ^ (1 : ℝ) * L ^ (-(1 + g_min / 16)) by rw [Real.rpow_one],
          ← Real.rpow_add hL0]; congr 1; ring
      calc L * (((r : ℝ) + 1) * (N : ℝ) * L ^ (-(1 + g_min / 16)))
          = ((r : ℝ) + 1) * (N : ℝ) * (L * L ^ (-(1 + g_min / 16))) := by ring
        _ = _ := by rw [this]
    have hmul1 : L * (‖(KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c1 N)) -
          KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c1 N))) -
          ((κ / L : ℝ) : ℂ) * (KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c2 N)) -
            KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c2 N)))‖ +
          ‖KcSieveInterior.T3 ζ N (FcM η N M (KcSieveInterior.c1 N))‖) ≤
        (N : ℝ) * L ^ (-(9 : ℝ)) + ((r : ℝ) + 1) * (N : ℝ) * L ^ (-(g_min / 16)) := by
      calc _ ≤ L * ((N : ℝ) * L ^ (-(10 : ℝ)) + ((r : ℝ) + 1) * (N : ℝ) * L ^ (-(1 + g_min / 16))) :=
            mul_le_mul_of_nonneg_left (add_le_add hT12 hT3_1) hL0.le
        _ = _ := by rw [mul_add, hL_pow1, hL_pow2]
    have hmul2 : |κ| * ‖KcSieveInterior.T3 ζ N (FcM η N M (KcSieveInterior.c2 N))‖ ≤
        (2 * Sval N) * (((r : ℝ) + 1) * (N : ℝ) * L ^ (-(1 / 2 + g_min / 16))) :=
      mul_le_mul hκ_abs hT3_2 (norm_nonneg _) (by positivity)
    linarith only [hbound1, hmul1, hmul2]
  -- Step B: Model evaluation `κ * Phi(F2).re ≈ κ * Δ * V`
  have hMod : |κ * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N))).re - κ * (Δ * V)| ≤
      (2 * Sval N) * (N : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 : |(KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N))).re - Δ * V| ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := by
      have heq : (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N)) - ((Δ * V : ℝ) : ℂ)).re =
          (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N))).re - Δ * V := by simp
      rw [← heq]; exact (Complex.abs_re_le_norm _).trans hPhi2
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hκ_abs h1 (abs_nonneg _) (by positivity)
  -- Step C: Main term `|κ * Δ * V - (1 - 2 * η) * G * Sval N * N * W|`
  have hΔ_close : |Δ - (1 - 2 * η) * (N : ℝ)| ≤ 1 := by
    have hu_lo : η * (N : ℝ) ≤ (KcSieveInterior.u0 η N : ℝ) := Nat.le_ceil _
    have hu_hi : (KcSieveInterior.u0 η N : ℝ) < η * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hv_hi : (KcSieveInterior.v0 η N : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le (by nlinarith)
    have hv_lo : (1 - η) * (N : ℝ) - 1 < (KcSieveInterior.v0 η N : ℝ) := by
      unfold KcSieveInterior.v0; linarith [Nat.lt_floor_add_one ((1 - η) * (N : ℝ))]
    have huv : KcSieveInterior.u0 η N ≤ KcSieveInterior.v0 η N + 1 := by
      have : (KcSieveInterior.u0 η N : ℝ) < (KcSieveInterior.v0 η N : ℝ) + 2 := by nlinarith only [hu_hi, hv_lo, hη4, hN0]
      have : KcSieveInterior.u0 η N < KcSieveInterior.v0 η N + 2 := by exact_mod_cast this
      omega
    have hΔ_eq : Δ = (KcSieveInterior.v0 η N : ℝ) + 1 - (KcSieveInterior.u0 η N : ℝ) := by
      dsimp only [Δ]; rw [Nat.cast_sub huv, Nat.cast_add, Nat.cast_one]
    rw [hΔ_eq, abs_le]; constructor <;> linarith only [hu_lo, hu_hi, hv_lo, hv_hi]
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => by positivity
  have hV_le : V ≤ (1 + τ / 8) * W := by
    have h1 := (abs_le.mp hSumTot).2
    have h2 : G * W + (τ / 8) * W ≤ (1 + τ / 8) * W := by nlinarith only [hG1, hW_pos]
    have hrew1 : G * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) = G * W := by dsimp [W]; ring
    have hrew2 : (τ / 8) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) = (τ / 8) * W := by dsimp [W]; ring
    linarith only [h1, h2, hrew1, hrew2]
  have hST : |V - G * W| ≤ (τ / 8) * W := by
    convert hSumTot using 2 <;> (dsimp [W]; ring)
  have hMain : |κ * (Δ * V) - (1 - 2 * η) * G * Sval N * (N : ℝ) * W| ≤ (τ / 4) * Sval N * (N : ℝ) * W :=
    TmidM_main_step hη hη4 hτ hS0 hN0 hW_pos hV_nn hV_le hκ_abs hΔ_close hN_big hKap hST
  -- Step D: Combine all errors
  have hE1 : (N : ℝ) ^ ((3 : ℝ) / 5) + (N : ℝ) * L ^ (-(9 : ℝ)) +
      ((r : ℝ) + 1) * (N : ℝ) * L ^ (-(g_min / 16)) ≤ (τ / 8) * Sval N * (N : ℝ) * W := by
    calc _ ≤ (τ / 8) * (2 * C2) * (N : ℝ) / (Nat.factorial r : ℝ) := hErr1
      _ = (τ / 8) * (2 * C2) * (N : ℝ) * (1 / (Nat.factorial r : ℝ)) := by ring
      _ ≤ (τ / 8) * Sval N * (N : ℝ) * W := by
            have hC2 := C2_pos
            exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSge (by positivity)) hN0.le)
              hW_ge (by positivity) (by positivity)
  have hE2 : (2 * Sval N) * (((r : ℝ) + 1) * (N : ℝ) * L ^ (-(1 / 2 + g_min / 16))) +
      (2 * Sval N) * (N : ℝ) ^ ((3 : ℝ) / 5) ≤ (τ / 8) * Sval N * (N : ℝ) * W := by
    calc _ = Sval N * (2 * (((r : ℝ) + 1) * (N : ℝ) * L ^ (-(1 / 2 + g_min / 16)) + (N : ℝ) ^ ((3 : ℝ) / 5))) := by ring
      _ ≤ Sval N * ((τ / 8) * (N : ℝ) / (Nat.factorial r : ℝ)) := mul_le_mul_of_nonneg_left hErr2 hS0.le
      _ = (τ / 8) * Sval N * (N : ℝ) * (1 / (Nat.factorial r : ℝ)) := by ring
      _ ≤ (τ / 8) * Sval N * (N : ℝ) * W := mul_le_mul_of_nonneg_left hW_ge (by positivity)
  have hrew_goal : (1 - 2 * η) * G * Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) =
      (1 - 2 * η) * G * Sval N * (N : ℝ) * W := by dsimp [W]; ring
  have hrew_rhs : τ * Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) =
      τ * Sval N * (N : ℝ) * W := by dsimp [W]; ring
  rw [hrew_goal, hrew_rhs]
  have htri1 := (abs_sub_le (TmidM η N M) (L * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N))).re)
    ((1 - 2 * η) * G * Sval N * (N : ℝ) * W))
  have htri2 := (abs_sub_le (L * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N))).re)
    (κ * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N))).re)
    ((1 - 2 * η) * G * Sval N * (N : ℝ) * W))
  have htri3 := (abs_sub_le (κ * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N))).re)
    (κ * (Δ * V)) ((1 - 2 * η) * G * Sval N * (N : ℝ) * W))
  linarith only [htri1, htri2, htri3, hLink, hPhi_diff, hMod, hMain, hE1, hE2,
    show 0 ≤ τ * Sval N * (N : ℝ) * W by positivity]

private theorem TmidM_err_ev (r : ℕ) {η τ g_min : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hg_pos : 0 < g_min) :
    ∀ᶠ N : ℕ in atTop,
      10 ≤ N ∧ 2 ≤ Real.log (N : ℝ) ∧ 1 ≤ Real.log (Real.log (N : ℝ)) ∧
      (N : ℝ) ^ ((2 : ℝ) / 5) < η * (N : ℝ) ∧
      64 * (1 + τ / 8) / τ ≤ (N : ℝ) ∧
      (N : ℝ) ^ ((3 : ℝ) / 5) + (N : ℝ) * Real.log (N : ℝ) ^ (-(9 : ℝ)) +
        ((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(g_min / 16)) ≤
        (τ / 8) * (2 * C2) * (N : ℝ) / (Nat.factorial r : ℝ) ∧
      2 * (((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + g_min / 16)) + (N : ℝ) ^ ((3 : ℝ) / 5)) ≤
        (τ / 8) * (N : ℝ) / (Nat.factorial r : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hN_tend : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hC2 := C2_pos
  have hV_ev : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((2 : ℝ) / 5) < η * (N : ℝ) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 5)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp hN_tend
    filter_upwards [h1.eventually (eventually_gt_atTop (1 / η)), eventually_ge_atTop (1 : ℕ)] with N hgt hN1
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have h2 : (1 : ℝ) < η * (N : ℝ) ^ ((3 : ℝ) / 5) := by
      have := mul_lt_mul_of_pos_left hgt hη; rwa [mul_one_div_cancel hη.ne'] at this
    calc (N : ℝ) ^ ((2 : ℝ) / 5) = (N : ℝ) ^ ((2 : ℝ) / 5) * 1 := by ring
      _ < (N : ℝ) ^ ((2 : ℝ) / 5) * (η * (N : ℝ) ^ ((3 : ℝ) / 5)) :=
          mul_lt_mul_of_pos_left h2 (Real.rpow_pos_of_pos hN0 _)
      _ = η * ((N : ℝ) ^ ((2 : ℝ) / 5) * (N : ℝ) ^ ((3 : ℝ) / 5)) := by ring
      _ = η * (N : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
  have hA_ev : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-((2 : ℝ) / 5)) ≤
      min ((τ / 24) * (2 * C2) / (Nat.factorial r : ℝ)) ((τ / 32) / (Nat.factorial r : ℝ)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (2 : ℝ) / 5)).comp hN_tend).eventually
      (eventually_le_nhds (lt_min (by positivity) (by positivity)))
  have hB_ev : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ (-(9 : ℝ)) ≤
      (τ / 24) * (2 * C2) / (Nat.factorial r : ℝ) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9)).comp hlog).eventually
      (eventually_le_nhds (by positivity))
  have hC_ev : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ (-(g_min / 16)) ≤
      (τ / 24) * (2 * C2) / (((r : ℝ) + 1) * (Nat.factorial r : ℝ)) :=
    ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < g_min / 16)).comp hlog).eventually
      (eventually_le_nhds (by positivity))
  have hD_ev : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ (-(1 / 2 + g_min / 16)) ≤
      (τ / 32) / (((r : ℝ) + 1) * (Nat.factorial r : ℝ)) :=
    ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 2 + g_min / 16)).comp hlog).eventually
      (eventually_le_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (10 : ℕ), hlog.eventually (eventually_ge_atTop (2 : ℝ)),
    hll.eventually (eventually_ge_atTop (1 : ℝ)), hV_ev,
    hN_tend.eventually (eventually_ge_atTop (64 * (1 + τ / 8) / τ)),
    hA_ev, hB_ev, hC_ev, hD_ev] with N hN10 hL2 hll1 hV hNbig hA hB' hC' hD'
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hN35 : (N : ℝ) ^ ((3 : ℝ) / 5) = (N : ℝ) * (N : ℝ) ^ (-((2 : ℝ) / 5)) := by
    rw [show (N : ℝ) * (N : ℝ) ^ (-((2 : ℝ) / 5)) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-((2 : ℝ) / 5)) by rw [Real.rpow_one],
      ← Real.rpow_add hN0]; norm_num
  have h1 : (N : ℝ) ^ ((3 : ℝ) / 5) ≤ (τ / 24) * (2 * C2) * (N : ℝ) / (Nat.factorial r : ℝ) := by
    rw [hN35]
    calc (N : ℝ) * (N : ℝ) ^ (-((2 : ℝ) / 5)) ≤ (N : ℝ) * ((τ / 24) * (2 * C2) / (Nat.factorial r : ℝ)) :=
          mul_le_mul_of_nonneg_left (hA.trans (min_le_left _ _)) hN0.le
      _ = _ := by ring
  have h1' : (N : ℝ) ^ ((3 : ℝ) / 5) ≤ (τ / 32) * (N : ℝ) / (Nat.factorial r : ℝ) := by
    rw [hN35]
    calc (N : ℝ) * (N : ℝ) ^ (-((2 : ℝ) / 5)) ≤ (N : ℝ) * ((τ / 32) / (Nat.factorial r : ℝ)) :=
          mul_le_mul_of_nonneg_left (hA.trans (min_le_right _ _)) hN0.le
      _ = _ := by ring
  have h2 : (N : ℝ) * Real.log (N : ℝ) ^ (-(9 : ℝ)) ≤ (τ / 24) * (2 * C2) * (N : ℝ) / (Nat.factorial r : ℝ) := by
    calc _ ≤ (N : ℝ) * ((τ / 24) * (2 * C2) / (Nat.factorial r : ℝ)) := mul_le_mul_of_nonneg_left hB' hN0.le
      _ = _ := by ring
  have h3 : ((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(g_min / 16)) ≤
      (τ / 24) * (2 * C2) * (N : ℝ) / (Nat.factorial r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hC' (by positivity : 0 ≤ ((r : ℝ) + 1) * (N : ℝ))
    refine hmul.trans_eq ?_
    field_simp [show (r : ℝ) + 1 ≠ 0 by positivity, show (Nat.factorial r : ℝ) ≠ 0 by positivity]
  have h4 : ((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + g_min / 16)) ≤
      (τ / 32) * (N : ℝ) / (Nat.factorial r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hD' (by positivity : 0 ≤ ((r : ℝ) + 1) * (N : ℝ))
    refine hmul.trans_eq ?_
    field_simp [show (r : ℝ) + 1 ≠ 0 by positivity, show (Nat.factorial r : ℝ) ≠ 0 by positivity]
  have hsum1 : (N : ℝ) ^ ((3 : ℝ) / 5) + (N : ℝ) * Real.log (N : ℝ) ^ (-(9 : ℝ)) +
      ((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(g_min / 16)) ≤
      (τ / 8) * (2 * C2) * (N : ℝ) / (Nat.factorial r : ℝ) := by
    linarith [h1, h2, h3, show (τ / 24) * (2 * C2) * (N : ℝ) / (Nat.factorial r : ℝ) * 3 =
      (τ / 8) * (2 * C2) * (N : ℝ) / (Nat.factorial r : ℝ) by ring]
  have hsum2 : 2 * (((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + g_min / 16)) + (N : ℝ) ^ ((3 : ℝ) / 5)) ≤
      (τ / 8) * (N : ℝ) / (Nat.factorial r : ℝ) := by
    linarith [h1', h4, show 2 * ((τ / 32) * (N : ℝ) / (Nat.factorial r : ℝ) + (τ / 32) * (N : ℝ) / (Nat.factorial r : ℝ)) =
      (τ / 8) * (N : ℝ) / (Nat.factorial r : ℝ) by ring]
  exact ⟨hN10, hL2, hll1, hV, hNbig, hsum1, hsum2⟩

private theorem TmidM_Munion_close {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ0 : ∀ k < 7, θ k = 0) (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k)
    (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {ζ B δd η τ : ℝ} (hζlo : (1 : ℝ) / 2 ≤ ζ) (hζ1 : ζ < 1) (hB : 12 ≤ B)
    (hδ0 : 0 < δd) (hδhi : δd ≤ 1 / 200) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hτ : 0 < τ)
    (hB_T3 : ∀ k ∈ Finset.Icc 7 r, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ J ∈ chainsBlk θ B N k,
        ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ1 θ B ζ δd r N k J))‖) ≤
          (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 16)) ∧
      (∑ J ∈ chainsBlk θ B N k,
        ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ2 θ B ζ δd r N k J))‖) ≤
          (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 16)))
    (hSumTot : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ a' ∈ Munion θ B ζ δd r N, (1 : ℝ) / (Nat.totient a' : ℝ) -
        multinomGood r θ * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)| ≤
      (τ / 8) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      |TmidM η N (Munion θ B ζ δd r N) -
        (1 - 2 * η) * multinomGood r θ * Sval N * (N : ℝ) *
          (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)| ≤
        τ * Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) := by
  have hζ0 : 0 < ζ := by linarith
  obtain ⟨hG0, hG1⟩ := multinomGood_bounds hr hθ0 hθ_pos hθ_lt hθ_mono
  have hne : (Finset.Icc 7 r).Nonempty := ⟨7, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  let g_min : ℝ := (Finset.Icc 7 r).inf' hne (fun k => gapK k (θ k))
  have hg_pos : 0 < g_min := by
    rw [Finset.lt_inf'_iff]; intro k hk
    exact gapK_pos (Finset.mem_Icc.mp hk).1 (hθ_lt k hk)
  have hg_le : ∀ k ∈ Finset.Icc 7 r, g_min ≤ gapK k (θ k) := fun k hk => Finset.inf'_le _ hk
  -- Uniform N_T3 across all `k ∈ Icc 7 r`
  have hT3_all : ∃ N_T3 : ℕ, ∀ N : ℕ, N_T3 ≤ N → ∀ k ∈ Finset.Icc 7 r,
      (∑ J ∈ chainsBlk θ B N k, ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ1 θ B ζ δd r N k J))‖) ≤
        (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 16)) ∧
      (∑ J ∈ chainsBlk θ B N k, ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ2 θ B ζ δd r N k J))‖) ≤
        (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 16)) := by
    let fN : ℕ → ℕ := fun k => if hk : k ∈ Finset.Icc 7 r then Classical.choose (hB_T3 k hk) else 0
    refine ⟨(Finset.Icc 7 r).sup fN, fun N hN k hk => ?_⟩
    have hfk : fN k ≤ N := (Finset.le_sup (f := fN) hk).trans hN
    simp only [fN, dif_pos hk] at hfk
    exact Classical.choose_spec (hB_T3 k hk) N hfk
  obtain ⟨N_T3, hNT3⟩ := hT3_all
  obtain ⟨N_t1, hNt1⟩ := typeI_main_M hζ0 hζ1 hB r η hη hη4
  obtain ⟨N_p2, hNp2⟩ := phi2_eval_M hζ1 r η hη hη4
  obtain ⟨N_lk, hNlk⟩ := link_M hζ1 r η hη hη4
  obtain ⟨N_kp, hNkp⟩ := kappa_close_zeta hζ0 hζ1 (τ := min (1 / 2) (τ / (16 * (1 + τ / 8)))) (lt_min (by norm_num) (by positivity))
  obtain ⟨N_mu, hNmu⟩ := Munion_properties hr hθ_pos hθ_lt hθ_mono hB hζlo hζ1 hδ0 hδhi hη hη4
  obtain ⟨N_st, hNst⟩ := hSumTot
  obtain ⟨N_ev, hNev⟩ := eventually_atTop.mp (TmidM_err_ev r hη hτ hg_pos)
  let N₀ := max (max (max N_T3 N_t1) (max N_p2 N_lk)) (max (max N_kp N_mu) (max N_st N_ev))
  refine ⟨N₀, fun N hN hev => ?_⟩
  have hA := (le_max_left _ _).trans hN
  have hB' := (le_max_right _ _).trans hN
  obtain ⟨hN10, hL2, hll1, hV_gt, hNbig, hErr1, hErr2⟩ :=
    hNev N ((le_max_right N_st N_ev).trans ((le_max_right _ _).trans hB'))
  obtain ⟨hMGood, _, hFc1, hFc2, _, _⟩ :=
    hNmu N ((le_max_right N_kp N_mu).trans ((le_max_left _ _).trans hB'))
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hcard_Icc : ((Finset.Icc 7 r).card : ℝ) ≤ (r : ℝ) + 1 := by
    have : (Finset.Icc 7 r).card ≤ r + 1 := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hT3_1 : ‖KcSieveInterior.T3 ζ N (FcM η N (Munion θ B ζ δd r N) (KcSieveInterior.c1 N))‖ ≤
      ((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + g_min / 16)) := by
    have hfun : FcM η N (Munion θ B ζ δd r N) (KcSieveInterior.c1 N) =
        fun v => ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ chainsBlk θ B N k, FcJ B η N J (cJ1 θ B ζ δd r N k J) v :=
      funext hFc1
    rw [hfun, T3_sum]
    calc ‖∑ k ∈ Finset.Icc 7 r, KcSieveInterior.T3 ζ N (fun v => ∑ J ∈ chainsBlk θ B N k, FcJ B η N J (cJ1 θ B ζ δd r N k J) v)‖
        ≤ ∑ k ∈ Finset.Icc 7 r, ‖KcSieveInterior.T3 ζ N (fun v => ∑ J ∈ chainsBlk θ B N k, FcJ B η N J (cJ1 θ B ζ δd r N k J) v)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ chainsBlk θ B N k, ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ1 θ B ζ δd r N k J))‖ :=
          Finset.sum_le_sum fun k _ => by rw [T3_sum]; exact norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 7 r, (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + g_min / 16)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 := (hNT3 N ((le_max_left N_T3 N_t1).trans ((le_max_left _ _).trans hA)) k hk).1
          have h2 : Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 16)) ≤ Real.log (N : ℝ) ^ (-(1 + g_min / 16)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hg_le k hk])
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hN0.le)
      _ = ((Finset.Icc 7 r).card : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ (-(1 + g_min / 16))) := by simp
      _ ≤ ((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + g_min / 16)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
  have hT3_2 : ‖KcSieveInterior.T3 ζ N (FcM η N (Munion θ B ζ δd r N) (KcSieveInterior.c2 N))‖ ≤
      ((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + g_min / 16)) := by
    have hfun : FcM η N (Munion θ B ζ δd r N) (KcSieveInterior.c2 N) =
        fun v => ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ chainsBlk θ B N k, FcJ B η N J (cJ2 θ B ζ δd r N k J) v :=
      funext hFc2
    rw [hfun, T3_sum]
    calc ‖∑ k ∈ Finset.Icc 7 r, KcSieveInterior.T3 ζ N (fun v => ∑ J ∈ chainsBlk θ B N k, FcJ B η N J (cJ2 θ B ζ δd r N k J) v)‖
        ≤ ∑ k ∈ Finset.Icc 7 r, ‖KcSieveInterior.T3 ζ N (fun v => ∑ J ∈ chainsBlk θ B N k, FcJ B η N J (cJ2 θ B ζ δd r N k J) v)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 7 r, ∑ J ∈ chainsBlk θ B N k, ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ2 θ B ζ δd r N k J))‖ :=
          Finset.sum_le_sum fun k _ => by rw [T3_sum]; exact norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 7 r, (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + g_min / 16)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 := (hNT3 N ((le_max_left N_T3 N_t1).trans ((le_max_left _ _).trans hA)) k hk).2
          have h2 : Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 16)) ≤ Real.log (N : ℝ) ^ (-(1 / 2 + g_min / 16)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hg_le k hk])
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hN0.le)
      _ = ((Finset.Icc 7 r).card : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + g_min / 16))) := by simp
      _ ≤ ((r : ℝ) + 1) * (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + g_min / 16)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
  exact TmidM_alg_step hζ0 hζ1 hη hη4 hτ hG0 hG1 hN10 hev hL2 hll1 hV_gt
    (hNt1 N ((le_max_right N_T3 N_t1).trans ((le_max_left _ _).trans hA)) hev _ hMGood)
    hT3_1 hT3_2
    (hNp2 N ((le_max_left N_p2 N_lk).trans ((le_max_right _ _).trans hA)) hev _ hMGood)
    (hNlk N ((le_max_right N_p2 N_lk).trans ((le_max_right _ _).trans hA)) hev _ hMGood)
    (hNkp N ((le_max_left N_kp N_mu).trans ((le_max_left _ _).trans hB')) hev)
    (hNst N ((le_max_left N_st N_ev).trans ((le_max_right _ _).trans hB')))
    hErr1 hErr2 hNbig

/-! ### 3. Unweighting `TmidM` to `Mid.card` and inclusion into `piJb` -/

private theorem count_mid_bounds {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ0 : ∀ k < 7, θ k = 0) (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k)
    (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {ζ B δd η τ : ℝ} (hζlo : (1 : ℝ) / 2 ≤ ζ) (hζ1 : ζ < 1) (hB : 12 ≤ B)
    (hδ0 : 0 < δd) (hδhi : δd ≤ 1 / 200) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hτ : 0 < τ)
    (hB_T3 : ∀ k ∈ Finset.Icc 7 r, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ J ∈ chainsBlk θ B N k,
        ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ1 θ B ζ δd r N k J))‖) ≤
          (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 16)) ∧
      (∑ J ∈ chainsBlk θ B N k,
        ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ2 θ B ζ δd r N k J))‖) ≤
          (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 16)))
    (hSumTot : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ a' ∈ Munion θ B ζ δd r N, (1 : ℝ) / (Nat.totient a' : ℝ) -
        multinomGood r θ * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)| ≤
      (τ / 8) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let Mid := (Finset.range N).filter (fun p => p.Prime ∧
        KcSieveInterior.u0 η N ≤ p ∧ p ≤ KcSieveInterior.v0 η N ∧
        ∃ a' ∈ Munion θ B ζ δd r N, a' ∣ N - p ∧ ((N - p) / a').Prime)
      (Mid.card : ℝ) ≤ (piJb (r + 1) N : ℝ) ∧
      ((1 - 2 * η) * multinomGood r θ - τ) * Hval (r + 1) N ≤ (Mid.card : ℝ) ∧
      (Mid.card : ℝ) ≤ (((1 - 2 * η) * multinomGood r θ + τ) / (1 - 3 * δd)) * Hval (r + 1) N := by
  obtain ⟨N_tm, hTm⟩ := TmidM_Munion_close hr hθ0 hθ_pos hθ_lt hθ_mono hζlo hζ1 hB hδ0 hδhi hη hη4 hτ hB_T3 hSumTot
  obtain ⟨N_mu, hMu⟩ := Munion_properties hr hθ_pos hθ_lt hθ_mono hB hζlo hζ1 hδ0 hδhi hη hη4
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hN_tend : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have haux_ev : ∀ᶠ N : ℕ in atTop,
      10 ≤ N ∧ 2 ≤ Real.log (N : ℝ) ∧
      (N : ℝ) ^ ((1 : ℝ) / 2) < η * (N : ℝ) / (N : ℝ) ^ (2 * δd) ∧
      -Real.log η ≤ (δd / 2) * Real.log (N : ℝ) := by
    have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 - 2 * δd)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp hN_tend
    filter_upwards [eventually_ge_atTop (10 : ℕ), hlog.eventually (eventually_ge_atTop (2 : ℝ)),
      hpow.eventually (eventually_gt_atTop (1 / η)),
      hlog.eventually (eventually_ge_atTop (2 * (-Real.log η) / δd))] with N hN10 hL2 hgt hLη
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
    have h1 : (1 : ℝ) < η * (N : ℝ) ^ ((1 : ℝ) / 2 - 2 * δd) := by
      have := mul_lt_mul_of_pos_left hgt hη; rwa [mul_one_div_cancel hη.ne'] at this
    have hq_gt : (N : ℝ) ^ ((1 : ℝ) / 2) < η * (N : ℝ) / (N : ℝ) ^ (2 * δd) := by
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos hN0 _)]
      calc (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (2 * δd)
          = (N : ℝ) ^ ((1 : ℝ) / 2 + 2 * δd) * 1 := by rw [← Real.rpow_add hN0, mul_one]
        _ < (N : ℝ) ^ ((1 : ℝ) / 2 + 2 * δd) * (η * (N : ℝ) ^ ((1 : ℝ) / 2 - 2 * δd)) :=
            mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hN0 _)
        _ = η * ((N : ℝ) ^ ((1 : ℝ) / 2 + 2 * δd) * (N : ℝ) ^ ((1 : ℝ) / 2 - 2 * δd)) := by ring
        _ = η * (N : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
    have hLη' : -Real.log η ≤ (δd / 2) * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hLη (show 0 ≤ δd / 2 by positivity)
      have hrew : (δd / 2) * (2 * (-Real.log η) / δd) = -Real.log η := by field_simp [hδ0.ne']
      linarith
    exact ⟨hN10, hL2, hq_gt, hLη'⟩
  obtain ⟨N_aux, hAux⟩ := eventually_atTop.mp haux_ev
  refine ⟨max (max N_tm N_mu) N_aux, fun N hN hev => ?_⟩
  dsimp only
  have hTmN := hTm N ((le_max_left N_tm N_mu).trans ((le_max_left _ _).trans hN)) hev
  obtain ⟨hMGood, ha'_le2δ, _, _, hUniq, _⟩ := hMu N ((le_max_right N_tm N_mu).trans ((le_max_left _ _).trans hN))
  obtain ⟨hN10, hL2, hq_gt, hLη⟩ := hAux N ((le_max_right _ _).trans hN)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  set M := Munion θ B ζ δd r N
  set Mid := (Finset.range N).filter (fun p => p.Prime ∧
    KcSieveInterior.u0 η N ≤ p ∧ p ≤ KcSieveInterior.v0 η N ∧
    ∃ a' ∈ M, a' ∣ N - p ∧ ((N - p) / a').Prime)
  have hv_ltN : KcSieveInterior.v0 η N < N := by
    unfold KcSieveInterior.v0; rw [Nat.floor_lt (by nlinarith)]; nlinarith
  have hq_lb : ∀ p a' : ℕ, p ≤ KcSieveInterior.v0 η N → a' ∈ M → a' ∣ N - p →
      η * (N : ℝ) / (N : ℝ) ^ (2 * δd) ≤ (((N - p) / a' : ℕ) : ℝ) := by
    intro p a' hpv ha' hdvd
    have hp_le : (p : ℝ) ≤ (1 - η) * (N : ℝ) :=
      (by exact_mod_cast hpv : (p : ℝ) ≤ (KcSieveInterior.v0 η N : ℝ)).trans (Nat.floor_le (by nlinarith))
    have hNp_ge : η * (N : ℝ) ≤ ((N - p : ℕ) : ℝ) := by
      have hpN : p ≤ N := hpv.trans hv_ltN.le
      rw [Nat.cast_sub hpN]; linarith
    have ha'_pos : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast hMGood.pos a' ha'
    have hmul : (a' : ℝ) * (((N - p) / a' : ℕ) : ℝ) = ((N - p : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have hdiv_le : η * (N : ℝ) / (N : ℝ) ^ (2 * δd) ≤ ((N - p : ℕ) : ℝ) / (a' : ℝ) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hN0 _) ha'_pos]
      exact mul_le_mul hNp_ge (ha'_le2δ a' ha') ha'_pos.le (by positivity)
    exact hdiv_le.trans_eq (by rw [div_eq_iff ha'_pos.ne', mul_comm, hmul])
  -- 1. Inclusion `Mid ⊆ piJb_set`
  have hMid_sub : Mid.card ≤ piJb (r + 1) N := by
    unfold piJb; refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hpR, hpr, _, hpv, a', ha'M, hdvd, hqp⟩ := Finset.mem_filter.mp hp
    have hpN : p < N := Finset.mem_range.mp hpR
    have hq_big : (N : ℝ) ^ ((1 : ℝ) / 2) < (((N - p) / a' : ℕ) : ℝ) :=
      hq_gt.trans_le (hq_lb p a' hpv ha'M hdvd)
    have hcnt1 : 1 ≤ (M.filter (fun a => a ∣ N - p ∧ ((N - p) / a).Prime ∧
        (N : ℝ) ^ ((1 : ℝ) / 2) < (((N - p) / a : ℕ) : ℝ))).card :=
      Finset.card_pos.mpr ⟨a', Finset.mem_filter.mpr ⟨ha'M, hdvd, hqp, hq_big⟩⟩
    obtain ⟨hsq, hpf⟩ := (hUniq (N - p) (by omega) (Nat.sub_le N p)).2 hcnt1
    exact Finset.mem_filter.mpr ⟨hpR, hpr, hsq, hpf⟩
  -- 2. Weight sandwich: `(1 - 3 * δd) * L^2 * Mid.card ≤ TmidM η N M ≤ L^2 * Mid.card`
  have hTmid_eq : TmidM η N M = ∑ p ∈ Mid, ∑ a' ∈ M.filter (fun a' => a' ∣ N - p ∧ ((N - p) / a').Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a' : ℕ) : ℝ) := by
    unfold TmidM
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    have hMid_sub_Icc : Mid ⊆ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N) := fun p hp => by
      obtain ⟨_, _, hpu, hpv, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hpu, hpv⟩
    rw [← Finset.sum_subset hMid_sub_Icc]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2.1
      exact Finset.sum_congr rfl fun a' _ => by simp [hpr]
    · intro p hpI hpNotMid
      obtain ⟨hpu, hpv⟩ := Finset.mem_Icc.mp hpI
      refine Finset.sum_eq_zero fun a' ha' => ?_
      rw [if_neg]; intro ⟨hpr, hdvd, hqp⟩
      exact hpNotMid (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hpv hv_ltN),
        hpr, hpu, hpv, a', ha', hdvd, hqp⟩)
  have hinner : ∀ p ∈ Mid,
      (1 - 3 * δd) * Real.log (N : ℝ) ^ 2 ≤
        (∑ a' ∈ M.filter (fun a' => a' ∣ N - p ∧ ((N - p) / a').Prime),
          Real.log (p : ℝ) * Real.log (((N - p) / a' : ℕ) : ℝ)) ∧
      (∑ a' ∈ M.filter (fun a' => a' ∣ N - p ∧ ((N - p) / a').Prime),
        Real.log (p : ℝ) * Real.log (((N - p) / a' : ℕ) : ℝ)) ≤ Real.log (N : ℝ) ^ 2 := by
    intro p hp
    obtain ⟨hpR, hpr, hpu, hpv, a', ha'M, hdvd, hqp⟩ := Finset.mem_filter.mp hp
    have hpN : p < N := Finset.mem_range.mp hpR
    have hfilt_eq : M.filter (fun a => a ∣ N - p ∧ ((N - p) / a).Prime) = {a'} := by
      have hsub : M.filter (fun a => a ∣ N - p ∧ ((N - p) / a).Prime) ⊆
          M.filter (fun a => a ∣ N - p ∧ ((N - p) / a).Prime ∧
            (N : ℝ) ^ ((1 : ℝ) / 2) < (((N - p) / a : ℕ) : ℝ)) := fun a ha => by
        obtain ⟨haM, had, haq⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨haM, had, haq, hq_gt.trans_le (hq_lb p a hpv haM had)⟩
      have hle1 : (M.filter (fun a => a ∣ N - p ∧ ((N - p) / a).Prime)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (hUniq (N - p) (by omega) (Nat.sub_le N p)).1
      have hmem : a' ∈ M.filter (fun a => a ∣ N - p ∧ ((N - p) / a).Prime) :=
        Finset.mem_filter.mpr ⟨ha'M, hdvd, hqp⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (le_antisymm hle1 (Finset.card_pos.mpr ⟨a', hmem⟩))
      rw [hx] at hmem ⊢
      rw [Finset.mem_singleton.mp hmem]
    rw [hfilt_eq, Finset.sum_singleton]
    have hp_ge : η * (N : ℝ) ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hpu)
    have hlogp_lo : (1 - δd / 2) * Real.log (N : ℝ) ≤ Real.log (p : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hp_ge
      rw [Real.log_mul hη.ne' hN0.ne'] at h1; linarith
    have hlogp_hi : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hpN.le)
    have hlogq_lo : (1 - 5 * δd / 2) * Real.log (N : ℝ) ≤ Real.log (((N - p) / a' : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by positivity) (hq_lb p a' hpv ha'M hdvd)
      rw [Real.log_div (by positivity) (Real.rpow_pos_of_pos hN0 _).ne',
        Real.log_mul hη.ne' hN0.ne', Real.log_rpow hN0] at h1; linarith
    have hlogq_hi : Real.log (((N - p) / a' : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hqp.pos)
        (by exact_mod_cast ((Nat.div_le_self _ _).trans (Nat.sub_le N p)))
    constructor
    · calc (1 - 3 * δd) * Real.log (N : ℝ) ^ 2
          ≤ ((1 - δd / 2) * Real.log (N : ℝ)) * ((1 - 5 * δd / 2) * Real.log (N : ℝ)) := by
            nlinarith [sq_nonneg δd, sq_nonneg (Real.log (N : ℝ))]
        _ ≤ Real.log (p : ℝ) * Real.log (((N - p) / a' : ℕ) : ℝ) :=
            mul_le_mul hlogp_lo hlogq_lo (by nlinarith) (by nlinarith)
    · calc Real.log (p : ℝ) * Real.log (((N - p) / a' : ℕ) : ℝ)
          ≤ Real.log (N : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul hlogp_hi hlogq_hi (Real.log_natCast_nonneg _) hL0.le
        _ = Real.log (N : ℝ) ^ 2 := by ring
  have hSand_lo : (1 - 3 * δd) * Real.log (N : ℝ) ^ 2 * (Mid.card : ℝ) ≤ TmidM η N M := by
    rw [hTmid_eq]
    calc (1 - 3 * δd) * Real.log (N : ℝ) ^ 2 * (Mid.card : ℝ)
        = ∑ _p ∈ Mid, (1 - 3 * δd) * Real.log (N : ℝ) ^ 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p hp => (hinner p hp).1
  have hSand_hi : TmidM η N M ≤ Real.log (N : ℝ) ^ 2 * (Mid.card : ℝ) := by
    rw [hTmid_eq]
    calc _ ≤ ∑ _p ∈ Mid, Real.log (N : ℝ) ^ 2 := Finset.sum_le_sum fun p hp => (hinner p hp).2
      _ = Real.log (N : ℝ) ^ 2 * (Mid.card : ℝ) := by simp [mul_comm]
  have hHL2 : Hval (r + 1) N * Real.log (N : ℝ) ^ 2 =
      Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) := by
    unfold Hval; simp only [Nat.add_sub_cancel]
    have hL20 : Real.log (N : ℝ) ^ 2 ≠ 0 := by positivity
    have hf0 : (Nat.factorial r : ℝ) ≠ 0 := by positivity
    field_simp [hL20, hf0]
  obtain ⟨hTm_lo, hTm_hi⟩ := abs_le.mp hTmN
  have hLo : ((1 - 2 * η) * multinomGood r θ - τ) * Hval (r + 1) N ≤ (Mid.card : ℝ) := by
    have h1 : ((1 - 2 * η) * multinomGood r θ - τ) * (Hval (r + 1) N * Real.log (N : ℝ) ^ 2) ≤
        Real.log (N : ℝ) ^ 2 * (Mid.card : ℝ) := by
      rw [hHL2]
      have hrew : ((1 - 2 * η) * multinomGood r θ - τ) *
          (Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) =
          (1 - 2 * η) * multinomGood r θ * Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) -
          τ * Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) := by ring
      linarith
    exact le_of_mul_le_mul_right (by linarith) (pow_pos hL0 2)
  have hHi : (Mid.card : ℝ) ≤ (((1 - 2 * η) * multinomGood r θ + τ) / (1 - 3 * δd)) * Hval (r + 1) N := by
    have h1m3 : 0 < 1 - 3 * δd := by linarith
    have h1 : (1 - 3 * δd) * Real.log (N : ℝ) ^ 2 * (Mid.card : ℝ) ≤
        ((1 - 2 * η) * multinomGood r θ + τ) * (Hval (r + 1) N * Real.log (N : ℝ) ^ 2) := by
      rw [hHL2]
      have hrew : ((1 - 2 * η) * multinomGood r θ + τ) *
          (Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) =
          (1 - 2 * η) * multinomGood r θ * Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) +
          τ * Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) := by ring
      linarith
    have h2 : (1 - 3 * δd) * (Mid.card : ℝ) ≤ ((1 - 2 * η) * multinomGood r θ + τ) * Hval (r + 1) N :=
      le_of_mul_le_mul_right (by linarith) (pow_pos hL0 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ h1m3]; linarith
  exact ⟨by exact_mod_cast hMid_sub, hLo, hHi⟩

/-! ### 4. Main target theorem for all `j ≥ 1` -/

private theorem kc_omega_ge8_step {r N : ℕ} {θ : ℕ → ℝ} {B ζ δd η C_E ε : ℝ}
    (hε : 0 < ε) (hδhi : δd ≤ 1 / 200) (hδ_eps : δd ≤ ε / 128) (hη : 0 < η) (hηCE : C_E * η ≤ ε / 16)
    (hη32 : η ≤ ε / 32) (hG0 : 0 ≤ multinomGood r θ) (hG1 : multinomGood r θ ≤ 1)
    (hBG_sum : multinomBad r θ + multinomGood r θ = 1)
    (hδ_close : |multinomBad r θ - (1 - betaHat r)| ≤ ε / 16)
    (hll1 : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hMid_le_piJb : (((Finset.range N).filter (fun p => p.Prime ∧
      KcSieveInterior.u0 η N ≤ p ∧ p ≤ KcSieveInterior.v0 η N ∧
      ∃ a' ∈ Munion θ B ζ δd r N, a' ∣ N - p ∧ ((N - p) / a').Prime)).card : ℝ) ≤ (piJb (r + 1) N : ℝ))
    (hMid_lo : ((1 - 2 * η) * multinomGood r θ - ε / 32) * Hval (r + 1) N ≤
      (((Finset.range N).filter (fun p => p.Prime ∧
        KcSieveInterior.u0 η N ≤ p ∧ p ≤ KcSieveInterior.v0 η N ∧
        ∃ a' ∈ Munion θ B ζ δd r N, a' ∣ N - p ∧ ((N - p) / a').Prime)).card : ℝ))
    (hMid_hi : (((Finset.range N).filter (fun p => p.Prime ∧
        KcSieveInterior.u0 η N ≤ p ∧ p ≤ KcSieveInterior.v0 η N ∧
        ∃ a' ∈ Munion θ B ζ δd r N, a' ∣ N - p ∧ ((N - p) / a').Prime)).card : ℝ) ≤
      (((1 - 2 * η) * multinomGood r θ + ε / 32) / (1 - 3 * δd)) * Hval (r + 1) N)
    (hEdge_le : (((Finset.range N).filter (fun p => p.Prime ∧
        (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧
        ∃ a' ∈ Munion θ B ζ δd r N, a' ∣ N - p ∧ ((N - p) / a').Prime)).card : ℝ) ≤
      C_E * η * Hval (r + 1) N)
    (hBad_le : (((Finset.range N).filter (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) = r + 1 ∧
        ∀ a' ∈ Munion θ B ζ δd r N, ¬ (a' ∣ N - p ∧ ((N - p) / a').Prime ∧
          (N : ℝ) ^ ((1 : ℝ) / 2) < (((N - p) / a' : ℕ) : ℝ)))).card : ℝ) ≤
      (4 * multinomBad r θ + ε / 8) * Hval (r + 1) N) :
    (betaHat r - ε) * Hval (r + 1) N ≤ (piJb (r + 1) N : ℝ) ∧
    (piJb (r + 1) N : ℝ) ≤ (piJ (r + 1) N : ℝ) ∧
    (piJ (r + 1) N : ℝ) ≤ (4 - 3 * betaHat r + ε) * Hval (r + 1) N := by
  have hHnn : 0 ≤ Hval (r + 1) N := by
    unfold Hval; simp only [Nat.add_sub_cancel]; have := Sval_pos N; positivity
  have hbh_lo : betaHat r - ε ≤ (1 - 2 * η) * multinomGood r θ - ε / 32 := by
    have hmb_hi := (abs_le.mp hδ_close).2
    have hG_ge : betaHat r - ε / 16 ≤ multinomGood r θ := by linarith
    have h2ηG : 2 * η * multinomGood r θ ≤ 2 * η := by nlinarith
    linarith
  have hMid_const : ((1 - 2 * η) * multinomGood r θ + ε / 32) / (1 - 3 * δd) ≤ multinomGood r θ + ε / 8 := by
    have h1m3 : 0 < 1 - 3 * δd := by linarith
    rw [div_le_iff₀ h1m3]
    have h1 : 3 * δd * multinomGood r θ ≤ 3 * ε / 128 := by nlinarith
    have h2 : (3 / 8) * δd * ε ≤ (3 / 1600) * ε := by nlinarith
    nlinarith
  have hUp_const : (multinomGood r θ + ε / 8) + C_E * η + (4 * multinomBad r θ + ε / 8) ≤
      4 - 3 * betaHat r + ε := by
    have hmb_hi := (abs_le.mp hδ_close).2
    linarith
  set M := Munion θ B ζ δd r N
  set Mid := (Finset.range N).filter (fun p => p.Prime ∧
    KcSieveInterior.u0 η N ≤ p ∧ p ≤ KcSieveInterior.v0 η N ∧
    ∃ a' ∈ M, a' ∣ N - p ∧ ((N - p) / a').Prime)
  set Edge := (Finset.range N).filter (fun p => p.Prime ∧
    (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧
    ∃ a' ∈ M, a' ∣ N - p ∧ ((N - p) / a').Prime)
  set Bad := (Finset.range N).filter (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) = r + 1 ∧
    ∀ a' ∈ M, ¬ (a' ∣ N - p ∧ ((N - p) / a').Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < (((N - p) / a' : ℕ) : ℝ)))
  have hpiJ_le_sum : (piJ (r + 1) N : ℝ) ≤ (Mid.card : ℝ) + (Edge.card : ℝ) + (Bad.card : ℝ) := by
    have hsub : (Finset.range N).filter (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) = r + 1) ⊆
        (Mid ∪ Edge) ∪ Bad := fun p hp => by
      obtain ⟨hpR, hpr, hcf⟩ := Finset.mem_filter.mp hp
      by_cases hbad : ∀ a' ∈ M, ¬ (a' ∣ N - p ∧ ((N - p) / a').Prime ∧
          (N : ℝ) ^ ((1 : ℝ) / 2) < (((N - p) / a' : ℕ) : ℝ))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpR, hpr, hcf, hbad⟩)
      · push Not at hbad
        obtain ⟨a', ha'M, hdvd, hqp, _⟩ := hbad
        by_cases hwin : KcSieveInterior.u0 η N ≤ p ∧ p ≤ KcSieveInterior.v0 η N
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hpR, hpr, hwin.1, hwin.2, a', ha'M, hdvd, hqp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hpR, hpr, by omega, a', ha'M, hdvd, hqp⟩))
    have hnat : piJ (r + 1) N ≤ Mid.card + Edge.card + Bad.card := by
      unfold piJ
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hnat
  refine ⟨?_, Nat.cast_le.mpr (piJb_le_piJ (r + 1) N), ?_⟩
  · exact (mul_le_mul_of_nonneg_right hbh_lo hHnn).trans (hMid_lo.trans hMid_le_piJb)
  · have hMid_u : (Mid.card : ℝ) ≤ (multinomGood r θ + ε / 8) * Hval (r + 1) N :=
      hMid_hi.trans (mul_le_mul_of_nonneg_right hMid_const hHnn)
    have hSum_u : (Mid.card : ℝ) + (Edge.card : ℝ) + (Bad.card : ℝ) ≤
        ((multinomGood r θ + ε / 8) + C_E * η + (4 * multinomBad r θ + ε / 8)) * Hval (r + 1) N := by
      linarith only [hMid_u, hEdge_le, hBad_le]
    exact hpiJ_le_sum.trans (hSum_u.trans (mul_le_mul_of_nonneg_right hUp_const hHnn))

theorem kc_omega_target_betahat_core {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (betaHat (j - 1) - ε) * Hval j N ≤ (piJb j N : ℝ) ∧
      (piJb j N : ℝ) ≤ (piJ j N : ℝ) ∧
      (piJ j N : ℝ) ≤ (4 - 3 * betaHat (j - 1) + ε) * Hval j N := by
  by_cases hj7 : j ≤ 7
  · -- Case `1 ≤ j ≤ 7`: `betaHat (j - 1) = 0`, upper bound from `piJ_upper_le_seven`
    have hbh0 : betaHat (j - 1) = 0 := betaHat_eq_zero_of_le_six (by omega)
    obtain ⟨N_up, hUp⟩ := piJ_upper_le_seven hj hj7 hε
    have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N_ll, hNll⟩ := eventually_atTop.mp (hll.eventually (eventually_ge_atTop (1 : ℝ)))
    refine ⟨max N_up (max N_ll 10), fun N hN hev => ?_⟩
    have hll1 := hNll N ((le_max_left N_ll 10).trans ((le_max_right _ _).trans hN))
    have hHnn : 0 ≤ Hval j N := by
      unfold Hval; have := Sval_pos N; positivity
    rw [hbh0]
    refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (piJb j N)],
      Nat.cast_le.mpr (piJb_le_piJ j N), ?_⟩
    have hup := hUp N ((le_max_left _ _).trans hN) hev
    linarith
  · -- Case `8 ≤ j`: full nested-multiplier Vaughan + Type I/II + edge + two-linear-sieve assembly
    let r := j - 1
    have hr : 7 ≤ r := by omega
    have hj_eq : j = r + 1 := by omega
    rw [hj_eq, Nat.add_sub_cancel]
    -- 1. Perturb `gamma` to `θ = thetaPert δ`
    obtain ⟨δ, hδ_pos, hδ_lt, hδ_close⟩ := exists_perturbed_theta hr (τ := ε / 16) (by positivity)
    let θ : ℕ → ℝ := thetaPert δ
    have hθ0 : ∀ k < 7, θ k = 0 := fun k hk => by
      dsimp [θ, thetaPert]; rw [if_neg (by omega)]
    have hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k := fun k hk => by
      have hk7 := (Finset.mem_Icc.mp hk).1
      dsimp [θ, thetaPert]; rw [if_pos hk7]
      have h7 : gamma 7 = 1 / 18 := by unfold gamma; norm_num
      have hle := gamma_mono hk7
      linarith
    have hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k := fun k hk => by
      dsimp [θ, thetaPert]; rw [if_pos (Finset.mem_Icc.mp hk).1]; linarith
    have hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1) := fun k hk => by
      have hk7 := (Finset.mem_Icc.mp hk).1
      dsimp [θ, thetaPert]; rw [if_pos hk7, if_pos (by omega : 7 ≤ k + 1)]
      linarith [gamma_mono (Nat.le_succ k)]
    obtain ⟨hG0, hG1⟩ := multinomGood_bounds hr hθ0 hθ_pos hθ_lt hθ_mono
    have hBG_sum := multinomBad_add_multinomGood r θ (hθ0 0 (by norm_num))
    -- 2. Pick `ζ` close enough to `1` for totient sum, bad sieve, and all `1 - etaK k (θ k)`
    obtain ⟨ζ₁, hζ₁lo, hζ₁lt, hTot_all⟩ :=
      sum_inv_totient_Munion_close hr hθ0 hθ_pos hθ_lt hθ_mono (τ := (ε / 32) / 8) (by positivity)
    obtain ⟨ζ₂, _, hζ₂lt, hBad_all⟩ :=
      piJ_upper_bad hr hθ0 hθ_pos hθ_lt hθ_mono hε
    have hne : (Finset.Icc 7 r).Nonempty := ⟨7, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
    let ζ_eta : ℝ := (Finset.Icc 7 r).sup' hne (fun k => 1 - etaK k (θ k))
    have hζ_eta_lt : ζ_eta < 1 := by
      rw [Finset.sup'_lt_iff]; intro k hk
      have hgap := gapK_pos (Finset.mem_Icc.mp hk).1 (hθ_lt k hk)
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast show 0 < k by have := (Finset.mem_Icc.mp hk).1; omega
      have heta : 0 < etaK k (θ k) := by unfold etaK; positivity
      linarith
    let ζ_lo : ℝ := max (max ζ₁ ζ₂) ζ_eta
    have hζ_lo_lt : ζ_lo < 1 := max_lt (max_lt hζ₁lt hζ₂lt) hζ_eta_lt
    let ζ : ℝ := (ζ_lo + 1) / 2
    have hζ_ge1 : ζ₁ ≤ ζ := by have := (le_max_left ζ₁ ζ₂).trans (le_max_left _ ζ_eta); dsimp only [ζ, ζ_lo] at *; linarith
    have hζ_ge2 : ζ₂ ≤ ζ := by have := (le_max_right ζ₁ ζ₂).trans (le_max_left _ ζ_eta); dsimp only [ζ, ζ_lo] at *; linarith
    have hζlo : (1 : ℝ) / 2 ≤ ζ := hζ₁lo.trans hζ_ge1
    have hζ1 : ζ < 1 := by dsimp only [ζ]; linarith
    have hζ_eta_le : ∀ k ∈ Finset.Icc 7 r, 1 - etaK k (θ k) ≤ ζ := fun k hk => by
      have := (Finset.le_sup' (f := fun k => 1 - etaK k (θ k)) hk).trans (le_max_right (max ζ₁ ζ₂) ζ_eta)
      dsimp only [ζ, ζ_lo] at *; linarith
    -- 3. Pick `δd` and `B` (after `ζ`!)
    let δd : ℝ := min (1 / 200) (ε / 128)
    have hδ0 : 0 < δd := lt_min (by norm_num) (by positivity)
    have hδhi : δd ≤ 1 / 200 := min_le_left _ _
    have hδ_eps : δd ≤ ε / 128 := min_le_right _ _
    have hexB : ∀ k ∈ Finset.Icc 7 r, ∃ Bk_min : ℝ, 12 ≤ Bk_min ∧ ∀ B : ℝ, Bk_min ≤ B →
        ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (∑ J ∈ chainsBlk θ B N k, ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ1 θ B ζ δd r N k J))‖) ≤
            (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 16)) ∧
          (∑ J ∈ chainsBlk θ B N k, ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ2 θ B ζ δd r N k J))‖) ≤
            (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 16)) := fun k hk =>
      exists_B_typeII_chains (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
        (hθ_pos k hk) (hθ_lt k hk) (hζ_eta_le k hk) hζ1
    let fB : ℕ → ℝ := fun k => if hk : k ∈ Finset.Icc 7 r then Classical.choose (hexB k hk) else 12
    let B : ℝ := max 12 ((Finset.Icc 7 r).sup' hne fB)
    have hB : 12 ≤ B := le_max_left _ _
    -- 4. Pick `C_E` (independent of `η`) and then `η`
    obtain ⟨C_E, hCE, hEdge_all⟩ := edge_count_Munion_le hr hθ_pos hθ_lt hθ_mono hB hζlo hζ1 hδ0 hδhi
    let η : ℝ := min (1 / 4) (min (ε / (16 * C_E)) (ε / 32))
    have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hη4 : η ≤ 1 / 4 := min_le_left _ _
    have hηCE : C_E * η ≤ ε / 16 := by
      have h1 : η ≤ ε / (16 * C_E) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 hCE.le
      rwa [show C_E * (ε / (16 * C_E)) = ε / 16 by field_simp [hCE.ne']] at h2
    have hη32 : η ≤ ε / 32 := (min_le_right _ _).trans (min_le_right _ _)
    -- 5. Gather `N_mid`, `N_edge`, `N_bad`, `N_ll`
    have hB_T3 : ∀ k ∈ Finset.Icc 7 r, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (∑ J ∈ chainsBlk θ B N k, ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ1 θ B ζ δd r N k J))‖) ≤
          (N : ℝ) * Real.log (N : ℝ) ^ (-(1 + gapK k (θ k) / 16)) ∧
        (∑ J ∈ chainsBlk θ B N k, ‖KcSieveInterior.T3 ζ N (FcJ B η N J (cJ2 θ B ζ δd r N k J))‖) ≤
          (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 + gapK k (θ k) / 16)) := fun k hk => by
      have hfk : fB k ≤ B := (Finset.le_sup' (f := fB) hk).trans (le_max_right _ _)
      simp only [fB, dif_pos hk] at hfk
      exact (Classical.choose_spec (hexB k hk)).2 B hfk η hη hη4
    obtain ⟨N_mid, hMid⟩ := count_mid_bounds hr hθ0 hθ_pos hθ_lt hθ_mono hζlo hζ1 hB hδ0 hδhi hη hη4
      (τ := ε / 32) (by positivity) hB_T3 (hTot_all ζ hζ_ge1 hζ1 B δd hB hδ0 hδhi)
    obtain ⟨N_edge, hEdge⟩ := hEdge_all η hη hη4
    obtain ⟨N_bad, hBad⟩ := hBad_all ζ hζ_ge2 hζ1 B δd hB hδ0 hδhi
    have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N_ll, hNll⟩ := eventually_atTop.mp (hll.eventually (eventually_ge_atTop (1 : ℝ)))
    -- 6. Final combination for all even `N ≥ N₀`
    refine ⟨max (max N_mid N_edge) (max N_bad N_ll), fun N hN hev => ?_⟩
    obtain ⟨hMid_le_piJb, hMid_lo, hMid_hi⟩ :=
      hMid N ((le_max_left N_mid N_edge).trans ((le_max_left _ _).trans hN)) hev
    exact kc_omega_ge8_step hε hδhi hδ_eps hη hηCE hη32 hG0 hG1 hBG_sum hδ_close
      (hNll N ((le_max_right N_bad N_ll).trans ((le_max_right _ _).trans hN)))
      hMid_le_piJb hMid_lo hMid_hi
      (hEdge N ((le_max_right N_mid N_edge).trans ((le_max_left _ _).trans hN)) hev)
      (hBad N ((le_max_left N_bad N_ll).trans ((le_max_right _ _).trans hN)) hev)

end

end KcOmegaBH

theorem Conjectures.Goldbach.KcOmegaTargetBetahat : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    let gamma : ℕ → ℝ := fun k => if 7 ≤ k then ((k:ℝ)-6)/(2*(k:ℝ)+4) else 0
    let betaHat : ℕ → ℝ := fun n => 1 - ((Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1:ℝ)) (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t+1), (Nat.choose (t+1) i : ℝ) * (gamma (n - (t+1) + i))^i * phi (t+1-i)) n) n)
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
    ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (betaHat (j-1) - ε) * H j N ≤ (piJb j N : ℝ) ∧ (piJb j N : ℝ) ≤ (piJ j N : ℝ) ∧
      (piJ j N : ℝ) ≤ (4 - 3 * betaHat (j-1) + ε) * H j N) := by
  dsimp only
  intro _ j hj ε hε
  exact KcOmegaBH.kc_omega_target_betahat_core hj hε
