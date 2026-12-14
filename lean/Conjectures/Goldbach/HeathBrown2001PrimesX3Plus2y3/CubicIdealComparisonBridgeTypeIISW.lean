import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeTypeII

/-!
# Ideal Comparison Bridge (Part 2B): Arbitrary Log-Power Type II Bound in the Siegel-Walfisz Regime

Instantiates `CubicTypeIIBilinearMaster.typeII_prim_bilinear_master_le` with growing
thresholds `Q0 = ceil((log N + 1)^A_Q)` and `K = ceil((log N + 1)^A_K)` in the balanced
Heath-Brown Type II regime `G in [N^(1/3 + tau), N^(1/2 - tau)]`, `B in [N / (4*G), 4*N / G]`.

Under short-box sum and mod-`d` (`2 <= d <= Q0`) discrepancy bounds of size
`G^3 / (log N + 1)^A_D`, `norm_typeII_sw_hb_regime` yields an arbitrary logarithmic
saving `(log N + 1)^(-E)` on each dyadic block, overcoming the `Theta(log N)` dyadic
summation loss when assembling the full Type II range.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators
open scoped Classical

noncomputable section

/-- Explicit exponent tuple `(A_K, A_Q, A_D)` for a target log-power saving `E`. -/
def swTypeIIExpK (E : ℕ) : ℕ := 2 * E + 2
def swTypeIIExpQ (E : ℕ) : ℕ := 4 * E + 6
def swTypeIIExpD (E : ℕ) : ℕ := 3 * swTypeIIExpK E + 4 * swTypeIIExpQ E + E + 4

private lemma card_t2ShortBoxIdx_le (K : ℕ) :
    ((t2ShortBoxIdx K).card : ℝ) ≤ (K : ℝ) ^ 3 := by
  unfold t2ShortBoxIdx
  rw [Finset.card_product, Finset.card_product, Finset.card_range]
  push_cast
  ring_nf
  exact le_rfl

private lemma eta_const_mul_le {C_tau : ℝ} {AQ : ℕ} {c : ℝ} (hc : c ≤ 10 ^ 18) :
    c * (1 / (10 ^ 18 * (1 + C_tau ^ 2) * ((AQ : ℝ) + 10))) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ 1 + C_tau ^ 2 := by nlinarith
  have h2 : (10 : ℝ) ≤ (AQ : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) AQ]
  have hden : (0 : ℝ) < 10 ^ 18 * (1 + C_tau ^ 2) * ((AQ : ℝ) + 10) := by positivity
  rw [mul_one_div, div_le_one hden]
  have hprod : (10 ^ 18 : ℝ) ≤ 10 ^ 18 * (1 + C_tau ^ 2) * ((AQ : ℝ) + 10) := by nlinarith
  linarith

private lemma eta_tau_mul_le {C_tau : ℝ} {AQ : ℕ} {c : ℝ} (hc : c ≤ 10 ^ 18) :
    c * (1 + C_tau ^ 2) * (1 / (10 ^ 18 * (1 + C_tau ^ 2) * ((AQ : ℝ) + 10))) ≤ 1 := by
  have h1 : (0 : ℝ) < 1 + C_tau ^ 2 := by positivity
  have h2 : (10 : ℝ) ≤ (AQ : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) AQ]
  have hden : (0 : ℝ) < 10 ^ 18 * (1 + C_tau ^ 2) * ((AQ : ℝ) + 10) := by positivity
  rw [mul_one_div, div_le_one hden]
  nlinarith

private lemma half_sq_le_sq_of_le_two {G G0 : ℝ} (hG : 0 ≤ G) (h : G ≤ 2 * G0) :
    G ^ 2 / 4 ≤ G0 ^ 2 := by
  nlinarith

private lemma real_sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hsq : Real.sqrt (x + y) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  nlinarith [Real.sqrt_nonneg (x + y), Real.sqrt_nonneg x, Real.sqrt_nonneg y]

private lemma sq_le_sq_of_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Siegel-Walfisz Regime Type II Master Bound with Arbitrary Log-Power Saving**:
    For every `tau in (0, 1/12)` and every target log-power saving `E >= 1`, there exists
    `N0 >= 16` such that for all `N >= N0`, balanced dyadic `(B, G, G0)` in the Heath-Brown
    regime `N^(1/3 + tau) <= G <= N^(1/2 - tau)`, `N / (4*G) <= B <= 4*N / G`, and any
    primitive `U subset [-B, B]^3`, `V subset [-G, G]^3` with `G0 <= vec3InfNorm b <= G`,
    if `f` has short-box sums and mod-`d` (`2 <= d <= Q0`) discrepancies bounded by
    `G^3 / (log N + 1)^(swTypeIIExpD E)`, then the bilinear Type II sum saves `(log N + 1)^(-E)`. -/
theorem norm_typeII_sw_hb_regime
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 12) (E : ℕ) (hE : 1 ≤ E) :
    ∃ N0 : ℕ, 16 ≤ N0 ∧
      ∀ (N B G G0 : ℕ),
        N0 ≤ N → 1 ≤ B → 1 ≤ G0 → G0 ≤ G → G ≤ 2 * G0 →
        (N : ℝ) ^ ((1 : ℝ) / 3 + τ) ≤ (G : ℝ) →
        (G : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - τ) →
        (N : ℝ) / (4 * (G : ℝ)) ≤ (B : ℝ) →
        (B : ℝ) ≤ 4 * (N : ℝ) / (G : ℝ) →
        ∀ (U V : Finset Vec3Z) (c f : Vec3Z → ℂ) {Mf : ℝ},
          (∀ a ∈ U, isPrimitive3 a) → (∀ a ∈ U, vec3InfNorm a ≤ B) →
          (∀ b ∈ V, isPrimitive3 b) → (∀ b ∈ V, vec3InfNorm b ≤ G) →
          (∀ b ∈ V, G0 ≤ vec3InfNorm b) →
          0 ≤ Mf → (∀ b ∈ V, ‖f b‖ ≤ Mf) →
          let L : ℝ := Real.log (N : ℝ) + 1
          let K : ℕ := ⌈L ^ swTypeIIExpK E⌉₊
          let Q0 : ℕ := ⌈L ^ swTypeIIExpQ E⌉₊
          let h : ℕ := 2 * G / K + 1
          let DeltaBox : ℝ := (G : ℝ) ^ 3 / L ^ swTypeIIExpD E
          (∀ idx ∈ t2ShortBoxIdx K,
            ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖ ≤ DeltaBox) →
          (∀ idx ∈ t2ShortBoxIdx K,
            ∀ d ∈ Finset.Icc 2 Q0,
            ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
              ‖∑ b ∈ (t2ShortBox3 G h idx V).filter (fun b =>
                  (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
                  (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
                  (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ DeltaBox) →
          ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ≤
            (1 / L ^ E) *
              (Real.sqrt ((B : ℝ) * (G : ℝ)) * Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) *
                 Real.sqrt (∑ b ∈ V, ‖f b‖ ^ 2) +
               (Mf + 1) * Real.sqrt ((B : ℝ) * (G : ℝ)) * Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) *
                 (G : ℝ) ^ ((3 : ℝ) / 2)) := by
  set AK : ℕ := swTypeIIExpK E
  set AQ : ℕ := swTypeIIExpQ E
  set AD : ℕ := swTypeIIExpD E
  obtain ⟨C_div, hCdiv_pos, hCdiv⟩ := exists_divisor_card_le_rpow (ε := τ / 16) (by positivity)
  set C_tau : ℝ := C_div * (2 : ℝ) ^ (τ / 16)
  have hCtau_pos : 0 < C_tau := by positivity
  set Pbig : ℕ := 4 * AQ + 4 * AK + 4 * E + 20
  have hlim_pow : Tendsto (fun N : ℕ => (Real.log (N : ℝ) + 1) ^ Pbig / (N : ℝ) ^ (τ / 8))
      atTop (nhds 0) :=
    tendsto_log_add_one_pow_div_rpow_zero (α := τ / 8) (by positivity) Pbig
  have hlim_third : Tendsto (fun N : ℕ => (Real.log (N : ℝ) + 1) ^ AK / (N : ℝ) ^ ((1 : ℝ) / 3))
      atTop (nhds 0) :=
    tendsto_log_add_one_pow_div_rpow_zero (α := 1 / 3) (by norm_num) AK
  set η : ℝ := 1 / (10 ^ 18 * (1 + C_tau ^ 2) * ((AQ : ℝ) + 10))
  have hη_pos : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_pow) η hη_pos
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_third) (1 / 10 : ℝ) (by norm_num)
  set N₃ : ℕ := ⌈Real.exp (10 ^ 9 * ((AQ : ℝ) + 10))⌉₊ + 1
  set N0 : ℕ := max (max N₁ N₂) (max N₃ 16)
  refine ⟨N0, le_trans (le_max_right N₃ 16) (le_max_right _ _), ?_⟩
  intro N B G G0 hN hB hG0 hG0_le hG_le2 hG_lo hG_hi hB_lo hB_hi
    U V c f Mf hU_prim hU_box hV_prim hV_box hV_norm hMf hf
  intro L K Q0 h DeltaBox hbox_sum hdisc
  have hN16 : 16 ≤ N := le_trans (le_max_right N₃ 16) (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hG0pos : (0 : ℝ) < (G0 : ℝ) := by exact_mod_cast hG0
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (le_trans hG0 hG0_le)
  have hG_le2R : (G : ℝ) ≤ 2 * (G0 : ℝ) := by exact_mod_cast hG_le2
  have hL_ge : 10 ^ 9 * ((AQ : ℝ) + 10) ≤ L := by
    have h1 : Real.exp (10 ^ 9 * ((AQ : ℝ) + 10)) ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp (10 ^ 9 * ((AQ : ℝ) + 10)))
      have hNge : ⌈Real.exp (10 ^ 9 * ((AQ : ℝ) + 10))⌉₊ ≤ N :=
        le_trans (Nat.le_succ _)
          (le_trans (le_max_left N₃ 16) (le_trans (le_max_right _ _) hN))
      exact le_trans hceil (by exact_mod_cast hNge)
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at hlog
    dsimp only [L]
    linarith
  have hL_ge10 : (10 ^ 9 : ℝ) ≤ L := by
    have hAQ_nn : (0 : ℝ) ≤ (AQ : ℝ) := by positivity
    have h10 : (1 : ℝ) ≤ (AQ : ℝ) + 10 := by linarith
    calc (10 ^ 9 : ℝ) = 10 ^ 9 * 1 := by ring
      _ ≤ 10 ^ 9 * ((AQ : ℝ) + 10) := mul_le_mul_of_nonneg_left h10 (by norm_num)
      _ ≤ L := hL_ge
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hsmall_pow : L ^ Pbig / (N : ℝ) ^ (τ / 8) < η := by
    have h1 := hN₁ N (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hN)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  have hsmall_third : L ^ AK / (N : ℝ) ^ ((1 : ℝ) / 3) < 1 / 10 := by
    have h1 := hN₂ N (le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hN)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  have hpow_le : ∀ m : ℕ, m ≤ Pbig → L ^ m / (N : ℝ) ^ (τ / 8) ≤ η := by
    intro m hm
    have hLm : L ^ m ≤ L ^ Pbig := pow_le_pow_right₀ hL_ge1 hm
    exact le_trans (div_le_div_of_nonneg_right hLm (by positivity)) hsmall_pow.le
  have hN_tau8_ge : 1 / η ≤ (N : ℝ) ^ (τ / 8) := by
    have h0 := hpow_le 0 (Nat.zero_le _)
    rw [pow_zero] at h0
    rw [div_le_iff₀ hη_pos]
    have hmul := (div_le_iff₀ (show (0 : ℝ) < (N : ℝ) ^ (τ / 8) by positivity)).mp h0
    linarith
  -- Key B, G, N ratios.
  have hBG_lo : (N : ℝ) / 4 ≤ (B : ℝ) * (G : ℝ) := by
    have := mul_le_mul_of_nonneg_right hB_lo hGpos.le
    rwa [div_mul_eq_mul_div, show (N : ℝ) * (G : ℝ) / (4 * (G : ℝ)) = (N : ℝ) / 4 by
      field_simp [hGpos.ne']] at this
  have hBG_hi : (B : ℝ) * (G : ℝ) ≤ 4 * (N : ℝ) := by
    have := mul_le_mul_of_nonneg_right hB_hi hGpos.le
    rwa [div_mul_cancel₀ _ hGpos.ne'] at this
  have hG2_div_B_lo : (N : ℝ) ^ (3 * τ) / 4 ≤ (G : ℝ) ^ 2 / (B : ℝ) := by
    have hG3 : (N : ℝ) ^ (1 + 3 * τ) ≤ (G : ℝ) ^ 3 := by
      have := Real.rpow_le_rpow (by positivity) hG_lo (by norm_num : (0 : ℝ) ≤ (3 : ℕ))
      rw [← Real.rpow_mul hNpos.le, Real.rpow_natCast] at this
      have hexp : ((1 : ℝ) / 3 + τ) * ((3 : ℕ) : ℝ) = 1 + 3 * τ := by push_cast; ring
      rwa [hexp] at this
    have hN3t : (N : ℝ) * (N : ℝ) ^ (3 * τ) = (N : ℝ) ^ (1 + 3 * τ) := by
      rw [Real.rpow_add hNpos, Real.rpow_one]
    rw [div_le_div_iff₀ (by norm_num) hBpos]
    calc (N : ℝ) ^ (3 * τ) * (B : ℝ)
        = ((N : ℝ) ^ (3 * τ) * ((B : ℝ) * (G : ℝ))) / (G : ℝ) := by field_simp [hGpos.ne']
      _ ≤ ((N : ℝ) ^ (3 * τ) * (4 * (N : ℝ))) / (G : ℝ) := by gcongr
      _ = 4 * (N : ℝ) ^ (1 + 3 * τ) / (G : ℝ) := by rw [← hN3t]; ring
      _ ≤ 4 * (G : ℝ) ^ 3 / (G : ℝ) := by gcongr
      _ = (G : ℝ) ^ 2 * 4 := by field_simp [hGpos.ne']
  have hG_div_B_hi : (G : ℝ) / (B : ℝ) ≤ 4 * (N : ℝ) ^ (-(2 * τ)) := by
    have hG2 : (G : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 - 2 * τ) := by
      have := Real.rpow_le_rpow hGpos.le hG_hi (by norm_num : (0 : ℝ) ≤ (2 : ℕ))
      rw [← Real.rpow_mul hNpos.le, Real.rpow_natCast] at this
      have hexp : ((1 : ℝ) / 2 - τ) * ((2 : ℕ) : ℝ) = 1 - 2 * τ := by push_cast; ring
      rwa [hexp] at this
    have hNsub : (N : ℝ) ^ (1 - 2 * τ) / (N : ℝ) = (N : ℝ) ^ (-(2 * τ)) := by
      rw [show (1 : ℝ) - 2 * τ = 1 + -(2 * τ) by ring, Real.rpow_add hNpos, Real.rpow_one]
      field_simp [hNpos.ne']
    rw [div_le_iff₀ hBpos]
    calc (G : ℝ) = (G : ℝ) ^ 2 / (G : ℝ) := by field_simp [hGpos.ne']
      _ ≤ (N : ℝ) ^ (1 - 2 * τ) / (G : ℝ) := by gcongr
      _ = 4 * ((N : ℝ) ^ (1 - 2 * τ) / (N : ℝ)) * ((N : ℝ) / (4 * (G : ℝ))) := by
          field_simp [hNpos.ne', hGpos.ne']
      _ ≤ 4 * (N : ℝ) ^ (-(2 * τ)) * (B : ℝ) := by rw [hNsub]; gcongr
  have hB_div_G2_hi : (B : ℝ) / (G : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ (-(3 * τ)) := by
    have h1 : (N : ℝ) ^ (3 * τ) / 4 ≤ (G : ℝ) ^ 2 / (B : ℝ) := hG2_div_B_lo
    have hinv : (B : ℝ) / (G : ℝ) ^ 2 ≤ 4 / (N : ℝ) ^ (3 * τ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := (div_le_div_iff₀ (by norm_num) hBpos).mp h1
      linarith
    calc (B : ℝ) / (G : ℝ) ^ 2 ≤ 4 / (N : ℝ) ^ (3 * τ) := hinv
      _ = 4 * ((N : ℝ) ^ (3 * τ))⁻¹ := div_eq_mul_inv _ _
      _ = 4 * (N : ℝ) ^ (-(3 * τ)) := by rw [Real.rpow_neg hNpos.le]
  have hN_ge_pow : ∀ a b : ℝ, a ≤ b → (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hNge1 hab
  have hN_neg_le_tau8 : ∀ a : ℝ, τ / 8 ≤ a → (N : ℝ) ^ (-a) ≤ (N : ℝ) ^ (-(τ / 8)) :=
    fun a ha => hN_ge_pow (-a) (-(τ / 8)) (by linarith)
  -- Bounds on K, Q0, h.
  have hK_lo : L ^ AK ≤ (K : ℝ) := Nat.le_ceil _
  have hK_hi : (K : ℝ) ≤ 2 * L ^ AK := by
    have h1 : (K : ℝ) < L ^ AK + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ L ^ AK := one_le_pow₀ hL_ge1
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_lo
  have hK_le_G : (K : ℝ) ≤ (G : ℝ) := by
    have hG3 : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (G : ℝ) :=
      le_trans (hN_ge_pow ((1 : ℝ) / 3) ((1 : ℝ) / 3 + τ) (by linarith)) hG_lo
    have h1 : L ^ AK ≤ (1 / 10 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
      ((div_lt_iff₀ (show (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) by positivity)).mp hsmall_third).le
    calc (K : ℝ) ≤ 2 * L ^ AK := hK_hi
      _ ≤ 2 * ((1 / 10 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by linarith
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by nlinarith [Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 3)]
      _ ≤ (G : ℝ) := hG3
  have hQ0_lo : L ^ AQ ≤ (Q0 : ℝ) := Nat.le_ceil _
  have hQ0_hi : (Q0 : ℝ) ≤ 2 * L ^ AQ := by
    have h1 : (Q0 : ℝ) < L ^ AQ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ L ^ AQ := one_le_pow₀ hL_ge1
    linarith
  have hQ0_ge1 : 1 ≤ Q0 := by
    have : (1 : ℝ) ≤ (Q0 : ℝ) := le_trans (one_le_pow₀ hL_ge1) hQ0_lo
    exact_mod_cast this
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0_ge1
  have hh_ge1 : 1 ≤ h := Nat.succ_le_succ (Nat.zero_le _)
  have hcov : 2 * G < K * h := by
    dsimp only [h]
    have hK_nat : 1 ≤ K := by
      have : (1 : ℝ) ≤ (K : ℝ) := le_trans (one_le_pow₀ hL_ge1) hK_lo
      exact_mod_cast this
    have hmod := Nat.mod_lt (2 * G) hK_nat
    have hdiv := Nat.div_add_mod (2 * G) K
    nlinarith
  have hh_hi : (h : ℝ) ≤ 3 * (G : ℝ) / (K : ℝ) := by
    have hdiv : ((2 * G / K : ℕ) : ℝ) ≤ 2 * (G : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos]
      exact_mod_cast Nat.div_mul_le_self (2 * G) K
    have h1 : (1 : ℝ) ≤ (G : ℝ) / (K : ℝ) := (one_le_div hK_pos).mpr hK_le_G
    have h2 : 2 * (G : ℝ) / (K : ℝ) + (G : ℝ) / (K : ℝ) = 3 * (G : ℝ) / (K : ℝ) := by ring
    dsimp only [h]
    push_cast
    linarith
  have h2h1_hi : ((2 * h + 1 : ℕ) : ℝ) ≤ 7 * (G : ℝ) / (K : ℝ) := by
    have h1 : (1 : ℝ) ≤ (G : ℝ) / (K : ℝ) := (one_le_div hK_pos).mpr hK_le_G
    have hmul : 2 * (h : ℝ) ≤ 6 * ((G : ℝ) / (K : ℝ)) := by
      have : 3 * (G : ℝ) / (K : ℝ) = 3 * ((G : ℝ) / (K : ℝ)) := by ring
      linarith
    have h7 : 7 * (G : ℝ) / (K : ℝ) = 7 * ((G : ℝ) / (K : ℝ)) := by ring
    push_cast
    linarith
  -- Choose D1 and D2.
  set D1r : ℝ := (G : ℝ) ^ 2 / ((B : ℝ) * L ^ (2 * E + 2))
  set D2r : ℝ := ((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 4)
  set D1 : ℕ := ⌊D1r⌋₊
  set D2 : ℕ := ⌊D2r⌋₊
  have hD1r_ge_2Q0 : 2 * (Q0 : ℝ) ≤ D1r := by
    have h1 : (N : ℝ) ^ (3 * τ) / (4 * L ^ (2 * E + 2)) ≤ D1r := by
      dsimp only [D1r]
      rw [show (G : ℝ) ^ 2 / ((B : ℝ) * L ^ (2 * E + 2)) =
          ((G : ℝ) ^ 2 / (B : ℝ)) / L ^ (2 * E + 2) by ring]
      calc (N : ℝ) ^ (3 * τ) / (4 * L ^ (2 * E + 2))
          = ((N : ℝ) ^ (3 * τ) / 4) / L ^ (2 * E + 2) := by ring
        _ ≤ ((G : ℝ) ^ 2 / (B : ℝ)) / L ^ (2 * E + 2) := by gcongr
    have hpow : L ^ (AQ + 2 * E + 2) / (N : ℝ) ^ (τ / 8) ≤ η :=
      hpow_le (AQ + 2 * E + 2) (by dsimp only [Pbig]; omega)
    have hN3t : (N : ℝ) ^ (τ / 8) ≤ (N : ℝ) ^ (3 * τ) := hN_ge_pow (τ / 8) (3 * τ) (by linarith)
    have hLmul : 16 * L ^ (AQ + 2 * E + 2) ≤ (N : ℝ) ^ (3 * τ) := by
      have hη_le : 16 * η ≤ 1 := eta_const_mul_le (by norm_num)
      have h2 := (div_le_iff₀ (show (0 : ℝ) < (N : ℝ) ^ (τ / 8) by positivity)).mp hpow
      calc 16 * L ^ (AQ + 2 * E + 2) ≤ 16 * (η * (N : ℝ) ^ (τ / 8)) := by linarith
        _ = (16 * η) * (N : ℝ) ^ (τ / 8) := by ring
        _ ≤ 1 * (N : ℝ) ^ (τ / 8) := mul_le_mul_of_nonneg_right hη_le (by positivity)
        _ ≤ (N : ℝ) ^ (3 * τ) := by linarith
    have hQ0_4 : 2 * (Q0 : ℝ) ≤ 4 * L ^ AQ := by linarith
    have hdiv_le : 4 * L ^ AQ ≤ (N : ℝ) ^ (3 * τ) / (4 * L ^ (2 * E + 2)) := by
      rw [le_div_iff₀ (by positivity)]
      have hexp : L ^ AQ * L ^ (2 * E + 2) = L ^ (AQ + 2 * E + 2) := by
        rw [← pow_add, add_assoc]
      calc 4 * L ^ AQ * (4 * L ^ (2 * E + 2))
          = 16 * (L ^ AQ * L ^ (2 * E + 2)) := by ring
        _ = 16 * L ^ (AQ + 2 * E + 2) := by rw [hexp]
        _ ≤ (N : ℝ) ^ (3 * τ) := hLmul
    linarith
  have hQ0D1 : Q0 ≤ D1 := by
    have h1 : (Q0 : ℝ) ≤ D1r := by linarith
    exact Nat.le_floor h1
  have hD1_ge1 : 1 ≤ D1 := le_trans hQ0_ge1 hQ0D1
  have hD1_pos : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1_ge1
  have hD1_hi : (D1 : ℝ) ≤ D1r := Nat.floor_le (by positivity)
  have hD1_lo : D1r / 2 ≤ (D1 : ℝ) := by
    have hlt := Nat.lt_floor_add_one D1r
    have hQ01 : (1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0_ge1
    have hge2 : 2 ≤ D1r := by linarith
    linarith
  have hD12 : D1 ≤ D2 := by
    apply Nat.floor_mono
    dsimp only [D1r, D2r]
    have h1 : 1 ≤ L ^ (2 * E + 2) := one_le_pow₀ hL_ge1
    have h2 : 1 ≤ (N : ℝ) ^ (τ / 4) := Real.one_le_rpow hNge1 (by positivity)
    calc (G : ℝ) ^ 2 / ((B : ℝ) * L ^ (2 * E + 2))
        ≤ (G : ℝ) ^ 2 / ((B : ℝ) * 1) := by gcongr
      _ = (G : ℝ) ^ 2 / (B : ℝ) := by rw [mul_one]
      _ ≤ ((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 4) :=
          le_mul_of_one_le_right (by positivity) h2
  have hD2_ge1 : 1 ≤ D2 := le_trans hD1_ge1 hD12
  have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast hD2_ge1
  have hD2_hi : (D2 : ℝ) ≤ D2r := Nat.floor_le (by positivity)
  have hD2_lo : D2r / 2 ≤ (D2 : ℝ) := by
    have hlt := Nat.lt_floor_add_one D2r
    have hQ01 : (1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0_ge1
    have hge2 : 2 ≤ D2r := by
      have h1 : D1r ≤ D2r := by
        dsimp only [D1r, D2r]
        have h1' : 1 ≤ L ^ (2 * E + 2) := one_le_pow₀ hL_ge1
        have h2' : 1 ≤ (N : ℝ) ^ (τ / 4) := Real.one_le_rpow hNge1 (by positivity)
        calc (G : ℝ) ^ 2 / ((B : ℝ) * L ^ (2 * E + 2))
            ≤ (G : ℝ) ^ 2 / ((B : ℝ) * 1) := by gcongr
          _ = (G : ℝ) ^ 2 / (B : ℝ) := by rw [mul_one]
          _ ≤ ((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 4) :=
              le_mul_of_one_le_right (by positivity) h2'
      linarith
    linarith
  -- Divisor bound on [1, 2*G^2].
  set tauMaxV : ℝ := C_tau * (N : ℝ) ^ (τ / 16)
  have htauV_nn : 0 ≤ tauMaxV := by positivity
  have htauV_le : ∀ m ∈ Finset.Icc 1 (2 * G ^ 2), (m.divisors.card : ℝ) ≤ tauMaxV := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : (m : ℝ) ≤ 2 * (G : ℝ) ^ 2 := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    have hG2_le_N : (G : ℝ) ^ 2 ≤ (N : ℝ) := by
      have h1 : (G : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 - 2 * τ) := by
        have := Real.rpow_le_rpow hGpos.le hG_hi (by norm_num : (0 : ℝ) ≤ (2 : ℕ))
        rw [← Real.rpow_mul hNpos.le, Real.rpow_natCast] at this
        have hexp : ((1 : ℝ) / 2 - τ) * ((2 : ℕ) : ℝ) = 1 - 2 * τ := by push_cast; ring
        rwa [hexp] at this
      exact le_trans h1 (le_trans (hN_ge_pow (1 - 2 * τ) 1 (by linarith)) (by rw [Real.rpow_one]))
    calc (m.divisors.card : ℝ) ≤ C_div * (m : ℝ) ^ (τ / 16) := hCdiv m hm1
      _ ≤ C_div * (2 * (N : ℝ)) ^ (τ / 16) := by
          gcongr; linarith
      _ = C_tau * (N : ℝ) ^ (τ / 16) := by
          rw [Real.mul_rpow (by norm_num) hNpos.le]; dsimp only [C_tau]; ring
  have htau_sq : 1 + tauMaxV ^ 2 ≤ (1 + C_tau ^ 2) * (N : ℝ) ^ (τ / 8) := by
    have hsq : tauMaxV ^ 2 = C_tau ^ 2 * (N : ℝ) ^ (τ / 8) := by
      dsimp only [tauMaxV]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (τ / 16)) 2, ← Real.rpow_mul hNpos.le]
      congr 1; push_cast; ring
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (τ / 8) := Real.one_le_rpow hNge1 (by positivity)
    rw [hsq]
    have hmul : 1 * (N : ℝ) ^ (τ / 8) + C_tau ^ 2 * (N : ℝ) ^ (τ / 8) =
        (1 + C_tau ^ 2) * (N : ℝ) ^ (τ / 8) := by ring
    linarith
  -- Invoke the master Type II bilinear bound.
  have hmaster := typeII_prim_bilinear_master_le U V hB hU_prim hU_box hV_prim hV_box
    hG0 hG0_le hV_norm hQ0_ge1 hD1_ge1 hQ0D1 hD12 hh_ge1 hcov c f hMf hf
    htauV_nn htauV_le (by positivity : 0 ≤ DeltaBox) hdisc
  -- Useful ratio bounds for the 9 terms.
  have hB_div_G0 : (B : ℝ) / (G0 : ℝ) ≤ 2 * (B : ℝ) / (G : ℝ) := by
    rw [div_le_div_iff₀ hG0pos hGpos]
    calc (B : ℝ) * (G : ℝ) ≤ (B : ℝ) * (2 * (G0 : ℝ)) := mul_le_mul_of_nonneg_left hG_le2R hBpos.le
      _ = 2 * (B : ℝ) * (G0 : ℝ) := by ring
  have h1_le_BG_div_G : 1 ≤ (B : ℝ) / (G : ℝ) := by
    have hG2_le : (G : ℝ) ^ 2 ≤ (N : ℝ) / 4 := by
      have h1 : (G : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 - 2 * τ) := by
        have := Real.rpow_le_rpow hGpos.le hG_hi (by norm_num : (0 : ℝ) ≤ (2 : ℕ))
        rw [← Real.rpow_mul hNpos.le, Real.rpow_natCast] at this
        have hexp : ((1 : ℝ) / 2 - τ) * ((2 : ℕ) : ℝ) = 1 - 2 * τ := by push_cast; ring
        rwa [hexp] at this
      have h4 : 4 ≤ (N : ℝ) ^ (2 * τ) := by
        have h1' : (4 : ℝ) ≤ 1 / η := by
          have hle : 4 * η ≤ 1 := eta_const_mul_le (by norm_num)
          rw [le_div_iff₀ hη_pos]; exact hle
        exact le_trans (le_trans h1' hN_tau8_ge) (hN_ge_pow (τ / 8) (2 * τ) (by linarith))
      have hdiv : (N : ℝ) ^ (1 - 2 * τ) ≤ (N : ℝ) / 4 := by
        rw [le_div_iff₀ (by norm_num)]
        calc (N : ℝ) ^ (1 - 2 * τ) * 4 ≤ (N : ℝ) ^ (1 - 2 * τ) * (N : ℝ) ^ (2 * τ) := by gcongr
          _ = (N : ℝ) ^ ((1 - 2 * τ) + 2 * τ) := (Real.rpow_add hNpos _ _).symm
          _ = (N : ℝ) := by ring_nf; exact Real.rpow_one _
      linarith
    rw [one_le_div hGpos]
    have hle : (G : ℝ) * (G : ℝ) ≤ (B : ℝ) * (G : ℝ) := by
      calc (G : ℝ) * (G : ℝ) = (G : ℝ) ^ 2 := (sq _).symm
        _ ≤ (N : ℝ) / 4 := hG2_le
        _ ≤ (B : ℝ) * (G : ℝ) := hBG_lo
    exact le_of_mul_le_mul_right hle hGpos
  have hG_le_B : (G : ℝ) ≤ (B : ℝ) := (one_le_div hGpos).mp h1_le_BG_div_G
  have hlogD2_le : Real.log (D2 : ℝ) + 1 ≤ 2 * L := by
    have hD2_le_N : (D2 : ℝ) ≤ 4 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (D2 : ℝ) ≤ D2r := hD2_hi
        _ = (G : ℝ) * ((G : ℝ) / (B : ℝ)) * (N : ℝ) ^ (τ / 4) := by dsimp only [D2r]; ring
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - τ) * (4 * (N : ℝ) ^ (-(2 * τ))) * (N : ℝ) ^ (τ / 4) := by
            gcongr
        _ = 4 * ((N : ℝ) ^ ((1 : ℝ) / 2 - τ) * (N : ℝ) ^ (-(2 * τ)) * (N : ℝ) ^ (τ / 4)) := by ring
        _ = 4 * (N : ℝ) ^ (((1 : ℝ) / 2 - τ) + -(2 * τ) + τ / 4) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        _ ≤ 4 * (N : ℝ) ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (hN_ge_pow _ _ (by linarith)) (by norm_num)
    have hlog4 : Real.log 4 ≤ 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 (by norm_num) (Real.exp_pos 1).le
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h2
        _ = 2 := Real.log_exp 2
    have hlog : Real.log (D2 : ℝ) ≤ Real.log 4 + (3 / 2 : ℝ) * Real.log (N : ℝ) := by
      calc Real.log (D2 : ℝ) ≤ Real.log (4 * (N : ℝ) ^ ((3 : ℝ) / 2)) :=
            Real.log_le_log hD2_pos hD2_le_N
        _ = Real.log 4 + Real.log ((N : ℝ) ^ ((3 : ℝ) / 2)) :=
            Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 4 + (3 / 2 : ℝ) * Real.log (N : ℝ) := by rw [Real.log_rpow hNpos]
    dsimp only [L] at hL_ge10 ⊢
    linarith
  have hlogD2_div_D1 : Real.log ((D2 : ℝ) / (D1 : ℝ)) ≤ 2 * L := by
    have h1 : (D2 : ℝ) / (D1 : ℝ) ≤ (D2 : ℝ) := div_le_self hD2_pos.le (by exact_mod_cast hD1_ge1)
    have h2 : Real.log ((D2 : ℝ) / (D1 : ℝ)) ≤ Real.log (D2 : ℝ) :=
      Real.log_le_log (by positivity) h1
    linarith
  have hlogQ0_le : Real.log (Q0 : ℝ) + 5 ≤ ((AQ : ℝ) + 6) * L := by
    have h1 : Real.log (Q0 : ℝ) ≤ Real.log (2 * L ^ AQ) := Real.log_le_log hQ0_pos hQ0_hi
    have h2 : Real.log (2 * L ^ AQ) = Real.log 2 + (AQ : ℝ) * Real.log L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) (by linarith)
        _ = 1 := Real.log_exp 1
    have hlogL : Real.log L ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith)
    have hAQ_nn : (0 : ℝ) ≤ (AQ : ℝ) := by positivity
    have hmul : (AQ : ℝ) * Real.log L ≤ (AQ : ℝ) * L := mul_le_mul_of_nonneg_left hlogL hAQ_nn
    have h6L : 6 ≤ 6 * L := by linarith
    have heq : (AQ : ℝ) * L + 6 * L = ((AQ : ℝ) + 6) * L := by ring
    linarith
  -- Bound the L2 coefficient of `∑ b ∈ V, ‖f b‖ ^ 2` by `(B * G) / (2 * L ^ (2 * E))`.
  set BG : ℝ := (B : ℝ) * (G : ℝ)
  have hBG_pos : 0 < BG := by positivity
  have hcoeff_1 : 2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) ≤
      BG / (20 * L ^ (2 * E)) := by
    have h1 : 4 * (B : ℝ) ^ 2 / (G0 : ℝ) ≤ 32 * BG * (N : ℝ) ^ (-(3 * τ)) := by
      calc 4 * (B : ℝ) ^ 2 / (G0 : ℝ)
          ≤ 8 * (B : ℝ) ^ 2 / (G : ℝ) := by
              rw [div_le_div_iff₀ hG0pos hGpos]
              calc 4 * (B : ℝ) ^ 2 * (G : ℝ) ≤ 4 * (B : ℝ) ^ 2 * (2 * (G0 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hG_le2R (by positivity)
                _ = 8 * (B : ℝ) ^ 2 * (G0 : ℝ) := by ring
        _ = 8 * BG * ((B : ℝ) / (G : ℝ) ^ 2) := by dsimp only [BG]; field_simp [hGpos.ne']
        _ ≤ 8 * BG * (4 * (N : ℝ) ^ (-(3 * τ))) := by gcongr
        _ = 32 * BG * (N : ℝ) ^ (-(3 * τ)) := by ring
    have h2 : 4 * (B : ℝ) + 1 ≤ 5 * BG * (N : ℝ) ^ (-(3 * τ)) := by
      have hG_ge : (N : ℝ) ^ (3 * τ) ≤ (G : ℝ) :=
        le_trans (hN_ge_pow (3 * τ) ((1 : ℝ) / 3 + τ) (by linarith)) hG_lo
      have hinv : 1 / (G : ℝ) ≤ (N : ℝ) ^ (-(3 * τ)) := by
        rw [Real.rpow_neg hNpos.le, ← one_div, one_div_le_one_div hGpos (by positivity)]
        exact hG_ge
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      calc 4 * (B : ℝ) + 1 ≤ 5 * (B : ℝ) := by linarith
        _ = 5 * BG * (1 / (G : ℝ)) := by dsimp only [BG]; field_simp [hGpos.ne']
        _ ≤ 5 * BG * (N : ℝ) ^ (-(3 * τ)) := by gcongr
    have h3 : (N : ℝ) ^ (-(3 * τ)) ≤ (N : ℝ) ^ (-(τ / 8)) := hN_neg_le_tau8 (3 * τ) (by linarith)
    have h4 : 74 * (L ^ (2 * E) / (N : ℝ) ^ (τ / 8)) ≤ 1 / 20 := by
      have hp := hpow_le (2 * E) (by dsimp only [Pbig]; omega)
      have hη2 : 74 * 20 * η ≤ 1 := eta_const_mul_le (by norm_num)
      linarith
    have h5 : 74 * (N : ℝ) ^ (-(τ / 8)) ≤ 1 / (20 * L ^ (2 * E)) := by
      rw [Real.rpow_neg hNpos.le, le_div_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ (show (0 : ℝ) < (N : ℝ) ^ (τ / 8) by positivity)).mp
        (show L ^ (2 * E) / (N : ℝ) ^ (τ / 8) ≤ 1 / (20 * 74) by linarith)
      calc 74 * ((N : ℝ) ^ (τ / 8))⁻¹ * (20 * L ^ (2 * E))
          = (74 * 20) * (L ^ (2 * E) / (N : ℝ) ^ (τ / 8)) := by ring
        _ ≤ 1 := by linarith
    calc 2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1)
        ≤ 2 * (32 * BG * (N : ℝ) ^ (-(3 * τ)) + 5 * BG * (N : ℝ) ^ (-(3 * τ))) := by linarith
      _ = BG * (74 * (N : ℝ) ^ (-(3 * τ))) := by ring
      _ ≤ BG * (74 * (N : ℝ) ^ (-(τ / 8))) := by gcongr
      _ ≤ BG * (1 / (20 * L ^ (2 * E))) := mul_le_mul_of_nonneg_left h5 hBG_pos.le
      _ = BG / (20 * L ^ (2 * E)) := by ring
  have hcoeff_2 : 2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) *
      (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 ≤ BG / (20 * L ^ (2 * E)) := by
    have hD1_le_G : (D1 : ℝ) ≤ (G : ℝ) := by
      calc (D1 : ℝ) ≤ D1r := hD1_hi
        _ = (G : ℝ) * ((G : ℝ) / (B : ℝ)) / L ^ (2 * E + 2) := by dsimp only [D1r]; ring
        _ ≤ (G : ℝ) * 1 / 1 := by
            gcongr
            · exact (div_le_one hBpos).mpr hG_le_B
            · exact one_le_pow₀ hL_ge1
        _ = (G : ℝ) := by ring
    have hsq : (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 ≤ 25 * ((B : ℝ) / (G : ℝ)) ^ 2 := by
      have h1 : 2 * (B : ℝ) / (G0 : ℝ) + 1 ≤ 5 * ((B : ℝ) / (G : ℝ)) := by
        have h2 : 2 * (B : ℝ) / (G0 : ℝ) ≤ 4 * ((B : ℝ) / (G : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left hB_div_G0 (by norm_num : (0 : ℝ) ≤ 2)
          have hL : 2 * ((B : ℝ) / (G0 : ℝ)) = 2 * (B : ℝ) / (G0 : ℝ) := by ring
          have hR : 2 * (2 * (B : ℝ) / (G : ℝ)) = 4 * ((B : ℝ) / (G : ℝ)) := by ring
          linarith
        linarith [h1_le_BG_div_G]
      have hnn : 0 ≤ 2 * (B : ℝ) / (G0 : ℝ) + 1 := by positivity
      calc (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2
          ≤ (5 * ((B : ℝ) / (G : ℝ))) ^ 2 := sq_le_sq' (by linarith) h1
        _ = 25 * ((B : ℝ) / (G : ℝ)) ^ 2 := by ring
    have hL2 : (3000 : ℝ) ≤ L ^ 2 := by
      calc (3000 : ℝ) ≤ (10 ^ 9 : ℝ) ^ 2 := by norm_num
        _ ≤ L ^ 2 := sq_le_sq_of_nonneg_le (by norm_num) hL_ge10
    calc 2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2
        ≤ 2 * (3 * (G : ℝ) * D1r) * (25 * ((B : ℝ) / (G : ℝ)) ^ 2) := by
            have hD1sq : (D1 : ℝ) ^ 2 ≤ (G : ℝ) * (D1 : ℝ) := by
              rw [sq]; exact mul_le_mul_of_nonneg_right hD1_le_G hD1_pos.le
            have hGD1 : (G : ℝ) * (D1 : ℝ) ≤ (G : ℝ) * D1r :=
              mul_le_mul_of_nonneg_left hD1_hi hGpos.le
            have h3 : 2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2 ≤ 3 * (G : ℝ) * D1r := by linarith
            exact mul_le_mul (by linarith) hsq (by positivity) (by positivity)
      _ = 150 * BG / (L ^ (2 * E) * L ^ 2) := by
            dsimp only [D1r, BG]; rw [pow_add]; field_simp [hBpos.ne', hGpos.ne', hL_pos.ne']; ring
      _ ≤ 150 * BG / (L ^ (2 * E) * 3000) := by gcongr
      _ = BG / (20 * L ^ (2 * E)) := by ring
  have hcoeff_3 : (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) ≤
      BG / (20 * L ^ (2 * E)) := by
    have h1 : 1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ)) ≤
        8192 * BG * (N : ℝ) ^ (-(τ / 4)) := by
      have hG0sq : (G : ℝ) ^ 2 / 4 ≤ (G0 : ℝ) ^ 2 := half_sq_le_sq_of_le_two hGpos.le hG_le2R
      have hden : ((G : ℝ) ^ 2 / 4) * (D2r / 2) ≤ (G0 : ℝ) ^ 2 * (D2 : ℝ) :=
        mul_le_mul hG0sq hD2_lo (by positivity) (by positivity)
      calc 1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))
          ≤ 1024 * (G : ℝ) ^ 5 / (((G : ℝ) ^ 2 / 4) * (D2r / 2)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 8192 * BG / (N : ℝ) ^ (τ / 4) := by
              dsimp only [D2r, BG]; field_simp [hGpos.ne', hBpos.ne',
                (show (N : ℝ) ^ (τ / 4) ≠ 0 by positivity)]; ring
        _ = 8192 * BG * (N : ℝ) ^ (-(τ / 4)) := by rw [Real.rpow_neg hNpos.le, div_eq_mul_inv]
    have hmul : (N : ℝ) ^ (τ / 8) * (N : ℝ) ^ (-(τ / 4)) = (N : ℝ) ^ (-(τ / 8)) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hpow := hpow_le (2 * E) (by dsimp only [Pbig]; omega)
    have hfinal : 8192 * (1 + C_tau ^ 2) * (N : ℝ) ^ (-(τ / 8)) ≤ 1 / (20 * L ^ (2 * E)) := by
      rw [Real.rpow_neg hNpos.le, le_div_iff₀ (by positivity)]
      have hη_le : 8192 * 20 * (1 + C_tau ^ 2) * η ≤ 1 := eta_tau_mul_le (by norm_num)
      calc 8192 * (1 + C_tau ^ 2) * ((N : ℝ) ^ (τ / 8))⁻¹ * (20 * L ^ (2 * E))
          = (8192 * 20 * (1 + C_tau ^ 2)) * (L ^ (2 * E) / (N : ℝ) ^ (τ / 8)) := by ring
        _ ≤ (8192 * 20 * (1 + C_tau ^ 2)) * η := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ 1 := hη_le
    calc (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ)))
        ≤ ((1 + C_tau ^ 2) * (N : ℝ) ^ (τ / 8)) * (8192 * BG * (N : ℝ) ^ (-(τ / 4))) :=
            mul_le_mul htau_sq h1 (by positivity) (by positivity)
      _ = BG * (8192 * (1 + C_tau ^ 2) * ((N : ℝ) ^ (τ / 8) * (N : ℝ) ^ (-(τ / 4)))) := by ring
      _ = BG * (8192 * (1 + C_tau ^ 2) * (N : ℝ) ^ (-(τ / 8))) := by rw [hmul]
      _ ≤ BG * (1 / (20 * L ^ (2 * E))) := mul_le_mul_of_nonneg_left hfinal hBG_pos.le
      _ = BG / (20 * L ^ (2 * E)) := by ring
  have h8Gh : ((8 * G * h : ℕ) : ℝ) ≤ 24 * (G : ℝ) ^ 2 / (K : ℝ) := by
    push_cast
    calc 8 * (G : ℝ) * (h : ℝ) ≤ 8 * (G : ℝ) * (3 * (G : ℝ) / (K : ℝ)) := by gcongr
      _ = 24 * (G : ℝ) ^ 2 / (K : ℝ) := by ring
  have hcoeff_4 : 2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
      8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
      4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) ≤ BG / (20 * L ^ (2 * E)) := by
    have h4a : 32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) ≤
        BG / (160 * L ^ (2 * E)) := by
      have hG0sq : (G : ℝ) ^ 2 / 4 ≤ (G0 : ℝ) ^ 2 := half_sq_le_sq_of_le_two hGpos.le hG_le2R
      have hden : ((G : ℝ) ^ 2 / 4) * (D1r / 2) ≤ (G0 : ℝ) ^ 2 * (D1 : ℝ) :=
        mul_le_mul hG0sq hD1_lo (by positivity) (by positivity)
      have hnum : ((8 * G * h : ℕ) : ℝ) ^ 2 ≤ 576 * (G : ℝ) ^ 4 / (K : ℝ) ^ 2 := by
        calc ((8 * G * h : ℕ) : ℝ) ^ 2 ≤ (24 * (G : ℝ) ^ 2 / (K : ℝ)) ^ 2 :=
              sq_le_sq' (by linarith [show (0 : ℝ) ≤ ((8 * G * h : ℕ) : ℝ) by positivity]) h8Gh
          _ = 576 * (G : ℝ) ^ 4 / (K : ℝ) ^ 2 := by ring
      have hK2 : L ^ (4 * E + 4) ≤ (K : ℝ) ^ 2 := by
        have h1 : L ^ AK ≤ (K : ℝ) := hK_lo
        calc L ^ (4 * E + 4) = (L ^ AK) ^ 2 := by dsimp only [AK, swTypeIIExpK]; rw [← pow_mul]; ring_nf
          _ ≤ (K : ℝ) ^ 2 := sq_le_sq' (by linarith [show (0 : ℝ) ≤ L ^ AK by positivity]) h1
      have hL2 : (150000 * 160 : ℝ) ≤ L ^ 2 := by
        calc (150000 * 160 : ℝ) ≤ (10 ^ 9 : ℝ) ^ 2 := by norm_num
          _ ≤ L ^ 2 := sq_le_sq_of_nonneg_le (by norm_num) hL_ge10
      calc 32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ))
          ≤ 32 * (G : ℝ) * (576 * (G : ℝ) ^ 4 / (K : ℝ) ^ 2) / (((G : ℝ) ^ 2 / 4) * (D1r / 2)) :=
              div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = 147456 * BG * L ^ (2 * E + 2) / (K : ℝ) ^ 2 := by
              dsimp only [D1r, BG]; field_simp [hGpos.ne', hBpos.ne', hK_pos.ne', hL_pos.ne']; ring
        _ ≤ 147456 * BG * L ^ (2 * E + 2) / L ^ (4 * E + 4) := by gcongr
        _ = 147456 * BG / (L ^ (2 * E) * L ^ 2) := by
              have : L ^ (4 * E + 4) = L ^ (2 * E + 2) * L ^ (2 * E) * L ^ 2 := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              rw [this]; field_simp [hL_pos.ne']
        _ ≤ 150000 * BG / (L ^ (2 * E) * (150000 * 160)) := by
              have h1 : 147456 * BG ≤ 150000 * BG := by linarith
              exact div_le_div₀ (by positivity) h1 (by positivity) (by gcongr)
        _ = BG / (160 * L ^ (2 * E)) := by ring
    have h4b : 8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) ≤
        BG / (160 * L ^ (2 * E)) := by
      have hG0sq : (G : ℝ) ^ 2 / 4 ≤ (G0 : ℝ) ^ 2 := half_sq_le_sq_of_le_two hGpos.le hG_le2R
      have hnum : ((8 * G * h : ℕ) : ℝ) ^ 2 ≤ 576 * (G : ℝ) ^ 4 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := le_trans (one_le_pow₀ hL_ge1) hK_lo
        calc ((8 * G * h : ℕ) : ℝ) ^ 2 ≤ (24 * (G : ℝ) ^ 2 / (K : ℝ)) ^ 2 :=
              sq_le_sq' (by linarith [show (0 : ℝ) ≤ ((8 * G * h : ℕ) : ℝ) by positivity]) h8Gh
          _ ≤ (24 * (G : ℝ) ^ 2 / 1) ^ 2 := by gcongr
          _ = 576 * (G : ℝ) ^ 4 := by ring
      have hlog_nn : 0 ≤ Real.log ((D2 : ℝ) / (D1 : ℝ)) :=
        Real.log_nonneg ((one_le_div hD1_pos).mpr (by exact_mod_cast hD12))
      have hG2_eq : (G : ℝ) ^ 2 = BG * ((G : ℝ) / (B : ℝ)) := by
        dsimp only [BG]; field_simp [hBpos.ne']
      have hpow := hpow_le (2 * E + 1) (by dsimp only [Pbig]; omega)
      have hN2t : (N : ℝ) ^ (-(2 * τ)) ≤ (N : ℝ) ^ (-(τ / 8)) := hN_neg_le_tau8 (2 * τ) (by linarith)
      have hfinal : 147456 * L * (N : ℝ) ^ (-(τ / 8)) ≤ 1 / (160 * L ^ (2 * E)) := by
        rw [Real.rpow_neg hNpos.le, le_div_iff₀ (by positivity)]
        have hη_le : 147456 * 160 * η ≤ 1 := eta_const_mul_le (by norm_num)
        calc 147456 * L * ((N : ℝ) ^ (τ / 8))⁻¹ * (160 * L ^ (2 * E))
            = (147456 * 160) * (L ^ (2 * E + 1) / (N : ℝ) ^ (τ / 8)) := by rw [pow_succ]; ring
          _ ≤ (147456 * 160) * η := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ 1 := hη_le
      calc 8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ))
          ≤ 8 * (576 * (G : ℝ) ^ 4) / ((G : ℝ) ^ 2 / 4) * (2 * L) := by
              refine mul_le_mul (div_le_div₀ (by positivity) (by gcongr) (by positivity) hG0sq)
                hlogD2_div_D1 hlog_nn (by positivity)
        _ = 36864 * (G : ℝ) ^ 2 * L := by field_simp [hGpos.ne']; ring
        _ = 36864 * BG * ((G : ℝ) / (B : ℝ)) * L := by rw [hG2_eq]; ring
        _ ≤ 36864 * BG * (4 * (N : ℝ) ^ (-(2 * τ))) * L := by gcongr
        _ = BG * (147456 * L * (N : ℝ) ^ (-(2 * τ))) := by ring
        _ ≤ BG * (147456 * L * (N : ℝ) ^ (-(τ / 8))) := by gcongr
        _ ≤ BG * (1 / (160 * L ^ (2 * E))) := mul_le_mul_of_nonneg_left hfinal hBG_pos.le
        _ = BG / (160 * L ^ (2 * E)) := by ring
    have h4c : 4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2 ≤ BG / (80 * L ^ (2 * E)) := by
      have hD2_le_G : (D2 : ℝ) ≤ 4 * (G : ℝ) * (N : ℝ) ^ (-(7 * τ / 4)) := by
        calc (D2 : ℝ) ≤ D2r := hD2_hi
          _ = (G : ℝ) * ((G : ℝ) / (B : ℝ)) * (N : ℝ) ^ (τ / 4) := by dsimp only [D2r]; ring
          _ ≤ (G : ℝ) * (4 * (N : ℝ) ^ (-(2 * τ))) * (N : ℝ) ^ (τ / 4) := by gcongr
          _ = 4 * (G : ℝ) * ((N : ℝ) ^ (-(2 * τ)) * (N : ℝ) ^ (τ / 4)) := by ring
          _ = 4 * (G : ℝ) * (N : ℝ) ^ (-(7 * τ / 4)) := by
                rw [← Real.rpow_add hNpos]; congr 2; ring
      have hN7_le1 : (N : ℝ) ^ (-(7 * τ / 4)) ≤ 1 := by
        rw [Real.rpow_neg hNpos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hNge1 (by positivity))
      have hD2_le_4G : (D2 : ℝ) ≤ 4 * (G : ℝ) := by
        calc (D2 : ℝ) ≤ 4 * (G : ℝ) * (N : ℝ) ^ (-(7 * τ / 4)) := hD2_le_G
          _ ≤ 4 * (G : ℝ) * 1 := mul_le_mul_of_nonneg_left hN7_le1 (by positivity)
          _ = 4 * (G : ℝ) := mul_one _
      have hG2_eq : (G : ℝ) ^ 2 = BG * ((G : ℝ) / (B : ℝ)) := by
        dsimp only [BG]; field_simp [hBpos.ne']
      have hpow := hpow_le (2 * E) (by dsimp only [Pbig]; omega)
      have hfinal : 192 * (N : ℝ) ^ (-(τ / 8)) ≤ 1 / (80 * L ^ (2 * E)) := by
        rw [Real.rpow_neg hNpos.le, le_div_iff₀ (by positivity)]
        have hη_le : 192 * 80 * η ≤ 1 := eta_const_mul_le (by norm_num)
        calc 192 * ((N : ℝ) ^ (τ / 8))⁻¹ * (80 * L ^ (2 * E))
            = (192 * 80) * (L ^ (2 * E) / (N : ℝ) ^ (τ / 8)) := by ring
          _ ≤ (192 * 80) * η := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ 1 := hη_le
      have hD2sq : 2 * (D2 : ℝ) ^ 2 ≤ 8 * (G : ℝ) * (D2 : ℝ) := by
        calc 2 * (D2 : ℝ) ^ 2 = (2 * (D2 : ℝ)) * (D2 : ℝ) := by ring
          _ ≤ (2 * (4 * (G : ℝ))) * (D2 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hD2_pos.le
          _ = 8 * (G : ℝ) * (D2 : ℝ) := by ring
      calc 4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2
          ≤ 12 * (G : ℝ) * (D2 : ℝ) := by linarith
        _ ≤ 12 * (G : ℝ) * (4 * (G : ℝ) * (N : ℝ) ^ (-(7 * τ / 4))) := by gcongr
        _ = 48 * (G : ℝ) ^ 2 * (N : ℝ) ^ (-(7 * τ / 4)) := by ring
        _ = 48 * BG * ((G : ℝ) / (B : ℝ)) * (N : ℝ) ^ (-(7 * τ / 4)) := by rw [hG2_eq]; ring
        _ ≤ 48 * BG * (4 * (N : ℝ) ^ (-(2 * τ))) * 1 := by
            gcongr
        _ = BG * (192 * (N : ℝ) ^ (-(2 * τ))) := by ring
        _ ≤ BG * (192 * (N : ℝ) ^ (-(τ / 8))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hN_neg_le_tau8 (2 * τ) (by linarith)) (by norm_num))
              hBG_pos.le
        _ ≤ BG * (1 / (80 * L ^ (2 * E))) := mul_le_mul_of_nonneg_left hfinal hBG_pos.le
        _ = BG / (80 * L ^ (2 * E)) := by ring
    have h4eq : 2 * (BG / (160 * L ^ (2 * E)) + BG / (160 * L ^ (2 * E)) + BG / (80 * L ^ (2 * E))) =
        BG / (20 * L ^ (2 * E)) := by ring
    linarith
  have hcoeff_5 : 2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
      ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
          Real.log ((D2 : ℝ) / (D1 : ℝ)) +
       (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) ≤
      BG / (20 * L ^ (2 * E)) := by
    have hpref : 2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) ≤ 10 := by
      have : (G : ℝ) / (G0 : ℝ) ≤ 2 := (div_le_iff₀ hG0pos).mpr (by linarith [hG_le2R])
      rw [mul_div_assoc]
      linarith
    have h5a : (24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
        Real.log ((D2 : ℝ) / (D1 : ℝ)) ≤ BG / (400 * L ^ (2 * E)) := by
      have h1 : 24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) ≤ 1152 * BG / (K : ℝ) := by
        calc 24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ)
            ≤ 24 * (B : ℝ) * (24 * (G : ℝ) ^ 2 / (K : ℝ)) / ((G : ℝ) / 2) :=
                div_le_div₀ (by positivity) (by gcongr) (by positivity) (by linarith)
          _ = 1152 * BG / (K : ℝ) := by dsimp only [BG]; field_simp [hGpos.ne', hK_pos.ne']; ring
      have h2 : 6 * ((8 * G * h : ℕ) : ℝ) ≤ 144 * BG / (K : ℝ) := by
        calc 6 * ((8 * G * h : ℕ) : ℝ) ≤ 6 * (24 * (G : ℝ) ^ 2 / (K : ℝ)) := by gcongr
          _ = 144 * ((G : ℝ) * (G : ℝ)) / (K : ℝ) := by ring
          _ ≤ 144 * ((B : ℝ) * (G : ℝ)) / (K : ℝ) := by gcongr
      have hlog_nn : 0 ≤ Real.log ((D2 : ℝ) / (D1 : ℝ)) :=
        Real.log_nonneg ((one_le_div hD1_pos).mpr (by exact_mod_cast hD12))
      have hL1 : (2600 * 400 : ℝ) ≤ L := by linarith
      calc (24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
            Real.log ((D2 : ℝ) / (D1 : ℝ))
          ≤ (1296 * BG / (K : ℝ)) * (2 * L) := by
              have hsum12 : 1152 * BG / (K : ℝ) + 144 * BG / (K : ℝ) = 1296 * BG / (K : ℝ) := by ring
              refine mul_le_mul (by linarith) hlogD2_div_D1 hlog_nn (by positivity)
        _ = 2592 * BG * L / (K : ℝ) := by ring
        _ ≤ 2592 * BG * L / L ^ AK := by gcongr
        _ = 2592 * BG / (L ^ (2 * E) * L) := by
              have : L ^ AK = L ^ (2 * E) * L * L := by
                dsimp only [AK, swTypeIIExpK]; rw [pow_add, pow_two]; ring
              rw [this]; field_simp [hL_pos.ne']
        _ ≤ 2600 * BG / (L ^ (2 * E) * (2600 * 400)) := by
              have hle1 : 2592 * BG ≤ 2600 * BG := by linarith
              exact div_le_div₀ (by positivity) hle1 (by positivity) (by gcongr)
        _ = BG / (400 * L ^ (2 * E)) := by ring
    have h5b : (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ) ≤
        BG / (400 * L ^ (2 * E)) := by
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hG01 : (1 : ℝ) ≤ (G0 : ℝ) := by exact_mod_cast hG0
      have h1 : 24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18 ≤ 66 * (B : ℝ) := by
        have : 24 * (B : ℝ) / (G0 : ℝ) ≤ 24 * (B : ℝ) := div_le_self (by positivity) hG01
        linarith
      have hG2_eq : (G : ℝ) ^ 2 = BG * ((G : ℝ) / (B : ℝ)) := by
        dsimp only [BG]; field_simp [hBpos.ne']
      have hpow := hpow_le (2 * E) (by dsimp only [Pbig]; omega)
      have hfinal : 264 * (N : ℝ) ^ (-(τ / 8)) ≤ 1 / (400 * L ^ (2 * E)) := by
        rw [Real.rpow_neg hNpos.le, le_div_iff₀ (by positivity)]
        have hη_le : 264 * 400 * η ≤ 1 := eta_const_mul_le (by norm_num)
        calc 264 * ((N : ℝ) ^ (τ / 8))⁻¹ * (400 * L ^ (2 * E))
            = (264 * 400) * (L ^ (2 * E) / (N : ℝ) ^ (τ / 8)) := by ring
          _ ≤ (264 * 400) * η := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ 1 := hη_le
      calc (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)
          ≤ 66 * (B : ℝ) * D2r := mul_le_mul h1 hD2_hi (by positivity) (by positivity)
        _ = 66 * (G : ℝ) ^ 2 * (N : ℝ) ^ (τ / 4) := by
              dsimp only [D2r]; field_simp [hBpos.ne']
        _ = 66 * BG * ((G : ℝ) / (B : ℝ)) * (N : ℝ) ^ (τ / 4) := by rw [hG2_eq]; ring
        _ ≤ 66 * BG * (4 * (N : ℝ) ^ (-(2 * τ))) * (N : ℝ) ^ (τ / 4) := by gcongr
        _ = BG * (264 * ((N : ℝ) ^ (-(2 * τ)) * (N : ℝ) ^ (τ / 4))) := by ring
        _ = BG * (264 * (N : ℝ) ^ (-(7 * τ / 4))) := by rw [← Real.rpow_add hNpos]; congr 3; ring
        _ ≤ BG * (264 * (N : ℝ) ^ (-(τ / 8))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hN_neg_le_tau8 (7 * τ / 4) (by linarith)) (by norm_num))
              hBG_pos.le
        _ ≤ BG * (1 / (400 * L ^ (2 * E))) := mul_le_mul_of_nonneg_left hfinal hBG_pos.le
        _ = BG / (400 * L ^ (2 * E)) := by ring
    calc 2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
          ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
              Real.log ((D2 : ℝ) / (D1 : ℝ)) +
           (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ))
        ≤ 10 * (BG / (400 * L ^ (2 * E)) + BG / (400 * L ^ (2 * E))) := by
            refine mul_le_mul hpref (by linarith) ?_ (by norm_num)
            have hlog_nn : 0 ≤ Real.log ((D2 : ℝ) / (D1 : ℝ)) :=
              Real.log_nonneg ((one_le_div hD1_pos).mpr (by exact_mod_cast hD12))
            positivity
      _ = BG / (20 * L ^ (2 * E)) := by ring
  have hcoeff_6 : 2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2 ≤
      BG / (20 * L ^ (2 * E)) := by
    unfold t2SharpLSFactorNoTau
    have hG3_div_D1 : (G : ℝ) ^ 3 / (D1 : ℝ) ≤ 2 * BG * L ^ (2 * E + 2) := by
      calc (G : ℝ) ^ 3 / (D1 : ℝ) ≤ (G : ℝ) ^ 3 / (D1r / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hD1_lo
        _ = 2 * BG * L ^ (2 * E + 2) := by
            dsimp only [D1r, BG]; field_simp [hGpos.ne', hBpos.ne', hL_pos.ne']
    have hD2_div_D1 : (D2 : ℝ) / (D1 : ℝ) ≤ 2 * L ^ (2 * E + 2) * (N : ℝ) ^ (τ / 4) := by
      calc (D2 : ℝ) / (D1 : ℝ) ≤ D2r / (D1r / 2) :=
            div_le_div₀ (by positivity) hD2_hi (by positivity) hD1_lo
        _ = 2 * L ^ (2 * E + 2) * (N : ℝ) ^ (τ / 4) := by
            dsimp only [D1r, D2r]; field_simp [hGpos.ne', hBpos.ne', hL_pos.ne']
    have h6a : ((K : ℝ) ^ 3) * (((2 * h + 1 : ℕ) : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) /
        ((Q0 : ℝ) * (D1 : ℝ))) ≤ BG / (2048000000 * L ^ (2 * E)) := by
      have hKh3 : (K : ℝ) ^ 3 * ((2 * h + 1 : ℕ) : ℝ) ^ 3 ≤ 343 * (G : ℝ) ^ 3 := by
        have h1 : (K : ℝ) * ((2 * h + 1 : ℕ) : ℝ) ≤ 7 * (G : ℝ) := by
          calc (K : ℝ) * ((2 * h + 1 : ℕ) : ℝ) ≤ (K : ℝ) * (7 * (G : ℝ) / (K : ℝ)) := by gcongr
            _ = 7 * (G : ℝ) := by field_simp [hK_pos.ne']
        calc (K : ℝ) ^ 3 * ((2 * h + 1 : ℕ) : ℝ) ^ 3
            = ((K : ℝ) * ((2 * h + 1 : ℕ) : ℝ)) ^ 3 := by ring
          _ ≤ (7 * (G : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          _ = 343 * (G : ℝ) ^ 3 := by ring
      have hL3 : 686 * ((AQ : ℝ) + 6) * 2048000000 ≤ L ^ 3 := by
        have h1 : ((AQ : ℝ) + 6) ≤ L / 10 ^ 9 := by linarith
        have h2 : (10 ^ 9 : ℝ) ≤ L := hL_ge10
        have h3 : (686 * 2048000000 / 10 ^ 9 : ℝ) ≤ L ^ 2 := by
          have h2a : (10 ^ 9 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
          linarith
        calc 686 * ((AQ : ℝ) + 6) * 2048000000
            ≤ 686 * (L / 10 ^ 9) * 2048000000 := by linarith
          _ = (686 * 2048000000 / 10 ^ 9) * L := by ring
          _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_right h3 hL_pos.le
          _ = L ^ 3 := by ring
      calc (K : ℝ) ^ 3 * (((2 * h + 1 : ℕ) : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) /
              ((Q0 : ℝ) * (D1 : ℝ)))
          = ((K : ℝ) ^ 3 * ((2 * h + 1 : ℕ) : ℝ) ^ 3) / (D1 : ℝ) *
              ((Real.log (Q0 : ℝ) + 5) / (Q0 : ℝ)) := by ring
        _ ≤ (343 * (G : ℝ) ^ 3 / (D1 : ℝ)) * ((((AQ : ℝ) + 6) * L) / L ^ AQ) := by
              refine mul_le_mul (div_le_div_of_nonneg_right hKh3 hD1_pos.le)
                (div_le_div₀ (by positivity) hlogQ0_le (by positivity) hQ0_lo)
                (by positivity) (by positivity)
        _ ≤ (343 * (2 * BG * L ^ (2 * E + 2))) * ((((AQ : ℝ) + 6) * L) / L ^ AQ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc 343 * (G : ℝ) ^ 3 / (D1 : ℝ) = 343 * ((G : ℝ) ^ 3 / (D1 : ℝ)) := by ring
                _ ≤ 343 * (2 * BG * L ^ (2 * E + 2)) := mul_le_mul_of_nonneg_left hG3_div_D1 (by norm_num)
        _ = 686 * ((AQ : ℝ) + 6) * BG / (L ^ (2 * E) * L ^ 3) := by
              have : L ^ AQ = L ^ (2 * E + 2) * L * L ^ (2 * E) * L ^ 3 := by
                dsimp only [AQ, swTypeIIExpQ]
                rw [show L ^ (2 * E + 2) * L = L ^ (2 * E + 3) by rw [← pow_succ],
                  ← pow_add, ← pow_add]; congr 1; omega
              rw [this]; field_simp [hL_pos.ne']; ring
        _ ≤ 686 * ((AQ : ℝ) + 6) * BG / (L ^ (2 * E) * (686 * ((AQ : ℝ) + 6) * 2048000000)) := by
              gcongr
        _ = BG / (2048000000 * L ^ (2 * E)) := by
              have hne : (686 * ((AQ : ℝ) + 6)) ≠ 0 := by positivity
              field_simp [hne, hL_pos.ne']
    -- Bound the 3 power-saving terms in t2SharpLSFactorNoTau uniformly.
    have h6_tail : ((K : ℝ) ^ 3) *
        (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
         ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
         (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ)) ≤
        BG / (2048000000 * L ^ (2 * E)) := by
      have hD2_le_7G : (D2 : ℝ) ≤ 7 * (G : ℝ) := by
        have hN7_le1 : (N : ℝ) ^ (-(7 * τ / 4)) ≤ 1 := by
          rw [Real.rpow_neg hNpos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hNge1 (by positivity))
        calc (D2 : ℝ) ≤ D2r := hD2_hi
          _ = (G : ℝ) * ((G : ℝ) / (B : ℝ)) * (N : ℝ) ^ (τ / 4) := by dsimp only [D2r]; ring
          _ ≤ (G : ℝ) * (4 * (N : ℝ) ^ (-(2 * τ))) * (N : ℝ) ^ (τ / 4) := by gcongr
          _ = 4 * (G : ℝ) * ((N : ℝ) ^ (-(2 * τ)) * (N : ℝ) ^ (τ / 4)) := by ring
          _ = 4 * (G : ℝ) * (N : ℝ) ^ (-(7 * τ / 4)) := by rw [← Real.rpow_add hNpos]; congr 2; ring
          _ ≤ 4 * (G : ℝ) * 1 := by gcongr
          _ ≤ 7 * (G : ℝ) := by linarith
      have h2h1_le_7G : ((2 * h + 1 : ℕ) : ℝ) ≤ 7 * (G : ℝ) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := le_trans (one_le_pow₀ hL_ge1) hK_lo
        calc ((2 * h + 1 : ℕ) : ℝ) ≤ 7 * (G : ℝ) / (K : ℝ) := h2h1_hi
          _ ≤ 7 * (G : ℝ) / 1 := by gcongr
          _ = 7 * (G : ℝ) := by ring
      have hlogD2_nn : 0 ≤ Real.log (D2 : ℝ) + 1 := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D2 : ℝ) by exact_mod_cast hD2_ge1)]
      have hlog4 : (Real.log (D2 : ℝ) + 1) ^ 4 ≤ 16 * L ^ 4 := by
        calc (Real.log (D2 : ℝ) + 1) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ hlogD2_nn hlogD2_le 4
          _ = 16 * L ^ 4 := by ring
      have hlog_ge1 : 1 ≤ Real.log (D2 : ℝ) + 1 := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D2 : ℝ) by exact_mod_cast hD2_ge1)]
      have hlog2 : (Real.log (D2 : ℝ) + 1) ^ 2 ≤ 16 * L ^ 4 :=
        le_trans (pow_le_pow_right₀ hlog_ge1 (by norm_num)) hlog4
      have hlog3 : (Real.log (D2 : ℝ) + 1) ^ 3 ≤ 16 * L ^ 4 :=
        le_trans (pow_le_pow_right₀ hlog_ge1 (by norm_num)) hlog4
      have hsum3 : ((K : ℝ) ^ 3) *
          (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
           ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
           (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ)) ≤
          3 * ((K : ℝ) ^ 3 * (49 * (G : ℝ) ^ 2) * (D2 : ℝ) * (16 * L ^ 4) / (D1 : ℝ)) := by
        have ht1 : ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) ≤
            (49 * (G : ℝ) ^ 2) * (D2 : ℝ) * (16 * L ^ 4) / (D1 : ℝ) := by
          have hsq : ((2 * h + 1 : ℕ) : ℝ) ^ 2 ≤ 49 * (G : ℝ) ^ 2 := by
            calc ((2 * h + 1 : ℕ) : ℝ) ^ 2 ≤ (7 * (G : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) h2h1_le_7G 2
              _ = 49 * (G : ℝ) ^ 2 := by ring
          gcongr
        have ht2 : ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) ≤
            (49 * (G : ℝ) ^ 2) * (D2 : ℝ) * (16 * L ^ 4) / (D1 : ℝ) := by
          have hpr : ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 ≤ (49 * (G : ℝ) ^ 2) * (D2 : ℝ) := by
            calc ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2
                = (((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ)) * (D2 : ℝ) := by ring
              _ ≤ ((7 * (G : ℝ)) * (7 * (G : ℝ))) * (D2 : ℝ) := by gcongr
              _ = (49 * (G : ℝ) ^ 2) * (D2 : ℝ) := by ring
          gcongr
        have ht3 : (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ) ≤
            (49 * (G : ℝ) ^ 2) * (D2 : ℝ) * (16 * L ^ 4) / (D1 : ℝ) := by
          have hpr : (D2 : ℝ) ^ 3 ≤ (49 * (G : ℝ) ^ 2) * (D2 : ℝ) := by
            calc (D2 : ℝ) ^ 3 = (D2 : ℝ) ^ 2 * (D2 : ℝ) := by ring
              _ ≤ (7 * (G : ℝ)) ^ 2 * (D2 : ℝ) := by gcongr
              _ = (49 * (G : ℝ) ^ 2) * (D2 : ℝ) := by ring
          gcongr
        have hadd : ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
            ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
            (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ) ≤
            3 * ((49 * (G : ℝ) ^ 2) * (D2 : ℝ) * (16 * L ^ 4) / (D1 : ℝ)) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hadd (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 3)
        rw [show 3 * ((K : ℝ) ^ 3 * (49 * (G : ℝ) ^ 2) * (D2 : ℝ) * (16 * L ^ 4) / (D1 : ℝ)) =
            (K : ℝ) ^ 3 * (3 * ((49 * (G : ℝ) ^ 2) * (D2 : ℝ) * (16 * L ^ 4) / (D1 : ℝ))) by ring]
        exact hmul
      have hK3 : (K : ℝ) ^ 3 ≤ 8 * L ^ (3 * AK) := by
        calc (K : ℝ) ^ 3 ≤ (2 * L ^ AK) ^ 3 := pow_le_pow_left₀ hK_pos.le hK_hi 3
          _ = 8 * (L ^ AK) ^ 3 := by ring
          _ = 8 * L ^ (3 * AK) := by rw [← pow_mul, mul_comm AK 3]
      have hG2_eq : (G : ℝ) ^ 2 = BG * ((G : ℝ) / (B : ℝ)) := by
        dsimp only [BG]; field_simp [hBpos.ne']
      have hpow := hpow_le (3 * AK + 4 * E + 6) (by dsimp only [Pbig]; omega)
      have hfinal : 150528 * L ^ (3 * AK + 2 * E + 6) * (N : ℝ) ^ (-(τ / 8)) ≤
          1 / (2048000000 * L ^ (2 * E)) := by
        rw [Real.rpow_neg hNpos.le, le_div_iff₀ (by positivity)]
        have hη_le : 150528 * 2048000000 * η ≤ 1 := eta_const_mul_le (by norm_num)
        have hexp : L ^ (3 * AK + 2 * E + 6) * L ^ (2 * E) = L ^ (3 * AK + 4 * E + 6) := by
          rw [← pow_add]; congr 1; omega
        calc 150528 * L ^ (3 * AK + 2 * E + 6) * ((N : ℝ) ^ (τ / 8))⁻¹ *
              (2048000000 * L ^ (2 * E))
            = (150528 * 2048000000) *
                ((L ^ (3 * AK + 2 * E + 6) * L ^ (2 * E)) / (N : ℝ) ^ (τ / 8)) := by ring
          _ = (150528 * 2048000000) * (L ^ (3 * AK + 4 * E + 6) / (N : ℝ) ^ (τ / 8)) := by
                rw [hexp]
          _ ≤ (150528 * 2048000000) * η := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ 1 := hη_le
      calc ((K : ℝ) ^ 3) *
            (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
             ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
             (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ))
          ≤ 3 * ((K : ℝ) ^ 3 * (49 * (G : ℝ) ^ 2) * (D2 : ℝ) * (16 * L ^ 4) / (D1 : ℝ)) := hsum3
        _ = 2352 * (K : ℝ) ^ 3 * (G : ℝ) ^ 2 * ((D2 : ℝ) / (D1 : ℝ)) * L ^ 4 := by ring
        _ ≤ 2352 * (8 * L ^ (3 * AK)) * (BG * (4 * (N : ℝ) ^ (-(2 * τ)))) *
              (2 * L ^ (2 * E + 2) * (N : ℝ) ^ (τ / 4)) * L ^ 4 := by
              rw [hG2_eq]; gcongr
        _ = BG * (150528 * (L ^ (3 * AK) * L ^ (2 * E + 2) * L ^ 4) *
              ((N : ℝ) ^ (-(2 * τ)) * (N : ℝ) ^ (τ / 4))) := by ring
        _ = BG * (150528 * L ^ (3 * AK + 2 * E + 6) * (N : ℝ) ^ (-(7 * τ / 4))) := by
              have hLexp : L ^ (3 * AK) * L ^ (2 * E + 2) * L ^ 4 = L ^ (3 * AK + 2 * E + 6) := by
                rw [← pow_add, ← pow_add]
                exact congrArg (L ^ ·) (by omega)
              have hNexp : -(2 * τ) + τ / 4 = -(7 * τ / 4) := by ring
              rw [hLexp, ← Real.rpow_add hNpos, hNexp]
        _ ≤ BG * (150528 * L ^ (3 * AK + 2 * E + 6) * (N : ℝ) ^ (-(τ / 8))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hN_neg_le_tau8 (7 * τ / 4) (by linarith)) (by positivity))
              hBG_pos.le
        _ ≤ BG * (1 / (2048000000 * L ^ (2 * E))) := mul_le_mul_of_nonneg_left hfinal hBG_pos.le
        _ = BG / (2048000000 * L ^ (2 * E)) := by ring
    have hsum6 : 2 * ((K : ℝ) ^ 3) * (12800000 *
        (((2 * h + 1 : ℕ) : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) / ((Q0 : ℝ) * (D1 : ℝ)) +
         ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
         ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
         (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ))) =
        25600000 * (((K : ℝ) ^ 3) * (((2 * h + 1 : ℕ) : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) /
            ((Q0 : ℝ) * (D1 : ℝ))) +
          ((K : ℝ) ^ 3) *
            (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
             ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
             (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ))) := by ring
    rw [hsum6]
    have hbound : 25600000 * (BG / (2048000000 * L ^ (2 * E)) + BG / (2048000000 * L ^ (2 * E))) =
        BG / (40 * L ^ (2 * E)) := by ring
    linarith [show BG / (40 * L ^ (2 * E)) ≤ BG / (20 * L ^ (2 * E)) by
      exact div_le_div_of_nonneg_left hBG_pos.le (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num : (20 : ℝ) ≤ 40) (by positivity))]
  -- Bound the 3 additive terms by `((Mf + 1)^2 * BG * G^3) / L^(2*E)`.
  have hadd_1 : (1 + tauMaxV ^ 2) *
      (8748 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) ≤
      (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E)) := by
    have hmin : min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)) ≤ 4 * (B : ℝ) * (N : ℝ) ^ (-(τ / 4)) := by
      calc min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))
          ≤ 2 * (G : ℝ) ^ 2 / (D2 : ℝ) := min_le_right _ _
        _ ≤ 2 * (G : ℝ) ^ 2 / (D2r / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hD2_lo
        _ = 4 * (B : ℝ) / (N : ℝ) ^ (τ / 4) := by
              dsimp only [D2r]; field_simp [hGpos.ne', hBpos.ne',
                (show (N : ℝ) ^ (τ / 4) ≠ 0 by positivity)]; ring
        _ = 4 * (B : ℝ) * (N : ℝ) ^ (-(τ / 4)) := by rw [Real.rpow_neg hNpos.le, div_eq_mul_inv]
    have hMf_le : Mf ^ 2 ≤ (Mf + 1) ^ 2 := sq_le_sq_of_nonneg_le hMf (by linarith)
    have hpow := hpow_le (2 * E) (by dsimp only [Pbig]; omega)
    have hfinal : 34992 * (1 + C_tau ^ 2) * (N : ℝ) ^ (-(τ / 8)) ≤ 1 / (3 * L ^ (2 * E)) := by
      rw [Real.rpow_neg hNpos.le, le_div_iff₀ (by positivity)]
      have hη_le : 34992 * 3 * (1 + C_tau ^ 2) * η ≤ 1 := eta_tau_mul_le (by norm_num)
      calc 34992 * (1 + C_tau ^ 2) * ((N : ℝ) ^ (τ / 8))⁻¹ * (3 * L ^ (2 * E))
          = (34992 * 3 * (1 + C_tau ^ 2)) * (L ^ (2 * E) / (N : ℝ) ^ (τ / 8)) := by ring
        _ ≤ (34992 * 3 * (1 + C_tau ^ 2)) * η := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ 1 := hη_le
    calc (1 + tauMaxV ^ 2) *
          (8748 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)))
        ≤ ((1 + C_tau ^ 2) * (N : ℝ) ^ (τ / 8)) *
            (8748 * (Mf + 1) ^ 2 * (G : ℝ) ^ 4 * (4 * (B : ℝ) * (N : ℝ) ^ (-(τ / 4)))) := by
              refine mul_le_mul htau_sq ?_ (by positivity) (by positivity)
              exact mul_le_mul (by gcongr) hmin (by positivity) (by positivity)
      _ = (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 *
            (34992 * (1 + C_tau ^ 2) * ((N : ℝ) ^ (τ / 8) * (N : ℝ) ^ (-(τ / 4)))) := by
              dsimp only [BG]; ring
      _ = (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 * (34992 * (1 + C_tau ^ 2) * (N : ℝ) ^ (-(τ / 8))) := by
              rw [← Real.rpow_add hNpos]; congr 3; ring
      _ ≤ (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 * (1 / (3 * L ^ (2 * E))) :=
              mul_le_mul_of_nonneg_left hfinal (by positivity)
      _ = (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E)) := by ring
  have hK6 : (K : ℝ) ^ 6 ≤ 64 * L ^ (6 * AK) := by
    calc (K : ℝ) ^ 6 ≤ (2 * L ^ AK) ^ 6 := pow_le_pow_left₀ hK_pos.le hK_hi 6
      _ = 64 * (L ^ AK) ^ 6 := by ring
      _ = 64 * L ^ (6 * AK) := by rw [← pow_mul, mul_comm AK 6]
  have hQ06 : (Q0 : ℝ) ^ 6 ≤ 64 * L ^ (6 * AQ) := by
    calc (Q0 : ℝ) ^ 6 ≤ (2 * L ^ AQ) ^ 6 := pow_le_pow_left₀ hQ0_pos.le hQ0_hi 6
      _ = 64 * (L ^ AQ) ^ 6 := by ring
      _ = 64 * L ^ (6 * AQ) := by rw [← pow_mul, mul_comm AQ 6]
  have h1_div_D1 : 1 / (D1 : ℝ) ≤ 2 * BG * L ^ (2 * E + 2) / (G : ℝ) ^ 3 := by
    calc 1 / (D1 : ℝ) ≤ 1 / (D1r / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD1_lo
      _ = 2 * BG * L ^ (2 * E + 2) / (G : ℝ) ^ 3 := by
            dsimp only [D1r, BG]; field_simp [hGpos.ne', hBpos.ne', hL_pos.ne']
  have hDelta2 : DeltaBox ^ 2 / (G : ℝ) ^ 3 = (G : ℝ) ^ 3 / L ^ (2 * AD) := by
    dsimp only [DeltaBox]
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm AD 2]
    field_simp [hGpos.ne', hL_pos.ne']
  have h1_le_Mf1 : (1 : ℝ) ≤ (Mf + 1) ^ 2 := by
    have h := sq_le_sq_of_nonneg_le (show (0 : ℝ) ≤ 1 by norm_num) (by linarith : (1 : ℝ) ≤ Mf + 1)
    linarith
  have hadd_2 : (8 / (D1 : ℝ)) *
      (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) ^ 2 ≤
      (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E)) := by
    have hsum_le : ∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖ ≤
        (K : ℝ) ^ 3 * DeltaBox := by
      calc ∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖
          ≤ ∑ _idx ∈ t2ShortBoxIdx K, DeltaBox := Finset.sum_le_sum hbox_sum
        _ = ((t2ShortBoxIdx K).card : ℝ) * DeltaBox := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) ^ 3 * DeltaBox := mul_le_mul_of_nonneg_right (card_t2ShortBoxIdx_le K) (by positivity)
    have hsq_le : (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) ^ 2 ≤
        (K : ℝ) ^ 6 * DeltaBox ^ 2 := by
      calc (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) ^ 2
          ≤ ((K : ℝ) ^ 3 * DeltaBox) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum_le 2
        _ = (K : ℝ) ^ 6 * DeltaBox ^ 2 := by ring
    have hexp_ge : 6 * AK + 4 * E + 3 ≤ 2 * AD := by
      dsimp only [AD, AQ, AK, swTypeIIExpD, swTypeIIExpQ, swTypeIIExpK]; omega
    have hL_den : 3072 * L ^ (6 * AK + 4 * E + 2) ≤ L ^ (2 * AD) := by
      calc 3072 * L ^ (6 * AK + 4 * E + 2)
          ≤ L * L ^ (6 * AK + 4 * E + 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = L ^ (6 * AK + 4 * E + 3) := by rw [← pow_succ']
        _ ≤ L ^ (2 * AD) := pow_le_pow_right₀ hL_ge1 hexp_ge
    calc (8 / (D1 : ℝ)) * (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) ^ 2
        ≤ (8 * (2 * BG * L ^ (2 * E + 2) / (G : ℝ) ^ 3)) * ((64 * L ^ (6 * AK)) * DeltaBox ^ 2) := by
            refine mul_le_mul ?_ (le_trans hsq_le (mul_le_mul_of_nonneg_right hK6 (sq_nonneg _)))
              (sq_nonneg _) (by positivity)
            calc 8 / (D1 : ℝ) = 8 * (1 / (D1 : ℝ)) := by ring
              _ ≤ 8 * (2 * BG * L ^ (2 * E + 2) / (G : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_left h1_div_D1 (by norm_num)
      _ = 1024 * BG * (L ^ (6 * AK) * L ^ (2 * E + 2)) * (DeltaBox ^ 2 / (G : ℝ) ^ 3) := by ring
      _ = 1024 * BG * L ^ (6 * AK + 2 * E + 2) * ((G : ℝ) ^ 3 / L ^ (2 * AD)) := by
            rw [hDelta2, ← pow_add, add_assoc]
      _ = BG * (G : ℝ) ^ 3 * (1024 * L ^ (6 * AK + 2 * E + 2) / L ^ (2 * AD)) := by ring
      _ ≤ BG * (G : ℝ) ^ 3 * (1 / (3 * L ^ (2 * E))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hmul : 1024 * L ^ (6 * AK + 2 * E + 2) * (3 * L ^ (2 * E)) =
                3072 * L ^ (6 * AK + 4 * E + 2) := by
              rw [show 1024 * L ^ (6 * AK + 2 * E + 2) * (3 * L ^ (2 * E)) =
                  3072 * (L ^ (6 * AK + 2 * E + 2) * L ^ (2 * E)) by ring, ← pow_add]
              congr 2; omega
            rw [hmul, one_mul]; exact hL_den
      _ ≤ (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E)) := by
            rw [show BG * (G : ℝ) ^ 3 * (1 / (3 * L ^ (2 * E))) =
                1 * (BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E))) by ring,
              show (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E)) =
                (Mf + 1) ^ 2 * (BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E))) by ring]
            exact mul_le_mul_of_nonneg_right h1_le_Mf1 (by positivity)
  have hadd_3 : 2 * ((K : ℝ) ^ 6) *
      (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2 ≤
      (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E)) := by
    have hlogQ1 : Real.log (Q0 : ℝ) + 1 ≤ ((AQ : ℝ) + 6) * L := by linarith
    have hexp_ge : 6 * AK + 6 * AQ + 4 * E + 5 ≤ 2 * AD := by
      dsimp only [AD, AQ, AK, swTypeIIExpD, swTypeIIExpQ, swTypeIIExpK]; omega
    have hL_den : 3 * (65536 * ((AQ : ℝ) + 6)) * L ^ (6 * AK + 6 * AQ + 4 * E + 3) ≤
        L ^ (2 * AD) := by
      have h1 : ((AQ : ℝ) + 6) ≤ L / 10 ^ 9 := by linarith
      have h2 : 3 * (65536 * ((AQ : ℝ) + 6)) ≤ L ^ 2 := by
        calc 3 * (65536 * ((AQ : ℝ) + 6)) ≤ 3 * (65536 * (L / 10 ^ 9)) := by linarith
          _ = (3 * 65536 / 10 ^ 9) * L := by ring
          _ ≤ L * L := mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
          _ = L ^ 2 := by ring
      calc 3 * (65536 * ((AQ : ℝ) + 6)) * L ^ (6 * AK + 6 * AQ + 4 * E + 3)
          ≤ L ^ 2 * L ^ (6 * AK + 6 * AQ + 4 * E + 3) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = L ^ (6 * AK + 6 * AQ + 4 * E + 5) := by rw [← pow_add]; congr 1; omega
        _ ≤ L ^ (2 * AD) := pow_le_pow_right₀ hL_ge1 hexp_ge
    calc 2 * ((K : ℝ) ^ 6) * (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) *
          DeltaBox ^ 2
        = 8 * (K : ℝ) ^ 6 * (Real.log (Q0 : ℝ) + 1) * (Q0 : ℝ) ^ 6 * (1 / (D1 : ℝ)) *
            DeltaBox ^ 2 := by ring
      _ ≤ 8 * (64 * L ^ (6 * AK)) * (((AQ : ℝ) + 6) * L) * (64 * L ^ (6 * AQ)) *
            (2 * BG * L ^ (2 * E + 2) / (G : ℝ) ^ 3) * DeltaBox ^ 2 := by
            have hlogQ_nn : 0 ≤ Real.log (Q0 : ℝ) + 1 := by
              linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Q0 : ℝ) by exact_mod_cast hQ0_ge1)]
            gcongr
      _ = BG * (65536 * ((AQ : ℝ) + 6)) *
            (L ^ (6 * AK) * L * L ^ (6 * AQ) * L ^ (2 * E + 2)) * (DeltaBox ^ 2 / (G : ℝ) ^ 3) := by
            ring
      _ = BG * (G : ℝ) ^ 3 *
            (65536 * ((AQ : ℝ) + 6) * L ^ (6 * AK + 6 * AQ + 2 * E + 3) / L ^ (2 * AD)) := by
            have hLexp : L ^ (6 * AK) * L * L ^ (6 * AQ) * L ^ (2 * E + 2) =
                L ^ (6 * AK + 6 * AQ + 2 * E + 3) := by
              rw [show L ^ (6 * AK) * L = L ^ (6 * AK + 1) by rw [pow_succ],
                ← pow_add, ← pow_add]; congr 1; omega
            rw [hLexp, hDelta2]; ring
      _ ≤ BG * (G : ℝ) ^ 3 * (1 / (3 * L ^ (2 * E))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hmul : 65536 * ((AQ : ℝ) + 6) * L ^ (6 * AK + 6 * AQ + 2 * E + 3) *
                (3 * L ^ (2 * E)) =
                3 * (65536 * ((AQ : ℝ) + 6)) * L ^ (6 * AK + 6 * AQ + 4 * E + 3) := by
              rw [show 65536 * ((AQ : ℝ) + 6) * L ^ (6 * AK + 6 * AQ + 2 * E + 3) *
                  (3 * L ^ (2 * E)) =
                  3 * (65536 * ((AQ : ℝ) + 6)) *
                    (L ^ (6 * AK + 6 * AQ + 2 * E + 3) * L ^ (2 * E)) by ring, ← pow_add]
              congr 2; omega
            rw [hmul, one_mul]; exact hL_den
      _ ≤ (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E)) := by
            rw [show BG * (G : ℝ) ^ 3 * (1 / (3 * L ^ (2 * E))) =
                1 * (BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E))) by ring,
              show (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E)) =
                (Mf + 1) ^ 2 * (BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E))) by ring]
            exact mul_le_mul_of_nonneg_right h1_le_Mf1 (by positivity)
  -- Final assembly via sqrt(x + y) <= sqrt x + sqrt y.
  set Csum : ℝ := ∑ a ∈ U, ‖c a‖ ^ 2
  set Fsum : ℝ := ∑ b ∈ V, ‖f b‖ ^ 2
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFsum_nn : 0 ≤ Fsum := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htot_sq : ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ^ 2 ≤
      Csum * (BG / L ^ (2 * E) * Fsum + (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / L ^ (2 * E)) := by
    refine le_trans hmaster (mul_le_mul_of_nonneg_left ?_ hCsum_nn)
    have hcoeff_sum :
        (2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
         2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
         (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) +
         2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
              8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
              4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) +
         2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
           ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
             Real.log ((D2 : ℝ) / (D1 : ℝ)) +
            (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) +
         2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2) ≤ BG / L ^ (2 * E) := by
      have h620 : 6 * (BG / (20 * L ^ (2 * E))) ≤ BG / L ^ (2 * E) := by
        rw [show 6 * (BG / (20 * L ^ (2 * E))) = (6 / 20) * (BG / L ^ (2 * E)) by ring]
        have hnn : 0 ≤ BG / L ^ (2 * E) := by positivity
        linarith
      linarith
    have hadd_sum :
        (1 + tauMaxV ^ 2) *
          (8748 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) +
        (8 / (D1 : ℝ)) * (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) ^ 2 +
        2 * ((K : ℝ) ^ 6) * (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) *
          DeltaBox ^ 2 ≤ (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / L ^ (2 * E) := by
      have h3 : (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E)) +
          (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E)) +
          (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / (3 * L ^ (2 * E)) =
          (Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / L ^ (2 * E) := by ring
      linarith
    have hm1 := mul_le_mul_of_nonneg_right hcoeff_sum hFsum_nn
    linarith
  have hsqrt_L : Real.sqrt (L ^ (2 * E)) = L ^ E := by
    rw [show L ^ (2 * E) = (L ^ E) ^ 2 by rw [← pow_mul, mul_comm], Real.sqrt_sq (by positivity)]
  have hsqrt_G3 : Real.sqrt ((G : ℝ) ^ 3) = (G : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (G : ℝ) 3, ← Real.rpow_mul hGpos.le]
    congr 1; norm_num
  have hlin : ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ≤
      Real.sqrt (Csum * (BG / L ^ (2 * E) * Fsum) +
        Csum * ((Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / L ^ (2 * E))) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← mul_add]
    exact Real.sqrt_le_sqrt htot_sq
  have hsplit := le_trans hlin (real_sqrt_add_le (by positivity) (by positivity))
  have ht1 : Real.sqrt (Csum * (BG / L ^ (2 * E) * Fsum)) =
      (1 / L ^ E) * (Real.sqrt BG * Real.sqrt Csum * Real.sqrt Fsum) := by
    rw [show Csum * (BG / L ^ (2 * E) * Fsum) = (BG * Csum * Fsum) / L ^ (2 * E) by ring,
      Real.sqrt_div (by positivity), hsqrt_L,
      Real.sqrt_mul (by positivity), Real.sqrt_mul hBG_pos.le]
    ring
  have ht2 : Real.sqrt (Csum * ((Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / L ^ (2 * E))) =
      (1 / L ^ E) * ((Mf + 1) * Real.sqrt BG * Real.sqrt Csum * (G : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [show Csum * ((Mf + 1) ^ 2 * BG * (G : ℝ) ^ 3 / L ^ (2 * E)) =
        ((Mf + 1) ^ 2 * BG * Csum * (G : ℝ) ^ 3) / L ^ (2 * E) by ring,
      Real.sqrt_div (by positivity), hsqrt_L,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), hsqrt_G3]
    ring
  rw [ht1, ht2] at hsplit
  linarith

end

end HeathBrown2001
