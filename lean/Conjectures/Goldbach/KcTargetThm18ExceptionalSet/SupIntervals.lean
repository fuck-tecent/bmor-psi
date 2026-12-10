import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Cor106
import Conjectures.Goldbach.KcTargetThm18ExceptionalSet.BilinearWeighted

/-!
# Signed Per-Multiplier Corollary 10.6(ii) (`SupIntervals`)

Extends `KcThm16.TypeI.prop83_typeI_log` and `KcThm16.cor106_ii` to arbitrary signed
multiplier weights `s : ℕ → ℝ` (`|s a| ≤ 1`) and per-multiplier interior integer intervals
`[u₁ a, u₂ a] ⊆ [L^(-γ₀) N, (1 - L^(-γ₀)) N]`:
1. `KcThm18.prop83_typeI_log_per_a`: signed per-`a` Type I evaluation.
2. `KcThm18.cor106_ii_per_a_interval`: signed per-`a` Vaughan assembly via
   `KcThm18.prop103_ii_per_a_interval`.
3. `KcThm18.cor106_ii_abs_sum`: L¹-over-multipliers bound
   `∑ a ∈ Fam, |R_int a (u₁ a) (u₂ a) - Sa N a * (u₂ a - u₁ a) / a| ≤ ...`
   obtained by choosing `s a = sign(diff a)`.
-/

noncomputable section

namespace KcThm18

open Finset Filter Topology ArithmeticFunction KcThm16 KcThm16.MinRed KcThm16.TypeI
open scoped BigOperators ArithmeticFunction.Moebius Classical

/-! ### Section 1: Signed per-`a` Type I evaluation -/

/-- Signed per-multiplier Proposition 8.3 (Type I): sums `prop83_single_a` with signs `|s a| ≤ 1`
and per-`a` interior intervals `[u₁ a, u₂ a]`. -/
theorem prop83_typeI_log_per_a (hGRH : KcThm16.GRHHyp) (hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {θ₂ ζ γ₀ A B₀ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hB₀ : 2 ≤ B₀) (hθ₂0 : 0 < θ₂) (hθ₂half : θ₂ < 1 / 2)
    (hθζ : θ₂ < ζ) (hζ1 : ζ < 1) (hγ₀ : 0 < γ₀) (hA : 0 < A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ ζ)
      let U₀ := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊
      ∀ (lam : ℕ → ℝ), KcThm16.Family N k lam B₀ θ₂ →
      ∀ (s : ℕ → ℝ), (∀ a, |s a| ≤ 1) →
      ∀ (u₁ u₂ : ℕ → ℕ),
        (∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
          L ^ (-γ₀) * (N : ℝ) ≤ (u₁ a : ℝ) ∧ u₁ a ≤ u₂ a ∧ (u₂ a : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ)) →
        let Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
        let Flog : ℕ → ℝ := fun v => (KcThm16.Vmass N k lam)⁻¹ * ∑ a ∈ Fam, s a * Fa N a (u₁ a) (u₂ a) v
        |(∑ d ∈ Finset.Icc 1 U₀, ∑ g ∈ Finset.Icc 1 N,
            ((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) * Flog (d * g)) -
          (∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ Finset.Icc 1 U₀, ∑ g ∈ Finset.Icc 1 N,
            ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g * Flog (d * ℓ * g)) -
          (KcThm16.Vmass N k lam)⁻¹ * ∑ a ∈ Fam, s a * KcThm16.Sa N a *
            ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ a ≤ N - a * q ∧ N - a * q ≤ u₂ a)).filter Nat.Prime,
              Real.log (q : ℝ)| ≤ (N : ℝ) * L ^ (-A) := by
  obtain ⟨N₁, hsingle⟩ := prop83_single_a hGRH hQ7f hθ₂0 hθζ hζ1 hγ₀ hA
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop,
      N₁ ≤ N ∧ 3 ≤ N ∧ Real.exp 20 ≤ Real.log (N : ℝ) ∧
      30 ^ k * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10) ≤
        (1 / 2) * (N : ℝ) * Real.log (N : ℝ) ^ (-A) := by
    have h1 := eventually_ge_atTop N₁
    have h2 := eventually_ge_atTop (3 : ℕ)
    have h3 := hL_tend.eventually (eventually_ge_atTop (Real.exp 20))
    have h4 : ∀ᶠ N : ℕ in atTop,
        (2 * (30 : ℝ) ^ k) * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.log (N : ℝ) ^ A ≤
          (N : ℝ) ^ ((1 : ℝ) / 10) := by
      have ho1 := ((tendsto_rpow_atTop (sub_pos.mpr (lt_trans hθζ hζ1))).comp hL_tend).eventually
        (eventually_ge_atTop (60 : ℝ))
      have ho2 := (isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 / 20 by norm_num)).bound
        (show (0 : ℝ) < 1 / ((2 * (30 : ℝ) ^ k) : ℝ) by positivity)
      filter_upwards [ho1, hL_tend.eventually (eventually_ge_atTop (2 : ℝ)),
          tendsto_natCast_atTop_atTop.eventually (ho2.and (eventually_ge_atTop (3 : ℝ)))]
        with N hN1 hL2 ⟨hN2, hN3⟩
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      have hN1' : 3 * Real.log (N : ℝ) ^ θ₂ ≤ (1 / 20 : ℝ) * Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hN1 (Real.rpow_nonneg hLpos.le θ₂)
        dsimp only [Function.comp] at hmul
        rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
        linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at hN2
      have hexp : Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
        rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
      have hLA : (2 * (30 : ℝ) ^ k) * Real.log (N : ℝ) ^ A ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
        have := mul_le_mul_of_nonneg_left hN2 (show 0 ≤ (2 * (30 : ℝ) ^ k) by positivity)
        calc _ ≤ (2 * (30 : ℝ) ^ k) * (1 / ((2 * (30 : ℝ) ^ k) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 20)) := this
          _ = (N : ℝ) ^ ((1 : ℝ) / 20) := by field_simp [(show (0 : ℝ) < (2 * (30 : ℝ) ^ k) by positivity).ne']
      calc (2 * (30 : ℝ) ^ k) * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.log (N : ℝ) ^ A
          = Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * ((2 * (30 : ℝ) ^ k) * Real.log (N : ℝ) ^ A) := by ring
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) :=
            mul_le_mul hexp hLA (by positivity) (by positivity)
        _ = (N : ℝ) ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hNpos]; norm_num
    filter_upwards [h1, h2, h3, h4] with N h1 h2 h3 h4
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) h3
    refine ⟨h1, h2, h3, ?_⟩
    have hLA_pos : 0 < Real.log (N : ℝ) ^ A := Real.rpow_pos_of_pos hLpos A
    have hN_split : (N : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ ((9 : ℝ) / 10) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, le_div_iff₀ hLA_pos]
    calc 30 ^ k * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10) * Real.log (N : ℝ) ^ A
        = (1 / 2) * ((2 * (30 : ℝ) ^ k) * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.log (N : ℝ) ^ A) *
            (N : ℝ) ^ ((9 : ℝ) / 10) := by ring
      _ ≤ (1 / 2) * (N : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ ((9 : ℝ) / 10) := by gcongr
      _ = (1 / 2) * (N : ℝ) := by rw [mul_assoc, hN_split]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN hEven => ?_⟩
  obtain ⟨hN₁, hN3, hL20, htail_A⟩ := hN₀ N hN
  dsimp only
  set L := Real.log (N : ℝ)
  set z := Real.exp (L ^ ζ)
  set U₀ := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  intro lam hF s hs u₁ u₂ hu
  set Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
  set V := KcThm16.Vmass N k lam
  obtain ⟨ha_props, hcard_Fam, hsum_inv, hV_lo, _⟩ :=
    family_basic_bounds hk hB₀ hθ₂0 hθ₂half hN3 hL20 hF
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hV_inv_le : V⁻¹ ≤ 30 ^ k := by
    have h1 : (1 / 30 : ℝ) ^ k = (30 ^ k : ℝ)⁻¹ := by rw [one_div, inv_pow]
    rw [h1] at hV_lo
    exact inv_le_of_inv_le₀ (by positivity) hV_lo
  have hT1_lin : ∑ d ∈ Finset.Icc 1 U₀, ∑ g ∈ Finset.Icc 1 N,
        ((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) *
          (V⁻¹ * ∑ a ∈ Fam, s a * Fa N a (u₁ a) (u₂ a) (d * g)) =
      V⁻¹ * ∑ a ∈ Fam, s a * T1a N a (u₁ a) (u₂ a) U₀ z := by
    unfold T1a
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.sum_congr rfl fun a _ => by ring
  have hT2_lin : ∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ Finset.Icc 1 U₀, ∑ g ∈ Finset.Icc 1 N,
        ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g *
          (V⁻¹ * ∑ a ∈ Fam, s a * Fa N a (u₁ a) (u₂ a) (d * ℓ * g)) =
      V⁻¹ * ∑ a ∈ Fam, s a * T2a N a (u₁ a) (u₂ a) U₀ z := by
    unfold T2a
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hT1_lin, hT2_lin, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
  have hsum_err : |∑ a ∈ Fam, ((s a * T1a N a (u₁ a) (u₂ a) U₀ z - s a * T2a N a (u₁ a) (u₂ a) U₀ z) -
        s a * KcThm16.Sa N a *
          ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ a ≤ N - a * q ∧ N - a * q ≤ u₂ a)).filter Nat.Prime,
            Real.log (q : ℝ))| ≤
      V * (N : ℝ) * L ^ (-(A + 1)) + Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10) := by
    calc _ ≤ ∑ a ∈ Fam, (((N : ℝ) / (a : ℝ)) * L ^ (-(A + 1)) + (N : ℝ) ^ ((9 : ℝ) / 10)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
          have ⟨ha1, ha_le, hca, hapf⟩ := ha_props a ha
          obtain ⟨hu1, hu12, hu2⟩ := hu a ha
          have hfac : (s a * T1a N a (u₁ a) (u₂ a) U₀ z - s a * T2a N a (u₁ a) (u₂ a) U₀ z) -
              s a * KcThm16.Sa N a *
                ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ a ≤ N - a * q ∧ N - a * q ≤ u₂ a)).filter Nat.Prime,
                  Real.log (q : ℝ) =
              s a * ((T1a N a (u₁ a) (u₂ a) U₀ z - T2a N a (u₁ a) (u₂ a) U₀ z) -
                KcThm16.Sa N a *
                  ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ a ≤ N - a * q ∧ N - a * q ≤ u₂ a)).filter Nat.Prime,
                    Real.log (q : ℝ)) := by ring
          rw [hfac, abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hs a)).trans
            (hsingle N hN₁ hEven a (u₁ a) (u₂ a) ha1 ha_le hca hapf hu1 hu12 hu2)
      _ = (N : ℝ) * L ^ (-(A + 1)) * (∑ a ∈ Fam, (1 : ℝ) / (a : ℝ)) +
            (Fam.card : ℝ) * (N : ℝ) ^ ((9 : ℝ) / 10) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ V * (N : ℝ) * L ^ (-(A + 1)) + Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10) := by
          rw [hsum_inv]
          have := mul_le_mul_of_nonneg_right hcard_Fam (show 0 ≤ (N : ℝ) ^ ((9 : ℝ) / 10) by positivity)
          linarith
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hL20
  have hL_ge2 : 2 ≤ L := by linarith [exp_twenty_ge]
  have h1 : V⁻¹ * (V * (N : ℝ) * L ^ (-(A + 1))) ≤ (1 / 2) * (N : ℝ) * L ^ (-A) := by
    have hcancel : V⁻¹ * (V * (N : ℝ) * L ^ (-(A + 1))) = (N : ℝ) * L ^ (-(A + 1)) := by
      field_simp [hV_pos.ne']
    rw [hcancel, show -(A + 1) = -A + (-1) by ring, Real.rpow_add hLpos, Real.rpow_neg_one]
    have hinv : L⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hL_ge2
    calc (N : ℝ) * (L ^ (-A) * L⁻¹) = (N : ℝ) * L ^ (-A) * L⁻¹ := by ring
      _ ≤ (N : ℝ) * L ^ (-A) * (1 / 2) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (1 / 2) * (N : ℝ) * L ^ (-A) := by ring
  have h2 : V⁻¹ * (Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10)) ≤ (1 / 2) * (N : ℝ) * L ^ (-A) := by
    calc _ ≤ 30 ^ k * (Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_right hV_inv_le (by positivity)
      _ = 30 ^ k * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10) := by ring
      _ ≤ (1 / 2) * (N : ℝ) * L ^ (-A) := htail_A
  calc V⁻¹ * _ ≤ V⁻¹ * (V * (N : ℝ) * L ^ (-(A + 1)) + Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10)) :=
        mul_le_mul_of_nonneg_left hsum_err (inv_nonneg.mpr hV_pos.le)
    _ = V⁻¹ * (V * (N : ℝ) * L ^ (-(A + 1))) + V⁻¹ * (Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10)) := by ring
    _ ≤ (N : ℝ) * L ^ (-A) := by linarith

/-! ### Section 2: Signed per-`a` helpers & Corollary 10.6(ii) -/

private lemma GextInt_cLog_eq_Flog {N k v : ℕ} {lam : ℕ → ℝ} {s : ℕ → ℝ} {u₁ u₂ : ℕ → ℕ}
    (hN : 3 ≤ N) :
    ((Real.log (N : ℝ) : ℝ) : ℂ) * GextInt N k lam s u₁ u₂ (KcThm16.cLog N) v =
      (((KcThm16.Vmass N k lam)⁻¹ *
        ∑ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
          s a * Fa N a (u₁ a) (u₂ a) v : ℝ) : ℂ) := by
  have hL_ne : ((Real.log (N : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  unfold GextInt
  by_cases hv : v < N
  · rw [ite_eq_left hv, one_div, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
      mul_left_comm, Finset.mul_sum]
    congr 1
    have hfilt : (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ (N - v)) =
        ((Finset.Icc 1 N).filter (KcThm16.InA N k lam)).filter (fun a => a ∣ (N - v)) := by
      ext a; simp only [Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold Fa KcThm16.cLog
    by_cases hdvd : a ∣ (N - v)
    · by_cases hrange : u₁ a ≤ v ∧ v ≤ u₂ a
      · by_cases hpr : ((N - v) / a).Prime
        · have hqN : (N - v) / a ≤ N := (Nat.div_le_self (N - v) a).trans (Nat.sub_le N v)
          rw [ite_eq_left hdvd, ite_eq_left hrange, ite_eq_left ⟨hpr, hqN⟩,
            ite_eq_left ⟨hrange.1, hrange.2, hv, hdvd, hpr⟩,
            Complex.ofReal_mul, Complex.ofReal_div]
          field_simp [hL_ne]
        · rw [ite_eq_left hdvd, ite_eq_left hrange, ite_eq_right (fun h => hpr h.1),
            ite_eq_right (fun h => hpr h.2.2.2.2), mul_zero, mul_zero, mul_zero, Complex.ofReal_zero]
      · rw [ite_eq_left hdvd, ite_eq_right hrange, ite_eq_right (fun h => hrange ⟨h.1, h.2.1⟩),
          mul_zero, mul_zero, Complex.ofReal_zero]
    · rw [ite_eq_right hdvd, ite_eq_right (fun h => hdvd h.2.2.2.1), mul_zero,
        Complex.ofReal_zero]
  · rw [ite_eq_right hv, mul_zero]
    have h0 : ∑ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), s a * Fa N a (u₁ a) (u₂ a) v = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      unfold Fa; rw [ite_eq_right (fun h => hv h.2.2.1), mul_zero]
    rw [h0, mul_zero, Complex.ofReal_zero]

/-- Non-coprime Type II residual bound with signed multiplier weights `|s a| ≤ 1` and per-`a` intervals. -/
private lemma noncoprime_typeII_per_a_bound {N k U₁ : ℕ} {lam : ℕ → ℝ} {z : ℝ}
    {s : ℕ → ℝ} {u₁ u₂ : ℕ → ℕ}
    (hN : 3 ≤ N) (hU₁ : 1 ≤ U₁) (hV_pos : 0 < KcThm16.Vmass N k lam)
    (hs : ∀ a, |s a| ≤ 1)
    (hu : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), 1 ≤ u₁ a)
    (hFam_cop : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), Nat.Coprime a N) :
    let Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
    let Rz : ℕ → ℂ := fun n => if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0
    let ν : ℕ → ℂ := fun n => ((μ n : ℤ) : ℂ) * Rz n
    let cV : ℕ → ℂ := fun r => ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)),
      ((Λ ℓ : ℝ) : ℂ)
    let F : ℕ → ℂ := fun v => GextInt N k lam s u₁ u₂ (KcThm16.cLog N) v
    ‖∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0‖ ≤
      (KcThm16.Vmass N k lam)⁻¹ * (Fam.card : ℝ) * (4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  dsimp only
  set Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
  set Rz : ℕ → ℂ := fun n => if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0
  set ν : ℕ → ℂ := fun n => ((μ n : ℤ) : ℂ) * Rz n
  set cV : ℕ → ℂ := fun r => ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)),
    ((Λ ℓ : ℝ) : ℂ)
  set F : ℕ → ℂ := fun v => GextInt N k lam s u₁ u₂ (KcThm16.cLog N) v
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hRz_le : ∀ n, ‖Rz n‖ ≤ 1 := fun n => by dsimp only [Rz]; split_ifs <;> simp
  have hν_le : ∀ n, ‖ν n‖ ≤ 1 := fun n => by
    dsimp only [ν]; rw [norm_mul]
    have hmu : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    exact (mul_le_mul hmu (hRz_le n) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hcV_le : ∀ r ∈ Finset.Icc 1 N, ‖cV r‖ ≤ Real.log (N : ℝ) := by
    intro r hr
    have hr1 := (Finset.mem_Icc.mp hr).1; have hrN := (Finset.mem_Icc.mp hr).2
    dsimp only [cV]
    calc _ ≤ ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ‖((Λ ℓ : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ r.divisors, Λ ℓ := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => norm_nonneg _)).trans_eq ?_
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ = Real.log (r : ℝ) := ArithmeticFunction.vonMangoldt_sum
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast hr1) (by exact_mod_cast hrN)
  have hterm : ∀ d ∈ Finset.Icc (U₁ + 1) N, ∀ r ∈ Finset.Icc (U₁ + 1) N,
      ‖if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0‖ ≤
        (KcThm16.Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
          ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
            if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0 := by
    intro d hd r hr
    have hdI := Finset.mem_Icc.mp hd; have hrI := Finset.mem_Icc.mp hr
    by_cases hnc : ¬ (Nat.Coprime d N ∧ Nat.Coprime r N)
    · rw [ite_eq_left hnc, norm_mul]
      have hcoef : ‖ν d * cV r * Rz r‖ ≤ Real.log (N : ℝ) := by
        rw [norm_mul, norm_mul]
        have hr1N : r ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hrI.2⟩
        calc ‖ν d‖ * ‖cV r‖ * ‖Rz r‖ ≤ 1 * Real.log (N : ℝ) * 1 :=
              mul_le_mul (mul_le_mul (hν_le d) (hcV_le r hr1N) (norm_nonneg _) zero_le_one)
                (hRz_le r) (norm_nonneg _) (by linarith)
          _ = Real.log (N : ℝ) := by ring
      have hnc_mul : ¬ Nat.Coprime (d * r) N := fun hc => hnc (Nat.coprime_mul_iff_left.mp hc)
      have hF_le : ‖F (d * r)‖ ≤ (KcThm16.Vmass N k lam)⁻¹ *
          ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
            if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0 := by
        dsimp only [F]; unfold GextInt
        by_cases hlt : d * r < N
        · rw [ite_eq_left hlt, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hV_pos.le]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV_pos.le)
          have hfilt : (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ (N - d * r)) =
              Fam.filter (fun a => a ∣ (N - d * r)) := by
            ext a; simp only [Fam, Finset.mem_filter]; tauto
          rw [hfilt, Finset.sum_filter]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
          by_cases hdvd : a ∣ (N - d * r)
          · by_cases hrange : u₁ a ≤ d * r ∧ d * r ≤ u₂ a
            · rw [ite_eq_left hdvd, ite_eq_left hrange, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              by_cases hqpr : ((N - d * r) / a).Prime
              · have hcnorm : |s a| * ‖KcThm16.cLog N ((N - d * r) / a)‖ ≤ 1 :=
                  (mul_le_mul (hs a) (KcThm16.cLog_norm_le_one hN _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
                obtain ⟨p, hp_pr, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hnc_mul
                have hp_dr : p ∣ d * r := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left _ _)
                have hp_N : p ∣ N := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right _ _)
                have hp_sub : p ∣ N - d * r := Nat.dvd_sub hp_N hp_dr
                have hprod_eq : a * ((N - d * r) / a) = N - d * r := Nat.mul_div_cancel' hdvd
                rw [← hprod_eq] at hp_sub
                have hp_not_a : ¬ p ∣ a := fun hpa =>
                  hp_pr.not_dvd_one ((hFam_cop a ha).gcd_eq_one ▸ Nat.dvd_gcd hpa hp_N)
                have hp_eq_q : p = (N - d * r) / a :=
                  (Nat.prime_dvd_prime_iff_eq hp_pr hqpr).mp ((hp_pr.dvd_mul.mp hp_sub).resolve_left hp_not_a)
                have hdr_eq : d * r = N - a * p ∧ a * p < N := by
                  rw [hp_eq_q, hprod_eq]; have := hu a ha; omega
                have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_N, by omega⟩
                have h1_le : (1 : ℝ) ≤ ∑ q ∈ N.primeFactors,
                    if d * r = N - a * q ∧ a * q < N then (1 : ℝ) else 0 := by
                  calc (1 : ℝ) = (if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0) :=
                        (ite_eq_left hdr_eq).symm
                    _ ≤ ∑ q ∈ N.primeFactors,
                          if d * r = N - a * q ∧ a * q < N then (1 : ℝ) else 0 :=
                        Finset.single_le_sum
                          (f := fun q => if d * r = N - a * q ∧ a * q < N then (1 : ℝ) else 0)
                          (fun q _ => by split_ifs <;> norm_num) hp_mem
                exact hcnorm.trans h1_le
              · rw [KcThm16.cLog_eq_zero_of_not_prime N _ hqpr, norm_zero, mul_zero]
                exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            · rw [ite_eq_left hdvd, ite_eq_right hrange, norm_zero]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          · rw [ite_eq_right hdvd, norm_zero]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · rw [ite_eq_right hlt, norm_zero]
          refine mul_nonneg (inv_nonneg.mpr hV_pos.le)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      calc ‖ν d * cV r * Rz r‖ * ‖F (d * r)‖
          ≤ Real.log (N : ℝ) * ((KcThm16.Vmass N k lam)⁻¹ *
              ∑ a ∈ Fam, ∑ p ∈ N.primeFactors, if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0) :=
            mul_le_mul hcoef hF_le (norm_nonneg _) hL_pos.le
        _ = _ := by ring
    · rw [ite_eq_right hnc, norm_zero]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hV_pos.le) hL_pos.le)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hsum_le : ‖∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0‖ ≤
      (KcThm16.Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
        ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
          ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
            if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0 := by
    calc _ ≤ ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
              ‖if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => norm_sum_le _ _)
      _ ≤ ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
            (KcThm16.Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
              ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
                if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r hr => hterm d hd r hr
      _ = _ := by
            simp_rw [← Finset.mul_sum]; congr 1
            calc _ = ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
                    ∑ r ∈ Finset.Icc (U₁ + 1) N,
                      (if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = _ := by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hinner_le : ∀ a ∈ Fam, ∀ p ∈ N.primeFactors,
      (∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0) ≤ 2 * Real.sqrt (N : ℝ) := by
    intro a _ p _
    by_cases hap : a * p < N
    · set v := N - a * p
      have hv_pos : 0 < v := by omega
      have hv_le : v ≤ N := Nat.sub_le N (a * p)
      have hcnt : (∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
            if d * r = v ∧ a * p < N then (1 : ℝ) else 0) ≤ (v.divisors.card : ℝ) := by
        have hstep : ∀ d ∈ Finset.Icc (U₁ + 1) N,
            (∑ r ∈ Finset.Icc (U₁ + 1) N, if d * r = v ∧ a * p < N then (1 : ℝ) else 0) ≤
              if d ∈ v.divisors then (1 : ℝ) else 0 := by
          intro d hd
          have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
          by_cases hdvd : d ∣ v
          · have hmem : d ∈ v.divisors := Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
            rw [ite_eq_left hmem]
            have hle1 : (∑ r ∈ Finset.Icc (U₁ + 1) N, if d * r = v ∧ a * p < N then (1 : ℝ) else 0) ≤
                ∑ r ∈ Finset.Icc (U₁ + 1) N, if r = v / d then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun r _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso; apply h2; rw [← h1.1, Nat.mul_div_cancel_left r hd_pos]
              · norm_num
              · exact le_rfl
            refine hle1.trans ?_; rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
          · rw [ite_eq_right (fun hm => hdvd (Nat.mem_divisors.mp hm).1)]
            exact le_of_eq (Finset.sum_eq_zero fun r _ => ite_eq_right (fun h => hdvd ⟨r, h.1.symm⟩))
        calc _ ≤ ∑ d ∈ Finset.Icc (U₁ + 1) N, if d ∈ v.divisors then (1 : ℝ) else 0 :=
              Finset.sum_le_sum hstep
          _ ≤ ∑ d ∈ v.divisors, (1 : ℝ) := by
              rw [← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => (Finset.mem_filter.mp hd).2)
                (fun _ _ _ => zero_le_one)
          _ = (v.divisors.card : ℝ) := by simp
      exact hcnt.trans ((KcThm16.divisors_card_le_two_sqrt v).trans (by gcongr))
    · have h0 : (∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
          if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hap h.2)
      rw [h0]; positivity
  calc _ ≤ (KcThm16.Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
            ∑ _a ∈ Fam, ∑ _p ∈ N.primeFactors, (2 * Real.sqrt (N : ℝ)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun p hp => hinner_le a ha p hp)
            (by positivity))
    _ = (KcThm16.Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
          ((Fam.card : ℝ) * ((N.primeFactors.card : ℝ) * (2 * Real.sqrt (N : ℝ)))) := by
          simp [nsmul_eq_mul]
    _ ≤ (KcThm16.Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
          ((Fam.card : ℝ) * ((2 * Real.log (N : ℝ)) * (2 * Real.sqrt (N : ℝ)))) := by
          have hpf := KcThm16.primeFactors_card_le_two_log hN; gcongr
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
/-- **Signed per-multiplier Corollary 10.6(ii)**: Vaughan assembly with arbitrary signs `|s a| ≤ 1`
and per-`a` interior intervals `[u₁ a, u₂ a] ⊆ [L^(-γ₀) N, (1 - L^(-γ₀)) N]`. -/
theorem cor106_ii_per_a_interval (hGRH : KcThm16.GRHHyp)
    {θ₂ ζ ϱ ι C E γ₀ : ℝ} {k : ℕ}
    (hθ₂0 : 0 < θ₂) (hθ₂half : θ₂ < 1 / 2) (hθζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι0 : 0 < ι) (hθιϱ : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1 - θ₂)
    (hC0 : 0 < C) (hE0 : 0 < E) (hECζ : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (hk : 1 ≤ k)
    (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ B₀' K : ℝ, 2 ≤ B₀' ∧ 0 < K ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → Even N →
        let L := Real.log (N : ℝ)
        ∀ (lam : ℕ → ℝ), KcThm16.Family N k lam B₀' θ₂ →
        ∀ (s : ℕ → ℝ), (∀ a, |s a| ≤ 1) →
        ∀ (u₁ u₂ : ℕ → ℕ),
          (∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
            L ^ (-γ₀) * (N : ℝ) ≤ (u₁ a : ℝ) ∧ u₁ a ≤ u₂ a ∧ (u₂ a : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ)) →
          let Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
          let Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
          |(KcThm16.Vmass N k lam)⁻¹ * ∑ a ∈ Fam, s a *
              (∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
                Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
            (KcThm16.Vmass N k lam)⁻¹ * ∑ a ∈ Fam,
              s a * (KcThm16.Sa N a / (a : ℝ)) * ((u₂ a - u₁ a : ℕ) : ℝ)| ≤
            K * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
  have hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := KcThm16.q7f_of_grh hGRH
  have hRH : KcThm16.RHHyp := KcThm16.rh_of_grh hGRH
  set A : ℝ := E / 2 + C + 10
  have hA : 0 < A := by positivity
  obtain ⟨B₀', K₁, hB₀', hK₁, N₁, _, h103⟩ := prop103_ii_per_a_interval hGRH θ₂ ζ ϱ ι (1 / 11 : ℝ) C E γ₀
    hθ₂0 hθ₂half hθζ hζ1 hι0 hθιϱ hϱ1 (by norm_num) (by norm_num) hC0 hE0 hECζ hγ₀ k hk hk1 hk2
  obtain ⟨N₂, hP83⟩ := prop83_typeI_log_per_a hGRH hQ7f hk hB₀' hθ₂0 hθ₂half hθζ hζ1
    (by linarith : 0 < γ₀) hA
  obtain ⟨C_θ, hC_θ, hθ⟩ := KcThm16.theta_interval_grh hGRH
  obtain ⟨N₃, _, hvarsig⟩ := KcThm16.Sieve.varsigma_primes_le hRH
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_base : ∀ᶠ N : ℕ in atTop,
      max (max N₁ N₂) (max N₃ 1024) ≤ N ∧ Real.exp 20 ≤ Real.log (N : ℝ) :=
    (eventually_ge_atTop _).and (hL_tend.eventually_ge_atTop (Real.exp 20))
  have hev_u1 : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ∧
      2 ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ ∧
      (N : ℝ) ^ ((1 : ℝ) / 10) < Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) ∧
      Real.exp (Real.log (N : ℝ) ^ ζ) < Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) ∧
      (1 : ℝ) ≤ Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) := by
    have hpow1 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
      have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 110)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 110)).comp tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 2] with N hN h2
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      calc (2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 11)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 110) * (N : ℝ) ^ ((1 : ℝ) / 11) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (N : ℝ) ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hNpos]; norm_num
    have hlog_pow : ∀ᶠ N : ℕ in atTop,
        Real.log (N : ℝ) ^ γ₀ < (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
        Real.log (N : ℝ) ^ ζ ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
      have h1 := ((isLittleO_log_rpow_rpow_atTop γ₀ (by norm_num : (0 : ℝ) < 1 / 2)).bound
        (by norm_num : (0 : ℝ) < 1 / 4))
      have h2 := ((tendsto_rpow_atTop (sub_pos.mpr hζ1)).comp hL_tend).eventually (eventually_ge_atTop (4 : ℝ))
      filter_upwards [eventually_ge_atTop 4,
        tendsto_natCast_atTop_atTop.eventually h1, h2] with N hN h1' h2'
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h1'
      have h2'' : Real.log (N : ℝ) ^ ζ ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hLpos.le ζ)
        dsimp only [Function.comp] at hmul
        rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul; linarith
      exact ⟨by linarith [Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 2)], h2''⟩
    filter_upwards [eventually_ge_atTop 1024, hpow1, hlog_pow] with N hN hp1 ⟨hlg, hlz⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hN11_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 11) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hfl_ge : (N : ℝ) ^ ((1 : ℝ) / 10) - 1 < (⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 10))]
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by linarith
    have h2 : 2 ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ := Nat.le_floor (by linarith)
    have hLg_pos : 0 < Real.log (N : ℝ) ^ γ₀ := Real.rpow_pos_of_pos hLpos γ₀
    have hN_half_lt : (2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) < Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) := by
      rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, lt_div_iff₀ hLg_pos]
      have hmul : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hpos : 0 < (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hNpos _
      nlinarith
    have hN10_lt : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hexp_le : Real.exp (Real.log (N : ℝ) ^ ζ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
    have hN14_le : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hN12_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    exact ⟨h1, h2, by linarith, by linarith, by linarith⟩
  have hev_err : ∀ᶠ N : ℕ in atTop,
      ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
        (N : ℝ) ^ ((3 : ℝ) / 4) * Real.log (N : ℝ) ^ 4 ≤ (N : ℝ) * Real.log (N : ℝ) ^ (-A) := by
    have h1 := ((tendsto_rpow_atTop (sub_pos.mpr (by linarith : θ₂ < 1))).comp hL_tend).eventually
      (eventually_ge_atTop (24 : ℝ))
    have h2 := (isLittleO_log_rpow_rpow_atTop (A + 4) (by norm_num : (0 : ℝ) < 1 / 8)).bound
      (show (0 : ℝ) < 1 / (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) by positivity)
    filter_upwards [eventually_ge_atTop 4, h1, tendsto_natCast_atTop_atTop.eventually h2] with N hN h1' h2'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h1'' : 3 * Real.log (N : ℝ) ^ θ₂ ≤ (1 / 8 : ℝ) * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hLpos.le θ₂)
      dsimp only [Function.comp] at hmul
      rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h2'
    have hexp : Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
    have hLA : ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.log (N : ℝ) ^ (A + 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
      have hpos : (0 : ℝ) < ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by positivity
      have := mul_le_mul_of_nonneg_left h2' hpos.le
      calc _ ≤ (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * (1 / (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * (N : ℝ) ^ ((1 : ℝ) / 8)) := this
        _ = (N : ℝ) ^ ((1 : ℝ) / 8) := by field_simp [hpos.ne']
    have hLA_pos : 0 < Real.log (N : ℝ) ^ A := Real.rpow_pos_of_pos hLpos A
    rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, le_div_iff₀ hLA_pos]
    have hL4 : Real.log (N : ℝ) ^ 4 * Real.log (N : ℝ) ^ A = Real.log (N : ℝ) ^ (A + 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]; congr 1; push_cast; ring
    have hNpow : (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    calc _ = Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
            (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * (Real.log (N : ℝ) ^ 4 * Real.log (N : ℝ) ^ A)) *
            (N : ℝ) ^ ((3 : ℝ) / 4) := by ring
      _ = Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
            (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.log (N : ℝ) ^ (A + 4)) *
            (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [hL4]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((3 : ℝ) / 4) := by gcongr
      _ = (N : ℝ) := hNpow
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_base.and (hev_u1.and hev_err))
  refine ⟨B₀', 12 * (γ₀ + 3) * K₁ + 4, hB₀', by positivity, N₀, ?_⟩
  intro N hN hEven
  obtain ⟨⟨hNmax, hL20⟩, ⟨⟨hU11, hU2, hV0_lt, hz_lt, hu1_ge1⟩, herr_abs⟩⟩ := hN₀ N hN
  dsimp only
  set L := Real.log (N : ℝ)
  set z := Real.exp (L ^ ζ)
  set U₁ := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNmax
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNmax
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNmax
  have hN1024 : 1024 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNmax
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hL20
  have hL_ge4 : 4 ≤ L := by linarith [exp_twenty_ge]
  have hL_ge_e2 : Real.exp 2 ≤ L := le_trans (Real.exp_le_exp.mpr (by norm_num)) hL20
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 20) hL20
    rw [Real.log_exp] at this; linarith
  intro lam hF s hs u₁ u₂ hu
  set Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
  set V := KcThm16.Vmass N k lam
  set Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
  set u₁_min : ℕ := ⌈L ^ (-γ₀) * (N : ℝ)⌉₊
  have hu₁_min_lo : L ^ (-γ₀) * (N : ℝ) ≤ (u₁_min : ℝ) := Nat.le_ceil _
  have hu_valid : ∀ a ∈ Fam, 1 ≤ u₁ a ∧ u₁ a ≤ u₂ a ∧ u₂ a < N ∧ u₁_min ≤ u₁ a := by
    intro a ha
    obtain ⟨hlo, h12, hhi⟩ := hu a ha
    have h1 : 1 ≤ u₁ a := by exact_mod_cast (hu1_ge1.trans hlo)
    have h2 : u₂ a < N := by
      have hsub : (1 - L ^ (-γ₀)) * (N : ℝ) < (N : ℝ) := by
        have : 0 < L ^ (-γ₀) * (N : ℝ) := by positivity
        linarith
      exact_mod_cast lt_of_le_of_lt hhi hsub
    exact ⟨h1, h12, h2, Nat.ceil_le.mpr hlo⟩
  obtain ⟨ha_props, hcard_Fam, hsum_inv, hV_lo, _⟩ :=
    family_basic_bounds hk hB₀' hθ₂0 hθ₂half (by omega) hL20 hF
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hV_inv_le : V⁻¹ ≤ (30 : ℝ) ^ k := by
    have h1 : (1 / 30 : ℝ) ^ k = ((30 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [h1] at hV_lo
    exact inv_le_of_inv_le₀ (by positivity) hV_lo
  have hΛ_ge3 : (3 : ℝ) ≤ Λsum / Real.log 2 + 3 := by
    have hlam_nn : ∀ i : Fin k, 0 ≤ lam ((i : ℕ) + 1) := fun i => by
      have h1 := lam_one_pos hF (by linarith) (by omega : 3 ≤ N)
      have h2 := lam_one_le hF (by linarith) (by omega : 3 ≤ N) ((i : ℕ) + 1) (by omega) (by omega)
      linarith
    have hsum_nn : 0 ≤ Λsum := Finset.sum_nonneg fun i _ => hlam_nn i
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ Λsum / Real.log 2 := div_nonneg hsum_nn hlog2_pos.le
    linarith
  have hLA_le_main : (N : ℝ) * L ^ (-A) ≤
      (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
    have hexp_le : L ^ (-A) ≤ L ^ (5 / 2 - C - E / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [A]; linarith)
    have hlogsq : (1 : ℝ) ≤ (Real.log L) ^ 2 := one_le_pow₀ hlogL_ge1
    have h1 : (N : ℝ) * L ^ (-A) ≤ (N : ℝ) * L ^ (5 / 2 - C - E / 2) :=
      mul_le_mul_of_nonneg_left hexp_le hNpos.le
    have hX_nn : 0 ≤ (N : ℝ) * L ^ (5 / 2 - C - E / 2) :=
      mul_nonneg hNpos.le (Real.rpow_nonneg hLpos.le _)
    have h2 : (1 : ℝ) * ((N : ℝ) * L ^ (5 / 2 - C - E / 2)) * 1 ≤
        (Λsum / Real.log 2 + 3) * ((N : ℝ) * L ^ (5 / 2 - C - E / 2)) * (Real.log L) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hΛ_ge3]) hX_nn) hlogsq zero_le_one
        (mul_nonneg (by linarith only [hΛ_ge3]) hX_nn)
    linarith only [h1, h2]
  -- Define F and Flog and apply Vaughan's identity
  let F : ℕ → ℂ := fun v => GextInt N k lam s u₁ u₂ (KcThm16.cLog N) v
  let Flog : ℕ → ℝ := fun v => V⁻¹ * ∑ a ∈ Fam, s a * Fa N a (u₁ a) (u₂ a) v
  have hF_zero_of_lt : ∀ v : ℕ, v < u₁_min → F v = 0 := by
    intro v hv
    dsimp only [F]; unfold GextInt
    split_ifs with hlt
    · rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun a ha => ?_
      have haFam : a ∈ Fam := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩
      have hmin := (hu_valid a haFam).2.2.2
      exact ite_eq_right (fun h => by omega)
    · rfl
  have hF_zero_of_ge : ∀ v : ℕ, N ≤ v → F v = 0 := by
    intro v hv; dsimp only [F]; unfold GextInt; rw [ite_eq_right (by omega)]
  have hF_supp : ∀ v : ℕ, F v ≠ 0 → (N : ℝ) ^ ((1 : ℝ) / 10) < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ) := by
    intro v hv
    have hv_ge : u₁_min ≤ v := by by_contra h; exact hv (hF_zero_of_lt v (by omega))
    have hv_lt : v < N := by by_contra h; exact hv (hF_zero_of_ge v (by omega))
    exact ⟨lt_of_lt_of_le (lt_of_lt_of_le hV0_lt hu₁_min_lo) (by exact_mod_cast hv_ge),
           by exact_mod_cast hv_lt.le⟩
  have hvaugh := KcThm16.Inputs.vaughan_tenth ζ (lt_trans hθ₂0 hθζ) hζ1 N (by omega) hEven F hF_supp
  dsimp only at hvaugh
  have hLF : ∀ v : ℕ, ((L : ℝ) : ℂ) * F v = (Flog v : ℂ) := fun v =>
    GextInt_cLog_eq_Flog (by omega)
  set Rz : ℕ → ℂ := fun n => if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0
  set ν : ℕ → ℂ := fun n => ((μ n : ℤ) : ℂ) * Rz n
  set cV : ℕ → ℂ := fun r => ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)),
    ((Λ ℓ : ℝ) : ℂ)
  have hRz_cast : ∀ n : ℕ, Rz n = ((RzR z n : ℝ) : ℂ) := fun n => by
    dsimp only [Rz]; unfold RzR; split_ifs <;> simp
  set LHS_R := ∑ v ∈ Finset.Icc 1 N, Λ v * RzR z v * Flog v
  set T1_R := ∑ d ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
      ((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) * Flog (d * g)
  set T2_R := ∑ d ∈ Finset.Icc 1 U₁, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
      ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g * Flog (d * ℓ * g)
  set T3_C := ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
      ν d * cV r * Rz r * F (d * r)
  have hvaugh_mul : ((LHS_R - (T1_R - T2_R) : ℝ) : ℂ) = ((L : ℝ) : ℂ) * T3_C := by
    have hmul := congrArg (fun x : ℂ => ((L : ℝ) : ℂ) * x) hvaugh
    have hLHS_eq : ((L : ℝ) : ℂ) * (∑ v ∈ Finset.Icc 1 N, ((Λ v : ℝ) : ℂ) * Rz v * F v) = (LHS_R : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show ((L : ℝ) : ℂ) * (((Λ v : ℝ) : ℂ) * Rz v * F v) =
          ((Λ v : ℝ) : ℂ) * Rz v * (((L : ℝ) : ℂ) * F v) by ring, hLF v, hRz_cast v]
      push_cast; ring
    have hT1_eq : ((L : ℝ) : ℂ) * (∑ d ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
        ν d * Rz g * ((Real.log (g : ℝ)) : ℂ) * F (d * g)) = (T1_R : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [ν]
      rw [show ((L : ℝ) : ℂ) * (((μ d : ℤ) : ℂ) * Rz d * Rz g * ((Real.log (g : ℝ)) : ℂ) * F (d * g)) =
          ((μ d : ℤ) : ℂ) * Rz d * Rz g * ((Real.log (g : ℝ)) : ℂ) * (((L : ℝ) : ℂ) * F (d * g)) by ring,
        hLF (d * g), hRz_cast d, hRz_cast g]
      push_cast; ring
    have hT2_eq : ((L : ℝ) : ℂ) * (∑ d ∈ Finset.Icc 1 U₁, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
        ((μ d : ℤ) : ℂ) * ((Λ ℓ : ℝ) : ℂ) * Rz (d * ℓ) * Rz g * F (d * ℓ * g)) = (T2_R : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [show ((L : ℝ) : ℂ) * (((μ d : ℤ) : ℂ) * ((Λ ℓ : ℝ) : ℂ) * Rz (d * ℓ) * Rz g * F (d * ℓ * g)) =
          ((μ d : ℤ) : ℂ) * ((Λ ℓ : ℝ) : ℂ) * Rz (d * ℓ) * Rz g * (((L : ℝ) : ℂ) * F (d * ℓ * g)) by ring,
        hLF (d * ℓ * g), hRz_cast (d * ℓ), hRz_cast g]
      push_cast; ring
    rw [mul_add, mul_sub, hLHS_eq, hT1_eq, hT2_eq] at hmul
    rw [Complex.ofReal_sub, Complex.ofReal_sub]
    linear_combination hmul
  have hLHS_sub_T12 : |LHS_R - (T1_R - T2_R)| = L * ‖T3_C‖ := by
    have h := congrArg norm hvaugh_mul
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hLpos] at h
    exact h
  -- Step 1: Bound L * ‖T3_C‖
  have hT3_bound : L * ‖T3_C‖ ≤
      12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 +
        (N : ℝ) * L ^ (-A) := by
    set T3_cop := ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0
    set T3_nc := ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0
    have hsplit_T3 : T3_C = T3_cop + T3_nc := by
      dsimp only [T3_C, T3_cop, T3_nc]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by by_cases hc : Nat.Coprime d N ∧ Nat.Coprime r N <;> simp [hc]
    have hnc_le : L * ‖T3_nc‖ ≤ (N : ℝ) * L ^ (-A) := by
      have hnc0 := noncoprime_typeII_per_a_bound (N := N) (k := k) (U₁ := U₁) (lam := lam) (z := z)
        (s := s) (u₁ := u₁) (u₂ := u₂) (by omega) (by omega) hV_pos hs
        (fun a ha => (hu_valid a ha).1) (fun a ha => (ha_props a ha).2.2.1)
      have h1 : L * ‖T3_nc‖ ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 3) := by
        calc L * ‖T3_nc‖ ≤ L * (V⁻¹ * (Fam.card : ℝ) * (4 * Real.sqrt (N : ℝ) * L ^ 2)) :=
              mul_le_mul_of_nonneg_left hnc0 hLpos.le
          _ ≤ L * ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 2)) := by gcongr
          _ = (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 3) := by ring
      have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have hL3_le : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2k_le : (30 : ℝ) ^ k * 4 ≤ ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hc : 4 ≤ (2 : ℝ) ^ k * (256 * (C_θ + 1)) :=
          (show (4 : ℝ) ≤ 1 * (256 * (C_θ + 1)) by linarith only [hC_θ]).trans
            (mul_le_mul_of_nonneg_right hpow (by positivity))
        linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (30 : ℝ) ^ k by positivity)]
      calc L * ‖T3_nc‖ ≤ ((30 : ℝ) ^ k * 4) * Real.exp (3 * L ^ θ₂) * Real.sqrt (N : ℝ) * L ^ 3 := by
            linarith only [h1]
        _ ≤ (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((3 : ℝ) / 4) * L ^ 4 := by gcongr
        _ ≤ (N : ℝ) * L ^ (-A) := herr_abs
    -- Dyadic decomposition of T3_cop using u₁_min
    set J := Nat.log 2 N + 1
    set active := (Finset.range J ×ˢ Finset.range J).filter
      (fun js => u₁_min ≤ 4 * (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2) ∧ (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2) < N)
    have hcop_dyad : T3_cop = ∑ js ∈ active,
        ∑ d ∈ Finset.Ioc (U₁ * 2 ^ js.1) (2 * (U₁ * 2 ^ js.1)),
          ∑ r ∈ Finset.Ioc (U₁ * 2 ^ js.2) (2 * (U₁ * 2 ^ js.2)),
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0 := by
      have hstep1 : T3_cop = ∑ j ∈ Finset.range J, ∑ d ∈ Finset.Ioc (U₁ * 2 ^ j) (2 * (U₁ * 2 ^ j)),
          ∑ r ∈ Finset.Icc (U₁ + 1) N,
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0 := by
        refine KcThm16.dyadic_partition_sum (by omega : 1 ≤ U₁) _ fun d hdN => ?_
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
        have hF0 : F (d * r) = 0 := hF_zero_of_ge (d * r) (by nlinarith)
        simp [hF0]
      have hstep2 : ∀ j ∈ Finset.range J, ∀ d ∈ Finset.Ioc (U₁ * 2 ^ j) (2 * (U₁ * 2 ^ j)),
          (∑ r ∈ Finset.Icc (U₁ + 1) N,
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0) =
          ∑ s' ∈ Finset.range J, ∑ r ∈ Finset.Ioc (U₁ * 2 ^ s') (2 * (U₁ * 2 ^ s')),
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0 := by
        intro j _ d hd
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        refine KcThm16.dyadic_partition_sum (by omega : 1 ≤ U₁) _ fun r hrN => ?_
        have hF0 : F (d * r) = 0 := hF_zero_of_ge (d * r) (by nlinarith)
        simp [hF0]
      rw [hstep1]
      have hstep3 : (∑ j ∈ Finset.range J, ∑ d ∈ Finset.Ioc (U₁ * 2 ^ j) (2 * (U₁ * 2 ^ j)),
            ∑ r ∈ Finset.Icc (U₁ + 1) N,
              if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0) =
          ∑ js ∈ Finset.range J ×ˢ Finset.range J,
            ∑ d ∈ Finset.Ioc (U₁ * 2 ^ js.1) (2 * (U₁ * 2 ^ js.1)),
              ∑ r ∈ Finset.Ioc (U₁ * 2 ^ js.2) (2 * (U₁ * 2 ^ js.2)),
                if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_congr rfl fun d hd => hstep2 j hj d hd, Finset.sum_comm]
      rw [hstep3]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun js hjs hnot => ?_
      have hfail : ¬ (u₁_min ≤ 4 * (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2) ∧ (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2) < N) :=
        fun h => hnot (Finset.mem_filter.mpr ⟨hjs, h⟩)
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      have hdI := Finset.mem_Ioc.mp hd; have hrI := Finset.mem_Ioc.mp hr
      have hF0 : F (d * r) = 0 := by
        by_cases hlt : u₁_min ≤ 4 * (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2)
        · have hge : N ≤ (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2) := by omega
          have : (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2) < d * r := Nat.mul_lt_mul'' hdI.1 hrI.1
          exact hF_zero_of_ge (d * r) (by omega)
        · have : d * r ≤ (2 * (U₁ * 2 ^ js.1)) * (2 * (U₁ * 2 ^ js.2)) := Nat.mul_le_mul hdI.2 hrI.2
          exact hF_zero_of_lt (d * r) (by linarith)
      simp [hF0]
    have hbox_le : ∀ js ∈ active,
        L * ‖∑ d ∈ Finset.Ioc (U₁ * 2 ^ js.1) (2 * (U₁ * 2 ^ js.1)),
          ∑ r ∈ Finset.Ioc (U₁ * 2 ^ js.2) (2 * (U₁ * 2 ^ js.2)),
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0‖ ≤
          3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (3 / 2 - C - E / 2) * Real.log L := by
      intro js hjs
      have hact := (Finset.mem_filter.mp hjs).2
      set M₁ := U₁ * 2 ^ js.1
      set M₂ := U₁ * 2 ^ js.2
      have hM₁_ge : (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (M₁ : ℝ) :=
        hU11.trans (by exact_mod_cast Nat.le_mul_of_pos_right U₁ (pow_pos (by norm_num) _))
      have hM₂_ge : (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (M₂ : ℝ) :=
        hU11.trans (by exact_mod_cast Nat.le_mul_of_pos_right U₁ (pow_pos (by norm_num) _))
      have hM₁M₂_lo : (N : ℝ) * L ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
        have h1 : L ^ (-γ₀) * (N : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) :=
          hu₁_min_lo.trans (by exact_mod_cast (by linarith [hact.1] : u₁_min ≤ 4 * (M₁ * M₂)))
        have h2 : L ^ (-γ₀ - 1) = L ^ (-γ₀) * L⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add hLpos, Real.rpow_neg_one]
        have hinv : L⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hL_ge4
        rw [h2]
        calc (N : ℝ) * (L ^ (-γ₀) * L⁻¹) = (L ^ (-γ₀) * (N : ℝ)) * L⁻¹ := by ring
          _ ≤ (4 * ((M₁ : ℝ) * (M₂ : ℝ))) * (1 / 4) := mul_le_mul h1 hinv (by positivity) (by positivity)
          _ = (M₁ : ℝ) * (M₂ : ℝ) := by ring
      have hM₁M₂_hi : (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hact.2.le
      have h2M₂_le_N : 2 * M₂ ≤ N := by
        have hM₁_ge2 : 2 ≤ M₁ := le_trans hU2 (Nat.le_mul_of_pos_right U₁ (pow_pos (by norm_num) _))
        have : 2 * M₂ ≤ M₁ * M₂ := Nat.mul_le_mul_right M₂ hM₁_ge2
        omega
      have hrng : KcThm16.Ranges103 N (1 / 11 : ℝ) γ₀ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) :=
        ⟨hM₁_ge, hM₂_ge, hM₁M₂_lo, hM₁M₂_hi, le_rfl, by omega, le_rfl, le_rfl, by omega, le_rfl⟩
      let β : ℕ → ℂ := fun n =>
        if M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ) then
          ((L ^ (C - 1) : ℝ) : ℂ) * cV n
        else 0
      have hβ_supp : ∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ) := by
        intro n hn; by_contra h; exact hn (ite_eq_right h)
      have hβ_norm : ∀ n, ‖β n‖ ≤ L ^ C := by
        intro n; dsimp only [β]
        split_ifs with h
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _)]
          have hn1 : 1 ≤ n := by omega
          have hnN : n ≤ N := h.2.1.trans h2M₂_le_N
          have hcVn : ‖cV n‖ ≤ L := by
            dsimp only [cV]
            calc _ ≤ ∑ ℓ ∈ n.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ‖((Λ ℓ : ℝ) : ℂ)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ ℓ ∈ n.divisors, Λ ℓ := by
                  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ => norm_nonneg _)).trans_eq ?_
                  refine Finset.sum_congr rfl fun ℓ _ => ?_
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              _ = Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_sum
              _ ≤ L := Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
          calc L ^ (C - 1) * ‖cV n‖ ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcVn (by positivity)
            _ = L ^ C := by
                conv_lhs => arg 2; rw [← Real.rpow_one L]
                rw [← Real.rpow_add hLpos]; congr 1; ring
        · rw [norm_zero]; positivity
      have h103_box := h103 N hN1 hEven lam hF M₁ M₂ hrng β hβ_supp hβ_norm s hs u₁ u₂
        (fun a ha => ⟨(hu_valid a ha).1, (hu_valid a ha).2.1, (hu_valid a ha).2.2.1⟩)
        (KcThm16.cLog N) (KcThm16.cLog_norm_le_one (by omega))
      dsimp only at h103_box
      have hscale : (∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0) =
          ((L ^ (1 - C) : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            (if M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) then
              ((μ m : ℤ) : ℂ) else 0) * β n * GextInt N k lam s u₁ u₂ (KcThm16.cLog N) (m * n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hdI := Finset.mem_Ioc.mp hd; have hrI := Finset.mem_Ioc.mp hr
        have hLcancel : ((L ^ (1 - C) : ℝ) : ℂ) * ((L ^ (C - 1) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.rpow_add hLpos, show (1 - C) + (C - 1) = 0 by ring,
            Real.rpow_zero, Complex.ofReal_one]
        dsimp only [ν, Rz, F, β]
        by_cases hcd : Nat.Coprime d N
        · by_cases hcr : Nat.Coprime r N
          · by_cases hzd : ∀ p ∈ d.primeFactors, z < (p : ℝ)
            · by_cases hzr : ∀ p ∈ r.primeFactors, z < (p : ℝ)
              · simp only [ite_eq_left (And.intro hcd hcr), ite_eq_left hzd, ite_eq_left hzr,
                  ite_eq_left (show M₁ < d ∧ d ≤ 2 * M₁ ∧ Nat.Coprime d N ∧ ∀ p ∈ d.primeFactors, z < (p : ℝ)
                    from ⟨hdI.1, hdI.2, hcd, hzd⟩),
                  ite_eq_left (show M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N ∧ ∀ p ∈ r.primeFactors, z < (p : ℝ)
                    from ⟨hrI.1, hrI.2, hcr, hzr⟩), mul_one]
                linear_combination (-(((μ d : ℤ) : ℂ) * cV r *
                  GextInt N k lam s u₁ u₂ (KcThm16.cLog N) (d * r))) * hLcancel
              · simp only [ite_eq_left (And.intro hcd hcr), ite_eq_left hzd, ite_eq_right hzr,
                  ite_eq_right (show ¬ (M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N ∧
                    ∀ p ∈ r.primeFactors, z < (p : ℝ)) from fun h => hzr h.2.2.2),
                  mul_zero, zero_mul]
            · simp only [ite_eq_left (And.intro hcd hcr), ite_eq_right hzd,
                ite_eq_right (show ¬ (M₁ < d ∧ d ≤ 2 * M₁ ∧ Nat.Coprime d N ∧
                  ∀ p ∈ d.primeFactors, z < (p : ℝ)) from fun h => hzd h.2.2.2),
                mul_zero, zero_mul]
          · simp only [ite_eq_right (fun h : Nat.Coprime d N ∧ Nat.Coprime r N => hcr h.2),
              ite_eq_right (show ¬ (M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N ∧
                ∀ p ∈ r.primeFactors, z < (p : ℝ)) from fun h => hcr h.2.2.1),
              mul_zero, zero_mul]
        · simp only [ite_eq_right (fun h : Nat.Coprime d N ∧ Nat.Coprime r N => hcd h.1),
            ite_eq_right (show ¬ (M₁ < d ∧ d ≤ 2 * M₁ ∧ Nat.Coprime d N ∧
              ∀ p ∈ d.primeFactors, z < (p : ℝ)) from fun h => hcd h.2.2.1),
            mul_zero, zero_mul]
      have hvs := hvarsig N hN3 (KcThm16.cLog N) (KcThm16.cLog_norm_le_one (by omega))
        (KcThm16.cLog_eq_zero_of_not_prime N)
      have hvs_add : KcThm16.varsigma N (KcThm16.cLog N) + L ^ (-1 : ℝ) ≤ 3 * L ^ (-(1 : ℝ) / 2) := by
        have h1 : L ^ (-1 : ℝ) ≤ L ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _)]
      have hLpow : L * L ^ (1 - C) * L ^ (-E / 2) * L ^ (-(1 : ℝ) / 2) = L ^ (3 / 2 - C - E / 2) := by
        conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      calc L * (L ^ (1 - C) * ‖_‖)
          ≤ L * (L ^ (1 - C) * (K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) *
              (KcThm16.varsigma N (KcThm16.cLog N) + L ^ (-1 : ℝ)) * Real.log L)) := by gcongr
        _ ≤ L * (L ^ (1 - C) * (K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) *
              (3 * L ^ (-(1 : ℝ) / 2)) * Real.log L)) := by gcongr
        _ = 3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
              (L * L ^ (1 - C) * L ^ (-E / 2) * L ^ (-(1 : ℝ) / 2)) * Real.log L := by ring
        _ = 3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (3 / 2 - C - E / 2) * Real.log L := by rw [hLpow]
    have hcop_le : L * ‖T3_cop‖ ≤
        12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
      have hact_card := KcThm16.active_dyadic_boxes_card_le (N := N) (U := U₁) (u₁ := u₁_min) (γ₀ := γ₀)
        (by omega) (by omega) hγ₀ hL_ge_e2 hu₁_min_lo
      have hLpow : L * L ^ (3 / 2 - C - E / 2) = L ^ (5 / 2 - C - E / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [hcop_dyad]
      calc L * ‖∑ js ∈ active, _‖
          ≤ ∑ js ∈ active, L * ‖_‖ := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hLpos.le
        _ ≤ ∑ _js ∈ active, (3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (3 / 2 - C - E / 2) * Real.log L) :=
            Finset.sum_le_sum hbox_le
        _ = (active.card : ℝ) * (3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (3 / 2 - C - E / 2) * Real.log L) := by simp
        _ ≤ (4 * (γ₀ + 3) * L * Real.log L) *
              (3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (3 / 2 - C - E / 2) * Real.log L) :=
            mul_le_mul_of_nonneg_right hact_card (by positivity)
        _ = 12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
              (L * L ^ (3 / 2 - C - E / 2)) * (Real.log L) ^ 2 := by ring
        _ = _ := by rw [hLpow]
    calc L * ‖T3_C‖ = L * ‖T3_cop + T3_nc‖ := by rw [hsplit_T3]
      _ ≤ L * (‖T3_cop‖ + ‖T3_nc‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hLpos.le
      _ = L * ‖T3_cop‖ + L * ‖T3_nc‖ := by ring
      _ ≤ _ := add_le_add hcop_le hnc_le
  -- Step 2: Type I evaluation
  have hT12_eval : |(T1_R - T2_R) - V⁻¹ * ∑ a ∈ Fam, s a * KcThm16.Sa N a *
        ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ a ≤ N - a * q ∧ N - a * q ≤ u₂ a)).filter Nat.Prime,
          Real.log (q : ℝ)| ≤ (N : ℝ) * L ^ (-A) :=
    hP83 N hN2 hEven lam hF s hs u₁ u₂ hu
  -- Step 3: Replace inner prime-log sum by (u₂ a - u₁ a) / a via theta_interval_grh
  have htheta_err : |V⁻¹ * ∑ a ∈ Fam, s a * KcThm16.Sa N a *
        (∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ a ≤ N - a * q ∧ N - a * q ≤ u₂ a)).filter Nat.Prime,
          Real.log (q : ℝ)) -
      V⁻¹ * ∑ a ∈ Fam, s a * (KcThm16.Sa N a / (a : ℝ)) * ((u₂ a - u₁ a : ℕ) : ℝ)| ≤
      (N : ℝ) * L ^ (-A) := by
    have hrew : V⁻¹ * ∑ a ∈ Fam, s a * KcThm16.Sa N a *
          (∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ a ≤ N - a * q ∧ N - a * q ≤ u₂ a)).filter Nat.Prime,
            Real.log (q : ℝ)) -
        V⁻¹ * ∑ a ∈ Fam, s a * (KcThm16.Sa N a / (a : ℝ)) * ((u₂ a - u₁ a : ℕ) : ℝ) =
        V⁻¹ * ∑ a ∈ Fam, s a * KcThm16.Sa N a *
          ((∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ a ≤ N - a * q ∧ N - a * q ≤ u₂ a)).filter Nat.Prime,
            Real.log (q : ℝ)) - ((u₂ a - u₁ a : ℕ) : ℝ) / (a : ℝ)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hSa_nn : ∀ a ∈ Fam, 0 ≤ KcThm16.Sa N a := fun a ha => by
      have ha_p := ha_props a ha
      have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
      unfold KcThm16.Sa
      refine mul_nonneg (by linarith [KcThm16.Sval_ge_half N]) (Finset.prod_nonneg fun p hp => ?_)
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := fun h2 => by
        subst h2; have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h2N
        rw [ha_p.2.2.1.gcd_eq_one] at this; omega
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
      exact div_nonneg (by linarith) (by linarith)
    have hterm_th : ∀ a ∈ Fam,
        |s a * KcThm16.Sa N a * ((∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ a ≤ N - a * q ∧ N - a * q ≤ u₂ a)).filter Nat.Prime,
            Real.log (q : ℝ)) - ((u₂ a - u₁ a : ℕ) : ℝ) / (a : ℝ))| ≤
          (4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4)) *
            ((4 * C_θ + 6) * Real.sqrt (N : ℝ) * L ^ 2) := by
      intro a ha
      have ha_p := ha_props a ha
      have ha_card : a.primeFactors.card = k := (Finset.mem_filter.mp ha).2.2.1
      have hSa_le := KcThm16.Sa_le_bound (by omega : 1 ≤ N) hEven ha_p.2.2.1 ha_card
      obtain ⟨hu1, hu12, hu2, _⟩ := hu_valid a ha
      have hth_a := hθ N a (u₁ a) (u₂ a) (by omega) ha_p.1 hu1 hu12 hu2
      have hsq_le : Real.sqrt ((N : ℝ) / (a : ℝ)) ≤ Real.sqrt (N : ℝ) :=
        Real.sqrt_le_sqrt (div_le_self hNpos.le (by exact_mod_cast ha_p.1))
      have hlogsq : (Real.log (2 * (N : ℝ))) ^ 2 ≤ 4 * L ^ 2 := by
        have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        have hnn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
        nlinarith
      have hsq_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt zero_le_one hNpos.le]; exact_mod_cast (by omega : 1 ≤ N)
      have hth_bd : C_θ * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 + 6 * L ≤
          (4 * C_θ + 6) * Real.sqrt (N : ℝ) * L ^ 2 := by
        have h1 : C_θ * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 ≤
            4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 := by
          calc _ ≤ C_θ * Real.sqrt (N : ℝ) * (4 * L ^ 2) := by gcongr
            _ = 4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 := by ring
        have h2 : 6 * L ≤ 6 * Real.sqrt (N : ℝ) * L ^ 2 := by
          have : L ≤ Real.sqrt (N : ℝ) * L ^ 2 := by nlinarith
          linarith
        linarith
      rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (hSa_nn a ha)]
      exact (mul_le_of_le_one_left (mul_nonneg (hSa_nn a ha) (abs_nonneg _)) (hs a)).trans
        (mul_le_mul hSa_le (hth_a.trans hth_bd) (abs_nonneg _) (by positivity))
    have hN34 : (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
    have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hconst_le : (30 : ℝ) ^ k * (4 * (2 : ℝ) ^ k * (4 * C_θ + 6)) ≤
        ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by
      have hc : 4 * (4 * C_θ + 6) ≤ 256 * (C_θ + 1) := by linarith only [hC_θ]
      linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (30 : ℝ) ^ k * (2 : ℝ) ^ k by positivity)]
    calc V⁻¹ * |∑ a ∈ Fam, _|
        ≤ (30 : ℝ) ^ k * ∑ _a ∈ Fam, ((4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4)) *
            ((4 * C_θ + 6) * Real.sqrt (N : ℝ) * L ^ 2)) :=
          mul_le_mul hV_inv_le ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_th))
            (abs_nonneg _) (by positivity)
      _ = (30 : ℝ) ^ k * (Fam.card : ℝ) *
            ((4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4)) * ((4 * C_θ + 6) * Real.sqrt (N : ℝ) * L ^ 2)) := by
          simp [nsmul_eq_mul]; ring
      _ ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) *
            ((4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4)) * ((4 * C_θ + 6) * Real.sqrt (N : ℝ) * L ^ 2)) := by gcongr
      _ = ((30 : ℝ) ^ k * (4 * (2 : ℝ) ^ k * (4 * C_θ + 6))) * Real.exp (3 * L ^ θ₂) *
            ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ)) * L ^ 2 := by ring
      _ ≤ (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((3 : ℝ) / 4) * L ^ 4 := by
          rw [hN34]; gcongr
      _ ≤ (N : ℝ) * L ^ (-A) := herr_abs
  -- Step 4: Compare LHS_R with the target prime sum S_prime
  set S_prime := V⁻¹ * ∑ a ∈ Fam, s a *
      ∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
        Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  have hS_prime_eq : S_prime = ∑ v ∈ (Finset.Icc u₁_min (N - 1)).filter Nat.Prime,
      Real.log (v : ℝ) * Flog v := by
    dsimp only [S_prime, Flog]
    rw [Finset.mul_sum]
    have hswap : (∑ a ∈ Fam, V⁻¹ * (s a * ∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter
          (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ))) =
        ∑ a ∈ Fam, ∑ v ∈ (Finset.Icc u₁_min (N - 1)).filter Nat.Prime,
          Real.log (v : ℝ) * (V⁻¹ * (s a * Fa N a (u₁ a) (u₂ a) v)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨hu1, hu12, hu2, hmin⟩ := hu_valid a ha
      rw [← mul_assoc, Finset.mul_sum]
      have hsub : (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime) =
          ((Finset.Icc u₁_min (N - 1)).filter Nat.Prime).filter
            (fun p => u₁ a ≤ p ∧ p ≤ u₂ a ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp, hd, hq⟩
          exact ⟨⟨⟨by omega, by omega⟩, hp⟩, h1, h2, hd, hq⟩
        · rintro ⟨⟨_, hp⟩, h1, h2, hd, hq⟩
          exact ⟨⟨h1, h2⟩, hp, hd, hq⟩
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv_lt : v < N := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2; omega
      unfold Fa
      by_cases hcond : u₁ a ≤ v ∧ v ≤ u₂ a ∧ a ∣ (N - v) ∧ ((N - v) / a).Prime
      · rw [ite_eq_left hcond, ite_eq_left ⟨hcond.1, hcond.2.1, hv_lt, hcond.2.2.1, hcond.2.2.2⟩]; ring
      · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩)]; ring
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hLHS_prime_err : |S_prime - LHS_R| ≤ (N : ℝ) * L ^ (-A) := by
    have hFlog_zero_of_lt : ∀ v : ℕ, v < u₁_min → Flog v = 0 := by
      intro v hv; dsimp only [Flog]
      have h0 : ∑ a ∈ Fam, s a * Fa N a (u₁ a) (u₂ a) v = 0 := Finset.sum_eq_zero fun a ha => by
        have hmin := (hu_valid a ha).2.2.2
        unfold Fa; rw [ite_eq_right (fun h => by omega), mul_zero]
      rw [h0, mul_zero]
    have hFlog_zero_of_ge : ∀ v : ℕ, N ≤ v → Flog v = 0 := by
      intro v hv; dsimp only [Flog]
      have h0 : ∑ a ∈ Fam, s a * Fa N a (u₁ a) (u₂ a) v = 0 := Finset.sum_eq_zero fun a _ => by
        unfold Fa; rw [ite_eq_right (fun h => by omega), mul_zero]
      rw [h0, mul_zero]
    have hLHS_Icc : LHS_R = ∑ v ∈ Finset.Icc u₁_min (N - 1), Λ v * RzR z v * Flog v := by
      dsimp only [LHS_R]
      symm
      have hu₁_min_ge1 : 1 ≤ u₁_min := by exact_mod_cast (hu1_ge1.trans hu₁_min_lo)
      refine Finset.sum_subset (Finset.Icc_subset_Icc hu₁_min_ge1 (Nat.sub_le N 1)) fun v _ hnot => ?_
      have hnot_r : v < u₁_min ∨ N ≤ v := by
        by_contra hc; push Not at hc; exact hnot (Finset.mem_Icc.mpr ⟨hc.1, by omega⟩)
      rcases hnot_r with hlt | hge
      · rw [hFlog_zero_of_lt v hlt, mul_zero]
      · rw [hFlog_zero_of_ge v hge, mul_zero]
    have hFlog_abs : ∀ v, |Flog v| ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L := by
      intro v; dsimp only [Flog]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
      have hFa_abs : ∀ a ∈ Fam, |s a * Fa N a (u₁ a) (u₂ a) v| ≤ L := fun a _ => by
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (hs a)).trans ?_
        unfold Fa; split_ifs with h
        · have hqN : (N - v) / a ≤ N := (Nat.div_le_self (N - v) a).trans (Nat.sub_le N v)
          rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast h.2.2.2.2.one_le))]
          exact Real.log_le_log (by exact_mod_cast h.2.2.2.2.pos) (by exact_mod_cast hqN)
        · rw [abs_zero]; exact hLpos.le
      calc V⁻¹ * |∑ a ∈ Fam, s a * Fa N a (u₁ a) (u₂ a) v|
          ≤ (30 : ℝ) ^ k * ∑ _a ∈ Fam, L :=
            mul_le_mul hV_inv_le ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hFa_abs))
              (abs_nonneg _) (by positivity)
        _ = (30 : ℝ) ^ k * (Fam.card : ℝ) * L := by simp [nsmul_eq_mul]; ring
        _ ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L := by gcongr
    have hsplit_prime : ∑ v ∈ Finset.Icc u₁_min (N - 1), Λ v * RzR z v * Flog v =
        S_prime + ∑ v ∈ (Finset.Icc u₁_min (N - 1)).filter (fun v => ¬ v.Prime), Λ v * RzR z v * Flog v := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc u₁_min (N - 1)) Nat.Prime]
      congr 1
      rw [hS_prime_eq]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvI := Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1
      have hv_pr := (Finset.mem_filter.mp hv).2
      have hRz1 : RzR z v = 1 := by
        unfold RzR; refine ite_eq_left fun p hp => ?_
        rw [hv_pr.primeFactors, Finset.mem_singleton] at hp; subst hp
        exact lt_of_lt_of_le (lt_of_lt_of_le hz_lt hu₁_min_lo) (by exact_mod_cast hvI.1)
      rw [ArithmeticFunction.vonMangoldt_apply_prime hv_pr, hRz1, mul_one]
    rw [hLHS_Icc, hsplit_prime, sub_add_cancel_left, abs_neg]
    have hpp := vonMangoldt_sub_primes_Icc_le u₁_min (N - 1) (fun _ => (1 : ℝ)) 1
      (fun _ => ⟨zero_le_one, le_rfl⟩) (by omega)
    simp only [mul_one] at hpp
    have hnonpr_eq : ∑ v ∈ (Finset.Icc u₁_min (N - 1)).filter (fun v => ¬ v.Prime), Λ v =
        (∑ v ∈ Finset.Icc u₁_min (N - 1), Λ v) -
          (∑ v ∈ (Finset.Icc u₁_min (N - 1)).filter Nat.Prime, Real.log (v : ℝ)) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc u₁_min (N - 1)) Nat.Prime (fun v => Λ v)).symm
      have h2 : ∑ v ∈ (Finset.Icc u₁_min (N - 1)).filter Nat.Prime, Λ v =
          ∑ v ∈ (Finset.Icc u₁_min (N - 1)).filter Nat.Prime, Real.log (v : ℝ) :=
        Finset.sum_congr rfl fun v hv => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hv).2
      linarith
    have hlog_N1 : Real.log ((N - 1 : ℕ) : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N - 1)) (by exact_mod_cast Nat.sub_le N 1)
    have hlog_N1_nn : 0 ≤ Real.log ((N - 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N - 1))
    have hsq_N1 : Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
      calc Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N 1)
        _ = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        _ ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2k_le : 2 * (30 : ℝ) ^ k ≤ ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hc : 2 ≤ (2 : ℝ) ^ k * (256 * (C_θ + 1)) :=
        (show (2 : ℝ) ≤ 1 * (256 * (C_θ + 1)) by linarith only [hC_θ]).trans
          (mul_le_mul_of_nonneg_right hpow (by positivity))
      linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (30 : ℝ) ^ k by positivity)]
    calc |∑ v ∈ (Finset.Icc u₁_min (N - 1)).filter (fun v => ¬ v.Prime), Λ v * RzR z v * Flog v|
        ≤ ∑ v ∈ (Finset.Icc u₁_min (N - 1)).filter (fun v => ¬ v.Prime), |Λ v * RzR z v * Flog v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ (Finset.Icc u₁_min (N - 1)).filter (fun v => ¬ v.Prime),
            Λ v * ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hRz_abs : |RzR z v| ≤ 1 := by unfold RzR; split_ifs <;> norm_num
          have h1 : Λ v * |RzR z v| ≤ Λ v := by
            simpa using mul_le_mul_of_nonneg_left hRz_abs ArithmeticFunction.vonMangoldt_nonneg
          exact mul_le_mul h1 (hFlog_abs v) (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
      _ = ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L) *
            ∑ v ∈ (Finset.Icc u₁_min (N - 1)).filter (fun v => ¬ v.Prime), Λ v := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L) *
            (2 * Real.sqrt ((N - 1 : ℕ) : ℝ) * (Real.log ((N - 1 : ℕ) : ℝ)) ^ 2) := by
          rw [hnonpr_eq]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hpp) (by positivity)
      _ ≤ (2 * (30 : ℝ) ^ k) * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((3 : ℝ) / 4) * L ^ 3 := by
          have : (Real.log ((N - 1 : ℕ) : ℝ)) ^ 2 ≤ L ^ 2 := by nlinarith
          calc _ = (2 * (30 : ℝ) ^ k) * Real.exp (3 * L ^ θ₂) * Real.sqrt ((N - 1 : ℕ) : ℝ) *
                (L * (Real.log ((N - 1 : ℕ) : ℝ)) ^ 2) := by ring
            _ ≤ (2 * (30 : ℝ) ^ k) * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((3 : ℝ) / 4) * (L * L ^ 2) := by gcongr
            _ = _ := by ring
      _ ≤ (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((3 : ℝ) / 4) * L ^ 4 := by gcongr
      _ ≤ (N : ℝ) * L ^ (-A) := herr_abs
  -- Step 5: 4-way triangle inequality
  set MT := V⁻¹ * ∑ a ∈ Fam, s a * (KcThm16.Sa N a / (a : ℝ)) * ((u₂ a - u₁ a : ℕ) : ℝ)
  set I_q := V⁻¹ * ∑ a ∈ Fam, s a * KcThm16.Sa N a *
      ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ a ≤ N - a * q ∧ N - a * q ≤ u₂ a)).filter Nat.Prime,
        Real.log (q : ℝ)
  have htri : |S_prime - MT| ≤ |S_prime - LHS_R| + |LHS_R - (T1_R - T2_R)| + |(T1_R - T2_R) - I_q| + |I_q - MT| := by
    have heq : S_prime - MT = (S_prime - LHS_R) + (LHS_R - (T1_R - T2_R)) + ((T1_R - T2_R) - I_q) + (I_q - MT) := by ring
    rw [heq]
    calc _ ≤ |(S_prime - LHS_R) + (LHS_R - (T1_R - T2_R)) + ((T1_R - T2_R) - I_q)| + |I_q - MT| := abs_add_le _ _
      _ ≤ |(S_prime - LHS_R) + (LHS_R - (T1_R - T2_R))| + |(T1_R - T2_R) - I_q| + |I_q - MT| := by
          linarith [abs_add_le ((S_prime - LHS_R) + (LHS_R - (T1_R - T2_R))) ((T1_R - T2_R) - I_q)]
      _ ≤ |S_prime - LHS_R| + |LHS_R - (T1_R - T2_R)| + |(T1_R - T2_R) - I_q| + |I_q - MT| := by
          linarith [abs_add_le (S_prime - LHS_R) (LHS_R - (T1_R - T2_R))]
  rw [hLHS_sub_T12] at htri
  linarith [htri, hLHS_prime_err, hT3_bound, hT12_eval, htheta_err, hLA_le_main]

/-- **L¹-over-multipliers Corollary 10.6(ii)**: taking `s a = sign(diff a)` puts the absolute value
inside the sum over `a ∈ Fam` (and multiplies through by `V ≤ 6^k`). -/
theorem cor106_ii_abs_sum (hGRH : KcThm16.GRHHyp)
    {θ₂ ζ ϱ ι C E γ₀ : ℝ} {k : ℕ}
    (hθ₂0 : 0 < θ₂) (hθ₂half : θ₂ < 1 / 2) (hθζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι0 : 0 < ι) (hθιϱ : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1 - θ₂)
    (hC0 : 0 < C) (hE0 : 0 < E) (hECζ : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (hk : 1 ≤ k)
    (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ B₀' K : ℝ, 2 ≤ B₀' ∧ 0 < K ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → Even N →
        let L := Real.log (N : ℝ)
        ∀ (lam : ℕ → ℝ), KcThm16.Family N k lam B₀' θ₂ →
        ∀ (u₁ u₂ : ℕ → ℕ),
          (∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
            L ^ (-γ₀) * (N : ℝ) ≤ (u₁ a : ℝ) ∧ u₁ a ≤ u₂ a ∧ (u₂ a : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ)) →
          let Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
          let Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
          ∑ a ∈ Fam,
            |(∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
                Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
              KcThm16.Sa N a * ((u₂ a - u₁ a : ℕ) : ℝ) / (a : ℝ)| ≤
            K * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
  obtain ⟨B₀', K₁, hB₀', hK₁, N₁, hcor⟩ :=
    cor106_ii_per_a_interval hGRH hθ₂0 hθ₂half hθζ hζ1 hι0 hθιϱ hϱ1 hC0 hE0 hECζ hγ₀ hk hk1 hk2
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hL_tend.eventually_ge_atTop (Real.exp 20))
  refine ⟨B₀', (6 : ℝ) ^ k * K₁, hB₀', by positivity, max (max N₁ N₂) 4, ?_⟩
  intro N hN hEven L lam hF u₁ u₂ hu Fam Λsum
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hL20 : Real.exp 20 ≤ L := hN₂ N hN2
  obtain ⟨_, _, _, hV_lo, hV_hi⟩ :=
    family_basic_bounds hk hB₀' hθ₂0 hθ₂half (by omega) hL20 hF
  have hV_pos : 0 < KcThm16.Vmass N k lam := lt_of_lt_of_le (by positivity) hV_lo
  let diff : ℕ → ℝ := fun a =>
    (∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
    KcThm16.Sa N a * ((u₂ a - u₁ a : ℕ) : ℝ) / (a : ℝ)
  let s : ℕ → ℝ := fun a => if 0 ≤ diff a then 1 else -1
  have hs : ∀ a, |s a| ≤ 1 := fun a => by dsimp only [s]; split_ifs <;> norm_num
  have hcor_s := hcor N hN1 hEven lam hF s hs u₁ u₂ hu
  dsimp only at hcor_s
  have hlhs_eq : (KcThm16.Vmass N k lam)⁻¹ * ∑ a ∈ Fam, |diff a| =
      |(KcThm16.Vmass N k lam)⁻¹ * ∑ a ∈ Fam, s a *
          (∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
        (KcThm16.Vmass N k lam)⁻¹ * ∑ a ∈ Fam,
          s a * (KcThm16.Sa N a / (a : ℝ)) * ((u₂ a - u₁ a : ℕ) : ℝ)| := by
    have h1 : ∑ a ∈ Fam, |diff a| = ∑ a ∈ Fam, s a * diff a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [s]; split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [abs_of_neg (lt_of_not_ge h0)]; ring
    have h2 : (KcThm16.Vmass N k lam)⁻¹ * ∑ a ∈ Fam, s a * diff a =
        (KcThm16.Vmass N k lam)⁻¹ * ∑ a ∈ Fam, s a *
          (∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
        (KcThm16.Vmass N k lam)⁻¹ * ∑ a ∈ Fam,
          s a * (KcThm16.Sa N a / (a : ℝ)) * ((u₂ a - u₁ a : ℕ) : ℝ) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun a _ => by dsimp only [diff]; ring
    have hnn : 0 ≤ (KcThm16.Vmass N k lam)⁻¹ * ∑ a ∈ Fam, |diff a| :=
      mul_nonneg (inv_nonneg.mpr hV_pos.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [← abs_of_nonneg hnn, h1, h2]
  have hmulV := mul_le_mul_of_nonneg_left (hlhs_eq ▸ hcor_s) hV_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul] at hmulV
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hL20
  have hRHS_nn : 0 ≤ K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
    have hlam_nn : 0 ≤ Λsum := Finset.sum_nonneg fun i _ =>
      le_trans (lam_one_pos hF (by linarith) (by omega : 3 ≤ N)).le
        (lam_one_le hF (by linarith) (by omega : 3 ≤ N) ((i : ℕ) + 1) (by omega) i.isLt)
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  calc ∑ a ∈ Fam, |diff a|
      ≤ KcThm16.Vmass N k lam * (K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
          L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2) := hmulV
    _ ≤ (6 : ℝ) ^ k * (K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
          L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2) :=
        mul_le_mul_of_nonneg_right hV_hi hRHS_nn
    _ = _ := by ring

end KcThm18
