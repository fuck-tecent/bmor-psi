import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.TypeI.Prop83Single

/-!
Full Proposition 8.3 (KcThm16.TypeI.prop83_typeI_log): sums prop83_single_a over an admissible
family A = (Icc 1 N).filter (InA N k lam) with V = Vmass N k lam.
-/

namespace KcThm16.TypeI

open Finset Filter Topology ArithmeticFunction KcThm16 KcThm16.MinRed
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

open Classical in
/-- Full Proposition 8.3 (Section 8.3 & Section 10.3): weighted Type I evaluation summed over
    an admissible family `A = (Icc 1 N).filter (InA N k lam)` with `V = Vmass N k lam`. -/
theorem prop83_typeI_log (hGRH : KcThm16.GRHHyp) (hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {θ₂ ζ γ₀ A B₀ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hB₀ : 2 ≤ B₀) (hθ₂0 : 0 < θ₂) (hθ₂half : θ₂ < 1 / 2)
    (hθζ : θ₂ < ζ) (hζ1 : ζ < 1) (hγ₀ : 0 < γ₀) (hA : 0 < A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ ζ)
      let U₀ := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊
      ∀ (lam : ℕ → ℝ), Family N k lam B₀ θ₂ →
      ∀ (u₁ u₂ : ℕ), L ^ (-γ₀) * (N : ℝ) ≤ (u₁ : ℝ) → u₁ ≤ u₂ → (u₂ : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ) →
        let Fam := (Finset.Icc 1 N).filter (InA N k lam)
        let Flog : ℕ → ℝ := fun v => (Vmass N k lam)⁻¹ * ∑ a ∈ Fam, Fa N a u₁ u₂ v
        |(∑ d ∈ Finset.Icc 1 U₀, ∑ g ∈ Finset.Icc 1 N,
            ((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) * Flog (d * g)) -
          (∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ Finset.Icc 1 U₀, ∑ g ∈ Finset.Icc 1 N,
            ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g * Flog (d * ℓ * g)) -
          (Vmass N k lam)⁻¹ * ∑ a ∈ Fam, KcThm16.Sa N a *
            ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)).filter Nat.Prime,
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
  intro lam hF u₁ u₂ hu₁ hu12 hu₂
  set Fam := (Finset.Icc 1 N).filter (InA N k lam)
  set V := Vmass N k lam
  obtain ⟨ha_props, hcard_Fam, hsum_inv, hV_lo, _⟩ :=
    family_basic_bounds hk hB₀ hθ₂0 hθ₂half hN3 hL20 hF
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hV_inv_le : V⁻¹ ≤ 30 ^ k := by
    have h1 : (1 / 30 : ℝ) ^ k = (30 ^ k : ℝ)⁻¹ := by rw [one_div, inv_pow]
    rw [h1] at hV_lo
    exact inv_le_of_inv_le₀ (by positivity) hV_lo
  -- Pull V⁻¹ and sum over a in Fam out of T1 and T2 by linearity
  have hT1_lin : ∑ d ∈ Finset.Icc 1 U₀, ∑ g ∈ Finset.Icc 1 N,
        ((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) *
          (V⁻¹ * ∑ a ∈ Fam, Fa N a u₁ u₂ (d * g)) =
      V⁻¹ * ∑ a ∈ Fam, T1a N a u₁ u₂ U₀ z := by
    unfold T1a
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.sum_congr rfl fun a _ => by ring
  have hT2_lin : ∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ Finset.Icc 1 U₀, ∑ g ∈ Finset.Icc 1 N,
        ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g *
          (V⁻¹ * ∑ a ∈ Fam, Fa N a u₁ u₂ (d * ℓ * g)) =
      V⁻¹ * ∑ a ∈ Fam, T2a N a u₁ u₂ U₀ z := by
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
  have hsum_err : |∑ a ∈ Fam, ((T1a N a u₁ u₂ U₀ z - T2a N a u₁ u₂ U₀ z) -
        KcThm16.Sa N a *
          ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)).filter Nat.Prime,
            Real.log (q : ℝ))| ≤
      V * (N : ℝ) * L ^ (-(A + 1)) + Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10) := by
    calc _ ≤ ∑ a ∈ Fam, (((N : ℝ) / (a : ℝ)) * L ^ (-(A + 1)) + (N : ℝ) ^ ((9 : ℝ) / 10)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
          have ⟨ha1, ha_le, hca, hapf⟩ := ha_props a ha
          exact hsingle N hN₁ hEven a u₁ u₂ ha1 ha_le hca hapf hu₁ hu12 hu₂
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
  calc V⁻¹ * |∑ a ∈ Fam, ((T1a N a u₁ u₂ U₀ z - T2a N a u₁ u₂ U₀ z) -
        KcThm16.Sa N a *
          ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)).filter Nat.Prime,
            Real.log (q : ℝ))|
      ≤ V⁻¹ * (V * (N : ℝ) * L ^ (-(A + 1)) + Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10)) :=
        mul_le_mul_of_nonneg_left hsum_err (inv_nonneg.mpr hV_pos.le)
    _ = V⁻¹ * (V * (N : ℝ) * L ^ (-(A + 1))) + V⁻¹ * (Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((9 : ℝ) / 10)) := by ring
    _ ≤ (N : ℝ) * L ^ (-A) := by linarith

end

end KcThm16.TypeI
