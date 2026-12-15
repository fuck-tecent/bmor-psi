import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case1In2

/-!
Layer 2D Part 3E (`BfiS1Case1`):
Complete Case 1 (`X^(1/3 - ε/40) ≤ K₁ ≤ X^(3/7)`) bound for `stage1S1TruncPerGCoprime`:
`‖stage1S1TruncPerGCoprime a M₁ g H_g Dset Rset γr K₁ K₂ β‖ ≤ (1/128) * (M₁ K₁² / D₁) * X^(-ε/20) / g`.
Combines:
1. Smooth-dyadic `h`-boundary replacement (`H_g` sharp cutoff → `∑_{k_h ≤ L_H} dyadPart k_h`, error `≤ X^(-10)`),
2. Exact `mellinSep_h_L_identity` separating `(d, r₁', r₂', h)`,
3. Exact `(d₀, v_f)` fibering with `R_sub(d₀) = R'set.filter (·.Coprime d₀)` + `s1InvPhaseBfi_cancel_gcd`,
4. Fiber-multiplicity Cauchy–Schwarz (`τ(c)` fiber bound) + `dispPhi` & `dyad_dispPhiTight_cover` smoothing,
5. `case1_in2_shell_bound` + `u`-integral convergence via `exists_mellinSepInvS32_fourier_bound_N 6`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

/-- Elementary bound `1 + u^2 ≤ (1 + |u|)^2` for all `u : ℝ`. -/
theorem one_add_sq_le_one_add_abs_sq (u : ℝ) : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by
  have h1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  rw [h1]; nlinarith only [abs_nonneg u]

/-- Integrability of `u ↦ 𝓕 (mellinSepInvS32 y₀) u * E(u) * c` where `‖E u‖ ≤ 1` and `E` is continuous. -/
theorem integrable_mellinSep_mul_unit (y₀ : ℝ) {E : ℝ → ℂ} (hE_cont : Continuous E)
    (hE_bd : ∀ u : ℝ, ‖E u‖ ≤ 1) (c : ℂ) :
    Integrable (fun u : ℝ => 𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * E u * c) := by
  obtain ⟨C2, hC2_pos, hC2⟩ := exists_mellinSepInvS32_fourier_bound_N 2
  have hcont_F : Continuous (fun u : ℝ => 𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u) := by
    have heq : (fun u : ℝ => 𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u) = fun u => (𝓕 (mellinSepInvS32 y₀)) u := by
      ext u; exact (congrFun (SchwartzMap.fourier_coe (mellinSepInvS32 y₀)) u).symm
    rw [heq]; exact (𝓕 (mellinSepInvS32 y₀)).continuous
  have hcont : Continuous (fun u : ℝ => 𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * E u * c) :=
    (hcont_F.mul hE_cont).mul continuous_const
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (C2 * ‖c‖))
    hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [norm_mul, norm_mul]
  have h1 : ‖𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u‖ ≤ C2 * (1 + u ^ 2)⁻¹ := by
    refine (hC2 y₀ u).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (one_add_sq_le_one_add_abs_sq u)) hC2_pos.le
  calc ‖𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u‖ * ‖E u‖ * ‖c‖
      ≤ (C2 * (1 + u ^ 2)⁻¹) * 1 * ‖c‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 (hE_bd u) (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = C2 * ‖c‖ * (1 + u ^ 2)⁻¹ := by ring

/-- Smooth dyadic boundary identity for any `1 ≤ H_g`:
replaces `∑ h ∈ Icc 1 H_g, F h` by `∑ k_h ∈ range (Nat.log 2 H_g + 2), ∑ h ∈ Icc 1 ⌊2 * 2^k_h⌋₊, dyadPart k_h h * F h`
minus a boundary sum supported strictly on `h ∈ Icc (H_g + 1) (2 * 2^(Nat.log 2 H_g + 1))` with weights `‖w(h)‖ ≤ 1`! -/
theorem sharp_Icc_eq_dyadPart_sub_boundary {H_g : ℕ} (hHg : 1 ≤ H_g) (F : ℕ → ℂ) :
    let L_H : ℕ := Nat.log 2 H_g + 1
    (∑ h ∈ Finset.Icc 1 H_g, F h) =
      (∑ k_h ∈ Finset.range (L_H + 1), ∑ h ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_h⌋₊, dyadPart k_h (h : ℝ) * F h) -
      (∑ h ∈ Finset.Icc (H_g + 1) (2 * 2 ^ L_H), (∑ k_h ∈ Finset.range (L_H + 1), dyadPart k_h (h : ℝ)) * F h) := by
  intro L_H
  have hlt : H_g < 2 ^ L_H := Nat.lt_pow_succ_log_self (by decide : 1 < 2) H_g
  have hpad : ∀ k_h ∈ Finset.range (L_H + 1),
      (∑ h ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_h⌋₊, dyadPart k_h (h : ℝ) * F h) =
      ∑ h ∈ Finset.Icc (1 : ℕ) (2 * 2 ^ L_H), dyadPart k_h (h : ℝ) * F h := by
    intro k_h hkh
    have hk_le : k_h ≤ L_H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkh)
    have hpow_le : (2 : ℝ) ^ k_h ≤ (2 : ℝ) ^ L_H := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk_le
    have hsub : Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_h⌋₊ ⊆ Finset.Icc (1 : ℕ) (2 * 2 ^ L_H) := fun h hh => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hh
      exact Finset.mem_Icc.mpr ⟨h1, h2.trans (Nat.floor_le_of_le (by push_cast; linarith only [hpow_le]))⟩
    refine Finset.sum_subset hsub fun h hh hnot => ?_
    have hh_gt : 2 * (2 : ℝ) ^ k_h < (h : ℝ) := by
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, Nat.le_floor hle⟩)
    have h0 : dyadPart k_h (h : ℝ) = 0 :=
      dyadPart_support k_h (h : ℝ) (fun hm => by linarith only [hm.2, hh_gt])
    rw [h0, zero_mul]
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hsplit : Finset.Icc (1 : ℕ) (2 * 2 ^ L_H) = Finset.Icc 1 H_g ∪ Finset.Icc (H_g + 1) (2 * 2 ^ L_H) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 H_g) (Finset.Icc (H_g + 1) (2 * 2 ^ L_H)) :=
    Finset.disjoint_left.mpr fun h h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun h hh => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hh
  rw [dyadPart_sum_eq_one (L := L_H) (by exact_mod_cast h1) (by exact_mod_cast (h2.trans hlt.le)), one_mul]

/-- Cauchy–Schwarz with fiber multiplicity bound:
if `∀ y ∈ Im, (T.filter (π · = y)).card ≤ K_fib` and `∀ t ∈ T, ‖a_w t‖ ≤ 1`, then
`‖∑ t ∈ T, a_w t * G (π t)‖ ≤ √(K_fib * T.card) * √(∑ y ∈ Im, ‖G y‖^2)`! -/
theorem norm_sum_le_sqrt_fiber_cs {α β : Type*} [DecidableEq α] [DecidableEq β]
    {T : Finset α} {Im : Finset β} {π : α → β} {a_w : α → ℂ} {G : β → ℂ} {K_fib : ℝ}
    (hK : 0 ≤ K_fib) (hmaps : ∀ t ∈ T, π t ∈ Im) (hfib : ∀ y ∈ Im, ((T.filter (fun t => π t = y)).card : ℝ) ≤ K_fib)
    (ha : ∀ t ∈ T, ‖a_w t‖ ≤ 1) :
    ‖∑ t ∈ T, a_w t * G (π t)‖ ≤
      Real.sqrt (K_fib * (T.card : ℝ)) * Real.sqrt (∑ y ∈ Im, ‖G y‖ ^ 2) := by
  have hrew : (∑ t ∈ T, a_w t * G (π t)) =
      ∑ y ∈ Im, (∑ t ∈ T.filter (fun t => π t = y), a_w t) * G y := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Im) (g := π) hmaps]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  rw [hrew]
  have hcs : (∑ y ∈ Im, ‖∑ t ∈ T.filter (fun t => π t = y), a_w t‖ * ‖G y‖) ^ 2 ≤
      (∑ y ∈ Im, ‖∑ t ∈ T.filter (fun t => π t = y), a_w t‖ ^ 2) * (∑ y ∈ Im, ‖G y‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Im _ _
  have hleft : (∑ y ∈ Im, ‖∑ t ∈ T.filter (fun t => π t = y), a_w t‖ ^ 2) ≤ K_fib * (T.card : ℝ) := by
    have hpt : ∀ y ∈ Im, ‖∑ t ∈ T.filter (fun t => π t = y), a_w t‖ ^ 2 ≤
        K_fib * ((T.filter (fun t => π t = y)).card : ℝ) := fun y hy => by
      have h1 : ‖∑ t ∈ T.filter (fun t => π t = y), a_w t‖ ≤ ((T.filter (fun t => π t = y)).card : ℝ) := by
        calc _ ≤ ∑ _t ∈ T.filter (fun t => π t = y), (1 : ℝ) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ha t (Finset.mem_filter.mp ht).1)
          _ = ((T.filter (fun t => π t = y)).card : ℝ) := by simp
      calc ‖∑ t ∈ T.filter (fun t => π t = y), a_w t‖ ^ 2
          ≤ ((T.filter (fun t => π t = y)).card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ((T.filter (fun t => π t = y)).card : ℝ) * ((T.filter (fun t => π t = y)).card : ℝ) := sq _
        _ ≤ K_fib * ((T.filter (fun t => π t = y)).card : ℝ) := mul_le_mul_of_nonneg_right (hfib y hy) (Nat.cast_nonneg _)
    have hsum_card : (∑ y ∈ Im, ((T.filter (fun t => π t = y)).card : ℝ)) = (T.card : ℝ) := by
      have hnat : ∑ y ∈ Im, (T.filter (fun t => π t = y)).card = T.card :=
        (Finset.card_eq_sum_card_fiberwise hmaps).symm
      exact_mod_cast hnat
    calc _ ≤ ∑ y ∈ Im, K_fib * ((T.filter (fun t => π t = y)).card : ℝ) := Finset.sum_le_sum hpt
      _ = K_fib * ∑ y ∈ Im, ((T.filter (fun t => π t = y)).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = K_fib * (T.card : ℝ) := by rw [hsum_card]
  have htri : ‖∑ y ∈ Im, (∑ t ∈ T.filter (fun t => π t = y), a_w t) * G y‖ ≤
      ∑ y ∈ Im, ‖∑ t ∈ T.filter (fun t => π t = y), a_w t‖ * ‖G y‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul]
  refine htri.trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  exact hcs.trans (mul_le_mul_of_nonneg_right hleft (Finset.sum_nonneg fun _ _ => sq_nonneg _))

set_option maxHeartbeats 2400000 in
/-- Core fixed-`(s_f, d₀, v_f, B, W_h, γ_u)` inner Cauchy–Schwarz reduction into `case1_in2_shell_bound`! -/
theorem case1_fixed_slice_bound {ε : ℝ}
    {X K₁ K₂ D₁ D₂ R₁ R₂ g d₀ v_f : ℕ} {s_f : ℤ} {B Kw Cdiv C_in2 : ℝ}
    {Dset R'set : Finset ℕ} {γr : ℕ → ℝ} {β : ℕ → ℂ} {a_eff : ℤ}
    {γ_u : ℕ → ℂ} {W_h : ℝ → ℂ} {θ_d θ_r2 : ℕ → ℂ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hX_big : (1000000 : ℝ) ≤ (X : ℝ)) (hlX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ))
    (hε : 0 < ε)
    (hK₁ : 1 ≤ K₁) (hK₂ : K₂ ≤ 2 * K₁)
    (hD₁ : 1 ≤ D₁) (hR₁ : 1 ≤ R₁) (hR : R₁ ≤ R₂)
    (hR_hi : (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ))
    (hK_hi : (K₁ : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 7))
    (hg1 : 1 ≤ g) (hd01 : 1 ≤ d₀)
    (hKw : 0 ≤ Kw) (hCdiv_pos : 0 < Cdiv) (hCin2_pos : 0 < C_in2)
    (hDiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ (ε / 200))
    (hDset : ∀ d ∈ Dset, D₁ ≤ d ∧ d ≤ D₂)
    (hDcard : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ))
    (hR'set : ∀ r' ∈ R'set, Odd r' ∧ (R₁ : ℝ) / (g : ℝ) ≤ (r' : ℝ) ∧ (r' : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ))
    (hβ1 : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ 1)
    (hγr : ∀ r, |γr r| ≤ 1)
    (hθd : ∀ d, ‖θ_d d‖ ≤ 1) (hθr2 : ∀ r₂', ‖θ_r2 r₂'‖ ≤ 1)
    (hIn2 : ∀ (C_s F' : ℝ),
      (K₁ : ℝ) * (R₁ : ℝ) / (4 * (g : ℝ) * (d₀ : ℝ)) ≤ C_s →
      C_s ≤ 4 * (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) →
      1 ≤ F' → (2 : ℝ) ^ v_f * F' ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) →
      case1In2 K₁ v_f a_eff C_s F' B (R'set.filter (fun r' => r'.Coprime d₀)) γ_u W_h ≤
        C_in2 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4))) :
    let T_slice : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      ((Dset ×ˢ R'set) ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂)).filter (fun t =>
        let d := t.1.1; let r₂' := t.1.2; let k₁ := t.2.1; let k₂ := t.2.2
        k₁.Coprime (d * g) ∧ k₂.Coprime (d * (g * r₂')) ∧
        k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ ∧
        (if s_f = 1 then k₂ < k₁ else k₁ < k₂) ∧
        let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
        Nat.gcd f_nat r₂' = d₀ ∧ (f_nat / d₀).factorization 2 = v_f)
    ‖∑ t ∈ T_slice,
      let d := t.1.1; let r₂' := t.1.2; let k₁ := t.2.1; let k₂ := t.2.2
      let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
      let f_odd : ℕ := ordCompl[2] (f_nat / d₀)
      let c : ℕ := k₁ * (r₂' / d₀)
      (θ_d d * θ_r2 r₂' * (γr (g * r₂') : ℂ) * β k₁ * starRingEnd ℂ (β k₂)) *
        (∑ r₁' ∈ R'set.filter (fun r' => r'.Coprime d₀), γ_u r₁' *
          ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
            s1InvPhaseBfi c (r₁' * k₂) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ)))‖ ≤
      16 * Real.sqrt (Cdiv * C_in2) * Kw * Real.log (X : ℝ) *
        (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(3 * ε / 25)) := by
  intro T_slice
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
  have hlX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlX_2000]
  by_cases hTem : T_slice = ∅
  · rw [hTem, Finset.sum_empty, norm_zero]; positivity
  set F_max : ℕ := K₁ / (D₁ * g * d₀ * 2 ^ v_f)
  set C_base : ℝ := (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))
  have hCb_pos : 0 < C_base := by unfold C_base; positivity
  let π (t : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × ℕ :=
    let d := t.1.1; let r₂' := t.1.2; let k₁ := t.2.1; let k₂ := t.2.2
    let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
    ((k₁ * (r₂' / d₀), ordCompl[2] (f_nat / d₀)), k₂)
  let Im : Finset ((ℕ × ℕ) × ℕ) :=
    ((Finset.Icc 1 ⌊6 * C_base⌋₊ ×ˢ (Finset.Icc 1 F_max).filter Odd) ×ˢ Finset.Icc K₁ K₂).filter
      (fun y => y.1.2.Coprime y.1.1 ∧ C_base ≤ (y.1.1 : ℝ) ∧ (y.1.1 : ℝ) ≤ 4 * C_base)
  have hT_props : ∀ t ∈ T_slice,
      let d := t.1.1; let r₂' := t.1.2; let k₁ := t.2.1; let k₂ := t.2.2
      let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
      let f_odd : ℕ := ordCompl[2] (f_nat / d₀)
      let c : ℕ := k₁ * (r₂' / d₀)
      1 ≤ f_nat ∧ d * g * f_nat = (if s_f = 1 then k₁ - k₂ else k₂ - k₁) ∧
      d₀ ∣ r₂' ∧ d₀ ∣ f_nat ∧ 1 ≤ f_nat / d₀ ∧
      2 ^ v_f * f_odd = f_nat / d₀ ∧ Odd f_odd ∧ 1 ≤ f_odd ∧ f_odd ≤ F_max ∧
      C_base ≤ (c : ℝ) ∧ (c : ℝ) ≤ 4 * C_base ∧ f_odd.Coprime c := by
    intro t ht
    obtain ⟨hmem, hk1c, hk2c, hne, hcop12, hmod, ho1, ho2, hlt, hgcd, hval2⟩ := Finset.mem_filter.mp ht
    obtain ⟨hDRm, hKm⟩ := Finset.mem_product.mp hmem
    obtain ⟨hdM, hr2M⟩ := Finset.mem_product.mp hDRm
    obtain ⟨hk1M, hk2M⟩ := Finset.mem_product.mp hKm
    have hdI := hDset _ hdM; have hr2I := hR'set _ hr2M
    have hk1I := Finset.mem_Icc.mp hk1M; have hk2I := Finset.mem_Icc.mp hk2M
    set d := t.1.1; set r₂' := t.1.2; set k₁ := t.2.1; set k₂ := t.2.2
    set diff : ℕ := if s_f = 1 then k₁ - k₂ else k₂ - k₁
    set f_nat : ℕ := diff / (d * g)
    have hdiff_pos : 1 ≤ diff := by dsimp only [diff]; split_ifs at hlt ⊢ <;> omega
    have hdiff_le : diff ≤ K₁ := by dsimp only [diff]; split_ifs at hlt ⊢ <;> omega
    have hdvd_diff : d * g ∣ diff := by
      dsimp only [diff]; split_ifs at hlt ⊢
      · exact (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
      · exact (Nat.modEq_iff_dvd' hlt.le).mp hmod
    have hmul_f : d * g * f_nat = diff := Nat.mul_div_cancel' hdvd_diff
    have hf_pos : 1 ≤ f_nat := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul_f; omega
    have hd0_r2 : d₀ ∣ r₂' := hgcd ▸ Nat.gcd_dvd_right f_nat r₂'
    have hd0_f : d₀ ∣ f_nat := hgcd ▸ Nat.gcd_dvd_left f_nat r₂'
    have hf''_pos : 1 ≤ f_nat / d₀ := Nat.div_pos (Nat.le_of_dvd hf_pos hd0_f) hd01
    have h2eq : 2 ^ v_f * ordCompl[2] (f_nat / d₀) = f_nat / d₀ := by
      rw [← hval2]; exact Nat.ordProj_mul_ordCompl_eq_self (f_nat / d₀) 2
    have hfodd_odd : Odd (ordCompl[2] (f_nat / d₀)) := by
      rw [Nat.odd_iff]; have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : f_nat / d₀ ≠ 0); omega
    have hfodd_pos : 1 ≤ ordCompl[2] (f_nat / d₀) := Nat.pos_of_ne_zero (Nat.ordCompl_pos 2 (by omega)).ne'
    have hfodd_le : ordCompl[2] (f_nat / d₀) ≤ F_max := by
      have hmul_all : D₁ * g * d₀ * 2 ^ v_f * ordCompl[2] (f_nat / d₀) ≤ K₁ := by
        calc D₁ * g * d₀ * 2 ^ v_f * ordCompl[2] (f_nat / d₀)
            = D₁ * g * (d₀ * (2 ^ v_f * ordCompl[2] (f_nat / d₀))) := by ring
          _ = D₁ * g * f_nat := by rw [h2eq, Nat.mul_div_cancel' hd0_f]
          _ ≤ d * g * f_nat := Nat.mul_le_mul_right f_nat (Nat.mul_le_mul_right g hdI.1)
          _ = diff := hmul_f
          _ ≤ K₁ := hdiff_le
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul_all)
    have hr2''_lo : (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) ≤ ((r₂' / d₀ : ℕ) : ℝ) := by
      have hmul : (d₀ : ℝ) * ((r₂' / d₀ : ℕ) : ℝ) = (r₂' : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hd0_r2
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hg_pos).mp hr2I.2.1; nlinarith only [this, hmul]
    have hr2''_hi : ((r₂' / d₀ : ℕ) : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by
      have hmul : (d₀ : ℝ) * ((r₂' / d₀ : ℕ) : ℝ) = (r₂' : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hd0_r2
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hg_pos).mp hr2I.2.2; nlinarith only [this, hmul]
    have hc_lo : C_base ≤ ((k₁ * (r₂' / d₀) : ℕ) : ℝ) := by
      push_cast; unfold C_base
      calc (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) = (K₁ : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := by ring
        _ ≤ (k₁ : ℝ) * ((r₂' / d₀ : ℕ) : ℝ) := mul_le_mul (by exact_mod_cast hk1I.1) hr2''_lo (by positivity) (by positivity)
    have hc_hi : ((k₁ * (r₂' / d₀) : ℕ) : ℝ) ≤ 4 * C_base := by
      push_cast; unfold C_base
      calc (k₁ : ℝ) * ((r₂' / d₀ : ℕ) : ℝ) ≤ (2 * (K₁ : ℝ)) * (2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) :=
            mul_le_mul (by exact_mod_cast hk1I.2.trans hK₂) hr2''_hi (Nat.cast_nonneg _) (by positivity)
        _ = 4 * ((K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := by ring
    have hf_cop_c : (ordCompl[2] (f_nat / d₀)).Coprime (k₁ * (r₂' / d₀)) := by
      have hcop_r2 : (f_nat / d₀).Coprime (r₂' / d₀) := hgcd ▸ Nat.coprime_div_gcd_div_gcd (hgcd.symm ▸ hd01)
      have hcop_k1 : f_nat.Coprime k₁ := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
        have hpf : p ∣ f_nat := hpd.trans (Nat.gcd_dvd_left f_nat k₁)
        have hpk1 : p ∣ k₁ := hpd.trans (Nat.gcd_dvd_right f_nat k₁)
        have hpdiff : p ∣ diff := hmul_f ▸ dvd_mul_of_dvd_right hpf (d * g)
        have hpk2 : p ∣ k₂ := by
          dsimp only [diff] at hpdiff; split_ifs at hlt hpdiff
          · exact (Nat.dvd_sub_iff_right hlt.le hpk1).mp hpdiff
          · exact (Nat.dvd_sub_iff_left hlt.le hpk1).mp hpdiff
        have : p ∣ Nat.gcd k₁ k₂ := Nat.dvd_gcd hpk1 hpk2
        rw [hcop12.gcd_eq_one] at this; exact hp.not_dvd_one this
      have hcop_k1' : (f_nat / d₀).Coprime k₁ := hcop_k1.coprime_dvd_left (Nat.div_dvd_of_dvd hd0_f)
      exact (hcop_k1'.mul_right hcop_r2).coprime_dvd_left ⟨2 ^ v_f, by rw [mul_comm]; exact h2eq.symm⟩
    exact ⟨hf_pos, hmul_f, hd0_r2, hd0_f, hf''_pos, h2eq, hfodd_odd, hfodd_pos, hfodd_le, hc_lo, hc_hi, hf_cop_c⟩
  have hmaps : ∀ t ∈ T_slice, π t ∈ Im := fun t ht => by
    have hp := hT_props t ht
    obtain ⟨hmem, _⟩ := Finset.mem_filter.mp ht
    have hk2m := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
    have hc1 : 1 ≤ t.2.1 * (t.1.2 / d₀) := Nat.mul_pos (hK₁.trans (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1).1)
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => by
        have := hR'set t.1.2 (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).2
        rw [h0] at this; exact Nat.not_odd_zero this.1) hp.2.2.1) hd01)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hc1,
      Nat.le_floor (hp.2.2.2.2.2.2.2.2.2.2.1.trans (by linarith only [hCb_pos]))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1⟩, hp.2.2.2.2.2.2.1⟩⟩, hk2m⟩,
      hp.2.2.2.2.2.2.2.2.2.2.2, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1⟩
  have hKfib : ∀ y ∈ Im, ((T_slice.filter (fun t => π t = y)).card : ℝ) ≤ Cdiv * (X : ℝ) ^ (ε / 100) := fun y hy => by
    obtain ⟨hym, _⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy1, _⟩ := Finset.mem_product.mp hym
    have hcI := Finset.mem_Icc.mp (Finset.mem_product.mp hy1).1
    have hcard_le : (T_slice.filter (fun t => π t = y)).card ≤ y.1.1.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun t => t.2.1) ?_ ?_
      · intro t ht
        obtain ⟨_, hπ⟩ := Finset.mem_filter.mp ht
        have hc_eq : t.2.1 * (t.1.2 / d₀) = y.1.1 := congrArg (fun z => z.1.1) hπ
        exact Nat.mem_divisors.mpr ⟨⟨t.1.2 / d₀, hc_eq.symm⟩, by omega⟩
      · intro t₁ ht₁ t₂ ht₂ hk1_eq
        dsimp only at hk1_eq
        obtain ⟨ht1T, hπ1⟩ := Finset.mem_filter.mp ht₁
        obtain ⟨ht2T, hπ2⟩ := Finset.mem_filter.mp ht₂
        have hp1 := hT_props t₁ ht1T; have hp2 := hT_props t₂ ht2T
        have hk2_eq : t₁.2.2 = t₂.2.2 := (congrArg Prod.snd hπ1).trans (congrArg Prod.snd hπ2).symm
        have hc_eq : t₁.2.1 * (t₁.1.2 / d₀) = t₂.2.1 * (t₂.1.2 / d₀) :=
          (congrArg (fun z => z.1.1) hπ1).trans (congrArg (fun z => z.1.1) hπ2).symm
        have hfodd_eq : ordCompl[2] ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1.1 * g) / d₀) =
            ordCompl[2] ((if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) / (t₂.1.1 * g) / d₀) :=
          (congrArg (fun z => z.1.2) hπ1).trans (congrArg (fun z => z.1.2) hπ2).symm
        have hk1_pos : t₁.2.1 ≠ 0 := by
          have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht1T).1).2).1).1
          omega
        have hr2_eq : t₁.1.2 = t₂.1.2 := by
          have hdiv_eq : t₁.1.2 / d₀ = t₂.1.2 / d₀ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk1_pos) (hk1_eq ▸ hc_eq)
          rw [← Nat.mul_div_cancel' hp1.2.2.1, ← Nat.mul_div_cancel' hp2.2.2.1, hdiv_eq]
        have hd_eq : t₁.1.1 = t₂.1.1 := by
          have hf_eq : (if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1.1 * g) =
              (if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) / (t₂.1.1 * g) := by
            have h1 : d₀ * (2 ^ v_f * ordCompl[2] ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1.1 * g) / d₀)) =
                (if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1.1 * g) := by
              rw [hp1.2.2.2.2.2.1, Nat.mul_div_cancel' hp1.2.2.2.1]
            have h2 : d₀ * (2 ^ v_f * ordCompl[2] ((if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) / (t₂.1.1 * g) / d₀)) =
                (if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) / (t₂.1.1 * g) := by
              rw [hp2.2.2.2.2.2.1, Nat.mul_div_cancel' hp2.2.2.2.1]
            rw [← h1, ← h2, hfodd_eq]
          have hprod_eq : t₁.1.1 * (g * ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1.1 * g))) =
              t₂.1.1 * (g * ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1.1 * g))) := by
            have h1 := hp1.2.1; have h2 := hp2.2.1
            calc t₁.1.1 * (g * ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1.1 * g)))
                = if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1 := by rw [← mul_assoc]; exact h1
              _ = if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1 := by rw [hk1_eq, hk2_eq]
              _ = t₂.1.1 * (g * ((if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) / (t₂.1.1 * g))) := by rw [← mul_assoc]; exact h2.symm
              _ = t₂.1.1 * (g * ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1.1 * g))) := by rw [← hf_eq]
          exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hg1 hp1.1) hprod_eq
        exact Prod.ext (Prod.ext hd_eq hr2_eq) (Prod.ext hk1_eq hk2_eq)
    have hc_le_X2 : (y.1.1 : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
      have hKR_16X : (K₁ : ℝ) * (R₁ : ℝ) ≤ 16 * (X : ℝ) := by
        have h1 : (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) :=
          (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR_hi
        have h2 := (le_div_iff₀ hK₁_pos).mp h1
        have h3 : (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) ≤ (X : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)
        nlinarith only [h2, h3]
      have hCb_16X : C_base ≤ 16 * (X : ℝ) :=
        (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hd01)).trans hKR_16X
      calc (y.1.1 : ℝ) ≤ (⌊6 * C_base⌋₊ : ℝ) := by exact_mod_cast hcI.2
        _ ≤ 6 * C_base := Nat.floor_le (by positivity)
        _ ≤ 96 * (X : ℝ) := by linarith only [hCb_16X]
        _ ≤ (X : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hX_big]) hXpos.le
        _ = (X : ℝ) ^ (2 : ℕ) := by ring
    calc ((T_slice.filter (fun t => π t = y)).card : ℝ)
        ≤ (y.1.1.divisors.card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ Cdiv * (y.1.1 : ℝ) ^ (ε / 200) := hDiv y.1.1 hcI.1
      _ ≤ Cdiv * ((X : ℝ) ^ (2 : ℕ)) ^ (ε / 200) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hc_le_X2 (by positivity)) hCdiv_pos.le
      _ = Cdiv * (X : ℝ) ^ (ε / 100) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; ring_nf
  have hT_card : (T_slice.card : ℝ) ≤ 8 * ((K₁ : ℝ) ^ 2 * (R₁ : ℝ)) / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2) := by
    have hR2_card : ((R'set.filter (d₀ ∣ ·)).card : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by
      have hsub : R'set.filter (d₀ ∣ ·) ⊆ (Finset.Icc 1 ⌊2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))⌋₊).image (d₀ * ·) := by
        intro r₂' hr₂'
        obtain ⟨hrM, q, rfl⟩ := Finset.mem_filter.mp hr₂'
        have hrI := hR'set _ hrM
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hrI; exact Nat.not_odd_zero hrI.1
        have hq_hi : (q : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 := (le_div_iff₀ hg_pos).mp hrI.2.2; push_cast at h1; linarith only [h1]
        exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hq_hi⟩, rfl⟩
      have hc : (R'set.filter (d₀ ∣ ·)).card ≤ ⌊2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))⌋₊ :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega))
      exact (by exact_mod_cast hc : _ ≤ (⌊2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hsub_T : T_slice ⊆ ((Dset ×ˢ R'set.filter (d₀ ∣ ·)) ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂)).filter
        (fun t => (d₀ * (t.1.1 * g)) ∣ (if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) ∧
          (if s_f = 1 then t.2.2 < t.2.1 else t.2.1 < t.2.2)) := by
      intro t ht
      have hp := hT_props t ht
      obtain ⟨hmem, _, _, _, _, _, _, _, hlt, _⟩ := Finset.mem_filter.mp ht
      obtain ⟨hDRm, hKm⟩ := Finset.mem_product.mp hmem
      obtain ⟨hdM, hr2M⟩ := Finset.mem_product.mp hDRm
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hdM,
        Finset.mem_filter.mpr ⟨hr2M, hp.2.2.1⟩⟩, hKm⟩, ?_, hlt⟩
      obtain ⟨q, hq⟩ := hp.2.2.2.1
      refine ⟨q, ?_⟩; rw [← hp.2.1, hq]; ring
    have hper_dk : ∀ (d : ℕ) (_ : d ∈ Dset) (k₁ : ℕ), k₁ ∈ Finset.Icc K₁ K₂ →
        ((Finset.Icc K₁ K₂).filter (fun k₂ => (d₀ * (d * g)) ∣ (if s_f = 1 then k₁ - k₂ else k₂ - k₁) ∧
          (if s_f = 1 then k₂ < k₁ else k₁ < k₂))).card ≤ K₁ / (D₁ * g * d₀) := by
      intro d hd k₁ hk1
      have hd1 : D₁ ≤ d := (hDset d hd).1
      have hk1I := Finset.mem_Icc.mp hk1
      refine (Finset.card_le_card_of_injOn (fun k₂ => (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d₀ * (d * g))) ?_ ?_).trans
        (by rw [Nat.card_Icc, Nat.add_sub_cancel] : (Finset.Icc 1 (K₁ / (D₁ * g * d₀))).card ≤ K₁ / (D₁ * g * d₀))
      · intro k₂ hk2
        dsimp only
        obtain ⟨hk2m, hdvd, hlt⟩ := Finset.mem_filter.mp hk2
        have hk2I := Finset.mem_Icc.mp hk2m
        set diff := if s_f = 1 then k₁ - k₂ else k₂ - k₁
        have hdiff_pos : 1 ≤ diff := by dsimp only [diff]; split_ifs at hlt ⊢ <;> omega
        have hdiff_le : diff ≤ K₁ := by dsimp only [diff]; split_ifs at hlt ⊢ <;> omega
        have hmul : d₀ * (d * g) * (diff / (d₀ * (d * g))) = diff := Nat.mul_div_cancel' hdvd
        refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega, ?_⟩
        refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
        calc (diff / (d₀ * (d * g))) * (D₁ * g * d₀) = (D₁ * g * d₀) * (diff / (d₀ * (d * g))) := mul_comm _ _
          _ ≤ (d₀ * (d * g)) * (diff / (d₀ * (d * g))) := Nat.mul_le_mul_right _ (by
              calc D₁ * g * d₀ = d₀ * (D₁ * g) := by ring
                _ ≤ d₀ * (d * g) := Nat.mul_le_mul_left d₀ (Nat.mul_le_mul_right g hd1))
          _ = diff := hmul
          _ ≤ K₁ := hdiff_le
      · intro a ha b hb heq
        dsimp only at heq
        obtain ⟨_, ha_d, ha_l⟩ := Finset.mem_filter.mp ha
        obtain ⟨_, hb_d, hb_l⟩ := Finset.mem_filter.mp hb
        have hda : d₀ * (d * g) * ((if s_f = 1 then k₁ - a else a - k₁) / (d₀ * (d * g))) =
            (if s_f = 1 then k₁ - a else a - k₁) := Nat.mul_div_cancel' ha_d
        have hdb : d₀ * (d * g) * ((if s_f = 1 then k₁ - b else b - k₁) / (d₀ * (d * g))) =
            (if s_f = 1 then k₁ - b else b - k₁) := Nat.mul_div_cancel' hb_d
        have hdiff_eq : (if s_f = 1 then k₁ - a else a - k₁) = (if s_f = 1 then k₁ - b else b - k₁) := by
          rw [← hda, ← hdb, heq]
        split_ifs at ha_l hb_l hdiff_eq <;> omega
    have hcard_nat : T_slice.card ≤ Dset.card * (R'set.filter (d₀ ∣ ·)).card * (Finset.Icc K₁ K₂).card * (K₁ / (D₁ * g * d₀)) := by
      refine (Finset.card_le_card hsub_T).trans ?_
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
      calc (∑ d ∈ Dset, ∑ r₂' ∈ R'set.filter (d₀ ∣ ·), ∑ k ∈ Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂,
              if (d₀ * (d * g)) ∣ (if s_f = 1 then k.1 - k.2 else k.2 - k.1) ∧ (if s_f = 1 then k.2 < k.1 else k.1 < k.2) then (1 : ℕ) else 0)
          ≤ ∑ _d ∈ Dset, ∑ _r₂' ∈ R'set.filter (d₀ ∣ ·), ((Finset.Icc K₁ K₂).card * (K₁ / (D₁ * g * d₀))) := by
            refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun _ _ => ?_
            rw [Finset.sum_product]
            calc (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
                    if (d₀ * (d * g)) ∣ (if s_f = 1 then k₁ - k₂ else k₂ - k₁) ∧ (if s_f = 1 then k₂ < k₁ else k₁ < k₂) then (1 : ℕ) else 0)
                ≤ ∑ _k₁ ∈ Finset.Icc K₁ K₂, (K₁ / (D₁ * g * d₀)) := Finset.sum_le_sum fun k₁ hk1 => by
                    rw [← Finset.card_filter]; exact hper_dk d hd k₁ hk1
              _ = (Finset.Icc K₁ K₂).card * (K₁ / (D₁ * g * d₀)) := by rw [Finset.sum_const, smul_eq_mul]
        _ = Dset.card * (R'set.filter (d₀ ∣ ·)).card * (Finset.Icc K₁ K₂).card * (K₁ / (D₁ * g * d₀)) := by
            simp only [Finset.sum_const, smul_eq_mul]; ring
    have hKcard : ((Finset.Icc K₁ K₂).card : ℝ) ≤ 2 * (K₁ : ℝ) := by
      have : (Finset.Icc K₁ K₂).card ≤ 2 * K₁ := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hdivK : ((K₁ / (D₁ * g * d₀) : ℕ) : ℝ) ≤ (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) := by
      have := Nat.cast_div_le (α := ℝ) (m := K₁) (n := D₁ * g * d₀); push_cast at this; exact this
    calc (T_slice.card : ℝ)
        ≤ (Dset.card : ℝ) * ((R'set.filter (d₀ ∣ ·)).card : ℝ) * ((Finset.Icc K₁ K₂).card : ℝ) * ((K₁ / (D₁ * g * d₀) : ℕ) : ℝ) := by
          exact_mod_cast hcard_nat
      _ ≤ (2 * (D₁ : ℝ)) * (2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) * (2 * (K₁ : ℝ)) * ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ))) := by gcongr
      _ = 8 * ((K₁ : ℝ) ^ 2 * (R₁ : ℝ)) / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2) := by
          field_simp [hD₁_pos.ne', hg_pos.ne', hd0_pos.ne']; ring
  let G (y : (ℕ × ℕ) × ℕ) : ℂ :=
    ∑ r₁' ∈ R'set.filter (fun r' => r'.Coprime d₀), γ_u r₁' *
      ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
        s1InvPhaseBfi y.1.1 (r₁' * y.2) (a_eff * (((2 : ℕ) ^ v_f * y.1.2 : ℕ) : ℤ) * (h : ℤ))
  have hα_le : ∀ t ∈ T_slice, ‖θ_d t.1.1 * θ_r2 t.1.2 * (γr (g * t.1.2) : ℂ) * β t.2.1 * starRingEnd ℂ (β t.2.2)‖ ≤ 1 := fun t ht => by
    obtain ⟨hKm1, hKm2⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    calc ‖θ_d t.1.1‖ * ‖θ_r2 t.1.2‖ * |γr (g * t.1.2)| * ‖β t.2.1‖ * ‖β t.2.2‖
        ≤ 1 * 1 * 1 * 1 * 1 := by gcongr; exact hθd _; exact hθr2 _; exact hγr _; exact hβ1 _ hKm1; exact hβ1 _ hKm2
      _ = 1 := by ring
  have hcs := norm_sum_le_sqrt_fiber_cs (T := T_slice) (Im := Im) (π := π) (G := G)
    (K_fib := Cdiv * (X : ℝ) ^ (ε / 100)) (by positivity) hmaps hKfib hα_le
  obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTem
  have hFmax1 : 1 ≤ F_max := (hT_props t₀ ht₀).2.2.2.2.2.2.2.1.trans (hT_props t₀ ht₀).2.2.2.2.2.2.2.2.1
  have hIm_le : (∑ y ∈ Im, ‖G y‖ ^ 2) ≤
      32 * C_in2 * Kw ^ 2 * Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4)) := by
    have hcase1_ge (C_s F' : ℝ) (hCs_p : 0 < C_s) (hF'_p : 0 < F') :
        (∑ y ∈ Im,
          ((C_s / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_s)) * dispPhiTight ((y.1.2 : ℝ) / F') *
          dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2) ≤
        case1In2 K₁ v_f a_eff C_s F' B (R'set.filter (fun r' => r'.Coprime d₀)) γ_u W_h := by
      have hterm_nn : ∀ c f k₂ : ℕ, 0 ≤ ((C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) *
          dispPhiTight ((f : ℝ) / F') * dispPhi ((k₂ : ℝ) / (K₁ : ℝ)) * ‖G ((c, f), k₂)‖ ^ 2 := fun c f k₂ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)) (dispPhiTight_nonneg _)) (dispPhi_nonneg _)) (sq_nonneg _)
      set Im_act := ((Finset.Icc 1 ⌊3 * C_s⌋₊ ×ˢ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd) ×ˢ Finset.Icc 1 (3 * K₁)).filter
        (fun y => y.1.2.Coprime y.1.1)
      have hRHS_eq : case1In2 K₁ v_f a_eff C_s F' B (R'set.filter (fun r' => r'.Coprime d₀)) γ_u W_h =
          ∑ y ∈ Im_act, ((C_s / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_s)) * dispPhiTight ((y.1.2 : ℝ) / F') *
            dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2 := by
        unfold case1In2 Im_act
        rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f _ => ?_
        by_cases hfc : f.Coprime c
        · simp_rw [ite_eq_left hfc]; rfl
        · simp_rw [ite_eq_right hfc, Finset.sum_const_zero]
      rw [hRHS_eq]
      have hsub_eq : (∑ y ∈ Im, ((C_s / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_s)) * dispPhiTight ((y.1.2 : ℝ) / F') *
            dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2) =
          ∑ y ∈ Im ∩ Im_act, ((C_s / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_s)) * dispPhiTight ((y.1.2 : ℝ) / F') *
            dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2 := by
        symm; refine Finset.sum_subset Finset.inter_subset_left fun y hy hnot => ?_
        obtain ⟨hym, hfc, _, _⟩ := Finset.mem_filter.mp hy
        obtain ⟨hy1, hk2m⟩ := Finset.mem_product.mp hym
        obtain ⟨hcm, hfm⟩ := Finset.mem_product.mp hy1
        have hk2_mem : y.2 ∈ Finset.Icc 1 (3 * K₁) := Finset.mem_Icc.mpr ⟨hK₁.trans (Finset.mem_Icc.mp hk2m).1,
          (Finset.mem_Icc.mp hk2m).2.trans (by omega)⟩
        by_cases hc_in : y.1.1 ∈ Finset.Icc 1 ⌊3 * C_s⌋₊
        · have hf_not : y.1.2 ∉ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd := fun hfin =>
            hnot (Finset.mem_inter.mpr ⟨hy, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hc_in, hfin⟩, hk2_mem⟩, hfc⟩⟩)
          have hf_gt : 2 * F' < (y.1.2 : ℝ) := by
            by_contra hle; push Not at hle
            exact hf_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hfm).1).1,
              Nat.le_floor hle⟩, (Finset.mem_filter.mp hfm).2⟩)
          have h0 : dispPhiTight ((y.1.2 : ℝ) / F') = 0 := dispPhiTight_eq_zero_of_not_mem fun h => by
            have := (div_le_iff₀ hF'_p).mp h.2; linarith only [this, hf_gt]
          rw [h0, mul_zero, zero_mul, zero_mul]
        · have hc_gt : 3 * C_s < (y.1.1 : ℝ) := by
            by_contra hle; push Not at hle
            exact hc_in (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hcm).1, Nat.le_floor hle⟩)
          have h0 : dispPhi ((y.1.1 : ℝ) / C_s) = 0 := dispPhi_eq_zero_of_not_mem fun h => by
            have := (div_le_iff₀ hCs_p).mp h.2; linarith only [this, hc_gt, hCs_p]
          rw [h0, mul_zero, zero_mul, zero_mul, zero_mul]
      rw [hsub_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun y _ _ => hterm_nn y.1.1 y.1.2 y.2
    have hpt_cov : ∀ y ∈ Im,
        ‖G y‖ ^ 2 ≤
        2 * ∑ k_f ∈ Finset.range (Nat.log 2 F_max + 1),
          ((((C_base / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_base)) * dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2) +
           (((C_base / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_base)) * dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2) +
           ((((2 * C_base) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (2 * C_base))) * dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2) +
           ((((2 * C_base) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (2 * C_base))) * dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2)) := by
      intro y hy
      obtain ⟨hym, _, hc_lo, hc_hi⟩ := Finset.mem_filter.mp hy
      obtain ⟨hy1, hk2m⟩ := Finset.mem_product.mp hym
      have hfI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hy1).2).1
      have hk2I := Finset.mem_Icc.mp hk2m
      have hdk2 : dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) = 1 := dispPhi_eq_one
        ⟨(one_le_div hK₁_pos).mpr (by exact_mod_cast hk2I.1),
         (div_le_iff₀ hK₁_pos).mpr (by exact_mod_cast hk2I.2.trans hK₂)⟩
      have hc_cov : (1 / 2 : ℝ) ≤ (C_base / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_base) +
          ((2 * C_base) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (2 * C_base)) := by
        have hc_pos : (0 : ℝ) < (y.1.1 : ℝ) := lt_of_lt_of_le hCb_pos hc_lo
        by_cases hmid : (y.1.1 : ℝ) ≤ 2 * C_base
        · have h1 : dispPhi ((y.1.1 : ℝ) / C_base) = 1 :=
            dispPhi_eq_one ⟨(one_le_div hCb_pos).mpr hc_lo, (div_le_iff₀ hCb_pos).mpr hmid⟩
          have h2 : (1 / 2 : ℝ) ≤ C_base / (y.1.1 : ℝ) := (le_div_iff₀ hc_pos).mpr (by linarith only [hmid])
          rw [h1, mul_one]; linarith only [h2, mul_nonneg (by positivity : 0 ≤ 2 * C_base / (y.1.1 : ℝ)) (dispPhi_nonneg ((y.1.1 : ℝ) / (2 * C_base)))]
        · push Not at hmid
          have h1 : dispPhi ((y.1.1 : ℝ) / (2 * C_base)) = 1 :=
            dispPhi_eq_one ⟨(one_le_div (by positivity)).mpr hmid.le, (div_le_iff₀ (by positivity)).mpr (by linarith only [hc_hi])⟩
          have h2 : (1 / 2 : ℝ) ≤ (2 * C_base) / (y.1.1 : ℝ) := (le_div_iff₀ hc_pos).mpr (by linarith only [hc_hi])
          rw [h1, mul_one]; linarith only [h2, mul_nonneg (by positivity : 0 ≤ C_base / (y.1.1 : ℝ)) (dispPhi_nonneg ((y.1.1 : ℝ) / C_base))]
      have hf_cov := dyad_dispPhiTight_cover hfI.1 hfI.2
      have hfac :
          2 * ∑ k_f ∈ Finset.range (Nat.log 2 F_max + 1),
            ((((C_base / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_base)) * dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2) +
             (((C_base / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_base)) * dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2) +
             ((((2 * C_base) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (2 * C_base))) * dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2) +
             ((((2 * C_base) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (2 * C_base))) * dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2)) =
          (2 * ((C_base / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_base) + ((2 * C_base) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (2 * C_base)))) *
          (∑ k_f ∈ Finset.range (Nat.log 2 F_max + 1), (dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) + dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)))) *
          ‖G y‖ ^ 2 := by
        rw [hdk2, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k_f _ => by ring
      rw [hfac]
      have h1 : (1 : ℝ) ≤ (2 * ((C_base / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_base) + ((2 * C_base) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (2 * C_base)))) *
          (∑ k_f ∈ Finset.range (Nat.log 2 F_max + 1), (dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) + dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)))) := by
        nlinarith only [hc_cov, hf_cov]
      nlinarith only [h1, sq_nonneg ‖G y‖]
    have hsum_shells : (∑ y ∈ Im, ‖G y‖ ^ 2) ≤
        2 * ∑ k_f ∈ Finset.range (Nat.log 2 F_max + 1),
          (4 * (C_in2 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4)))) := by
      have h1 : (∑ y ∈ Im, ‖G y‖ ^ 2) ≤
          2 * ∑ k_f ∈ Finset.range (Nat.log 2 F_max + 1),
            ((∑ y ∈ Im, ((C_base / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_base)) * dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2) +
             (∑ y ∈ Im, ((C_base / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / C_base)) * dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2) +
             (∑ y ∈ Im, (((2 * C_base) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (2 * C_base))) * dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2) +
             (∑ y ∈ Im, (((2 * C_base) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (2 * C_base))) * dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖G y‖ ^ 2)) := by
        refine (Finset.sum_le_sum hpt_cov).trans_eq ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun k_f _ => ?_
        simp only [Finset.sum_add_distrib]
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k_f hkf => ?_) (by norm_num))
      have hkf_le : (2 : ℝ) ^ k_f ≤ (F_max : ℝ) := by
        have h1' : 2 ^ k_f ≤ 2 ^ Nat.log 2 F_max := Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkf))
        exact_mod_cast h1'.trans (Nat.pow_log_le_self 2 (by omega : F_max ≠ 0))
      have hFmax_le : (2 : ℝ) ^ v_f * (F_max : ℝ) ≤ (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) := by
        have hdiv : (F_max : ℝ) ≤ (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * (2 : ℝ) ^ v_f) := by
          have := Nat.cast_div_le (α := ℝ) (m := K₁) (n := D₁ * g * d₀ * 2 ^ v_f); push_cast at this; exact this
        calc (2 : ℝ) ^ v_f * (F_max : ℝ) ≤ (2 : ℝ) ^ v_f * ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * (2 : ℝ) ^ v_f)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) := by
              field_simp [(show (2 : ℝ) ^ v_f ≠ 0 by positivity), hD₁_pos.ne', hg_pos.ne', hd0_pos.ne']
      have hF1_hi : (2 : ℝ) ^ v_f * (2 : ℝ) ^ k_f ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) := by
        have h1' := (mul_le_mul_of_nonneg_left hkf_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ v_f)).trans hFmax_le
        have h4 : 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) = 4 * ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ))) := by ring
        linarith only [h1', h4, show (0 : ℝ) ≤ (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) by positivity]
      have hF2_hi : (2 : ℝ) ^ v_f * ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f) ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) := by
        have h1' := (mul_le_mul_of_nonneg_left hkf_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ v_f)).trans hFmax_le
        have h4 : 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) = 4 * ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ))) := by ring
        have h32 : (2 : ℝ) ^ v_f * ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f) = (3 / 2 : ℝ) * ((2 : ℝ) ^ v_f * (2 : ℝ) ^ k_f) := by ring
        linarith only [h1', h4, h32, show (0 : ℝ) ≤ (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) by positivity]
      have h1_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k_f := one_le_pow₀ (by norm_num)
      have h2_ge : (1 : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ k_f := by linarith only [h1_ge]
      have hCb_lo1 : (K₁ : ℝ) * (R₁ : ℝ) / (4 * (g : ℝ) * (d₀ : ℝ)) ≤ C_base := by
        unfold C_base; have : (0 : ℝ) ≤ (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by positivity
        linarith only [this, show (K₁ : ℝ) * (R₁ : ℝ) / (4 * (g : ℝ) * (d₀ : ℝ)) = (1 / 4 : ℝ) * ((K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) by ring]
      have hCb_hi1 : C_base ≤ 4 * (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by
        unfold C_base; linarith only [hCb_pos, show 4 * (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) = 4 * ((K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) by ring]
      have hCb_lo2 : (K₁ : ℝ) * (R₁ : ℝ) / (4 * (g : ℝ) * (d₀ : ℝ)) ≤ 2 * C_base := by linarith only [hCb_lo1, hCb_pos]
      have hCb_hi2 : 2 * C_base ≤ 4 * (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by
        unfold C_base; linarith only [hCb_pos, show 4 * (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) = 4 * ((K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) by ring]
      have hb1 := (hcase1_ge C_base ((2 : ℝ) ^ k_f) hCb_pos (by positivity)).trans (hIn2 C_base ((2 : ℝ) ^ k_f) hCb_lo1 hCb_hi1 h1_ge hF1_hi)
      have hb2 := (hcase1_ge C_base ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f) hCb_pos (by positivity)).trans (hIn2 C_base ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f) hCb_lo1 hCb_hi1 h2_ge hF2_hi)
      have hb3 := (hcase1_ge (2 * C_base) ((2 : ℝ) ^ k_f) (by positivity) (by positivity)).trans (hIn2 (2 * C_base) ((2 : ℝ) ^ k_f) hCb_lo2 hCb_hi2 h1_ge hF1_hi)
      have hb4 := (hcase1_ge (2 * C_base) ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f) (by positivity) (by positivity)).trans (hIn2 (2 * C_base) ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f) hCb_lo2 hCb_hi2 h2_ge hF2_hi)
      linarith only [hb1, hb2, hb3, hb4]
    have hlogF : ((Nat.log 2 F_max + 1 : ℕ) : ℝ) ≤ 4 * Real.log (X : ℝ) := by
      have hF_X : (F_max : ℝ) ≤ (X : ℝ) :=
        (by exact_mod_cast Nat.div_le_self K₁ _ : (F_max : ℝ) ≤ (K₁ : ℝ)).trans
          (hK_hi.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one _)))
      have hp : (2 : ℝ) ^ Nat.log 2 F_max ≤ (X : ℝ) :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : F_max ≠ 0) : (2 : ℝ) ^ Nat.log 2 F_max ≤ (F_max : ℝ)).trans hF_X
      have h1 := Real.log_le_log (by positivity) hp
      rw [Real.log_pow] at h1
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      push_cast; nlinarith only [h1, hln2, hlX_2000, Nat.cast_nonneg (α := ℝ) (Nat.log 2 F_max)]
    calc (∑ y ∈ Im, ‖G y‖ ^ 2)
        ≤ 2 * (((Nat.log 2 F_max + 1 : ℕ) : ℝ) *
            (4 * (C_in2 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4))))) := by
          exact hsum_shells.trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      _ ≤ 2 * ((4 * Real.log (X : ℝ)) *
            (4 * (C_in2 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4))))) := by gcongr
      _ = _ := by ring
  -- Combine `hcs`, `hT_card`, and `hIm_le` inside a single `Real.sqrt`!
  have hprod_le :
      (Cdiv * (X : ℝ) ^ (ε / 100) * (T_slice.card : ℝ)) * (∑ y ∈ Im, ‖G y‖ ^ 2) ≤
      (16 * Real.sqrt (Cdiv * C_in2) * Kw * Real.log (X : ℝ) *
        (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(3 * ε / 25))) ^ 2 := by
    have h1d0 : (1 : ℝ) / (d₀ : ℝ) ≤ 1 := (div_le_one hd0_pos).mpr (by exact_mod_cast hd01)
    have hlX_sq : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlX_2000]
    have hXexp : (X : ℝ) ^ (ε / 100) * (X : ℝ) ^ (-(ε / 4)) = ((X : ℝ) ^ (-(3 * ε / 25))) ^ 2 := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
    have hsq_cc : Real.sqrt (Cdiv * C_in2) ^ 2 = Cdiv * C_in2 := Real.sq_sqrt (by positivity)
    calc (Cdiv * (X : ℝ) ^ (ε / 100) * (T_slice.card : ℝ)) * (∑ y ∈ Im, ‖G y‖ ^ 2)
        ≤ (Cdiv * (X : ℝ) ^ (ε / 100) * (8 * ((K₁ : ℝ) ^ 2 * (R₁ : ℝ)) / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2))) *
            (32 * C_in2 * Kw ^ 2 * Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4))) := by gcongr
      _ = 256 * (Cdiv * C_in2) * Kw ^ 2 * Real.log (X : ℝ) * (1 / (d₀ : ℝ)) *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) ^ 2 * ((X : ℝ) ^ (ε / 100) * (X : ℝ) ^ (-(ε / 4))) := by
            field_simp [hg_pos.ne', hd0_pos.ne']; ring
      _ ≤ 256 * (Cdiv * C_in2) * Kw ^ 2 * (Real.log (X : ℝ)) ^ 2 * 1 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) ^ 2 * ((X : ℝ) ^ (-(3 * ε / 25))) ^ 2 := by
            rw [hXexp]; gcongr
      _ = (16 * Real.sqrt (Cdiv * C_in2) * Kw * Real.log (X : ℝ) *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(3 * ε / 25))) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsq_cc]; ring
  refine hcs.trans ?_
  have hleft_nn : 0 ≤ Cdiv * (X : ℝ) ^ (ε / 100) * (T_slice.card : ℝ) :=
    mul_nonneg (mul_nonneg hCdiv_pos.le (Real.rpow_nonneg hXpos.le _)) (Nat.cast_nonneg _)
  have hrhs_nn : 0 ≤ 16 * Real.sqrt (Cdiv * C_in2) * Kw * Real.log (X : ℝ) *
      (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(3 * ε / 25)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hKw) hlX_pos.le)
      (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hd0_pos.le)))
      (Real.rpow_nonneg hXpos.le _)
  rw [← Real.sqrt_mul hleft_nn]
  exact (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq hrhs_nn)

end
end Bfi47
