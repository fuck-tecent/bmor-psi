import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2BIn2

/-!
Layer 2D Part 5D-1 (`BfiS1Case2BSlice`):
Core fixed-`(s_f, d₀, v_f, f_odd, B, W_h, γ_u)` inner Cauchy–Schwarz reduction
`case2B_fixed_slice_bound` for Case 2B (`X^(49/100) ≤ K₁ ≤ 16 X^(1/2)`):
1. Uses injective projection `π (d, (k₁, k₂)) = (k₁, k₂)` (`K_fib = 1`),
2. Bounds `T_slice.card ≤ 4 * D₁ * K₁` (since `d, k₁, f_odd` uniquely determine `k₂`),
3. Partitions `P_d0` into `J ≤ 128 * Cdiv * log X * X^(ε/100)` cross-coprime blocks via `r3_partition`,
4. Splits each block into 4 `(3/2)`-ratio sub-blocks via `case2_block_four_box_split`,
5. Directly bounds each sub-block by `2 * case2BIn2` (NO dyadic `F'` cover needed since `f_odd` is fixed!)
   and invokes `case2B_in2_shell_bound`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section

set_option maxHeartbeats 1200000 in
/-- Fixed-`(s_f, d₀, v_f, f_odd, B, W_h, γ_u)` Cauchy–Schwarz reduction for Case 2B
into `case2B_in2_shell_bound`! -/
theorem case2B_fixed_slice_bound {ε : ℝ}
    {X K₁ K₂ D₁ D₂ R₁ g d₀ v_f f_odd : ℕ} {s_f : ℤ} {B Kw Cdiv C_in2 : ℝ}
    {Dset R'set : Finset ℕ} {β : ℕ → ℂ} {a_eff : ℤ}
    {γ_u : ℕ × ℕ → ℂ} {W_h : ℝ → ℂ} {θ_d : ℕ → ℂ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hX_big : (1000000 : ℝ) ≤ (X : ℝ)) (hlX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ))
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (hK₁ : 1 ≤ K₁) (hK₂ : K₂ ≤ 2 * K₁)
    (hD₁ : 1 ≤ D₁) (hR₁ : 1 ≤ R₁) (hR_2X : (R₁ : ℝ) ≤ 2 * (X : ℝ))
    (hg1 : 1 ≤ g) (hd01 : 1 ≤ d₀) (hfodd1 : 1 ≤ f_odd)
    (hKw : 0 ≤ Kw) (hCdiv_pos : 0 < Cdiv) (hCin2_pos : 0 < C_in2)
    (hDiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ (ε / 200))
    (hDset : ∀ d ∈ Dset, D₁ ≤ d ∧ d ≤ D₂)
    (hDcard : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ))
    (hR'set : ∀ r' ∈ R'set, Odd r' ∧ (R₁ : ℝ) / (g : ℝ) ≤ (r' : ℝ) ∧ (r' : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ))
    (hβ1 : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ 1)
    (hθd : ∀ d, ‖θ_d d‖ ≤ 1)
    (hIn2 : ∀ (A₁ A₂ : ℝ) (S_blk : Finset (ℕ × ℕ)),
      (R₁ : ℝ) / (g : ℝ) ≤ A₁ → A₁ ≤ (3 / 2 : ℝ) * ((R₁ : ℝ) / (g : ℝ)) →
      (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) ≤ A₂ → A₂ ≤ (3 / 2 : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) →
      (∀ x ∈ S_blk, Odd x.1 ∧ Odd x.2 ∧
        A₁ ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ (3 / 2 : ℝ) * A₁ ∧
        A₂ ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ (3 / 2 : ℝ) * A₂ ∧
        (x.1 : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) ∧ (x.2 : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) →
      (∀ x ∈ S_blk, ∀ y ∈ S_blk, x.1.Coprime y.2) →
      case2BIn2 K₁ v_f f_odd a_eff B S_blk γ_u W_h ≤
        C_in2 * Kw ^ 2 *
          (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
          (X : ℝ) ^ (-(ε / 20))) :
    let T_slice : Finset (ℕ × (ℕ × ℕ)) :=
      (Dset ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂)).filter (fun t =>
        let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
        k₁.Coprime (d * g) ∧ k₂.Coprime (d * g) ∧
        k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ ∧
        (if s_f = 1 then k₂ < k₁ else k₁ < k₂) ∧
        let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
        d₀ ∣ f_nat ∧ (f_nat / d₀).factorization 2 = v_f ∧ ordCompl[2] (f_nat / d₀) = f_odd)
    let P_d0 : Finset (ℕ × ℕ) :=
      (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
        (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
    ‖∑ t ∈ T_slice,
      let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
      (θ_d d * β k₁ * starRingEnd ℂ (β k₂)) *
        (∑ p ∈ P_d0,
          if p.2.Coprime f_odd then
            γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
              s1InvPhaseBfi (k₁ * p.2) (p.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
          else 0)‖ ≤
      2048 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) *
        (((K₁ : ℝ) * (R₁ : ℝ) ^ 2) / (g : ℝ)) *
        Real.sqrt (((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
        (1 / Real.sqrt (f_odd : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200)) := by
  intro T_slice P_d0
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
  have hfodd_pos : (0 : ℝ) < (f_odd : ℝ) := by positivity
  have hlX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlX_2000]
  have hL₁_pos : (0 : ℝ) < (R₁ : ℝ) / (g : ℝ) := by positivity
  have hL₂_pos : (0 : ℝ) < (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by positivity
  by_cases hTem : T_slice = ∅
  · rw [hTem, Finset.sum_empty, norm_zero]; positivity
  let π (t : ℕ × (ℕ × ℕ)) : ℕ × ℕ := t.2
  let Im : Finset (ℕ × ℕ) :=
    (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂).filter (fun y => f_odd.Coprime y.1 ∧ y.2 % f_odd = y.1 % f_odd)
  have hT_props : ∀ t ∈ T_slice,
      let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
      (if s_f = 1 then k₁ - k₂ else k₂ - k₁) = d * g * (d₀ * (2 ^ v_f * f_odd)) ∧
      f_odd.Coprime k₁ ∧ k₂ % f_odd = k₁ % f_odd := by
    intro t ht
    obtain ⟨_, _, _, _, hcop12, hmod, _, _, hlt, hd0_f, hval2, hord⟩ := Finset.mem_filter.mp ht
    set d := t.1; set k₁ := t.2.1; set k₂ := t.2.2
    set diff : ℕ := if s_f = 1 then k₁ - k₂ else k₂ - k₁
    set f_nat : ℕ := diff / (d * g)
    have hdiff_pos : 1 ≤ diff := by dsimp only [diff]; split_ifs at hlt ⊢ <;> omega
    have hdvd_diff : d * g ∣ diff := by
      dsimp only [diff]; split_ifs at hlt ⊢
      · exact (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
      · exact (Nat.modEq_iff_dvd' hlt.le).mp hmod
    have hmul_f : d * g * f_nat = diff := Nat.mul_div_cancel' hdvd_diff
    have h2eq : 2 ^ v_f * f_odd = f_nat / d₀ := by
      rw [← hval2, ← hord]; exact Nat.ordProj_mul_ordCompl_eq_self (f_nat / d₀) 2
    have hfnat_eq : d₀ * (2 ^ v_f * f_odd) = f_nat := by rw [h2eq, Nat.mul_div_cancel' hd0_f]
    have hdiff_eq : diff = d * g * (d₀ * (2 ^ v_f * f_odd)) := by rw [hfnat_eq, hmul_f]
    have hf_cop_k1 : f_odd.Coprime k₁ := by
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
      exact hcop_k1.coprime_dvd_left ⟨d₀ * 2 ^ v_f, by rw [← hfnat_eq]; ring⟩
    have hmod_f : k₂ % f_odd = k₁ % f_odd := by
      have hdvd_f : f_odd ∣ diff := ⟨d * g * d₀ * 2 ^ v_f, by rw [hdiff_eq]; ring⟩
      dsimp only [diff] at hdvd_f
      split_ifs at hlt hdvd_f
      · exact ((Nat.modEq_iff_dvd' hlt.le).mpr hdvd_f)
      · exact ((Nat.modEq_iff_dvd' hlt.le).mpr hdvd_f).symm
    exact ⟨hdiff_eq, hf_cop_k1, hmod_f⟩
  have hmaps : ∀ t ∈ T_slice, π t ∈ Im := fun t ht => by
    have hp := hT_props t ht
    obtain ⟨hmem, _⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).2, hp.2.1, hp.2.2⟩
  -- `π (d, (k₁, k₂)) = (k₁, k₂)` is INJECTIVE on `T_slice` (`K_fib = 1`)!
  have hKfib : ∀ y ∈ Im, ((T_slice.filter (fun t => π t = y)).card : ℝ) ≤ 1 := fun y _ => by
    have hcard : (T_slice.filter (fun t => π t = y)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
      obtain ⟨ht1T, hπ1⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨ht2T, hπ2⟩ := Finset.mem_filter.mp ht₂
      have hk_eq : t₁.2 = t₂.2 := hπ1.trans hπ2.symm
      have hp1 := hT_props t₁ ht1T; have hp2 := hT_props t₂ ht2T
      have hd_eq : t₁.1 = t₂.1 := by
        have hmul_eq : t₁.1 * (g * (d₀ * (2 ^ v_f * f_odd))) = t₂.1 * (g * (d₀ * (2 ^ v_f * f_odd))) := by
          have h1 := hp1.1; have h2 := hp2.1
          rw [hk_eq] at h1
          have h3 : t₁.1 * g * (d₀ * (2 ^ v_f * f_odd)) = t₂.1 * g * (d₀ * (2 ^ v_f * f_odd)) := h1.symm.trans h2
          linarith only [h3]
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hg1 (Nat.mul_pos hd01 (Nat.mul_pos (by positivity) hfodd1))) hmul_eq
      exact Prod.ext hd_eq hk_eq
    exact_mod_cast hcard
  -- Bound `T_slice.card ≤ 4 * D₁ * K₁` (since `(d, k₁)` uniquely determines `k₂`)!
  have hT_card : (T_slice.card : ℝ) ≤ 4 * (D₁ : ℝ) * (K₁ : ℝ) := by
    have hcard_nat : T_slice.card ≤ Dset.card * (Finset.Icc K₁ K₂).card := by
      refine (Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_).trans_eq (Finset.card_product _ _)
      · intro t ht
        obtain ⟨hmem, _⟩ := Finset.mem_filter.mp ht
        obtain ⟨hdM, hKm⟩ := Finset.mem_product.mp hmem
        exact Finset.mem_product.mpr ⟨hdM, (Finset.mem_product.mp hKm).1⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        dsimp only at heq
        have hd_eq : t₁.1 = t₂.1 := congrArg (fun p : ℕ × ℕ => p.1) heq
        have hk1_eq : t₁.2.1 = t₂.2.1 := congrArg (fun p : ℕ × ℕ => p.2) heq
        have hp1 := (hT_props t₁ ht₁).1; have hp2 := (hT_props t₂ ht₂).1
        have hlt1 := (Finset.mem_filter.mp ht₁).2.2.2.2.2.2.2.2.1
        have hlt2 := (Finset.mem_filter.mp ht₂).2.2.2.2.2.2.2.2.1
        have hdiff_eq : (if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) =
            (if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) := by
          rw [hp1, hp2, hd_eq]
        have hk2_eq : t₁.2.2 = t₂.2.2 := by split_ifs at hlt1 hlt2 hdiff_eq <;> omega
        exact Prod.ext hd_eq (Prod.ext hk1_eq hk2_eq)
    have hKcard : ((Finset.Icc K₁ K₂).card : ℝ) ≤ 2 * (K₁ : ℝ) := by
      have : (Finset.Icc K₁ K₂).card ≤ 2 * K₁ := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    calc (T_slice.card : ℝ)
        ≤ (Dset.card : ℝ) * ((Finset.Icc K₁ K₂).card : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (2 * (D₁ : ℝ)) * (2 * (K₁ : ℝ)) := by gcongr
      _ = 4 * (D₁ : ℝ) * (K₁ : ℝ) := by ring
  -- Properties of `P_d0` and `r3_partition` into cross-coprime blocks!
  have hPd0_props : ∀ p ∈ P_d0,
      Odd p.1 ∧ Odd p.2 ∧
      (R₁ : ℝ) / (g : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) ∧
      (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) ∧
      p.1.Coprime p.2 := fun p hp => by
    obtain ⟨hpm, hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpm
    have hr1 := hR'set p.1 (Finset.mem_filter.mp hp1).1
    obtain ⟨r₂', hr₂'m, hr2_eq⟩ := Finset.mem_image.mp hp2
    obtain ⟨hr2M, hd0_r2⟩ := Finset.mem_filter.mp hr₂'m
    have hr2 := hR'set r₂' hr2M
    have hmul_r2 : d₀ * p.2 = r₂' := hr2_eq ▸ Nat.mul_div_cancel' hd0_r2
    have ho2 : Odd p.2 := hr2.1.of_dvd_nat ⟨d₀, by rw [mul_comm, hmul_r2]⟩
    have hmul_r2R : (d₀ : ℝ) * (p.2 : ℝ) = (r₂' : ℝ) := by exact_mod_cast hmul_r2
    have hp2_lo : (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) ≤ (p.2 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hg_pos).mp hr2.2.1; nlinarith only [this, hmul_r2R]
    have hp2_hi : (p.2 : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hg_pos).mp hr2.2.2; nlinarith only [this, hmul_r2R]
    exact ⟨hr1.1, ho2, hr1.2.1, hr1.2.2, hp2_lo, hp2_hi, hcop⟩
  set X_P : ℕ := (2 * R₁) ^ 2
  have hPd0_r3 : ∀ p ∈ P_d0, 0 < p.1 * p.2 ∧ p.1 * p.2 ≤ X_P ∧ p.1.Coprime p.2 := fun p hp => by
    have hpp := hPd0_props p hp
    have h1 : 1 ≤ p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hpp; exact Nat.not_odd_zero hpp.1
    have h2 : 1 ≤ p.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hpp; exact Nat.not_odd_zero hpp.2.1
    have hp1_le : p.1 ≤ 2 * R₁ := by
      exact_mod_cast hpp.2.2.2.1.trans (div_le_self (by positivity) (by exact_mod_cast hg1))
    have hp2_le : p.2 ≤ 2 * R₁ := by
      exact_mod_cast hpp.2.2.2.2.2.1.trans (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hd01))
    exact ⟨Nat.mul_pos h1 h2, by dsimp only [X_P]; rw [sq]; exact Nat.mul_le_mul hp1_le hp2_le, hpp.2.2.2.2.2.2⟩
  obtain ⟨J, hJ_le, C_blk, hC_union, hC_disj, hC_cross⟩ := r3_partition P_d0 hPd0_r3
  have hJ_bound : (J : ℝ) ≤ 128 * Cdiv * Real.log (X : ℝ) * (X : ℝ) ^ (ε / 100) := by
    have hXP_le : (X_P : ℝ) ≤ 16 * (X : ℝ) ^ (2 : ℕ) := by
      dsimp only [X_P]; push_cast
      calc (2 * (R₁ : ℝ)) ^ 2 ≤ (2 * (2 * (X : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hR_2X]) 2
        _ = 16 * (X : ℝ) ^ (2 : ℕ) := by ring
    have htau_le : (r3Tau X_P : ℝ) ≤ 16 * Cdiv * (X : ℝ) ^ (ε / 100) := by
      have htau_nat : ∀ n ∈ Finset.Icc 1 X_P, (n.divisors.card : ℝ) ≤ 16 * Cdiv * (X : ℝ) ^ (ε / 100) := fun n hn => by
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hn_le : (n : ℝ) ≤ 16 * (X : ℝ) ^ (2 : ℕ) :=
          (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (X_P : ℝ)).trans hXP_le
        have h16 : (16 : ℝ) ^ (ε / 200) ≤ 16 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε_le])).trans_eq (Real.rpow_one 16)
        calc (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ (ε / 200) := hDiv n hn1
          _ ≤ Cdiv * (16 * (X : ℝ) ^ (2 : ℕ)) ^ (ε / 200) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le (by positivity)) hCdiv_pos.le
          _ = Cdiv * ((16 : ℝ) ^ (ε / 200) * ((X : ℝ) ^ (2 : ℕ)) ^ (ε / 200)) := by
              rw [Real.mul_rpow (by norm_num) (by positivity)]
          _ = (16 : ℝ) ^ (ε / 200) * Cdiv * (X : ℝ) ^ (ε / 100) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; ring_nf
          _ ≤ 16 * Cdiv * (X : ℝ) ^ (ε / 100) := by gcongr
      by_cases hIem : (Finset.Icc 1 X_P).Nonempty
      · obtain ⟨n₀, hn₀, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 X_P) hIem fun n : ℕ => n.divisors.card
        unfold r3Tau; rw [hsup]; exact htau_nat n₀ hn₀
      · have : r3Tau X_P = 0 := by unfold r3Tau; rw [Finset.not_nonempty_iff_eq_empty.mp hIem]; rfl
        rw [this]; push_cast; positivity
    have hlogP : ((Nat.log 2 P_d0.card + 1 : ℕ) : ℝ) ≤ 8 * Real.log (X : ℝ) := by
      have hP_sub : P_d0 ⊆ Finset.Icc 1 (2 * R₁) ×ˢ Finset.Icc 1 (2 * R₁) := fun p hp => by
        have hpp := hPd0_props p hp
        have h1 : 1 ≤ p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hpp; exact Nat.not_odd_zero hpp.1
        have h2 : 1 ≤ p.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hpp; exact Nat.not_odd_zero hpp.2.1
        have hp1_le : p.1 ≤ 2 * R₁ := by
          exact_mod_cast hpp.2.2.2.1.trans (div_le_self (by positivity) (by exact_mod_cast hg1))
        have hp2_le : p.2 ≤ 2 * R₁ := by
          exact_mod_cast hpp.2.2.2.2.2.1.trans (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hd01))
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hp1_le⟩, Finset.mem_Icc.mpr ⟨h2, hp2_le⟩⟩
      have hP_le : (P_d0.card : ℝ) ≤ (X : ℝ) ^ (3 : ℕ) := by
        have hc : P_d0.card ≤ (2 * R₁) * (2 * R₁) :=
          (Finset.card_le_card hP_sub).trans (by rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel])
        calc (P_d0.card : ℝ) ≤ (2 * (R₁ : ℝ)) * (2 * (R₁ : ℝ)) := by exact_mod_cast hc
          _ ≤ (4 * (X : ℝ)) * (4 * (X : ℝ)) := mul_le_mul (by linarith only [hR_2X]) (by linarith only [hR_2X]) (by positivity) (by positivity)
          _ = 16 * (X : ℝ) ^ (2 : ℕ) := by ring
          _ ≤ (X : ℝ) * (X : ℝ) ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hX_big]) (by positivity)
          _ = (X : ℝ) ^ (3 : ℕ) := by ring
      by_cases hP0 : P_d0.card = 0
      · rw [hP0, Nat.log_zero_right]; push_cast; linarith only [hlX_2000]
      · have hp : (2 : ℝ) ^ Nat.log 2 P_d0.card ≤ (X : ℝ) ^ (3 : ℕ) :=
          (by exact_mod_cast Nat.pow_log_le_self 2 hP0 : (2 : ℝ) ^ Nat.log 2 P_d0.card ≤ (P_d0.card : ℝ)).trans hP_le
        have h1 := Real.log_le_log (by positivity) hp
        rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1
        have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        push_cast; nlinarith only [h1, hln2, hlX_2000, Nat.cast_nonneg (α := ℝ) (Nat.log 2 P_d0.card)]
    calc (J : ℝ) ≤ (r3Tau X_P : ℝ) * ((Nat.log 2 P_d0.card + 1 : ℕ) : ℝ) := by exact_mod_cast hJ_le
      _ ≤ (16 * Cdiv * (X : ℝ) ^ (ε / 100)) * (8 * Real.log (X : ℝ)) := by gcongr
      _ = 128 * Cdiv * Real.log (X : ℝ) * (X : ℝ) ^ (ε / 100) := by ring
  -- Apply Cauchy–Schwarz `norm_sum_le_sqrt_fiber_cs` with `K_fib = 1`!
  let G (y : ℕ × ℕ) : ℂ :=
    ∑ p ∈ P_d0,
      if p.2.Coprime f_odd then
        γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
          s1InvPhaseBfi (y.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
      else 0
  have hα_le : ∀ t ∈ T_slice, ‖θ_d t.1 * β t.2.1 * starRingEnd ℂ (β t.2.2)‖ ≤ 1 := fun t ht => by
    obtain ⟨hKm1, hKm2⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    calc ‖θ_d t.1‖ * ‖β t.2.1‖ * ‖β t.2.2‖ ≤ 1 * 1 * 1 := by gcongr; exact hθd _; exact hβ1 _ hKm1; exact hβ1 _ hKm2
      _ = 1 := by ring
  have hcs := norm_sum_le_sqrt_fiber_cs (T := T_slice) (Im := Im) (π := π) (G := G) (K_fib := 1)
    zero_le_one hmaps hKfib hα_le
  -- Bound `∑ y ∈ Im, ‖G y‖ ^ 2` via `r3_partition_sq` + `case2_block_four_box_split` + `case2B_in2_shell_bound`!
  have hIm_le : (∑ y ∈ Im, ‖G y‖ ^ 2) ≤
      524288 * Cdiv ^ 2 * C_in2 * Kw ^ 2 * (Real.log (X : ℝ)) ^ 2 *
        (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
        (X : ℝ) ^ (-(3 * ε / 100)) := by
    have hper_blk : ∀ (A₁ A₂ : ℝ) (S_blk : Finset (ℕ × ℕ)),
        (R₁ : ℝ) / (g : ℝ) ≤ A₁ → A₁ ≤ (3 / 2 : ℝ) * ((R₁ : ℝ) / (g : ℝ)) →
        (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) ≤ A₂ → A₂ ≤ (3 / 2 : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) →
        (∀ x ∈ S_blk, Odd x.1 ∧ Odd x.2 ∧
          A₁ ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ (3 / 2 : ℝ) * A₁ ∧
          A₂ ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ (3 / 2 : ℝ) * A₂ ∧
          (x.1 : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) ∧ (x.2 : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) →
        (∀ x ∈ S_blk, ∀ y ∈ S_blk, x.1.Coprime y.2) →
        (∑ y ∈ Im, ‖∑ p ∈ S_blk,
            if p.2.Coprime f_odd then
              γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                s1InvPhaseBfi (y.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
            else 0‖ ^ 2) ≤
          2 * C_in2 * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (X : ℝ) ^ (-(ε / 20)) := by
      intro A₁ A₂ S_blk hA₁_lo hA₁_hi hA₂_lo hA₂_hi hSblk hScross
      let Gb (y : ℕ × ℕ) : ℂ :=
        ∑ p ∈ S_blk, if p.2.Coprime f_odd then
          γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
            s1InvPhaseBfi (y.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
        else 0
      have hpt : ∀ y ∈ Im,
          ‖Gb y‖ ^ 2 ≤
          2 * (((K₁ : ℝ) / (y.1 : ℝ)) * dispPhi ((y.1 : ℝ) / (K₁ : ℝ)) *
            dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2) := by
        intro y hy
        obtain ⟨hk1m, hk2m⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hy).1
        have hk1I := Finset.mem_Icc.mp hk1m; have hk2I := Finset.mem_Icc.mp hk2m
        have hdk1 : dispPhi ((y.1 : ℝ) / (K₁ : ℝ)) = 1 := dispPhi_eq_one
          ⟨(one_le_div hK₁_pos).mpr (by exact_mod_cast hk1I.1), (div_le_iff₀ hK₁_pos).mpr (by exact_mod_cast hk1I.2.trans hK₂)⟩
        have hdk2 : dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) = 1 := dispPhi_eq_one
          ⟨(one_le_div hK₁_pos).mpr (by exact_mod_cast hk2I.1), (div_le_iff₀ hK₁_pos).mpr (by exact_mod_cast hk2I.2.trans hK₂)⟩
        have hrat1 : (1 / 2 : ℝ) ≤ (K₁ : ℝ) / (y.1 : ℝ) := by
          have hy1_pos : (0 : ℝ) < (y.1 : ℝ) := by exact_mod_cast hK₁.trans hk1I.1
          have hy1_le : (y.1 : ℝ) ≤ 2 * (K₁ : ℝ) := by exact_mod_cast hk1I.2.trans hK₂
          exact (le_div_iff₀ hy1_pos).mpr (by linarith only [hy1_le])
        rw [hdk1, hdk2, mul_one, mul_one]
        nlinarith only [hrat1, sq_nonneg ‖Gb y‖]
      have hcase2_ge :
          (∑ y ∈ Im, ((K₁ : ℝ) / (y.1 : ℝ)) * dispPhi ((y.1 : ℝ) / (K₁ : ℝ)) *
            dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2) ≤
          case2BIn2 K₁ v_f f_odd a_eff B S_blk γ_u W_h := by
        set Im_act := (Finset.Icc 1 (3 * K₁) ×ˢ Finset.Icc 1 (3 * K₁)).filter
          (fun y => f_odd.Coprime y.1 ∧ y.2 % f_odd = y.1 % f_odd)
        have hRHS_eq : case2BIn2 K₁ v_f f_odd a_eff B S_blk γ_u W_h =
            ∑ y ∈ Im_act, ((K₁ : ℝ) / (y.1 : ℝ)) * dispPhi ((y.1 : ℝ) / (K₁ : ℝ)) *
              dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2 := by
          unfold case2BIn2 Im_act
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          by_cases hfk : f_odd.Coprime k₁
          · rw [ite_eq_left hfk, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k₂ _ => ?_
            by_cases hmod : k₂ % f_odd = k₁ % f_odd
            · rw [ite_eq_left hmod, ite_eq_left ⟨hfk, hmod⟩]
            · rw [ite_eq_right hmod, ite_eq_right (fun h => hmod h.2)]
          · rw [ite_eq_right hfk]
            symm; exact Finset.sum_eq_zero fun k₂ _ => ite_eq_right (fun h => hfk h.1)
        rw [hRHS_eq]
        have hsub : Im ⊆ Im_act := fun y hy => by
          obtain ⟨hym, hcop, hmod⟩ := Finset.mem_filter.mp hy
          obtain ⟨hk1m, hk2m⟩ := Finset.mem_product.mp hym
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
            Finset.mem_Icc.mpr ⟨hK₁.trans (Finset.mem_Icc.mp hk1m).1, (Finset.mem_Icc.mp hk1m).2.trans (by omega)⟩,
            Finset.mem_Icc.mpr ⟨hK₁.trans (Finset.mem_Icc.mp hk2m).1, (Finset.mem_Icc.mp hk2m).2.trans (by omega)⟩⟩,
            hcop, hmod⟩
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)) (dispPhi_nonneg _)) (sq_nonneg _)
      calc (∑ y ∈ Im, ‖Gb y‖ ^ 2)
          ≤ 2 * ∑ y ∈ Im, ((K₁ : ℝ) / (y.1 : ℝ)) * dispPhi ((y.1 : ℝ) / (K₁ : ℝ)) *
              dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        _ ≤ 2 * case2BIn2 K₁ v_f f_odd a_eff B S_blk γ_u W_h :=
            mul_le_mul_of_nonneg_left hcase2_ge (by norm_num)
        _ ≤ 2 * (C_in2 * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
              (X : ℝ) ^ (-(ε / 20))) :=
            mul_le_mul_of_nonneg_left (hIn2 A₁ A₂ S_blk hA₁_lo hA₁_hi hA₂_lo hA₂_hi hSblk hScross) (by norm_num)
        _ = _ := by ring
    -- Apply `r3_partition_sq` across `i : Fin J` and `case2_block_four_box_split` on each `C_blk i`!
    have hper_C : ∀ i : Fin J,
        (∑ y ∈ Im, ‖∑ p ∈ C_blk i,
            if p.2.Coprime f_odd then
              γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                s1InvPhaseBfi (y.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
            else 0‖ ^ 2) ≤
          32 * C_in2 * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (X : ℝ) ^ (-(ε / 20)) := by
      intro i
      have hCi_sub : C_blk i ⊆ P_d0 := fun p hp => hC_union ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
      have hCi_box : ∀ p ∈ C_blk i,
          (R₁ : ℝ) / (g : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * ((R₁ : ℝ) / (g : ℝ)) ∧
          (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := fun p hp => by
        have hpp := hPd0_props p (hCi_sub hp)
        refine ⟨hpp.2.2.1, ?_, hpp.2.2.2.2.1, ?_⟩
        · linarith only [hpp.2.2.2.1, show 2 * ((R₁ : ℝ) / (g : ℝ)) = 2 * (R₁ : ℝ) / (g : ℝ) by ring]
        · linarith only [hpp.2.2.2.2.2.1, show 2 * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) = 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) by ring]
      obtain ⟨Bsub, A₁, A₂, hBsub_sub, hA₁_b, hA₂_b, hBsub_box, hBsub_sq⟩ :=
        case2_block_four_box_split hL₁_pos hL₂_pos (C_blk i) hCi_box
      calc (∑ y ∈ Im, ‖∑ p ∈ C_blk i, _‖ ^ 2)
          ≤ ∑ y ∈ Im, (4 * ∑ idx : Fin 2 × Fin 2, ‖∑ p ∈ Bsub idx,
              if p.2.Coprime f_odd then
                γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                  s1InvPhaseBfi (y.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
              else 0‖ ^ 2) := Finset.sum_le_sum fun y _ => hBsub_sq _
        _ = 4 * ∑ idx : Fin 2 × Fin 2, ∑ y ∈ Im, ‖∑ p ∈ Bsub idx,
              if p.2.Coprime f_odd then
                γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                  s1InvPhaseBfi (y.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
              else 0‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ 4 * ∑ _idx : Fin 2 × Fin 2,
              (2 * C_in2 * Kw ^ 2 *
                (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
                (X : ℝ) ^ (-(ε / 20))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ => ?_) (by norm_num)
            refine hper_blk (A₁ idx.1) (A₂ idx.2) (Bsub idx) (hA₁_b idx.1).1 (hA₁_b idx.1).2
              (hA₂_b idx.2).1 (hA₂_b idx.2).2 ?_ ?_
            · intro x hx
              have hpp := hPd0_props x (hCi_sub (hBsub_sub idx hx))
              have hbx := hBsub_box idx x hx
              exact ⟨hpp.1, hpp.2.1, hbx.1, hbx.2.1, hbx.2.2.1, hbx.2.2.2, hpp.2.2.2.1, hpp.2.2.2.2.2.1⟩
            · intro x hx y hy
              exact ((hC_cross i x (hBsub_sub idx hx) y (hBsub_sub idx hy)).coprime_dvd_left (dvd_mul_right _ _)).coprime_dvd_right (dvd_mul_left _ _)
        _ = 32 * C_in2 * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
              (X : ℝ) ^ (-(ε / 20)) := by
            have hc4 : ((Finset.univ : Finset (Fin 2 × Fin 2)).card : ℝ) = 4 := by norm_num
            rw [Finset.sum_const, nsmul_eq_mul, hc4]; ring
    have hXexp_J : ((X : ℝ) ^ (ε / 100)) ^ 2 * (X : ℝ) ^ (-(ε / 20)) = (X : ℝ) ^ (-(3 * ε / 100)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos]; congr 1; push_cast; ring
    calc (∑ y ∈ Im, ‖G y‖ ^ 2)
        ≤ ∑ y ∈ Im, ((J : ℝ) * ∑ i : Fin J, ‖∑ p ∈ C_blk i,
            if p.2.Coprime f_odd then
              γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                s1InvPhaseBfi (y.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
            else 0‖ ^ 2) := Finset.sum_le_sum fun y _ => r3_partition_sq hC_union hC_disj _
      _ = (J : ℝ) * ∑ i : Fin J, ∑ y ∈ Im, ‖∑ p ∈ C_blk i,
            if p.2.Coprime f_odd then
              γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                s1InvPhaseBfi (y.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
            else 0‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (J : ℝ) * ∑ _i : Fin J,
            (32 * C_in2 * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
              (X : ℝ) ^ (-(ε / 20))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper_C i) (Nat.cast_nonneg _)
      _ = (J : ℝ) ^ 2 * (32 * C_in2 * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (X : ℝ) ^ (-(ε / 20))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (128 * Cdiv * Real.log (X : ℝ) * (X : ℝ) ^ (ε / 100)) ^ 2 *
            (32 * C_in2 * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
              (X : ℝ) ^ (-(ε / 20))) := by gcongr
      _ = 524288 * Cdiv ^ 2 * C_in2 * Kw ^ 2 * (Real.log (X : ℝ)) ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (((X : ℝ) ^ (ε / 100)) ^ 2 * (X : ℝ) ^ (-(ε / 20))) := by ring
      _ = _ := by rw [hXexp_J]
  -- Finish the Cauchy–Schwarz square root!
  have hX_sq : ((X : ℝ) ^ (-(3 * ε / 200))) ^ 2 = (X : ℝ) ^ (-(3 * ε / 100)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
  have hProd_le :
      (1 : ℝ) * (T_slice.card : ℝ) * (∑ y ∈ Im, ‖G y‖ ^ 2) ≤
      (2048 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) *
        (((K₁ : ℝ) * (R₁ : ℝ) ^ 2) / (g : ℝ)) *
        Real.sqrt (((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
        (1 / Real.sqrt (f_odd : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200))) ^ 2 := by
    have hsq_rhs :
        (2048 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) *
          (((K₁ : ℝ) * (R₁ : ℝ) ^ 2) / (g : ℝ)) *
          Real.sqrt (((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
          (1 / Real.sqrt (f_odd : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200))) ^ 2 =
        4194304 * Cdiv ^ 2 * C_in2 * Kw ^ 2 * (Real.log (X : ℝ)) ^ 2 *
          ((D₁ : ℝ) * (K₁ : ℝ) ^ 3 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
          (X : ℝ) ^ (-(3 * ε / 100)) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        div_pow, div_pow, one_pow,
        Real.sq_sqrt hCin2_pos.le,
        Real.sq_sqrt (by positivity : 0 ≤ ((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))),
        Real.sq_sqrt hfodd_pos.le, hX_sq]
      field_simp [hg_pos.ne', hd0_pos.ne', hfodd_pos.ne']; ring
    rw [hsq_rhs]
    calc (1 : ℝ) * (T_slice.card : ℝ) * (∑ y ∈ Im, ‖G y‖ ^ 2)
        ≤ 1 * (4 * (D₁ : ℝ) * (K₁ : ℝ)) *
            (524288 * Cdiv ^ 2 * C_in2 * Kw ^ 2 * (Real.log (X : ℝ)) ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
              (X : ℝ) ^ (-(3 * ε / 100))) := by gcongr
      _ = 2097152 * Cdiv ^ 2 * C_in2 * Kw ^ 2 * (Real.log (X : ℝ)) ^ 2 *
            ((D₁ : ℝ) * (K₁ : ℝ) ^ 3 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (X : ℝ) ^ (-(3 * ε / 100)) := by ring
      _ ≤ _ := by
          have hnn : 0 ≤ Cdiv ^ 2 * C_in2 * Kw ^ 2 * (Real.log (X : ℝ)) ^ 2 *
              ((D₁ : ℝ) * (K₁ : ℝ) ^ 3 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
              (X : ℝ) ^ (-(3 * ε / 100)) := by positivity
          linarith only [hnn]
  refine hcs.trans ?_
  have hleft_nn : 0 ≤ (1 : ℝ) * (T_slice.card : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  rw [← Real.sqrt_mul hleft_nn]
  exact (Real.sqrt_le_sqrt hProd_le).trans_eq (Real.sqrt_sq (by positivity))

end
end Bfi47
