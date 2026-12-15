import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2AIn2

/-!
Layer 2D Part 4E-1 (`BfiS1Case2ASlice`):
Core fixed-`(s_f, d₀, v_f, B, W_h, γ_u)` inner Cauchy–Schwarz reduction `case2A_fixed_slice_bound`
for Case 2A (`X^(3/7) ≤ K₁ ≤ X^(49/100)`):
1. Uses injective projection `π (d, (k₁, k₂)) = ((k₁, f_odd), k₂)` (`K_fib = 1`),
2. Partitions the pair set `P_d0` into `J ≤ r3Tau ((2 R₁)^2) * (log₂ P_d0.card + 1)` cross-coprime
   blocks via `r3_partition` / `r3_partition_sq`,
3. Splits each cross-coprime block into 4 `(3/2)`-ratio sub-blocks via `case2_block_four_box_split`,
4. Covers `f_odd ∈ [1, F_max]` via `dyad_dispPhiTight_cover` and invokes `case2A_in2_shell_bound`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section

set_option maxHeartbeats 2400000 in
/-- Fixed-`(s_f, d₀, v_f, B, W_h, γ_u)` Cauchy–Schwarz reduction for Case 2A into `case2A_in2_shell_bound`! -/
theorem case2A_fixed_slice_bound {ε : ℝ}
    {X K₁ K₂ D₁ D₂ R₁ R₂ g d₀ v_f : ℕ} {s_f : ℤ} {B Kw Cdiv C_in2 : ℝ}
    {Dset R'set : Finset ℕ} {β : ℕ → ℂ} {a_eff : ℤ}
    {γ_u : ℕ × ℕ → ℂ} {W_h : ℝ → ℂ} {θ_d : ℕ → ℂ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hX_big : (1000000 : ℝ) ≤ (X : ℝ)) (hlX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ))
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (hK₁ : 1 ≤ K₁) (hK₂ : K₂ ≤ 2 * K₁)
    (hD₁ : 1 ≤ D₁) (hR₁ : 1 ≤ R₁) (hR_2X : (R₁ : ℝ) ≤ 2 * (X : ℝ))
    (hK_X : (K₁ : ℝ) ≤ (X : ℝ))
    (hg1 : 1 ≤ g) (hd01 : 1 ≤ d₀)
    (hKw : 0 ≤ Kw) (hCdiv_pos : 0 < Cdiv) (hCin2_pos : 0 < C_in2)
    (hDiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ (ε / 200))
    (hDset : ∀ d ∈ Dset, D₁ ≤ d ∧ d ≤ D₂)
    (hDcard : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ))
    (hR'set : ∀ r' ∈ R'set, Odd r' ∧ (R₁ : ℝ) / (g : ℝ) ≤ (r' : ℝ) ∧ (r' : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ))
    (hβ1 : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ 1)
    (hθd : ∀ d, ‖θ_d d‖ ≤ 1)
    (hIn2 : ∀ (A₁ A₂ F' : ℝ) (S_blk : Finset (ℕ × ℕ)),
      (R₁ : ℝ) / (g : ℝ) ≤ A₁ → A₁ ≤ (3 / 2 : ℝ) * ((R₁ : ℝ) / (g : ℝ)) →
      (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) ≤ A₂ → A₂ ≤ (3 / 2 : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) →
      1 ≤ F' → (2 : ℝ) ^ v_f * F' ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) →
      (∀ x ∈ S_blk, Odd x.1 ∧ Odd x.2 ∧
        A₁ ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ (3 / 2 : ℝ) * A₁ ∧
        A₂ ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ (3 / 2 : ℝ) * A₂ ∧
        (x.1 : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) ∧ (x.2 : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) →
      (∀ x ∈ S_blk, ∀ y ∈ S_blk, x.1.Coprime y.2) →
      case2AIn2 K₁ v_f a_eff F' B S_blk γ_u W_h ≤
        C_in2 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4))) :
    let T_slice : Finset (ℕ × (ℕ × ℕ)) :=
      (Dset ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂)).filter (fun t =>
        let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
        k₁.Coprime (d * g) ∧ k₂.Coprime (d * g) ∧
        k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ ∧
        (if s_f = 1 then k₂ < k₁ else k₁ < k₂) ∧
        let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
        d₀ ∣ f_nat ∧ (f_nat / d₀).factorization 2 = v_f)
    let P_d0 : Finset (ℕ × ℕ) :=
      (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
        (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
    ‖∑ t ∈ T_slice,
      let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
      let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
      let f_odd : ℕ := ordCompl[2] (f_nat / d₀)
      (θ_d d * β k₁ * starRingEnd ℂ (β k₂)) *
        (∑ p ∈ P_d0,
          if p.2.Coprime f_odd then
            γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
              s1InvPhaseBfi (k₁ * p.2) (p.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
          else 0)‖ ≤
      4096 * Cdiv * Real.sqrt C_in2 * Kw * (Real.log (X : ℝ)) ^ 2 *
        (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(11 * ε / 100)) := by
  intro T_slice P_d0
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
  have hlX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlX_2000]
  have hL₁_pos : (0 : ℝ) < (R₁ : ℝ) / (g : ℝ) := by positivity
  have hL₂_pos : (0 : ℝ) < (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by positivity
  by_cases hTem : T_slice = ∅
  · rw [hTem, Finset.sum_empty, norm_zero]; positivity
  set F_max : ℕ := K₁ / (D₁ * g * d₀ * 2 ^ v_f)
  let π (t : ℕ × (ℕ × ℕ)) : (ℕ × ℕ) × ℕ :=
    let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
    let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
    ((k₁, ordCompl[2] (f_nat / d₀)), k₂)
  let Im : Finset ((ℕ × ℕ) × ℕ) :=
    ((Finset.Icc K₁ K₂ ×ˢ (Finset.Icc 1 F_max).filter Odd) ×ˢ Finset.Icc K₁ K₂).filter
      (fun y => y.1.2.Coprime y.1.1)
  have hT_props : ∀ t ∈ T_slice,
      let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
      let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
      let f_odd : ℕ := ordCompl[2] (f_nat / d₀)
      1 ≤ f_nat ∧ d * g * f_nat = (if s_f = 1 then k₁ - k₂ else k₂ - k₁) ∧
      d₀ ∣ f_nat ∧ 1 ≤ f_nat / d₀ ∧
      2 ^ v_f * f_odd = f_nat / d₀ ∧ Odd f_odd ∧ 1 ≤ f_odd ∧ f_odd ≤ F_max ∧
      f_odd.Coprime k₁ := by
    intro t ht
    obtain ⟨hmem, _, _, hne, hcop12, hmod, _, _, hlt, hd0_f, hval2⟩ := Finset.mem_filter.mp ht
    obtain ⟨hdM, hKm⟩ := Finset.mem_product.mp hmem
    obtain ⟨hk1M, hk2M⟩ := Finset.mem_product.mp hKm
    have hdI := hDset _ hdM
    have hk1I := Finset.mem_Icc.mp hk1M; have hk2I := Finset.mem_Icc.mp hk2M
    set d := t.1; set k₁ := t.2.1; set k₂ := t.2.2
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
    have hf_cop_k1 : (ordCompl[2] (f_nat / d₀)).Coprime k₁ := by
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
      exact hcop_k1'.coprime_dvd_left ⟨2 ^ v_f, by rw [mul_comm]; exact h2eq.symm⟩
    exact ⟨hf_pos, hmul_f, hd0_f, hf''_pos, h2eq, hfodd_odd, hfodd_pos, hfodd_le, hf_cop_k1⟩
  have hmaps : ∀ t ∈ T_slice, π t ∈ Im := fun t ht => by
    have hp := hT_props t ht
    obtain ⟨hmem, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨hk1m, hk2m⟩ := Finset.mem_product.mp (Finset.mem_product.mp hmem).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hk1m,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩, hp.2.2.2.2.2.1⟩⟩, hk2m⟩,
      hp.2.2.2.2.2.2.2.2⟩
  -- `π` is INJECTIVE on `T_slice` (`K_fib = 1`)!
  have hKfib : ∀ y ∈ Im, ((T_slice.filter (fun t => π t = y)).card : ℝ) ≤ 1 := fun y _ => by
    have hcard : (T_slice.filter (fun t => π t = y)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
      obtain ⟨ht1T, hπ1⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨ht2T, hπ2⟩ := Finset.mem_filter.mp ht₂
      have hp1 := hT_props t₁ ht1T; have hp2 := hT_props t₂ ht2T
      have hk1_eq : t₁.2.1 = t₂.2.1 := (congrArg (fun z => z.1.1) hπ1).trans (congrArg (fun z => z.1.1) hπ2).symm
      have hk2_eq : t₁.2.2 = t₂.2.2 := (congrArg Prod.snd hπ1).trans (congrArg Prod.snd hπ2).symm
      have hfodd_eq : ordCompl[2] ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1 * g) / d₀) =
          ordCompl[2] ((if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) / (t₂.1 * g) / d₀) :=
        (congrArg (fun z => z.1.2) hπ1).trans (congrArg (fun z => z.1.2) hπ2).symm
      have hf_eq : (if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1 * g) =
          (if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) / (t₂.1 * g) := by
        have h1 : d₀ * (2 ^ v_f * ordCompl[2] ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1 * g) / d₀)) =
            (if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1 * g) := by
          rw [hp1.2.2.2.2.1, Nat.mul_div_cancel' hp1.2.2.1]
        have h2 : d₀ * (2 ^ v_f * ordCompl[2] ((if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) / (t₂.1 * g) / d₀)) =
            (if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) / (t₂.1 * g) := by
          rw [hp2.2.2.2.2.1, Nat.mul_div_cancel' hp2.2.2.1]
        rw [← h1, ← h2, hfodd_eq]
      have hd_eq : t₁.1 = t₂.1 := by
        have hprod_eq : t₁.1 * (g * ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1 * g))) =
            t₂.1 * (g * ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1 * g))) := by
          calc t₁.1 * (g * ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1 * g)))
              = t₁.1 * g * ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1 * g)) := by ring
            _ = (if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) := hp1.2.1
            _ = (if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) := by rw [hk1_eq, hk2_eq]
            _ = t₂.1 * g * ((if s_f = 1 then t₂.2.1 - t₂.2.2 else t₂.2.2 - t₂.2.1) / (t₂.1 * g)) := hp2.2.1.symm
            _ = t₂.1 * (g * ((if s_f = 1 then t₁.2.1 - t₁.2.2 else t₁.2.2 - t₁.2.1) / (t₁.1 * g))) := by rw [← hf_eq]; ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hg1 hp1.1) hprod_eq
      exact Prod.ext hd_eq (Prod.ext hk1_eq hk2_eq)
    exact_mod_cast hcard
  -- Bound `T_slice.card ≤ 4 * K₁^2 / (g * d₀)`!
  have hT_card : (T_slice.card : ℝ) ≤ 4 * (K₁ : ℝ) ^ 2 / ((g : ℝ) * (d₀ : ℝ)) := by
    have hsub_T : T_slice ⊆ (Dset ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂)).filter
        (fun t => (d₀ * (t.1 * g)) ∣ (if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) ∧
          (if s_f = 1 then t.2.2 < t.2.1 else t.2.1 < t.2.2)) := by
      intro t ht
      have hp := hT_props t ht
      obtain ⟨hmem, _, _, _, _, _, _, _, hlt, _⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨hmem, ?_, hlt⟩
      obtain ⟨q, hq⟩ := hp.2.2.1
      refine ⟨q, ?_⟩; rw [← hp.2.1, hq]; ring
    have hper_dk : ∀ d ∈ Dset, ∀ k₁ ∈ Finset.Icc K₁ K₂,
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
        have hda := Nat.mul_div_cancel' ha_d
        have hdb := Nat.mul_div_cancel' hb_d
        have hdiff_eq : (if s_f = 1 then k₁ - a else a - k₁) = (if s_f = 1 then k₁ - b else b - k₁) := by
          rw [← hda, ← hdb, heq]
        split_ifs at ha_l hb_l hdiff_eq <;> omega
    have hcard_nat : T_slice.card ≤ Dset.card * (Finset.Icc K₁ K₂).card * (K₁ / (D₁ * g * d₀)) := by
      refine (Finset.card_le_card hsub_T).trans ?_
      rw [Finset.card_filter, Finset.sum_product]
      calc (∑ d ∈ Dset, ∑ k ∈ Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂,
              if (d₀ * (d * g)) ∣ (if s_f = 1 then k.1 - k.2 else k.2 - k.1) ∧ (if s_f = 1 then k.2 < k.1 else k.1 < k.2) then (1 : ℕ) else 0)
          ≤ ∑ _d ∈ Dset, ((Finset.Icc K₁ K₂).card * (K₁ / (D₁ * g * d₀))) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.sum_product]
            calc (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
                    if (d₀ * (d * g)) ∣ (if s_f = 1 then k₁ - k₂ else k₂ - k₁) ∧ (if s_f = 1 then k₂ < k₁ else k₁ < k₂) then (1 : ℕ) else 0)
                ≤ ∑ _k₁ ∈ Finset.Icc K₁ K₂, (K₁ / (D₁ * g * d₀)) := Finset.sum_le_sum fun k₁ hk1 => by
                    rw [← Finset.card_filter]; exact hper_dk d hd k₁ hk1
              _ = (Finset.Icc K₁ K₂).card * (K₁ / (D₁ * g * d₀)) := by rw [Finset.sum_const, smul_eq_mul]
        _ = Dset.card * (Finset.Icc K₁ K₂).card * (K₁ / (D₁ * g * d₀)) := by
            simp only [Finset.sum_const, smul_eq_mul]; ring
    have hKcard : ((Finset.Icc K₁ K₂).card : ℝ) ≤ 2 * (K₁ : ℝ) := by
      have : (Finset.Icc K₁ K₂).card ≤ 2 * K₁ := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hdivK : ((K₁ / (D₁ * g * d₀) : ℕ) : ℝ) ≤ (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) := by
      have := Nat.cast_div_le (α := ℝ) (m := K₁) (n := D₁ * g * d₀); push_cast at this; exact this
    calc (T_slice.card : ℝ)
        ≤ (Dset.card : ℝ) * ((Finset.Icc K₁ K₂).card : ℝ) * ((K₁ / (D₁ * g * d₀) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (2 * (D₁ : ℝ)) * (2 * (K₁ : ℝ)) * ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ))) := by gcongr
      _ = 4 * (K₁ : ℝ) ^ 2 / ((g : ℝ) * (d₀ : ℝ)) := by field_simp [hD₁_pos.ne', hg_pos.ne', hd0_pos.ne']; ring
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
      have : (p.1 : ℝ) ≤ 2 * (R₁ : ℝ) := hpp.2.2.2.1.trans (div_le_self (by positivity) (by exact_mod_cast hg1))
      exact_mod_cast this
    have hp2_le : p.2 ≤ 2 * R₁ := by
      have : (p.2 : ℝ) ≤ 2 * (R₁ : ℝ) :=
        hpp.2.2.2.2.2.1.trans (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hd01))
      exact_mod_cast this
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
  let G (y : (ℕ × ℕ) × ℕ) : ℂ :=
    ∑ p ∈ P_d0,
      if p.2.Coprime y.1.2 then
        γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
          s1InvPhaseBfi (y.1.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * y.1.2 : ℕ) : ℤ) * (h : ℤ))
      else 0
  have hα_le : ∀ t ∈ T_slice, ‖θ_d t.1 * β t.2.1 * starRingEnd ℂ (β t.2.2)‖ ≤ 1 := fun t ht => by
    obtain ⟨hKm1, hKm2⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    calc ‖θ_d t.1‖ * ‖β t.2.1‖ * ‖β t.2.2‖ ≤ 1 * 1 * 1 := by gcongr; exact hθd _; exact hβ1 _ hKm1; exact hβ1 _ hKm2
      _ = 1 := by ring
  have hcs := norm_sum_le_sqrt_fiber_cs (T := T_slice) (Im := Im) (π := π) (G := G) (K_fib := 1)
    zero_le_one hmaps hKfib hα_le
  -- Bound `∑ y ∈ Im, ‖G y‖ ^ 2` via `r3_partition_sq` + `case2_block_four_box_split` + `case2A_in2_shell_bound`!
  obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTem
  have hFmax1 : 1 ≤ F_max := (hT_props t₀ ht₀).2.2.2.2.2.2.1.trans (hT_props t₀ ht₀).2.2.2.2.2.2.2.1
  have hIm_le : (∑ y ∈ Im, ‖G y‖ ^ 2) ≤
      4194304 * Cdiv ^ 2 * C_in2 * Kw ^ 2 * (Real.log (X : ℝ)) ^ 3 *
        (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) * (X : ℝ) ^ (-(23 * ε / 100)) := by
    have hper_blk : ∀ (A₁ A₂ : ℝ) (S_blk : Finset (ℕ × ℕ)),
        (R₁ : ℝ) / (g : ℝ) ≤ A₁ → A₁ ≤ (3 / 2 : ℝ) * ((R₁ : ℝ) / (g : ℝ)) →
        (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) ≤ A₂ → A₂ ≤ (3 / 2 : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) →
        (∀ x ∈ S_blk, Odd x.1 ∧ Odd x.2 ∧
          A₁ ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ (3 / 2 : ℝ) * A₁ ∧
          A₂ ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ (3 / 2 : ℝ) * A₂ ∧
          (x.1 : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) ∧ (x.2 : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) →
        (∀ x ∈ S_blk, ∀ y ∈ S_blk, x.1.Coprime y.2) →
        (∑ y ∈ Im, ‖∑ p ∈ S_blk,
            if p.2.Coprime y.1.2 then
              γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                s1InvPhaseBfi (y.1.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * y.1.2 : ℕ) : ℤ) * (h : ℤ))
            else 0‖ ^ 2) ≤
          16 * C_in2 * Kw ^ 2 * Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) *
            (X : ℝ) ^ (-(ε / 4)) := by
      intro A₁ A₂ S_blk hA₁_lo hA₁_hi hA₂_lo hA₂_hi hSblk hScross
      let Gb (y : (ℕ × ℕ) × ℕ) : ℂ :=
        ∑ p ∈ S_blk, if p.2.Coprime y.1.2 then
          γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
            s1InvPhaseBfi (y.1.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * y.1.2 : ℕ) : ℤ) * (h : ℤ))
        else 0
      have hcase2_ge (F' : ℝ) (hF'_p : 0 < F') :
          (∑ y ∈ Im, ((K₁ : ℝ) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (K₁ : ℝ)) *
            dispPhiTight ((y.1.2 : ℝ) / F') * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2) ≤
          case2AIn2 K₁ v_f a_eff F' B S_blk γ_u W_h := by
        have hterm_nn : ∀ k₁ f k₂ : ℕ, 0 ≤ ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) *
            dispPhiTight ((f : ℝ) / F') * dispPhi ((k₂ : ℝ) / (K₁ : ℝ)) * ‖Gb ((k₁, f), k₂)‖ ^ 2 := fun k₁ f k₂ =>
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)) (dispPhiTight_nonneg _)) (dispPhi_nonneg _)) (sq_nonneg _)
        set Im_act := ((Finset.Icc 1 (3 * K₁) ×ˢ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd) ×ˢ Finset.Icc 1 (3 * K₁)).filter
          (fun y => y.1.2.Coprime y.1.1)
        have hRHS_eq : case2AIn2 K₁ v_f a_eff F' B S_blk γ_u W_h =
            ∑ y ∈ Im_act, ((K₁ : ℝ) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (K₁ : ℝ)) *
              dispPhiTight ((y.1.2 : ℝ) / F') * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2 := by
          unfold case2AIn2 Im_act
          rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun f _ => ?_
          by_cases hfk : f.Coprime k₁
          · simp_rw [ite_eq_left hfk]; rfl
          · simp_rw [ite_eq_right hfk, Finset.sum_const_zero]
        rw [hRHS_eq]
        have hsub_eq : (∑ y ∈ Im, ((K₁ : ℝ) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (K₁ : ℝ)) *
              dispPhiTight ((y.1.2 : ℝ) / F') * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2) =
            ∑ y ∈ Im ∩ Im_act, ((K₁ : ℝ) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (K₁ : ℝ)) *
              dispPhiTight ((y.1.2 : ℝ) / F') * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2 := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun y hy hnot => ?_
          obtain ⟨hym, hfk⟩ := Finset.mem_filter.mp hy
          obtain ⟨hy1, hk2m⟩ := Finset.mem_product.mp hym
          obtain ⟨hk1m, hfm⟩ := Finset.mem_product.mp hy1
          have hk1_mem : y.1.1 ∈ Finset.Icc 1 (3 * K₁) := Finset.mem_Icc.mpr ⟨hK₁.trans (Finset.mem_Icc.mp hk1m).1,
            (Finset.mem_Icc.mp hk1m).2.trans (by omega)⟩
          have hk2_mem : y.2 ∈ Finset.Icc 1 (3 * K₁) := Finset.mem_Icc.mpr ⟨hK₁.trans (Finset.mem_Icc.mp hk2m).1,
            (Finset.mem_Icc.mp hk2m).2.trans (by omega)⟩
          have hf_not : y.1.2 ∉ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd := fun hfin =>
            hnot (Finset.mem_inter.mpr ⟨hy, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hk1_mem, hfin⟩, hk2_mem⟩, hfk⟩⟩)
          have hf_gt : 2 * F' < (y.1.2 : ℝ) := by
            by_contra hle; push Not at hle
            exact hf_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hfm).1).1,
              Nat.le_floor hle⟩, (Finset.mem_filter.mp hfm).2⟩)
          have h0 : dispPhiTight ((y.1.2 : ℝ) / F') = 0 := dispPhiTight_eq_zero_of_not_mem fun h => by
            have := (div_le_iff₀ hF'_p).mp h.2; linarith only [this, hf_gt]
          rw [h0, mul_zero, zero_mul, zero_mul]
        rw [hsub_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun y _ _ => hterm_nn y.1.1 y.1.2 y.2
      have hpt_cov : ∀ y ∈ Im,
          ‖Gb y‖ ^ 2 ≤
          2 * ∑ k_f ∈ Finset.range (Nat.log 2 F_max + 1),
            (((K₁ : ℝ) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (K₁ : ℝ)) * dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2 +
             ((K₁ : ℝ) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (K₁ : ℝ)) * dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2) := by
        intro y hy
        obtain ⟨hym, _⟩ := Finset.mem_filter.mp hy
        obtain ⟨hy1, hk2m⟩ := Finset.mem_product.mp hym
        obtain ⟨hk1m, hfm⟩ := Finset.mem_product.mp hy1
        have hk1I := Finset.mem_Icc.mp hk1m
        have hfI := Finset.mem_Icc.mp (Finset.mem_filter.mp hfm).1
        have hk2I := Finset.mem_Icc.mp hk2m
        have hdk1 : dispPhi ((y.1.1 : ℝ) / (K₁ : ℝ)) = 1 := dispPhi_eq_one
          ⟨(one_le_div hK₁_pos).mpr (by exact_mod_cast hk1I.1), (div_le_iff₀ hK₁_pos).mpr (by exact_mod_cast hk1I.2.trans hK₂)⟩
        have hdk2 : dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) = 1 := dispPhi_eq_one
          ⟨(one_le_div hK₁_pos).mpr (by exact_mod_cast hk2I.1), (div_le_iff₀ hK₁_pos).mpr (by exact_mod_cast hk2I.2.trans hK₂)⟩
        have hrat1 : (1 / 2 : ℝ) ≤ (K₁ : ℝ) / (y.1.1 : ℝ) := by
          have hy1_pos : (0 : ℝ) < (y.1.1 : ℝ) := by exact_mod_cast hK₁.trans hk1I.1
          have hy1_le : (y.1.1 : ℝ) ≤ 2 * (K₁ : ℝ) := by exact_mod_cast hk1I.2.trans hK₂
          exact (le_div_iff₀ hy1_pos).mpr (by linarith only [hy1_le])
        have hf_cov := dyad_dispPhiTight_cover hfI.1 hfI.2
        have hfac :
            2 * ∑ k_f ∈ Finset.range (Nat.log 2 F_max + 1),
              (((K₁ : ℝ) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (K₁ : ℝ)) * dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2 +
               ((K₁ : ℝ) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (K₁ : ℝ)) * dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2) =
            (2 * ((K₁ : ℝ) / (y.1.1 : ℝ))) *
            (∑ k_f ∈ Finset.range (Nat.log 2 F_max + 1), (dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) + dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)))) *
            ‖Gb y‖ ^ 2 := by
          rw [hdk1, hdk2, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k_f _ => by ring
        rw [hfac]
        have h1 : (1 : ℝ) ≤ (2 * ((K₁ : ℝ) / (y.1.1 : ℝ))) *
            (∑ k_f ∈ Finset.range (Nat.log 2 F_max + 1), (dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) + dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)))) := by
          nlinarith only [hrat1, hf_cov]
        nlinarith only [h1, sq_nonneg ‖Gb y‖]
      have hsum_shells : (∑ y ∈ Im, ‖Gb y‖ ^ 2) ≤
          2 * ∑ _k_f ∈ Finset.range (Nat.log 2 F_max + 1),
            (2 * (C_in2 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4)))) := by
        have h1 : (∑ y ∈ Im, ‖Gb y‖ ^ 2) ≤
            2 * ∑ k_f ∈ Finset.range (Nat.log 2 F_max + 1),
              ((∑ y ∈ Im, ((K₁ : ℝ) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (K₁ : ℝ)) * dispPhiTight ((y.1.2 : ℝ) / (2 : ℝ) ^ k_f) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2) +
               (∑ y ∈ Im, ((K₁ : ℝ) / (y.1.1 : ℝ)) * dispPhi ((y.1.1 : ℝ) / (K₁ : ℝ)) * dispPhiTight ((y.1.2 : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f)) * dispPhi ((y.2 : ℝ) / (K₁ : ℝ)) * ‖Gb y‖ ^ 2)) := by
          refine (Finset.sum_le_sum hpt_cov).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun k_f _ => by rw [Finset.sum_add_distrib]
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
        have hb1 := (hcase2_ge ((2 : ℝ) ^ k_f) (by positivity)).trans
          (hIn2 A₁ A₂ ((2 : ℝ) ^ k_f) S_blk hA₁_lo hA₁_hi hA₂_lo hA₂_hi h1_ge hF1_hi hSblk hScross)
        have hb2 := (hcase2_ge ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f) (by positivity)).trans
          (hIn2 A₁ A₂ ((3 / 2 : ℝ) * (2 : ℝ) ^ k_f) S_blk hA₁_lo hA₁_hi hA₂_lo hA₂_hi h2_ge hF2_hi hSblk hScross)
        linarith only [hb1, hb2]
      have hlogF : ((Nat.log 2 F_max + 1 : ℕ) : ℝ) ≤ 4 * Real.log (X : ℝ) := by
        have hF_X : (F_max : ℝ) ≤ (X : ℝ) :=
          (by exact_mod_cast Nat.div_le_self K₁ _ : (F_max : ℝ) ≤ (K₁ : ℝ)).trans hK_X
        have hp : (2 : ℝ) ^ Nat.log 2 F_max ≤ (X : ℝ) :=
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : F_max ≠ 0) : (2 : ℝ) ^ Nat.log 2 F_max ≤ (F_max : ℝ)).trans hF_X
        have h1 := Real.log_le_log (by positivity) hp
        rw [Real.log_pow] at h1
        have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        push_cast; nlinarith only [h1, hln2, hlX_2000, Nat.cast_nonneg (α := ℝ) (Nat.log 2 F_max)]
      calc (∑ y ∈ Im, ‖Gb y‖ ^ 2)
          ≤ 2 * (((Nat.log 2 F_max + 1 : ℕ) : ℝ) *
              (2 * (C_in2 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4))))) := by
            exact hsum_shells.trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        _ ≤ 2 * ((4 * Real.log (X : ℝ)) *
              (2 * (C_in2 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4))))) := by gcongr
        _ = _ := by ring
    -- Apply `r3_partition_sq` across `i : Fin J` and `case2_block_four_box_split` on each `C_blk i`!
    have hper_C : ∀ i : Fin J,
        (∑ y ∈ Im, ‖∑ p ∈ C_blk i,
            if p.2.Coprime y.1.2 then
              γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                s1InvPhaseBfi (y.1.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * y.1.2 : ℕ) : ℤ) * (h : ℤ))
            else 0‖ ^ 2) ≤
          256 * C_in2 * Kw ^ 2 * Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) *
            (X : ℝ) ^ (-(ε / 4)) := by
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
              if p.2.Coprime y.1.2 then
                γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                  s1InvPhaseBfi (y.1.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * y.1.2 : ℕ) : ℤ) * (h : ℤ))
              else 0‖ ^ 2) := Finset.sum_le_sum fun y _ => hBsub_sq _
        _ = 4 * ∑ idx : Fin 2 × Fin 2, ∑ y ∈ Im, ‖∑ p ∈ Bsub idx,
              if p.2.Coprime y.1.2 then
                γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                  s1InvPhaseBfi (y.1.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * y.1.2 : ℕ) : ℤ) * (h : ℤ))
              else 0‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ 4 * ∑ _idx : Fin 2 × Fin 2,
              (16 * C_in2 * Kw ^ 2 * Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) *
                (X : ℝ) ^ (-(ε / 4))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ => ?_) (by norm_num)
            refine hper_blk (A₁ idx.1) (A₂ idx.2) (Bsub idx) (hA₁_b idx.1).1 (hA₁_b idx.1).2
              (hA₂_b idx.2).1 (hA₂_b idx.2).2 ?_ ?_
            · intro x hx
              have hpp := hPd0_props x (hCi_sub (hBsub_sub idx hx))
              have hbx := hBsub_box idx x hx
              exact ⟨hpp.1, hpp.2.1, hbx.1, hbx.2.1, hbx.2.2.1, hbx.2.2.2, hpp.2.2.2.1, hpp.2.2.2.2.2.1⟩
            · intro x hx y hy
              exact ((hC_cross i x (hBsub_sub idx hx) y (hBsub_sub idx hy)).coprime_dvd_left (dvd_mul_right _ _)).coprime_dvd_right (dvd_mul_left _ _)
        _ = 256 * C_in2 * Kw ^ 2 * Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) *
              (X : ℝ) ^ (-(ε / 4)) := by
            have hc4 : ((Finset.univ : Finset (Fin 2 × Fin 2)).card : ℝ) = 4 := by norm_num
            rw [Finset.sum_const, nsmul_eq_mul, hc4]; ring
    have hXexp_J : ((X : ℝ) ^ (ε / 100)) ^ 2 * (X : ℝ) ^ (-(ε / 4)) = (X : ℝ) ^ (-(23 * ε / 100)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos]; congr 1; push_cast; ring
    calc (∑ y ∈ Im, ‖G y‖ ^ 2)
        ≤ ∑ y ∈ Im, ((J : ℝ) * ∑ i : Fin J, ‖∑ p ∈ C_blk i,
            if p.2.Coprime y.1.2 then
              γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                s1InvPhaseBfi (y.1.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * y.1.2 : ℕ) : ℤ) * (h : ℤ))
            else 0‖ ^ 2) := Finset.sum_le_sum fun y _ => r3_partition_sq hC_union hC_disj _
      _ = (J : ℝ) * ∑ i : Fin J, ∑ y ∈ Im, ‖∑ p ∈ C_blk i,
            if p.2.Coprime y.1.2 then
              γ_u p * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                s1InvPhaseBfi (y.1.1 * p.2) (p.1 * y.2) (a_eff * (((2 : ℕ) ^ v_f * y.1.2 : ℕ) : ℤ) * (h : ℤ))
            else 0‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (J : ℝ) * ∑ _i : Fin J,
            (256 * C_in2 * Kw ^ 2 * Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) *
              (X : ℝ) ^ (-(ε / 4))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper_C i) (Nat.cast_nonneg _)
      _ = (J : ℝ) ^ 2 * (256 * C_in2 * Kw ^ 2 * Real.log (X : ℝ) *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (128 * Cdiv * Real.log (X : ℝ) * (X : ℝ) ^ (ε / 100)) ^ 2 *
            (256 * C_in2 * Kw ^ 2 * Real.log (X : ℝ) *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4))) := by gcongr
      _ = 4194304 * Cdiv ^ 2 * C_in2 * Kw ^ 2 * (Real.log (X : ℝ)) ^ 3 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) *
            (((X : ℝ) ^ (ε / 100)) ^ 2 * (X : ℝ) ^ (-(ε / 4))) := by ring
      _ = _ := by rw [hXexp_J]
  -- Combine `hcs`, `hT_card`, and `hIm_le` inside a single `Real.sqrt`!
  have hprod_le :
      (1 * (T_slice.card : ℝ)) * (∑ y ∈ Im, ‖G y‖ ^ 2) ≤
      (4096 * Cdiv * Real.sqrt C_in2 * Kw * (Real.log (X : ℝ)) ^ 2 *
        (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(11 * ε / 100))) ^ 2 := by
    have hlX_34 : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ)) ^ 4 :=
      pow_le_pow_right₀ (by linarith only [hlX_2000]) (by decide)
    have hXexp : (X : ℝ) ^ (-(23 * ε / 100)) ≤ ((X : ℝ) ^ (-(11 * ε / 100))) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith only [hε])
    have hsq_c : Real.sqrt C_in2 ^ 2 = C_in2 := Real.sq_sqrt hCin2_pos.le
    calc (1 * (T_slice.card : ℝ)) * (∑ y ∈ Im, ‖G y‖ ^ 2)
        ≤ (1 * (4 * (K₁ : ℝ) ^ 2 / ((g : ℝ) * (d₀ : ℝ)))) *
            (4194304 * Cdiv ^ 2 * C_in2 * Kw ^ 2 * (Real.log (X : ℝ)) ^ 3 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ))) * (X : ℝ) ^ (-(23 * ε / 100))) := by gcongr
      _ = 16777216 * Cdiv ^ 2 * C_in2 * Kw ^ 2 * (Real.log (X : ℝ)) ^ 3 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) ^ 2 * (X : ℝ) ^ (-(23 * ε / 100)) := by
            field_simp [hg_pos.ne', hd0_pos.ne']; ring
      _ ≤ 16777216 * Cdiv ^ 2 * C_in2 * Kw ^ 2 * (Real.log (X : ℝ)) ^ 4 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) ^ 2 * ((X : ℝ) ^ (-(11 * ε / 100))) ^ 2 := by gcongr
      _ = (4096 * Cdiv * Real.sqrt C_in2 * Kw * (Real.log (X : ℝ)) ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(11 * ε / 100))) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsq_c]; ring
  refine hcs.trans ?_
  have hleft_nn : 0 ≤ (1 : ℝ) * (T_slice.card : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hrhs_nn : 0 ≤ 4096 * Cdiv * Real.sqrt C_in2 * Kw * (Real.log (X : ℝ)) ^ 2 *
      (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(11 * ε / 100)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCdiv_pos.le)
      (Real.sqrt_nonneg _)) hKw) (sq_nonneg _))
      (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hd0_pos.le)))
      (Real.rpow_nonneg hXpos.le _)
  rw [← Real.sqrt_mul hleft_nn]
  exact (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq hrhs_nn)

end
end Bfi47
