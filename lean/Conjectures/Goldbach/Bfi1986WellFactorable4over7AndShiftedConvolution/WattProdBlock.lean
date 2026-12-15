import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdInner

/-!
# Smooth-Product Watt Sieve: Series Helpers and Range 2 `t`-Poisson Evaluation

This module provides:
1. Reindexing and dyadic majorization helpers (`summable_and_tsum_le_of_dyadic`,
   `tsum_nat_dvd_eq`, `tsum_int_ne_zero_dvd_eq`, `summable_inv_one_add_rpow32`,
   `summable_inv_one_add_pow4_nz`).
2. `range2_t_poisson_eval`: lifts `range2_m2_f2_poisson_eval` (`WattProdInner.lean`) to the
   full `(f₂, m₂, t)` Range 2 exponential sum via `poisson_kloosterman_c2`,
   `fourier_prod_A1_bound`, and `norm_kloostermanSum_zero_left_mul_unit_le`, outputting the
   separated `Cases 2.1–2.5` bound with `∑' l` already pushed inside the finite sums.
-/

noncomputable section

open scoped BigOperators Classical ComplexConjugate FourierTransform Topology
open Filter MeasureTheory Set Real
open Goldbach.Dyadic2k.HighModulus

namespace Bfi47Spec.Watt

/-! ### 1. Series Reindexing and Dyadic Majorization Helpers -/

/-- If `f : ℕ → ℝ` is nonnegative with `f 0 = 0` and every dyadic block `Ico (2^j) (2^(j+1))`
sums to at most `g j` for a summable nonnegative sequence `g`, then `f` is summable and
`∑' n, f n ≤ ∑' j, g j`. -/
theorem summable_and_tsum_le_of_dyadic {f g : ℕ → ℝ} (hf0 : f 0 = 0)
    (hf_nn : ∀ n, 0 ≤ f n) (hg_nn : ∀ j, 0 ≤ g j) (hg_sum : Summable g)
    (hblock : ∀ j : ℕ, (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n) ≤ g j) :
    Summable f ∧ (∑' n : ℕ, f n) ≤ ∑' j : ℕ, g j := by
  have hpart (N : ℕ) : (∑ n ∈ Finset.range N, f n) ≤ ∑' j : ℕ, g j := by
    have hpow_le : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
    have h1 : (∑ n ∈ Finset.range N, f n) ≤ ∑ n ∈ Finset.range (2 ^ N), f n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hpow_le) fun _ _ _ => hf_nn _
    have h2 : (∑ n ∈ Finset.range (2 ^ N), f n) =
        ∑ j ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n := by
      have hIco (k : ℕ) : (∑ j ∈ Finset.range k, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n) =
          ∑ n ∈ Finset.Ico 1 (2 ^ k), f n := by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hdisj : Disjoint (Finset.Ico 1 (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) :=
            Finset.Ico_disjoint_Ico_consecutive 1 (2 ^ m) (2 ^ (m + 1))
          rw [← Finset.sum_union hdisj, Finset.Ico_union_Ico_eq_Ico Nat.one_le_two_pow
            (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))]
      rw [hIco N]
      have hsub : Finset.range (2 ^ N) = insert 0 (Finset.Ico 1 (2 ^ N)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have : 1 ≤ 2 ^ N := Nat.one_le_two_pow; omega
      rw [hsub, Finset.sum_insert (by simp), hf0, zero_add]
    have h3 : (∑ j ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n) ≤
        ∑ j ∈ Finset.range N, g j := Finset.sum_le_sum fun j _ => hblock j
    have h4 : (∑ j ∈ Finset.range N, g j) ≤ ∑' j : ℕ, g j :=
      hg_sum.sum_le_tsum (Finset.range N) fun j _ => hg_nn j
    exact h1.trans (h2.le.trans (h3.trans h4))
  exact ⟨summable_of_sum_range_le hf_nn hpart, Real.tsum_le_of_sum_range_le hf_nn hpart⟩

/-- Reindexing a `ℕ`-series restricted to positive multiples of `d ≥ 1`. -/
theorem tsum_nat_dvd_eq {f : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (∑' n : ℕ, if n ≠ 0 ∧ d ∣ n then f (n / d) else 0) =
      ∑' m : ℕ, if m = 0 then (0 : ℝ) else f m := by
  have hd_pos : 0 < d := by omega
  have hinj : Function.Injective (fun m : ℕ => d * m) := mul_right_injective₀ hd_pos.ne'
  let g : ℕ → ℝ := fun n => if n ≠ 0 ∧ d ∣ n then f (n / d) else 0
  have h1 : (∑' m : ℕ, g (d * m)) = ∑' n : ℕ, g n :=
    hinj.tsum_eq fun n hn => by
      simp only [Function.mem_support, ne_eq, g] at hn
      by_cases hc : n ≠ 0 ∧ d ∣ n
      · rcases hc.2 with ⟨m, rfl⟩; exact ⟨m, rfl⟩
      · rw [ite_eq_right hc] at hn; exact absurd rfl hn
  rw [← h1]
  refine tsum_congr fun m => ?_
  unfold g
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hne : d * m ≠ 0 := (Nat.mul_pos hd_pos (Nat.pos_of_ne_zero hm)).ne'
    rw [ite_eq_left ⟨hne, dvd_mul_right d m⟩, ite_eq_right hm, Nat.mul_div_right m hd_pos]

/-- Reindexing a `ℤ`-series restricted to nonzero multiples of `d ≥ 1`. -/
theorem tsum_int_ne_zero_dvd_eq {f : ℤ → ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (∑' l : ℤ, if l ≠ 0 ∧ (d : ℤ) ∣ l then f (l / (d : ℤ)) else 0) =
      ∑' l' : ℤ, if l' = 0 then (0 : ℝ) else f l' := by
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hinj : Function.Injective (fun l' : ℤ => (d : ℤ) * l') := mul_right_injective₀ hd0
  let g : ℤ → ℝ := fun l => if l ≠ 0 ∧ (d : ℤ) ∣ l then f (l / (d : ℤ)) else 0
  have h1 : (∑' l' : ℤ, g ((d : ℤ) * l')) = ∑' l : ℤ, g l :=
    hinj.tsum_eq fun l hl => by
      simp only [Function.mem_support, ne_eq, g] at hl
      by_cases hc : l ≠ 0 ∧ (d : ℤ) ∣ l
      · rcases hc.2 with ⟨l', rfl⟩; exact ⟨l', rfl⟩
      · rw [ite_eq_right hc] at hl; exact absurd rfl hl
  rw [← h1]
  refine tsum_congr fun l' => ?_
  unfold g
  by_cases hl' : l' = 0
  · subst hl'; simp
  · have hne : (d : ℤ) * l' ≠ 0 := mul_ne_zero hd0 hl'
    rw [ite_eq_left ⟨hne, dvd_mul_right (d : ℤ) l'⟩, ite_eq_right hl', Int.mul_ediv_cancel_left l' hd0]

/-- Summability of `l ↦ (1 + A * |l|)^(-3/2)` on `ℤ` for any `A > 0`. -/
theorem summable_inv_one_add_rpow32 {A : ℝ} (hA : 0 < A) :
    Summable (fun l : ℤ => (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) := by
  have hnz : Summable (fun l : ℤ => if l = 0 then (0 : ℝ) else (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) := by
    have hs := Real.summable_abs_int_rpow (show (1 : ℝ) < 3 / 2 by norm_num)
    refine Summable.of_nonneg_of_le (fun l => by split_ifs <;> positivity) (fun l => ?_)
      (hs.mul_left (A ^ (-(3 / 2 : ℝ))))
    split_ifs with hl
    · positivity
    · have hl_pos : 0 < |(l : ℝ)| := abs_pos.mpr (by exact_mod_cast hl)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hA.le, Real.rpow_neg hl_pos.le,
        ← mul_inv, ← Real.mul_rpow hA.le hl_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (3 / 2))
        (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
  have hadd := (summable_ite_eq_single (0 : ℤ) (1 : ℝ)).add hnz
  exact hadd.congr fun l => by
    by_cases hl : l = 0
    · subst hl; simp
    · simp [hl]

/-- Summability of `m ↦ if m = 0 then 0 else (1 + A * |m|)⁻¹ ^ 4` on `ℤ` for any `A > 0`. -/
theorem summable_inv_one_add_pow4_nz {A : ℝ} (hA : 0 < A) :
    Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else (1 + A * |(m : ℝ)|)⁻¹ ^ 4) := by
  have hs := Real.summable_abs_int_rpow (show (1 : ℝ) < 4 by norm_num)
  refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
    (hs.mul_left (A ^ (-(4 : ℝ))))
  split_ifs with hm
  · positivity
  · have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
    have h1 : (1 + A * |(m : ℝ)|)⁻¹ ^ 4 = (1 + A * |(m : ℝ)|) ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
    rw [h1, Real.rpow_neg (by positivity), Real.rpow_neg hA.le, Real.rpow_neg hm_pos.le,
      ← mul_inv, ← Real.mul_rpow hA.le hm_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) 4)
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))

/-! ### 2. Named Range 2 `l`-Summands and Helper Bounds -/

private def r2B22 (T₀ F₂ M₂ : ℝ) (R A₀ : ℕ) (l : ℤ) : ℝ :=
  if l = 0 then 0 else
    (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
      ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, if R ∣ A₀ * f₂ then 2 * M₂ * (Nat.gcd R l.natAbs : ℝ) else 0

private def r2B23 (T₀ M₂ : ℝ) (R h₁ h₂ w ν : ℕ) (l : ℤ) : ℝ :=
  if l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l then
    (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
      (if ((R / (h₁ * h₂) / ν : ℕ) : ℤ) ∣ (l / ((h₁ * h₂ / w : ℕ) : ℤ))
       then 8 * ((R / (h₁ * h₂) : ℕ) : ℝ) / M₂ else 0)
  else 0

private def r2B24 (T₀ : ℝ) (R A₀ h₁ h₂ w ν : ℕ) (l : ℤ) : ℝ :=
  if l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l then
    (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
      (2 * (((l / ((h₁ * h₂ / w : ℕ) : ℤ)) * ((A₀ / h₁ : ℕ) : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))
  else 0

private def r2B25 (T₀ F₂ M₂ : ℝ) (R c₀ A₀ h₁ h₂ w ν ν₁ : ℕ) (σ l : ℤ) : ℝ :=
  if l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l then
    (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
      ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
        ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
          let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) -
            (l / ((h₁ * h₂ / w : ℕ) : ℤ)) * ((A₀ / h₁ : ℕ) : ℤ) * σ * (ν : ℤ)
          if N_c ≠ 0 ∧ ((R / (h₁ * h₂) : ℕ) : ℤ) ∣ N_c then
            (1 + (M₂ * ((ν / ν₁ : ℕ) : ℝ) / ((R / (h₁ * h₂) : ℕ) : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
              (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / ((R / (h₁ * h₂) : ℕ) : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
          else 0
  else 0

private theorem r2B23_nonneg {T₀ M₂ : ℝ} {R h₁ h₂ w ν : ℕ} (hT₀ : 0 < T₀) (hM₂ : 0 < M₂) (l : ℤ) :
    0 ≤ r2B23 T₀ M₂ R h₁ h₂ w ν l := by
  unfold r2B23; split_ifs <;> positivity

private theorem r2B24_nonneg {T₀ : ℝ} {R A₀ h₁ h₂ w ν : ℕ} (hT₀ : 0 < T₀) (l : ℤ) :
    0 ≤ r2B24 T₀ R A₀ h₁ h₂ w ν l := by
  unfold r2B24; split_ifs <;> positivity

private theorem r2B25_nonneg {T₀ F₂ M₂ : ℝ} {R c₀ A₀ h₁ h₂ w ν ν₁ : ℕ} {σ : ℤ}
    (hT₀ : 0 < T₀) (hF₂ : 0 < F₂) (hM₂ : 0 < M₂) (l : ℤ) :
    0 ≤ r2B25 T₀ F₂ M₂ R c₀ A₀ h₁ h₂ w ν ν₁ σ l := by
  unfold r2B25; split_ifs
  · exact mul_nonneg (by positivity) (tsum_nonneg fun r => by
      split_ifs
      · exact le_rfl
      · exact tsum_nonneg fun k => by dsimp only; split_ifs <;> positivity)
  · exact le_rfl

private theorem summable_r2B22 {T₀ F₂ M₂ : ℝ} {R A₀ : ℕ} [NeZero R] (hT₀ : 0 < T₀) (hM₂ : 0 < M₂) :
    Summable (r2B22 T₀ F₂ M₂ R A₀) := by
  have hR_pos : 0 < R := NeZero.pos R
  have hR_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  refine Summable.of_nonneg_of_le (fun l => by
      unfold r2B22; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
    (fun l => ?_) ((summable_inv_one_add_rpow32 (div_pos hT₀ hR_R)).mul_right ((⌊2 * F₂⌋₊ : ℝ) * (2 * M₂ * (R : ℝ))))
  unfold r2B22; split_ifs with hl
  · positivity
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum (g := fun _ => 2 * M₂ * (R : ℝ)) fun f₂ _ => ?_).trans ?_
    · split_ifs
      · have hg : (Nat.gcd R l.natAbs : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.gcd_le_left l.natAbs hR_pos
        gcongr
      · positivity
    · simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      rw [show ⌊2 * F₂⌋₊ + 1 - 1 = ⌊2 * F₂⌋₊ by omega]

private theorem summable_r2B23 {T₀ M₂ : ℝ} {R h₁ h₂ w ν : ℕ} [NeZero R] (hT₀ : 0 < T₀) (hM₂ : 0 < M₂) :
    Summable (r2B23 T₀ M₂ R h₁ h₂ w ν) := by
  have hR_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast NeZero.pos R
  refine Summable.of_nonneg_of_le (fun l => by unfold r2B23; split_ifs <;> positivity) (fun l => ?_)
    ((summable_inv_one_add_rpow32 (div_pos hT₀ hR_R)).mul_right (8 * ((R / (h₁ * h₂) : ℕ) : ℝ) / M₂))
  unfold r2B23; split_ifs
  · exact le_rfl
  · simp; positivity
  · positivity

private theorem summable_r2B24 {T₀ : ℝ} {R A₀ h₁ h₂ w ν : ℕ} [NeZero R] (hT₀ : 0 < T₀) :
    Summable (r2B24 T₀ R A₀ h₁ h₂ w ν) := by
  have hR_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast NeZero.pos R
  have hA_pos : 0 < T₀ / (R : ℝ) := div_pos hT₀ hR_R
  obtain ⟨C_d, hCd_pos, hCd⟩ := nat_divisors_card_le_rpow (η := 1 / 4) (by norm_num)
  let B_f := A₀ / h₁
  have hdom : Summable (fun l : ℤ => if l = 0 then (0 : ℝ) else
      |(l : ℝ)| ^ (1 / 4 : ℝ) * (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) := by
    have h1 := Real.summable_abs_int_rpow (show (1 : ℝ) < 5 / 4 by norm_num)
    refine Summable.of_nonneg_of_le (fun l => by split_ifs <;> positivity) (fun l => ?_)
      ((h1.mul_left ((T₀ / (R : ℝ)) ^ (-(5 / 4 : ℝ)))).mul_left ((max 1 (T₀ / (R : ℝ))⁻¹) ^ (1 / 4 : ℝ)))
    split_ifs with hl
    · positivity
    · have hl_pos : 0 < |(l : ℝ)| := abs_pos.mpr (by exact_mod_cast hl)
      have hr1 := rpow_mul_inv_one_add_le (A := T₀ / (R : ℝ)) (x := |(l : ℝ)|) (p := 3 / 2) (η := 1 / 4)
        hA_pos (abs_nonneg (l : ℝ)) (by norm_num)
      refine hr1.trans ?_
      rw [show (3 / 2 : ℝ) - 1 / 4 = 5 / 4 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hA_pos.le, Real.rpow_neg hl_pos.le,
        ← mul_inv, ← Real.mul_rpow hA_pos.le hl_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (5 / 4))
        (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
  refine Summable.of_nonneg_of_le (fun l => by unfold r2B24; split_ifs <;> positivity) (fun l => ?_)
    (hdom.mul_left (2 * C_d * ((max 1 ((B_f * ν : ℕ) : ℝ)) ^ (1 / 4 : ℝ))))
  unfold r2B24
  by_cases hc : l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l
  · rw [ite_eq_left hc, ite_eq_right hc.1]
    rcases eq_or_ne (((l / ((h₁ * h₂ / w : ℕ) : ℤ)) * (B_f : ℤ) * (ν : ℤ)).natAbs) 0 with h0 | hne0
    · rw [h0]; simp; positivity
    · have hpos : 1 ≤ ((l / ((h₁ * h₂ / w : ℕ) : ℤ)) * (B_f : ℤ) * (ν : ℤ)).natAbs := Nat.pos_of_ne_zero hne0
      have hdiv := hCd _ hpos
      have hle_na : (((l / ((h₁ * h₂ / w : ℕ) : ℤ)) * (B_f : ℤ) * (ν : ℤ)).natAbs : ℝ) ≤
          |(l : ℝ)| * max 1 ((B_f * ν : ℕ) : ℝ) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Nat.cast_mul, Nat.cast_mul]
        have hql : ((l / ((h₁ * h₂ / w : ℕ) : ℤ)).natAbs : ℝ) ≤ |(l : ℝ)| := by
          have h1 : (l / ((h₁ * h₂ / w : ℕ) : ℤ)).natAbs ≤ l.natAbs := Int.natAbs_ediv_le_natAbs l _
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast h1
        have h2 : (B_f : ℝ) * (ν : ℝ) ≤ max 1 ((B_f * ν : ℕ) : ℝ) := by
          rw [Nat.cast_mul]; exact le_max_right _ _
        calc ((l / ((h₁ * h₂ / w : ℕ) : ℤ)).natAbs : ℝ) * (B_f : ℝ) * (ν : ℝ)
            = ((l / ((h₁ * h₂ / w : ℕ) : ℤ)).natAbs : ℝ) * ((B_f : ℝ) * (ν : ℝ)) := by ring
          _ ≤ |(l : ℝ)| * max 1 ((B_f * ν : ℕ) : ℝ) := by gcongr
      have hrp : ((((l / ((h₁ * h₂ / w : ℕ) : ℤ)) * (B_f : ℤ) * (ν : ℤ)).natAbs : ℝ)) ^ (1 / 4 : ℝ) ≤
          |(l : ℝ)| ^ (1 / 4 : ℝ) * (max 1 ((B_f * ν : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.mul_rpow (abs_nonneg _) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hle_na (by norm_num)
      calc (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
            (2 * (((l / ((h₁ * h₂ / w : ℕ) : ℤ)) * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))
          ≤ (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              (2 * (C_d * (|(l : ℝ)| ^ (1 / 4 : ℝ) * (max 1 ((B_f * ν : ℕ) : ℝ)) ^ (1 / 4 : ℝ)))) := by
            gcongr; exact hdiv.trans (mul_le_mul_of_nonneg_left hrp hCd_pos.le)
        _ = 2 * C_d * (max 1 ((B_f * ν : ℕ) : ℝ)) ^ (1 / 4 : ℝ) *
              (|(l : ℝ)| ^ (1 / 4 : ℝ) * (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) := by ring
  · rw [ite_eq_right hc]; split_ifs <;> positivity

private theorem summable_r2B25 {T₀ F₂ M₂ : ℝ} {R c₀ A₀ h₁ h₂ w ν ν₁ : ℕ} [NeZero R] {σ : ℤ}
    (hT₀ : 0 < T₀) (hF₂ : 0 < F₂) (hM₂ : 0 < M₂)
    (hh₁ : h₁ ∈ A₀.divisors) (hh₂ : h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊)
    (hh_dvd : h₁ * h₂ ∣ R) (hν : ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊) (hν₁ : ν₁ ∈ ν.divisors) :
    Summable (r2B25 T₀ F₂ M₂ R c₀ A₀ h₁ h₂ w ν ν₁ σ) := by
  have hR_pos : 0 < R := NeZero.pos R
  have hR_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hh₂_pos : 0 < h₂ := by have := (Finset.mem_Icc.mp hh₂).1; omega
  have hh_pos : 0 < h₁ * h₂ := Nat.mul_pos (Nat.pos_of_mem_divisors hh₁) hh₂_pos
  have hR'_pos : 0 < R / (h₁ * h₂) := Nat.div_pos (Nat.le_of_dvd hR_pos hh_dvd) hh_pos
  have hν_pos : 0 < ν := by have := (Finset.mem_Icc.mp hν).1; omega
  have hν₁_pos : 0 < ν₁ := Nat.pos_of_mem_divisors hν₁
  have hν₂_pos : 0 < ν / ν₁ := Nat.div_pos (Nat.le_of_dvd hν_pos (Nat.mem_divisors.mp hν₁).1) hν₁_pos
  let Ar : ℝ := M₂ * ((ν / ν₁ : ℕ) : ℝ) / ((R / (h₁ * h₂) : ℕ) : ℝ)
  let Ak : ℝ := (F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / ((R / (h₁ * h₂) : ℕ) : ℝ)
  have hAr_pos : 0 < Ar := by unfold Ar; positivity
  have hAk_pos : 0 < Ak := by unfold Ak; positivity
  refine Summable.of_nonneg_of_le (fun l => by
    unfold r2B25; split_ifs
    · exact mul_nonneg (by positivity) (tsum_nonneg fun r => by split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => by split_ifs <;> positivity])
    · exact le_rfl) (fun l => ?_)
    ((summable_inv_one_add_rpow32 (div_pos hT₀ hR_R)).mul_right ((8 / Ar) * (8 / Ak)))
  unfold r2B25; split_ifs with hc
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hk_sum (r₂'' : ℤ) :
        (∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
          let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) -
            (l / ((h₁ * h₂ / w : ℕ) : ℤ)) * ((A₀ / h₁ : ℕ) : ℤ) * σ * (ν : ℤ)
          if N_c ≠ 0 ∧ ((R / (h₁ * h₂) : ℕ) : ℤ) ∣ N_c then
            (1 + Ar * |(r₂'' : ℝ)|)⁻¹ ^ 4 * (1 + Ak * |(k_f' : ℝ)|)⁻¹ ^ 4
          else 0) ≤
        (1 + Ar * |(r₂'' : ℝ)|)⁻¹ ^ 4 * (8 / Ak) := by
      have hdom_k : Summable (fun k : ℤ => (1 + Ar * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
          (if k = 0 then (0 : ℝ) else (1 + Ak * |(k : ℝ)|)⁻¹ ^ 4)) :=
        (summable_inv_one_add_pow4_nz hAk_pos).mul_left _
      have hle_k (k : ℤ) :
          (if k = 0 then (0 : ℝ) else
            let N_c : ℤ := ((ν₁ : ℤ) * k) * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) -
              (l / ((h₁ * h₂ / w : ℕ) : ℤ)) * ((A₀ / h₁ : ℕ) : ℤ) * σ * (ν : ℤ)
            if N_c ≠ 0 ∧ ((R / (h₁ * h₂) : ℕ) : ℤ) ∣ N_c then
              (1 + Ar * |(r₂'' : ℝ)|)⁻¹ ^ 4 * (1 + Ak * |(k : ℝ)|)⁻¹ ^ 4 else 0) ≤
          (1 + Ar * |(r₂'' : ℝ)|)⁻¹ ^ 4 * (if k = 0 then (0 : ℝ) else (1 + Ak * |(k : ℝ)|)⁻¹ ^ 4) := by
        dsimp only; split_ifs
        · simp
        · exact le_rfl
        · positivity
      have hs_k := Summable.of_nonneg_of_le (fun k => by dsimp only; split_ifs <;> positivity) hle_k hdom_k
      refine (hs_k.tsum_le_tsum hle_k hdom_k).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_inv_one_add_pow4_ne_zero hAk_pos) (by positivity)
    have hdom_r : Summable (fun r : ℤ => (8 / Ak) * (if r = 0 then (0 : ℝ) else (1 + Ar * |(r : ℝ)|)⁻¹ ^ 4)) :=
      (summable_inv_one_add_pow4_nz hAr_pos).mul_left _
    have hle_r (r : ℤ) :
        (if r = 0 then (0 : ℝ) else ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
          let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r) * (c₀ : ℤ) -
            (l / ((h₁ * h₂ / w : ℕ) : ℤ)) * ((A₀ / h₁ : ℕ) : ℤ) * σ * (ν : ℤ)
          if N_c ≠ 0 ∧ ((R / (h₁ * h₂) : ℕ) : ℤ) ∣ N_c then
            (1 + Ar * |(r : ℝ)|)⁻¹ ^ 4 * (1 + Ak * |(k_f' : ℝ)|)⁻¹ ^ 4 else 0) ≤
        (8 / Ak) * (if r = 0 then (0 : ℝ) else (1 + Ar * |(r : ℝ)|)⁻¹ ^ 4) := by
      split_ifs with hr
      · simp
      · exact (hk_sum r).trans_eq (by ring)
    have hs_r := Summable.of_nonneg_of_le (fun r => by split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => by dsimp only; split_ifs <;> positivity]) hle_r hdom_r
    refine (hs_r.tsum_le_tsum hle_r hdom_r).trans ?_
    rw [tsum_mul_left]
    calc (8 / Ak) * ∑' r : ℤ, (if r = 0 then (0 : ℝ) else (1 + Ar * |(r : ℝ)|)⁻¹ ^ 4)
        ≤ (8 / Ak) * (8 / Ar) := mul_le_mul_of_nonneg_left (tsum_inv_one_add_pow4_ne_zero hAr_pos) (by positivity)
      _ = (8 / Ar) * (8 / Ak) := by ring
  · positivity

private def r2BigRHS (T₀ F₂ M₂ : ℝ) (R c₀ A₀ : ℕ) (σ l : ℤ) : ℝ :=
  r2B22 T₀ F₂ M₂ R A₀ l +
    ∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
      if h₁ * h₂ ∣ R then
        ∑ w ∈ (h₁ * h₂).divisors,
          ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
            if ν ∣ R / (h₁ * h₂) then
              576 * ((h₁ * h₂ / w : ℕ) : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ))) *
                (r2B23 T₀ M₂ R h₁ h₂ w ν l + r2B24 T₀ R A₀ h₁ h₂ w ν l +
                  ∑ ν₁ ∈ ν.divisors, r2B25 T₀ F₂ M₂ R c₀ A₀ h₁ h₂ w ν ν₁ σ l)
            else 0
      else 0

private theorem r2BigRHS_summable_and_tsum {T₀ F₂ M₂ : ℝ} {R c₀ A₀ : ℕ} [NeZero R] {σ : ℤ}
    (hT₀ : 0 < T₀) (hF₂ : 0 < F₂) (hM₂ : 0 < M₂) :
    Summable (r2BigRHS T₀ F₂ M₂ R c₀ A₀ σ) ∧
    (∑' l : ℤ, r2BigRHS T₀ F₂ M₂ R c₀ A₀ σ l) =
      (∑' l : ℤ, r2B22 T₀ F₂ M₂ R A₀ l) +
        ∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
          if h₁ * h₂ ∣ R then
            ∑ w ∈ (h₁ * h₂).divisors,
              ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
                if ν ∣ R / (h₁ * h₂) then
                  576 * ((h₁ * h₂ / w : ℕ) : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ))) *
                    ((∑' l : ℤ, r2B23 T₀ M₂ R h₁ h₂ w ν l) + (∑' l : ℤ, r2B24 T₀ R A₀ h₁ h₂ w ν l) +
                      ∑ ν₁ ∈ ν.divisors, ∑' l : ℤ, r2B25 T₀ F₂ M₂ R c₀ A₀ h₁ h₂ w ν ν₁ σ l)
                else 0
          else 0 := by
  have hs_inner (h₁ : ℕ) (hh₁ : h₁ ∈ A₀.divisors) (h₂ : ℕ) (hh₂ : h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊)
      (hdvd : h₁ * h₂ ∣ R) (w : ℕ) (ν : ℕ) (hν : ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊) :
      Summable (fun l : ℤ => if ν ∣ R / (h₁ * h₂) then
        576 * ((h₁ * h₂ / w : ℕ) : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ))) *
          (r2B23 T₀ M₂ R h₁ h₂ w ν l + r2B24 T₀ R A₀ h₁ h₂ w ν l +
            ∑ ν₁ ∈ ν.divisors, r2B25 T₀ F₂ M₂ R c₀ A₀ h₁ h₂ w ν ν₁ σ l) else 0) := by
    by_cases hνd : ν ∣ R / (h₁ * h₂)
    · simp only [ite_eq_left hνd]
      exact (((summable_r2B23 hT₀ hM₂).add (summable_r2B24 hT₀)).add
        (summable_sum fun ν₁ hν₁ => summable_r2B25 hT₀ hF₂ hM₂ hh₁ hh₂ hdvd hν hν₁)).mul_left _
    · simp only [ite_eq_right hνd]; exact summable_zero
  have hs_h₂ (h₁ : ℕ) (hh₁ : h₁ ∈ A₀.divisors) (h₂ : ℕ) (hh₂ : h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊) :
      Summable (fun l : ℤ => if h₁ * h₂ ∣ R then
        ∑ w ∈ (h₁ * h₂).divisors, ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
          if ν ∣ R / (h₁ * h₂) then
            576 * ((h₁ * h₂ / w : ℕ) : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ))) *
              (r2B23 T₀ M₂ R h₁ h₂ w ν l + r2B24 T₀ R A₀ h₁ h₂ w ν l +
                ∑ ν₁ ∈ ν.divisors, r2B25 T₀ F₂ M₂ R c₀ A₀ h₁ h₂ w ν ν₁ σ l) else 0 else 0) := by
    by_cases hdvd : h₁ * h₂ ∣ R
    · simp only [ite_eq_left hdvd]
      exact summable_sum fun w _ => summable_sum fun ν hν => hs_inner h₁ hh₁ h₂ hh₂ hdvd w ν hν
    · simp only [ite_eq_right hdvd]; exact summable_zero
  have hs_tail : Summable (fun l : ℤ => ∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
      if h₁ * h₂ ∣ R then ∑ w ∈ (h₁ * h₂).divisors, ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
        if ν ∣ R / (h₁ * h₂) then
          576 * ((h₁ * h₂ / w : ℕ) : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ))) *
            (r2B23 T₀ M₂ R h₁ h₂ w ν l + r2B24 T₀ R A₀ h₁ h₂ w ν l +
              ∑ ν₁ ∈ ν.divisors, r2B25 T₀ F₂ M₂ R c₀ A₀ h₁ h₂ w ν ν₁ σ l) else 0 else 0) :=
    summable_sum fun h₁ hh₁ => summable_sum fun h₂ hh₂ => hs_h₂ h₁ hh₁ h₂ hh₂
  refine ⟨(summable_r2B22 hT₀ hM₂).add hs_tail, ?_⟩
  unfold r2BigRHS
  rw [Summable.tsum_add (summable_r2B22 hT₀ hM₂) hs_tail]
  refine congrArg (_ + ·) ?_
  rw [Summable.tsum_finsetSum fun h₁ hh₁ => summable_sum fun h₂ hh₂ => hs_h₂ h₁ hh₁ h₂ hh₂]
  refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
  rw [Summable.tsum_finsetSum fun h₂ hh₂ => hs_h₂ h₁ hh₁ h₂ hh₂]
  refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
  by_cases hdvd : h₁ * h₂ ∣ R
  · simp only [ite_eq_left hdvd]
    rw [Summable.tsum_finsetSum fun w _ => summable_sum fun ν hν => hs_inner h₁ hh₁ h₂ hh₂ hdvd w ν hν]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Summable.tsum_finsetSum fun ν hν => hs_inner h₁ hh₁ h₂ hh₂ hdvd w ν hν]
    refine Finset.sum_congr rfl fun ν hν => ?_
    by_cases hνd : ν ∣ R / (h₁ * h₂)
    · simp only [ite_eq_left hνd, tsum_mul_left]
      have hs25 : Summable (fun l : ℤ => ∑ ν₁ ∈ ν.divisors, r2B25 T₀ F₂ M₂ R c₀ A₀ h₁ h₂ w ν ν₁ σ l) :=
        summable_sum fun ν₁ hν₁ => summable_r2B25 hT₀ hF₂ hM₂ hh₁ hh₂ hdvd hν hν₁
      rw [Summable.tsum_add ((summable_r2B23 hT₀ hM₂).add (summable_r2B24 hT₀)) hs25,
        Summable.tsum_add (summable_r2B23 hT₀ hM₂) (summable_r2B24 hT₀),
        Summable.tsum_finsetSum fun ν₁ hν₁ => summable_r2B25 hT₀ hF₂ hM₂ hh₁ hh₂ hdvd hν hν₁]
    · simp only [ite_eq_right hνd, tsum_zero]
  · simp only [ite_eq_right hdvd, tsum_zero]

/-! ### 3. Range 2 `t`-Poisson Evaluation (`l = 0` + `l ≠ 0` Cases 2.2–2.5) -/

/-- Exact `t`-Poisson evaluation for a single Range 2 tuple `(R, T₀, ξ₁, c₀, A₀, σ, A₁, Ψ, Φ₂, W₂)`:
applies `poisson_kloosterman_c2`, moves `∑ f₂, ∑ m₂` inside `∑' l`, bounds `𝓕 f (l / R)` by
`fourier_prod_A1_bound`, and bounds `l = 0` (Case 2.1) and `l ≠ 0` (Cases 2.2–2.5 via
`range2_m2_f2_poisson_eval`). -/
theorem range2_t_poisson_eval :
    ∃ C_tp : ℝ, 0 < C_tp ∧
      ∀ {A₁ Ψ Φ₂ W₂ : ℝ → ℂ} {M F₂ M₂ K_A K_Ψ KΦ KW T₀ ξ₁ : ℝ}
        {R c₀ A₀ : ℕ} [NeZero R] {σ : ℤ},
        0 < M → 0 < F₂ → 0 < M₂ → 0 ≤ K_A → 0 ≤ K_Ψ → 0 ≤ KΦ → 0 ≤ KW → 0 < T₀ →
        1 ≤ c₀ → 1 ≤ A₀ → R.Coprime c₀ → |σ| = 1 →
        ContDiff ℝ 4 A₁ → (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ K_A * M ^ (-(k : ℤ))) →
        ContDiff ℝ 2 Ψ → (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) →
        (∀ j ≤ 2, ∀ τ, ‖iteratedDeriv j Ψ τ‖ ≤ K_Ψ) →
        ContDiff ℝ 4 Φ₂ → (∀ x ∉ Set.Icc (F₂ / 2) (2 * F₂), Φ₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ₂ x‖ ≤ KΦ * F₂ ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (M₂ / 2) (2 * M₂), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ KW * M₂ ^ (-(k : ℤ))) →
        ‖∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
              ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
                Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
                  ZMod.stdAddChar
                    (((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)‖ ≤
          C_tp * K_Ψ * K_A * KΦ * KW * M * (T₀ / (R : ℝ)) * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) * (
            -- Case 2.1 (`l = 0`):
            (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
              (Nat.gcd R (A₀ * f₂ * m₂) : ℝ)) +
            -- Case 2.2 (`l ≠ 0`, `r₂ = 0`):
            (∑' l : ℤ, if l = 0 then (0 : ℝ) else
              (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
                  if R ∣ A₀ * f₂ then 2 * M₂ * (Nat.gcd R l.natAbs : ℝ) else 0) +
            -- Cases 2.3 + 2.4 + 2.5 (`l ≠ 0`, `r₂ ≠ 0`):
            (∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
              if h₁ * h₂ ∣ R then
                ∑ w ∈ (h₁ * h₂).divisors,
                  ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
                    if ν ∣ R / (h₁ * h₂) then
                      576 * ((h₁ * h₂ / w : ℕ) : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (
                        (∑' l : ℤ, if l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l then
                          (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                            (if ((R / (h₁ * h₂) / ν : ℕ) : ℤ) ∣ (l / ((h₁ * h₂ / w : ℕ) : ℤ))
                             then 8 * ((R / (h₁ * h₂) : ℕ) : ℝ) / M₂ else 0)
                         else 0) +
                        (∑' l : ℤ, if l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l then
                          (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                            (2 * (((l / ((h₁ * h₂ / w : ℕ) : ℤ)) * ((A₀ / h₁ : ℕ) : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))
                         else 0) +
                        (∑ ν₁ ∈ ν.divisors,
                          ∑' l : ℤ, if l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l then
                            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                              ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
                                ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
                                  let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) -
                                    (l / ((h₁ * h₂ / w : ℕ) : ℤ)) * ((A₀ / h₁ : ℕ) : ℤ) * σ * (ν : ℤ)
                                  if N_c ≠ 0 ∧ ((R / (h₁ * h₂) : ℕ) : ℤ) ∣ N_c then
                                    (1 + (M₂ * ((ν / ν₁ : ℕ) : ℝ) / ((R / (h₁ * h₂) : ℕ) : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                                      (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / ((R / (h₁ * h₂) : ℕ) : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
                                  else 0
                          else 0))
                    else 0
              else 0)) := by
  obtain ⟨C_pair, hC_pos, hC_pair⟩ := fourier_prod_A1_bound
  refine ⟨C_pair, hC_pos, fun {A₁ Ψ Φ₂ W₂ M F₂ M₂ K_A K_Ψ KΦ KW T₀ ξ₁ R c₀ A₀} _ {σ}
      hM hF₂ hM₂ hKA hKΨ hKΦ hKW hT₀ hc₀ hA₀ hcop_c₀ hσ
      hA₁_sm hA₁_supp hA₁_bd hΨ_sm hΨ_supp hΨ_bd
      hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd => ?_⟩
  have hR_pos : 0 < R := NeZero.pos R
  have hR_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hA_pos : 0 < T₀ / (R : ℝ) := div_pos hT₀ hR_R
  have hσ_ne : σ ≠ 0 := fun h => by simp [h] at hσ
  have hσ_na : σ.natAbs = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hσ with h | h <;> simp [h]
  -- Step 1: Smooth function `f(t) = g(t / T₀)` with `g(τ) = if 1/2 < τ then Ψ τ * 𝓕 A₁ (ξ₁ / τ) else 0`.
  let g : ℝ → ℂ := fun τ => if 1 / 2 < τ then Ψ τ * 𝓕 A₁ (ξ₁ / τ) else 0
  let f : ℝ → ℂ := fun t => g (t / T₀)
  have hg_supp : ∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, g τ = 0 := fun τ hτ => by
    unfold g; split_ifs
    · rw [hΨ_supp τ hτ, zero_mul]
    · rfl
  have hf_supp : ∀ t ∉ Set.Icc (3 / 4 * T₀) (5 * T₀), f t = 0 := fun t ht => by
    unfold f
    refine hg_supp (t / T₀) fun hm => ht ?_
    exact ⟨(le_div_iff₀ hT₀).mp hm.1, (div_le_iff₀ hT₀).mp hm.2⟩
  have hg_sm : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
    · have hopen : τ ∈ Set.Ioo (1 / 2 : ℝ) 6 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hev : g =ᶠ[𝓝 τ] fun s => Ψ s * 𝓕 A₁ (ξ₁ / s) := by
        filter_upwards [isOpen_Ioo.mem_nhds hopen] with s hs
        unfold g; rw [ite_eq_left hs.1]
      have h1 : ContDiffAt ℝ 2 Ψ τ := hΨ_sm.contDiffAt
      have h2 : ContDiffAt ℝ 2 (fun s => 𝓕 A₁ (ξ₁ / s)) τ :=
        (contDiffOn_fourier_inv_scale hM hA₁_sm.continuous hA₁_supp ξ₁).contDiffAt
          (isOpen_Ioo.mem_nhds hopen)
      exact (h1.mul h2).congr_of_eventuallyEq hev
    · have hev : g =ᶠ[𝓝 τ] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hτ] with s hs; exact hg_supp s hs
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hf_sm : ContDiff ℝ 2 f := hg_sm.comp (contDiff_id.div_const T₀)
  -- Step 2: Uniform decay of `𝓕 f (l / R)` from `fourier_prod_A1_bound`.
  have hFf_bd (l : ℤ) :
      ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ ≤
        C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
          (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) := by
    rw [fourier_comp_div hT₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT₀.le]
    have hint_eq :
        (∫ τ : ℝ, g τ * Complex.exp (-(2 * ↑Real.pi * Complex.I * ((T₀ * ((l : ℝ) / (R : ℝ)) : ℝ) : ℂ) * (τ : ℂ)))) =
          ∫ τ : ℝ, Ψ τ * 𝓕 A₁ (ξ₁ / τ) *
            Complex.exp (-(2 * ↑Real.pi * Complex.I * ((T₀ * ((l : ℝ) / (R : ℝ)) : ℝ) : ℂ) * (τ : ℂ))) := by
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      dsimp only
      by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
      · unfold g; rw [ite_eq_left (by linarith [hτ.1] : 1 / 2 < τ)]
      · rw [hg_supp τ hτ, hΨ_supp τ hτ, zero_mul, zero_mul, zero_mul]
    rw [hint_eq]
    have h1 := hC_pair (ξ₁ := ξ₁) (ξ_t := T₀ * ((l : ℝ) / (R : ℝ))) hM hKA hKΨ hA₁_sm hA₁_supp hA₁_bd
      hΨ_sm hΨ_supp hΨ_bd
    have habs : |T₀ * ((l : ℝ) / (R : ℝ))| = (T₀ / (R : ℝ)) * |(l : ℝ)| := by
      rw [show T₀ * ((l : ℝ) / (R : ℝ)) = (T₀ / (R : ℝ)) * (l : ℝ) by ring, abs_mul,
        abs_of_pos hA_pos]
    rw [habs] at h1
    calc T₀ * ‖∫ τ : ℝ, _‖
        ≤ T₀ * (C_pair * K_Ψ * K_A * M * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h1 hT₀.le
      _ = C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) := by ring
  -- Step 3: Apply `poisson_kloosterman_c2` and pull `∑ f₂, ∑ m₂` inside `∑' l`.
  let KlSum (l : ℤ) : ℂ :=
    ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
      Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
        kloostermanSum R (l : ZMod R)
          ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹)
  have hKl_triv (f₂ m₂ : ℕ) (l : ℤ) :
      ‖kloostermanSum R (l : ZMod R) ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹)‖ ≤ (R : ℝ) := by
    unfold kloostermanSum
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => le_of_eq ((ZMod.toCircle _).norm_coe)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast (by rw [ZMod.card_units_eq_totient]; exact Nat.totient_le R)
  have hterm_summ (f₂ m₂ : ℕ) :
      Summable (fun l : ℤ =>
        Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
          (((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) *
            kloostermanSum R (l : ZMod R) ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹))) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_)
      ((summable_inv_one_add_rpow32 hA_pos).mul_left
        (‖Φ₂ (f₂ : ℝ)‖ * ‖W₂ (m₂ : ℝ)‖ * (C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)))))
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_R.le]
    have h1 := hFf_bd l
    have h2 := hKl_triv f₂ m₂ l
    have h3 : (R : ℝ)⁻¹ * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ *
        ‖kloostermanSum R (l : ZMod R) ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹)‖ ≤
        (R : ℝ)⁻¹ * (C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
          (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) * (R : ℝ) := by gcongr
    have h4 : (R : ℝ)⁻¹ * (C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
        (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) * (R : ℝ) =
        C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
          (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) := by field_simp [hR_R.ne']
    rw [h4] at h3
    calc ‖Φ₂ (f₂ : ℝ)‖ * ‖W₂ (m₂ : ℝ)‖ * ((R : ℝ)⁻¹ * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ *
            ‖kloostermanSum R (l : ZMod R) _‖)
        ≤ ‖Φ₂ (f₂ : ℝ)‖ * ‖W₂ (m₂ : ℝ)‖ * (C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = ‖Φ₂ (f₂ : ℝ)‖ * ‖W₂ (m₂ : ℝ)‖ * (C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ))) *
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) := by ring
  have hpoiss_swap :
      (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
          Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
            ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
                ZMod.stdAddChar
                  (((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)) =
        ∑' l : ℤ, ((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) * KlSum l := by
    have hinner (f₂ m₂ : ℕ) :
        (∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
            Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
              ZMod.stdAddChar
                (((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)) =
          ∑' l : ℤ, ((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) *
            kloostermanSum R (l : ZMod R) ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) := by
      have hfeq :
          (∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
                ZMod.stdAddChar
                  (((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)) =
            ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              f (t : ℝ) * ZMod.stdAddChar
                (((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold f g
        by_cases hgt : 1 / 2 < (t : ℝ) / T₀
        · rw [ite_eq_left hgt]
        · rw [ite_eq_right hgt, hΨ_supp ((t : ℝ) / T₀) (fun hm => hgt (by linarith [hm.1])), zero_mul, zero_mul]
      rw [hfeq]
      exact poisson_kloosterman_c2 (A := 3 / 4 * T₀) (B := 5 * T₀) (by positivity) (by linarith) hf_sm hf_supp _
    calc (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
              ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R), _)
        = ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊, ∑' l : ℤ,
            Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
              (((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) *
                kloostermanSum R (l : ZMod R) ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹)) := by
          refine Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
          rw [hinner f₂ m₂, tsum_mul_left]
      _ = ∑' l : ℤ, ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
              (((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) *
                kloostermanSum R (l : ZMod R) ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹)) := by
          rw [Summable.tsum_finsetSum fun f₂ _ => summable_sum fun m₂ _ => hterm_summ f₂ m₂]
          refine Finset.sum_congr rfl fun f₂ _ => ?_
          rw [Summable.tsum_finsetSum fun m₂ _ => hterm_summ f₂ m₂]
      _ = ∑' l : ℤ, ((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) * KlSum l := by
          refine tsum_congr fun l => ?_
          unfold KlSum
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₂ _ => by ring
  rw [hpoiss_swap]
  -- Step 4: Bound `‖∑' l, ...‖` and split `l = 0` vs `l ≠ 0`.
  have hKl_norm_bd (l : ℤ) : ‖KlSum l‖ ≤ (⌊2 * F₂⌋₊ : ℝ) * (⌊2 * M₂⌋₊ : ℝ) * KΦ * KW * (R : ℝ) := by
    unfold KlSum
    refine (norm_sum_le _ _).trans ?_
    have hper (f₂ : ℕ) : ‖∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊, Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
        kloostermanSum R (l : ZMod R) ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹)‖ ≤
        (⌊2 * M₂⌋₊ : ℝ) * KΦ * KW * (R : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => KΦ * KW * (R : ℝ)) fun m₂ _ => ?_).trans ?_
      · rw [norm_mul, norm_mul]
        have h1 : ‖Φ₂ (f₂ : ℝ)‖ ≤ KΦ := by simpa [iteratedDeriv_zero] using hΦ_bd 0 (by omega) (f₂ : ℝ)
        have h2 : ‖W₂ (m₂ : ℝ)‖ ≤ KW := by simpa [iteratedDeriv_zero] using hW_bd 0 (by omega) (m₂ : ℝ)
        have h3 := hKl_triv f₂ m₂ l
        exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hKΦ) h3 (norm_nonneg _) (by positivity)
      · simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        rw [show ⌊2 * M₂⌋₊ + 1 - 1 = ⌊2 * M₂⌋₊ by omega]; ring_nf; exact le_rfl
    refine (Finset.sum_le_sum fun f₂ _ => hper f₂).trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [show ⌊2 * F₂⌋₊ + 1 - 1 = ⌊2 * F₂⌋₊ by omega]; ring_nf; exact le_rfl
  have hL_summ : Summable (fun l : ℤ => ‖((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) * KlSum l‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_)
      ((summable_inv_one_add_rpow32 hA_pos).mul_left
        (C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
          ((⌊2 * F₂⌋₊ : ℝ) * (⌊2 * M₂⌋₊ : ℝ) * KΦ * KW)))
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_R.le]
    have h1 := hFf_bd l
    have h2 := hKl_norm_bd l
    calc (R : ℝ)⁻¹ * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ * ‖KlSum l‖
        ≤ (R : ℝ)⁻¹ * (C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) *
            ((⌊2 * F₂⌋₊ : ℝ) * (⌊2 * M₂⌋₊ : ℝ) * KΦ * KW * (R : ℝ)) := by gcongr
      _ = C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
            ((⌊2 * F₂⌋₊ : ℝ) * (⌊2 * M₂⌋₊ : ℝ) * KΦ * KW) *
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) := by field_simp [hR_R.ne']
  set Pref : ℝ := C_pair * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ))
  have hPref_nn : 0 ≤ Pref := by unfold Pref; positivity
  have hsplit_norm :
      ‖∑' l : ℤ, ((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) * KlSum l‖ ≤
        Pref * ‖KlSum 0‖ +
          Pref * ∑' l : ℤ, if l = 0 then (0 : ℝ) else
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) * ‖KlSum l‖ := by
    have hnz_summ : Summable (fun l : ℤ => if l = 0 then (0 : ℝ) else
        (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) * ‖KlSum l‖) := by
      refine Summable.of_nonneg_of_le (fun l => by split_ifs <;> positivity) (fun l => ?_)
        ((summable_inv_one_add_rpow32 hA_pos).mul_right
          ((⌊2 * F₂⌋₊ : ℝ) * (⌊2 * M₂⌋₊ : ℝ) * KΦ * KW * (R : ℝ)))
      split_ifs
      · positivity
      · exact mul_le_mul_of_nonneg_left (hKl_norm_bd l) (by positivity)
    have hpt (l : ℤ) :
        ‖((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) * KlSum l‖ ≤
          (if l = 0 then Pref * ‖KlSum 0‖ else 0) +
            Pref * (if l = 0 then (0 : ℝ) else (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) * ‖KlSum l‖) := by
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_R.le]
      have h1 := hFf_bd l
      have hfac : (R : ℝ)⁻¹ * (C_pair * K_Ψ * K_A * M * T₀ * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
          (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) =
          Pref * (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) := by unfold Pref; ring
      have hle : (R : ℝ)⁻¹ * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ * ‖KlSum l‖ ≤
          Pref * (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) * ‖KlSum l‖ := by
        rw [← hfac]; gcongr
      by_cases hl : l = 0
      · subst hl; simp only [ite_true, mul_zero, add_zero, Int.cast_zero, abs_zero,
          Real.one_rpow, mul_one] at hle ⊢
        exact hle
      · simp only [ite_eq_right hl, zero_add]; exact hle.trans_eq (by ring)
    refine (norm_tsum_le_tsum_norm hL_summ).trans ?_
    refine (hL_summ.tsum_le_tsum hpt ((summable_ite_eq_single (0 : ℤ) _).add (hnz_summ.mul_left Pref))).trans_eq ?_
    rw [Summable.tsum_add (summable_ite_eq_single (0 : ℤ) _) (hnz_summ.mul_left Pref),
      tsum_ite_eq, tsum_mul_left]
  -- Step 5: Bound `‖KlSum 0‖` (Case 2.1).
  have hKl0 : ‖KlSum 0‖ ≤ KΦ * KW * ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
      (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) := by
    unfold KlSum
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f₂ hf₂ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₂ hm₂ => ?_)
    rw [norm_mul, norm_mul]
    have h1 : ‖Φ₂ (f₂ : ℝ)‖ ≤ KΦ := by simpa [iteratedDeriv_zero] using hΦ_bd 0 (by omega) (f₂ : ℝ)
    have h2 : ‖W₂ (m₂ : ℝ)‖ ≤ KW := by simpa [iteratedDeriv_zero] using hW_bd 0 (by omega) (m₂ : ℝ)
    have hf₂_pos : 1 ≤ f₂ := (Finset.mem_Icc.mp hf₂).1
    have hm₂_pos : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
    let u_c : (ZMod R)ˣ := ZMod.unitOfCoprime c₀ hcop_c₀.symm
    have huc_inv : (c₀ : ZMod R)⁻¹ = ((u_c⁻¹ : (ZMod R)ˣ) : ZMod R) := by
      have hc : (c₀ : ZMod R) = (u_c : ZMod R) := (ZMod.coe_unitOfCoprime c₀ hcop_c₀.symm).symm
      rw [hc]
      have hmul : (u_c : ZMod R) * (u_c : ZMod R)⁻¹ = (u_c : ZMod R) * ((u_c⁻¹ : (ZMod R)ˣ) : ZMod R) := by
        rw [ZMod.mul_inv_of_unit _ (Units.isUnit u_c), ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact (Units.isUnit u_c).mul_left_cancel hmul
    have hne : ((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)).ne') hσ_ne
    have h3 : ‖kloostermanSum R (0 : ZMod R) ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹)‖ ≤
        (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) := by
      rw [huc_inv, show (((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) = ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ℤ) : ZMod R) by push_cast; rfl]
      refine (norm_kloostermanSum_zero_left_mul_unit_le R hne u_c).trans_eq ?_
      have hna : (((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ).natAbs = A₀ * f₂ * m₂ := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, hσ_na, mul_one]
      rw [hna]
    have h0eq : ((0 : ℤ) : ZMod R) = (0 : ZMod R) := Int.cast_zero
    rw [h0eq]
    exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hKΦ) h3 (norm_nonneg _) (by positivity)
  -- Step 6: Pointwise bound for `l ≠ 0` by `KΦ * KW * r2BigRHS`, then swap `∑' l`!
  obtain ⟨hBig_sum, htsum_Big⟩ := r2BigRHS_summable_and_tsum (T₀ := T₀) (F₂ := F₂) (M₂ := M₂)
    (R := R) (c₀ := c₀) (A₀ := A₀) (σ := σ) hT₀ hF₂ hM₂
  have hKl_nz (l : ℤ) :
      (if l = 0 then (0 : ℝ) else (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) * ‖KlSum l‖) ≤
        KΦ * KW * r2BigRHS T₀ F₂ M₂ R c₀ A₀ σ l := by
    by_cases hl : l = 0
    · rw [ite_eq_left hl]
      refine mul_nonneg (by positivity) ?_
      unfold r2BigRHS
      refine add_nonneg (by unfold r2B22; simp [hl]) (Finset.sum_nonneg fun h₁ _ => Finset.sum_nonneg fun h₂ _ => ?_)
      split_ifs
      · refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun ν _ => ?_
        split_ifs
        · refine mul_nonneg (by positivity) (add_nonneg (add_nonneg ?_ ?_) ?_)
          · unfold r2B23; simp [hl]
          · unfold r2B24; simp [hl]
          · exact Finset.sum_nonneg fun ν₁ _ => by unfold r2B25; simp [hl]
        · exact le_rfl
      · exact le_rfl
    · rw [ite_eq_right hl]
      have hev := range2_m2_f2_poisson_eval (Φ₂ := Φ₂) (W₂ := W₂) (A₀ := A₀) (l := l)
        hF₂ hM₂ hKΦ hKW hc₀ hA₀ hcop_c₀ hl hσ hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd
      have hstep : (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) * ‖KlSum l‖ ≤
          KΦ * KW * r2BigRHS T₀ F₂ M₂ R c₀ A₀ σ l := by
        unfold r2BigRHS
        rw [mul_add]
        have hscale := mul_le_mul_of_nonneg_left hev (by positivity : 0 ≤ (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)))
        refine hscale.trans ?_
        rw [mul_add]
        refine add_le_add ?_ ?_
        · unfold r2B22; rw [ite_eq_right hl, ← mul_assoc, mul_comm (KΦ * KW), mul_assoc, Finset.mul_sum, Finset.mul_sum]
          exact le_of_eq (Finset.sum_congr rfl fun f₂ _ => by split_ifs <;> ring)
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun h₁ hh₁ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun h₂ hh₂ => ?_
          dsimp only
          by_cases hdvd : h₁ * h₂ ∣ R
          · rw [dite_eq_left hdvd, ite_eq_left hdvd, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun w _ => ?_
            have hR'_pos : 0 < R / (h₁ * h₂) :=
              Nat.div_pos (Nat.le_of_dvd hR_pos hdvd)
                (Nat.mul_pos (Nat.pos_of_mem_divisors hh₁) (by have := (Finset.mem_Icc.mp hh₂).1; omega))
            have hset_eq : (R / (h₁ * h₂)).divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊) =
                (Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊).filter (fun ν => ν ∣ (R / (h₁ * h₂))) := by
              ext ν; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
              constructor
              · rintro ⟨⟨hd, _⟩, hle⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hR'_pos, hle⟩, hd⟩
              · rintro ⟨⟨_, hle⟩, hd⟩; exact ⟨⟨hd, hR'_pos.ne'⟩, hle⟩
            by_cases hw : w.Coprime (R / (h₁ * h₂)) ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l
            · rw [dite_eq_left hw, hset_eq, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_le_sum fun ν _ => ?_
              by_cases hνd : ν ∣ R / (h₁ * h₂)
              · rw [ite_eq_left hνd, ite_eq_left hνd]
                have hhl_and : l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l := ⟨hl, hw.2⟩
                unfold r2B23 r2B24 r2B25
                simp only [ite_eq_left hhl_and]
                rw [← Finset.mul_sum]
                exact le_of_eq (by ring)
              · rw [ite_eq_right hνd, ite_eq_right hνd, mul_zero, mul_zero]
            · rw [dite_eq_right hw, mul_zero]
              refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ν _ => ?_)
              by_cases hνd : ν ∣ R / (h₁ * h₂)
              · rw [ite_eq_left hνd]
                refine mul_nonneg (by positivity) (add_nonneg (add_nonneg
                  (r2B23_nonneg hT₀ hM₂ l) (r2B24_nonneg hT₀ l))
                  (Finset.sum_nonneg fun ν₁ _ => r2B25_nonneg hT₀ hF₂ hM₂ l))
              · rw [ite_eq_right hνd]
          · rw [dite_eq_right hdvd, ite_eq_right hdvd, mul_zero, mul_zero]
      exact hstep
  have hnz_sum_le :
      (∑' l : ℤ, if l = 0 then (0 : ℝ) else (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) * ‖KlSum l‖) ≤
        KΦ * KW * (∑' l : ℤ, r2BigRHS T₀ F₂ M₂ R c₀ A₀ σ l) := by
    have hs_lhs : Summable (fun l : ℤ => if l = 0 then (0 : ℝ) else
        (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) * ‖KlSum l‖) :=
      Summable.of_nonneg_of_le (fun l => by split_ifs <;> positivity) hKl_nz (hBig_sum.mul_left _)
    exact (hs_lhs.tsum_le_tsum hKl_nz (hBig_sum.mul_left _)).trans_eq tsum_mul_left
  have hfinal :
      ‖∑' l : ℤ, ((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) * KlSum l‖ ≤
        C_pair * K_Ψ * K_A * KΦ * KW * M * (T₀ / (R : ℝ)) * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) *
          ((∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊, (Nat.gcd R (A₀ * f₂ * m₂) : ℝ)) +
            (∑' l : ℤ, r2BigRHS T₀ F₂ M₂ R c₀ A₀ σ l)) := by
    calc ‖∑' l : ℤ, ((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) * KlSum l‖
        ≤ Pref * ‖KlSum 0‖ +
            Pref * ∑' l : ℤ, if l = 0 then (0 : ℝ) else
              (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) * ‖KlSum l‖ := hsplit_norm
      _ ≤ Pref * (KΦ * KW * ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            (Nat.gcd R (A₀ * f₂ * m₂) : ℝ)) +
            Pref * (KΦ * KW * (∑' l : ℤ, r2BigRHS T₀ F₂ M₂ R c₀ A₀ σ l)) := by gcongr
      _ = _ := by unfold Pref; ring
  refine hfinal.trans_eq ?_
  rw [htsum_Big]
  unfold r2B22 r2B23 r2B24 r2B25
  ring

end Bfi47Spec.Watt
end
