import Mathlib
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.TotientSums

/-!
# Fractional-Part, Unimodal Riemann Sum, and Elementary Power/Log Helpers

Auxiliary identities and analytic bounds supporting the refined main term
for Hooley (1975):
- exact fractional-part identity for triangular sums;
- total variation and Riemann-sum-vs-integral bounds for unimodal functions;
- the fractional-part integral constant `fracIntConst` and its tail bound;
- elementary power and logarithmic sum bounds.
-/

namespace Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptoticAux
noncomputable section

open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
open Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux

/-! ### Section 1: Exact Fractional-Part Sum Identity -/

theorem two_mul_sum_sub_eq_frac (Y : ℝ) (q : ℕ) (hq : 1 ≤ q) (hY : 0 ≤ Y) :
    2 * (∑ m ∈ Finset.Icc 1 ⌊Y / (q : ℝ)⌋₊, (Y - (q : ℝ) * (m : ℝ))) =
      Y ^ 2 / (q : ℝ) - Y + (q : ℝ) * Int.fract (Y / (q : ℝ)) * (1 - Int.fract (Y / (q : ℝ))) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hYq : 0 ≤ Y / (q : ℝ) := div_nonneg hY hq0.le
  set k : ℕ := ⌊Y / (q : ℝ)⌋₊
  set r : ℝ := Int.fract (Y / (q : ℝ))
  have hfl : ⌊Y / (q : ℝ)⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le hYq, by exact_mod_cast Nat.lt_floor_add_one (Y / (q : ℝ))⟩
  have hk_eq : (k : ℝ) = Y / (q : ℝ) - r := by
    have hr : r = Y / (q : ℝ) - (⌊Y / (q : ℝ)⌋ : ℝ) := rfl
    rw [hfl] at hr
    push_cast at hr
    linarith
  have hsum : ∑ m ∈ Finset.Icc 1 k, (Y - (q : ℝ) * (m : ℝ)) =
      (k : ℝ) * Y - (q : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) / 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← Finset.mul_sum, sum_Icc_nat_real]
  rw [hsum, hk_eq]
  field_simp [hq0.ne']
  ring

/-! ### Section 2: Unimodal Total Variation Bound -/

private lemma sum_Ico_succ_sub {u v : ℕ} (huv : u ≤ v) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico u v, (g (k + 1) - g k) = g v - g u := by
  induction v with
  | zero =>
    have hu : u = 0 := Nat.eq_zero_of_le_zero huv
    subst hu
    simp
  | succ v ih =>
    by_cases huv' : u ≤ v
    · rw [Finset.sum_Ico_succ_top huv', ih huv']
      ring
    · have heq : u = v + 1 := by omega
      subst heq
      simp

theorem unimodal_tv_le (a b c : ℕ) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hbd : ∀ k ∈ Finset.Icc a b, 0 ≤ f k ∧ f k ≤ B)
    (hinc : ∀ k ∈ Finset.Ico a b, k < c → f k ≤ f (k + 1))
    (hdec : ∀ k ∈ Finset.Ico a b, c ≤ k → f (k + 1) ≤ f k) :
    ∑ k ∈ Finset.Ico a b, |f k - f (k + 1)| ≤ 2 * B := by
  by_cases hab : a ≤ b
  · set m : ℕ := min (max a c) b
    have ham : a ≤ m := le_min (le_max_left a c) hab
    have hmb : m ≤ b := min_le_right _ _
    rw [← Finset.sum_Ico_consecutive (f := fun k => |f k - f (k + 1)|) ham hmb]
    have h1 : ∑ k ∈ Finset.Ico a m, |f k - f (k + 1)| = f m - f a := by
      have hcongr : ∑ k ∈ Finset.Ico a m, |f k - f (k + 1)| =
          ∑ k ∈ Finset.Ico a m, (f (k + 1) - f k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hak, hkm⟩ := Finset.mem_Ico.mp hk
        have hkb : k ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨hak, lt_of_lt_of_le hkm hmb⟩
        have hkc : k < c := by
          have hkmax : k < max a c := lt_of_lt_of_le hkm (min_le_left _ _)
          omega
        have hle := hinc k hkb hkc
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [hcongr, sum_Ico_succ_sub ham]
    have h2 : ∑ k ∈ Finset.Ico m b, |f k - f (k + 1)| = f m - f b := by
      have hcongr : ∑ k ∈ Finset.Ico m b, |f k - f (k + 1)| =
          -(∑ k ∈ Finset.Ico m b, (f (k + 1) - f k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hmk, hkb'⟩ := Finset.mem_Ico.mp hk
        have hkb : k ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_trans ham hmk, hkb'⟩
        have hck : c ≤ k := by
          have hmaxk : max a c ≤ k := by omega
          exact le_trans (le_max_right a c) hmaxk
        have hle := hdec k hkb hck
        rw [abs_of_nonneg (by linarith)]
        ring
      rw [hcongr, sum_Ico_succ_sub hmb]
      ring
    have hfa := hbd a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hfm := hbd m (Finset.mem_Icc.mpr ⟨ham, hmb⟩)
    have hfb := hbd b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    linarith
  · have hemp : Finset.Ico a b = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    linarith

/-! ### Section 3: Unimodal Riemann Sum vs Integral -/

private lemma integral_Ico_split {p q : ℕ} (hpq : p ≤ q) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc (p : ℝ) (q : ℝ))) :
    ∫ x in (p : ℝ)..(q : ℝ), f x =
      ∑ d ∈ Finset.Ico p q, ∫ x in (d : ℝ)..((d + 1 : ℕ) : ℝ), f x := by
  induction q with
  | zero =>
    have hp : p = 0 := Nat.eq_zero_of_le_zero hpq
    subst hp
    simp
  | succ q ih =>
    by_cases hpq' : p ≤ q
    · have hcont1 : ContinuousOn f (Set.Icc (p : ℝ) (q : ℝ)) :=
        hf.mono (Set.Icc_subset_Icc_right (by exact_mod_cast Nat.le_succ q))
      have hcont2 : ContinuousOn f (Set.Icc (q : ℝ) ((q + 1 : ℕ) : ℝ)) :=
        hf.mono (Set.Icc_subset_Icc_left (by exact_mod_cast hpq'))
      have hint1 : IntervalIntegrable f volume (p : ℝ) (q : ℝ) := by
        apply ContinuousOn.intervalIntegrable
        rwa [Set.uIcc_of_le (by exact_mod_cast hpq' : (p : ℝ) ≤ (q : ℝ))]
      have hint2 : IntervalIntegrable f volume (q : ℝ) ((q + 1 : ℕ) : ℝ) := by
        apply ContinuousOn.intervalIntegrable
        rwa [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ q : (q : ℝ) ≤ ((q + 1 : ℕ) : ℝ))]
      rw [Finset.sum_Ico_succ_top hpq', ← ih hpq' hcont1,
        intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    · have heq : p = q + 1 := by omega
      subst heq
      simp

theorem monotone_riemann_sum_diff {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (f : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf_cont : ContinuousOn f (Set.Icc u v))
    (hbd : ∀ x ∈ Set.Icc u v, 0 ≤ f x ∧ f x ≤ B)
    (hinc : MonotoneOn f (Set.Icc u v)) :
    |(∑ d ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f (d : ℝ)) - ∫ x in u..v, f x| ≤ 2 * B := by
  set p : ℕ := ⌊u⌋₊
  set q : ℕ := ⌊v⌋₊
  have hp_le_u : (p : ℝ) ≤ u := Nat.floor_le hu
  have hu_lt_p1 : u < (p : ℝ) + 1 := Nat.lt_floor_add_one u
  have hq_le_v : (q : ℝ) ≤ v := Nat.floor_le (le_trans hu huv)
  have hv_lt_q1 : v < (q : ℝ) + 1 := Nat.lt_floor_add_one v
  have hpq : p ≤ q := Nat.floor_mono huv
  have hint_sub : ∀ {x y : ℝ}, u ≤ x → x ≤ y → y ≤ v → IntervalIntegrable f volume x y := by
    intro x y hux hxy hyv
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    exact hf_cont.mono (Set.Icc_subset_Icc hux hyv)
  have hint_bounds : ∀ {x y : ℝ}, u ≤ x → x ≤ y → y ≤ v →
      0 ≤ ∫ t in x..y, f t ∧ ∫ t in x..y, f t ≤ B * (y - x) := by
    intro x y hux hxy hyv
    constructor
    · refine intervalIntegral.integral_nonneg hxy fun t ht => ?_
      exact (hbd t ⟨le_trans hux ht.1, le_trans ht.2 hyv⟩).1
    · have hle := intervalIntegral.integral_mono_on hxy (hint_sub hux hxy hyv)
        intervalIntegrable_const fun t ht => (hbd t ⟨le_trans hux ht.1, le_trans ht.2 hyv⟩).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
      exact hle
  by_cases heq : p = q
  · rw [heq, Finset.Ioc_self, Finset.sum_empty, zero_sub, abs_neg]
    have hb := hint_bounds le_rfl huv le_rfl
    have hvu : v - u ≤ 1 := by
      have hpq_r : (p : ℝ) = (q : ℝ) := by exact_mod_cast heq
      linarith
    rw [abs_of_nonneg hb.1]
    nlinarith
  · have hp1_le_q : p + 1 ≤ q := by omega
    have hu_le_p1 : u ≤ ((p + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hp1_le_q_r : ((p + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp1_le_q
    have hsplit : ∫ x in u..v, f x =
        (∫ x in u..((p + 1 : ℕ) : ℝ), f x) +
        (∫ x in ((p + 1 : ℕ) : ℝ)..(q : ℝ), f x) +
        (∫ x in (q : ℝ)..v, f x) := by
      have h12 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl hu_le_p1 (le_trans hp1_le_q_r hq_le_v))
        (hint_sub hu_le_p1 hp1_le_q_r hq_le_v)
      have h123 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl (le_trans hu_le_p1 hp1_le_q_r) hq_le_v)
        (hint_sub (le_trans hu_le_p1 hp1_le_q_r) hq_le_v le_rfl)
      linarith
    have hmid_eq : ∫ x in ((p + 1 : ℕ) : ℝ)..(q : ℝ), f x =
        ∑ d ∈ Finset.Ico (p + 1) q, ∫ x in (d : ℝ)..((d + 1 : ℕ) : ℝ), f x :=
      integral_Ico_split hp1_le_q f
        (hf_cont.mono (Set.Icc_subset_Icc hu_le_p1 hq_le_v))
    have hstep_lo : ∀ d ∈ Finset.Ico (p + 1) q,
        f (d : ℝ) ≤ ∫ x in (d : ℝ)..((d + 1 : ℕ) : ℝ), f x := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_Ico.mp hd
      have hud : u ≤ (d : ℝ) := le_trans hu_le_p1 (by exact_mod_cast hd1)
      have hd_le_d1 : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
      have hd1_le_v : ((d + 1 : ℕ) : ℝ) ≤ v := le_trans (by exact_mod_cast hd2) hq_le_v
      have hle := intervalIntegral.integral_mono_on hd_le_d1 intervalIntegrable_const
        (hint_sub hud hd_le_d1 hd1_le_v) fun t ht =>
          hinc ⟨hud, le_trans hd_le_d1 hd1_le_v⟩ ⟨le_trans hud ht.1, le_trans ht.2 hd1_le_v⟩ ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hdiff : ((d + 1 : ℕ) : ℝ) - (d : ℝ) = 1 := by push_cast; ring
      rw [hdiff, one_mul] at hle
      exact hle
    have hstep_hi : ∀ d ∈ Finset.Ico (p + 1) q,
        ∫ x in (d : ℝ)..((d + 1 : ℕ) : ℝ), f x ≤ f ((d + 1 : ℕ) : ℝ) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_Ico.mp hd
      have hud : u ≤ (d : ℝ) := le_trans hu_le_p1 (by exact_mod_cast hd1)
      have hd_le_d1 : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
      have hd1_le_v : ((d + 1 : ℕ) : ℝ) ≤ v := le_trans (by exact_mod_cast hd2) hq_le_v
      have hle := intervalIntegral.integral_mono_on hd_le_d1 (hint_sub hud hd_le_d1 hd1_le_v)
        intervalIntegrable_const fun t ht =>
          hinc ⟨le_trans hud ht.1, le_trans ht.2 hd1_le_v⟩ ⟨le_trans hud hd_le_d1, hd1_le_v⟩ ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hdiff : ((d + 1 : ℕ) : ℝ) - (d : ℝ) = 1 := by push_cast; ring
      rw [hdiff, one_mul] at hle
      exact hle
    have hIoc_split_hi : Finset.Ioc p q = insert q (Finset.Ico (p + 1) q) := by
      ext d; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hq_not_mem : q ∉ Finset.Ico (p + 1) q := by simp
    have hsum_hi : ∑ d ∈ Finset.Ioc p q, f (d : ℝ) =
        f (q : ℝ) + ∑ d ∈ Finset.Ico (p + 1) q, f (d : ℝ) := by
      rw [hIoc_split_hi, Finset.sum_insert hq_not_mem]
    have hshift : ∑ d ∈ Finset.Ico (p + 1) q, f ((d + 1 : ℕ) : ℝ) =
        ∑ k ∈ Finset.Ioc (p + 1) q, f (k : ℝ) := by
      refine Finset.sum_nbij' (fun d => d + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hd ⊢; omega
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hk ⊢; omega
      · intro d _; omega
      · intro k hk; simp only [Finset.mem_Ioc] at hk; omega
      · intro _ _; rfl
    have hIoc_split_lo : Finset.Ioc p q = insert (p + 1) (Finset.Ioc (p + 1) q) := by
      ext d; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hp1_not_mem : p + 1 ∉ Finset.Ioc (p + 1) q := by simp
    have hsum_lo : ∑ d ∈ Finset.Ioc p q, f (d : ℝ) =
        f ((p + 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Ioc (p + 1) q, f (k : ℝ) := by
      rw [hIoc_split_lo, Finset.sum_insert hp1_not_mem]
    have hleft := hint_bounds le_rfl hu_le_p1 (le_trans hp1_le_q_r hq_le_v)
    have hright := hint_bounds (le_trans hu_le_p1 hp1_le_q_r) hq_le_v le_rfl
    have hleft_len : ((p + 1 : ℕ) : ℝ) - u ≤ 1 := by push_cast; linarith
    have hright_len : v - (q : ℝ) ≤ 1 := by linarith
    have hfq := hbd (q : ℝ) ⟨le_trans hu_le_p1 hp1_le_q_r, hq_le_v⟩
    have hfp1 := hbd ((p + 1 : ℕ) : ℝ) ⟨hu_le_p1, le_trans hp1_le_q_r hq_le_v⟩
    have hmid_lo : ∑ d ∈ Finset.Ico (p + 1) q, f (d : ℝ) ≤
        ∫ x in ((p + 1 : ℕ) : ℝ)..(q : ℝ), f x := by
      rw [hmid_eq]
      exact Finset.sum_le_sum hstep_lo
    have hmid_hi : ∫ x in ((p + 1 : ℕ) : ℝ)..(q : ℝ), f x ≤
        ∑ k ∈ Finset.Ioc (p + 1) q, f (k : ℝ) := by
      rw [hmid_eq, ← hshift]
      exact Finset.sum_le_sum hstep_hi
    rw [abs_le]
    constructor <;> nlinarith

theorem antitone_riemann_sum_diff {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (f : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf_cont : ContinuousOn f (Set.Icc u v))
    (hbd : ∀ x ∈ Set.Icc u v, 0 ≤ f x ∧ f x ≤ B)
    (hdec : AntitoneOn f (Set.Icc u v)) :
    |(∑ d ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f (d : ℝ)) - ∫ x in u..v, f x| ≤ 3 * B := by
  let g : ℝ → ℝ := fun x => B - f x
  have hg_cont : ContinuousOn g (Set.Icc u v) := continuousOn_const.sub hf_cont
  have hg_bd : ∀ x ∈ Set.Icc u v, 0 ≤ g x ∧ g x ≤ B := fun x hx => by
    have h := hbd x hx
    exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hg_inc : MonotoneOn g (Set.Icc u v) := fun x hx y hy hxy => by
    have := hdec hx hy hxy
    dsimp [g]; linarith
  have hmon := monotone_riemann_sum_diff hu huv g B hB hg_cont hg_bd hg_inc
  have hpq : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv
  have hsum_g : ∑ d ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, g (d : ℝ) =
      (((⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) * B) - ∑ d ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f (d : ℝ) := by
    dsimp [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
      Nat.cast_sub hpq]
  have hint_f : IntervalIntegrable f volume u v := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le huv]
  have hint_g : ∫ x in u..v, g x = (v - u) * B - ∫ x in u..v, f x := by
    dsimp [g]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_f,
      intervalIntegral.integral_const, smul_eq_mul]
  have hp_le_u : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have hu_lt_p1 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hq_le_v : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le (le_trans hu huv)
  have hv_lt_q1 : v < (⌊v⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one v
  have hdiff_le : |((⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) - (v - u)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [hsum_g, hint_g] at hmon
  have hident : (∑ d ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f (d : ℝ)) - ∫ x in u..v, f x =
      -((((⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) * B - ∑ d ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f (d : ℝ)) -
          ((v - u) * B - ∫ x in u..v, f x)) +
        (((⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) - (v - u)) * B := by ring
  rw [hident]
  calc |-((((⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) * B - ∑ d ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f (d : ℝ)) -
            ((v - u) * B - ∫ x in u..v, f x)) +
          (((⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) - (v - u)) * B|
      ≤ |-((((⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) * B - ∑ d ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f (d : ℝ)) -
            ((v - u) * B - ∫ x in u..v, f x))| +
          |(((⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) - (v - u)) * B| := abs_add_le _ _
    _ = |(((⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) * B - ∑ d ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f (d : ℝ)) -
            ((v - u) * B - ∫ x in u..v, f x)| +
          |((⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) - (v - u)| * B := by
        rw [abs_neg, abs_mul, abs_of_nonneg hB]
    _ ≤ 2 * B + 1 * B := by
        have h1 : |((⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) - (v - u)| * B ≤ 1 * B :=
          mul_le_mul_of_nonneg_right hdiff_le hB
        linarith
    _ = 3 * B := by ring

theorem unimodal_riemann_sum_diff {a b c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b)
    (f : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf_cont : ContinuousOn f (Set.Icc a b))
    (hbd : ∀ x ∈ Set.Icc a b, 0 ≤ f x ∧ f x ≤ B)
    (hinc : MonotoneOn f (Set.Icc a c))
    (hdec : AntitoneOn f (Set.Icc c b)) :
    |(∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (d : ℝ)) - ∫ x in a..b, f x| ≤ 6 * B := by
  have hc : 0 ≤ c := le_trans ha hac
  have h1 := monotone_riemann_sum_diff ha hac f B hB
    (hf_cont.mono (Set.Icc_subset_Icc_right hcb))
    (fun x hx => hbd x ⟨hx.1, le_trans hx.2 hcb⟩) hinc
  have h2 := antitone_riemann_sum_diff hc hcb f B hB
    (hf_cont.mono (Set.Icc_subset_Icc_left hac))
    (fun x hx => hbd x ⟨le_trans hac hx.1, hx.2⟩) hdec
  have hfa : ⌊a⌋₊ ≤ ⌊c⌋₊ := Nat.floor_mono hac
  have hfc : ⌊c⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hcb
  have hsum_split : ∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (d : ℝ) =
      (∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊c⌋₊, f (d : ℝ)) +
      (∑ d ∈ Finset.Ioc ⌊c⌋₊ ⌊b⌋₊, f (d : ℝ)) := by
    have hdisj : Disjoint (Finset.Ioc ⌊a⌋₊ ⌊c⌋₊) (Finset.Ioc ⌊c⌋₊ ⌊b⌋₊) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have := (Finset.mem_Ioc.mp hd1).2
      have := (Finset.mem_Ioc.mp hd2).1
      omega
    have hunion : Finset.Ioc ⌊a⌋₊ ⌊c⌋₊ ∪ Finset.Ioc ⌊c⌋₊ ⌊b⌋₊ = Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
      ext d; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    rw [← hunion, Finset.sum_union hdisj]
  have hint1 : IntervalIntegrable f volume a c := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hac]
    exact hf_cont.mono (Set.Icc_subset_Icc_right hcb)
  have hint2 : IntervalIntegrable f volume c b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hcb]
    exact hf_cont.mono (Set.Icc_subset_Icc_left hac)
  have hint_split : ∫ x in a..b, f x = (∫ x in a..c, f x) + (∫ x in c..b, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  rw [hsum_split, hint_split]
  have hre : ((∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊c⌋₊, f (d : ℝ)) + (∑ d ∈ Finset.Ioc ⌊c⌋₊ ⌊b⌋₊, f (d : ℝ))) -
      ((∫ x in a..c, f x) + (∫ x in c..b, f x)) =
      ((∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊c⌋₊, f (d : ℝ)) - ∫ x in a..c, f x) +
      ((∑ d ∈ Finset.Ioc ⌊c⌋₊ ⌊b⌋₊, f (d : ℝ)) - ∫ x in c..b, f x) := by ring
  rw [hre]
  calc |((∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊c⌋₊, f (d : ℝ)) - ∫ x in a..c, f x) +
          ((∑ d ∈ Finset.Ioc ⌊c⌋₊ ⌊b⌋₊, f (d : ℝ)) - ∫ x in c..b, f x)|
      ≤ |(∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊c⌋₊, f (d : ℝ)) - ∫ x in a..c, f x| +
          |(∑ d ∈ Finset.Ioc ⌊c⌋₊ ⌊b⌋₊, f (d : ℝ)) - ∫ x in c..b, f x| := abs_add_le _ _
    _ ≤ 2 * B + 3 * B := by linarith
    _ ≤ 6 * B := by linarith

/-! ### Section 4: Fractional Integral Constant and Tail Bounds -/

def fracIntTerm (m : ℕ) : ℝ :=
  (2 * (m : ℝ) + 1) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) - 2

def fracIntConst : ℝ :=
  ∑' m : ℕ, if 1 ≤ m then fracIntTerm m else 0

theorem integral_frac_v (m : ℕ) (hm : 1 ≤ m) :
    (∫ v in (m : ℝ)..((m + 1 : ℕ) : ℝ),
      (v - (m : ℝ)) * ((m : ℝ) + 1 - v) / v ^ 2) = fracIntTerm m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  let G : ℝ → ℝ := fun v =>
    -v + (2 * (m : ℝ) + 1) * Real.log v + (m : ℝ) * ((m : ℝ) + 1) * v⁻¹
  have hderiv : ∀ v ∈ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt G ((v - (m : ℝ)) * ((m : ℝ) + 1 - v) / v ^ 2) v := by
    intro v hv
    rw [Set.uIcc_of_le hle] at hv
    have hv0 : v ≠ 0 := (lt_of_lt_of_le hm0 hv.1).ne'
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) v := (hasDerivAt_id v).neg
    have h2 : HasDerivAt (fun t : ℝ => (2 * (m : ℝ) + 1) * Real.log t)
        ((2 * (m : ℝ) + 1) * v⁻¹) v :=
      (Real.hasDerivAt_log hv0).const_mul (2 * (m : ℝ) + 1)
    have h3 : HasDerivAt (fun t : ℝ => (m : ℝ) * ((m : ℝ) + 1) * t⁻¹)
        ((m : ℝ) * ((m : ℝ) + 1) * (-(v ^ 2)⁻¹)) v :=
      (hasDerivAt_inv hv0).const_mul ((m : ℝ) * ((m : ℝ) + 1))
    convert (h1.add h2).add h3 using 1
    field_simp [hv0]
    ring
  have hint : IntervalIntegrable
      (fun v : ℝ => (v - (m : ℝ)) * ((m : ℝ) + 1 - v) / v ^ 2) volume
      (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    refine ContinuousOn.div ?_ (continuousOn_id.pow 2) fun v hv => ?_
    · exact (continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)
    · exact pow_ne_zero 2 (lt_of_lt_of_le hm0 hv.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G, fracIntTerm]
  rw [Real.log_div hm1.ne' hm0.ne']
  have hm_succ : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hm_succ]
  field_simp [hm0.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]
  ring

theorem integral_frac_piece (m : ℕ) (hm : 1 ≤ m) (X q : ℕ) (hX : 1 ≤ X) (hq : 1 ≤ q) :
    (∫ x in ((X : ℝ) / (((m + 1 : ℕ) : ℝ) * (q : ℝ)))..((X : ℝ) / ((m : ℝ) * (q : ℝ))),
      ((X : ℝ) / ((q : ℝ) * x) - (m : ℝ)) * ((m : ℝ) + 1 - (X : ℝ) / ((q : ℝ) * x))) =
      ((X : ℝ) / (q : ℝ)) * fracIntTerm m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set C : ℝ := (X : ℝ) / (q : ℝ)
  have hC0 : 0 < C := div_pos hX0 hq0
  set a : ℝ := (X : ℝ) / (((m + 1 : ℕ) : ℝ) * (q : ℝ))
  set b : ℝ := (X : ℝ) / ((m : ℝ) * (q : ℝ))
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by
    apply div_le_div_of_nonneg_left hX0.le (by positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hq0.le
  let F : ℝ → ℝ := fun x =>
    -((m : ℝ) * ((m : ℝ) + 1)) * x + (2 * (m : ℝ) + 1) * C * Real.log x + C ^ 2 * x⁻¹
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F
        (((X : ℝ) / ((q : ℝ) * x) - (m : ℝ)) * ((m : ℝ) + 1 - (X : ℝ) / ((q : ℝ) * x))) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le ha0 hx.1).ne'
    have h1 : HasDerivAt (fun t : ℝ => -((m : ℝ) * ((m : ℝ) + 1)) * t)
        (-((m : ℝ) * ((m : ℝ) + 1))) x := by
      simpa using (hasDerivAt_id x).const_mul (-((m : ℝ) * ((m : ℝ) + 1)))
    have h2 : HasDerivAt (fun t : ℝ => (2 * (m : ℝ) + 1) * C * Real.log t)
        ((2 * (m : ℝ) + 1) * C * x⁻¹) x :=
      (Real.hasDerivAt_log hx0).const_mul ((2 * (m : ℝ) + 1) * C)
    have h3 : HasDerivAt (fun t : ℝ => C ^ 2 * t⁻¹) (C ^ 2 * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx0).const_mul (C ^ 2)
    convert (h1.add h2).add h3 using 1
    dsimp only [C]
    field_simp [hx0, hq0.ne']
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ =>
        ((X : ℝ) / ((q : ℝ) * x) - (m : ℝ)) * ((m : ℝ) + 1 - (X : ℝ) / ((q : ℝ) * x)))
      volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    have hdiv : ContinuousOn (fun x : ℝ => (X : ℝ) / ((q : ℝ) * x)) (Set.Icc a b) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun x hx =>
        mul_ne_zero hq0.ne' (lt_of_lt_of_le ha0 hx.1).ne'
    exact (hdiv.sub continuousOn_const).mul (continuousOn_const.sub hdiv)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F, fracIntTerm]
  have hlog : Real.log b - Real.log a = Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    rw [← Real.log_div (lt_of_lt_of_le ha0 hab).ne' ha0.ne']
    congr 1
    dsimp only [a, b]
    field_simp [hX0.ne', hq0.ne', hm0.ne', hm1.ne']
  have hm_succ : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hre : (-((m : ℝ) * ((m : ℝ) + 1)) * b + (2 * (m : ℝ) + 1) * C * Real.log b + C ^ 2 * b⁻¹) -
      (-((m : ℝ) * ((m : ℝ) + 1)) * a + (2 * (m : ℝ) + 1) * C * Real.log a + C ^ 2 * a⁻¹) =
      (2 * (m : ℝ) + 1) * C * (Real.log b - Real.log a) -
        ((m : ℝ) * ((m : ℝ) + 1)) * (b - a) + C ^ 2 * (b⁻¹ - a⁻¹) := by ring
  rw [hre, hlog]
  dsimp only [a, b, C]
  rw [hm_succ]
  field_simp [hX0.ne', hq0.ne', hm0.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]
  ring

theorem fracIntTerm_bounds (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ fracIntTerm m ∧ fracIntTerm m ≤ 1 / (4 * (m : ℝ) ^ 2) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  rw [← integral_frac_v m hm]
  have hint : IntervalIntegrable
      (fun v : ℝ => (v - (m : ℝ)) * ((m : ℝ) + 1 - v) / v ^ 2) volume
      (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    refine ContinuousOn.div ?_ (continuousOn_id.pow 2) fun v hv => ?_
    · exact (continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)
    · exact pow_ne_zero 2 (lt_of_lt_of_le hm0 hv.1).ne'
  constructor
  · refine intervalIntegral.integral_nonneg hle fun v hv => ?_
    have h1 : 0 ≤ v - (m : ℝ) := by linarith [hv.1]
    have h2 : 0 ≤ (m : ℝ) + 1 - v := by
      have hv2 : v ≤ (m : ℝ) + 1 := by exact_mod_cast hv.2
      linarith
    exact div_nonneg (mul_nonneg h1 h2) (sq_nonneg v)
  · have hmono := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
      (fun v hv => by
        have hv0 : 0 < v := lt_of_lt_of_le hm0 hv.1
        have hnum : (v - (m : ℝ)) * ((m : ℝ) + 1 - v) ≤ 1 / 4 := by
          nlinarith [sq_nonneg (v - (m : ℝ) - 1 / 2)]
        have hden : (m : ℝ) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hm0.le hv.1 2
        calc (v - (m : ℝ)) * ((m : ℝ) + 1 - v) / v ^ 2
            ≤ (1 / 4 : ℝ) / v ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg v)
          _ ≤ (1 / 4 : ℝ) / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hm0) hden
          _ = 1 / (4 * (m : ℝ) ^ 2) := by ring)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hdiff : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rwa [hdiff, one_mul] at hmono

theorem summable_fracIntTerm :
    Summable (fun m : ℕ => if 1 ≤ m then fracIntTerm m else 0) := by
  have hsum_inv : Summable (fun m : ℕ => (1 / 4 : ℝ) * (1 / ((m : ℝ) ^ 2))) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (1 / 4)
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hsum_inv
  · split_ifs with hm
    · exact (fracIntTerm_bounds m hm).1
    · exact le_rfl
  · split_ifs with hm
    · calc fracIntTerm m ≤ 1 / (4 * (m : ℝ) ^ 2) := (fracIntTerm_bounds m hm).2
        _ = (1 / 4 : ℝ) * (1 / ((m : ℝ) ^ 2)) := by ring
    · positivity

theorem sum_fracIntTerm_tail_le (M : ℕ) (hM : 1 ≤ M) :
    |fracIntConst - ∑ m ∈ Finset.Icc 1 M, fracIntTerm m| ≤ 1 / (2 * (M : ℝ)) := by
  let g : ℕ → ℝ := fun m => if 1 ≤ m then fracIntTerm m else 0
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m => by
    dsimp [g]
    split_ifs with hm
    · exact (fracIntTerm_bounds m hm).1
    · exact le_rfl
  have hsum_eq : ∑ m ∈ Finset.Icc 1 M, fracIntTerm m = ∑ m ∈ Finset.range (M + 1), g m := by
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    simp [g, hm1]
  have htsum_split : (∑ m ∈ Finset.range (M + 1), g m) + (∑' k : ℕ, g (k + (M + 1))) =
      fracIntConst :=
    summable_fracIntTerm.sum_add_tsum_nat_add (M + 1)
  have hdiff : fracIntConst - ∑ m ∈ Finset.Icc 1 M, fracIntTerm m =
      ∑' k : ℕ, g (k + (M + 1)) := by
    rw [hsum_eq]
    linarith
  rw [hdiff, abs_of_nonneg (tsum_nonneg fun k => hg_nonneg (k + (M + 1)))]
  have hshift_sum : Summable (fun k : ℕ => g (k + (M + 1))) :=
    (summable_nat_add_iff (M + 1)).mpr summable_fracIntTerm
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, g (k + (M + 1))) atTop
      (𝓝 (∑' k : ℕ, g (k + (M + 1)))) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k => hg_nonneg (k + (M + 1))) _).mp hshift_sum.hasSum
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.range N, g (k + (M + 1)) ≤ 1 / (4 * (M : ℝ)) := by
    intro N
    calc ∑ k ∈ Finset.range N, g (k + (M + 1))
        ≤ ∑ k ∈ Finset.range N,
            (1 / 4 : ℝ) * ((1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + M : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk1 : 1 ≤ k + (M + 1) := by omega
          have hkm : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M)
          have hkm1 : ((k + (M + 1) : ℕ) : ℝ) = ((k + M : ℕ) : ℝ) + 1 := by push_cast; ring
          have hkm2 : ((k + 1 + M : ℕ) : ℝ) = ((k + M : ℕ) : ℝ) + 1 := by push_cast; ring
          have hg_eq : g (k + (M + 1)) = fracIntTerm (k + (M + 1)) := by simp [g, hk1]
          rw [hg_eq]
          refine (fracIntTerm_bounds (k + (M + 1)) hk1).2.trans ?_
          rw [hkm1, hkm2]
          have hsub : (1 : ℝ) / ((k + M : ℕ) : ℝ) - 1 / (((k + M : ℕ) : ℝ) + 1) =
              1 / (((k + M : ℕ) : ℝ) * (((k + M : ℕ) : ℝ) + 1)) := by
            field_simp [hkm.ne', (by linarith : ((k + M : ℕ) : ℝ) + 1 ≠ 0)]
            ring
          rw [hsub]
          have hden : ((k + M : ℕ) : ℝ) * (((k + M : ℕ) : ℝ) + 1) ≤
              (((k + M : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
          have hinv := one_div_le_one_div_of_le (by positivity) hden
          calc 1 / (4 * (((k + M : ℕ) : ℝ) + 1) ^ 2)
              = (1 / 4 : ℝ) * (1 / (((k + M : ℕ) : ℝ) + 1) ^ 2) := by
                rw [one_div_mul_one_div]
            _ ≤ (1 / 4 : ℝ) * (1 / (((k + M : ℕ) : ℝ) * (((k + M : ℕ) : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.range N,
            ((1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + M : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (1 / 4 : ℝ) * ((1 : ℝ) / (M : ℝ) - (1 : ℝ) / ((N + M : ℕ) : ℝ)) := by
          congr 1
          simpa using Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + M : ℕ) : ℝ)) N
      _ ≤ (1 / 4 : ℝ) * ((1 : ℝ) / (M : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / ((N + M : ℕ) : ℝ) := by positivity
          linarith
      _ = 1 / (4 * (M : ℝ)) := by ring
  have hle4 : ∑' k : ℕ, g (k + (M + 1)) ≤ 1 / (4 * (M : ℝ)) :=
    le_of_tendsto htend (Eventually.of_forall hbound)
  have h42 : 1 / (4 * (M : ℝ)) ≤ 1 / (2 * (M : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact le_trans hle4 h42

/-! ### Section 5: Elementary Power and Logarithmic Inequalities -/

theorem rpow_four_thirds_log_le (X U : ℕ) (hU : 1 ≤ U) (hUX : U ≤ X) :
    (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log ((X : ℝ) / (U : ℝ))) ≤
      20 * (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_trans hU hUX)
  set t : ℝ := (X : ℝ) / (U : ℝ)
  have ht0 : 0 < t := div_pos hX0 hU0
  set s : ℝ := t ^ ((1 : ℝ) / 12)
  have hs0 : 0 < s := Real.rpow_pos_of_pos ht0 _
  have hlogs : Real.log s = ((1 : ℝ) / 12) * Real.log t := by
    dsimp only [s]
    exact Real.log_rpow ht0 ((1 : ℝ) / 12)
  have hlog_le : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
  have h1log : 1 + Real.log t ≤ 20 * s := by linarith
  have hpow : (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) * s =
      (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    have hs_div : s = (X : ℝ) ^ ((1 : ℝ) / 12) / (U : ℝ) ^ ((1 : ℝ) / 12) := by
      dsimp only [s, t]
      exact Real.div_rpow hX0.le hU0.le ((1 : ℝ) / 12)
    have hU_sub : (U : ℝ) ^ ((4 : ℝ) / 3) / (U : ℝ) ^ ((1 : ℝ) / 12) =
        (U : ℝ) ^ ((5 : ℝ) / 4) := by
      rw [← Real.rpow_sub hU0]
      norm_num
    have hX_add : (X : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 12) =
        (X : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hX0]
      norm_num
    rw [hs_div]
    calc (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) *
            ((X : ℝ) ^ ((1 : ℝ) / 12) / (U : ℝ) ^ ((1 : ℝ) / 12))
        = ((U : ℝ) ^ ((4 : ℝ) / 3) / (U : ℝ) ^ ((1 : ℝ) / 12)) *
            ((X : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 12)) := by ring
      _ = (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [hU_sub, hX_add]
  have hmul := mul_le_mul_of_nonneg_left h1log
    (mul_nonneg (Real.rpow_nonneg hU0.le ((4 : ℝ) / 3)) (Real.rpow_nonneg hX0.le ((2 : ℝ) / 3)))
  calc (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log t)
      ≤ (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) * (20 * s) := hmul
    _ = 20 * ((U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) * s) := by ring
    _ = 20 * (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [hpow]; ring

theorem sum_inv_rpow_two_thirds_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(2 : ℝ) / 3) ≤ 3 * (M : ℝ) ^ ((1 : ℝ) / 3) := by
  induction M with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    set a : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    set b : ℝ := (k : ℝ) ^ ((1 : ℝ) / 3)
    have ha0 : 0 < a := Real.rpow_pos_of_pos hk1_pos _
    have hb0 : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hba : b ≤ a :=
      Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) (by norm_num)
    have ha3 : a ^ 3 = ((k + 1 : ℕ) : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk1_pos.le]
      norm_num
    have hb3 : b ^ 3 = (k : ℝ) := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
      norm_num
    have hdiff3 : (a - b) * (a ^ 2 + a * b + b ^ 2) = 1 := by
      have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      nlinarith [ha3, hb3, hsub]
    have hquad : a ^ 2 + a * b + b ^ 2 ≤ 3 * a ^ 2 := by nlinarith
    have hinv_le : 1 / a ^ 2 ≤ 3 * (a - b) := by
      rw [div_le_iff₀ (sq_pos_of_pos ha0)]
      nlinarith
    have hpow_eq : ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) = 1 / a ^ 2 := by
      have ha2 : a ^ 2 = ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
        dsimp only [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk1_pos.le]
        norm_num
      rw [ha2, one_div, ← Real.rpow_neg hk1_pos.le]
      congr 1
      ring
    rw [hpow_eq]
    linarith

theorem sum_rpow_one_third_le (U : ℕ) :
    ∑ q ∈ Finset.Icc 1 U, (q : ℝ) ^ ((1 : ℝ) / 3) ≤ (U : ℝ) ^ ((4 : ℝ) / 3) := by
  by_cases hU : U = 0
  · subst hU
    simp
  · have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hU
    calc ∑ q ∈ Finset.Icc 1 U, (q : ℝ) ^ ((1 : ℝ) / 3)
        ≤ ∑ _q ∈ Finset.Icc 1 U, (U : ℝ) ^ ((1 : ℝ) / 3) := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact Real.rpow_le_rpow (Nat.cast_nonneg q)
            (by exact_mod_cast (Finset.mem_Icc.mp hq).2) (by norm_num)
      _ = (U : ℝ) * (U : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = (U : ℝ) ^ ((4 : ℝ) / 3) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (U : ℝ)]
          rw [← Real.rpow_add hU0]
          norm_num

theorem sum_log_div_asymp (U : ℕ) (hU : 1 ≤ U) :
    |(∑ m ∈ Finset.Icc 1 U, Real.log ((U : ℝ) / (m : ℝ))) - (U : ℝ)| ≤ 1 + Real.log (U : ℝ) := by
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hlogU : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hU)
  have hrewrite : ∑ m ∈ Finset.Icc 1 U, Real.log ((U : ℝ) / (m : ℝ)) =
      (U : ℝ) * Real.log (U : ℝ) - ∑ m ∈ Finset.Icc 1 U, Real.log (m : ℝ) := by
    have hcongr : ∑ m ∈ Finset.Icc 1 U, Real.log ((U : ℝ) / (m : ℝ)) =
        ∑ m ∈ Finset.Icc 1 U, (Real.log (U : ℝ) - Real.log (m : ℝ)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      exact Real.log_div hU0.ne' hm0.ne'
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
  let F : ℕ → ℝ := fun n => (n : ℝ) * Real.log (n : ℝ) - (n : ℝ)
  have hstep : ∀ n : ℕ, 1 ≤ n →
      Real.log (n : ℝ) ≤ F (n + 1) - F n ∧ F (n + 1) - F n ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_hi : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      refine (Real.log_le_sub_one_of_pos (div_pos hn1 hn0)).trans_eq ?_
      push_cast
      field_simp [hn0.ne']
      ring
    have hlog_lo : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      have hneg := Real.log_le_sub_one_of_pos (div_pos hn0 hn1)
      rw [Real.log_div hn0.ne' hn1.ne'] at hneg
      rw [Real.log_div hn1.ne' hn0.ne']
      have hsimp : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hn1.ne']
        ring
      linarith
    have hdiff_eq : F (n + 1) - F n =
        Real.log ((n + 1 : ℕ) : ℝ) + (n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) - 1 := by
      dsimp only [F]
      rw [Real.log_div hn1.ne' hn0.ne']
      push_cast
      ring
    have hdiff_eq2 : F (n + 1) - F n =
        Real.log (n : ℝ) + ((n + 1 : ℕ) : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) - 1 := by
      dsimp only [F]
      rw [Real.log_div hn1.ne' hn0.ne']
      push_cast
      ring
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hlog_lo hn1.le
      have h1 : ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) = 1 := by field_simp [hn1.ne']
      linarith
    · have hmul := mul_le_mul_of_nonneg_left hlog_hi hn0.le
      have h1 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn0.ne']
      linarith
  have hsum_log : ∀ n : ℕ, 1 ≤ n →
      F n + 1 ≤ ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ) ∧
      ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ) ≤ F n + 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        simp [F]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        obtain ⟨hlo, hhi⟩ := ih hk1
        obtain ⟨hs1, hs2⟩ := hstep k hk1
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
        constructor <;> linarith
  obtain ⟨hlo, hhi⟩ := hsum_log U hU
  dsimp only [F] at hlo hhi
  rw [hrewrite, abs_le]
  constructor <;> linarith

end
end Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptoticAux
