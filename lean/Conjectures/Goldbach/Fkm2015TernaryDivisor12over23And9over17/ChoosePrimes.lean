import Mathlib.NumberTheory.LSeries.WeakPNT
import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

/-!
# Dyadic prime sets and divisor bounds for the amplifier

The theta form of the prime number theorem gives a lower bound with the
original real endpoints. The uniform divisor estimate uses the bound of
DeshouillersIwaniec1982IncompleteKloostermanCompletion.
-/

open Finset Filter

namespace Dwork.FKM

private lemma theta_window : ∀ᶠ L : ℝ in atTop,
    (1/2 : ℝ) * L ≤ Chebyshev.theta (2*L) - Chebyshev.theta L := by
  have ht := Chebyshev.tendsto_theta_div_atTop
  have ht' := ht.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 6/5)),
      ht'.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1)),
      eventually_gt_atTop (0:ℝ)] with L hu hl hp
  change Chebyshev.theta L / L < 6 / 5 at hu
  change 7 / 8 < Chebyshev.theta (2*L) / (2*L) at hl
  have hu' := (div_lt_iff₀ hp).mp hu
  have hl' := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp hl
  linarith

theorem prime_card_half : ∀ᶠ L : ℝ in atTop,
    (1/2 : ℝ) * L / (1 + Real.log L) ≤
      (((Icc ⌈L⌉₊ ⌊2*L⌋₊).filter Nat.Prime).card : ℝ) := by
  filter_upwards [theta_window, eventually_ge_atTop (1:ℝ)] with L hw hL
  have hpos : 0 < L := by linarith
  have hd : 0 < 1 + Real.log L := by linarith [Real.log_nonneg hL]
  have hsub : Nat.primesLE ⌊L⌋₊ ⊆ Nat.primesLE ⌊2*L⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith : L ≤ 2*L))
  let S := Nat.primesLE ⌊2*L⌋₊ \ Nat.primesLE ⌊L⌋₊
  have hS : S ⊆ (Icc ⌈L⌉₊ ⌊2*L⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨hc,hp'⟩ := Nat.mem_primesLE.mp ha
    have hlo : L ≤ (p:ℝ) := le_of_not_ge fun hh =>
      hb (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hpos.le).mpr hh, hp'⟩)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo,hc⟩,hp'⟩
  rw [div_le_iff₀ hd]
  refine hw.trans ?_
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
    ← sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ _ ∈ S, (1 + Real.log L) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpc, hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      have hpp : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      have hpL := (Nat.le_floor_iff (by positivity : 0 ≤ 2*L)).mp hpc
      refine (Real.log_le_log hpp hpL).trans ?_
      rw [Real.log_mul (by norm_num) hpos.ne']
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hS)) hd.le

theorem prime_card_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
    c * L / (1 + Real.log L) ≤ (((Icc ⌈L⌉₊ ⌊2*L⌋₊).filter Nat.Prime).card : ℝ) :=
  ⟨1/2, by norm_num, prime_card_half⟩

theorem divisors_eventually : ∀ᶠ X : ℝ in atTop, ∀ n : ℕ,
    (n : ℝ) ≤ X ^ 9 → (n.divisors.card : ℝ) ≤ X ^ (1 / 10000 : ℝ) := by
  obtain ⟨D, hD, hdiv⟩ :=
    InverseCompletion.farey_divisors_card_le_rpow (1 / 100000) (by norm_num)
  have hlim := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100000)
  filter_upwards [hlim.eventually (eventually_ge_atTop D),
    eventually_gt_atTop (0:ℝ)] with X hX hpos
  intro n hn
  by_cases hn0 : n = 0
  · rw [hn0, Nat.divisors_zero, card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg hpos.le _
  refine (hdiv n (Nat.pos_of_ne_zero hn0)).trans ?_
  calc
    _ ≤ X ^ (1 / 100000 : ℝ) * (X ^ 9) ^ (1 / 100000 : ℝ) := by
      exact mul_le_mul hX (Real.rpow_le_rpow (by positivity) hn (by norm_num))
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul hpos.le, ← Real.rpow_add hpos]
      norm_num

theorem divisors_eventually_nat : ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
    n ≤ X ^ 9 → (n.divisors.card : ℝ) ≤ (X : ℝ) ^ (1 / 10000 : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually divisors_eventually] with X hX
  exact fun n hn => hX n (by exact_mod_cast hn)

private lemma prime_card_upper {L : ℝ} (hL : 1 ≤ L) :
    (((Icc ⌈L⌉₊ ⌊2*L⌋₊).filter Nat.Prime).card : ℝ) ≤ 3 * L := by
  have hh : ((Icc ⌈L⌉₊ ⌊2*L⌋₊).filter Nat.Prime).card ≤ ⌊2*L⌋₊ + 1 := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    exact Nat.sub_le _ _
  apply le_trans (Nat.cast_le.mpr hh)
  push_cast
  linarith [Nat.floor_le (by linarith : 0 ≤ 2 * L)]

private lemma prime_mem_interval {L : ℝ} (hL : 1 ≤ L) {n : ℕ}
    (hn : n ∈ Icc ⌈L⌉₊ ⌊2*L⌋₊) : L ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2 * L :=
  ⟨Nat.ceil_le.mp (mem_Icc.mp hn).1,
    (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hn).2⟩

theorem choose_dyadic_L : ∀ᶠ L : ℝ in atTop, ∃ S : Finset ℕ,
    (∀ l ∈ S, l.Prime ∧ L ≤ (l:ℝ) ∧ (l:ℝ) ≤ 2*L) ∧ (S.card:ℝ) ≤ 3*L ∧
    (1/2:ℝ) * L / (1 + Real.log L) ≤ (S.card:ℝ) := by
  filter_upwards [prime_card_half, eventually_ge_atTop (1:ℝ)] with L hlo hL
  refine ⟨(Icc ⌈L⌉₊ ⌊2*L⌋₊).filter Nat.Prime, ?_, prime_card_upper hL, hlo⟩
  intro l hl
  obtain ⟨hm,hp⟩ := mem_filter.mp hl
  exact ⟨hp, prime_mem_interval hL hm⟩

theorem choose_dyadic_C : ∀ᶠ C : ℝ in atTop, ∃ S : Finset {n : ℕ // n.Prime},
    (∀ c ∈ S, C ≤ (c.val:ℝ) ∧ (c.val:ℝ) ≤ 2*C) ∧ (S.card:ℝ) ≤ 3*C ∧
    (1/2:ℝ) * C / (1 + Real.log C) ≤ (S.card:ℝ) ∧
    ∀ p : ℕ, 1 ≤ p → 1 ≤ ⌊2*p*C⌋₊ ∧
      ∀ c ∈ S, p*c.val ≤ ⌊2*p*C⌋₊ ∧ ⌊2*p*C⌋₊ ≤ 2*p*c.val := by
  filter_upwards [prime_card_half, eventually_ge_atTop (1:ℝ)] with C hlo hC
  let S := (Icc ⌈C⌉₊ ⌊2*C⌋₊).subtype Nat.Prime
  have hmem : ∀ c ∈ S, C ≤ (c.val:ℝ) ∧ (c.val:ℝ) ≤ 2*C := fun _ hc =>
    prime_mem_interval hC (mem_subtype.mp hc)
  refine ⟨S, hmem, ?_, ?_, ?_⟩
  · rw [show S.card = _ from card_subtype _ _]
    exact prime_card_upper hC
  · rw [show S.card = _ from card_subtype _ _]
    exact hlo
  intro p hp
  constructor
  · rw [Nat.one_le_floor_iff]
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
    exact one_le_mul_of_one_le_of_one_le (by linarith) hC
  intro c hc
  obtain ⟨h1,h2⟩ := hmem c hc
  constructor
  · apply Nat.le_floor
    push_cast
    rw [mul_right_comm (2:ℝ), mul_comm (2*C)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

end Dwork.FKM
