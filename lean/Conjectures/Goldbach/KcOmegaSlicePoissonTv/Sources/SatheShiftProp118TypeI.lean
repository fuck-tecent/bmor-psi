import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftEuler
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp118TIMainA
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp118TypeIAux
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp118TIMainB

-- Source: KcOmegaSatheShift.Prop118TypeIGrh by whyself.
section
namespace KcSatheShift

noncomputable section

open Finset
open scoped BigOperators Classical

theorem grh_psi : ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

def aAP (k c n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n *
    ((if Nat.mod n k = Nat.mod c k then (1:ℝ) else 0) - 1 / (Nat.totient k : ℝ))

lemma sum_range_aAP (k c y : ℕ) :
    ∑ n ∈ Finset.range (y + 1), aAP k c n =
      (Finset.sum ((Finset.range (y + 1)).filter (fun n => Nat.mod n k = Nat.mod c k))
        (fun n => ArithmeticFunction.vonMangoldt n)) -
      (Finset.sum ((Finset.range (y + 1)).filter (fun n => Nat.mod n 1 = Nat.mod 0 1))
        (fun n => ArithmeticFunction.vonMangoldt n)) / (Nat.totient k : ℝ) := by
  have h1 : (Finset.range (y + 1)).filter (fun n => Nat.mod n 1 = Nat.mod 0 1) =
      Finset.range (y + 1) := by
    apply Finset.filter_true_of_mem
    intro n _
    show Nat.mod n 1 = Nat.mod 0 1
    exact (Nat.mod_one n).trans (Nat.mod_one 0).symm
  rw [h1, Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold aAP
  split_ifs <;> ring

lemma abs_sum_range_aAP_le (C : ℝ) (hC : 0 < C)
    (hG : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
          (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (k c : ℕ) (hk : 1 ≤ k) (hc : Nat.Coprime c k) (Y y : ℕ) (hy : y ≤ Y) :
    |∑ n ∈ Finset.range (y + 1), aAP k c n| ≤
      2 * C * Real.sqrt (Y:ℝ) * Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) ^ 2 := by
  have hφ : (1:ℝ) ≤ (Nat.totient k : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hlogpos : 0 ≤ Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) := by
    apply Real.log_nonneg
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  by_cases hy2 : 2 ≤ y
  · rw [sum_range_aAP]
    have h1 := hG k c y (by omega) hc hy2
    have h2 := hG 1 0 y one_pos (Nat.coprime_zero_left 1 |>.mpr rfl) hy2
    simp only [Nat.totient_one, Nat.cast_one, div_one, mul_one] at h2
    set Pk := Finset.sum ((Finset.range (y + 1)).filter (fun n => Nat.mod n k = Nat.mod c k))
        (fun n => ArithmeticFunction.vonMangoldt n)
    set P1 := Finset.sum ((Finset.range (y + 1)).filter (fun n => Nat.mod n 1 = Nat.mod 0 1))
        (fun n => ArithmeticFunction.vonMangoldt n)
    have hyY : (y:ℝ) ≤ Y := by exact_mod_cast hy
    have hy2r : (2:ℝ) ≤ y := by exact_mod_cast hy2
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hsq : Real.sqrt (y:ℝ) ≤ Real.sqrt (Y:ℝ) := Real.sqrt_le_sqrt hyY
    have hl1 : Real.log (2 * (k:ℝ) * (y:ℝ)) ≤ Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hl2 : Real.log (2 * (y:ℝ)) ≤ Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hl1' : 0 ≤ Real.log (2 * (k:ℝ) * (y:ℝ)) := Real.log_nonneg (by nlinarith)
    have hl2' : 0 ≤ Real.log (2 * (y:ℝ)) := Real.log_nonneg (by nlinarith)
    have hb1 : C * Real.sqrt (y:ℝ) * Real.log (2 * (k:ℝ) * (y:ℝ)) ^ 2 ≤
        C * Real.sqrt (Y:ℝ) * Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) ^ 2 := by
      gcongr
    have hb2 : C * Real.sqrt (y:ℝ) * Real.log (2 * (y:ℝ)) ^ 2 ≤
        C * Real.sqrt (Y:ℝ) * Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) ^ 2 := by
      gcongr
    have hφpos : (0:ℝ) < (Nat.totient k : ℝ) := by linarith
    have heq : Pk - P1 / (Nat.totient k : ℝ) =
        (Pk - (y:ℝ) / (Nat.totient k : ℝ)) - (P1 - (y:ℝ)) / (Nat.totient k : ℝ) := by
      field_simp; ring
    rw [heq]
    have h3 : |(P1 - (y:ℝ)) / (Nat.totient k : ℝ)| ≤ |P1 - (y:ℝ)| := by
      rw [abs_div, abs_of_pos hφpos]
      exact div_le_self (abs_nonneg _) hφ
    calc _ ≤ |Pk - (y:ℝ) / (Nat.totient k : ℝ)| + |(P1 - (y:ℝ)) / (Nat.totient k : ℝ)| :=
          abs_sub _ _
      _ ≤ _ := by linarith
  · have h0 : ∑ n ∈ Finset.range (y + 1), aAP k c n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rw [Finset.mem_range] at hn
      have : ArithmeticFunction.vonMangoldt n = 0 := by
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
        intro h
        have := h.two_le
        omega
      unfold aAP; rw [this, zero_mul]
    rw [h0, abs_zero]
    positivity

lemma sum_Ioc_eq_sub_range (f : ℕ → ℝ) {Y1 y : ℕ} (h : Y1 ≤ y) :
    ∑ n ∈ Finset.Ioc Y1 y, f n =
      ∑ n ∈ Finset.range (y + 1), f n - ∑ n ∈ Finset.range (Y1 + 1), f n := by
  have h1 : Finset.range (y + 1) = Finset.range (Y1 + 1) ∪ Finset.Ioc Y1 y := by
    ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have h2 : Disjoint (Finset.range (Y1 + 1)) (Finset.Ioc Y1 y) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ioc] at h2; omega
  rw [h1, Finset.sum_union h2]; ring

lemma abel_antitone (a g : ℕ → ℝ) (Y1 Y2 : ℕ) (M : ℝ) (h12 : Y1 < Y2)
    (hA : ∀ y, Y1 ≤ y → y ≤ Y2 → |∑ n ∈ Finset.Ioc Y1 y, a n| ≤ M)
    (hg0 : ∀ n, Y1 < n → n ≤ Y2 → 0 ≤ g n)
    (hgm : ∀ n, Y1 < n → n < Y2 → g (n + 1) ≤ g n) :
    |∑ n ∈ Finset.Ioc Y1 Y2, a n * g n| ≤ M * g (Y1 + 1) := by
  have key : ∀ Y, Y1 + 1 ≤ Y → Y ≤ Y2 →
      |∑ n ∈ Finset.Ioc Y1 Y, a n * g n - (∑ n ∈ Finset.Ioc Y1 Y, a n) * g Y| ≤
        M * (g (Y1 + 1) - g Y) := by
    intro Y hY
    induction Y, hY using Nat.le_induction with
    | base =>
      intro _
      have : Finset.Ioc Y1 (Y1 + 1) = {Y1 + 1} := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [this, Finset.sum_singleton, Finset.sum_singleton]; simp
    | succ Y hY ih =>
      intro hY2
      have ih' := ih (by omega)
      rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
      have hA' := hA Y (by omega) (by omega)
      have hgm' := hgm Y (by omega) (by omega)
      have heq : ∑ n ∈ Finset.Ioc Y1 Y, a n * g n + a (Y + 1) * g (Y + 1) -
          (∑ n ∈ Finset.Ioc Y1 Y, a n + a (Y + 1)) * g (Y + 1) =
          (∑ n ∈ Finset.Ioc Y1 Y, a n * g n - (∑ n ∈ Finset.Ioc Y1 Y, a n) * g Y) +
            (∑ n ∈ Finset.Ioc Y1 Y, a n) * (g Y - g (Y + 1)) := by ring
      rw [heq]
      have h2 : |(∑ n ∈ Finset.Ioc Y1 Y, a n) * (g Y - g (Y + 1))| ≤ M * (g Y - g (Y + 1)) := by
        have hd : (0:ℝ) ≤ g Y - g (Y + 1) := by linarith
        rw [abs_mul, abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_right hA' hd
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ M * (g (Y1 + 1) - g Y) + M * (g Y - g (Y + 1)) := add_le_add ih' h2
        _ = _ := by ring
  have hk := key Y2 (by omega) le_rfl
  have hA2 := hA Y2 h12.le le_rfl
  have hg2 := hg0 Y2 h12 le_rfl
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hA2
  have h3 : |(∑ n ∈ Finset.Ioc Y1 Y2, a n) * g Y2| ≤ M * g Y2 := by
    rw [abs_mul, abs_of_nonneg hg2]; exact mul_le_mul_of_nonneg_right hA2 hg2
  calc |∑ n ∈ Finset.Ioc Y1 Y2, a n * g n|
      = |(∑ n ∈ Finset.Ioc Y1 Y2, a n * g n - (∑ n ∈ Finset.Ioc Y1 Y2, a n) * g Y2) +
          (∑ n ∈ Finset.Ioc Y1 Y2, a n) * g Y2| := by ring_nf
    _ ≤ M * (g (Y1 + 1) - g Y2) + M * g Y2 := le_trans (abs_add_le _ _) (add_le_add hk h3)
    _ = M * g (Y1 + 1) := by ring

lemma sum_not_prime_vonMangoldt_le (Y : ℕ) :
    ∑ n ∈ (Finset.Ioc 0 Y).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      2 * Real.sqrt (Y:ℝ) * Real.log ((Y:ℝ) + 2) := by
  rcases Nat.eq_zero_or_pos Y with h | h
  · subst h; rw [Finset.Ioc_self]; simp
  have h1 := Chebyshev.psi_sub_theta_eq_sum_not_prime (Y:ℝ)
  rw [Nat.floor_natCast] at h1
  rw [← h1]
  have h2 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := (Y:ℝ)) (by exact_mod_cast h)
  have h3 : Real.log (Y:ℝ) ≤ Real.log ((Y:ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast h) (by linarith)
  have h4 : 0 ≤ Real.sqrt (Y:ℝ) := Real.sqrt_nonneg _
  calc _ ≤ |Chebyshev.psi (Y:ℝ) - Chebyshev.theta (Y:ℝ)| := le_abs_self _
    _ ≤ 2 * Real.sqrt (Y:ℝ) * Real.log (Y:ℝ) := h2
    _ ≤ _ := by gcongr

lemma abs_indicator_sub_le (k n c : ℕ) (hk : 1 ≤ k) :
    |(if Nat.mod n k = Nat.mod c k then (1:ℝ) else 0) - 1 / (Nat.totient k : ℝ)| ≤ 1 := by
  have hφ : (1:ℝ) ≤ (Nat.totient k : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have h0 : 0 < 1 / (Nat.totient k : ℝ) := by positivity
  have h1 : 1 / (Nat.totient k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hφ
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

theorem grh_primes_ap : ∃ C : ℝ, 0 < C ∧ ∀ (k c Y1 Y2 : ℕ), 1 ≤ k → Nat.Coprime c k → 1 ≤ Y1 →
    ∀ (W : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B) →
    (∀ n, Y1 < n → n < Y2 → W (n + 1) ≤ W n) →
    |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
        (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q| ≤
      C * B * Real.sqrt (Y2:ℝ) * Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) ^ 2 := by
  obtain ⟨C, hC, hG⟩ := grh_psi
  refine ⟨8 * C + 4, by positivity, ?_⟩
  intro k c Y1 Y2 hk hc hY1 W B hB hW hWm
  set ℓ := Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) with hℓ
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := Real.exp_one_lt_three
    have : (0:ℝ) ≤ Y2 := Nat.cast_nonneg _
    nlinarith
  have hsq0 : 0 ≤ Real.sqrt (Y2:ℝ) := Real.sqrt_nonneg _
  by_cases h12 : Y2 ≤ Y1
  · have he : Finset.Ioc Y1 Y2 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [he]; simp only [Finset.filter_empty, Finset.sum_empty, mul_zero, sub_zero, abs_zero]
    positivity
  push_neg at h12
  set g : ℕ → ℝ := fun n => W n / Real.log (n:ℝ) with hg
  have hlogpos : ∀ n, Y1 < n → 0 < Real.log (n:ℝ) := by
    intro n hn
    apply Real.log_pos
    have : (2:ℕ) ≤ n := by omega
    exact_mod_cast (by omega : 1 < n)
  have hlog2 : (1:ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hg0 : ∀ n, Y1 < n → n ≤ Y2 → 0 ≤ g n := fun n h1 h2 =>
    div_nonneg (hW n h1 h2).1 (hlogpos n h1).le
  have hgB : ∀ n, Y1 < n → n ≤ Y2 → g n ≤ 2 * B := by
    intro n h1 h2
    have hl : Real.log 2 ≤ Real.log (n:ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
    rw [hg, div_le_iff₀ (hlogpos n h1)]
    nlinarith [(hW n h1 h2).2, (hW n h1 h2).1]
  have hgm : ∀ n, Y1 < n → n < Y2 → g (n + 1) ≤ g n := by
    intro n h1 h2
    have hl : Real.log (n:ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith)
    have hp := hlogpos n h1
    have hp' := hlogpos (n + 1) (by omega)
    have hw1 := (hW (n + 1) (by omega) (by omega)).1
    have hwm := hWm n h1 h2
    rw [hg]; dsimp only
    rw [div_le_div_iff₀ hp' hp]
    nlinarith
  set Mψ := 2 * C * Real.sqrt (Y2:ℝ) * ℓ ^ 2 with hMψ
  have hA : ∀ y, Y1 ≤ y → y ≤ Y2 → |∑ n ∈ Finset.Ioc Y1 y, aAP k c n| ≤ 2 * Mψ := by
    intro y h1 h2
    rw [sum_Ioc_eq_sub_range _ h1]
    have b1 := abs_sum_range_aAP_le C hC hG k c hk hc Y2 y h2
    have b2 := abs_sum_range_aAP_le C hC hG k c hk hc Y2 Y1 (by omega)
    exact le_trans (abs_sub _ _) (by rw [hMψ]; linarith)
  have hab := abel_antitone (aAP k c) g Y1 Y2 (2 * Mψ) h12 hA hg0 hgm
  have hsplit : (∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
      (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q =
      (∑ n ∈ Finset.Ioc Y1 Y2, aAP k c n * g n) -
        ∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime), aAP k c n * g n := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Ioc] at hn
    by_cases hp : n.Prime
    · have hl := hlogpos n hn.1
      simp only [hp, true_and, not_true_eq_false, if_false, sub_zero]
      unfold aAP
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp, hg]
      dsimp only
      field_simp
      split_ifs <;> ring
    · simp only [hp, false_and, if_false, not_false_eq_true, if_true]
      ring
  rw [hsplit]
  have hpp : |∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime), aAP k c n * g n| ≤
      2 * B * (2 * Real.sqrt (Y2:ℝ) * Real.log ((Y2:ℝ) + 2)) := by
    have hsub : (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime) ⊆
        (Finset.Ioc 0 Y2).filter (fun n => ¬ n.Prime) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    have hΛ := sum_not_prime_vonMangoldt_le Y2
    calc _ ≤ ∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime), |aAP k c n * g n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime),
            2 * B * ArithmeticFunction.vonMangoldt n := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_filter, Finset.mem_Ioc] at hn
          unfold aAP
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
          have hi := abs_indicator_sub_le k n c hk
          have hgn := hgB n hn.1.1 hn.1.2
          have hg0n := hg0 n hn.1.1 hn.1.2
          rw [abs_mul, abs_mul, abs_of_nonneg hΛ0, abs_of_nonneg hg0n]
          calc ArithmeticFunction.vonMangoldt n *
                |(if Nat.mod n k = Nat.mod c k then (1:ℝ) else 0) - 1 / (Nat.totient k : ℝ)| * g n
              ≤ ArithmeticFunction.vonMangoldt n * 1 * (2 * B) := by gcongr
            _ = _ := by ring
      _ = 2 * B * ∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n := by rw [Finset.mul_sum]
      _ ≤ 2 * B * ∑ n ∈ (Finset.Ioc 0 Y2).filter (fun n => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n := by
          gcongr
      _ ≤ _ := by gcongr
  have hgY := hgB (Y1 + 1) (by omega) (by omega)
  have hlY : Real.log ((Y2:ℝ) + 2) ≤ ℓ := by
    rw [hℓ]; apply Real.log_le_log (by positivity); nlinarith
  have hlY0 : 0 ≤ Real.log ((Y2:ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg Y2 : (0:ℝ) ≤ Y2)])
  have hMψ0 : 0 ≤ Mψ := by positivity
  have hℓℓ : ℓ ≤ ℓ ^ 2 := by nlinarith
  calc _ ≤ |∑ n ∈ Finset.Ioc Y1 Y2, aAP k c n * g n| +
        |∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime), aAP k c n * g n| := abs_sub _ _
    _ ≤ 2 * Mψ * (2 * B) + 2 * B * (2 * Real.sqrt (Y2:ℝ) * Real.log ((Y2:ℝ) + 2)) := by
        gcongr
        exact le_trans hab (mul_le_mul_of_nonneg_left hgY (by positivity))
    _ ≤ 2 * Mψ * (2 * B) + 2 * B * (2 * Real.sqrt (Y2:ℝ) * ℓ ^ 2) := by
        gcongr; linarith
    _ = (8 * C + 4) * B * Real.sqrt (Y2:ℝ) * ℓ ^ 2 := by rw [hMψ]; ring

theorem grh_primes_ap_mono : ∃ C : ℝ, 0 < C ∧ ∀ (k c Y1 Y2 : ℕ), 1 ≤ k → Nat.Coprime c k → 1 ≤ Y1 →
    ∀ (W : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B) →
    (∀ n, Y1 < n → n < Y2 → W n ≤ W (n + 1)) →
    |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
        (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q| ≤
      C * B * Real.sqrt (Y2:ℝ) * Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) ^ 2 := by
  obtain ⟨C, hC, hG⟩ := grh_primes_ap
  refine ⟨2 * C, by positivity, ?_⟩
  intro k c Y1 Y2 hk hc hY1 W B hB hW hWm
  have h1 := hG k c Y1 Y2 hk hc hY1 (fun _ => B) B hB
    (fun _ _ _ => ⟨hB, le_rfl⟩) (fun _ _ _ => le_rfl)
  have h2 := hG k c Y1 Y2 hk hc hY1 (fun n => B - W n) B hB
    (fun n hn1 hn2 => ⟨by linarith [(hW n hn1 hn2).2], by linarith [(hW n hn1 hn2).1]⟩)
    (fun n hn1 hn2 => by linarith [hWm n hn1 hn2])
  have heq :
      (∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
        (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q =
      ((∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), B) -
        (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, B) -
      ((∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), (B - W q)) -
        (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, (B - W q)) := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [heq]
  calc _ ≤ |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), B) -
            (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, B| +
          |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), (B - W q)) -
            (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, (B - W q)| :=
        abs_sub _ _
    _ ≤ C * B * Real.sqrt (Y2:ℝ) * Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) ^ 2 +
          C * B * Real.sqrt (Y2:ℝ) * Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) ^ 2 := by
        linarith [h1, h2]
    _ = (2 * C) * B * Real.sqrt (Y2:ℝ) * Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) ^ 2 := by ring

end

end KcSatheShift

end

-- Source: KcOmegaSatheShift.Prop118TypeI by whyself.
section
namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace TypeIFinal

lemma single_k_ap (C_grh : ℝ) (hC_grh : 0 < C_grh)
    (hgrh : ∀ (k c Y1 Y2 : ℕ), 1 ≤ k → Nat.Coprime c k → 1 ≤ Y1 →
      ∀ (W : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B) →
      (∀ n, Y1 < n → n < Y2 → W n ≤ W (n + 1)) →
      |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
          (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q| ≤
        C_grh * B * Real.sqrt (Y2 : ℝ) * Real.log (2 * (k : ℝ) * ((Y2 : ℝ) + 2)) ^ 2)
    (b : ℤ) (m Y1 Y2 k : ℕ) (hk : 1 ≤ k) (hmh : Nat.Coprime m (Int.natAbs b)) (hY1 : 1 ≤ Y1)
    (hmq : ∀ q, Y1 < q → q ≤ Y2 → 0 ≤ (m * q : ℤ) + b ∧ (k : ℝ) < (q : ℝ))
    (W : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hW : ∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B)
    (hWm : ∀ n, Y1 < n → n < Y2 → W n ≤ W (n + 1)) :
    |(∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, if k ∣ vOf b m q then W q else 0) -
        (if Nat.Coprime k (m * Int.natAbs b) then (1 / (Nat.totient k : ℝ)) else 0) *
          ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q| ≤
      C_grh * B * Real.sqrt (Y2 : ℝ) * Real.log (2 * (k : ℝ) * ((Y2 : ℝ) + 2)) ^ 2 := by
  by_cases hcop : Nat.Coprime k (m * Int.natAbs b)
  · rw [ite_eq_left_iff.mpr (fun h => absurd hcop h)]
    have hkm : Nat.Coprime m k := (Nat.coprime_mul_iff_right.mp hcop).1.symm
    have hkh : Nat.Coprime (Int.natAbs b) k := (Nat.coprime_mul_iff_right.mp hcop).2.symm
    set c := residShift b m k
    have hc : Nat.Coprime c k := residShift_coprime b m k hk hkm hkh
    have hsum_eq : (∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, if k ∣ vOf b m q then W q else 0) =
        ∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp, hdv⟩
        exact ⟨⟨h1, h2⟩, hp, (dvd_vOf_iff_mod b m k q hk hkm (hmq q h1 h2).1).mp hdv⟩
      · rintro ⟨⟨h1, h2⟩, hp, hmod⟩
        exact ⟨⟨h1, h2⟩, hp, (dvd_vOf_iff_mod b m k q hk hkm (hmq q h1 h2).1).mpr hmod⟩
    rw [hsum_eq]
    exact hgrh k c Y1 Y2 hk hc hY1 W B hB hW hWm
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcop), zero_mul, sub_zero]
    have hzero : ∀ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, ¬ k ∣ vOf b m q := by
      intro q hq hdv
      rw [Finset.mem_filter, Finset.mem_Ioc] at hq
      obtain ⟨⟨h1, h2⟩, hpq⟩ := hq
      have hne1 : Nat.gcd k (m * Int.natAbs b) ≠ 1 := Nat.coprime_iff_gcd_eq_one.not.mp hcop
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
      have hpk : p ∣ k := dvd_trans hpg (Nat.gcd_dvd_left k (m * Int.natAbs b))
      have hpmh : p ∣ m * Int.natAbs b := dvd_trans hpg (Nat.gcd_dvd_right k (m * Int.natAbs b))
      have hpv : p ∣ vOf b m q := dvd_trans hpk hdv
      have hpvZ : (p : ℤ) ∣ (m * q : ℤ) + b := by
        rw [← vOf_cast_int (hmq q h1 h2).1]
        exact Int.natCast_dvd_natCast.mpr hpv
      rcases hp.dvd_mul.mp hpmh with hpm | hph
      · have hpmqZ : (p : ℤ) ∣ (m * q : ℤ) := by
          have : p ∣ m * q := dvd_trans hpm (dvd_mul_right m q)
          exact_mod_cast this
        have hpbZ : (p : ℤ) ∣ b := by
          have := dvd_sub hpvZ hpmqZ
          simpa using this
        have hph' : p ∣ Int.natAbs b := Int.natCast_dvd.mp hpbZ
        have hp1 : p ∣ 1 := hmh.gcd_eq_one ▸ Nat.dvd_gcd hpm hph'
        exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)
      · have hpbZ : (p : ℤ) ∣ b := Int.natCast_dvd.mpr hph
        have hpmqZ : (p : ℤ) ∣ (m * q : ℤ) := by
          have := dvd_sub hpvZ hpbZ
          simpa using this
        have hpmq : p ∣ m * q := by exact_mod_cast hpmqZ
        rcases hp.dvd_mul.mp hpmq with hpm | hpq_dvd
        · have hp1 : p ∣ 1 := hmh.gcd_eq_one ▸ Nat.dvd_gcd hpm hph
          exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)
        · have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hpq).mp hpq_dvd
          have hple : p ≤ k := Nat.le_of_dvd (by omega) hpk
          have hqle : (q : ℝ) ≤ (k : ℝ) := by rw [← hpeq]; exact_mod_cast hple
          linarith [(hmq q h1 h2).2]
    have hsum0 : (∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, if k ∣ vOf b m q then W q else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      exact ite_eq_right_iff.mpr (fun h => absurd h (hzero q hq))
    rw [hsum0, abs_zero]
    positivity

lemma one_mod_brun_grh (C_grh : ℝ) (hC_grh : 0 < C_grh)
    (hgrh : ∀ (k c Y1 Y2 : ℕ), 1 ≤ k → Nat.Coprime c k → 1 ≤ Y1 →
      ∀ (W : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B) →
      (∀ n, Y1 < n → n < Y2 → W n ≤ W (n + 1)) →
      |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
          (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q| ≤
        C_grh * B * Real.sqrt (Y2 : ℝ) * Real.log (2 * (k : ℝ) * ((Y2 : ℝ) + 2)) ^ 2)
    (b : ℤ) (m Y1 Y2 t R0 : ℕ) (z Fmax L3 : ℝ) (hz : 1 ≤ z) (ht1 : 1 ≤ t)
    (hmh : Nat.Coprime m (Int.natAbs b)) (hY1 : 1 ≤ Y1) (_hL3_nn : 0 ≤ L3)
    (ht_rough : ∀ p ∈ t.primeFactors, z < (p : ℝ))
    (hf_bound : ∀ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1),
      (f : ℝ) ≤ Fmax)
    (hmq : ∀ q, Y1 < q → q ≤ Y2 → 1 ≤ (m * q : ℤ) + b ∧ (t : ℝ) * Fmax < (q : ℝ))
    (hL3 : ∀ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1),
      Real.log (2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)) ≤ L3)
    (W : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hW : ∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B)
    (hWm : ∀ n, Y1 < n → n < Y2 → W n ≤ W (n + 1)) :
    |(∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime,
        if t ∣ vOf b m q then Rr z (vOf b m q) * W q else 0) -
      (if Nat.Coprime t (m * Int.natAbs b) then (1 / (Nat.totient t : ℝ)) else 0) *
        (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ m * Int.natAbs b),
          (1 - 1 / ((p : ℝ) - 1))) *
        (∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q)| ≤
    (2 / (Nat.totient t : ℝ)) *
      (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
        (1 : ℝ) / (Nat.totient f : ℝ)) *
      (∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q) +
    (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
      (C_grh * B * Real.sqrt (Y2 : ℝ) * L3 ^ 2) := by
  set h := Int.natAbs b
  set Q := (Finset.Ioc Y1 Y2).filter Nat.Prime
  set Wsum : ℝ := ∑ q ∈ Q, W q
  set Fle := (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0) with hFle
  set Feq := (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1) with hFeq
  set Fall := (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1) with hFall
  set E_grh : ℝ := C_grh * B * Real.sqrt (Y2 : ℝ) * L3 ^ 2
  have hEgrh0 : 0 ≤ E_grh := by positivity
  have hWsum0 : 0 ≤ Wsum := by
    apply Finset.sum_nonneg; intro q hq
    have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    exact (hW q hq'.1 hq'.2).1
  have hφt_pos : (0 : ℝ) < Nat.totient t := by exact_mod_cast (Nat.totient_pos.mpr (by omega))
  have hf_cop : ∀ f ∈ (Brun.Pz z).divisors, 1 ≤ f ∧ Nat.Coprime t f := by
    intro f hf
    have hfd := Nat.mem_divisors.mp hf
    have hf1 : 1 ≤ f := Nat.one_le_iff_ne_zero.mpr (fun h0 => by rw [h0, zero_dvd_iff] at hfd; exact hfd.2 hfd.1)
    refine ⟨hf1, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpt : p ∣ t := dvd_trans hpg (Nat.gcd_dvd_left t f)
    have hpf : p ∣ f := dvd_trans hpg (Nat.gcd_dvd_right t f)
    have hpz1 : z < (p : ℝ) := ht_rough p (Nat.mem_primeFactors.mpr ⟨hp, hpt, by omega⟩)
    have hpz2 : (p : ℝ) ≤ z := (Brun.prime_dvd_Pz (by linarith) hp).mp (dvd_trans hpf hfd.1)
    linarith
  have hS_ap : ∀ f ∈ Fall,
      |(∑ q ∈ Q, if t * f ∣ vOf b m q then W q else 0) -
        (if Nat.Coprime (t * f) (m * h) then (1 / (Nat.totient (t * f) : ℝ)) else 0) * Wsum| ≤
        E_grh := by
    intro f hf
    have hf_div : f ∈ (Brun.Pz z).divisors := (Finset.mem_filter.mp hf).1
    obtain ⟨hf1, _⟩ := hf_cop f hf_div
    have htf1 : 1 ≤ t * f := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hmq_tf : ∀ q, Y1 < q → q ≤ Y2 → 0 ≤ (m * q : ℤ) + b ∧ ((t * f : ℕ) : ℝ) < (q : ℝ) := by
      intro q h1 h2
      refine ⟨by linarith [(hmq q h1 h2).1], ?_⟩
      push_cast
      have hle : (t : ℝ) * (f : ℝ) ≤ (t : ℝ) * Fmax :=
        mul_le_mul_of_nonneg_left (hf_bound f hf) (Nat.cast_nonneg _)
      linarith [(hmq q h1 h2).2]
    have h1 := single_k_ap C_grh hC_grh hgrh b m Y1 Y2 (t * f) htf1 hmh hY1 hmq_tf W B hB hW hWm
    have hlog_nn : 0 ≤ Real.log (2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ ((t * f : ℕ) : ℝ) := by exact_mod_cast htf1
      have : (0 : ℝ) ≤ (Y2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsq : Real.log (2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)) ^ 2 ≤ L3 ^ 2 :=
      pow_le_pow_left₀ hlog_nn (hL3 f hf) 2
    calc _ ≤ C_grh * B * Real.sqrt (Y2 : ℝ) * Real.log (2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)) ^ 2 := h1
      _ ≤ E_grh := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hbrun_sum :
      |(∑ q ∈ Q, if t ∣ vOf b m q then Rr z (vOf b m q) * W q else 0) -
        ∑ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) *
          (∑ q ∈ Q, if t * f ∣ vOf b m q then W q else 0)| ≤
      ∑ f ∈ Feq, ∑ q ∈ Q, if t * f ∣ vOf b m q then W q else 0 := by
    have hswap1 : (∑ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) *
          (∑ q ∈ Q, if t * f ∣ vOf b m q then W q else 0)) =
        ∑ q ∈ Q, if t ∣ vOf b m q then
          (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f ∣ vOf b m q ∧ f.primeFactors.card ≤ R0),
            (ArithmeticFunction.moebius f : ℝ)) * W q else 0 := by
      have h1 : ∀ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) *
            (∑ q ∈ Q, if t * f ∣ vOf b m q then W q else 0) =
          ∑ q ∈ Q, if t ∣ vOf b m q then
            (if f ∣ vOf b m q then (ArithmeticFunction.moebius f : ℝ) * W q else 0) else 0 := by
        intro f hf
        have hcop_tf := (hf_cop f (Finset.mem_filter.mp hf).1).2
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q _
        by_cases htv : t ∣ vOf b m q <;> by_cases hfv : f ∣ vOf b m q
        · have htfv : t * f ∣ vOf b m q := hcop_tf.mul_dvd_of_dvd_of_dvd htv hfv
          rw [ite_eq_left_iff.mpr (fun h' => absurd htfv h'),
            ite_eq_left_iff.mpr (fun h' => absurd htv h'),
            ite_eq_left_iff.mpr (fun h' => absurd hfv h')]
        · have htfv : ¬ t * f ∣ vOf b m q := fun h' => hfv (dvd_trans (dvd_mul_left f t) h')
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' htfv),
            ite_eq_left_iff.mpr (fun h' => absurd htv h'),
            ite_eq_right_iff.mpr (fun h' => absurd h' hfv), mul_zero]
        · have htfv : ¬ t * f ∣ vOf b m q := fun h' => htv (dvd_trans (dvd_mul_right t f) h')
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' htfv),
            ite_eq_right_iff.mpr (fun h' => absurd h' htv), mul_zero]
        · have htfv : ¬ t * f ∣ vOf b m q := fun h' => htv (dvd_trans (dvd_mul_right t f) h')
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' htfv),
            ite_eq_right_iff.mpr (fun h' => absurd h' htv), mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      by_cases htv : t ∣ vOf b m q
      · simp only [htv, ite_true]
        rw [Finset.sum_mul, hFle, Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro f _
        by_cases h1 : f.primeFactors.card ≤ R0 <;> by_cases h2 : f ∣ vOf b m q <;> simp [h1, h2]
      · simp [htv]
    have hswap2 : (∑ f ∈ Feq, ∑ q ∈ Q, if t * f ∣ vOf b m q then W q else 0) =
        ∑ q ∈ Q, if t ∣ vOf b m q then
          (∑ f ∈ Feq, if f ∣ vOf b m q then (1 : ℝ) else 0) * W q else 0 := by
      have h1 : ∀ f ∈ Feq, (∑ q ∈ Q, if t * f ∣ vOf b m q then W q else 0) =
          ∑ q ∈ Q, if t ∣ vOf b m q then (if f ∣ vOf b m q then W q else 0) else 0 := by
        intro f hf
        have hcop_tf := (hf_cop f (Finset.mem_filter.mp hf).1).2
        apply Finset.sum_congr rfl; intro q _
        by_cases htv : t ∣ vOf b m q <;> by_cases hfv : f ∣ vOf b m q
        · have htfv : t * f ∣ vOf b m q := hcop_tf.mul_dvd_of_dvd_of_dvd htv hfv
          rw [ite_eq_left_iff.mpr (fun h' => absurd htfv h'),
            ite_eq_left_iff.mpr (fun h' => absurd htv h'),
            ite_eq_left_iff.mpr (fun h' => absurd hfv h')]
        · have htfv : ¬ t * f ∣ vOf b m q := fun h' => hfv (dvd_trans (dvd_mul_left f t) h')
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' htfv),
            ite_eq_left_iff.mpr (fun h' => absurd htv h'),
            ite_eq_right_iff.mpr (fun h' => absurd h' hfv)]
        · have htfv : ¬ t * f ∣ vOf b m q := fun h' => htv (dvd_trans (dvd_mul_right t f) h')
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' htfv),
            ite_eq_right_iff.mpr (fun h' => absurd h' htv)]
        · have htfv : ¬ t * f ∣ vOf b m q := fun h' => htv (dvd_trans (dvd_mul_right t f) h')
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' htfv),
            ite_eq_right_iff.mpr (fun h' => absurd h' htv)]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      by_cases htv : t ∣ vOf b m q
      · simp only [htv, ite_true, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro f _; split_ifs <;> ring
      · simp [htv]
    rw [hswap1, hswap2, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q hq => ?_)
    have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    have hWq0 : 0 ≤ W q := (hW q hq'.1 hq'.2).1
    have hv0 : vOf b m q ≠ 0 := by
      have hpos := (hmq q hq'.1 hq'.2).1
      have hcast := vOf_cast_int (b := b) (m := m) (q := q) (by linarith)
      omega
    by_cases htv : t ∣ vOf b m q
    · simp only [htv, ite_true]
      rw [← sub_mul, abs_mul, abs_of_nonneg hWq0, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (Brun.brun_Rz (by linarith) hv0 R0) hWq0
    · simp [htv]
  have hFeq_sub : Feq ⊆ Fall := fun f hf => by
    rw [hFeq, Finset.mem_filter] at hf
    rw [hFall, Finset.mem_filter]; exact ⟨hf.1, le_of_eq hf.2⟩
  have hFle_sub : Fle ⊆ Fall := fun f hf => by
    rw [hFle, Finset.mem_filter] at hf
    rw [hFall, Finset.mem_filter]; exact ⟨hf.1, Nat.le_succ_of_le hf.2⟩
  have hFeq_le : (∑ f ∈ Feq, ∑ q ∈ Q, if t * f ∣ vOf b m q then W q else 0) ≤
      (1 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum +
      (Feq.card : ℝ) * E_grh := by
    have hpt : ∀ f ∈ Feq, (∑ q ∈ Q, if t * f ∣ vOf b m q then W q else 0) ≤
        (1 / (Nat.totient t : ℝ)) * ((1 : ℝ) / (Nat.totient f : ℝ)) * Wsum + E_grh := by
      intro f hf
      have hap := (abs_le.mp (hS_ap f (hFeq_sub hf))).2
      have htf_cop := (hf_cop f (Finset.mem_filter.mp hf).1).2
      have hmain_le : (if Nat.Coprime (t * f) (m * h) then (1 / (Nat.totient (t * f) : ℝ)) else 0) * Wsum ≤
          (1 / (Nat.totient t : ℝ)) * ((1 : ℝ) / (Nat.totient f : ℝ)) * Wsum := by
        split_ifs
        · rw [Nat.totient_mul htf_cop, Nat.cast_mul]; apply le_of_eq; ring
        · rw [zero_mul]; positivity
      linarith
    calc _ ≤ ∑ f ∈ Feq, ((1 / (Nat.totient t : ℝ)) * ((1 : ℝ) / (Nat.totient f : ℝ)) * Wsum + E_grh) :=
          Finset.sum_le_sum hpt
      _ = (∑ f ∈ Feq, (1 / (Nat.totient t : ℝ)) * ((1 : ℝ) / (Nat.totient f : ℝ)) * Wsum) +
          (Feq.card : ℝ) * E_grh := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (1 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum +
          (Feq.card : ℝ) * E_grh := by
          congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum]
  set D_trunc : ℝ := ∑ f ∈ (Brun.Pz z).divisors.filter (fun f => Nat.Coprime f (m * h) ∧ f.primeFactors.card ≤ R0),
      (ArithmeticFunction.moebius f : ℝ) / (Nat.totient f : ℝ)
  have hFle_diff : |(∑ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) *
        (∑ q ∈ Q, if t * f ∣ vOf b m q then W q else 0)) -
      (if Nat.Coprime t (m * h) then (1 / (Nat.totient t : ℝ)) else 0) * D_trunc * Wsum| ≤
      (Fle.card : ℝ) * E_grh := by
    have hD_eq : (if Nat.Coprime t (m * h) then (1 / (Nat.totient t : ℝ)) else 0) * D_trunc * Wsum =
        ∑ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) *
          ((if Nat.Coprime (t * f) (m * h) then (1 / (Nat.totient (t * f) : ℝ)) else 0) * Wsum) := by
      have h1 : D_trunc = ∑ f ∈ Fle,
          if Nat.Coprime f (m * h) then (ArithmeticFunction.moebius f : ℝ) / (Nat.totient f : ℝ) else 0 := by
        dsimp only [D_trunc]
        rw [hFle, Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro f _
        by_cases h1 : f.primeFactors.card ≤ R0 <;> by_cases h2 : Nat.Coprime f (m * h) <;> simp [h1, h2]
      rw [h1]
      generalize Wsum = W0
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro f hf
      have htf_cop := (hf_cop f (Finset.mem_filter.mp hf).1).2
      have hcop_iff : Nat.Coprime (t * f) (m * h) ↔ Nat.Coprime t (m * h) ∧ Nat.Coprime f (m * h) :=
        Nat.coprime_mul_iff_left
      by_cases htM : Nat.Coprime t (m * h) <;> by_cases hfM : Nat.Coprime f (m * h)
      · have htfM : Nat.Coprime (t * f) (m * h) := hcop_iff.mpr ⟨htM, hfM⟩
        rw [ite_eq_left_iff.mpr (fun h' => absurd htM h'),
          ite_eq_left_iff.mpr (fun h' => absurd hfM h'),
          ite_eq_left_iff.mpr (fun h' => absurd htfM h'),
          Nat.totient_mul htf_cop, Nat.cast_mul]
        ring
      · have htfM : ¬ Nat.Coprime (t * f) (m * h) := fun h' => hfM (hcop_iff.mp h').2
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' hfM),
          ite_eq_right_iff.mpr (fun h' => absurd h' htfM)]; ring
      · have htfM : ¬ Nat.Coprime (t * f) (m * h) := fun h' => htM (hcop_iff.mp h').1
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' htM),
          ite_eq_right_iff.mpr (fun h' => absurd h' htfM)]; ring
      · have htfM : ¬ Nat.Coprime (t * f) (m * h) := fun h' => htM (hcop_iff.mp h').1
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' htM),
          ite_eq_right_iff.mpr (fun h' => absurd h' htfM)]; ring
    rw [hD_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc _ ≤ ∑ _f ∈ Fle, E_grh := Finset.sum_le_sum fun f hf => by
            rw [← mul_sub, abs_mul]
            exact le_trans (mul_le_mul (TIM.abs_moebius_le_one f) (hS_ap f (hFle_sub hf))
              (abs_nonneg _) zero_le_one) (by rw [one_mul])
      _ = (Fle.card : ℝ) * E_grh := by rw [Finset.sum_const, nsmul_eq_mul]
  set Vprod := ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ m * h),
      (1 - 1 / ((p : ℝ) - 1))
  have hDens_diff :
      |(if Nat.Coprime t (m * h) then (1 / (Nat.totient t : ℝ)) else 0) * D_trunc * Wsum -
        (if Nat.Coprime t (m * h) then (1 / (Nat.totient t : ℝ)) else 0) * Vprod * Wsum| ≤
      (1 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum := by
    have hbd := Brun.brun_density z R0 (m * h)
    by_cases htM : Nat.Coprime t (m * h)
    · rw [ite_eq_left_iff.mpr (fun h' => absurd htM h')]
      have heq : (1 / (Nat.totient t : ℝ)) * D_trunc * Wsum -
          (1 / (Nat.totient t : ℝ)) * Vprod * Wsum =
          (1 / (Nat.totient t : ℝ)) * (D_trunc - Vprod) * Wsum := by ring
      rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (Nat.totient t : ℝ)),
        abs_of_nonneg hWsum0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (by positivity)) hWsum0
    · simp only [htM, ite_false, zero_mul, sub_zero, abs_zero]
      apply mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) hWsum0
  have hcards : (Fle.card : ℝ) + (Feq.card : ℝ) = (Fall.card : ℝ) := by
    have hdisj : Disjoint Fle Feq := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      have h1 := (Finset.mem_filter.mp hf1).2
      have h2 := (Finset.mem_filter.mp hf2).2
      omega
    have hunion : Fle ∪ Feq = Fall := by
      ext f
      simp only [hFle, hFeq, hFall, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with h' | h'
        · right; exact ⟨h1, h'⟩
        · left; exact ⟨h1, by omega⟩
    have hc : Fle.card + Feq.card = Fall.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hc
  have htri : ∀ a1 a2 a3 a4 : ℝ, |a1 - a4| ≤ |a1 - a2| + |a2 - a3| + |a3 - a4| := fun a1 a2 a3 a4 => by
    calc |a1 - a4| = |(a1 - a2) + ((a2 - a3) + (a3 - a4))| := by ring_nf
      _ ≤ |a1 - a2| + |(a2 - a3) + (a3 - a4)| := abs_add_le _ _
      _ ≤ |a1 - a2| + (|a2 - a3| + |a3 - a4|) := add_le_add le_rfl (abs_add_le _ _)
      _ = |a1 - a2| + |a2 - a3| + |a3 - a4| := by ring
  have hstep := htri
    (∑ q ∈ Q, if t ∣ vOf b m q then Rr z (vOf b m q) * W q else 0)
    (∑ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) * (∑ q ∈ Q, if t * f ∣ vOf b m q then W q else 0))
    ((if Nat.Coprime t (m * h) then (1 / (Nat.totient t : ℝ)) else 0) * D_trunc * Wsum)
    ((if Nat.Coprime t (m * h) then (1 / (Nat.totient t : ℝ)) else 0) * Vprod * Wsum)
  have hcomb : ((1 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum +
      (Feq.card : ℝ) * E_grh) + (Fle.card : ℝ) * E_grh +
      (1 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum =
      (2 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum +
      ((Fle.card : ℝ) + (Feq.card : ℝ)) * E_grh := by ring
  rw [← hcards, ← hcomb]
  linarith [hstep, hbrun_sum, hFeq_le, hFle_diff, hDens_diff]

set_option maxHeartbeats 600000 in
lemma Ssum_decomp (lam η : ℝ) (b : ℤ) (x m : ℕ)
    (hQ : ∀ q ∈ Qset lam η b x m, 1 ≤ vOf b m q) :
    Ssum lam η b x m =
      (∑ d ∈ Finset.Icc 1 (Ucut lam x), nuz x d *
        ∑ q ∈ Qset lam η b x m, if d ∣ vOf b m q then
          Rr (zcut x) (vOf b m q) * Real.log ((vOf b m q : ℕ) : ℝ) else 0) -
      (∑ d ∈ Finset.Icc 1 (Ucut lam x), (nuz x d * Real.log (d : ℝ)) *
        ∑ q ∈ Qset lam η b x m, if d ∣ vOf b m q then Rr (zcut x) (vOf b m q) else 0) -
      (∑ d ∈ Finset.Icc 1 (Ucut lam x), ∑ l ∈ Finset.Icc 1 (Ucut lam x),
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr (zcut x) (d * l)) *
        ∑ q ∈ Qset lam η b x m, if d * l ∣ vOf b m q then Rr (zcut x) (vOf b m q) else 0) := by
  set z := zcut x
  set U := Ucut lam x
  set Q := Qset lam η b x m
  unfold Ssum wV
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro d hd
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q hq
    have hv1 : 1 ≤ vOf b m q := hQ q hq
    by_cases hdv : d ∣ vOf b m q
    · simp only [hdv, ite_true]
      have hlog : Real.log ((vOf b m q / d : ℕ) : ℝ) =
          Real.log ((vOf b m q : ℕ) : ℝ) - Real.log (d : ℝ) := by
        have hq0 : vOf b m q / d ≠ 0 := by
          intro h0
          rcases Nat.div_eq_zero_iff.mp h0 with h | h
          · omega
          · exact absurd (Nat.le_of_dvd (by omega) hdv) (by omega)
        have hmul : ((vOf b m q / d : ℕ) : ℝ) * (d : ℝ) = ((vOf b m q : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hdv
        have hlogm := Real.log_mul (by exact_mod_cast hq0 : ((vOf b m q / d : ℕ) : ℝ) ≠ 0)
          (by exact_mod_cast (show d ≠ 0 by omega) : (d : ℝ) ≠ 0)
        rw [hmul] at hlogm; linarith
      have hR_eq : Rr z (vOf b m q) = Rr z d * Rr z (vOf b m q) := by
        by_cases hr : ∀ p ∈ (vOf b m q).primeFactors, z < (p : ℝ)
        · have hrd : ∀ p ∈ d.primeFactors, z < (p : ℝ) := fun p hp =>
            hr p (Nat.primeFactors_mono hdv (by omega) hp)
          unfold Rr
          rw [ite_eq_left_iff.mpr (fun h => absurd hr h),
            ite_eq_left_iff.mpr (fun h => absurd hrd h), mul_one]
        · unfold Rr
          rw [ite_eq_right_iff.mpr (fun h => absurd h hr), mul_zero]
      rw [hlog, TIM.nuz_eq_Rr_mul_mu x d hd1]
      calc Rr z (vOf b m q) * ((ArithmeticFunction.moebius d : ℝ) *
              (Real.log ((vOf b m q : ℕ) : ℝ) - Real.log (d : ℝ)))
          = (Rr z d * Rr z (vOf b m q)) * ((ArithmeticFunction.moebius d : ℝ) *
              (Real.log ((vOf b m q : ℕ) : ℝ) - Real.log (d : ℝ))) := by rw [← hR_eq]
        _ = Rr z d * (ArithmeticFunction.moebius d : ℝ) *
              (Rr z (vOf b m q) * Real.log ((vOf b m q : ℕ) : ℝ)) -
            Rr z d * (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
              Rr z (vOf b m q) := by ring
    · simp [hdv]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d hd
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l hl
    apply Finset.sum_congr rfl; intro q hq
    have hv1 : 1 ≤ vOf b m q := hQ q hq
    by_cases hdv : d * l ∣ vOf b m q
    · simp only [hdv, ite_true]
      have hR_eq : Rr z (vOf b m q) = Rr z (d * l) * Rr z (vOf b m q) := by
        by_cases hr : ∀ p ∈ (vOf b m q).primeFactors, z < (p : ℝ)
        · have hrdl : ∀ p ∈ (d * l).primeFactors, z < (p : ℝ) := fun p hp =>
            hr p (Nat.primeFactors_mono hdv (by omega) hp)
          unfold Rr
          rw [ite_eq_left_iff.mpr (fun h => absurd hr h),
            ite_eq_left_iff.mpr (fun h => absurd hrdl h), mul_one]
        · unfold Rr
          rw [ite_eq_right_iff.mpr (fun h => absurd h hr), mul_zero]
      calc Rr z (vOf b m q) * ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l)
          = (Rr z (d * l) * Rr z (vOf b m q)) *
              ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l) := by rw [← hR_eq]
        _ = (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
              Rr z (d * l) * Rr z (vOf b m q) := by ring
    · simp [hdv]

lemma main_term_eq_sum_Dm (lam η : ℝ) (b : ℤ) (x m : ℕ) :
    (∑ d ∈ Finset.Icc 1 (Ucut lam x), nuz x d *
        ((if Nat.Coprime d (m * Int.natAbs b) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
          ∑ q ∈ Qset lam η b x m, Real.log ((vOf b m q : ℕ) : ℝ))) -
    (∑ d ∈ Finset.Icc 1 (Ucut lam x), (nuz x d * Real.log (d : ℝ)) *
        ((if Nat.Coprime d (m * Int.natAbs b) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
          ∑ _q ∈ Qset lam η b x m, (1 : ℝ))) -
    (∑ d ∈ Finset.Icc 1 (Ucut lam x), ∑ l ∈ Finset.Icc 1 (Ucut lam x),
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr (zcut x) (d * l)) *
        ((if Nat.Coprime (d * l) (m * Int.natAbs b) then (1 / (Nat.totient (d * l) : ℝ)) else 0) *
          Vz b x m * ∑ _q ∈ Qset lam η b x m, (1 : ℝ))) =
    ∑ q ∈ Qset lam η b x m, Vz b x m * Dm lam b x m (Real.log ((vOf b m q : ℕ) : ℝ)) := by
  set U := Ucut lam x
  set Q := Qset lam η b x m
  set h := Int.natAbs b
  unfold Dm feT
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · have h1 : ∀ d ∈ Finset.Icc 1 U,
        nuz x d * ((if Nat.Coprime d (m * h) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
          ∑ q ∈ Q, Real.log ((vOf b m q : ℕ) : ℝ)) -
        (nuz x d * Real.log (d : ℝ)) *
          ((if Nat.Coprime d (m * h) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
            ∑ _q ∈ Q, (1 : ℝ)) =
        ∑ q ∈ Q, Vz b x m * ((if Nat.Coprime d (m * h) then nuz x d / (Nat.totient d : ℝ) else 0) *
          (Real.log ((vOf b m q : ℕ) : ℝ) - Real.log (d : ℝ))) := by
      intro d _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro q _
      split_ifs <;> ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    ring
  · have h2 : ∀ d ∈ Finset.Icc 1 U, ∀ l ∈ Finset.Icc 1 U,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr (zcut x) (d * l)) *
        ((if Nat.Coprime (d * l) (m * h) then (1 / (Nat.totient (d * l) : ℝ)) else 0) * Vz b x m *
          ∑ _q ∈ Q, (1 : ℝ)) =
        ∑ _q ∈ Q, Vz b x m *
          (if Nat.Coprime (d * l) (m * h) then
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
              Rr (zcut x) (d * l) / (Nat.totient (d * l) : ℝ) else 0) := by
      intro d _ l _
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun l hl => h2 d hd l hl))]
    rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]

end TypeIFinal

open TypeIFinal

set_option maxHeartbeats 800000 in
theorem tiPerM_proof : TIPerM := by
  intro b hb η hη hη2 lam hlam hlam8 A hA
  set h := Int.natAbs b
  obtain ⟨C_grh, hC_grh, hgrh⟩ := grh_primes_ap_mono
  obtain ⟨C_main, hC_main, x_main, hmain⟩ := TIM.tiMain_proof b hb lam hlam hlam8 A hA
  obtain ⟨C1, hC1, x_bt, hbt⟩ := Brun.brun_tail_zcut (A + 5) (by linarith) (lam / 100) (by positivity)
  obtain ⟨Lz, _, hLz⟩ := TIM.ev_rpow_le_exp_rpow 2 1 ((3 : ℝ) / 10) one_pos (by norm_num)
  obtain ⟨x_Lz, hx_Lz⟩ := TIM.ev_log_ge_real (max 4 Lz)
  obtain ⟨x_pow4, hx_pow4⟩ := ev_logpow' 4 (lam / 25) (by positivity)
  obtain ⟨x_grhC, hx_grhC⟩ := TIM.ev_log_ge_real (200 * C_grh)
  set x_eta : ℕ := Nat.ceil (1 / η) + 2
  set xA : ℕ := max (max x_main x_bt) (max x_Lz x_pow4)
  set xB : ℕ := max (max x_grhC x_eta) (max h 16)
  refine ⟨2 * C_main + 80, by positivity, max xA xB, ?_⟩
  intro x hx m hm hcop hmx_lt
  have hxA : xA ≤ x := le_trans (le_max_left _ _) hx
  have hxB : xB ≤ x := le_trans (le_max_right _ _) hx
  have hx_main' : x_main ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxA
  have hx_bt' : x_bt ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxA
  have hx_Lz' : x_Lz ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxA
  have hx_pow4' : x_pow4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxA
  have hx_grhC' : x_grhC ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxB
  have hx_eta' : x_eta ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxB
  have hhx : h ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxB
  have hx16 : 16 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxB
  have hx1 : 1 ≤ x := by omega
  have hxpos : (0 : ℝ) < x := by positivity
  set L : ℝ := Real.log (x : ℝ) with hLdef
  set z : ℝ := zcut x with hzdef
  set U : ℕ := Ucut lam x with hUdef
  set R0 : ℕ := Brun.R0of C1 x with hR0def
  have hLbig := hx_Lz x hx_Lz'
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hLbig
  have hL_Lz : Lz ≤ L := le_trans (le_max_right _ _) hLbig
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have h200C : 200 * C_grh ≤ L := hx_grhC x hx_grhC'
  have hz_ge : L ^ (2 : ℝ) ≤ z := by have := hLz L hL_Lz; rwa [one_mul] at this
  have h4L_le_z : 4 * L ≤ z := by
    have hsq : L ^ (2 : ℝ) = L * L := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [hsq] at hz_ge; nlinarith
  have hz1 : 1 ≤ z := by linarith
  have hmx_le : m ≤ 2 * x := by
    have h1 : (1 : ℝ) ≤ (x : ℝ) ^ lam := Real.one_le_rpow (Nat.one_le_cast.mpr hx1) hlam.le
    have h2 : (m : ℝ) ≤ (m : ℝ) * (x : ℝ) ^ lam := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
    exact_mod_cast (lt_of_le_of_lt h2 hmx_lt).le
  obtain ⟨Y1, Y2, hY1, hY2x, hQ_eq, hQ_prop⟩ := Qset_interval lam η hlam b x m hx1 hhx
  by_cases hY12 : Y2 ≤ Y1
  · have hQ_emp : Qset lam η b x m = ∅ := by
      rw [hQ_eq, Finset.Ioc_eq_empty (by omega), Finset.filter_empty]
    have hS0 : Ssum lam η b x m = 0 := by unfold Ssum; rw [hQ_emp, Finset.sum_empty]
    have hp0 : piLam lam η b x m = 0 := by rw [← card_Qset, hQ_emp, Finset.card_empty]
    rw [hS0, hp0, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    positivity
  push Not at hY12
  have hηx1 : (1 : ℝ) ≤ η * (x : ℝ) := by
    have h1 : 1 / η ≤ (x : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (1 / η) ≤ x by omega))
    rw [div_le_iff₀ hη] at h1; linarith
  have hY2_le : (Y2 : ℝ) ≤ 2 * (x : ℝ) / (m : ℝ) := by
    have hmY2 := (hQ_prop Y2 hY12 le_rfl).2.1
    have hb_neg : -(h : ℝ) ≤ (b : ℝ) := by
      have hbZ : -((h : ℕ) : ℤ) ≤ b := by dsimp only [h]; omega
      have hbR : (-((h : ℕ) : ℤ) : ℝ) ≤ (b : ℝ) := Int.cast_le.mpr hbZ
      simpa only [Int.cast_neg, Int.cast_natCast] using hbR
    have hhxR : (h : ℝ) ≤ (x : ℝ) := by exact_mod_cast hhx
    have h1 : (m : ℝ) * (Y2 : ℝ) ≤ 2 * (x : ℝ) := by push_cast at hmY2; linarith
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsqrtY2 : Real.sqrt (Y2 : ℝ) ≤ 2 * Real.sqrt (x : ℝ) / Real.sqrt (m : ℝ) := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    calc Real.sqrt (Y2 : ℝ) ≤ Real.sqrt (2 * (x : ℝ) / (m : ℝ)) := Real.sqrt_le_sqrt hY2_le
      _ = Real.sqrt (2 * (x : ℝ)) / Real.sqrt (m : ℝ) := Real.sqrt_div (by positivity) _
      _ = Real.sqrt 2 * Real.sqrt (x : ℝ) / Real.sqrt (m : ℝ) := by rw [Real.sqrt_mul (by norm_num)]
      _ ≤ 2 * Real.sqrt (x : ℝ) / Real.sqrt (m : ℝ) := by gcongr
  have hQcard : ((Qset lam η b x m).card : ℝ) ≤ 2 * (x : ℝ) / (m : ℝ) := by
    have h1 : (Qset lam η b x m).card ≤ Y2 := by
      rw [hQ_eq]
      calc ((Finset.Ioc Y1 Y2).filter Nat.Prime).card ≤ (Finset.Ioc Y1 Y2).card := Finset.card_filter_le _ _
        _ = Y2 - Y1 := Nat.card_Ioc Y1 Y2
        _ ≤ Y2 := Nat.sub_le Y2 Y1
    exact le_trans (by exact_mod_cast h1) hY2_le
  have hU_le_rpow : (U : ℝ) ≤ (x : ℝ) ^ (lam / 10) := Nat.floor_le (by positivity)
  have hU_le_x : U ≤ x := by
    have h1 : (x : ℝ) ^ (lam / 10) ≤ (x : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (x : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx1) (by linarith)
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hU2_le_x : U * U ≤ x := by
    have h1 : ((U * U : ℕ) : ℝ) ≤ (x : ℝ) := by
      push_cast
      calc (U : ℝ) * (U : ℝ) ≤ (x : ℝ) ^ (lam / 10) * (x : ℝ) ^ (lam / 10) :=
            mul_le_mul hU_le_rpow hU_le_rpow (by positivity) (by positivity)
        _ = (x : ℝ) ^ (lam / 5) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx1) (by linarith)
        _ = (x : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  obtain ⟨hbt_sum, hbt_card, hbt_f⟩ := hbt x hx_bt'
  have hlog3L : ∀ t : ℕ, (t : ℝ) ≤ (x : ℝ) ^ (lam / 5) →
      ∀ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1),
      Real.log (2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)) ≤ 3 * L := by
    intro t ht f hf
    have hfle : (f : ℝ) ≤ (x : ℝ) ^ (lam / 100) := hbt_f f hf
    have htf : ((t * f : ℕ) : ℝ) ≤ (x : ℝ) ^ (21 * lam / 100) := by
      push_cast
      calc (t : ℝ) * (f : ℝ) ≤ (x : ℝ) ^ (lam / 5) * (x : ℝ) ^ (lam / 100) :=
            mul_le_mul ht hfle (Nat.cast_nonneg _) (by positivity)
        _ = (x : ℝ) ^ (21 * lam / 100) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have htf_le_x : ((t * f : ℕ) : ℝ) ≤ (x : ℝ) := by
      calc ((t * f : ℕ) : ℝ) ≤ (x : ℝ) ^ (21 * lam / 100) := htf
        _ ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx1) (by linarith)
        _ = (x : ℝ) := Real.rpow_one _
    have hY2_2 : (Y2 : ℝ) + 2 ≤ 3 * (x : ℝ) := by
      have : (Y2 : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (by omega : Y2 ≤ 2 * x)
      have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2 ≤ x)
      linarith
    have hprod_le : 2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2) ≤ (x : ℝ) ^ 3 := by
      have h6x : (6 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 6 ≤ x)
      calc 2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)
          ≤ 2 * (x : ℝ) * (3 * (x : ℝ)) := by
            apply mul_le_mul _ hY2_2 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left htf_le_x (by norm_num)
        _ = 6 * (x : ℝ) ^ 2 := by ring
        _ ≤ (x : ℝ) * (x : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h6x (by positivity)
        _ = (x : ℝ) ^ 3 := by ring
    by_cases htf0 : t * f = 0
    · rw [htf0]; simp; positivity
    · have h1 := Real.log_le_log (by positivity) hprod_le
      rw [Real.log_pow] at h1; simpa using h1
  have htf_lt_q : ∀ t : ℕ, (t : ℝ) ≤ (x : ℝ) ^ (lam / 5) →
      ∀ q, Y1 < q → q ≤ Y2 → 1 ≤ (m * q : ℤ) + b ∧ (t : ℝ) * (x : ℝ) ^ (lam / 100) < (q : ℝ) := by
    intro t ht q h1 h2
    have hlo := (hQ_prop q h1 h2).1
    have hge1Z : (1 : ℤ) ≤ (m * q : ℤ) + b := by
      have h1R : (1 : ℝ) ≤ (((m * q : ℤ) + b : ℤ) : ℝ) := by push_cast at hlo ⊢; linarith
      exact_mod_cast h1R
    refine ⟨hge1Z, ?_⟩
    have hmul : (t : ℝ) * (x : ℝ) ^ (lam / 100) ≤ (x : ℝ) ^ (21 * lam / 100) := by
      calc (t : ℝ) * (x : ℝ) ^ (lam / 100) ≤ (x : ℝ) ^ (lam / 5) * (x : ℝ) ^ (lam / 100) :=
            mul_le_mul_of_nonneg_right ht (by positivity)
        _ = (x : ℝ) ^ (21 * lam / 100) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have hle : (x : ℝ) ^ (21 * lam / 100) ≤ (x : ℝ) ^ lam :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx1) (by linarith)
    linarith [(hQ_prop q h1 h2).2.2]
  have hinv_phi : ∀ t : ℕ, 1 ≤ t → t ≤ x → (∀ p ∈ t.primeFactors, z < (p : ℝ)) →
      (1 : ℝ) / (Nat.totient t : ℝ) ≤ 2 / (t : ℝ) := by
    intro t ht1 htx hr
    have hω : (t.primeFactors.card : ℝ) ≤ z / 2 := by
      have h1 := card_primeFactors_le_log t (by omega)
      have h2 : Real.log (t : ℝ) ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast htx)
      linarith
    have h2φ := le_two_mul_totient z (by linarith) t (by omega) hr hω
    have hφpos : (0 : ℝ) < Nat.totient t := by exact_mod_cast (Nat.totient_pos.mpr (by omega))
    rw [div_le_div_iff₀ hφpos (by positivity)]; linarith
  have hH_U : ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) ≤ 2 * L := by
    have h1 := sum_inv_Icc_le U
    have h2 : Real.log (U : ℝ) ≤ L := by
      by_cases hU0 : U = 0
      · rw [hU0]; simp; linarith
      · exact Real.log_le_log (by positivity) (by exact_mod_cast hU_le_x)
    linarith
  set Wlog : ℕ → ℝ := fun q => Real.log ((vOf b m q : ℕ) : ℝ)
  have hWlog_b : ∀ q, Y1 < q → q ≤ Y2 → 0 ≤ Wlog q ∧ Wlog q ≤ L := by
    intro q h1 h2
    have hp := hQ_prop q h1 h2
    have hvR := vOf_cast_real (b := b) (m := m) (q := q) (by linarith)
    have hv1 : (1 : ℝ) ≤ (vOf b m q : ℝ) := by rw [hvR]; linarith
    have hvx : (vOf b m q : ℝ) ≤ (x : ℝ) := by rw [hvR]; exact hp.2.1
    exact ⟨Real.log_nonneg hv1, Real.log_le_log (by linarith) hvx⟩
  have hWlog_m : ∀ q, Y1 < q → q < Y2 → Wlog q ≤ Wlog (q + 1) := by
    intro q h1 h2
    have hp := hQ_prop q h1 (by omega)
    have hp' := hQ_prop (q + 1) (by omega) (by omega)
    have hvR := vOf_cast_real (b := b) (m := m) (q := q) (by linarith [hp.1])
    have hvR' := vOf_cast_real (b := b) (m := m) (q := q + 1) (by linarith [hp'.1])
    have hv1 : (0 : ℝ) < (vOf b m q : ℝ) := by rw [hvR]; linarith [hp.1]
    apply Real.log_le_log hv1
    rw [hvR, hvR']
    have hmle : ((m * q : ℕ) : ℝ) ≤ ((m * (q + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left m (Nat.le_succ q)
    linarith
  have hWlog_sum : (∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, Wlog q) ≤ L * (2 * ((x : ℝ) / (m : ℝ))) := by
    calc _ ≤ ∑ _q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, L := Finset.sum_le_sum fun q hq => by
            have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
            exact (hWlog_b q hq'.1 hq'.2).2
      _ = (((Finset.Ioc Y1 Y2).filter Nat.Prime).card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Qset lam η b x m).card : ℝ) * L := by rw [hQ_eq]
      _ ≤ (2 * (x : ℝ) / (m : ℝ)) * L := mul_le_mul_of_nonneg_right hQcard hL0.le
      _ = L * (2 * ((x : ℝ) / (m : ℝ))) := by ring
  have hW1_sum : (∑ _q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, (1 : ℝ)) ≤ 2 * ((x : ℝ) / (m : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← hQ_eq]
    calc ((Qset lam η b x m).card : ℝ) ≤ 2 * (x : ℝ) / (m : ℝ) := hQcard
      _ = 2 * ((x : ℝ) / (m : ℝ)) := by ring
  set E1 : ℝ := (x : ℝ) ^ (lam / 100) * (C_grh * L * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2)
  set E0 : ℝ := (x : ℝ) ^ (lam / 100) * (C_grh * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2)
  have hE1_eq : E1 = 9 * C_grh * L ^ 3 * (x : ℝ) ^ (lam / 100) * Real.sqrt (Y2 : ℝ) := by ring
  have hE0_eq : E0 = 9 * C_grh * L ^ 2 * (x : ℝ) ^ (lam / 100) * Real.sqrt (Y2 : ℝ) := by ring
  have hU_le_5 : (U : ℝ) ≤ (x : ℝ) ^ (lam / 5) :=
    le_trans hU_le_rpow (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx1) (by linarith))
  have hdl_le_5 : ∀ d l : ℕ, d ≤ U → l ≤ U → ((d * l : ℕ) : ℝ) ≤ (x : ℝ) ^ (lam / 5) := by
    intro d l hd hl
    push_cast
    calc (d : ℝ) * (l : ℝ) ≤ (U : ℝ) * (U : ℝ) :=
          mul_le_mul (by exact_mod_cast hd) (by exact_mod_cast hl) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (x : ℝ) ^ (lam / 10) * (x : ℝ) ^ (lam / 10) :=
          mul_le_mul hU_le_rpow hU_le_rpow (Nat.cast_nonneg _) (by positivity)
      _ = (x : ℝ) ^ (lam / 5) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hErr1a :
      |(∑ d ∈ Finset.Icc 1 U, nuz x d *
          ∑ q ∈ Qset lam η b x m, if d ∣ vOf b m q then Rr z (vOf b m q) * Wlog q else 0) -
       (∑ d ∈ Finset.Icc 1 U, nuz x d *
          ((if Nat.Coprime d (m * h) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
            ∑ q ∈ Qset lam η b x m, Wlog q))| ≤
      16 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * E1 := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |nuz x d * (∑ q ∈ Qset lam η b x m, if d ∣ vOf b m q then Rr z (vOf b m q) * Wlog q else 0) -
          nuz x d * ((if Nat.Coprime d (m * h) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
            ∑ q ∈ Qset lam η b x m, Wlog q)| ≤
        (4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * (2 * ((x : ℝ) / (m : ℝ)))) + E1 := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      by_cases hr : ∀ p ∈ d.primeFactors, z < (p : ℝ)
      · have hnuz_le : |nuz x d| ≤ 1 := by
          rw [TIM.nuz_eq_Rr_mul_mu x d hd1]
          have hRr : Rr z d = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h' => absurd hr h')
          rw [← hzdef, hRr, one_mul]; exact TIM.abs_moebius_le_one d
        have hd5 : (d : ℝ) ≤ (x : ℝ) ^ (lam / 5) := le_trans (by exact_mod_cast hdU) hU_le_5
        have h1 := one_mod_brun_grh C_grh hC_grh hgrh b m Y1 Y2 d R0 z ((x : ℝ) ^ (lam / 100))
          (3 * L) hz1 hd1 hcop hY1 (by positivity) hr hbt_f (htf_lt_q d hd5) (hlog3L d hd5)
          Wlog L hL0.le hWlog_b hWlog_m
        rw [← hQ_eq] at h1
        rw [← mul_sub, abs_mul]
        have h2 : |nuz x d| * |(∑ q ∈ Qset lam η b x m, if d ∣ vOf b m q then Rr z (vOf b m q) * Wlog q else 0) -
            (if Nat.Coprime d (m * h) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
              ∑ q ∈ Qset lam η b x m, Wlog q| ≤
            (2 / (Nat.totient d : ℝ)) *
              (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
                (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ q ∈ Qset lam η b x m, Wlog q) +
              (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
                (C_grh * L * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) := by
          exact le_trans (mul_le_mul hnuz_le h1 (abs_nonneg _) zero_le_one) (by rw [one_mul])
        have h3 : (2 / (Nat.totient d : ℝ)) ≤ 4 / (d : ℝ) := by
          have h' := hinv_phi d hd1 (le_trans hdU hU_le_x) hr
          calc 2 / (Nat.totient d : ℝ) = 2 * (1 / (Nat.totient d : ℝ)) := by ring
            _ ≤ 2 * (2 / (d : ℝ)) := mul_le_mul_of_nonneg_left h' (by norm_num)
            _ = 4 / (d : ℝ) := by ring
        have hsum_nn : 0 ≤ ∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
            (1 : ℝ) / (Nat.totient f : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        have hW_nn : 0 ≤ ∑ q ∈ Qset lam η b x m, Wlog q := by
          rw [hQ_eq]; apply Finset.sum_nonneg; intro q hq
          have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
          exact (hWlog_b q hq'.1 hq'.2).1
        have hW_le : (∑ q ∈ Qset lam η b x m, Wlog q) ≤ L * (2 * ((x : ℝ) / (m : ℝ))) := by
          rw [hQ_eq]; exact hWlog_sum
        have ha : (2 / (Nat.totient d : ℝ)) *
              (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
                (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ q ∈ Qset lam η b x m, Wlog q) ≤
            (4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * (2 * ((x : ℝ) / (m : ℝ)))) := by
          apply mul_le_mul _ hW_le hW_nn (by positivity)
          exact mul_le_mul h3 hbt_sum hsum_nn (by positivity)
        have hb' : (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
              (C_grh * L * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) ≤ E1 :=
          mul_le_mul_of_nonneg_right hbt_card (by positivity)
        linarith
      · have hnuz0 : nuz x d = 0 := by
          rw [TIM.nuz_eq_Rr_mul_mu x d hd1]
          have hRr0 : Rr z d = 0 := by unfold Rr; exact ite_eq_right_iff.mpr (fun h' => absurd h' hr)
          rw [← hzdef, hRr0, zero_mul]
        rw [hnuz0, zero_mul, zero_mul, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, ((4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * (2 * ((x : ℝ) / (m : ℝ)))) + E1) :=
          Finset.sum_le_sum hpt
      _ = (8 * L ^ (-(A + 5)) * L * ((x : ℝ) / (m : ℝ))) * (∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ)) +
          (U : ℝ) * E1 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
            Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro d _; ring
      _ ≤ (8 * L ^ (-(A + 5)) * L * ((x : ℝ) / (m : ℝ))) * (2 * L) + (U : ℝ) * E1 := by
          exact add_le_add (mul_le_mul_of_nonneg_left hH_U (by positivity)) le_rfl
      _ ≤ 16 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * E1 := by
          refine add_le_add ?_ le_rfl
          have hLpow : L ^ (-(A + 5)) * L ^ (2 : ℝ) ≤ L ^ (-A) := by
            rw [← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have hL2 : L * L = L ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          calc (8 * L ^ (-(A + 5)) * L * ((x : ℝ) / (m : ℝ))) * (2 * L)
              = 16 * ((x : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * (L * L)) := by ring
            _ = 16 * ((x : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * L ^ (2 : ℝ)) := by rw [hL2]
            _ ≤ 16 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) := mul_le_mul_of_nonneg_left hLpow (by positivity)
  have hErr1b :
      |(∑ d ∈ Finset.Icc 1 U, (nuz x d * Real.log (d : ℝ)) *
          ∑ q ∈ Qset lam η b x m, if d ∣ vOf b m q then Rr z (vOf b m q) else 0) -
       (∑ d ∈ Finset.Icc 1 U, (nuz x d * Real.log (d : ℝ)) *
          ((if Nat.Coprime d (m * h) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
            ∑ _q ∈ Qset lam η b x m, (1 : ℝ)))| ≤
      16 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * (L * E0) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |(nuz x d * Real.log (d : ℝ)) * (∑ q ∈ Qset lam η b x m, if d ∣ vOf b m q then Rr z (vOf b m q) else 0) -
          (nuz x d * Real.log (d : ℝ)) * ((if Nat.Coprime d (m * h) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
            ∑ _q ∈ Qset lam η b x m, (1 : ℝ))| ≤
        (4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * (2 * ((x : ℝ) / (m : ℝ)))) + L * E0 := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      by_cases hr : ∀ p ∈ d.primeFactors, z < (p : ℝ)
      · have hnuz_le : |nuz x d| ≤ 1 := by
          rw [TIM.nuz_eq_Rr_mul_mu x d hd1]
          have hRr : Rr z d = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h' => absurd hr h')
          rw [← hzdef, hRr, one_mul]; exact TIM.abs_moebius_le_one d
        have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
        have hlogdL : Real.log (d : ℝ) ≤ L :=
          Real.log_le_log (by positivity) (by exact_mod_cast le_trans hdU hU_le_x)
        have hcoef_le : |nuz x d * Real.log (d : ℝ)| ≤ L := by
          rw [abs_mul, abs_of_nonneg hlogd0]
          exact le_trans (mul_le_mul hnuz_le hlogdL hlogd0 zero_le_one) (by rw [one_mul])
        have hd5 : (d : ℝ) ≤ (x : ℝ) ^ (lam / 5) := le_trans (by exact_mod_cast hdU) hU_le_5
        have h1 := one_mod_brun_grh C_grh hC_grh hgrh b m Y1 Y2 d R0 z ((x : ℝ) ^ (lam / 100))
          (3 * L) hz1 hd1 hcop hY1 (by positivity) hr hbt_f (htf_lt_q d hd5) (hlog3L d hd5)
          (fun _ => 1) 1 zero_le_one (fun _ _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ _ => le_rfl)
        simp only [mul_one] at h1
        rw [← hQ_eq] at h1
        rw [← mul_sub, abs_mul]
        have h2 : |nuz x d * Real.log (d : ℝ)| *
            |(∑ q ∈ Qset lam η b x m, if d ∣ vOf b m q then Rr z (vOf b m q) else 0) -
              (if Nat.Coprime d (m * h) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
                ∑ _q ∈ Qset lam η b x m, (1 : ℝ)| ≤
            L * ((2 / (Nat.totient d : ℝ)) *
              (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
                (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ _q ∈ Qset lam η b x m, (1 : ℝ)) +
              (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
                (C_grh * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2)) :=
          mul_le_mul hcoef_le h1 (abs_nonneg _) hL0.le
        have h3 : (2 / (Nat.totient d : ℝ)) ≤ 4 / (d : ℝ) := by
          have h' := hinv_phi d hd1 (le_trans hdU hU_le_x) hr
          calc 2 / (Nat.totient d : ℝ) = 2 * (1 / (Nat.totient d : ℝ)) := by ring
            _ ≤ 2 * (2 / (d : ℝ)) := mul_le_mul_of_nonneg_left h' (by norm_num)
            _ = 4 / (d : ℝ) := by ring
        have hsum_nn : 0 ≤ ∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
            (1 : ℝ) / (Nat.totient f : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        have hW_nn : 0 ≤ ∑ _q ∈ Qset lam η b x m, (1 : ℝ) := Finset.sum_nonneg fun _ _ => zero_le_one
        have hW_le : (∑ _q ∈ Qset lam η b x m, (1 : ℝ)) ≤ 2 * ((x : ℝ) / (m : ℝ)) := by
          rw [hQ_eq]; exact hW1_sum
        have ha : (2 / (Nat.totient d : ℝ)) *
              (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
                (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ _q ∈ Qset lam η b x m, (1 : ℝ)) ≤
            (4 / (d : ℝ)) * L ^ (-(A + 5)) * (2 * ((x : ℝ) / (m : ℝ))) := by
          apply mul_le_mul _ hW_le hW_nn (by positivity)
          exact mul_le_mul h3 hbt_sum hsum_nn (by positivity)
        have hb' : (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
              (C_grh * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) ≤ E0 :=
          mul_le_mul_of_nonneg_right hbt_card (by positivity)
        have hmulL : L * ((4 / (d : ℝ)) * L ^ (-(A + 5)) * (2 * ((x : ℝ) / (m : ℝ))) + E0) =
            (4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * (2 * ((x : ℝ) / (m : ℝ)))) + L * E0 := by ring
        calc _ ≤ L * ((4 / (d : ℝ)) * L ^ (-(A + 5)) * (2 * ((x : ℝ) / (m : ℝ))) + E0) :=
              le_trans h2 (mul_le_mul_of_nonneg_left (add_le_add ha hb') hL0.le)
          _ = _ := hmulL
      · have hnuz0 : nuz x d = 0 := by
          rw [TIM.nuz_eq_Rr_mul_mu x d hd1]
          have hRr0 : Rr z d = 0 := by unfold Rr; exact ite_eq_right_iff.mpr (fun h' => absurd h' hr)
          rw [← hzdef, hRr0, zero_mul]
        rw [hnuz0, zero_mul, zero_mul, zero_mul, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, ((4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * (2 * ((x : ℝ) / (m : ℝ)))) + L * E0) :=
          Finset.sum_le_sum hpt
      _ = (8 * L ^ (-(A + 5)) * L * ((x : ℝ) / (m : ℝ))) * (∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ)) +
          (U : ℝ) * (L * E0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
            Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro d _; ring
      _ ≤ (8 * L ^ (-(A + 5)) * L * ((x : ℝ) / (m : ℝ))) * (2 * L) + (U : ℝ) * (L * E0) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hH_U (by positivity)) le_rfl
      _ ≤ 16 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * (L * E0) := by
          refine add_le_add ?_ le_rfl
          have hLpow : L ^ (-(A + 5)) * L ^ (2 : ℝ) ≤ L ^ (-A) := by
            rw [← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have hL2 : L * L = L ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          calc (8 * L ^ (-(A + 5)) * L * ((x : ℝ) / (m : ℝ))) * (2 * L)
              = 16 * ((x : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * (L * L)) := by ring
            _ = 16 * ((x : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * L ^ (2 : ℝ)) := by rw [hL2]
            _ ≤ 16 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) := mul_le_mul_of_nonneg_left hLpow (by positivity)
  have hErr2 :
      |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
          ∑ q ∈ Qset lam η b x m, if d * l ∣ vOf b m q then Rr z (vOf b m q) else 0) -
       (∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
          ((if Nat.Coprime (d * l) (m * h) then (1 / (Nat.totient (d * l) : ℝ)) else 0) * Vz b x m *
            ∑ _q ∈ Qset lam η b x m, (1 : ℝ)))| ≤
      32 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) + ((U : ℝ) ^ 2) * (L * E0) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt_d : ∀ d ∈ Finset.Icc 1 U,
        |(∑ l ∈ Finset.Icc 1 U,
            ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
            ∑ q ∈ Qset lam η b x m, if d * l ∣ vOf b m q then Rr z (vOf b m q) else 0) -
         (∑ l ∈ Finset.Icc 1 U,
            ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
            ((if Nat.Coprime (d * l) (m * h) then (1 / (Nat.totient (d * l) : ℝ)) else 0) * Vz b x m *
              ∑ _q ∈ Qset lam η b x m, (1 : ℝ)))| ≤
        (16 / (d : ℝ)) * L ^ (-(A + 5)) * (L ^ 2 * ((x : ℝ) / (m : ℝ))) + (U : ℝ) * (L * E0) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hpt_l : ∀ l ∈ Finset.Icc 1 U,
          |((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
            (∑ q ∈ Qset lam η b x m, if d * l ∣ vOf b m q then Rr z (vOf b m q) else 0) -
           ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
            ((if Nat.Coprime (d * l) (m * h) then (1 / (Nat.totient (d * l) : ℝ)) else 0) * Vz b x m *
              ∑ _q ∈ Qset lam η b x m, (1 : ℝ))| ≤
          (8 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * (L * ((x : ℝ) / (m : ℝ))) + L * E0 := by
        intro l hl
        obtain ⟨hl1, hlU⟩ := Finset.mem_Icc.mp hl
        have hdl1 : 1 ≤ d * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        have hdlx : d * l ≤ x := le_trans (Nat.mul_le_mul hdU hlU) hU2_le_x
        by_cases hr : ∀ p ∈ (d * l).primeFactors, z < (p : ℝ)
        · have hRr : Rr z (d * l) = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h' => absurd hr h')
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
          have hΛL : ArithmeticFunction.vonMangoldt l ≤ L :=
            le_trans ArithmeticFunction.vonMangoldt_le_log
              (Real.log_le_log (by positivity) (by exact_mod_cast le_trans hlU hU_le_x))
          have hcoef_le : |(ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)| ≤ L := by
            rw [hRr, mul_one, abs_mul, abs_of_nonneg hΛ0]
            exact le_trans (mul_le_mul (TIM.abs_moebius_le_one d) hΛL hΛ0 zero_le_one) (by rw [one_mul])
          have hdl5 := hdl_le_5 d l hdU hlU
          have h1 := one_mod_brun_grh C_grh hC_grh hgrh b m Y1 Y2 (d * l) R0 z ((x : ℝ) ^ (lam / 100))
            (3 * L) hz1 hdl1 hcop hY1 (by positivity) hr hbt_f (htf_lt_q (d * l) hdl5) (hlog3L (d * l) hdl5)
            (fun _ => 1) 1 zero_le_one (fun _ _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ _ => le_rfl)
          simp only [mul_one] at h1
          rw [← hQ_eq] at h1
          rw [← mul_sub, abs_mul]
          have h2 := mul_le_mul hcoef_le h1 (abs_nonneg _) hL0.le
          have h3 : (2 / (Nat.totient (d * l) : ℝ)) ≤ 4 / ((d : ℝ) * (l : ℝ)) := by
            have h' := hinv_phi (d * l) hdl1 hdlx hr
            push_cast at h'
            calc 2 / (Nat.totient (d * l) : ℝ) = 2 * (1 / (Nat.totient (d * l) : ℝ)) := by ring
              _ ≤ 2 * (2 / ((d : ℝ) * (l : ℝ))) := mul_le_mul_of_nonneg_left h' (by norm_num)
              _ = 4 / ((d : ℝ) * (l : ℝ)) := by ring
          have hsum_nn : 0 ≤ ∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
              (1 : ℝ) / (Nat.totient f : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          have hW_nn : 0 ≤ ∑ _q ∈ Qset lam η b x m, (1 : ℝ) := Finset.sum_nonneg fun _ _ => zero_le_one
          have hW_le : (∑ _q ∈ Qset lam η b x m, (1 : ℝ)) ≤ 2 * ((x : ℝ) / (m : ℝ)) := by
            rw [hQ_eq]; exact hW1_sum
          have ha : (2 / (Nat.totient (d * l) : ℝ)) *
                (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
                  (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ _q ∈ Qset lam η b x m, (1 : ℝ)) ≤
              (8 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * ((x : ℝ) / (m : ℝ)) := by
            have hstep : (2 / (Nat.totient (d * l) : ℝ)) *
                  (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
                    (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ _q ∈ Qset lam η b x m, (1 : ℝ)) ≤
                (4 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * (2 * ((x : ℝ) / (m : ℝ))) := by
              apply mul_le_mul _ hW_le hW_nn (by positivity)
              exact mul_le_mul h3 hbt_sum hsum_nn (by positivity)
            exact hstep.trans_eq (by ring)
          have hb' : (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
                (C_grh * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) ≤ E0 :=
            mul_le_mul_of_nonneg_right hbt_card (by positivity)
          have hmulL : L * ((8 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * ((x : ℝ) / (m : ℝ)) + E0) =
              (8 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * (L * ((x : ℝ) / (m : ℝ))) + L * E0 := by ring
          calc _ ≤ L * ((8 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * ((x : ℝ) / (m : ℝ)) + E0) :=
                le_trans h2 (mul_le_mul_of_nonneg_left (add_le_add ha hb') hL0.le)
            _ = _ := hmulL
        · have hRr0 : Rr z (d * l) = 0 := by unfold Rr; exact ite_eq_right_iff.mpr (fun h' => absurd h' hr)
          rw [hRr0, mul_zero, zero_mul, zero_mul, sub_zero, abs_zero]; positivity
      calc _ ≤ ∑ l ∈ Finset.Icc 1 U,
            ((8 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * (L * ((x : ℝ) / (m : ℝ))) + L * E0) :=
            Finset.sum_le_sum hpt_l
        _ = ((8 / (d : ℝ)) * L ^ (-(A + 5)) * L * ((x : ℝ) / (m : ℝ))) *
              (∑ l ∈ Finset.Icc 1 U, (1 : ℝ) / (l : ℝ)) + (U : ℝ) * (L * E0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
              Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro l _; ring
        _ ≤ ((8 / (d : ℝ)) * L ^ (-(A + 5)) * L * ((x : ℝ) / (m : ℝ))) * (2 * L) + (U : ℝ) * (L * E0) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hH_U (by positivity)) le_rfl
        _ = (16 / (d : ℝ)) * L ^ (-(A + 5)) * (L ^ 2 * ((x : ℝ) / (m : ℝ))) + (U : ℝ) * (L * E0) := by
            ring
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U,
          ((16 / (d : ℝ)) * L ^ (-(A + 5)) * (L ^ 2 * ((x : ℝ) / (m : ℝ))) + (U : ℝ) * (L * E0)) :=
          Finset.sum_le_sum hpt_d
      _ = (16 * L ^ (-(A + 5)) * L ^ 2 * ((x : ℝ) / (m : ℝ))) *
            (∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ)) + ((U : ℝ) ^ 2) * (L * E0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
            Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl; intro d _; ring
          · ring
      _ ≤ (16 * L ^ (-(A + 5)) * L ^ 2 * ((x : ℝ) / (m : ℝ))) * (2 * L) + ((U : ℝ) ^ 2) * (L * E0) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hH_U (by positivity)) le_rfl
      _ ≤ 32 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) + ((U : ℝ) ^ 2) * (L * E0) := by
          refine add_le_add ?_ le_rfl
          have hLpow : L ^ (-(A + 5)) * L ^ (3 : ℝ) ≤ L ^ (-A) := by
            rw [← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have hL3 : L ^ 2 * L = L ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          calc (16 * L ^ (-(A + 5)) * L ^ 2 * ((x : ℝ) / (m : ℝ))) * (2 * L)
              = 32 * ((x : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * (L ^ 2 * L)) := by ring
            _ = 32 * ((x : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * L ^ (3 : ℝ)) := by rw [hL3]
            _ ≤ 32 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) := mul_le_mul_of_nonneg_left hLpow (by positivity)
  have hGRH_tot : (U : ℝ) * E1 + (U : ℝ) * (L * E0) + ((U : ℝ) ^ 2) * (L * E0) ≤
      (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) / Real.sqrt (m : ℝ) := by
    have hE1_eq' : E1 = L * E0 := by rw [hE1_eq, hE0_eq]; ring
    have hU1 : (U : ℝ) ≤ (x : ℝ) ^ (lam / 5) := hU_le_5
    have hU2 : (U : ℝ) ^ 2 ≤ (x : ℝ) ^ (lam / 5) := by
      have := hdl_le_5 U U le_rfl le_rfl; push_cast at this; rw [sq]; exact this
    have hsum_U : (U : ℝ) * E1 + (U : ℝ) * (L * E0) + ((U : ℝ) ^ 2) * (L * E0) ≤
        3 * (x : ℝ) ^ (lam / 5) * (L * E0) := by
      rw [hE1_eq']
      have hLE0 : 0 ≤ L * E0 := by positivity
      have h1 := mul_le_mul_of_nonneg_right hU1 hLE0
      have h2 := mul_le_mul_of_nonneg_right hU2 hLE0
      linarith
    have h3LE : 3 * (x : ℝ) ^ (lam / 5) * (L * E0) =
        (27 * C_grh * L ^ 3) * ((x : ℝ) ^ (21 * lam / 100) * Real.sqrt (Y2 : ℝ)) := by
      rw [hE0_eq]
      have hpow : (x : ℝ) ^ (lam / 5) * (x : ℝ) ^ (lam / 100) = (x : ℝ) ^ (21 * lam / 100) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      calc 3 * (x : ℝ) ^ (lam / 5) * (L * (9 * C_grh * L ^ 2 * (x : ℝ) ^ (lam / 100) * Real.sqrt (Y2 : ℝ)))
          = (27 * C_grh * L ^ 3) * (((x : ℝ) ^ (lam / 5) * (x : ℝ) ^ (lam / 100)) * Real.sqrt (Y2 : ℝ)) := by ring
        _ = (27 * C_grh * L ^ 3) * ((x : ℝ) ^ (21 * lam / 100) * Real.sqrt (Y2 : ℝ)) := by rw [hpow]
    have hcoef : 54 * C_grh * L ^ 3 ≤ (x : ℝ) ^ (lam / 25) := by
      have h4 := hx_pow4 x hx_pow4'
      have hL4_eq : L ^ (4 : ℝ) = L * L ^ 3 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [← hLdef, hL4_eq] at h4
      have h54 : 54 * C_grh ≤ L := by linarith
      calc 54 * C_grh * L ^ 3 ≤ L * L ^ 3 := mul_le_mul_of_nonneg_right h54 (by positivity)
        _ ≤ (x : ℝ) ^ (lam / 25) := h4
    calc (U : ℝ) * E1 + (U : ℝ) * (L * E0) + ((U : ℝ) ^ 2) * (L * E0)
        ≤ (27 * C_grh * L ^ 3) * ((x : ℝ) ^ (21 * lam / 100) * Real.sqrt (Y2 : ℝ)) := by
          rw [← h3LE]; exact hsum_U
      _ ≤ (27 * C_grh * L ^ 3) * ((x : ℝ) ^ (21 * lam / 100) * (2 * Real.sqrt (x : ℝ) / Real.sqrt (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsqrtY2 (by positivity)
      _ = (54 * C_grh * L ^ 3) * ((x : ℝ) ^ (21 * lam / 100) * (Real.sqrt (x : ℝ) / Real.sqrt (m : ℝ))) := by
          ring
      _ ≤ (x : ℝ) ^ (lam / 25) * ((x : ℝ) ^ (21 * lam / 100) * (Real.sqrt (x : ℝ) / Real.sqrt (m : ℝ))) := by
          exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) / Real.sqrt (m : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          have hpow : (x : ℝ) ^ (lam / 25) * ((x : ℝ) ^ (21 * lam / 100) * (x : ℝ) ^ ((1 : ℝ) / 2)) =
              (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) := by
            rw [← mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
          rw [mul_div_assoc', mul_div_assoc', hpow]
  have hMain_err :
      |(∑ q ∈ Qset lam η b x m, Vz b x m * Dm lam b x m (Real.log ((vOf b m q : ℕ) : ℝ))) -
        Sbe b m * (piLam lam η b x m : ℝ)| ≤
      2 * C_main * ((x : ℝ) / (m : ℝ)) * L ^ (-A) := by
    have hcard_eq : Sbe b m * (piLam lam η b x m : ℝ) = ∑ _q ∈ Qset lam η b x m, Sbe b m := by
      rw [Finset.sum_const, nsmul_eq_mul, card_Qset, mul_comm]
    rw [hcard_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ q ∈ Qset lam η b x m,
        |Vz b x m * Dm lam b x m (Real.log ((vOf b m q : ℕ) : ℝ)) - Sbe b m| ≤
          C_main * L ^ (-A) := by
      intro q hq
      rw [hQ_eq, Finset.mem_filter, Finset.mem_Ioc] at hq
      have hwb := hWlog_b q hq.1.1 hq.1.2
      exact hmain x hx_main' m hm hcop hmx_le (Real.log ((vOf b m q : ℕ) : ℝ)) hwb.1 hwb.2
    calc _ ≤ ∑ _q ∈ Qset lam η b x m, C_main * L ^ (-A) := Finset.sum_le_sum hpt
      _ = ((Qset lam η b x m).card : ℝ) * (C_main * L ^ (-A)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (x : ℝ) / (m : ℝ)) * (C_main * L ^ (-A)) :=
          mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = 2 * C_main * ((x : ℝ) / (m : ℝ)) * L ^ (-A) := by ring
  have hQ_pos : ∀ q ∈ Qset lam η b x m, 1 ≤ vOf b m q := by
    intro q hq
    rw [hQ_eq, Finset.mem_filter, Finset.mem_Ioc] at hq
    have hlo := (hQ_prop q hq.1.1 hq.1.2).1
    have hvR := vOf_cast_real (b := b) (m := m) (q := q) (by linarith)
    have h1R : (1 : ℝ) ≤ (vOf b m q : ℝ) := by rw [hvR]; linarith
    exact_mod_cast h1R
  have hdecomp := Ssum_decomp lam η b x m hQ_pos
  have hmeq := main_term_eq_sum_Dm lam η b x m
  rw [← hUdef, ← hzdef] at hdecomp hmeq
  have htri4 : ∀ a1 a2 a3 b1 b2 b3 c : ℝ,
      |(a1 - a2 - a3) - c| ≤ |a1 - b1| + |a2 - b2| + |a3 - b3| + |(b1 - b2 - b3) - c| := by
    intro a1 a2 a3 b1 b2 b3 c
    have heq : (a1 - a2 - a3) - c = (a1 - b1) - (a2 - b2) - (a3 - b3) + ((b1 - b2 - b3) - c) := by ring
    rw [heq]
    calc |(a1 - b1) - (a2 - b2) - (a3 - b3) + ((b1 - b2 - b3) - c)|
        ≤ |(a1 - b1) - (a2 - b2) - (a3 - b3)| + |(b1 - b2 - b3) - c| := abs_add_le _ _
      _ ≤ |(a1 - b1) - (a2 - b2)| + |a3 - b3| + |(b1 - b2 - b3) - c| := by
          linarith [abs_sub ((a1 - b1) - (a2 - b2)) (a3 - b3)]
      _ ≤ |a1 - b1| + |a2 - b2| + |a3 - b3| + |(b1 - b2 - b3) - c| := by
          linarith [abs_sub (a1 - b1) (a2 - b2)]
  rw [hdecomp]
  refine le_trans (htri4 _ _ _
    (∑ d ∈ Finset.Icc 1 U, nuz x d *
        ((if Nat.Coprime d (m * h) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
          ∑ q ∈ Qset lam η b x m, Wlog q))
    (∑ d ∈ Finset.Icc 1 U, (nuz x d * Real.log (d : ℝ)) *
        ((if Nat.Coprime d (m * h) then (1 / (Nat.totient d : ℝ)) else 0) * Vz b x m *
          ∑ _q ∈ Qset lam η b x m, (1 : ℝ)))
    (∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
        ((if Nat.Coprime (d * l) (m * h) then (1 / (Nat.totient (d * l) : ℝ)) else 0) * Vz b x m *
          ∑ _q ∈ Qset lam η b x m, (1 : ℝ)))
    (Sbe b m * (piLam lam η b x m : ℝ))) ?_
  rw [hmeq]
  have h1leC : (1 : ℝ) ≤ 2 * C_main + 80 := by linarith
  have hgrh_C : (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) / Real.sqrt (m : ℝ) ≤
      (2 * C_main + 80) * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) / Real.sqrt (m : ℝ) := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left (by positivity) h1leC
  have hmain_C : (16 + 16 + 32 + 2 * C_main) * ((x : ℝ) / (m : ℝ)) * L ^ (-A) ≤
      (2 * C_main + 80) * ((x : ℝ) / (m : ℝ)) * L ^ (-A) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsum_all := add_le_add (add_le_add (add_le_add hErr1a hErr1b) hErr2) hMain_err
  have hrearr : (16 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * E1) +
      (16 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * (L * E0)) +
      (32 * ((x : ℝ) / (m : ℝ)) * L ^ (-A) + ((U : ℝ) ^ 2) * (L * E0)) +
      2 * C_main * ((x : ℝ) / (m : ℝ)) * L ^ (-A) =
      (16 + 16 + 32 + 2 * C_main) * ((x : ℝ) / (m : ℝ)) * L ^ (-A) +
      ((U : ℝ) * E1 + (U : ℝ) * (L * E0) + ((U : ℝ) ^ 2) * (L * E0)) := by ring
  rw [hrearr] at hsum_all
  exact le_trans hsum_all (add_le_add hmain_C (le_trans hGRH_tot hgrh_C))

theorem blk118TypeI_proof : Blk118TypeI := blk118TypeI_of_perM tiPerM_proof

end

end KcSatheShift

end
