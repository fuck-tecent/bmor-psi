import Conjectures.Goldbach.Anon03Double.Energy

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaTypicalLiouvilleCancellation.
The determinant here is b(mn+h) minus a(rs+h). We identify the positive
energy with the plus-sign operator in MoebiusShiftedPrimesLargeShift.
-/

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace ADouble.Min

set_option maxHeartbeats 800000 in
/-- Pairwise `L^1` bound on `q4z` for coprime `a, b` with `jv j a ≠ 0, jv j b ≠ 0`
(pool-generalized `qiq`, no roughness required on `β`). -/
lemma pair_q4z_bound {h M N a b : ℕ} (hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (α β : ℕ → ℂ) (j : ℤ) {A0 L Cα Cβ : ℝ}
    (hLA0 : 1 ≤ L ^ A0) (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ)
    (ha_cop : a.Coprime h) (hb_cop : b.Coprime h) (hab : a.Coprime b)
    (ha_jv : GoldbachVaughan.jv j a ≠ 0) (hb_jv : GoldbachVaughan.jv j b ≠ 0)
    (hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ Cα)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ Cβ)
    (hα_cop : ∀ m ∈ Ioc M (2 * M), α m ≠ 0 → m.Coprime h)
    (hβ_cop : ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) :
    let Y : ℝ := (2 : ℝ) ^ j
    (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
      ‖(GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
        α m * star (α r) * β n * star (β s) *
        GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖) ≤
      Cα ^ 2 * Cβ ^ 2 *
        (4 * ((4 * ((M * N : ℕ) : ℝ) / Y) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
          ((4 * (M * N) : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 2) +
        (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
          (88 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3)) := by
  intro Y
  have hY : 0 < Y := by dsimp [Y]; positivity
  have ha_v := GoldbachVaughan.q0v ha_jv
  have hb_v := GoldbachVaughan.q0v hb_jv
  let Qtop : ℕ := ⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1
  have hterm : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), ∀ r ∈ Ioc M (2 * M), ∀ s ∈ Ioc N (2 * N),
      ‖(GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
        α m * star (α r) * β n * star (β s) *
        GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖ ≤
      (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
        if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q then
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖
        else 0) +
      (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y)) *
        (if (1 : ℕ) ∣ r * s ∧ (h : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) ∧
            |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) := by
    intro m hm n hn r hr s hs
    have hq89 := GoldbachMod8a.q89 hh hY (A0 := A0) (L := L)
      (t := (b * m * n : ℤ) - (a * r * s : ℤ)) (a := (a : ℤ)) (b := (b : ℤ))
      (by exact_mod_cast ha_v.2.1.le) (by exact_mod_cast ha_v.2.2.le)
      (by exact_mod_cast hb_v.2.1.le) (by exact_mod_cast hb_v.2.2.le)
    have hq4z : GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) =
        (if (b * m * n : ℤ) - (a * r * s : ℤ) = (h : ℤ) * ((a : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
        GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) :=
      eq_sub_of_add_eq' hq89.symm
    have hnorm_q4z :
        ‖GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖ ≤
        (if (b * m * n : ℤ) - (a * r * s : ℤ) = (h : ℤ) * ((a : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) +
        ‖GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖ := by
      rw [hq4z]; refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl); split_ifs <;> simp
    have hjv1 : |GoldbachVaughan.jv j a| * |GoldbachVaughan.jv j b| ≤ 1 := by
      rw [abs_of_nonneg (GoldbachVaughan.q1g j a), abs_of_nonneg (GoldbachVaughan.q1g j b)]
      exact mul_le_one₀ (GoldbachVaughan.q2s j a) (GoldbachVaughan.q1g j b) (GoldbachVaughan.q2s j b)
    have hpart1 :
        (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) *
          (if (b * m * n : ℤ) - (a * r * s : ℤ) = (h : ℤ) * ((a : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) ≤
        ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
          if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q then
            ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0 := by
      by_cases hdet : (b * m * n : ℤ) - (a * r * s : ℤ) = (h : ℤ) * ((a : ℤ) - (b : ℤ))
      · rw [if_pos hdet, mul_one]
        have heq : (a : ℤ) * ((h : ℤ) + (r * s : ℤ)) = (b : ℤ) * ((h : ℤ) + (m * n : ℤ)) := by
          linear_combination -hdet
        have hcopz : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
        obtain ⟨q0, hq0⟩ := hcopz.dvd_of_dvd_mul_left ⟨(h : ℤ) + (r * s : ℤ), heq.symm⟩
        have hq0_b : (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q0 :=
          mul_left_cancel₀ (by have := ha_v.1; omega : (a : ℤ) ≠ 0) (by rw [heq, hq0]; ring)
        have hq0_mem : q0 ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ) := by
          have hmn : m * n ≤ 4 * M * N := by
            have h1 := (mem_Ioc.mp hm).2; have h2 := (mem_Ioc.mp hn).2; nlinarith
          have habs : |(q0 : ℝ)| ≤ ((4 * M * N + h : ℕ) : ℝ) / Y := by
            rw [le_div_iff₀ hY]
            have h1 : Y * |(q0 : ℝ)| ≤ (a : ℝ) * |(q0 : ℝ)| :=
              mul_le_mul_of_nonneg_right ha_v.2.1.le (abs_nonneg _)
            have h2 : (a : ℝ) * |(q0 : ℝ)| = |(h : ℝ) + (m : ℝ) * (n : ℝ)| := by
              have hc : (h : ℝ) + (m : ℝ) * (n : ℝ) = (a : ℝ) * (q0 : ℝ) := by exact_mod_cast hq0
              rw [hc, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) by positivity)]
            have h3 : |(h : ℝ) + (m : ℝ) * (n : ℝ)| ≤ ((4 * M * N + h : ℕ) : ℝ) := by
              have hmnR : (m : ℝ) * (n : ℝ) ≤ ((4 * M * N : ℕ) : ℝ) := by exact_mod_cast hmn
              push_cast at hmnR ⊢
              rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
            linarith
          have htop : ((4 * M * N + h : ℕ) : ℝ) / Y ≤ (Qtop : ℝ) := by
            dsimp [Qtop]; push_cast; exact (Nat.lt_floor_add_one _).le
          have hle := abs_le.mp (habs.trans htop)
          exact mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
        have hle := Finset.single_le_sum
          (f := fun q : ℤ => if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q then
            ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0)
          (fun _ _ => by split_ifs <;> positivity) hq0_mem
        rwa [if_pos ⟨hq0, hq0_b⟩] at hle
      · rw [if_neg hdet, mul_zero]; exact sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hpart2 :
        (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) *
          ‖GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖ ≤
        (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y)) *
          (if (1 : ℕ) ∣ r * s ∧ (h : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) ∧
              |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) := by
      have hαβ : ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ ≤ Cα ^ 2 * Cβ ^ 2 := by
        have h1 : ‖α m‖ * ‖α r‖ ≤ Cα ^ 2 := by rw [sq]; exact mul_le_mul (hα_bd m hm) (hα_bd r hr) (norm_nonneg _) hCα
        have h2 : ‖β n‖ * ‖β s‖ ≤ Cβ ^ 2 := by rw [sq]; exact mul_le_mul (hβ_bd n hn) (hβ_bd s hs) (norm_nonneg _) hCβ
        calc ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ = (‖α m‖ * ‖α r‖) * (‖β n‖ * ‖β s‖) := by ring
          _ ≤ Cα ^ 2 * Cβ ^ 2 := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
      have hH := GoldbachMod8b.qj9 GoldbachMod8b.q4y hh hLA0 hY
        ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
      rw [GoldbachMod8b.qgk] at hH
      have hcast : ((((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ)) =
          ((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast] at hH
      have hH' : ‖GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖ ≤
          (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
          (if (1 : ℕ) ∣ r * s ∧ (h : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) ∧
              |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) := by
        simpa only [one_dvd, true_and, mul_ite, mul_one, mul_zero] using hH
      calc _ ≤ (Cα ^ 2 * Cβ ^ 2) * ((8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
              (if (1 : ℕ) ∣ r * s ∧ (h : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) ∧
                  |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0)) :=
            mul_le_mul hαβ hH' (norm_nonneg _) (by positivity)
        _ = _ := by ring
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
    calc |GoldbachVaughan.jv j a| * |GoldbachVaughan.jv j b| * ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
          ‖GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖
        ≤ 1 * (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) *
          ((if (b * m * n : ℤ) - (a * r * s : ℤ) = (h : ℤ) * ((a : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) +
           ‖GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖) := by
          have hpre : |GoldbachVaughan.jv j a| * |GoldbachVaughan.jv j b| * ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ ≤
              1 * (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by
            calc |GoldbachVaughan.jv j a| * |GoldbachVaughan.jv j b| * ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖
                = (|GoldbachVaughan.jv j a| * |GoldbachVaughan.jv j b|) * (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by ring
              _ ≤ 1 * (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := mul_le_mul_of_nonneg_right hjv1 (by positivity)
          exact mul_le_mul hpre hnorm_q4z (norm_nonneg _) (by positivity)
      _ = (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) *
            (if (b * m * n : ℤ) - (a * r * s : ℤ) = (h : ℤ) * ((a : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) +
          (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) *
            ‖GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖ := by ring
      _ ≤ _ := add_le_add hpart1 hpart2
  -- Sum hterm over m, n, r, s
  let cnt (ℓ : ℕ) (q : ℤ) : ℝ :=
    ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
      if (h : ℤ) + (m * n : ℤ) = (ℓ : ℤ) * q then ‖α m‖ * ‖β n‖ else 0
  let Bdiv : ℝ :=
    4 * ((4 * ((M * N : ℕ) : ℝ) / Y) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
      ((4 * (M * N) : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 2)
  have hBdiv_nn : 0 ≤ Bdiv := by
    have h1 : (1 : ℝ) ≤ ((4 * (M * N) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ 4 * (M * N))
    have := Real.log_nonneg h1; dsimp [Bdiv]; positivity
  have hcnt_sq : ∀ ℓ : ℕ, 1 ≤ ℓ → Y ≤ (ℓ : ℝ) → ℓ.Coprime h →
      (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), (cnt ℓ q) ^ 2) ≤ (Cα * Cβ) ^ 2 * Bdiv := by
    intro ℓ hℓ1 hℓY hℓcop
    let Qgood := (Icc (-(Qtop : ℤ)) (Qtop : ℤ)).filter fun q =>
      0 < (ℓ : ℤ) * q - (h : ℤ) ∧ (ℓ : ℤ) * q - (h : ℤ) ≤ (4 * (M * N) : ℕ) ∧
      (((ℓ : ℤ) * q - (h : ℤ)).natAbs).Coprime h
    have hq_le : ∀ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
        (cnt ℓ q) ^ 2 ≤ if q ∈ Qgood then (Cα * Cβ) ^ 2 * ((((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card : ℝ)) ^ 2 else 0 := by
      intro q hq
      by_cases hqg : q ∈ Qgood
      · rw [if_pos hqg, ← mul_pow]
        have hcnt_le : cnt ℓ q ≤ Cα * Cβ * ((((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card : ℝ)) := by
          let Pairs := ((Ioc M (2 * M)) ×ˢ (Ioc N (2 * N))).filter fun mn => (h : ℤ) + (mn.1 * mn.2 : ℤ) = (ℓ : ℤ) * q
          have hup : cnt ℓ q = ∑ mn ∈ Pairs, ‖α mn.1‖ * ‖β mn.2‖ := by
            dsimp [cnt, Pairs]; rw [Finset.sum_filter, Finset.sum_product]
          have hcard : Pairs.card ≤ ((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card := by
            refine Finset.card_le_card_of_injOn (fun mn : ℕ × ℕ => mn.1) ?_ ?_
            · intro mn hmn
              have h1 := mem_filter.mp (Finset.mem_coe.mp hmn)
              have h2 := mem_product.mp h1.1
              have hqg2 := (mem_filter.mp hqg).2
              have hnat : ((ℓ : ℤ) * q - (h : ℤ)).natAbs = mn.1 * mn.2 := by
                have hc : (((ℓ : ℤ) * q - (h : ℤ)).natAbs : ℤ) = (ℓ : ℤ) * q - (h : ℤ) :=
                  Int.natAbs_of_nonneg (by omega)
                exact_mod_cast hc.trans (by linarith [h1.2] : (ℓ : ℤ) * q - (h : ℤ) = (mn.1 * mn.2 : ℤ))
              exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨mn.2, hnat⟩, by omega⟩)
            · intro p1 h1 p2 h2 heq
              dsimp only at heq
              have hu1 := (mem_filter.mp (Finset.mem_coe.mp h1)).2
              have hu2 := (mem_filter.mp (Finset.mem_coe.mp h2)).2
              have hp1 : 0 < p1.1 := by have := (mem_Ioc.mp (mem_product.mp (mem_filter.mp (Finset.mem_coe.mp h1)).1).1).1; omega
              have hmul : p1.1 * p1.2 = p2.1 * p2.2 := by
                exact_mod_cast (by linarith : (p1.1 * p1.2 : ℤ) = (p2.1 * p2.2 : ℤ))
              rw [heq] at hmul
              exact Prod.ext heq (mul_left_cancel₀ (heq ▸ hp1).ne' hmul)
          rw [hup]
          calc ∑ mn ∈ Pairs, ‖α mn.1‖ * ‖β mn.2‖
              ≤ ∑ _mn ∈ Pairs, (Cα * Cβ) := sum_le_sum fun mn hmn => by
                have hm := mem_product.mp (mem_filter.mp hmn).1
                exact mul_le_mul (hα_bd mn.1 hm.1) (hβ_bd mn.2 hm.2) (norm_nonneg _) hCα
            _ = (Pairs.card : ℝ) * (Cα * Cβ) := by simp
            _ ≤ ((((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card : ℝ)) * (Cα * Cβ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hCα hCβ)
            _ = _ := by ring
        have hcnt_nn : 0 ≤ cnt ℓ q := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
        exact pow_le_pow_left₀ hcnt_nn hcnt_le 2
      · rw [if_neg hqg]
        have h0 : cnt ℓ q = 0 := sum_eq_zero fun m hm => sum_eq_zero fun n hn => by
          split_ifs with heq
          · by_cases hZ : α m = 0 ∨ β n = 0
            · rcases hZ with h0 | h0 <;> simp [h0]
            · push Not at hZ; exfalso; apply hqg
              have hmB := mem_Ioc.mp hm; have hnB := mem_Ioc.mp hn
              have hpos : 0 < (ℓ : ℤ) * q - (h : ℤ) := by
                have h1 : (1 : ℤ) ≤ (m * n : ℤ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
                linarith
              have hle4 : (ℓ : ℤ) * q - (h : ℤ) ≤ (4 * (M * N) : ℕ) := by
                have h1 : (m * n : ℤ) ≤ (4 * (M * N) : ℕ) := by exact_mod_cast (by nlinarith [hmB.2, hnB.2] : m * n ≤ 4 * (M * N))
                linarith
              have hnat : ((ℓ : ℤ) * q - (h : ℤ)).natAbs = m * n := by
                have hc : (((ℓ : ℤ) * q - (h : ℤ)).natAbs : ℤ) = (ℓ : ℤ) * q - (h : ℤ) :=
                  Int.natAbs_of_nonneg (by omega)
                exact_mod_cast hc.trans (by linarith : (ℓ : ℤ) * q - (h : ℤ) = (m * n : ℤ))
              exact mem_filter.mpr ⟨hq, hpos, hle4, hnat ▸ (hα_cop m hm hZ.1).mul_left (hβ_cop n hn hZ.2)⟩
          · rfl
        rw [h0]; norm_num
    calc ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), (cnt ℓ q) ^ 2
        ≤ ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
            if q ∈ Qgood then (Cα * Cβ) ^ 2 * ((((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card : ℝ)) ^ 2 else 0 :=
          sum_le_sum hq_le
      _ = (Cα * Cβ) ^ 2 * ∑ q ∈ Qgood, ((((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card : ℝ)) ^ 2 := by
          rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 2
          ext q; simp only [Qgood, mem_filter]; tauto
      _ ≤ (Cα * Cβ) ^ 2 * Bdiv :=
          mul_le_mul_of_nonneg_left (divisor_bound hℓ1 hh (Nat.mul_pos hM hN) hY hℓY hℓcop Qtop) (sq_nonneg _)
  have hcs : (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), cnt a q * cnt b q) ≤ Cα ^ 2 * Cβ ^ 2 * Bdiv := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Icc (-(Qtop : ℤ)) (Qtop : ℤ)) (cnt a) (cnt b)
    have ha2 := hcnt_sq a ha_v.1 ha_v.2.1.le ha_cop
    have hb2 := hcnt_sq b hb_v.1 hb_v.2.1.le hb_cop
    have hnn : 0 ≤ ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), cnt a q * cnt b q :=
      sum_nonneg fun _ _ => mul_nonneg
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
    have hsq : (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), cnt a q * cnt b q) ^ 2 ≤ (Cα ^ 2 * Cβ ^ 2 * Bdiv) ^ 2 :=
      calc _ ≤ _ := h1
        _ ≤ ((Cα * Cβ) ^ 2 * Bdiv) * ((Cα * Cβ) ^ 2 * Bdiv) :=
            mul_le_mul ha2 hb2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (Cα ^ 2 * Cβ ^ 2 * Bdiv) ^ 2 := by ring
    exact (sq_le_sq₀ hnn (by positivity)).mp hsq
  have hqaz := GoldbachMod8b.qaz (a := a) (b := b) (h := h) (M := M) (N := N) (pDiv := 1)
    hh hM hN hY ha_v.2.1.le hb_v.2.1.le ha_cop hb_cop le_rfl
  simp only [Nat.divisors_one, card_singleton, Nat.cast_one, Real.sqrt_one, one_mul, div_one] at hqaz
  have hMNcast : (M : ℝ) * (N : ℝ) = ((M * N : ℕ) : ℝ) := by push_cast; rfl
  rw [hMNcast] at hqaz
  have hsum_le :
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
        ‖(GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
          α m * star (α r) * β n * star (β s) *
          GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖) ≤
      (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), cnt a q * cnt b q) +
      (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y)) *
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          if (1 : ℕ) ∣ r * s ∧ (h : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) ∧
              |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) := by
    have h1 := sum_le_sum fun m hm => sum_le_sum fun n hn => sum_le_sum fun r hr => sum_le_sum fun s hs =>
      hterm m hm n hn r hr s hs
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hL_eq :
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
            if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q then
              ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) =
        ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), cnt a q * cnt b q := by
      have hswap : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℤ → ℝ),
          (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), F m n r s q) =
          ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), F m n r s q := fun F => by
        have w1 : ∀ m n r, (∑ s ∈ Ioc N (2 * N), ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), F m n r s q) =
            ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ∑ s ∈ Ioc N (2 * N), F m n r s q := fun _ _ _ => Finset.sum_comm
        have w2 : ∀ m n, (∑ r ∈ Ioc M (2 * M), ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ∑ s ∈ Ioc N (2 * N), F m n r s q) =
            ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), F m n r s q := fun _ _ => Finset.sum_comm
        have w3 : ∀ m, (∑ n ∈ Ioc N (2 * N), ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), F m n r s q) =
            ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), F m n r s q := fun _ => Finset.sum_comm
        simp_rw [w1, w2, w3]; exact Finset.sum_comm
      rw [hswap]
      refine sum_congr rfl fun q _ => ?_
      dsimp only [cnt]
      rw [Finset.sum_mul]
      refine sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun s _ => ?_
      by_cases h1 : (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q <;> by_cases h2 : (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q <;>
        simp [h1, h2] <;> ring
    rw [hL_eq] at h1
    exact h1
  refine hsum_le.trans ?_
  have hqaz' := mul_le_mul_of_nonneg_left hqaz (by positivity : 0 ≤ Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y))
  calc _ ≤ Cα ^ 2 * Cβ ^ 2 * Bdiv +
        (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y)) *
          (22 * (4 * ((M * N : ℕ) : ℝ)) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3) :=
        by exact add_le_add hcs hqaz'
    _ = _ := by dsimp [Bdiv]; ring

end ADouble.Min
end
