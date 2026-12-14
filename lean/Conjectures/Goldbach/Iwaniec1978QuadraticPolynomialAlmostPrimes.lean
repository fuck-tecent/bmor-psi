import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.RichertP2Main

open Finset Real
open scoped BigOperators Classical

theorem Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes : (letI := Classical.propDecidable;
(∃ (c_iw X₀ : ℝ),
  0 < c_iw ∧ 4 ≤ X₀ ∧
  ∀ x : ℝ, X₀ ≤ x →
    c_iw * x / Real.log x ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ =>
          (n ^ 2 + 1).Prime ∨
          ∃ (p₁ p₂ : ℕ), p₁.Prime ∧ p₂.Prime ∧ p₁ * p₂ = n ^ 2 + 1)).card : ℝ)) ∧
(∀ (a : ℕ) (b c : ℤ),
  1 ≤ a →
  (∀ d : ℤ, d ^ 2 ≠ (b ^ 2 - 4 * (a : ℤ) * c)) →
  (∀ p : ℕ, p.Prime →
    ∃ m : ℕ, ¬((p : ℤ) ∣ ((a : ℤ) * ((m : ℤ) ^ 2) + b * (m : ℤ) + c))) →
  ∀ N₀ : ℕ,
    ∃ n : ℕ, N₀ ≤ n ∧
      (let val : ℤ := (a : ℤ) * ((n : ℤ) ^ 2) + b * (n : ℤ) + c;
       (2 : ℤ) ≤ val ∧
       ((Int.natAbs val).Prime ∨
        ∃ (p₁ p₂ : ℕ), p₁.Prime ∧ p₂.Prime ∧ p₁ * p₂ = Int.natAbs val)))) := by
  constructor
  · -- Part 1: Asymptotic lower bound c_iw * x / log x for n^2 + 1 ∈ P₂
    obtain ⟨M₀, n₀, hM₀, hn₀, hcop, hb⟩ := Iwaniec1978.QuadPoly.sqPlusOne.exists_coprime_shift
    let g := Iwaniec1978.QuadPoly.sqPlusOne.shift M₀ hM₀ n₀ hn₀
    obtain ⟨c_g, X₀_g, hcg_pos, hX₀_g, hlow⟩ := Iwaniec1978.quad_almost_primes_lower_bound g hb hcop
    have hM₀_pos_nat : 0 < M₀ := lt_of_lt_of_le Nat.zero_lt_one hM₀
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos_nat
    have hM₀_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
    refine ⟨c_g / (4 * (M₀ : ℝ)), 4 * (M₀ : ℝ) * ((X₀_g : ℝ) + 2) + 4 * (n₀ : ℝ) + 16,
      by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) X₀_g, Nat.cast_nonneg (α := ℝ) n₀], ?_⟩
    intro x hx
    have hx_ge4 : 4 ≤ x := by nlinarith [Nat.cast_nonneg (α := ℝ) X₀_g, Nat.cast_nonneg (α := ℝ) n₀]
    let X : ℕ := ⌊(x - (n₀ : ℝ)) / (M₀ : ℝ)⌋₊
    have hX_arg_ge : (X₀_g : ℝ) ≤ (x - (n₀ : ℝ)) / (M₀ : ℝ) := by
      rw [le_div_iff₀ hM₀_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) X₀_g, Nat.cast_nonneg (α := ℝ) n₀]
    have hX_ge_X0 : X₀_g ≤ X := Nat.le_floor hX_arg_ge
    have hX_ge4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_trans hX₀_g hX_ge_X0)
    have hX_ge_quarter : x / (4 * (M₀ : ℝ)) ≤ (X : ℝ) := by
      have hfl := Nat.sub_one_lt_floor ((x - (n₀ : ℝ)) / (M₀ : ℝ))
      have h1 : x / 4 ≤ x - (n₀ : ℝ) - (M₀ : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) X₀_g, Nat.cast_nonneg (α := ℝ) n₀]
      have h2 : x / (4 * (M₀ : ℝ)) ≤ (x - (n₀ : ℝ)) / (M₀ : ℝ) - 1 := by
        have hrew : (x - (n₀ : ℝ)) / (M₀ : ℝ) - 1 = (x - (n₀ : ℝ) - (M₀ : ℝ)) / (M₀ : ℝ) := by
          field_simp [hM₀_pos.ne']
        have hrew2 : x / (4 * (M₀ : ℝ)) = (x / 4) / (M₀ : ℝ) := by ring
        rw [hrew, hrew2]; exact div_le_div_of_nonneg_right h1 hM₀_pos.le
      linarith
    have hX_le_x : (X : ℝ) ≤ x := by
      have hfl : (X : ℝ) ≤ (x - (n₀ : ℝ)) / (M₀ : ℝ) :=
        Nat.floor_le (div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) X₀_g, Nat.cast_nonneg (α := ℝ) n₀]) hM₀_pos.le)
      have h1 : (x - (n₀ : ℝ)) / (M₀ : ℝ) ≤ x := by
        rw [div_le_iff₀ hM₀_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) n₀]
      exact hfl.trans h1
    have hlog_le : Real.log (X : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hX_le_x
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlow_X := hlow X hX_ge_X0
    have hratio : c_g / (4 * (M₀ : ℝ)) * x / Real.log x ≤ c_g * (X : ℝ) / Real.log (X : ℝ) := by
      have h1 : c_g / (4 * (M₀ : ℝ)) * x = c_g * (x / (4 * (M₀ : ℝ))) := by ring
      rw [h1]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hX_ge_quarter hcg_pos.le) hlogX_pos hlog_le
    -- Map k ↦ M₀ * k + n₀ injectively from the shifted P₂ set into the target set
    let S_g := (Finset.Icc 1 X).filter (fun (k : ℕ) =>
      (2 : ℤ) ≤ g.eval (k : ℤ) ∧
      ((g.eval (k : ℤ)).natAbs.Prime ∨
        ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ * p₂ = (g.eval (k : ℤ)).natAbs))
    let S_tgt := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ =>
      (n ^ 2 + 1).Prime ∨ ∃ (p₁ p₂ : ℕ), p₁.Prime ∧ p₂.Prime ∧ p₁ * p₂ = n ^ 2 + 1)
    have hinj : Set.InjOn (fun k : ℕ => M₀ * k + n₀) ↑S_g := by
      intro k₁ _ k₂ _ heq
      have h1 : M₀ * k₁ = M₀ * k₂ := Nat.add_right_cancel heq
      exact Nat.eq_of_mul_eq_mul_left hM₀_pos_nat h1
    have hmaps : Set.MapsTo (fun k : ℕ => M₀ * k + n₀) ↑S_g ↑S_tgt := by
      intro k hk
      have hmem := Finset.mem_filter.mp hk
      have hkI := Finset.mem_Icc.mp hmem.1
      have hge1 : 1 ≤ M₀ * k + n₀ := by nlinarith
      have hle_x : ((M₀ * k + n₀ : ℕ) : ℝ) ≤ x := by
        have hkX : (k : ℝ) ≤ (X : ℝ) := by exact_mod_cast hkI.2
        have hfl : (X : ℝ) ≤ (x - (n₀ : ℝ)) / (M₀ : ℝ) :=
          Nat.floor_le (div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) X₀_g, Nat.cast_nonneg (α := ℝ) n₀]) hM₀_pos.le)
        have hMX : (M₀ : ℝ) * (X : ℝ) ≤ x - (n₀ : ℝ) := (le_div_iff₀' hM₀_pos).mp hfl
        push_cast; nlinarith
      have heval : g.eval (k : ℤ) = (((M₀ * k + n₀) ^ 2 + 1 : ℕ) : ℤ) := by
        dsimp only [g]
        rw [Iwaniec1978.QuadPoly.shift_eval]
        unfold Iwaniec1978.QuadPoly.eval Iwaniec1978.QuadPoly.sqPlusOne
        push_cast; ring
      have hnat : (g.eval (k : ℤ)).natAbs = (M₀ * k + n₀) ^ 2 + 1 := by
        rw [heval, Int.natAbs_natCast]
      rw [hnat] at hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge1, Nat.le_floor hle_x⟩, hmem.2.2⟩
    have hcard_le : (S_g.card : ℝ) ≤ (S_tgt.card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn (fun k => M₀ * k + n₀) hmaps hinj
    have hlow_Sg : c_g * (X : ℝ) / Real.log (X : ℝ) ≤ (S_g.card : ℝ) := by
      convert hlow_X using 2
    have hfinal_le : c_g / (4 * (M₀ : ℝ)) * x / Real.log x ≤ (S_tgt.card : ℝ) :=
      hratio.trans (hlow_Sg.trans hcard_le)
    convert hfinal_le using 2
    congr 1; ext n; simp only [S_tgt, Finset.mem_filter]
  · -- Part 2: Infinitely many P₂ values ≥ 2 for any admissible irreducible quadratic a*n^2 + b*n + c
    intro a b c ha hdisc hloc N₀
    let f : Iwaniec1978.QuadPoly := ⟨a, b, c, ha, hdisc, hloc⟩
    obtain ⟨M₀, n₀, hM₀, hn₀, hcop, hb⟩ := f.exists_coprime_shift
    let g := f.shift M₀ hM₀ n₀ hn₀
    obtain ⟨c_g, X₀_g, hcg_pos, hX₀_g, hlow⟩ := Iwaniec1978.quad_almost_primes_lower_bound g hb hcop
    obtain ⟨X_big, hX_big⟩ := exists_nat_gt ((2 * ((N₀ : ℝ) + 1) / c_g + 1) ^ 2)
    let X : ℕ := max (max X₀_g X_big) 4
    have hX_ge_X0 : X₀_g ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
    have hX_ge_big : X_big ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
    have hX_ge4 : 4 ≤ X := le_max_right _ _
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hX_ge4)
    have hsq_gt : 2 * ((N₀ : ℝ) + 1) / c_g < Real.sqrt (X : ℝ) := by
      have h1 : (2 * ((N₀ : ℝ) + 1) / c_g + 1) ^ 2 < (X : ℝ) :=
        lt_of_lt_of_le hX_big (by exact_mod_cast hX_ge_big)
      have h2 := Real.sqrt_lt_sqrt (by positivity) h1
      rw [Real.sqrt_sq (by positivity)] at h2; linarith
    have hlog_le : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX_pos)
      rw [Real.log_sqrt hX_pos.le] at h1; linarith
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 4) hX_ge4))
    have hgt_N0 : (N₀ : ℝ) < c_g * (X : ℝ) / Real.log (X : ℝ) := by
      have h1 : c_g * Real.sqrt (X : ℝ) / 2 ≤ c_g * (X : ℝ) / Real.log (X : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hlog_pos]
        have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
        have h2 := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hcg_pos.le (Real.sqrt_nonneg (X : ℝ)))
        nlinarith
      have h2 : (N₀ : ℝ) + 1 < c_g * Real.sqrt (X : ℝ) / 2 := by
        rw [div_lt_iff₀ hcg_pos] at hsq_gt; linarith
      linarith
    let S_g := (Finset.Icc 1 X).filter (fun (k : ℕ) =>
      (2 : ℤ) ≤ g.eval (k : ℤ) ∧
      ((g.eval (k : ℤ)).natAbs.Prime ∨
        ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ * p₂ = (g.eval (k : ℤ)).natAbs))
    have hcard_gt : N₀ < S_g.card := by
      have hlow_Sg : c_g * (X : ℝ) / Real.log (X : ℝ) ≤ (S_g.card : ℝ) := by
        convert hlow X hX_ge_X0 using 2
      have hR : (N₀ : ℝ) < (S_g.card : ℝ) := lt_of_lt_of_le hgt_N0 hlow_Sg
      exact_mod_cast hR
    have hnonemp : (S_g \ Finset.Icc 1 N₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : S_g ⊆ Finset.Icc 1 N₀ := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hc : S_g.card ≤ N₀ := by
        calc S_g.card ≤ (Finset.Icc 1 N₀).card := Finset.card_le_card hsub
          _ = N₀ + 1 - 1 := Nat.card_Icc 1 N₀
          _ = N₀ := Nat.add_sub_cancel N₀ 1
      exact absurd hc (Nat.not_le.mpr hcard_gt)
    obtain ⟨k, hk⟩ := hnonemp
    have hk_S := (Finset.mem_sdiff.mp hk).1
    have hk_not := (Finset.mem_sdiff.mp hk).2
    have hk_mem := Finset.mem_filter.mp hk_S
    have hk_ge1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
    have hk_gt : N₀ < k := by
      by_contra hle; push Not at hle; exact hk_not (Finset.mem_Icc.mpr ⟨hk_ge1, hle⟩)
    refine ⟨M₀ * k + n₀, by nlinarith, ?_⟩
    have heval : (a : ℤ) * ((M₀ * k + n₀ : ℕ) : ℤ) ^ 2 + b * ((M₀ * k + n₀ : ℕ) : ℤ) + c = g.eval (k : ℤ) := by
      dsimp only [g]
      rw [Iwaniec1978.QuadPoly.shift_eval]
      unfold Iwaniec1978.QuadPoly.eval f
      push_cast; ring
    dsimp only
    rw [heval]
    exact hk_mem.2
