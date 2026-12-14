import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityAssemblyTypeIExt2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiReciprocity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiDual

/-!
# Type I Dispersion Core (Part 1): Level `54/100`, Arithmetic Factorization, and Tail Bounds

Provides:
1. `boxRoughCount_coprime_typeI_54`: lifts `boxRoughCount_coprime_typeI_extended` from `X^(51/100)`
   to `X^(54/100)` using `dyadic_boxRoughCount_coprime_typeI_bound`.
2. `sqRoots_two_mul_div_totient_eq`: exact factorization of `(sqRoots (2 * q) lam₂).card / φ(2 * q)`
   into the mod-8 factor, the `g ∣ q_odd` Euler-totient sum `∑ 1 / φ(g)`, and the Jacobi sum `∑ (lam₂ / d)`.
3. Uniform pair-counting and tail bounds (`sum_divisors_pow_div_le`, `sum_pairs_of_detIm_le`,
   `sum_pairs_large_g_tail_le`, `sum_pairs_large_tau_tail_le`).
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

/-! ## Section 1: Extended Type I to `D = floor(X^(54/100))` -/

private lemma mem_oddSqfModuli_iff {D d : ℕ} :
    d ∈ oddSqfModuli D ↔ 1 ≤ d ∧ d ≤ D ∧ Odd d ∧ Squarefree d := by
  unfold oddSqfModuli
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

private lemma eventually_typeI_54_params :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let D₁ := Nat.floor ((X : ℝ) ^ ((51 : ℝ) / 100))
      let D₂ := Nat.floor ((X : ℝ) ^ ((54 : ℝ) / 100))
      let L := Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100))
      let G := Nat.floor ((X : ℝ) ^ ((6 : ℝ) / 100))
      1 ≤ D₁ ∧ D₁ ≤ D₂ ∧ 1 ≤ L ∧ (X : ℝ) ^ ((48 : ℝ) / 100) / 2 ≤ (L : ℝ) ∧
        2 * L < boxK X ∧ 1 ≤ G ∧ (X : ℝ) ^ ((6 : ℝ) / 100) / 2 ≤ (G : ℝ) ∧ G ≤ boxP2 X ∧
        (X : ℝ) ^ ((50 : ℝ) / 100) ≤ (D₁ : ℝ) ∧
        1000000 * ((Real.log (X : ℝ) + 1) ^ 5) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
  obtain ⟨X₁, hX₁, h1⟩ := eventually_mul_log_add_one_pow_le_rpow 4 0 (by norm_num : (0 : ℝ) < 6 / 100)
  obtain ⟨X₂, hX₂, h2⟩ := eventually_mul_log_add_one_pow_le_rpow 1000000 5 (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨X₃, hX₃, h3⟩ := eventually_mul_log_add_one_pow_le_rpow 100 0 (by norm_num : (0 : ℝ) < 2 / 100)
  obtain ⟨X₄, hX₄, h4⟩ := eventually_mul_log_add_one_pow_le_rpow 100 0 (by norm_num : (0 : ℝ) < 19 / 100)
  refine ⟨max (max (max X₁ X₂) (max X₃ X₄)) 100000, le_max_right _ _, fun X hX => ?_⟩
  have hX100 : 100000 ≤ X := le_trans (le_max_right _ _) hX
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hX)
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hX)
  have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hX)
  have hX4 : X₄ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hX)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  dsimp only
  set D₁ := Nat.floor ((X : ℝ) ^ ((51 : ℝ) / 100))
  set D₂ := Nat.floor ((X : ℝ) ^ ((54 : ℝ) / 100))
  set L := Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100))
  set G := Nat.floor ((X : ℝ) ^ ((6 : ℝ) / 100))
  have hG4 : (4 : ℝ) ≤ (X : ℝ) ^ ((6 : ℝ) / 100) := by simpa using h1 X hX1
  have hL4 : (4 : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) :=
    hG4.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
  have hD1_4 : (4 : ℝ) ≤ (X : ℝ) ^ ((51 : ℝ) / 100) :=
    hL4.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
  have hG1 : 1 ≤ G := Nat.le_floor (by linarith)
  have hL1 : 1 ≤ L := Nat.le_floor (by linarith)
  have hD1_1 : 1 ≤ D₁ := Nat.le_floor (by linarith)
  have hD12 : D₁ ≤ D₂ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
  have hG_half : (X : ℝ) ^ ((6 : ℝ) / 100) / 2 ≤ (G : ℝ) := by
    have hfl : (X : ℝ) ^ ((6 : ℝ) / 100) - 1 < (G : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hL_half : (X : ℝ) ^ ((48 : ℝ) / 100) / 2 ≤ (L : ℝ) := by
    have hfl : (X : ℝ) ^ ((48 : ℝ) / 100) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have h2L_lt : 2 * L < boxK X := by
    have hK_ge : (X : ℝ) ^ ((50 : ℝ) / 100) / 8 ≤ (boxK X : ℝ) := by
      unfold boxK
      have hsq : Real.sqrt (X : ℝ) - 1 ≤ (Nat.sqrt X : ℝ) := by
        have hlt : X < (Nat.sqrt X + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt X
        have hltR : (X : ℝ) < ((Nat.sqrt X : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
        have hs := Real.sqrt_lt_sqrt hXpos.le hltR
        rw [Real.sqrt_sq (by positivity)] at hs; linarith
      have hm := Nat.div_add_mod (Nat.sqrt X) 4
      have hlt := Nat.mod_lt (Nat.sqrt X) (by norm_num : 0 < 4)
      have hmR : 4 * ((Nat.sqrt X / 4 : ℕ) : ℝ) + ((Nat.sqrt X % 4 : ℕ) : ℝ) = (Nat.sqrt X : ℝ) := by
        exact_mod_cast hm
      have hltR : ((Nat.sqrt X % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : Nat.sqrt X % 4 ≤ 3)
      have hX50 : (X : ℝ) ^ ((50 : ℝ) / 100) = Real.sqrt (X : ℝ) := by
        rw [Real.sqrt_eq_rpow]; congr 1; norm_num
      have hX_big : (100 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hXpos.le]; exact_mod_cast (by omega : 10000 ≤ X)
      rw [hX50]; linarith
    have hL_le : (L : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hgap : (100 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 100) := by simpa using h3 X hX3
    have hmul : (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((2 : ℝ) / 100) = (X : ℝ) ^ ((50 : ℝ) / 100) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    have hltR : ((2 * L : ℕ) : ℝ) < (boxK X : ℝ) := by
      push_cast
      have h100 : 100 * (X : ℝ) ^ ((48 : ℝ) / 100) ≤ (X : ℝ) ^ ((50 : ℝ) / 100) := by
        rw [← hmul]; nlinarith [Real.rpow_nonneg hXpos.le ((48 : ℝ) / 100)]
      have hpos48 : (0 : ℝ) < (X : ℝ) ^ ((48 : ℝ) / 100) := Real.rpow_pos_of_pos hXpos _
      linarith
    exact_mod_cast hltR
  have hG_le : G ≤ boxP2 X := by
    have hP2_ge : (X : ℝ) ^ ((25 : ℝ) / 100) / 4 ≤ (boxP2 X : ℝ) := by
      unfold boxP2
      have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 4))
      have hm := Nat.div_add_mod (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 2
      have hlt := Nat.mod_lt (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) (by norm_num : 0 < 2)
      have hmR : 2 * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) +
          ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 2 : ℕ) : ℝ) =
          (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast hm
      have hltR : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 2 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast (by omega : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 2 ≤ 1)
      have h25 : (X : ℝ) ^ ((25 : ℝ) / 100) = (X : ℝ) ^ ((1 : ℝ) / 4) := by congr 1; norm_num
      have hbig : (100 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        have h4' : (100 : ℝ) ≤ (X : ℝ) ^ ((19 : ℝ) / 100) := by simpa using h4 X hX4
        exact h4'.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
      rw [h25]; linarith
    have hG_leR : (G : ℝ) ≤ (X : ℝ) ^ ((6 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hgap : (100 : ℝ) ≤ (X : ℝ) ^ ((19 : ℝ) / 100) := by simpa using h4 X hX4
    have hmul : (X : ℝ) ^ ((6 : ℝ) / 100) * (X : ℝ) ^ ((19 : ℝ) / 100) = (X : ℝ) ^ ((25 : ℝ) / 100) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    have hleR : (G : ℝ) ≤ (boxP2 X : ℝ) := by
      have h100 : 100 * (X : ℝ) ^ ((6 : ℝ) / 100) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) := by
        rw [← hmul]; nlinarith [Real.rpow_nonneg hXpos.le ((6 : ℝ) / 100)]
      linarith
    exact_mod_cast hleR
  have hD1_50 : (X : ℝ) ^ ((50 : ℝ) / 100) ≤ (D₁ : ℝ) := by
    have hfl : (X : ℝ) ^ ((51 : ℝ) / 100) - 1 < (D₁ : ℝ) := Nat.sub_one_lt_floor _
    have hgap : (1000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
      have h2' := h2 X hX2
      have hlog : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith [Real.log_nonneg hX1R]
      have hpow : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 5 := one_le_pow₀ hlog
      nlinarith
    have hmul : (X : ℝ) ^ ((50 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100) = (X : ℝ) ^ ((51 : ℝ) / 100) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    have h50 : (1 : ℝ) ≤ (X : ℝ) ^ ((50 : ℝ) / 100) := Real.one_le_rpow hX1R (by norm_num)
    nlinarith
  exact ⟨hD1_1, hD12, hL1, hL_half, h2L_lt, hG1, hG_half, hG_le, hD1_50, h2 X hX2⟩

set_option maxHeartbeats 600000 in
private lemma dyadic_typeI_54_block {X z₀ D₀ L G : ℕ}
    (hX100 : 100000 ≤ X) (hD0_1 : 1 ≤ D₀) (hL1 : 1 ≤ L) (h2L_lt : 2 * L < boxK X)
    (hG1 : 1 ≤ G) (hG_le : G ≤ boxP2 X)
    (hL_half : (X : ℝ) ^ ((48 : ℝ) / 100) / 2 ≤ (L : ℝ))
    (hL_le48 : (L : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100))
    (hG_half : (X : ℝ) ^ ((6 : ℝ) / 100) / 2 ≤ (G : ℝ))
    (hG_le6 : (G : ℝ) ≤ (X : ℝ) ^ ((6 : ℝ) / 100))
    (hD0_ge50 : (X : ℝ) ^ ((50 : ℝ) / 100) ≤ (D₀ : ℝ))
    (hD0_le54 : (D₀ : ℝ) ≤ (X : ℝ) ^ ((54 : ℝ) / 100))
    (h2D0_leX : 2 * D₀ ≤ X) :
    (∑ d ∈ (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d),
      |(copRoughCount X z₀ d : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
          (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ)|) ≤
      200000 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith [Real.log_nonneg hX1R]
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) := by
    unfold boxP2
    have h1 : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) ≤
        (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast Nat.div_le_self _ 2
    have h2 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Nat.floor_le (by positivity)
    rw [show ((25 : ℝ) / 100) = ((1 : ℝ) / 4) by norm_num]
    exact h1.trans h2
  have hcard_le : ((boxRoughs X z₀).card : ℝ) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) := by
    have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := fun b hb => by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      exact Finset.mem_Icc.mpr ⟨by have := (box_params_ge hX100).1; omega, h1.2⟩
    have hc : (boxRoughs X z₀).card ≤ boxP2 X :=
      (Finset.card_le_card hsub).trans (by simp)
    exact (by exact_mod_cast hc : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ)).trans hP2_le
  have hdy := dyadic_boxRoughCount_coprime_typeI_bound (X := X) (z₀ := z₀) (D₀ := D₀) (L := L) (G := G)
    hX100 hD0_1 hL1 h2L_lt hG1 hG_le
  dsimp only at hdy
  have hlog2D_le : Real.log ((2 * D₀ : ℕ) : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 := by
    have hleR : ((2 * D₀ : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2D0_leX
    linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * D₀)) hleR]
  have hN_le50 : (((boxP2 X) ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((50 : ℝ) / 100) := by
    push_cast
    have hsq : ((X : ℝ) ^ ((25 : ℝ) / 100)) ^ 2 = (X : ℝ) ^ ((50 : ℝ) / 100) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hP2_le 2
  have hH0_le : ((max 1 (D₀ / L) : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((6 : ℝ) / 100) := by
    have h1 : (1 : ℝ) ≤ 2 * (X : ℝ) ^ ((6 : ℝ) / 100) := by
      have := Real.one_le_rpow hX1R (by norm_num : (0 : ℝ) ≤ 6 / 100); linarith
    have h2 : ((D₀ / L : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((6 : ℝ) / 100) := by
      have hdiv : ((D₀ / L : ℕ) : ℝ) ≤ (D₀ : ℝ) / (L : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < L))]
        exact_mod_cast Nat.div_mul_le_self D₀ L
      calc ((D₀ / L : ℕ) : ℝ) ≤ (D₀ : ℝ) / (L : ℝ) := hdiv
        _ ≤ (X : ℝ) ^ ((54 : ℝ) / 100) / ((X : ℝ) ^ ((48 : ℝ) / 100) / 2) :=
            div_le_div₀ (by positivity) hD0_le54 (by positivity) hL_half
        _ = 2 * ((X : ℝ) ^ ((54 : ℝ) / 100) / (X : ℝ) ^ ((48 : ℝ) / 100)) := by ring
        _ = 2 * (X : ℝ) ^ ((6 : ℝ) / 100) := by rw [← Real.rpow_sub hXpos]; congr 2; norm_num
    rw [Nat.cast_max, Nat.cast_one]; exact max_le h1 h2
  have hT1 : 4 * (L : ℝ) * ((boxRoughs X z₀).card : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) ≤
      4 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 := by
    have hadd : (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) = (X : ℝ) ^ ((73 : ℝ) / 100) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    have hlog13 : Real.log ((2 * D₀ : ℕ) : ℝ) + 1 ≤ (Real.log (X : ℝ) + 1) ^ 3 :=
      hlog2D_le.trans (le_self_pow₀ hlogX_ge1 (by norm_num))
    calc 4 * (L : ℝ) * ((boxRoughs X z₀).card : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1)
        ≤ 4 * (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 := by gcongr
      _ = 4 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 := by rw [← hadd]; ring
  have hT3 : 50 * (D₀ : ℝ) * (boxP2 X : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) ^ 3 / (G : ℝ) ≤
      100 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 := by
    have hexp : (X : ℝ) ^ ((54 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) / (X : ℝ) ^ ((6 : ℝ) / 100) =
        (X : ℝ) ^ ((73 : ℝ) / 100) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]; congr 1; norm_num
    calc 50 * (D₀ : ℝ) * (boxP2 X : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) ^ 3 / (G : ℝ)
        ≤ 50 * (X : ℝ) ^ ((54 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 /
            ((X : ℝ) ^ ((6 : ℝ) / 100) / 2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hG_half; gcongr
      _ = 100 * ((X : ℝ) ^ ((54 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) / (X : ℝ) ^ ((6 : ℝ) / 100)) *
            (Real.log (X : ℝ) + 1) ^ 3 := by ring
      _ = 100 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 := by rw [hexp]
  have hT2 : 8000 * Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) * Real.sqrt (G : ℝ) *
        (1 + (((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ)) + Real.sqrt (D₀ : ℝ)) *
        (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) ^ 3 ≤
      192000 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 := by
    have hsqA : Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) * Real.sqrt (G : ℝ) ≤
        2 * (X : ℝ) ^ ((425 : ℝ) / 1000) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hmul : (D₀ : ℝ) * (2 * (boxP2 X : ℝ)) * (G : ℝ) ≤ 4 * (X : ℝ) ^ ((85 : ℝ) / 100) := by
        have he : (X : ℝ) ^ ((54 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) * (X : ℝ) ^ ((6 : ℝ) / 100) =
            (X : ℝ) ^ ((85 : ℝ) / 100) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
        calc (D₀ : ℝ) * (2 * (boxP2 X : ℝ)) * (G : ℝ)
            ≤ (X : ℝ) ^ ((54 : ℝ) / 100) * (2 * (X : ℝ) ^ ((25 : ℝ) / 100)) * (X : ℝ) ^ ((6 : ℝ) / 100) := by gcongr
          _ = 2 * ((X : ℝ) ^ ((54 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) * (X : ℝ) ^ ((6 : ℝ) / 100)) := by ring
          _ ≤ 4 * (X : ℝ) ^ ((85 : ℝ) / 100) := by rw [he]; linarith [Real.rpow_nonneg hXpos.le ((85 : ℝ) / 100)]
      calc Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ)) * (G : ℝ))
          ≤ Real.sqrt (4 * (X : ℝ) ^ ((85 : ℝ) / 100)) := Real.sqrt_le_sqrt hmul
        _ = 2 * (X : ℝ) ^ ((425 : ℝ) / 1000) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; congr 2; norm_num
    have hfacB : 1 + (((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ) / (D₀ : ℝ) ≤
        3 * (X : ℝ) ^ ((2 : ℝ) / 100) := by
      have hND : (((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ) / (D₀ : ℝ) ≤
          2 * (X : ℝ) ^ ((2 : ℝ) / 100) := by
        by_cases hcase : D₀ / L ≤ 1
        · have hmax1 : ((max 1 (D₀ / L) : ℕ) : ℝ) = 1 := by exact_mod_cast max_eq_left hcase
          rw [hmax1, mul_one]
          have hle1 : (((boxP2 X) ^ 2 : ℕ) : ℝ) / (D₀ : ℝ) ≤ 1 :=
            (div_le_one (by exact_mod_cast (by omega : 0 < D₀))).mpr (hN_le50.trans hD0_ge50)
          have hX2_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 100) := Real.one_le_rpow hX1R (by norm_num)
          linarith
        · have hmax2 : ((max 1 (D₀ / L) : ℕ) : ℝ) = ((D₀ / L : ℕ) : ℝ) := by
            exact_mod_cast max_eq_right (by omega : 1 ≤ D₀ / L)
          rw [hmax2]
          have hdiv_le : ((D₀ / L : ℕ) : ℝ) / (D₀ : ℝ) ≤ 1 / (L : ℝ) := by
            rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < D₀)) (by exact_mod_cast (by omega : 0 < L)), one_mul]
            exact_mod_cast Nat.div_mul_le_self D₀ L
          calc (((boxP2 X) ^ 2 : ℕ) : ℝ) * ((D₀ / L : ℕ) : ℝ) / (D₀ : ℝ)
              = (((boxP2 X) ^ 2 : ℕ) : ℝ) * (((D₀ / L : ℕ) : ℝ) / (D₀ : ℝ)) := by ring
            _ ≤ (X : ℝ) ^ ((50 : ℝ) / 100) * (1 / (L : ℝ)) :=
                mul_le_mul hN_le50 hdiv_le (by positivity) (by positivity)
            _ ≤ (X : ℝ) ^ ((50 : ℝ) / 100) * (1 / ((X : ℝ) ^ ((48 : ℝ) / 100) / 2)) := by gcongr
            _ = 2 * ((X : ℝ) ^ ((50 : ℝ) / 100) / (X : ℝ) ^ ((48 : ℝ) / 100)) := by ring
            _ = 2 * (X : ℝ) ^ ((2 : ℝ) / 100) := by rw [← Real.rpow_sub hXpos]; congr 2; norm_num
      have hX2_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 100) := Real.one_le_rpow hX1R (by norm_num)
      linarith
    have hfacC : Real.sqrt ((((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ)) + Real.sqrt (D₀ : ℝ) ≤
        4 * (X : ℝ) ^ ((28 : ℝ) / 100) := by
      have hC1 : Real.sqrt ((((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ)) ≤
          2 * (X : ℝ) ^ ((28 : ℝ) / 100) := by
        have hm : (((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ ((56 : ℝ) / 100) := by
          have he : (X : ℝ) ^ ((50 : ℝ) / 100) * (X : ℝ) ^ ((6 : ℝ) / 100) = (X : ℝ) ^ ((56 : ℝ) / 100) := by
            rw [← Real.rpow_add hXpos]; congr 1; norm_num
          calc (((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ)
              ≤ (X : ℝ) ^ ((50 : ℝ) / 100) * (2 * (X : ℝ) ^ ((6 : ℝ) / 100)) :=
                mul_le_mul hN_le50 hH0_le (by positivity) (by positivity)
            _ = 2 * (X : ℝ) ^ ((56 : ℝ) / 100) := by rw [← he]; ring
            _ ≤ 4 * (X : ℝ) ^ ((56 : ℝ) / 100) := by linarith [Real.rpow_nonneg hXpos.le ((56 : ℝ) / 100)]
        calc Real.sqrt ((((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ))
            ≤ Real.sqrt (4 * (X : ℝ) ^ ((56 : ℝ) / 100)) := Real.sqrt_le_sqrt hm
          _ = 2 * (X : ℝ) ^ ((28 : ℝ) / 100) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
                Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; congr 2; norm_num
      have hC2 : Real.sqrt (D₀ : ℝ) ≤ (X : ℝ) ^ ((28 : ℝ) / 100) := by
        calc Real.sqrt (D₀ : ℝ) ≤ Real.sqrt ((X : ℝ) ^ ((54 : ℝ) / 100)) := Real.sqrt_le_sqrt hD0_le54
          _ = (X : ℝ) ^ ((27 : ℝ) / 100) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
          _ ≤ (X : ℝ) ^ ((28 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      linarith [Real.rpow_nonneg hXpos.le ((28 : ℝ) / 100)]
    have hexp725 : (X : ℝ) ^ ((425 : ℝ) / 1000) * (X : ℝ) ^ ((2 : ℝ) / 100) * (X : ℝ) ^ ((28 : ℝ) / 100) ≤
        (X : ℝ) ^ ((73 : ℝ) / 100) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
    calc 8000 * Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) * Real.sqrt (G : ℝ) *
          (1 + (((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ) / (D₀ : ℝ)) *
          (Real.sqrt ((((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ)) + Real.sqrt (D₀ : ℝ)) *
          (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) ^ 3
        = 8000 * (Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) * Real.sqrt (G : ℝ)) *
          (1 + (((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ) / (D₀ : ℝ)) *
          (Real.sqrt ((((boxP2 X) ^ 2 : ℕ) : ℝ) * ((max 1 (D₀ / L) : ℕ) : ℝ)) + Real.sqrt (D₀ : ℝ)) *
          (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) ^ 3 := by ring
      _ ≤ 8000 * (2 * (X : ℝ) ^ ((425 : ℝ) / 1000)) * (3 * (X : ℝ) ^ ((2 : ℝ) / 100)) *
          (4 * (X : ℝ) ^ ((28 : ℝ) / 100)) * (Real.log (X : ℝ) + 1) ^ 3 := by gcongr
      _ = 192000 * ((X : ℝ) ^ ((425 : ℝ) / 1000) * (X : ℝ) ^ ((2 : ℝ) / 100) * (X : ℝ) ^ ((28 : ℝ) / 100)) *
          (Real.log (X : ℝ) + 1) ^ 3 := by ring
      _ ≤ 192000 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 := by gcongr
  have hnn : 0 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 := by positivity
  linarith [hdy, hT1, hT2, hT3]

set_option maxHeartbeats 600000 in
/-- Extended Type I level of distribution `theta = 54/100` for `copRoughCount X z₀`:
    summed remainder over `oddSqfModuli D` for all `1 <= D <= floor(X^(54/100))`
    is at most `2 * X^(74/100)` for all sufficiently large `X`. -/
theorem boxRoughCount_coprime_typeI_54 :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      ∀ D : ℕ, 1 ≤ D → D ≤ Nat.floor ((X : ℝ) ^ ((54 : ℝ) / 100)) →
        (∑ d ∈ oddSqfModuli D,
          |(copRoughCount X z₀ d : ℝ) -
            ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
              (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ)|) ≤
        2 * (X : ℝ) ^ ((74 : ℝ) / 100) := by
  obtain ⟨X₁, hX₁, hext⟩ := boxRoughCount_coprime_typeI_extended
  obtain ⟨X₂, hX₂, hpar⟩ := eventually_typeI_54_params
  refine ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  intro D hD hD_le
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hX100 : 100000 ≤ X := le_trans hX₁ hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith [Real.log_nonneg hX1R]
  rcases hpar X hX2 with ⟨hD1_1, hD12, hL1, hL_half, h2L_lt, hG1, hG_half, hG_le, hD1_50, hlog5⟩
  set D₁ := Nat.floor ((X : ℝ) ^ ((51 : ℝ) / 100))
  set L := Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100))
  set G := Nat.floor ((X : ℝ) ^ ((6 : ℝ) / 100))
  set f : ℕ → ℝ := fun d =>
    |(copRoughCount X z₀ d : ℝ) -
      ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
        (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ)|
  have hf_nn : ∀ d, 0 ≤ f d := fun d => abs_nonneg _
  by_cases hle1 : D ≤ D₁
  · have h := hext X hX1 D hD hle1
    have hnn : (0 : ℝ) ≤ (X : ℝ) ^ ((74 : ℝ) / 100) := by positivity
    linarith
  · push Not at hle1
    set Jset := (Finset.range (Nat.log 2 D + 1)).filter (fun j => 2 ^ j * D₁ ≤ D)
    have hsplit : oddSqfModuli D ⊆ oddSqfModuli D₁ ∪
        (Jset.biUnion fun j => (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d)) := by
      intro d hd
      have hdm := mem_oddSqfModuli_iff.mp hd
      by_cases hd1 : d ≤ D₁
      · exact Finset.mem_union_left _ (mem_oddSqfModuli_iff.mpr ⟨hdm.1, hd1, hdm.2.2.1, hdm.2.2.2⟩)
      · refine Finset.mem_union_right _ ?_
        have hd_leD : d ≤ D := hdm.2.1
        set q := d / D₁
        have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
        set j := Nat.log 2 q
        have hq_leD : q ≤ D := (Nat.div_le_self d D₁).trans hd_leD
        have hj_lt : j < Nat.log 2 D + 1 := Nat.lt_succ_of_le (Nat.log_mono_right hq_leD)
        have hlo : 2 ^ j * D₁ ≤ d :=
          (Nat.mul_le_mul_right D₁ (Nat.pow_log_le_self 2 (by omega))).trans (Nat.div_mul_le_self d D₁)
        have hhi : d ≤ 2 * (2 ^ j * D₁) := by
          have hlt_pow : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
          have hdm2 : d < (q + 1) * D₁ := by
            have h1 : D₁ * q + d % D₁ = d := Nat.div_add_mod d D₁
            have h2 : d % D₁ < D₁ := Nat.mod_lt d (by omega : 0 < D₁)
            have h3 : (q + 1) * D₁ = D₁ * q + D₁ := by ring
            omega
          have hmul : (q + 1) * D₁ ≤ 2 ^ (j + 1) * D₁ := Nat.mul_le_mul_right D₁ hlt_pow
          have h2pow : 2 ^ (j + 1) * D₁ = 2 * (2 ^ j * D₁) := by rw [pow_succ']; ring
          omega
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hlo.trans hd_leD⟩,
          Finset.mem_filter.mpr ⟨mem_oddSqfModuli_iff.mpr ⟨hdm.1, hhi, hdm.2.2.1, hdm.2.2.2⟩, hlo⟩⟩
    have hsum_le : (∑ d ∈ oddSqfModuli D, f d) ≤
        (∑ d ∈ oddSqfModuli D₁, f d) +
        ∑ j ∈ Jset, ∑ d ∈ (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d), f d := by
      have h1 : (∑ d ∈ oddSqfModuli D, f d) ≤
          ∑ d ∈ oddSqfModuli D₁ ∪
            (Jset.biUnion fun j => (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d)), f d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => hf_nn _)
      have h2 : (∑ d ∈ oddSqfModuli D₁ ∪
            (Jset.biUnion fun j => (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d)), f d) ≤
          (∑ d ∈ oddSqfModuli D₁, f d) +
          ∑ d ∈ (Jset.biUnion fun j => (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d)), f d := by
        have hu := Finset.sum_union_inter (s₁ := oddSqfModuli D₁)
          (s₂ := Jset.biUnion fun j => (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d)) (f := f)
        have hnn : 0 ≤ ∑ d ∈ oddSqfModuli D₁ ∩
            (Jset.biUnion fun j => (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d)), f d :=
          Finset.sum_nonneg fun _ _ => hf_nn _
        linarith
      have h3 : (∑ d ∈ (Jset.biUnion fun j => (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d)), f d) ≤
          ∑ j ∈ Jset, ∑ d ∈ (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d), f d := by
        let g : ℕ → Finset ℕ := fun j => (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d)
        change (∑ d ∈ Jset.biUnion g, f d) ≤ ∑ j ∈ Jset, ∑ d ∈ g j, f d
        induction Jset using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
          have hnn : 0 ≤ ∑ d ∈ g a ∩ s.biUnion g, f d := Finset.sum_nonneg fun _ _ => hf_nn _
          linarith
      linarith
    have hbase : (∑ d ∈ oddSqfModuli D₁, f d) ≤ (X : ℝ) ^ ((74 : ℝ) / 100) := hext X hX1 D₁ hD1_1 le_rfl
    have hL_le48 : (L : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hG_le6 : (G : ℝ) ≤ (X : ℝ) ^ ((6 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hdyad_j : ∀ j ∈ Jset,
        (∑ d ∈ (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d), f d) ≤
          200000 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 := by
      intro j hj
      set D₀ := 2 ^ j * D₁
      have hD0_leD : D₀ ≤ D := (Finset.mem_filter.mp hj).2
      have hD0_1 : 1 ≤ D₀ := Nat.mul_pos (Nat.one_le_pow j 2 (by norm_num)) hD1_1
      have hD0_geD1 : D₁ ≤ D₀ := Nat.le_mul_of_pos_left D₁ (Nat.one_le_pow j 2 (by norm_num))
      have hD0_ge50 : (X : ℝ) ^ ((50 : ℝ) / 100) ≤ (D₀ : ℝ) := hD1_50.trans (by exact_mod_cast hD0_geD1)
      have hD0_le54 : (D₀ : ℝ) ≤ (X : ℝ) ^ ((54 : ℝ) / 100) :=
        (by exact_mod_cast hD0_leD.trans hD_le : (D₀ : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((54 : ℝ) / 100)) : ℝ)).trans
          (Nat.floor_le (by positivity))
      have h2D0_leX : 2 * D₀ ≤ X := by
        have hX54 : (X : ℝ) ^ ((54 : ℝ) / 100) * 2 ≤ (X : ℝ) := by
          have h1 : (X : ℝ) ^ ((54 : ℝ) / 100) * (X : ℝ) ^ ((46 : ℝ) / 100) = (X : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
          have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100) := by
            have h1000 : (1000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
              have hpow : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 5 := one_le_pow₀ hlogX_ge1
              nlinarith
            exact (by linarith : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100)).trans
              (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
          nlinarith [Real.rpow_nonneg hXpos.le ((54 : ℝ) / 100)]
        have : ((2 * D₀ : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact dyadic_typeI_54_block hX100 hD0_1 hL1 h2L_lt hG1 hG_le hL_half hL_le48 hG_half hG_le6
        hD0_ge50 hD0_le54 h2D0_leX
    have hcard_j : (Jset.card : ℝ) ≤ 2 * (Real.log (X : ℝ) + 1) := by
      have hc : Jset.card ≤ Nat.log 2 X + 1 := by
        have hDX : D ≤ X := by
          have h54 : (X : ℝ) ^ ((54 : ℝ) / 100) ≤ (X : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num : (54 : ℝ) / 100 ≤ 1)
          have hDR : (D : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((54 : ℝ) / 100)) : ℝ) := by exact_mod_cast hD_le
          have : (D : ℝ) ≤ (X : ℝ) := hDR.trans ((Nat.floor_le (by positivity)).trans h54)
          exact_mod_cast this
        exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact Nat.add_le_add_right (Nat.log_mono_right hDX) 1)
      have hlog2 : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
        have h2pow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hle := Real.log_le_log (by positivity) h2pow
        rw [Real.log_pow] at hle
        have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
      have hcR : (Jset.card : ℝ) ≤ (Nat.log 2 X : ℝ) + 1 := by exact_mod_cast hc
      linarith
    have hdyad_sum : (∑ j ∈ Jset, ∑ d ∈ (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d), f d) ≤
        (X : ℝ) ^ ((74 : ℝ) / 100) := by
      calc _ ≤ ∑ _j ∈ Jset, (200000 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3) :=
              Finset.sum_le_sum hdyad_j
        _ = (Jset.card : ℝ) * (200000 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (Real.log (X : ℝ) + 1)) * (200000 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3) := by
              gcongr
        _ = (400000 * (Real.log (X : ℝ) + 1) ^ 4) * (X : ℝ) ^ ((73 : ℝ) / 100) := by ring
        _ ≤ (1000000 * (Real.log (X : ℝ) + 1) ^ 5) * (X : ℝ) ^ ((73 : ℝ) / 100) := by
              have h45 : (Real.log (X : ℝ) + 1) ^ 4 ≤ (Real.log (X : ℝ) + 1) ^ 5 :=
                pow_le_pow_right₀ hlogX_ge1 (by norm_num)
              have hnn : 0 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) := by positivity
              have h4nn : 0 ≤ (Real.log (X : ℝ) + 1) ^ 4 := by positivity
              nlinarith
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 100) * (X : ℝ) ^ ((73 : ℝ) / 100) := by gcongr
        _ = (X : ℝ) ^ ((74 : ℝ) / 100) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
    linarith [hsum_le, hbase, hdyad_sum]

/-! ## Section 2: Exact Totient and `sqRoots (2 * q) lam₂ / φ(2 * q)` Factorization -/

/-- Exact Euler-totient reciprocal expansion:
for every `m ≥ 1`, `1 / φ(m) = (1 / m) * ∑_{g ∣ m, μ²(g) = 1} 1 / φ(g)`. -/
lemma div_totient_eq_inv_mul_sum_sqf {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / (Nat.totient m : ℝ) =
      (1 / (m : ℝ)) * ∑ g ∈ m.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ) := by
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [eq_comm, one_div, one_div, inv_mul_eq_iff_eq_mul₀ hm_posR.ne', ← div_eq_mul_inv]
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have h1 : ({1} : Finset ℕ).filter Squarefree = {1} := by simp
      simp [Nat.divisors_one, h1]
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      set k := n.factorization p
      have hk1 : 1 ≤ k := (hp.dvd_iff_one_le_factorization (by omega)).mp (Nat.minFac_dvd n)
      set m' := n / p ^ k
      have hn_eq : n = p ^ k * m' := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hm'_pos : 1 ≤ m' := Nat.ordCompl_pos p (by omega)
      have hndvd : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp (by omega)
      have hcop_pm' : Nat.Coprime p m' := hp.coprime_iff_not_dvd.mpr hndvd
      have hcop_pk : Nat.Coprime (p ^ k) m' := hcop_pm'.pow_left k
      have hm'_lt : m' < n := by
        have hpk_ge2 : 2 ≤ p ^ k := le_trans hp.two_le (by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1)
        nlinarith
      have hih := ih m' hm'_lt hm'_pos (by exact_mod_cast hm'_pos)
      have hdiv_split : (n.divisors.filter Squarefree) =
          (m'.divisors.filter Squarefree) ∪ ((m'.divisors.filter Squarefree).image (fun g => p * g)) := by
        ext g
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨hg_dvd, _⟩, hgsqf⟩
          by_cases hpg : p ∣ g
          · rcases hpg with ⟨g', rfl⟩
            refine Or.inr ⟨g', ⟨⟨?_, by omega⟩, hgsqf.squarefree_of_dvd (dvd_mul_left g' p)⟩, rfl⟩
            have hnot_p : ¬ p ∣ g' := fun h => by
              rcases h with ⟨t, rfl⟩
              exact hp.not_isUnit (hgsqf p ⟨t, by ring⟩)
            have hcop_pkg' : Nat.Coprime (p ^ k) g' := (hp.coprime_iff_not_dvd.mpr hnot_p).pow_left k
            rw [hn_eq] at hg_dvd
            exact hcop_pkg'.symm.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left g' p) hg_dvd)
          · refine Or.inl ⟨⟨?_, by omega⟩, hgsqf⟩
            have hcop_pg : Nat.Coprime (p ^ k) g := (hp.coprime_iff_not_dvd.mpr hpg).pow_left k
            rw [hn_eq] at hg_dvd
            exact hcop_pg.symm.dvd_of_dvd_mul_left hg_dvd
        · rintro (⟨⟨hg_dvd, _⟩, hgsqf⟩ | ⟨g', ⟨⟨hg'_dvd, _⟩, hg'sqf⟩, rfl⟩)
          · exact ⟨⟨hn_eq ▸ dvd_mul_of_dvd_right hg_dvd _, by omega⟩, hgsqf⟩
          · refine ⟨⟨?_, by omega⟩, ?_⟩
            · rw [hn_eq]; exact mul_dvd_mul (dvd_pow_self p (by omega)) hg'_dvd
            · exact (Nat.squarefree_mul (hcop_pm'.coprime_dvd_right hg'_dvd)).mpr ⟨hp.squarefree, hg'sqf⟩
      have hdisj : Disjoint (m'.divisors.filter Squarefree) ((m'.divisors.filter Squarefree).image (fun g => p * g)) := by
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        rcases Finset.mem_image.mp hg2 with ⟨g', _, rfl⟩
        exact hndvd (dvd_trans (dvd_mul_right p g') (Nat.mem_divisors.mp (Finset.mem_filter.mp hg1).1).1)
      have hinj : Set.InjOn (fun g => p * g) (m'.divisors.filter Squarefree) :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
      rw [hdiv_split, Finset.sum_union hdisj, Finset.sum_image hinj]
      have himg : (∑ g ∈ m'.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient (p * g) : ℝ)) =
          ((1 : ℝ) / (Nat.totient p : ℝ)) * ∑ g ∈ m'.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hcop_pg : Nat.Coprime p g := hcop_pm'.coprime_dvd_right (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
        rw [Nat.totient_mul hcop_pg, Nat.cast_mul]; ring
      rw [himg, add_comm, ← add_one_mul]
      have hphi_n : (Nat.totient n : ℝ) = (Nat.totient (p ^ k) : ℝ) * (Nat.totient m' : ℝ) := by
        rw [hn_eq, Nat.totient_mul hcop_pk, Nat.cast_mul]
      have hphi_pk : (Nat.totient (p ^ k) : ℝ) = ((p : ℝ) ^ (k - 1)) * ((p : ℝ) - 1) := by
        rw [Nat.totient_prime_pow hp (by omega)]
        push_cast [Nat.cast_sub hp.pos]; ring
      have hphi_p : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.totient_prime hp]; exact_mod_cast Nat.cast_sub hp.pos
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
        have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      have hpk_ne : (p : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hphim'_ne : (Nat.totient m' : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm'_pos).ne'
      have h1p : (1 : ℝ) + 1 / (Nat.totient p : ℝ) = (p : ℝ) / ((p : ℝ) - 1) := by
        rw [hphi_p]; field_simp [hp1_ne]; ring
      rw [add_comm ((1 : ℝ) / (Nat.totient p : ℝ)) 1, h1p, hih, hphi_n, hphi_pk, hn_eq]
      have hpk_eq : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hk1]
      push_cast; rw [hpk_eq]
      field_simp [hp1_ne, hpk_ne, hphim'_ne]

/-- **Exact Arithmetic Factorization of `sqRoots (2 * q) lam₂ / φ(2 * q)`** for primary primitive pairs:
combines `sqRoots_two_pow_card_eq_c8`, `sqRoots_odd_card_eq_sum_jacobi`, and `div_totient_eq_inv_mul_sum_sqf`. -/
theorem sqRoots_two_mul_div_totient_eq {M : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) :
    let q := (detIm w₁ w₂).natAbs
    let e := q.factorization 2
    let q_odd := q / 2 ^ e
    let lam₂ := canonicalLam2 w₁ w₂
    ((sqRoots (2 * q) lam₂).card : ℝ) / (Nat.totient (2 * q) : ℝ) =
      ((∑ z8 ∈ z8EvenOdd,
          (if imMod8Pred w₁ z8 then (1 : ℝ) else 0) * (if imMod8Pred w₂ z8 then (1 : ℝ) else 0)) / (q : ℝ)) *
      (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) *
      (∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (lam₂ : ℤ) d : ℝ)) := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  set e := q.factorization 2
  set q_odd := q / 2 ^ e
  set lam₂ := canonicalLam2 w₁ w₂
  have hsp := canonicalLam2_spec hw₁ hw₂ hdet
  dsimp only at hsp
  have hq_pos : 1 ≤ q := hsp.1
  have h2e_dvd : 2 ^ e ∣ q := Nat.ordProj_dvd q 2
  have hq_eq : q = 2 ^ e * q_odd := (Nat.mul_div_cancel' h2e_dvd).symm
  have h2q_eq : 2 * q = 2 ^ (e + 1) * q_odd := by rw [hq_eq, pow_succ']; ring
  have hq_odd_pos : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
  have hq_odd : Odd q_odd := by
    have hnd : ¬ 2 ∣ q_odd := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    rw [Nat.odd_iff]; omega
  have hcop2 : Nat.Coprime (2 ^ (e + 1)) q_odd := (Nat.coprime_two_left.2 hq_odd).pow_left (e + 1)
  have hcop_lam : Nat.Coprime lam₂ q_odd :=
    hsp.2.2.2.1.coprime_dvd_right ⟨2 ^ e, by rw [mul_comm]; exact hq_eq⟩
  have h2pow_pos : 1 ≤ 2 ^ (e + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hsq_card : ((sqRoots (2 * q) lam₂).card : ℝ) =
      ((sqRoots (2 ^ (e + 1)) lam₂).card : ℝ) * ((sqRoots q_odd lam₂).card : ℝ) := by
    rw [h2q_eq, sqRoots_mul_card h2pow_pos hq_odd_pos hcop2, Nat.cast_mul]
  have hphi_2q : (Nat.totient (2 * q) : ℝ) = ((2 ^ e : ℕ) : ℝ) * (Nat.totient q_odd : ℝ) := by
    rw [h2q_eq, Nat.totient_mul hcop2, Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  have h1 := sqRoots_two_pow_card_eq_c8 hw₁ hw₂ hdet
  dsimp only at h1
  have h2 := sqRoots_odd_card_eq_sum_jacobi hq_odd_pos hq_odd hcop_lam
  have h3 := div_totient_eq_inv_mul_sum_sqf hq_odd_pos
  have hqR : (q : ℝ) = ((2 ^ e : ℕ) : ℝ) * (q_odd : ℝ) := by exact_mod_cast hq_eq
  have h2e_ne : ((2 ^ e : ℕ) : ℝ) ≠ 0 := by positivity
  have hqodd_ne : (q_odd : ℝ) ≠ 0 := by exact_mod_cast (by omega : q_odd ≠ 0)
  have hphi_ne : (Nat.totient q_odd : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq_odd_pos).ne'
  rw [hsq_card, hphi_2q, h1, h2, hqR]
  set A := ∑ z ∈ z8EvenOdd, (if imMod8Pred w₁ z then (1 : ℝ) else 0) * (if imMod8Pred w₂ z then 1 else 0)
  set B := ∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (lam₂ : ℤ) d : ℝ)
  set G := ∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)
  have h3' : (1 : ℝ) / (Nat.totient q_odd : ℝ) = (1 / (q_odd : ℝ)) * G := h3
  calc A * B / (((2 ^ e : ℕ) : ℝ) * (Nat.totient q_odd : ℝ))
      = (A / ((2 ^ e : ℕ) : ℝ)) * ((1 : ℝ) / (Nat.totient q_odd : ℝ)) * B := by
        field_simp [h2e_ne, hphi_ne]
    _ = (A / ((2 ^ e : ℕ) : ℝ)) * ((1 / (q_odd : ℝ)) * G) * B := by rw [h3']
    _ = A / (((2 ^ e : ℕ) : ℝ) * (q_odd : ℝ)) * G * B := by
        field_simp [h2e_ne, hqodd_ne]

/-! ## Section 3: Uniform Pair Counting, Elementary Divisor Moments, and Tail Bounds -/

/-- Every `m ≥ 1` satisfies `m ≤ φ(m) * τ(m)` (elementary multiplicative inequality: `p / (p - 1) ≤ 2`). -/
lemma self_le_totient_mul_divisors {m : ℕ} (hm : 1 ≤ m) :
    m ≤ Nat.totient m * (Nat.divisors m).card := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [Nat.divisors_one]
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      set k := n.factorization p
      have hk1 : 1 ≤ k := (hp.dvd_iff_one_le_factorization (by omega)).mp (Nat.minFac_dvd n)
      set m' := n / p ^ k
      have hn_eq : n = p ^ k * m' := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hm'_pos : 1 ≤ m' := Nat.ordCompl_pos p (by omega)
      have hcop : Nat.Coprime (p ^ k) m' :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))).pow_left k
      have hpk_ge2 : 2 ≤ p ^ k := le_trans hp.two_le (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1)
      have hm'_lt : m' < n := by nlinarith
      have hih := ih m' hm'_lt hm'_pos
      have hpk_le : p ^ k ≤ Nat.totient (p ^ k) * (Nat.divisors (p ^ k)).card := by
        rw [Nat.totient_prime_pow hp (by omega), Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        have hp2 : 2 ≤ p := hp.two_le
        have hstep : p ≤ (p - 1) * (k + 1) := by
          have hk2 : 2 ≤ k + 1 := by omega
          calc p ≤ (p - 1) * 2 := by omega
            _ ≤ (p - 1) * (k + 1) := Nat.mul_le_mul_left _ hk2
        calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk1]
          _ ≤ p ^ (k - 1) * ((p - 1) * (k + 1)) := Nat.mul_le_mul_left _ hstep
          _ = p ^ (k - 1) * (p - 1) * (k + 1) := by ring
      have hdiv_ge : (Nat.divisors (p ^ k)).card * (Nat.divisors m').card ≤ (Nat.divisors n).card := by
        rw [← Finset.card_product]
        refine Finset.card_le_card_of_injOn (fun x => x.1 * x.2) ?_ ?_
        · intro x hx
          rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
          exact Nat.mem_divisors.mpr ⟨hn_eq ▸ mul_dvd_mul (Nat.mem_divisors.mp h1).1 (Nat.mem_divisors.mp h2).1, by omega⟩
        · intro x hx y hy heq
          rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
          rcases Finset.mem_product.mp hy with ⟨hy1, hy2⟩
          have hcop_xy1 : Nat.Coprime x.1 y.2 := (hcop.coprime_dvd_left (Nat.mem_divisors.mp hx1).1).coprime_dvd_right (Nat.mem_divisors.mp hy2).1
          have hcop_yx1 : Nat.Coprime y.1 x.2 := (hcop.coprime_dvd_left (Nat.mem_divisors.mp hy1).1).coprime_dvd_right (Nat.mem_divisors.mp hx2).1
          have hd1 : x.1 ∣ y.1 := hcop_xy1.dvd_of_dvd_mul_right ⟨x.2, by linarith⟩
          have hd2 : y.1 ∣ x.1 := hcop_yx1.dvd_of_dvd_mul_right ⟨y.2, by linarith⟩
          have heq1 : x.1 = y.1 := Nat.dvd_antisymm hd1 hd2
          have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx1).1 (by positivity)
          dsimp only at heq
          have heq2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (heq1 ▸ heq)
          exact Prod.ext heq1 heq2
      calc n = p ^ k * m' := hn_eq
        _ ≤ (Nat.totient (p ^ k) * (Nat.divisors (p ^ k)).card) * (Nat.totient m' * (Nat.divisors m').card) :=
            Nat.mul_le_mul hpk_le hih
        _ = (Nat.totient (p ^ k) * Nat.totient m') * ((Nat.divisors (p ^ k)).card * (Nat.divisors m').card) := by ring
        _ ≤ Nat.totient n * (Nat.divisors n).card := by
            rw [hn_eq, Nat.totient_mul hcop, ← hn_eq]
            exact Nat.mul_le_mul_left _ hdiv_ge

/-- Elementary divisor submultiplicativity: `τ(a * b) ≤ τ(a) * τ(b)`. -/
lemma card_divisors_mul_le (a b : ℕ) :
    (Nat.divisors (a * b)).card ≤ (Nat.divisors a).card * (Nat.divisors b).card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : Nat.divisors (a * b) ⊆ (Nat.divisors a ×ˢ Nat.divisors b).image (fun p => p.1 * p.2) := by
    intro d hd
    rcases Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1 with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    exact Finset.mem_image.mpr ⟨(d₁, d₂),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁, ha⟩, Nat.mem_divisors.mpr ⟨hd₂, hb⟩⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))

/-- Elementary recursive harmonic divisor moments:
for all `k : ℕ` and `N ≥ 1`, `∑_{n ∈ Icc 1 N} τ(n)^k / n ≤ (Real.log N + 1)^(2^k)`. -/
theorem sum_divisors_pow_div_le (k N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (((Nat.divisors n).card : ℝ) ^ k) / (n : ℝ)) ≤
      (Real.log (N : ℝ) + 1) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, pow_one]
    exact harmonic_sum_le_log_add_one hN
  | succ k ih =>
    have hsplit : ∀ n ∈ Finset.Icc 1 N,
        (((Nat.divisors n).card : ℝ) ^ (k + 1)) / (n : ℝ) ≤
        ∑ d ∈ Nat.divisors n,
          ((((Nat.divisors d).card : ℝ) ^ k) / (d : ℝ)) *
          ((((Nat.divisors (n / d)).card : ℝ) ^ k) / ((n / d : ℕ) : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hcard_eq : (((Nat.divisors n).card : ℝ) ^ (k + 1)) / (n : ℝ) =
          ∑ _d ∈ Nat.divisors n, (((Nat.divisors n).card : ℝ) ^ k) / (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_succ']; ring
      rw [hcard_eq]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
      have htau_nat : (Nat.divisors n).card ≤ (Nat.divisors d).card * (Nat.divisors (n / d)).card := by
        have h := card_divisors_mul_le d (n / d)
        rwa [← hn_eq] at h
      have htau : ((Nat.divisors n).card : ℝ) ≤
          ((Nat.divisors d).card : ℝ) * ((Nat.divisors (n / d)).card : ℝ) := by exact_mod_cast htau_nat
      have hpow : ((Nat.divisors n).card : ℝ) ^ k ≤
          ((Nat.divisors d).card : ℝ) ^ k * ((Nat.divisors (n / d)).card : ℝ) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) htau k
      have hnR : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by exact_mod_cast hn_eq
      rw [hnR, div_mul_div_comm]
      exact div_le_div_of_nonneg_right hpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hS : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Nat.divisors n,
          ((((Nat.divisors d).card : ℝ) ^ k) / (d : ℝ)) *
          ((((Nat.divisors (n / d)).card : ℝ) ^ k) / ((n / d : ℕ) : ℝ))) ≤
        (∑ d ∈ Finset.Icc 1 N, (((Nat.divisors d).card : ℝ) ^ k) / (d : ℝ)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let f : ℕ × ℕ → ℝ := fun q =>
        ((((Nat.divisors q.1).card : ℝ) ^ k) / (q.1 : ℝ)) *
        ((((Nat.divisors q.2).card : ℝ) ^ k) / (q.2 : ℝ))
      let φ : (Sigma fun _ : ℕ => ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
      have hsig : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Nat.divisors n,
            ((((Nat.divisors d).card : ℝ) ^ k) / (d : ℝ)) *
            ((((Nat.divisors (n / d)).card : ℝ) ^ k) / ((n / d : ℕ) : ℝ))) =
          ∑ p ∈ (Finset.Icc 1 N).sigma Nat.divisors, f (φ p) := by
        rw [Finset.sum_sigma]
      rw [hsig]
      have hinj : Set.InjOn φ ((Finset.Icc 1 N).sigma Nat.divisors) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hd1 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp₁).2).1
        have hd2 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp₂).2).1
        have h1 : p₁.2 = p₂.2 := congrArg Prod.fst heq
        have h2 : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
        have hf1 : p₁.1 = p₂.1 := by
          calc p₁.1 = p₁.2 * (p₁.1 / p₁.2) := (Nat.mul_div_cancel' hd1).symm
            _ = p₂.2 * (p₂.1 / p₂.2) := by rw [h2, h1]
            _ = p₂.1 := Nat.mul_div_cancel' hd2
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        dsimp only at hf1 h1; subst hf1; subst h1; rfl
      have hmaps : (((Finset.Icc 1 N).sigma Nat.divisors).image φ) ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        have h1N := Finset.mem_Icc.mp hp1
        have hd := (Nat.mem_divisors.mp hp2).1
        have hp2_pos : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hd (by omega)
        have hp2_le : p.2 ≤ N := (Nat.le_of_dvd (by omega) hd).trans h1N.2
        have hq2_pos : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
        have hq2_le : p.1 / p.2 ≤ N := (Nat.div_le_self p.1 p.2).trans h1N.2
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp2_pos, hp2_le⟩, Finset.mem_Icc.mpr ⟨hq2_pos, hq2_le⟩⟩
      calc (∑ p ∈ (Finset.Icc 1 N).sigma Nat.divisors, f (φ p))
          = ∑ q ∈ ((Finset.Icc 1 N).sigma Nat.divisors).image φ, f q := (Finset.sum_image hinj).symm
        _ ≤ ∑ q ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, f q :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by dsimp only [f]; positivity)
    calc (∑ n ∈ Finset.Icc 1 N, (((Nat.divisors n).card : ℝ) ^ (k + 1)) / (n : ℝ))
        ≤ _ := Finset.sum_le_sum hsplit
      _ ≤ (∑ d ∈ Finset.Icc 1 N, (((Nat.divisors d).card : ℝ) ^ k) / (d : ℝ)) ^ 2 := hS
      _ ≤ ((Real.log (N : ℝ) + 1) ^ (2 ^ k)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ih 2
      _ = (Real.log (N : ℝ) + 1) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

/-- Uniform pair-sum reduction to a 1D sum over `q ∈ Icc 1 (2 * M)`:
for any `f : ℕ → ℝ` with `f ≥ 0`,
`∑_{w₁, w₂, detIm ≠ 0} f(|detIm w₁ w₂|) ≤ 180 * M * ∑_{q ∈ Icc 1 (2 * M)} f q`. -/
theorem sum_pairs_of_detIm_le {M : ℕ} (hM : 1 ≤ M) (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    (∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        f (detIm w₁ w₂).natAbs) ≤
      180 * (M : ℝ) * ∑ q ∈ Finset.Icc 1 (2 * M), f q := by
  have hper_w1 : ∀ w₁ ∈ primaryPrimitiveSet M,
      (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        f (detIm w₁ w₂).natAbs) ≤
      10 * ∑ q ∈ Finset.Icc 1 (2 * M), f q := by
    intro w₁ hw₁
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w₂ => (detIm w₁ w₂).natAbs)
      (t := Finset.Icc 1 (2 * M)) (fun w₂ hw₂ => by
        rcases Finset.mem_filter.mp hw₂ with ⟨hw₂_mem, hdet⟩
        have hle := detIm_natAbs_le_two_mul hw₁ hw₂_mem
        exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hdet, hle⟩)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have hsub : ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
        (fun w₂ => (detIm w₁ w₂).natAbs = q) ⊆
        ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = (q : ℤ))) ∪
        ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = -(q : ℤ))) := by
      intro w₂ hw₂
      have hw₂_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1
      have habs : (detIm w₁ w₂).natAbs = q := (Finset.mem_filter.mp hw₂).2
      rcases Int.natAbs_eq (detIm w₁ w₂) with hpos | hneg
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw₂_mem, by rw [hpos, habs]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw₂_mem, by omega⟩)
    have hcard : (((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
        (fun w₂ => (detIm w₁ w₂).natAbs = q)).card ≤ 10 := by
      calc _ ≤ (((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = (q : ℤ))) ∪
                ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = -(q : ℤ)))).card :=
              Finset.card_le_card hsub
        _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ 5 + 5 := Nat.add_le_add (card_detIm_eq_fixed_le hM hw₁ (q : ℤ))
              (card_detIm_eq_fixed_le hM hw₁ (-(q : ℤ)))
        _ = 10 := by norm_num
    have hconst : (∑ w₂ ∈ ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
          (fun w₂ => (detIm w₁ w₂).natAbs = q), f (detIm w₁ w₂).natAbs) =
        ((((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
          (fun w₂ => (detIm w₁ w₂).natAbs = q)).card : ℝ) * f q := by
      rw [Finset.sum_congr rfl (fun w₂ hw₂ => by rw [(Finset.mem_filter.mp hw₂).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf q)
  calc _ ≤ ∑ _w₁ ∈ primaryPrimitiveSet M, (10 * ∑ q ∈ Finset.Icc 1 (2 * M), f q) :=
          Finset.sum_le_sum hper_w1
    _ = ((primaryPrimitiveSet M).card : ℝ) * (10 * ∑ q ∈ Finset.Icc 1 (2 * M), f q) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((18 * M : ℕ) : ℝ) * (10 * ∑ q ∈ Finset.Icc 1 (2 * M), f q) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_primaryPrimitiveSet_le hM)
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => hf _))
    _ = 180 * (M : ℝ) * ∑ q ∈ Finset.Icc 1 (2 * M), f q := by push_cast; ring

/-- Tail bound for truncating `g > G₀` in the Euler-totient sum `∑_{g ∣ q_odd, μ²(g) = 1} 1 / φ(g)`
weighted by `(1 / q) * τ(q_odd)`: bounded by `C * M * (log(2 M) + 1)^2 / G₀^(3/5)`. -/
theorem sum_pairs_large_g_tail_le :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ (M G₀ : ℕ), 1 ≤ M → 1 ≤ G₀ →
      (∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          let q := (detIm w₁ w₂).natAbs
          let q_odd := q / 2 ^ (q.factorization 2)
          (1 / (q : ℝ)) *
            (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
            ((Nat.divisors q_odd).card : ℝ)) ≤
      C_g * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) := by
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := (1 : ℝ) / 10) (by norm_num)
  refine ⟨180 * 4 * Cd ^ 2, by positivity, fun M G₀ hM hG₀ => ?_⟩
  let f : ℕ → ℝ := fun q =>
    let q_odd := q / 2 ^ (q.factorization 2)
    (1 / (q : ℝ)) *
      (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
      ((Nat.divisors q_odd).card : ℝ)
  have hf_nn : ∀ q, 0 ≤ f q := fun q => by dsimp only [f]; positivity
  have hred := sum_pairs_of_detIm_le hM f hf_nn
  have h1d : (∑ q ∈ Finset.Icc 1 (2 * M), f q) ≤
      4 * Cd ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) := by
    have hpt : ∀ q ∈ Finset.Icc 1 (2 * M),
        f q ≤ ∑ g ∈ q.divisors.filter (fun g => G₀ < g),
          (((Nat.divisors g).card : ℝ) ^ 2 / (g : ℝ) ^ 2) *
            (((Nat.divisors (q / g)).card : ℝ) / ((q / g : ℕ) : ℝ)) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      set q_odd := q / 2 ^ (q.factorization 2)
      have hqodd_dvd : q_odd ∣ q := Nat.ordCompl_dvd q 2
      have hsub : (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g) ⊆
          q.divisors.filter (fun g => G₀ < g) := fun g hg => by
        rcases Finset.mem_filter.mp hg with ⟨hg1, hgt⟩
        have hgdvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg1).1).1
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans hgdvd hqodd_dvd, by omega⟩, hgt⟩
      dsimp only [f]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans' ?_
      refine Finset.sum_le_sum fun g hg => ?_
      have hg1 : 1 ≤ g := by have := (Finset.mem_filter.mp hg).2; omega
      have hgdvd_q : g ∣ q := dvd_trans (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).1 hqodd_dvd
      have hq_eq : q = g * (q / g) := (Nat.mul_div_cancel' hgdvd_q).symm
      have hqR : (q : ℝ) = (g : ℝ) * ((q / g : ℕ) : ℝ) := by exact_mod_cast hq_eq
      have htau_qodd : ((Nat.divisors q_odd).card : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
        have hsub_d : Nat.divisors q_odd ⊆ Nat.divisors q := fun u hu =>
          Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hu).1 hqodd_dvd, by omega⟩
        exact_mod_cast Finset.card_le_card hsub_d
      have htau_mul_nat : (Nat.divisors q).card ≤ (Nat.divisors g).card * (Nat.divisors (q / g)).card := by
        have h := card_divisors_mul_le g (q / g); rwa [← hq_eq] at h
      have htau_mul : ((Nat.divisors q).card : ℝ) ≤ ((Nat.divisors g).card : ℝ) * ((Nat.divisors (q / g)).card : ℝ) := by
        exact_mod_cast htau_mul_nat
      have hinv_phi : (1 : ℝ) / (Nat.totient g : ℝ) ≤ ((Nat.divisors g).card : ℝ) / (g : ℝ) := by
        have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
        have hphi_pos : (0 : ℝ) < (Nat.totient g : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hg1
        rw [div_le_div_iff₀ hphi_pos hg_pos, one_mul, mul_comm]
        exact_mod_cast self_le_totient_mul_divisors hg1
      have hcomb : (1 / (q : ℝ)) * (1 / (Nat.totient g : ℝ)) * ((Nat.divisors q_odd).card : ℝ) ≤
          (1 / (q : ℝ)) * (((Nat.divisors g).card : ℝ) / (g : ℝ)) *
            (((Nat.divisors g).card : ℝ) * ((Nat.divisors (q / g)).card : ℝ)) := by
        have htau_both : ((Nat.divisors q_odd).card : ℝ) ≤
            ((Nat.divisors g).card : ℝ) * ((Nat.divisors (q / g)).card : ℝ) := htau_qodd.trans htau_mul
        have h1 : (1 / (q : ℝ)) * (1 / (Nat.totient g : ℝ)) ≤ (1 / (q : ℝ)) * (((Nat.divisors g).card : ℝ) / (g : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_phi (one_div_nonneg.mpr (Nat.cast_nonneg _))
        exact mul_le_mul h1 htau_both (Nat.cast_nonneg _)
          (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      refine hcomb.trans_eq ?_
      rw [hqR]; ring
    have hprod : (∑ q ∈ Finset.Icc 1 (2 * M), ∑ g ∈ q.divisors.filter (fun g => G₀ < g),
          (((Nat.divisors g).card : ℝ) ^ 2 / (g : ℝ) ^ 2) *
            (((Nat.divisors (q / g)).card : ℝ) / ((q / g : ℕ) : ℝ))) ≤
        (∑ g ∈ Finset.Icc (G₀ + 1) (2 * M), (((Nat.divisors g).card : ℝ) ^ 2 / (g : ℝ) ^ 2)) *
          (∑ m ∈ Finset.Icc 1 (2 * M), (((Nat.divisors m).card : ℝ) / (m : ℝ))) := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      let hfn : ℕ × ℕ → ℝ := fun p =>
        (((Nat.divisors p.1).card : ℝ) ^ 2 / (p.1 : ℝ) ^ 2) * (((Nat.divisors p.2).card : ℝ) / (p.2 : ℝ))
      let φ : (Sigma fun _ : ℕ => ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
      have hsig : (∑ q ∈ Finset.Icc 1 (2 * M), ∑ g ∈ q.divisors.filter (fun g => G₀ < g),
            (((Nat.divisors g).card : ℝ) ^ 2 / (g : ℝ) ^ 2) *
              (((Nat.divisors (q / g)).card : ℝ) / ((q / g : ℕ) : ℝ))) =
          ∑ x ∈ (Finset.Icc 1 (2 * M)).sigma (fun q => q.divisors.filter (fun g => G₀ < g)), hfn (φ x) := by
        rw [Finset.sum_sigma]
      rw [hsig]
      have hinj : Set.InjOn φ ((Finset.Icc 1 (2 * M)).sigma (fun q => q.divisors.filter (fun g => G₀ < g))) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hd1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1).1
        have hd2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1).1
        have h1 : p₁.2 = p₂.2 := congrArg Prod.fst heq
        have h2 : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
        have hf1 : p₁.1 = p₂.1 := by
          calc p₁.1 = p₁.2 * (p₁.1 / p₁.2) := (Nat.mul_div_cancel' hd1).symm
            _ = p₂.2 * (p₂.1 / p₂.2) := by rw [h2, h1]
            _ = p₂.1 := Nat.mul_div_cancel' hd2
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        dsimp only at hf1 h1; subst hf1; subst h1; rfl
      have hmaps : (((Finset.Icc 1 (2 * M)).sigma (fun q => q.divisors.filter (fun g => G₀ < g))).image φ) ⊆
          Finset.Icc (G₀ + 1) (2 * M) ×ˢ Finset.Icc 1 (2 * M) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
        have hq := Finset.mem_Icc.mp hx1
        have hgdvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx2).1).1
        have hgt : G₀ < x.2 := (Finset.mem_filter.mp hx2).2
        have hx2_pos : 0 < x.2 := by omega
        have hg_le : x.2 ≤ 2 * M := (Nat.le_of_dvd (by omega) hgdvd).trans hq.2
        have hm_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hgdvd) hx2_pos
        have hm_le : x.1 / x.2 ≤ 2 * M := (Nat.div_le_self x.1 x.2).trans hq.2
        dsimp only [φ]
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hg_le⟩, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩⟩
      calc (∑ x ∈ (Finset.Icc 1 (2 * M)).sigma (fun q => q.divisors.filter (fun g => G₀ < g)), hfn (φ x))
          = ∑ p ∈ ((Finset.Icc 1 (2 * M)).sigma (fun q => q.divisors.filter (fun g => G₀ < g))).image φ, hfn p :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ p ∈ Finset.Icc (G₀ + 1) (2 * M) ×ˢ Finset.Icc 1 (2 * M), hfn p :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by dsimp only [hfn]; positivity)
    have hsum_g : (∑ g ∈ Finset.Icc (G₀ + 1) (2 * M), (((Nat.divisors g).card : ℝ) ^ 2 / (g : ℝ) ^ 2)) ≤
        4 * Cd ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) := by
      have hterm : ∀ g ∈ Finset.Icc (G₀ + 1) (2 * M),
          (((Nat.divisors g).card : ℝ) ^ 2 / (g : ℝ) ^ 2) ≤
          Cd ^ 2 * ((g : ℝ) ^ (-(8 : ℝ) / 5)) := by
        intro g hg
        have hg1 : 1 ≤ g := by have := (Finset.mem_Icc.mp hg).1; omega
        have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
        have hd := hdiv g hg1
        have hsq : ((Nat.divisors g).card : ℝ) ^ 2 ≤ Cd ^ 2 * ((g : ℝ) ^ ((1 : ℝ) / 5)) := by
          have hgpow : ((g : ℝ) ^ ((1 : ℝ) / 10)) ^ (2 : ℕ) = (g : ℝ) ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]; congr 1; norm_num
          calc ((Nat.divisors g).card : ℝ) ^ 2
              ≤ (Cd * (g : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
            _ = Cd ^ 2 * ((g : ℝ) ^ ((1 : ℝ) / 10)) ^ (2 : ℕ) := by ring
            _ = Cd ^ 2 * (g : ℝ) ^ ((1 : ℝ) / 5) := by rw [hgpow]
        calc (((Nat.divisors g).card : ℝ) ^ 2 / (g : ℝ) ^ 2)
            ≤ (Cd ^ 2 * (g : ℝ) ^ ((1 : ℝ) / 5)) / (g : ℝ) ^ 2 := div_le_div_of_nonneg_right hsq (by positivity)
          _ = Cd ^ 2 * ((g : ℝ) ^ ((1 : ℝ) / 5) / (g : ℝ) ^ (2 : ℝ)) := by
              rw [show (g : ℝ) ^ (2 : ℝ) = (g : ℝ) ^ (2 : ℕ) by exact Real.rpow_natCast (g : ℝ) 2]; ring
          _ = Cd ^ 2 * (g : ℝ) ^ (-(9 : ℝ) / 5) := by
              rw [← Real.rpow_sub hg_pos, show (1 : ℝ) / 5 - 2 = -(9 : ℝ) / 5 by norm_num]
          _ ≤ Cd ^ 2 * (g : ℝ) ^ (-(8 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hg1) (by norm_num)) (by positivity)
      have htele : ∀ g ∈ Finset.Icc (G₀ + 1) (2 * M),
          (g : ℝ) ^ (-(8 : ℝ) / 5) ≤ (5 / 3 : ℝ) * (((g - 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 5) - (g : ℝ) ^ (-(3 : ℝ) / 5)) := by
        intro g hg
        have hg2 : 2 ≤ g := by have := (Finset.mem_Icc.mp hg).1; omega
        have hgm1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g - 1)
        have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
        have hdiff : ∀ x ∈ Set.Icc (((g - 1 : ℕ) : ℝ)) (g : ℝ),
            HasDerivAt (fun t : ℝ => -(5 / 3 : ℝ) * t ^ (-(3 : ℝ) / 5)) (x ^ (-(8 : ℝ) / 5)) x := by
          intro x hx
          have hx_pos : 0 < x := lt_of_lt_of_le hgm1_pos hx.1
          have h1 := (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 5) (Or.inl hx_pos.ne')).const_mul (-(5 / 3 : ℝ))
          convert h1 using 1
          have hpow : (-(3 : ℝ) / 5) - 1 = -(8 : ℝ) / 5 := by norm_num
          rw [hpow]; ring
        have hmvt := exists_hasDerivAt_eq_slope (fun t : ℝ => -(5 / 3 : ℝ) * t ^ (-(3 : ℝ) / 5))
          (fun x => x ^ (-(8 : ℝ) / 5)) (by exact_mod_cast (by omega : g - 1 < g) : ((g - 1 : ℕ) : ℝ) < (g : ℝ))
          (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
          (fun x hx => hdiff x (Set.Ioo_subset_Icc_self hx))
        rcases hmvt with ⟨c, ⟨hc1, hc2⟩, hslope⟩
        have hden : (g : ℝ) - ((g - 1 : ℕ) : ℝ) = 1 := by
          have : (g - 1) + 1 = g := by omega
          have hR : ((g - 1 : ℕ) : ℝ) + 1 = (g : ℝ) := by exact_mod_cast this
          linarith
        rw [hden, div_one] at hslope
        have hmono : (g : ℝ) ^ (-(8 : ℝ) / 5) ≤ c ^ (-(8 : ℝ) / 5) := by
          have hc_pos : 0 < c := lt_trans hgm1_pos hc1
          rw [show (-(8 : ℝ) / 5) = -((8 : ℝ) / 5) by norm_num, Real.rpow_neg hg_pos.le, Real.rpow_neg hc_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _)
            (Real.rpow_le_rpow hc_pos.le hc2.le (by norm_num))
        linarith
      have hsum_tele : (∑ g ∈ Finset.Icc (G₀ + 1) (2 * M), (g : ℝ) ^ (-(8 : ℝ) / 5)) ≤
          (5 / 3 : ℝ) / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) := by
        by_cases hemp : 2 * M < G₀ + 1
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
        · push Not at hemp
          have h1 : (∑ g ∈ Finset.Icc (G₀ + 1) (2 * M), (g : ℝ) ^ (-(8 : ℝ) / 5)) ≤
              (5 / 3 : ℝ) * ∑ g ∈ Finset.Icc (G₀ + 1) (2 * M),
                (((g - 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 5) - (g : ℝ) ^ (-(3 : ℝ) / 5)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum htele
          have h2 : (∑ g ∈ Finset.Icc (G₀ + 1) (2 * M),
                (((g - 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 5) - (g : ℝ) ^ (-(3 : ℝ) / 5))) =
              ((G₀ : ℝ) ^ (-(3 : ℝ) / 5) - ((2 * M : ℕ) : ℝ) ^ (-(3 : ℝ) / 5)) := by
            have hbi : (∑ g ∈ Finset.Icc (G₀ + 1) (2 * M),
                  (((g - 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 5) - (g : ℝ) ^ (-(3 : ℝ) / 5))) =
                ∑ k ∈ Finset.range (2 * M - G₀),
                  (((G₀ + k : ℕ) : ℝ) ^ (-(3 : ℝ) / 5) - ((G₀ + (k + 1) : ℕ) : ℝ) ^ (-(3 : ℝ) / 5)) := by
              refine Finset.sum_bij (fun g _ => g - (G₀ + 1))
                (fun g hg => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hg; omega))
                (fun g₁ hg₁ g₂ hg₂ heq => by have := Finset.mem_Icc.mp hg₁; have := Finset.mem_Icc.mp hg₂; omega)
                (fun k hk => ⟨G₀ + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
                (fun g hg => by
                  have h := Finset.mem_Icc.mp hg
                  have h1 : G₀ + (g - (G₀ + 1)) = g - 1 := by omega
                  have h2 : G₀ + (g - (G₀ + 1) + 1) = g := by omega
                  rw [h1, h2])
            rw [hbi, Finset.sum_range_sub' (fun k => ((G₀ + k : ℕ) : ℝ) ^ (-(3 : ℝ) / 5)) (2 * M - G₀)]
            have hadd : G₀ + (2 * M - G₀) = 2 * M := by omega
            simp [hadd]
          rw [h2] at h1
          have hG0_pos : (0 : ℝ) < (G₀ : ℝ) := by exact_mod_cast hG₀
          have hneg_eq : (G₀ : ℝ) ^ (-(3 : ℝ) / 5) = 1 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) := by
            rw [show (-(3 : ℝ) / 5) = -((3 : ℝ) / 5) by norm_num, Real.rpow_neg hG0_pos.le, one_div]
          have hnn2 : 0 ≤ ((2 * M : ℕ) : ℝ) ^ (-(3 : ℝ) / 5) := by positivity
          calc (∑ g ∈ Finset.Icc (G₀ + 1) (2 * M), (g : ℝ) ^ (-(8 : ℝ) / 5))
              ≤ (5 / 3 : ℝ) * ((G₀ : ℝ) ^ (-(3 : ℝ) / 5) - ((2 * M : ℕ) : ℝ) ^ (-(3 : ℝ) / 5)) := h1
            _ ≤ (5 / 3 : ℝ) * (G₀ : ℝ) ^ (-(3 : ℝ) / 5) := by linarith
            _ = (5 / 3 : ℝ) / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) := by rw [hneg_eq]; ring
      calc (∑ g ∈ Finset.Icc (G₀ + 1) (2 * M), (((Nat.divisors g).card : ℝ) ^ 2 / (g : ℝ) ^ 2))
          ≤ ∑ g ∈ Finset.Icc (G₀ + 1) (2 * M), (Cd ^ 2 * ((g : ℝ) ^ (-(8 : ℝ) / 5))) :=
            Finset.sum_le_sum hterm
        _ = Cd ^ 2 * ∑ g ∈ Finset.Icc (G₀ + 1) (2 * M), (g : ℝ) ^ (-(8 : ℝ) / 5) := (Finset.mul_sum _ _ _).symm
        _ ≤ Cd ^ 2 * ((5 / 3 : ℝ) / ((G₀ : ℝ) ^ ((3 : ℝ) / 5))) := mul_le_mul_of_nonneg_left hsum_tele (by positivity)
        _ = (5 / 3 : ℝ) * (Cd ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5))) := by ring
        _ ≤ 4 * (Cd ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5))) := by
            have hnn : 0 ≤ Cd ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) := by positivity
            linarith
        _ = 4 * Cd ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) := by ring
    have hsum_m : (∑ m ∈ Finset.Icc 1 (2 * M), (((Nat.divisors m).card : ℝ) / (m : ℝ))) ≤
        (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 := by
      have h := sum_divisors_pow_div_le 1 (2 * M) (by omega); simpa using h
    calc (∑ q ∈ Finset.Icc 1 (2 * M), f q)
        ≤ _ := Finset.sum_le_sum hpt
      _ ≤ (∑ g ∈ Finset.Icc (G₀ + 1) (2 * M), (((Nat.divisors g).card : ℝ) ^ 2 / (g : ℝ) ^ 2)) *
          (∑ m ∈ Finset.Icc 1 (2 * M), (((Nat.divisors m).card : ℝ) / (m : ℝ))) := hprod
      _ ≤ (4 * Cd ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5))) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 :=
          mul_le_mul hsum_g hsum_m (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 4 * Cd ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) := by ring
  calc _ ≤ 180 * (M : ℝ) * ∑ q ∈ Finset.Icc 1 (2 * M), f q := hred
    _ ≤ 180 * (M : ℝ) * (4 * Cd ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5))) :=
        mul_le_mul_of_nonneg_left h1d (by positivity)
    _ = 180 * 4 * Cd ^ 2 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) := by ring

/-- Tail bound for truncating pairs with `(Nat.divisors q_odd).card > T_τ`:
by Markov's inequality and `sum_divisors_pow_div_le 3`, bounded by
`180 * M * (log(2 M) + 1)^8 / T_τ`. -/
theorem sum_pairs_large_tau_tail_le {M T_τ : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T_τ) :
    (∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        let q := (detIm w₁ w₂).natAbs
        let q_odd := q / 2 ^ (q.factorization 2)
        if T_τ < (Nat.divisors q_odd).card then
          (1 / (q : ℝ)) *
            (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) *
            ((Nat.divisors q_odd).card : ℝ)
        else 0) ≤
      180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 8 / (T_τ : ℝ) := by
  let f : ℕ → ℝ := fun q =>
    let q_odd := q / 2 ^ (q.factorization 2)
    if T_τ < (Nat.divisors q_odd).card then
      (1 / (q : ℝ)) *
        (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) *
        ((Nat.divisors q_odd).card : ℝ)
    else 0
  have hf_nn : ∀ q, 0 ≤ f q := fun q => by dsimp only [f]; split_ifs <;> positivity
  have hred := sum_pairs_of_detIm_le hM f hf_nn
  have hT_pos : (0 : ℝ) < (T_τ : ℝ) := by exact_mod_cast hT
  have h1d : (∑ q ∈ Finset.Icc 1 (2 * M), f q) ≤
      (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 8 / (T_τ : ℝ) := by
    have hpt : ∀ q ∈ Finset.Icc 1 (2 * M),
        f q ≤ (1 / (T_τ : ℝ)) * ((((Nat.divisors q).card : ℝ) ^ 3) / (q : ℝ)) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      set q_odd := q / 2 ^ (q.factorization 2)
      have hqodd_pos : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
      have hqodd_dvd : q_odd ∣ q := Nat.ordCompl_dvd q 2
      dsimp only [f]
      split_ifs with hgt
      · have hsum_g : (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) =
            (q_odd : ℝ) / (Nat.totient q_odd : ℝ) := by
          have h := div_totient_eq_inv_mul_sum_sqf hqodd_pos
          have hqodd_ne : (q_odd : ℝ) ≠ 0 := by exact_mod_cast (by omega : q_odd ≠ 0)
          field_simp [hqodd_ne] at h ⊢; linarith
        have hqphi_le : (q_odd : ℝ) / (Nat.totient q_odd : ℝ) ≤ ((Nat.divisors q_odd).card : ℝ) := by
          have hphi_pos : (0 : ℝ) < (Nat.totient q_odd : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqodd_pos
          rw [div_le_iff₀ hphi_pos, mul_comm]
          exact_mod_cast self_le_totient_mul_divisors hqodd_pos
        have htau_le : ((Nat.divisors q_odd).card : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
          have hsub : Nat.divisors q_odd ⊆ Nat.divisors q := fun u hu =>
            Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hu).1 hqodd_dvd, by omega⟩
          exact_mod_cast Finset.card_le_card hsub
        have hT_le : (1 : ℝ) ≤ ((Nat.divisors q).card : ℝ) / (T_τ : ℝ) := by
          rw [one_le_div hT_pos]
          have hltR : (T_τ : ℝ) < ((Nat.divisors q_odd).card : ℝ) := by exact_mod_cast hgt
          linarith
        rw [hsum_g]
        have h1 : (q_odd : ℝ) / (Nat.totient q_odd : ℝ) ≤ ((Nat.divisors q).card : ℝ) := hqphi_le.trans htau_le
        calc (1 / (q : ℝ)) * ((q_odd : ℝ) / (Nat.totient q_odd : ℝ)) * ((Nat.divisors q_odd).card : ℝ)
            ≤ (1 / (q : ℝ)) * ((Nat.divisors q).card : ℝ) * ((Nat.divisors q).card : ℝ) := by gcongr
          _ = (((Nat.divisors q).card : ℝ) ^ 2 / (q : ℝ)) * 1 := by ring
          _ ≤ (((Nat.divisors q).card : ℝ) ^ 2 / (q : ℝ)) * (((Nat.divisors q).card : ℝ) / (T_τ : ℝ)) := by gcongr
          _ = (1 / (T_τ : ℝ)) * ((((Nat.divisors q).card : ℝ) ^ 3) / (q : ℝ)) := by ring
      · positivity
    calc (∑ q ∈ Finset.Icc 1 (2 * M), f q)
        ≤ ∑ q ∈ Finset.Icc 1 (2 * M), (1 / (T_τ : ℝ)) * ((((Nat.divisors q).card : ℝ) ^ 3) / (q : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (1 / (T_τ : ℝ)) * ∑ q ∈ Finset.Icc 1 (2 * M), ((((Nat.divisors q).card : ℝ) ^ 3) / (q : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (T_τ : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ (2 ^ 3) :=
          mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le 3 (2 * M) (by omega)) (by positivity)
      _ = (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 8 / (T_τ : ℝ) := by norm_num; ring
  calc _ ≤ 180 * (M : ℝ) * ∑ q ∈ Finset.Icc 1 (2 * M), f q := hred
    _ ≤ 180 * (M : ℝ) * ((Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 8 / (T_τ : ℝ)) :=
        mul_le_mul_of_nonneg_left h1d (by positivity)
    _ = 180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 8 / (T_τ : ℝ) := by ring

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
