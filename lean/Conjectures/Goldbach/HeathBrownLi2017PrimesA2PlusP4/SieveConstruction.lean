import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanComparisonTerm2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanComparisonTerm4
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISieve
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityAssemblyT1
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIExtendedAssembly
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIDisp
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIModelApprox
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2j

/-!
# Harman Sieve Final Comparison and Lower Bound Assembly

Combines the 2-step Buchstab-Harman identity (`harman_two_step_buchstab`) at
`z₁ = floor(X^(1/100))`, `z₂ = floor(X^(2505/10000))`, `z₃ = Nat.sqrt X + 1`
for `f_A = boxPrimeCount X` and `f_B = boxRoughSeqPiecewise X z₀ H`:
1. Net rough Friedlander-Iwaniec positivity bracket `>= (25 / 1000) * sieveProd (sqrt X + 1) * boxMainTerm X`,
2. Term 2 prime range upper bound (`harman_term2_upper_bound`) `<= (1 / 1000) * sieveProd (sqrt X + 1) * boxMainTerm X`
   for sufficiently small `δ > 0`,
3. Term 4 semiprime range lower bound (`harman_term4_lower_bound`) `>= -(21 / 1000) * sieveProd (sqrt X + 1) * boxMainTerm X`.

Together with `sieveProd_global_bounds`, `boxMainTerm_lower`, and
`boxPrimeCount_sift_le_primeA2PlusP4Set`, this yields at least
`c * X^(3/4) / (log X)^2` primes up to `X` of the form `a^2 + p^4`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

/-- Locked interface for the net rough Friedlander-Iwaniec positivity bracket
    `S(f_B, sqrt X + 1) + (S(f_A, z₁) - S(f_B, z₁)) - (T3(f_A) - T3(f_B))`. -/
def HarmanRoughFINetPositivityProp : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((X : ℝ) ^ (δ / 100))
      let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
      let z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
      let f_A := fun n => (boxPrimeCount X n : ℝ)
      let f_B := boxRoughSeqPiecewise X z₀ H
      ((25 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X ≤
        (∑ n ∈ siftSet X (Nat.sqrt X + 1), f_B n) +
        ((∑ n ∈ siftSet X z₁, f_A n) - (∑ n ∈ siftSet X z₁, f_B n)) -
        ((∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
            ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_A (p * m)) -
         (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
            ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_B (p * m)))

/-- Scale ordering `2 <= z₁ <= z₂ <= Nat.sqrt X` and support threshold `z₂ < (boxP1 X)^4`
    for all sufficiently large `X`. -/
lemma harman_comparison_scales_valid :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
      let z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
      2 ≤ z₁ ∧ z₁ ≤ z₂ ∧ z₂ ≤ Nat.sqrt X ∧ z₂ < (boxP1 X) ^ 4 := by
  rcases eventually_rpow_three_quarters_lt_boxP1_pow4 with ⟨X₁, hX₁, hp1_bound⟩
  rcases eventually_mul_log_add_one_pow_le_rpow 4 0 (by norm_num : (0 : ℝ) < (1 : ℝ) / 100) with
    ⟨X₂, hX₂, hz1_ev⟩
  refine ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  have hX_ge1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge2 : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hX100 : 100000 ≤ X := le_trans hX₁ hX_ge1
  have hX1_real : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  dsimp only
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
  set z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
  have hz₁_ge2 : 2 ≤ z₁ := by
    have h4 : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
      have h := hz1_ev X hX_ge2
      simpa using h
    exact Nat.le_floor (by linarith only [h4])
  have hz₁₂ : z₁ ≤ z₂ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1_real (by norm_num))
  have hz₂_sqrt : z₂ ≤ Nat.sqrt X := by
    have hz₂_le_half : (z₂ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      le_trans (Nat.floor_le (by positivity))
        (Real.rpow_le_rpow_of_exponent_le hX1_real (by norm_num))
    have hsq_real : ((z₂ : ℝ)) ^ 2 ≤ (X : ℝ) := by
      have h1 : ((z₂ : ℝ)) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hz₂_le_half 2
      have h2 : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
        norm_num
      linarith only [h1, h2]
    have hsq_nat : z₂ * z₂ ≤ X := by
      have hpow_nat : z₂ ^ 2 ≤ X := by exact_mod_cast hsq_real
      nlinarith only [hpow_nat]
    exact Nat.le_sqrt.mpr hsq_nat
  have hz₂_lt_p1 : z₂ < (boxP1 X) ^ 4 := by
    have hz₂_le_34 : z₂ ≤ Nat.floor ((X : ℝ) ^ ((3 : ℝ) / 4)) :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1_real (by norm_num))
    exact lt_of_le_of_lt hz₂_le_34 (hp1_bound X hX_ge1)
  exact ⟨hz₁_ge2, hz₁₂, hz₂_sqrt, hz₂_lt_p1⟩

/-- Exact 2-step Buchstab comparison identity between `f_A = boxPrimeCount X` and
    `f_B = boxRoughSeqPiecewise X z₀ H` at `z₃ = Nat.sqrt X + 1`, using the vanishing
    of `f_A p` and `f_B p` on `p in [z₁, z₂ - 1]`. -/
lemma harman_two_step_comparison_identity {X z₀ H z₁ z₂ : ℕ}
    (hX100 : 100000 ≤ X)
    (hz₁ : 2 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂_sqrt : z₂ ≤ Nat.sqrt X)
    (hz₂_p1 : z₂ < (boxP1 X) ^ 4) :
    let f_A : ℕ → ℝ := fun n => (boxPrimeCount X n : ℝ)
    let f_B : ℕ → ℝ := boxRoughSeqPiecewise X z₀ H
    (∑ n ∈ siftSet X (Nat.sqrt X + 1), f_A n) =
      ((∑ n ∈ siftSet X (Nat.sqrt X + 1), f_B n) +
       ((∑ n ∈ siftSet X z₁, f_A n) - (∑ n ∈ siftSet X z₁, f_B n)) -
       ((∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
           ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_A (p * m)) -
        (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
           ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_B (p * m)))) -
      (∑ p ∈ (Finset.Icc z₂ (Nat.sqrt X)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p, (f_A (p * m) - f_B (p * m))) +
      ((∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
          ∑ q ∈ (Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime,
            ∑ m ∈ roughSet ((X / p) / q) q, f_A (p * (q * m))) -
       (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
          ∑ q ∈ (Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime,
            ∑ m ∈ roughSet ((X / p) / q) q, f_B (p * (q * m)))) := by
  dsimp only
  set f_A : ℕ → ℝ := fun n => (boxPrimeCount X n : ℝ)
  set f_B : ℕ → ℝ := boxRoughSeqPiecewise X z₀ H
  have hz₂₃ : z₂ ≤ Nat.sqrt X + 1 := Nat.le_succ_of_le hz₂_sqrt
  have hz₂X : z₂ ≤ X := le_trans hz₂_sqrt (Nat.sqrt_le_self X)
  have hA := harman_two_step_buchstab hz₁ hz₁₂ hz₂₃ hz₂X f_A
  have hB := harman_two_step_buchstab hz₁ hz₁₂ hz₂₃ hz₂X f_B
  rw [Nat.add_sub_cancel] at hA hB
  have hT3A :
      (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        (f_A p + ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_A (p * m))) =
      (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_A (p * m)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp_le : p ≤ z₂ - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hp_lt : p < (boxP1 X) ^ 4 := lt_of_le_of_lt (le_trans hp_le (Nat.sub_le z₂ 1)) hz₂_p1
    have hf0 : f_A p = 0 := by
      dsimp only [f_A]
      rw [harman_boxPrimeCount_eq_zero_of_lt_boxP1_pow4 hp_lt]
      simp
    rw [hf0, zero_add]
  have hT3B :
      (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        (f_B p + ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_B (p * m))) =
      (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_B (p * m)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp_le : p ≤ z₂ - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hp_lt : p < (boxP1 X) ^ 4 := lt_of_le_of_lt (le_trans hp_le (Nat.sub_le z₂ 1)) hz₂_p1
    have hf0 : f_B p = 0 := harman_boxRoughSeqPiecewise_eq_zero_of_lt_boxP1_pow4 hX100 hp_lt
    rw [hf0, zero_add]
  have hT2_diff :
      (∑ p ∈ (Finset.Icc z₂ (Nat.sqrt X)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p, (f_A (p * m) - f_B (p * m))) =
      (∑ p ∈ (Finset.Icc z₂ (Nat.sqrt X)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p, f_A (p * m)) -
      (∑ p ∈ (Finset.Icc z₂ (Nat.sqrt X)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p, f_B (p * m)) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hT3A] at hA
  rw [hT3B] at hB
  linarith only [hA, hB, hT2_diff]

/-- Lower bound `c₁ / Real.log X <= sieveProd (Nat.sqrt X + 1)` for `100000 <= X`. -/
lemma sieveProd_sqrt_succ_ge_div_log {c₁ : ℝ} (hc₁_pos : 0 < c₁)
    (hsieve : ∀ z : ℕ, 5 ≤ z → c₁ / Real.log (z : ℝ) ≤ sieveProd z)
    {X : ℕ} (hX : 100000 ≤ X) :
    c₁ / Real.log (X : ℝ) ≤ sieveProd (Nat.sqrt X + 1) := by
  have hs5 : 5 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
  have hz5 : 5 ≤ Nat.sqrt X + 1 := by omega
  have hz_le_X : Nat.sqrt X + 1 ≤ X := by
    have hsq : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
    nlinarith only [hs5, hsq]
  have hlog_z_pos : 0 < Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt X + 1))
  have hlog_le : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hz_le_X)
  exact le_trans (div_le_div_of_nonneg_left hc₁_pos.le hlog_z_pos hlog_le)
    (hsieve (Nat.sqrt X + 1) hz5)

/-- Core lower bound on `(primeA2PlusP4Set X).card` assembled from the Harman comparison terms
    and `HarmanRoughFINetPositivityProp` (prior to introducing `letI := Classical.propDecidable`). -/
lemma heath_brown_li_2017_primeA2PlusP4Set_lower
    (h_net : HarmanRoughFINetPositivityProp) :
    ∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
      ((primeA2PlusP4Set X).card : ℝ)
        ≥ c * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2 := by
  rcases sieveProd_global_bounds with ⟨c₁, _c₂, hc₁_pos, _, hsieve_both⟩
  have hsieve_lo : ∀ z : ℕ, 5 ≤ z → c₁ / Real.log (z : ℝ) ≤ sieveProd z :=
    fun z hz => (hsieve_both z hz).1
  rcases harman_term2_upper_bound with ⟨C₂, hC₂_pos, hterm2_all⟩
  set δ : ℝ := min ((1 : ℝ) / 10000) (c₁ / (1000 * C₂))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_10000 : δ ≤ (1 : ℝ) / 10000 := min_le_left _ _
  have hδ_le_1000 : δ ≤ (1 : ℝ) / 1000 := le_trans hδ_le_10000 (by norm_num)
  have hδ_le_c1 : δ ≤ c₁ / (1000 * C₂) := min_le_right _ _
  rcases h_net δ hδ_pos hδ_le_1000 with ⟨X₁, hX₁, hnet_bd⟩
  rcases hterm2_all δ hδ_pos hδ_le_1000 with ⟨X₂, hX₂, hterm2_bd⟩
  rcases harman_term4_lower_bound δ hδ_pos hδ_le_10000 with ⟨X₃, hX₃, hterm4_bd⟩
  rcases harman_comparison_scales_valid with ⟨X₄, hX₄, hscales⟩
  rcases boxMainTerm_lower with ⟨X₅, hX₅, hbox_lo⟩
  set c_out : ℝ := 3 * c₁ / 128000
  have hc_out_pos : c_out > 0 := by
    dsimp only [c_out]
    positivity
  set X₀ : ℕ := max X₁ (max X₂ (max X₃ (max X₄ X₅)))
  have hX₀_100 : 100000 ≤ X₀ := le_trans hX₁ (le_max_left _ _)
  refine ⟨c_out, hc_out_pos, X₀, by omega, fun X hX => ?_⟩
  have hX_ge1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_ge3 : X₃ ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX_ge4 : X₄ ≤ X :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hX
  have hX_ge5 : X₅ ≤ X :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hX
  have hX100 : 100000 ≤ X := le_trans hX₀_100 hX
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hM_lo : (X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)) ≤ boxMainTerm X :=
    hbox_lo X hX_ge5
  have hM_nn : 0 ≤ boxMainTerm X := le_trans (by positivity) hM_lo
  have hW_lo : c₁ / Real.log (X : ℝ) ≤ sieveProd (Nat.sqrt X + 1) :=
    sieveProd_sqrt_succ_ge_div_log hc₁_pos hsieve_lo hX100
  have hsc := hscales X hX_ge4
  dsimp only at hsc
  rcases hsc with ⟨hz₁_ge2, hz₁₂, hz₂_sqrt, hz₂_p1⟩
  have h1 := hnet_bd X hX_ge1
  have h2 := hterm2_bd X hX_ge2
  have h4 := hterm4_bd X hX_ge3
  dsimp only at h1 h2 h4
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
  set z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
  have hid := harman_two_step_comparison_identity (z₀ := z₀) (H := H)
    hX100 hz₁_ge2 hz₁₂ hz₂_sqrt hz₂_p1
  dsimp only at hid
  -- Convert Term 2 upper bound into (1 / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X
  have hT2_scaled :
      (∑ p ∈ (Finset.Icc z₂ (Nat.sqrt X)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p,
          ((boxPrimeCount X (p * m) : ℝ) - boxRoughSeqPiecewise X z₀ H (p * m))) ≤
      ((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
    have hC₂δ : C₂ * δ ≤ c₁ / 1000 := by
      have hm := mul_le_mul_of_nonneg_left hδ_le_c1 hC₂_pos.le
      have hcancel : C₂ * (c₁ / (1000 * C₂)) = c₁ / 1000 := by
        field_simp [hC₂_pos.ne']
      linarith only [hm, hcancel]
    have step1 : C₂ * δ * (boxMainTerm X / Real.log (X : ℝ)) ≤
        (c₁ / 1000) * (boxMainTerm X / Real.log (X : ℝ)) :=
      mul_le_mul_of_nonneg_right hC₂δ (div_nonneg hM_nn hlogX_pos.le)
    have step2 : (c₁ / 1000) * (boxMainTerm X / Real.log (X : ℝ)) =
        ((1 : ℝ) / 1000) * (c₁ / Real.log (X : ℝ)) * boxMainTerm X := by ring
    have step3 : ((1 : ℝ) / 1000) * (c₁ / Real.log (X : ℝ)) * boxMainTerm X ≤
        ((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
      have hw := mul_le_mul_of_nonneg_left hW_lo (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 1000)
      exact mul_le_mul_of_nonneg_right hw hM_nn
    linarith only [h2, step1, step2, step3]
  -- Combine Net >= 25/1000, Term 2 <= 1/1000, Term 4 >= -21/1000 -> S(f_A) >= 3/1000
  have hS3_lo :
      ((3 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X ≤
      (∑ n ∈ siftSet X (Nat.sqrt X + 1), (boxPrimeCount X n : ℝ)) := by
    linarith only [hid, h1, hT2_scaled, h4]
  -- Substitute lower bounds on sieveProd (Nat.sqrt X + 1) and boxMainTerm X
  have hWM_lo :
      c_out * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2 ≤
      ((3 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
    have hprod :
        (c₁ / Real.log (X : ℝ)) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ))) ≤
        sieveProd (Nat.sqrt X + 1) * boxMainTerm X :=
      mul_le_mul hW_lo hM_lo (by positivity) (le_trans (by positivity) hW_lo)
    have hmul3 :
        ((3 : ℝ) / 1000) *
          ((c₁ / Real.log (X : ℝ)) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)))) ≤
        ((3 : ℝ) / 1000) * (sieveProd (Nat.sqrt X + 1) * boxMainTerm X) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    have hring_lhs :
        ((3 : ℝ) / 1000) *
          ((c₁ / Real.log (X : ℝ)) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)))) =
        c_out * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2 := by
      dsimp only [c_out]
      ring
    have hring_rhs :
        ((3 : ℝ) / 1000) * (sieveProd (Nat.sqrt X + 1) * boxMainTerm X) =
        ((3 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by ring
    linarith only [hmul3, hring_lhs, hring_rhs]
  exact le_trans hWM_lo (le_trans hS3_lo (boxPrimeCount_sift_le_primeA2PlusP4Set hX100))

/-- Full Heath-Brown and Li (2017) theorem assembled from the Harman comparison terms
    and `HarmanRoughFINetPositivityProp`. -/
theorem heath_brown_li_2017_of_rough_fi_positivity
    (h_net : HarmanRoughFINetPositivityProp) :
    (letI := Classical.propDecidable;
    ∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
      ((((Finset.Icc 2 X).filter (fun r : ℕ => Nat.Prime r ∧
        ∃ a p : ℕ, a ≥ 1 ∧ Nat.Prime p ∧ a ^ 2 + p ^ 4 = r)).card : ℝ)
        ≥ c * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) := by
  rcases heath_brown_li_2017_primeA2PlusP4Set_lower h_net with ⟨c, hc, X₀, hX₀, hbd⟩
  refine ⟨c, hc, X₀, hX₀, fun X hX => ?_⟩
  convert hbd X hX using 3
  ext r
  simp only [primeA2PlusP4Set, Finset.mem_filter]

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-- The single lower bound on the unweighted rough sequence needed for the final comparison. -/
def RoughSiftLower : Prop :=
  ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
    ((881 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) *
      ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) ≤
      ∑ n ∈ siftSet X (Nat.sqrt X + 1), (boxRoughCount X z₀ n : ℝ)

theorem harman_net_of_rough_sift (h : RoughSiftLower) : HarmanRoughFINetPositivityProp :=
  harman_rough_fi_net_positivity_of_fB_lower boxPrimeCount_typeI_extended boxMainTerm_lower
    (boxRoughSeqPiecewise_sift_lower_of_roughCount h)

theorem heath_brown_li_of_rough_sift (h : RoughSiftLower) :
    (letI := Classical.propDecidable;
    ∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
      ((((Finset.Icc 2 X).filter (fun r : ℕ => Nat.Prime r ∧
        ∃ a p : ℕ, a ≥ 1 ∧ Nat.Prime p ∧ a ^ 2 + p ^ 4 = r)).card : ℝ)
        ≥ c * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) :=
  heath_brown_li_2017_of_rough_fi_positivity (harman_net_of_rough_sift h)

theorem typeII_box_of_fixed_jacobi (hj : WeightedFixedZJacobiProp) :
    TypeIIBoxCancellationProp :=
  typeII_box_of_weighted_jacobi_and_model weighted_model_approx hj

noncomputable def roughTypeIILevel (X z₀ z₁ U z₃ r : ℕ) : ℝ :=
  ∑ d ∈ buchstabTypeII z₁ U z₃ r, ∑ m ∈ siftSet (X / d) d.minFac,
    ((boxRoughCount X z₀ (d * m) : ℝ) - boxModel X z₀ (d * m))

set_option maxHeartbeats 600000 in
/-- An explicit bound after removing the base level of the Type II sums. -/
theorem rough_sift_buchstab_bound {X z₀ z₁ U z₃ D y₀ : ℕ} {C_mert δ c₁ : ℝ}
    (env : SieveEnv X z₀ z₁ U z₃ D y₀ C_mert δ c₁) :
    let K := 8 * (Nat.log 2 (X + 1) + 1)
    let M := boxRoughMainTerm X z₀
    let V := sieveProd (Nat.sqrt X + 1)
    |∑ n ∈ siftSet X z₃, ((boxRoughCount X z₀ n : ℝ) - boxModel X z₀ n)| ≤
      (K : ℝ) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) +
      (31 / 100000 + (800000000 : ℝ) / Real.log (X : ℝ)) * V * M +
      303 * M / (Real.log (X : ℝ)) ^ 3 +
      |∑ r ∈ Finset.range 51, (-1 : ℝ) ^ (r + 1) * roughTypeIILevel X z₀ z₁ U z₃ (r + 1)| := by
  dsimp only
  let Δ := fun n => (boxRoughCount X z₀ n : ℝ) - boxModel X z₀ n
  have hsmall : ∀ n ≤ U * z₃, Δ n = 0 := by
    intro n hn
    have h := lt_of_le_of_lt hn env.hUz3_lt_P1_4
    unfold Δ
    rw [boxRoughCount_eq_zero_of_lt_boxP1_pow4 h, boxModel_eq_zero_of_lt_boxP1_pow4 h]
    simp
  have hz := env.hz₁_100
  have hu := env.hz₁_le_U
  have hi := iterated_buchstab_identity (by omega : 3 ≤ z₁) (by omega : 2 ≤ U)
    env.hU_le_z₃ (hu.trans env.hU_le_z₃) (env.hz₃_le_sqrt.trans (Nat.sqrt_le_self X))
    (by decide : 2 ≤ 52) env.hU_lt_z1_52 env.hU3_le_z3_2 Δ hsmall
  have ht : (∑ r ∈ Finset.range 52, (-1 : ℝ) ^ r * roughTypeIILevel X z₀ z₁ U z₃ r) =
      (∑ r ∈ Finset.range 51, (-1 : ℝ) ^ (r + 1) * roughTypeIILevel X z₀ z₁ U z₃ (r + 1)) +
      roughTypeIILevel X z₀ z₁ U z₃ 0 := by
    rw [Finset.sum_range_succ' _ 51, pow_zero, one_mul]
  change |∑ n ∈ siftSet X z₃, Δ n| ≤ _
  rw [hi]
  have hfirst := bottom_leaves_diff_bound env
  have hcorner := corner_leaves_bound env
  have hbase := typeII_depth0_decouple_bound env
  have hrest := (abs_add_le _ _).trans (add_le_add
    (le_refl |∑ r ∈ Finset.range 51, (-1 : ℝ) ^ (r + 1) *
      roughTypeIILevel X z₀ z₁ U z₃ (r + 1)|) hbase)
  unfold roughTypeIILevel at ht hrest ⊢
  rw [← ht] at hrest
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add hfirst hrest)) hcorner).trans ?_)
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
theorem rough_sift_comparison {X z₀ z₁ U z₃ D y₀ : ℕ} {C_mert δ c₁ : ℝ}
    (env : SieveEnv X z₀ z₁ U z₃ D y₀ C_mert δ c₁)
    (hlog : (10 : ℝ) ^ 13 ≤ Real.log (X : ℝ))
    (hrest : |∑ r ∈ Finset.range 51, (-1 : ℝ) ^ (r + 1) *
      roughTypeIILevel X z₀ z₁ U z₃ (r + 1)| ≤
      2 / 1000 * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀) :
    |∑ n ∈ siftSet X z₃, ((boxRoughCount X z₀ n : ℝ) - boxModel X z₀ n)| ≤
      3 / 1000 * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ := by
  let L := Real.log (X : ℝ)
  let M := boxRoughMainTerm X z₀
  let V := sieveProd (Nat.sqrt X + 1)
  let K := 8 * (Nat.log 2 (X + 1) + 1)
  have hL : 1 ≤ L := by unfold L; linarith
  have hl : 0 < L := by linarith
  have hm : 0 ≤ M := boxRoughMainTerm_nonneg X z₀
  have hc := env.hc1_pos
  have hv : 0 ≤ V := (div_nonneg hc.le hl.le).trans env.hW_lo
  have hK : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by unfold K; omega : 1 ≤ K)
  have hK' : (K : ℝ) ≤ 52 * (K : ℝ) ^ 2 := by nlinarith
  have ht : (K : ℝ) * ((X : ℝ) ^ ((3 : ℝ) / 4) / L ^ 6) ≤ 1 / 10000 * V * M :=
    (mul_le_mul_of_nonneg_right hK' (by positivity)).trans env.hTII_sum_tail
  have hnum : (800000000 : ℝ) / L ≤ 1 / 10000 := by
    rw [div_le_iff₀ hl]; unfold L; linarith
  have hmix := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add (le_refl ((31 : ℝ) / 100000)) hnum) hv) hm
  have htiny : (303 : ℝ) / L ^ 2 ≤ c₁ / 10000 := by
    refine le_trans ?_ env.hlog_tail
    change (303 : ℝ) / L ^ 2 ≤ 10 ^ 12 / L
    rw [div_le_div_iff₀ (by positivity) hl]
    nlinarith
  have hcub : 303 * M / L ^ 3 ≤ 1 / 10000 * V * M := by
    calc
      _ = (303 / L ^ 2) / L * M := by ring
      _ ≤ (c₁ / 10000) / L * M :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htiny hl.le) hm
      _ = 1 / 10000 * (c₁ / L) * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left env.hW_lo (by norm_num)) hm
  refine (rough_sift_buchstab_bound env).trans
    ((add_le_add (add_le_add (add_le_add ht hmix) hcub) hrest).trans ?_)
  change 1 / 10000 * V * M + (31 / 100000 + 1 / 10000) * V * M +
    1 / 10000 * V * M + 2 / 1000 * V * M ≤ 3 / 1000 * V * M
  linarith only [mul_nonneg hv hm]

theorem rough_sift_from_comparison_strip {X z₀ z₃ : ℕ} (hz : 2 ≤ z₃) (hzX : z₃ ≤ Nat.sqrt X)
    (hcmp : |∑ n ∈ siftSet X z₃, ((boxRoughCount X z₀ n : ℝ) - boxModel X z₀ n)| ≤
      3 / 1000 * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀)
    (hstrip : (∑ p ∈ (Finset.Icc z₃ (Nat.sqrt X)).filter Nat.Prime,
          ∑ m ∈ roughSet (X / p) p, (boxRoughCount X z₀ (p * m) : ℝ)) ≤
      1 / 1000 * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀)
    (hmod : 885 / 1000 * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ ≤
      ∑ n ∈ siftSet X (Nat.sqrt X + 1), boxModel X z₀ n) :
    881 / 1000 * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ ≤
      ∑ n ∈ siftSet X (Nat.sqrt X + 1), (boxRoughCount X z₀ n : ℝ) := by
  have hz' : z₃ ≤ Nat.sqrt X + 1 := by omega
  have hA := buchstab_identity X z₃ (Nat.sqrt X + 1) hz hz' (fun n => (boxRoughCount X z₀ n : ℝ))
  have hB := buchstab_identity X z₃ (Nat.sqrt X + 1) hz hz' (boxModel X z₀)
  simp only [Nat.add_sub_cancel] at hA hB
  have hb : 0 ≤ ∑ p ∈ (Finset.Icc z₃ (Nat.sqrt X)).filter Nat.Prime,
          ∑ m ∈ roughSet (X / p) p, boxModel X z₀ (p * m) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => boxModel_nonneg _ _ _
  rw [Finset.sum_sub_distrib] at hcmp
  linarith only [hA, hB, hb, hstrip, hmod, (abs_le.mp hcmp).1]

/-- Remaining uniform estimates for the deeper Type II levels. -/
def DeepTypeIIEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 100000 →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      let z₀ := ⌊(Real.log (X : ℝ)) ^ 30⌋₊
      let z₃ := ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊
      ∃ (z₁ U D y₀ : ℕ) (C_mert c₁ : ℝ),
        SieveEnv X z₀ z₁ U z₃ D y₀ C_mert δ c₁ ∧
        |∑ r ∈ Finset.range 51, (-1 : ℝ) ^ (r + 1) *
          roughTypeIILevel X z₀ z₁ U z₃ (r + 1)| ≤
          2 / 1000 * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀

set_option maxHeartbeats 500000 in
theorem rough_sift_of_deep_typeII (h : DeepTypeIIEstimate) : RoughSiftLower := by
  obtain ⟨C, hC, hstrip⟩ := boxRoughCount_strip_upper_bound
  obtain ⟨c, _, hc, _, hprod⟩ := sieveProd_global_bounds
  let δ : ℝ := min (1 / 100000) (c / (1000 * C))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 / 100000 := min_le_left _ _
  have hCd : C * δ ≤ 1 / 1000 * c := by
    have ht := (le_div_iff₀ (by positivity : 0 < 1000 * C)).mp
      (show δ ≤ c / (1000 * C) from min_le_right _ _)
    linarith
  obtain ⟨X₀, h₀⟩ := h δ hd hd'
  obtain ⟨X₁, hx₁, h₁⟩ := hstrip δ hd (by linarith)
  obtain ⟨X₂, _, h₂⟩ := boxModel_sift_lower
  refine ⟨max (max X₀ X₁) (max X₂ ⌈Real.exp ((10 : ℝ) ^ 13)⌉₊),
    hx₁.trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro X hx
  simp only [max_le_iff] at hx
  obtain ⟨⟨hx0, hx1⟩, hx2, hX⟩ := hx
  have hlog : (10 : ℝ) ^ 13 ≤ Real.log (X : ℝ) := by
    have ht := Real.log_le_log (Real.exp_pos _) (Nat.ceil_le.mp hX)
    rwa [Real.log_exp] at ht
  have hpos : 0 < Real.log (X : ℝ) := by linarith
  let z₀ := ⌊(Real.log (X : ℝ)) ^ 30⌋₊
  let z₃ := ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊
  obtain ⟨z₁, U, D, y₀, Cm, c₁, env, htail⟩ := h₀ X hx0
  have hz : 2 ≤ z₃ := le_trans (by norm_num : 2 ≤ 100)
    (env.hz₁_100.trans (env.hz₁_le_U.trans env.hU_le_z₃))
  apply rough_sift_from_comparison_strip hz env.hz₃_le_sqrt
    (rough_sift_comparison env hlog htail) _ (h₂ X hx2 z₀)
  have hV := sieveProd_sqrt_succ_ge_div_log hc (fun z hz => (hprod z hz).1) (hx₁.trans hx1)
  let M := boxRoughMainTerm X z₀
  have hm : 0 ≤ M := boxRoughMainTerm_nonneg X z₀
  refine (h₁ X hx1).trans ?_
  calc
    C * δ * (M / Real.log (X : ℝ)) ≤ (1 / 1000 * c) * (M / Real.log (X : ℝ)) :=
      mul_le_mul_of_nonneg_right hCd (by positivity)
    _ = 1 / 1000 * (c / Real.log (X : ℝ)) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num)) hm

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open Filter

structure SieveGeometry (X z₀ z₁ U z₃ D y₀ : ℕ) (C_mert δ c₁ : ℝ) : Prop where
  hX100 : 100000 ≤ X
  hδ_pos : 0 < δ
  hδ_le : δ ≤ (1 : ℝ) / 100000
  hCmert_pos : 0 < C_mert
  hc1_pos : 0 < c₁
  hz₀_ge3 : 3 ≤ z₀
  hz₀_le_P1 : z₀ ≤ boxP1 X
  hy₀_big : 1000000 ≤ y₀
  hy₀_le_z₁ : y₀ ≤ z₁
  hz₁_100 : 100 ≤ z₁
  hz₁_le_U : z₁ ≤ U
  hU_le_z₃ : U ≤ z₃
  hz₃_le_sqrt : z₃ ≤ Nat.sqrt X
  hU_lt_z1_52 : U ≤ z₁ ^ 52
  hX_lt_z1_201 : X < z₁ ^ 201
  hU3_le_z3_2 : U ^ 3 ≤ z₃ ^ 2
  hUz3_lt_P1_4 : U * z₃ < (boxP1 X) ^ 4
  hz3_sq_lt_P1_4 : 4 * z₃ ^ 2 < (boxP1 X) ^ 4
  hP0_le_DU : (oddPrimesList y₀).prod ≤ D / U
  hP0_le_DU2 : (oddPrimesList y₀).prod ≤ D / (U * U)
  hP0_le_Dz3 : (oddPrimesList y₀).prod ≤ D / (2 * z₃)
  hP0_le_DX23 : (oddPrimesList y₀).prod ≤ D / (2 * Nat.floor ((X : ℝ) ^ ((2 : ℝ) / 3)) + 2)
  hlog_z1_ge4 : 4 ≤ Real.log (z₁ : ℝ)
  hlog_z1_ge : Real.log (X : ℝ) / 250 ≤ Real.log (z₁ : ℝ)
  hs_bottom : (70 : ℝ) ≤ Real.log ((D / U / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z₁ : ℝ)
  hz1_sq_lt_DU : z₁ ^ 2 < D / U / (oddPrimesList y₀).prod
  hs_corner : (10 : ℝ) ≤ Real.log ((D / (U * U) / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z₁ : ℝ)
  hs_diag : (10 : ℝ) ≤ Real.log ((D / (2 * z₃) / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z₁ : ℝ)
  hs_diag1 : (10 : ℝ) ≤ Real.log ((D / (2 * Nat.floor ((X : ℝ) ^ ((2 : ℝ) / 3)) + 2) / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z₁ : ℝ)
  hX13_le_D : 2 * Nat.floor ((X : ℝ) ^ ((2 : ℝ) / 3)) + 2 ≤ D
  h2z3_le_D : 2 * z₃ ≤ D
  hU2_le_D : U * U ≤ D
  hX13_sq : ∀ p : ℕ, p ^ 3 ≤ X → p ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
  hX13_prod : 12 * Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3)) / 10 * Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3)) ≤
    2 * Nat.floor ((X : ℝ) ^ ((2 : ℝ) / 3)) + 2

private lemma sieve_eventually_grows {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C ≤ (X : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

private lemma sieve_eventually_dominate {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * (X : ℝ) ^ a < (X : ℝ) ^ b := by
  filter_upwards [sieve_eventually_grows (sub_pos.mpr hab) (C + 1),
    eventually_ge_atTop (1 : ℕ)] with X hX h
  have hx : 0 < (X : ℝ) := by exact_mod_cast h
  calc C * (X : ℝ) ^ a < (X : ℝ) ^ (b - a) * (X : ℝ) ^ a :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

private lemma sieve_eventually_floor_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ a ≤ (⌊(X : ℝ) ^ b⌋₊ : ℝ) := by
  filter_upwards [sieve_eventually_dominate hab 2, sieve_eventually_grows ha 1] with X h h'
  linarith [Nat.lt_floor_add_one ((X : ℝ) ^ b)]

private lemma sieve_eventually_level (P k : ℕ) (hP : 1 ≤ P)
    {a : ℝ} (hk : (1 : ℝ) / 200 * k + a < 74 / 100) :
    ∀ᶠ X : ℕ in atTop, ∀ f : ℕ, 0 < f → (f : ℝ) ≤ 4 * (X : ℝ) ^ a →
      let D := ⌊(X : ℝ) ^ ((74 : ℝ) / 100)⌋₊
      let z := ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊
      P ≤ D / f ∧ f ≤ D ∧ z ^ k ≤ D / f / P := by
  filter_upwards [sieve_eventually_dominate hk (4 * (P : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with X h hX
  intro f hf hf' D z
  have hx : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hpos : 0 < (X : ℝ) := by linarith
  have hz : 1 ≤ z := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx (by norm_num))
  have hz' : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (by positivity)
  have hmain : z ^ k * P * f ≤ D := by
    apply Nat.le_floor
    push_cast
    calc
      (z : ℝ) ^ k * (P : ℝ) * (f : ℝ) ≤
          ((X : ℝ) ^ ((1 : ℝ) / 200)) ^ k * (P : ℝ) * (4 * (X : ℝ) ^ a) :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hz' k) (Nat.cast_nonneg _))
          hf' (Nat.cast_nonneg _) (by positivity)
      _ = (4 * (P : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 200 * k + a) := by
        rw [Real.rpow_add hpos, Real.rpow_mul_natCast hpos.le]
        ring
      _ ≤ _ := h.le
  have hmul := (Nat.le_div_iff_mul_le hf).mpr hmain
  have hp' : P ≤ D / f :=
    le_trans (Nat.le_mul_of_pos_left P (pow_pos (show 0 < z from hz) k)) hmul
  exact ⟨hp', (Nat.le_mul_of_pos_left f hP).trans ((Nat.le_div_iff_mul_le hf).mp hp'),
    (Nat.le_div_iff_mul_le hP).mpr hmul⟩

private lemma sieve_log_level {z k q : ℕ} (hz : 2 ≤ z) (h : z ^ k ≤ q) :
    (k : ℝ) ≤ Real.log (q : ℝ) / Real.log (z : ℝ) := by
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  rw [le_div_iff₀ (Real.log_pos hz'), ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

private lemma sieve_cube_floor (X : ℕ) :
    (∀ p : ℕ, p ^ 3 ≤ X → p ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 3)⌋₊) ∧
    12 * ⌊(X : ℝ) ^ ((1 : ℝ) / 3)⌋₊ / 10 * ⌊(X : ℝ) ^ ((1 : ℝ) / 3)⌋₊ ≤
      2 * ⌊(X : ℝ) ^ ((2 : ℝ) / 3)⌋₊ + 2 := by
  constructor
  · intro p hp
    apply Nat.le_floor
    have hc := Real.rpow_le_rpow (by positivity : 0 ≤ (p : ℝ) ^ 3)
      (by exact_mod_cast hp : (p : ℝ) ^ 3 ≤ (X : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast_mul (by positivity), show (↑(3 : ℕ) * (1 / 3) : ℝ) = 1 by norm_num,
      Real.rpow_one] at hc
  · let n := ⌊(X : ℝ) ^ ((1 : ℝ) / 3)⌋₊
    have hn : n ^ 2 ≤ ⌊(X : ℝ) ^ ((2 : ℝ) / 3)⌋₊ := by
      apply Nat.le_floor
      push_cast
      calc (n : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
        _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
    calc 12 * n / 10 * n ≤ (2 * n) * n := Nat.mul_le_mul_right n (by omega)
      _ = 2 * n ^ 2 := by ring
      _ ≤ _ := by omega

private lemma sieve_eventually_box {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop,
      ⌊(Real.log (X : ℝ)) ^ 30⌋₊ ≤ boxP1 X ∧
      4 * ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ ^ 2 < (boxP1 X) ^ 4 := by
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 150)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, eventually_ge_atTop (100000 : ℕ),
    sieve_eventually_dominate (by norm_num : (1 : ℝ) / 5 < 1 / 4) 8,
    sieve_eventually_dominate (by linarith : ((1 : ℝ) / 2 - δ) * 2 < 1) (4 * 8 ^ 4)]
    with X hlog hX hdom hsq
  have hX1 : 1 ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hbox := boxP1_ge_rpow_quarter_div_8 hX
  have hnn := Real.log_nonneg hX1
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity), one_mul] at hlog
  constructor
  · have hb : (⌊(Real.log (X : ℝ)) ^ 30⌋₊ : ℝ) ≤ (boxP1 X : ℝ) := by
      calc _ ≤ (Real.log (X : ℝ)) ^ 30 := Nat.floor_le (by positivity)
        _ ≤ ((X : ℝ) ^ ((1 : ℝ) / 150)) ^ 30 := pow_le_pow_left₀ hnn hlog _
        _ = (X : ℝ) ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
        _ ≤ _ := by linarith
    exact_mod_cast hb
  · let z := ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊
    have hs' : 4 * (z : ℝ) ^ 2 < (boxP1 X : ℝ) ^ 4 := by
      calc _ ≤ 4 * ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.floor_le (by positivity)) _) (by norm_num)
        _ < ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) ^ 4 := by
          rw [div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
            ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
          push_cast
          norm_num at hsq ⊢
          linarith
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hbox _
    exact_mod_cast hs'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem eventually_sieveGeometry {C_mert δ c₁ : ℝ} {y₀ : ℕ}
    (hC : 0 < C_mert) (hd : 0 < δ) (hd' : δ ≤ 1 / 100000)
    (hc : 0 < c₁) (hy : 1000000 ≤ y₀) :
    ∀ᶠ X : ℕ in atTop, SieveGeometry X ⌊(Real.log (X : ℝ)) ^ 30⌋₊
      ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊ ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊
      ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ ⌊(X : ℝ) ^ ((74 : ℝ) / 100)⌋₊ y₀ C_mert δ c₁ := by
  let P := (oddPrimesList y₀).prod
  have hP : 1 ≤ P := oddPrimesList_prod_pos _
  have hlog : ∀ᶠ X : ℕ in atTop, 1000 ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1000)
  filter_upwards [eventually_ge_atTop (100000 : ℕ), hlog, sieve_eventually_box hd,
    sieve_eventually_grows (by norm_num : (0 : ℝ) < 1 / 200) y₀,
    sieve_eventually_floor_lower (by norm_num : (0 : ℝ) < 499 / 100000)
      (by norm_num : (499 : ℝ) / 100000 < 1 / 200),
    sieve_eventually_floor_lower (by norm_num : (0 : ℝ) < 49 / 100)
      (by linarith : (49 : ℝ) / 100 < 1 / 2 - δ),
    sieve_eventually_level P 70 hP (a := 1 / 4 + δ) (by push_cast; linarith),
    sieve_eventually_level P 10 hP (a := (1 / 4 + δ) * 2) (by push_cast; linarith),
    sieve_eventually_level P 10 hP (a := 1 / 2 - δ) (by push_cast; linarith),
    sieve_eventually_level P 10 hP (a := 2 / 3) (by norm_num)]
    with X hX hl hbox hyz hz hz' hbot hcorner hdiag hdiag'
  let z₀ := ⌊(Real.log (X : ℝ)) ^ 30⌋₊
  let z₁ := ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊
  let U := ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊
  let z₃ := ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊
  let H := ⌊(X : ℝ) ^ ((2 : ℝ) / 3)⌋₊
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hx : 0 < (X : ℝ) := by linarith
  have h₀ : 3 ≤ z₀ := by
    apply Nat.le_floor
    have hpow := pow_le_pow_right₀ (show 1 ≤ Real.log (X : ℝ) by linarith only [hl]) (by decide : 1 ≤ 30)
    rw [pow_one] at hpow
    exact le_trans (by push_cast; linarith only [hl]) hpow
  have hy' : y₀ ≤ z₁ := Nat.le_floor hyz
  have hz100 : 100 ≤ z₁ := by omega
  have hzU : z₁ ≤ U := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith))
  have hUz : U ≤ z₃ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith))
  have hU : 0 < U := by omega
  have h3 : 0 < z₃ := by omega
  have hUf : (U : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 + δ) := Nat.floor_le (by positivity)
  have h3f : (z₃ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := Nat.floor_le (by positivity)
  have h3sqrt : z₃ ≤ Nat.sqrt X := by
    apply Nat.le_sqrt.mpr
    have hle : (z₃ : ℝ) * z₃ ≤ (X : ℝ) := by
      calc _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
            mul_le_mul h3f h3f (by positivity) (by positivity)
        _ ≤ (X : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hx]
          exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
        _ = _ := Real.rpow_one _
    exact_mod_cast hle
  have hu52 : U ≤ z₁ ^ 52 := by
    have hle : (U : ℝ) ≤ (z₁ : ℝ) ^ 52 := by
      refine hUf.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hz 52))
      rw [← Real.rpow_mul_natCast hx.le]
      exact Real.rpow_le_rpow_of_exponent_le hX1.le (by push_cast; linarith)
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]; exact hle
  have hx201 : X < z₁ ^ 201 := by
    have hle : (X : ℝ) < (z₁ : ℝ) ^ 201 := by
      calc _ = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ < ((X : ℝ) ^ ((499 : ℝ) / 100000)) ^ 201 := by
          rw [← Real.rpow_mul_natCast hx.le]
          exact Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hz _
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow]; exact hle
  have hu32 : U ^ 3 ≤ z₃ ^ 2 := by
    have hle : (U : ℝ) ^ 3 ≤ (z₃ : ℝ) ^ 2 := by
      refine (pow_le_pow_left₀ (by positivity) hUf 3).trans (le_trans ?_
        (pow_le_pow_left₀ (by positivity) hz' 2))
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le]
      exact Real.rpow_le_rpow_of_exponent_le hX1.le (by push_cast; linarith)
    exact_mod_cast hle
  have huzbox : U * z₃ < (boxP1 X) ^ 4 := by
    calc U * z₃ ≤ z₃ * z₃ := Nat.mul_le_mul_right _ hUz
      _ ≤ 4 * z₃ ^ 2 := by rw [sq]; omega
      _ < _ := hbox.2
  have hzlog : Real.log (X : ℝ) / 250 ≤ Real.log (z₁ : ℝ) := by
    have hlg := Real.log_le_log (by positivity) hz
    rw [Real.log_rpow hx] at hlg
    change (499 : ℝ) / 100000 * Real.log (X : ℝ) ≤ Real.log (z₁ : ℝ) at hlg
    linarith only [hlg, hl]
  obtain ⟨hPb, _, hzb⟩ := hbot U hU (by linarith only [hUf, Real.rpow_nonneg hx.le ((1 : ℝ) / 4 + δ)])
  obtain ⟨hPc, hDc, hzc⟩ := hcorner (U * U) (Nat.mul_pos hU hU) (by
    rw [Nat.cast_mul, ← sq, show (((1 : ℝ) / 4 + δ) * 2) =
      ((1 : ℝ) / 4 + δ) * ↑(2 : ℕ) by norm_num, Real.rpow_mul_natCast hx.le]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hUf 2).trans (by linarith only [sq_nonneg ((X : ℝ) ^ ((1 : ℝ) / 4 + δ))]))
  obtain ⟨hPd, hDd, hzd⟩ := hdiag (2 * z₃) (by omega) (by
    push_cast
    linarith only [h3f, Real.rpow_nonneg hx.le ((1 : ℝ) / 2 - δ)])
  obtain ⟨hPd', hDd', hzd'⟩ := hdiag' (2 * H + 2) (by omega) (by
    push_cast
    have hH : (H : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
    linarith only [hH, Real.one_le_rpow hX1.le (by norm_num : (0 : ℝ) ≤ 2 / 3)])
  have hz2 : 2 ≤ z₁ := by omega
  exact ⟨hX, hd, hd', hC, hc, h₀, hbox.1, hy, hy', hz100, hzU, hUz, h3sqrt, hu52, hx201,
    hu32, huzbox, hbox.2, hPb, hPc, hPd, hPd', by linarith only [hl, hzlog], hzlog,
    by simpa only [Nat.cast_ofNat] using sieve_log_level hz2 hzb,
    lt_of_lt_of_le (pow_lt_pow_right₀ (by omega : 1 < z₁) (by decide : 2 < 70)) hzb,
    by simpa only [Nat.cast_ofNat] using sieve_log_level hz2 hzc,
    by simpa only [Nat.cast_ofNat] using sieve_log_level hz2 hzd,
    by simpa only [Nat.cast_ofNat] using sieve_log_level hz2 hzd',
    hDd', hDd, hDc, (sieve_cube_floor X).1, (sieve_cube_floor X).2⟩

open Filter
open scoped Topology

private lemma eventually_mertens_errors {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ a : ℕ in atTop,
      C * (a : ℝ) ^ (-(7 : ℝ) / 32) ≤ 1 / Real.log (a : ℝ) ∧
      Real.exp (C * (a : ℝ) ^ (-(7 : ℝ) / 32)) ≤ 1 + δ := by
  have hp : (0 : ℝ) < 7 / 32 := by norm_num
  have hlog := (isLittleO_log_rpow_atTop hp).bound (show 0 < 1 / C by positivity)
  have he : Tendsto (fun x : ℝ => Real.exp (C * x ^ (-(7 : ℝ) / 32))) atTop (𝓝 1) := by
    simpa only [neg_div, mul_zero, Real.exp_zero] using
      ((tendsto_rpow_neg_atTop hp).const_mul C).rexp
  suffices h : ∀ᶠ x : ℝ in atTop, C * x ^ (-(7 : ℝ) / 32) ≤ 1 / Real.log x ∧
      Real.exp (C * x ^ (-(7 : ℝ) / 32)) ≤ 1 + δ from tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlog,
    he.eventually (ge_mem_nhds (show 1 < 1 + δ by linarith))] with x hx hl hxδ
  refine ⟨?_, hxδ⟩
  have hx0 : 0 < x := by linarith
  have hL := Real.log_pos hx
  have hr : 0 < x ^ ((7 : ℝ) / 32) := by positivity
  simp only [Real.norm_eq_abs, abs_of_pos hL, abs_of_pos hr] at hl
  rw [neg_div, Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_div_iff₀ hr hL]
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hC] at hl
  linarith

private lemma mertens_corner_logs {L δ : ℝ} {U z₃ : ℕ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100000) (hL : 1000 ≤ L) (hdL : 3 ≤ δ * L)
    (hU : 1 ≤ U) (hUz : U ≤ z₃)
    (hUlog : Real.log (U : ℝ) ≤ (1 / 4 + δ) * L)
    (hzlog : (1 / 2 - δ) * L - Real.log 2 ≤ Real.log (z₃ : ℝ)) :
    L / 5 ≤ Real.log ((z₃ / U : ℕ) : ℝ) ∧
    Real.log ((U + 1 : ℕ) : ℝ) / Real.log ((z₃ / U : ℕ) : ℝ) ≤ 1 + 20 * δ := by
  let a := z₃ / U
  have ha : 1 ≤ a := Nat.div_pos hUz hU
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hz0 : (0 : ℝ) < z₃ := by exact_mod_cast hU.trans hUz
  have h2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  -- The integer quotient costs at most a factor of two.
  have hz : z₃ ≤ U * (2 * a) :=
    (Nat.lt_mul_div_succ z₃ hU).le.trans (Nat.mul_le_mul_left U (by change a + 1 ≤ 2 * a; omega))
  have hlog := Real.log_le_log hz0 (show (z₃ : ℝ) ≤ U * (2 * (a : ℝ)) by exact_mod_cast hz)
  rw [Real.log_mul hU0.ne' (by positivity), Real.log_mul (by norm_num) ha0.ne'] at hlog
  have haL : L / 5 ≤ Real.log (a : ℝ) := by
    linarith only [hzlog, hUlog, hlog, h2, hL, mul_le_mul_of_nonneg_right hδ' (by linarith : 0 ≤ L)]
  refine ⟨haL, (div_le_iff₀ (show 0 < Real.log (a : ℝ) by linarith only [haL, hL])).mpr ?_⟩
  have hu := Real.log_le_log (by positivity : (0 : ℝ) < ((U + 1 : ℕ) : ℝ))
    (show ((U + 1 : ℕ) : ℝ) ≤ 2 * (U : ℝ) by exact_mod_cast (by omega : U + 1 ≤ 2 * U))
  rw [Real.log_mul (by norm_num) hU0.ne'] at hu
  linarith only [hu, hzlog, hUlog, hlog, h2, hdL, mul_le_mul_of_nonneg_left haL hδ.le]

/-- The three Mertens estimates for the floor cutoffs, in the order used by `SieveEnv`. -/
theorem eventually_sieve_mertens {δ C_mert : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ (1 : ℝ) / 100000) (hCmert_pos : 0 < C_mert)
    (hmert_ratio : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      sieveProd y / sieveProd z ≤
        Real.exp (C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ))) :
    ∀ᶠ X : ℕ in atTop,
      let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
      let U := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ))
      let z₃ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
      (∀ a : ℕ, z₁ ≤ a → C_mert * (a : ℝ) ^ (-(7 : ℝ) / 32) ≤ 1 / Real.log (a : ℝ)) ∧
      sieveProd z₁ ≤ 300 * sieveProd (Nat.sqrt X + 1) ∧
      (∑ p ∈ (Finset.Icc (z₃ / U) U).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) ≤ 30 * δ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_mertens_errors hCmert_pos hδ_pos)
  have ht : Tendsto (fun X : ℕ => Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
      tendsto_natCast_atTop_atTop)
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, ht.eventually (eventually_ge_atTop N),
    ht.eventually (eventually_ge_atTop 5), hlog.eventually (eventually_ge_atTop 1000),
    hlog.eventually (eventually_ge_atTop (3 / δ))] with X hX hN₁ hz₁ hL hd
  let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
  let U := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ))
  let z₃ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
  change N ≤ z₁ at hN₁
  change 5 ≤ z₁ at hz₁
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hzbig : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) :=
    (show (2 : ℝ) ≤ z₁ by exact_mod_cast (by omega : 2 ≤ z₁)).trans (Nat.floor_le (by positivity))
  have hzlog := log_floor_rpow_bounds (by omega : 2 ≤ X) (by norm_num) hzbig
  have hratio (y z : ℕ) (hy : z₁ ≤ y) (hyz : y ≤ z) :
      sieveProd y / sieveProd z ≤ (1 + δ) * (Real.log (z : ℝ) / Real.log (y : ℝ)) := by
    have hly := Real.log_nonneg (show (1 : ℝ) ≤ y by exact_mod_cast (by omega : 1 ≤ y))
    have hlz := Real.log_nonneg (show (1 : ℝ) ≤ z by exact_mod_cast (by omega : 1 ≤ z))
    exact (hmert_ratio y z (hz₁.trans hy) hyz).trans
      (mul_le_mul_of_nonneg_right (hN y (hN₁.trans hy)).2 (div_nonneg hlz hly))
  refine ⟨fun a ha => (hN a (hN₁.trans ha)).1, ?_, ?_⟩
  · by_cases hz : z₁ ≤ Nat.sqrt X + 1
    · have hs : 2 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
      have hsX : Nat.sqrt X + 1 ≤ X := by nlinarith only [hs, Nat.sqrt_le X]
      have hls := Real.log_le_log (by positivity : (0 : ℝ) < ((Nat.sqrt X + 1 : ℕ) : ℝ))
        (show ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ X by exact_mod_cast hsX)
      have hlz := Real.log_pos (show (1 : ℝ) < z₁ by exact_mod_cast (by omega : 1 < z₁))
      have hr : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (z₁ : ℝ) ≤ 250 := by
        rw [div_le_iff₀ hlz]
        linarith only [hls, hL, hzlog.1, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (div_le_iff₀ (sieveProd_pos _)).mp ((hratio z₁ _ le_rfl hz).trans ?_)
      exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1 + δ)).trans (by linarith)
    · exact (sieveProd_antitone (le_of_not_ge hz)).trans
        (le_mul_of_one_le_left (sieveProd_pos _).le (by norm_num))
  · have hzU : z₁ ≤ U :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have hUz : U ≤ z₃ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have hUb : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 + δ) :=
      hzbig.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have hzb : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
      hUb.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have hdL : 3 ≤ δ * Real.log (X : ℝ) := (div_le_iff₀' hδ_pos).mp hd
    obtain ⟨haL, hr⟩ := mertens_corner_logs hδ_pos hδ_le hL hdL (by omega : 1 ≤ U) hUz
      (log_floor_rpow_bounds (by omega : 2 ≤ X) (by positivity) hUb).2
      (log_floor_rpow_bounds (by omega : 2 ≤ X) (by linarith) hzb).1
    have ha : z₁ ≤ z₃ / U := by
      have hp : (0 : ℝ) < z₁ := by exact_mod_cast (by omega : 0 < z₁)
      have hq : (0 : ℝ) < ((z₃ / U : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_pos hUz (by omega)
      exact_mod_cast (Real.log_le_log_iff hp hq).mp (by linarith only [haL, hL, hzlog.2])
    by_cases hab : z₃ / U ≤ U
    · refine (sum_rho_div_primes_Icc_le (hz₁.trans ha) hab).trans ?_
      have hb := (hratio _ (U + 1) ha (Nat.le_succ_of_le hab)).trans
        (mul_le_mul_of_nonneg_left hr (by positivity))
      linarith only [hb, hδ_pos, mul_le_mul_of_nonneg_left hδ_le hδ_pos.le]
    · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hab), Finset.filter_empty, Finset.sum_empty]
      positivity

open Filter

private lemma sieve_scale_lower {Y L V M c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hv : c / L ≤ V) (hm : Y / (128 * L) ≤ M) (hy : 0 ≤ Y) :
    c * Y / (128 * L ^ 2) ≤ V * M := by
  calc
    _ = (c / L) * (Y / (128 * L)) := by ring
    _ ≤ _ := mul_le_mul hv hm (by positivity) ((by positivity : 0 ≤ c / L).trans hv)

private lemma sieve_tail_II {X z₀ : ℕ} {c : ℝ} (hX : 100000 ≤ X) (hc : 0 < c)
    (hlog : (10 : ℝ) ^ 12 / Real.log (X : ℝ) ≤ c / 10000)
    (hv : c / Real.log (X : ℝ) ≤ sieveProd (Nat.sqrt X + 1))
    (hm : (X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)) ≤ boxRoughMainTerm X z₀) :
    52 * ((8 * (Nat.log 2 (X + 1) + 1) : ℕ) : ℝ) ^ 2 *
      ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) ≤
      ((1 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ := by
  let L := Real.log (X : ℝ)
  let Y := (X : ℝ) ^ ((3 : ℝ) / 4)
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hl : 10 ≤ L := log_X_ge_ten hX
  have hp : 0 < L := by linarith
  have hk : ((8 * (Nat.log 2 (X + 1) + 1) : ℕ) : ℝ) ≤ 48 * L := by
    have h := nat_log2_add_one_le_three_log (X := X+1) (by omega)
    have hxx : ((X+1 : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
      have hxr : (100000 : ℝ) ≤ X := by exact_mod_cast hX
      push_cast; nlinarith
    have hlogx := Real.log_le_log (by positivity) hxx
    rw [Real.log_pow] at hlogx
    push_cast at h hlogx ⊢
    unfold L
    linarith
  have hcL : 10 ^ 12 ≤ c / 10000 * L := (div_le_iff₀ hp).mp hlog
  have hsq : (52 : ℝ) * 48 ^ 2 * 128 ≤ c / 10000 * L ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hcL hp.le
    nlinarith
  calc
    _ ≤ 52 * (48 * L) ^ 2 * (Y / L ^ 6) := by gcongr
    _ = (52 * 48 ^ 2 * 128) * (Y / (128 * L ^ 4)) := by field_simp
    _ ≤ (c / 10000 * L ^ 2) * (Y / (128 * L ^ 4)) := by gcongr
    _ = 1 / 10000 * (c * Y / (128 * L ^ 2)) := by field_simp
    _ ≤ _ := by
      rw [mul_assoc (1 / 10000 : ℝ)]
      exact mul_le_mul_of_nonneg_left (sieve_scale_lower hp hc hv hm hy) (by norm_num)

private lemma sieve_sq_arithmetic {K P R T B H Q Z : ℝ}
    (_hk : 0 ≤ K) (hp : 0 ≤ P) (hr : 0 ≤ R) (_ht : 0 ≤ T)
    (hh : 0 ≤ H) (hq : 0 ≤ Q) (hz : 0 < Z) (hb : Z / 2 ≤ B)
    (hk' : K ≤ H) (hp' : P ≤ Q) (hr' : R ≤ 2 * Q) (ht' : T ≤ H / Z) :
    (2 * K * R + K * P) / B + 2 * T * R +
      6 * 2 ^ 201 * (K / B + T) * R ≤ (14 + 36 * 2 ^ 201) * (H * Q / Z) := by
  have hb' : 0 < B := by linarith
  calc
    _ ≤ (2 * H * (2 * Q) + H * Q) / (Z / 2) + 2 * (H / Z) * (2 * Q) +
        6 * 2 ^ 201 * (H / (Z / 2) + H / Z) * (2 * Q) := by gcongr
    _ = _ := by ring

set_option maxRecDepth 4096 in
private lemma sieve_sq_decay (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop,
      let Z := (X : ℝ) ^ ((1 : ℝ) / 200)
      4 ≤ Z ∧ (14 + 36 * 2 ^ 201 : ℝ) * 128 * 100000 * Real.log (X : ℝ) ^ 2 ≤ c * Z := by
  let A : ℝ := (14 + 36 * 2 ^ 201) * 128 * 100000
  obtain ⟨N, hn, hN⟩ := eventually_mul_log_add_one_pow_le_rpow (4 + A / c) 2
    (by norm_num : (0 : ℝ) < 1 / 200)
  filter_upwards [eventually_ge_atTop N] with X hx
  have hl := log_X_ge_ten (hn.trans hx)
  have hp : 0 < A / c := by unfold A; positivity
  have ho : 1 ≤ (Real.log (X : ℝ) + 1) ^ 2 := by nlinarith
  have he := hN X hx
  refine ⟨le_trans ?_ he, ?_⟩
  · nlinarith
  · rw [← div_le_iff₀' hc, mul_div_right_comm]
    exact le_trans (mul_le_mul (by linarith : A / c ≤ 4 + A / c)
      (by nlinarith : Real.log (X : ℝ) ^ 2 ≤ (Real.log (X : ℝ) + 1) ^ 2)
      (sq_nonneg _) (by linarith)) he

private lemma sieve_sq_tail {X z₀ : ℕ} {c : ℝ} (hX : 100000 ≤ X) (hc : 0 < c)
    (hv : c / Real.log (X : ℝ) ≤ sieveProd (Nat.sqrt X + 1))
    (hm : (X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)) ≤ boxRoughMainTerm X z₀)
    (hdecay : let Z := (X : ℝ) ^ ((1 : ℝ) / 200)
              4 ≤ Z ∧ (14 + 36 * 2 ^ 201 : ℝ) * 128 * 100000 * Real.log (X : ℝ) ^ 2 ≤ c * Z) :
    let z₁ := ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊
    ((2 : ℝ) * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) + (boxK X : ℝ) * (boxP2 X : ℝ)) /
      ((z₁ : ℝ) - 1) + 2 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) * ((boxRoughs X z₀).card : ℝ) +
      6 * (2 : ℝ) ^ 201 * ((boxK X : ℝ) / ((z₁ : ℝ) - 1) + (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)) *
        ((boxRoughs X z₀).card : ℝ) ≤
      ((1 : ℝ) / 100000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ := by
  let Z := (X : ℝ) ^ ((1 : ℝ) / 200)
  let H := (X : ℝ) ^ ((1 : ℝ) / 2)
  let Q := (X : ℝ) ^ ((1 : ℝ) / 4)
  let Y := (X : ℝ) ^ ((3 : ℝ) / 4)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hX0 : (0 : ℝ) < X := by linarith
  have hz : 4 ≤ Z := hdecay.1
  have hz' : 0 < Z := by linarith
  have hb : Z / 2 ≤ (⌊Z⌋₊ : ℝ) - 1 := by linarith [Nat.lt_floor_add_one Z]
  have hp := boxP2_le_rpow_quarter hX
  have hq : 1 ≤ Q := Real.one_le_rpow hX1 (by norm_num)
  have hr : ((boxRoughs X z₀).card : ℝ) ≤ 2 * Q := by
    have hs : boxRoughs X z₀ ⊆ Finset.range (boxP2 X + 1) := by
      intro b hb'
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb').1).2)
    have ht := Finset.card_le_card hs
    rw [Finset.card_range] at ht
    have ht' : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ) + 1 := by exact_mod_cast ht
    change (boxP2 X : ℝ) ≤ Q at hp
    linarith
  have ht : (⌊(X : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ≤ H / Z := by
    refine le_trans (Nat.floor_le (by positivity)) ((le_div_iff₀ hz').mpr ?_)
    unfold H Z
    rw [← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hprod : H * Q = Y := by
    unfold H Q Y
    rw [← Real.rpow_add hX0]
    norm_num
  have hl : 0 < Real.log (X : ℝ) := by linarith [log_X_ge_ten hX]
  refine (sieve_sq_arithmetic (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by linarith) hz' hb (boxK_le_rpow_half hX) hp hr ht).trans ?_
  rw [hprod, mul_assoc (1 / 100000 : ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sieve_scale_lower hl hc hv hm (by positivity))
    (by norm_num : (0 : ℝ) ≤ 1 / 100000))
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hfin := mul_le_mul_of_nonneg_right hdecay.2 hy
  change (14 + 36 * 2 ^ 201 : ℝ) * (Y / Z) ≤ 1 / 100000 * (c * Y / (128 * Real.log (X : ℝ) ^ 2))
  field_simp
  linarith only [hfin]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem eventually_sieve_env (hII : TypeIIBoxCancellationProp) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1 / 100000) :
    ∀ᶠ X : ℕ in atTop,
      let z₀ := ⌊(Real.log (X : ℝ)) ^ 30⌋₊
      let z₁ := ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊
      let U := ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊
      let z₃ := ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊
      let D := ⌊(X : ℝ) ^ ((74 : ℝ) / 100)⌋₊
      ∃ (y₀ : ℕ) (C c : ℝ), SieveEnv X z₀ z₁ U z₃ D y₀ C δ c := by
  obtain ⟨c, _, hc, _, hglobal⟩ := sieveProd_global_bounds
  obtain ⟨C, hC, hratio⟩ := sieveProd_ratio_bounds
  obtain ⟨y₀, hy, hrosser⟩ := rosser_err_between_bounds
  have hgeom := eventually_sieveGeometry hC hd hd' hc hy
  have hmert := eventually_sieve_mertens hd hd' hC (fun y z h5 hyz => (hratio y z h5 hyz).2)
  obtain ⟨XA, _, hA⟩ := boxRoughCount_typeI_74
  obtain ⟨XB, _, hB⟩ := boxModel_typeI_74_bound
  obtain ⟨XM, _, hM⟩ := boxMainTerm_lower
  obtain ⟨XT, _, hT⟩ := hII δ hd (by linarith)
  have hlim : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hgeom, hmert, eventually_ge_atTop XA, eventually_ge_atTop XB,
    eventually_ge_atTop XM, eventually_ge_atTop XT, sieve_sq_decay c hc,
    hlim.eventually (eventually_ge_atTop (10 ^ 12 / (c / 10000)))]
    with X g hmer ha hb hm ht hs hl
  obtain ⟨hsmall, hsieve, hcorner⟩ := hmer
  let z₀ := ⌊(Real.log (X : ℝ)) ^ 30⌋₊
  have hv := sieveProd_sqrt_succ_ge_div_log hc (fun z hz => (hglobal z hz).1) g.hX100
  have hm' := (hM X hm).trans (boxRoughMainTerm_ge_boxMainTerm g.hz₀_le_P1)
  have hpos : 0 < Real.log (X : ℝ) := by linarith [log_X_ge_ten g.hX100]
  have hlog : (10 : ℝ) ^ 12 / Real.log (X : ℝ) ≤ c / 10000 := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < c / 10000)).mp hl
  refine ⟨y₀, C, c, {
    hX100 := g.hX100
    hδ_pos := g.hδ_pos
    hδ_le := g.hδ_le
    hCmert_pos := g.hCmert_pos
    hc1_pos := g.hc1_pos
    hz₀_ge3 := g.hz₀_ge3
    hz₀_le_P1 := g.hz₀_le_P1
    hy₀_big := g.hy₀_big
    hy₀_le_z₁ := g.hy₀_le_z₁
    hz₁_100 := g.hz₁_100
    hz₁_le_U := g.hz₁_le_U
    hU_le_z₃ := g.hU_le_z₃
    hz₃_le_sqrt := g.hz₃_le_sqrt
    hU_lt_z1_52 := g.hU_lt_z1_52
    hX_lt_z1_201 := g.hX_lt_z1_201
    hU3_le_z3_2 := g.hU3_le_z3_2
    hUz3_lt_P1_4 := g.hUz3_lt_P1_4
    hz3_sq_lt_P1_4 := g.hz3_sq_lt_P1_4
    hP0_le_DU := g.hP0_le_DU
    hP0_le_DU2 := g.hP0_le_DU2
    hP0_le_Dz3 := g.hP0_le_Dz3
    hP0_le_DX23 := g.hP0_le_DX23
    hlog_z1_ge4 := g.hlog_z1_ge4
    hlog_z1_ge := g.hlog_z1_ge
    hs_bottom := g.hs_bottom
    hz1_sq_lt_DU := g.hz1_sq_lt_DU
    hs_corner := g.hs_corner
    hs_diag := g.hs_diag
    hs_diag1 := g.hs_diag1
    hX13_le_D := g.hX13_le_D
    h2z3_le_D := g.h2z3_le_D
    hU2_le_D := g.hU2_le_D
    hX13_sq := g.hX13_sq
    hX13_prod := g.hX13_prod
    hsmall_mert := hsmall
    hmert_ratio := fun y z h5 hyz => (hratio y z h5 hyz).2
    hrosser := hrosser
    hsieve_z1_le := hsieve
    hcorner_harm := hcorner
    hW_lo := hv
    hM_lo := hm'
    hErrA := hA X ha
    hErrB := (hB X hb z₀).trans (le_of_eq (by ring))
    hTypeII := hT X ht
    hlog_tail := hlog
    hsq_tail := sieve_sq_tail g.hX100 hc hv hm' hs
    hTII_sum_tail := sieve_tail_II g.hX100 hc hlog hv hm' }⟩

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

namespace DeepLevel

noncomputable section

variable {X z₀ z U w D y r : ℕ} {C δ c : ℝ}

def diff (X z₀ n : ℕ) : ℝ := (boxRoughCount X z₀ n : ℝ) - boxModel X z₀ n
def mass (X z₀ n : ℕ) : ℝ := (boxRoughCount X z₀ n : ℝ) + boxModel X z₀ n
def W (d : ℕ) : ℝ := (rho d : ℝ) / (d : ℝ)
def K (X : ℕ) := 8 * (Nat.log 2 (X + 1) + 1)
def cost (X : ℕ) : ℝ := (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6
def scale (X z₀ : ℕ) : ℝ := sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀
def I (z j : ℕ) := Finset.Ico (geomPt11 z j) (geomPt11 z (j + 1))

lemma mass_nn (X z₀ n : ℕ) : 0 ≤ mass X z₀ n :=
  (add_nonneg (Nat.cast_nonneg _) (boxModel_nonneg X z₀ n))

lemma diff_le (X z₀ n : ℕ) : |diff X z₀ n| ≤ mass X z₀ n := by
  unfold diff mass
  have := boxModel_nonneg X z₀ n
  exact (abs_sub ..).trans (by rw [abs_of_nonneg this, abs_of_nonneg (Nat.cast_nonneg _) ])

lemma W_nn (d : ℕ) : 0 ≤ W d := by unfold W; positivity

lemma I_lo (z j : ℕ) : z ≤ geomPt11 z j := by
  simpa only [geomPt11_zero] using geomPt11_mono (a := z) (Nat.zero_le j)

lemma I_unique {a i j : ℕ} (hi : a ∈ I z i) (hj : a ∈ I z j) : i = j := by
  obtain ⟨hai, hia⟩ := Finset.mem_Ico.mp hi
  obtain ⟨haj, hja⟩ := Finset.mem_Ico.mp hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((not_lt_of_ge ((geomPt11_mono h).trans haj)) hia)
  · exact h
  · exact False.elim ((not_lt_of_ge ((geomPt11_mono h).trans hai)) hja)

lemma I_exist {a : ℕ} (hz : 100 ≤ z) (ha : z ≤ a) (hx : a ≤ X) :
    ∃ j ∈ Finset.range (K X), a ∈ I z j := by
  obtain ⟨j, ⟨hj, hlo, hhi⟩, _⟩ := geomPt11_unique_cell hz (geomPt11_exceeds hz) ha hx
  exact ⟨j, Finset.mem_range.mpr hj, Finset.mem_Ico.mpr ⟨hlo, hhi⟩⟩

def us (z U w r j i : ℕ) := (buchstabActive z U w r).filter (fun u =>
  u ∈ I z i ∧ geomPt11 z (j + 1) ≤ u.minFac ∧
    U ≤ geomPt11 z j * u ∧ (geomPt11 z (j + 1) - 1) * u ≤ w)

def ps (z j : ℕ) := (I z j).filter Nat.Prime

def cell (z U w r j i : ℕ) :=
  (ps z j ×ˢ us z U w r j i).image (fun t => t.1 * t.2)

lemma cell_mem {j i d : ℕ} :
    d ∈ cell z U w r j i ↔ ∃ p ∈ ps z j, ∃ u ∈ us z U w r j i, p * u = d := by
  simp only [cell, Finset.mem_image, Prod.exists, Finset.mem_product]
  exact by aesop

lemma active_large {u : ℕ} (hz : 100 ≤ z) (hu : z ≤ U) (hr : 1 ≤ r)
    (hm : u ∈ buchstabActive z U w r) : z ≤ u := by
  have hp := buchstabActive_props (by omega) (by omega) r u hm
  exact (show z ≤ z ^ r by simpa using Nat.pow_le_pow_right (by omega : 0 < z) hr).trans hp.2.2.2.2.2.2

lemma cell_member {d j i : ℕ} (hz : 100 ≤ z) (hu : z ≤ U) (hr : 1 ≤ r)
    (hd : d ∈ cell z U w r j i) :
    d ∈ buchstabTypeII z U w r ∧ d.minFac ∈ I z j ∧ d / d.minFac ∈ I z i := by
  obtain ⟨p, hp, u, hmu, rfl⟩ := cell_mem.mp hd
  obtain ⟨hpi, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hm, hui, hth, hlo, hhi⟩ := Finset.mem_filter.mp hmu
  have hzul := active_large hz hu hr hm
  have hpl := Finset.mem_Ico.mp hpi
  have hpp : p ∈ (Finset.Icc z (buchstabThr w u - 1)).filter Nat.Prime := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(I_lo z j).trans hpl.1, ?_⟩, hpr⟩
    rw [buchstabThr, ite_eq_right (by omega : u ≠ 1)]
    omega
  have hmf : (p * u).minFac = p := by
    rw [mul_comm]; exact minFac_mul_eq_of_buchstab (by omega) (by omega) hm hpp
  rw [hmf, Nat.mul_div_cancel_left _ hpr.pos]
  refine ⟨Finset.mem_biUnion.mpr ⟨u, hm, Finset.mem_image.mpr ⟨p, ?_, mul_comm _ _⟩⟩, hpi, hui⟩
  rw [Finset.mem_filter, mul_comm]
  exact ⟨hpp, hlo.trans (Nat.mul_le_mul_right u hpl.1), (Nat.mul_le_mul_right u (by omega)).trans hhi⟩

lemma transfer {A M : ℕ} (env : SieveEnv X z₀ z U w D y C δ c)
    (hzA : z ≤ A) (hM_ge_U : U ≤ M) (hM_le_z3 : M ≤ w) (s : Finset ℕ)
    (hsub_c : s ⊆ Finset.Icc M (2 * M))
    (hα_spec : TypeIIAlphaSpec X M (fun d => if d ∈ s then (1 : ℝ) else 0)) :
    |∑ d ∈ s, ∑ m ∈ siftSet (X / d) A, diff X z₀ (d * m)| ≤ cost X := by
  let α : ℕ → ℝ := fun d => if d ∈ s then 1 else 0
  let β : ℕ → ℝ := fun m => if m ∈ siftSet X A then 1 else 0
  let Δ := diff X z₀
  have hU100 := env.hz₁_100.trans env.hz₁_le_U
  have hβ_bd : ∀ r, |β r| ≤ 1 := fun r => by dsimp only [β]; split_ifs <;> norm_num
  have hβ_rough : ∀ r, β r ≠ 0 → ∀ p, Nat.Prime p → p < z → ¬ p ∣ r := by
    intro r hr p hp hpz
    have hrm : r ∈ siftSet X A := by
      by_contra hnot; exact hr (by dsimp only [β]; exact ite_eq_right hnot)
    have hz1_le_B : z ≤ A := hzA
    exact (Finset.mem_filter.mp hrm).2 p hp (lt_of_lt_of_le hpz hz1_le_B)
  have hsum_eq : (∑ p ∈ s, ∑ m ∈ siftSet (X / p) A, Δ (p * m)) =
      ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * Δ (d * m) else 0 := by
    have h1 : (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
          if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * Δ (d * m) else 0) =
        ∑ d ∈ s, ∑ m ∈ Finset.Icc 1 (X / M),
          if 2 ≤ d * m ∧ d * m ≤ X then β m * Δ (d * m) else 0 := by
      rw [← Finset.sum_subset hsub_c]
      · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun m _ => ?_
        have hα1 : α p = 1 := by dsimp only [α]; exact ite_eq_left hp
        rw [hα1, one_mul]
      · intro d _ hdnot
        refine Finset.sum_eq_zero fun m _ => ?_
        have hα0 : α d = 0 := by dsimp only [α]; exact ite_eq_right hdnot
        rw [hα0, zero_mul, zero_mul, ite_self]
    rw [h1]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpI := Finset.mem_Icc.mp (hsub_c hp)
    have hp_pos : 0 < p := by omega
    have hsub_m : siftSet (X / p) A ⊆ Finset.Icc 1 (X / M) := fun m hm => by
      have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      exact Finset.mem_Icc.mpr ⟨by omega, hmI.2.trans (Nat.div_le_div_left hpI.1 (by omega))⟩
    symm
    rw [← Finset.sum_subset hsub_m]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hpm_le : p * m ≤ X := by
        have := (Nat.le_div_iff_mul_le hp_pos).mp hmI.2; linarith
      have hpm_ge : 2 ≤ p * m := by nlinarith [hpI.1, hmI.1]
      have hβ1 : β m = 1 := by
        dsimp only [β]
        have hmX : m ∈ siftSet X A := by
          unfold siftSet at hm ⊢
          rcases Finset.mem_filter.mp hm with ⟨_, hmr⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmI.1, hmI.2.trans (Nat.div_le_self X p)⟩, hmr⟩
        exact ite_eq_left hmX
      rw [ite_eq_left ⟨hpm_ge, hpm_le⟩, hβ1, one_mul]
    · intro m _ hmnot
      by_cases hcond : 2 ≤ p * m ∧ p * m ≤ X
      · rw [ite_eq_left hcond]
        have hβ0 : β m = 0 := by
          dsimp only [β]; refine ite_eq_right fun hmX => hmnot ?_
          unfold siftSet at hmX ⊢
          rcases Finset.mem_filter.mp hmX with ⟨hmXI, hmr⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmXI).1, ?_⟩, hmr⟩
          exact (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith [hcond.2])
        rw [hβ0, zero_mul]
      · exact ite_eq_right hcond
  change |∑ p ∈ s, ∑ m ∈ siftSet (X / p) A, Δ (p * m)| ≤ _
  rw [hsum_eq]
  exact env.hTypeII M α β hM_ge_U hM_le_z3 hα_spec hβ_bd hβ_rough
lemma cell_bound (env : SieveEnv X z₀ z U w D y C δ c)
    (hzX : ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊ ≤ z) (hr : 1 ≤ r) (hr' : r ≤ 51) (j i : ℕ) :
    |∑ d ∈ cell z U w r j i, ∑ m ∈ siftSet (X / d) (geomPt11 z j), diff X z₀ (d * m)| ≤ cost X := by
  have hz := env.hz₁_100
  have hu := env.hz₁_le_U
  let M := max U (geomPt11 z j * geomPt11 z i)
  have hM : U ≤ M := le_max_left _ _
  have hJ := geomPt11_lt_succ (k := j) hz
  have hji := I_lo z j
  have hpc : ps z j = (Finset.Icc (geomPt11 z j) (geomPt11 z (j + 1) - 1)).filter Nat.Prime := by
    ext d
    simp only [ps, I, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    exact and_congr (and_congr_right fun _ => by omega) Iff.rfl
  have hp : ∀ p ∈ ps z j, ∀ u ∈ us z U w r j i, M ≤ p * u ∧ p * u ≤ 2 * M ∧ p * u ≤ w := by
    intro p hp u hmu
    have hpl := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    obtain ⟨_, hui, _, hlo, hhi⟩ := Finset.mem_filter.mp hmu
    obtain ⟨hual, huah⟩ := Finset.mem_Ico.mp hui
    exact ⟨max_le (hlo.trans (Nat.mul_le_mul_right u hpl.1)) (Nat.mul_le_mul hpl.1 hual),
      (Nat.mul_le_mul (Nat.le_sub_one_of_lt hpl.2) (Nat.le_sub_one_of_lt huah)).trans
        ((geomPt11_prod_le_two_mul (j := j) (i := i) hz hz).trans
          (Nat.mul_le_mul_left 2 (le_max_right _ _))),
      (Nat.mul_le_mul_right u (Nat.le_sub_one_of_lt hpl.2)).trans hhi⟩
  have hsub : cell z U w r j i ⊆ Finset.Icc M (2 * M) := by
    intro d hd
    obtain ⟨p, hpp, u, hmu, rfl⟩ := cell_mem.mp hd
    exact Finset.mem_Icc.mpr ⟨(hp p hpp u hmu).1, (hp p hpp u hmu).2.1⟩
  by_cases hne : (cell z U w r j i).Nonempty
  · obtain ⟨d, hd⟩ := hne
    obtain ⟨p, hpp, u, hmu, rfl⟩ := cell_mem.mp hd
    have hMw := (hp p hpp u hmu).1.trans (hp p hpp u hmu).2.2
    apply transfer env hji hM hMw _ hsub
    refine Or.inr ⟨geomPt11 z j, geomPt11 z (j + 1) - 1, us z U w r j i,
      hzX.trans hji, by omega, ?_, ?_, ?_⟩
    · intro v hv
      have h := (Finset.mem_filter.mp hv)
      have hact := buchstabActive_props (by omega) (by omega) r _ h.1
      refine ⟨hzX.trans (active_large hz hu hr h.1), by omega, hact.2.2.1, hact.2.2.2.1,
        by omega, fun q hq => ?_⟩
      have hth := h.2.2.1
      have hq' := Nat.mem_primeFactors.mp hq
      have := Nat.minFac_le_of_dvd hq'.1.two_le hq'.2.1
      omega
    · rw [← hpc]
      intro p' hp' u' hu'
      exact ⟨(hp p' hp' u' hu').1, (hp p' hp' u' hu').2.1⟩
    · intro d
      simp only [cell_mem, ← hpc]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
    unfold cost; positivity

def grid (X : ℕ) := Finset.range (K X) ×ˢ Finset.range (K X)
def good (X z U w r : ℕ) := (grid X).biUnion (fun t => cell z U w r t.1 t.2)
def idx (X z p : ℕ) := ((Finset.range (K X)).filter (fun j => p ∈ I z j)).sup id
def lo (X z d : ℕ) := geomPt11 z (idx X z d.minFac)

lemma idx_eq {p j : ℕ} (hm : p ∈ I z j) (hj : j ∈ Finset.range (K X)) : idx X z p = j := by
  have heq : (Finset.range (K X)).filter (fun i => p ∈ I z i) = {j} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => I_unique h.2 hm, fun h => h.symm ▸ ⟨hj, hm⟩⟩
  simp [idx, heq]

lemma good_sub (hz : 100 ≤ z) (hu : z ≤ U) (hr : 1 ≤ r) :
    good X z U w r ⊆ buchstabTypeII z U w r := by
  intro d hd
  obtain ⟨_, _, hdc⟩ := Finset.mem_biUnion.mp hd
  exact (cell_member hz hu hr hdc).1

def gridSum (X z₀ z U w r : ℕ) :=
  ∑ d ∈ good X z U w r, ∑ m ∈ siftSet (X / d) (lo X z d), diff X z₀ (d * m)

lemma gridSum_bound (env : SieveEnv X z₀ z U w D y C δ c)
    (hzX : ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊ ≤ z) (hr : 1 ≤ r) (hr' : r ≤ 51) :
    |gridSum X z₀ z U w r| ≤ (K X : ℝ) ^ 2 * cost X := by
  have hz := env.hz₁_100
  have hu := env.hz₁_le_U
  have hdisj : Set.PairwiseDisjoint (↑(grid X) : Set (ℕ × ℕ))
      (fun t => cell z U w r t.1 t.2) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro d h₁ h₂
    have hi := cell_member hz hu hr h₁
    have hj := cell_member hz hu hr h₂
    exact hne (Prod.ext (I_unique hi.2.1 hj.2.1) (I_unique hi.2.2 hj.2.2))
  unfold gridSum good
  rw [Finset.sum_biUnion hdisj]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he : (K X : ℝ) ^ 2 * cost X = ∑ _t ∈ grid X, cost X := by
    simp [grid, Finset.sum_const, nsmul_eq_mul, sq]
  rw [he]
  refine Finset.sum_le_sum (fun t ht => ?_)
  refine (le_of_eq (congrArg abs ?_)).trans (cell_bound env hzX hr hr' t.1 t.2)
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [lo, idx_eq (cell_member hz hu hr hd).2.1 (Finset.mem_product.mp ht).1]

def rough (z d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p < z → ¬ p ∣ d

lemma rough_mul {a b : ℕ} (ha : rough z a) (hb : rough z b) : rough z (a * b) :=
  fun _q hq hqz hd => (hq.dvd_mul.mp hd).elim (ha _ hq hqz) (hb _ hq hqz)

lemma leaf_props {d : ℕ} (hz : 100 ≤ z) (hu : z ≤ U) (hr : 1 ≤ r)
    (hd : d ∈ buchstabTypeII z U w r) :
    U ≤ d ∧ d ≤ w ∧ Odd d ∧ Squarefree d ∧ rough z d ∧ z ≤ d.minFac ∧ d.minFac ^ 2 ≤ d := by
  obtain ⟨u, hmu, him⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨p, hpp, rfl⟩ := Finset.mem_image.mp him
  obtain ⟨hp, hU, hw⟩ := Finset.mem_filter.mp hpp
  obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpz, hpt⟩ := Finset.mem_Icc.mp hI
  have hu' := active_large hz hu hr hmu
  have hp' := (by omega : u ≠ 1)
  rw [buchstabThr, ite_eq_right hp'] at hpt
  have mfl := Nat.minFac_le (by omega : 0 < u)
  obtain ⟨_, _, ho, hsq, _, hru, _⟩ := buchstabActive_props (by omega) (by omega) r _ hmu
  have hcop : Nat.Coprime p u :=
    hpr.coprime_iff_not_dvd.mpr fun h => by have := Nat.minFac_le_of_dvd hpr.two_le h; omega
  rw [minFac_mul_eq_of_buchstab (by omega) (by omega) hmu hp]
  refine ⟨hU, hw, ho.mul (hpr.odd_of_ne_two (by omega)),
    (Nat.squarefree_mul hcop.symm).mpr ⟨hsq, hpr.squarefree⟩, ?_, hpz, ?_⟩
  · intro q hq hqz h
    rcases hq.dvd_mul.mp h with hq' | hq'
    · exact (not_lt_of_ge (hru q hq hq').1) hqz
    · have he := (hpr.eq_one_or_self_of_dvd _ hq').resolve_left hq.ne_one; omega
  · rw [sq]
    exact Nat.mul_le_mul_right p (by omega)

def fits (d a n : ℕ) : Prop := d ∣ n ∧ d < n ∧ rough a (n / d)

lemma sum_quotient {d a : ℕ} (hd : 1 ≤ d) (hr : rough z d) (ha : z ≤ a) (f : ℕ → ℝ) :
    (∑ m ∈ siftSet (X / d) a, f (d * m)) =
    ∑ n ∈ siftSet X z, if fits d a n then f n else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun m _ => d * m) (fun n _ => n / d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hmi, hmr⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm2, hle⟩ := Finset.mem_Icc.mp hmi
    have hdm : d * m ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hle
    have hlt : d < d * m := by nlinarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hdm⟩,
      rough_mul hr (fun q hq hqz => hmr q hq (hqz.trans_le ha))⟩, dvd_mul_right d m, hlt, ?_⟩
    rwa [Nat.mul_div_cancel_left _ hd]
  · intro n hn
    obtain ⟨hn', hdv, hlt, hnr⟩ := Finset.mem_filter.mp hn
    have hnX := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn').1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩, hnr⟩
    by_contra! h
    have h1 : n / d ≤ 1 := by omega
    have := Nat.mul_le_mul_left d h1
    rw [Nat.mul_div_cancel' hdv, mul_one] at this
    omega
  · intro m _
    exact Nat.mul_div_cancel_left _ hd
  · intro n hn
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2.1

def band (z w A : ℕ) := (Finset.Icc A (2 * A)).filter (fun d =>
  d ≤ w ∧ Odd d ∧ Squarefree d ∧ rough z d)
def basePrimes (z w : ℕ) := (Finset.Icc z w).filter Nat.Prime
def partners (p w : ℕ) := (Finset.Ioc p (2 * p)).filter (fun q => q.Prime ∧ p * q ≤ 2 * w)
def nearPairs (z w : ℕ) := (basePrimes z w).biUnion (fun p =>
  (partners p w).image (fun q => p * q))
def exc (z U w : ℕ) := band z w U ∪ band z w (max z ((w + 1) / 2)) ∪ nearPairs z w

lemma near_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hzp : z ≤ p) (hpw : p ≤ w)
    (hpq : p < q) (hqp : q ≤ 2 * p) (hw : p * q ≤ 2 * w) :
    p * q ∈ exc z U w :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzp, hpw⟩, hp⟩,
    Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpq, hqp⟩, hq, hw⟩, rfl⟩⟩)

lemma exception_of_missing {d : ℕ} (hz : 100 ≤ z) (hu : z ≤ U) (hw : w ≤ X)
    (hr : 1 ≤ r) (hd : d ∈ buchstabTypeII z U w r) (hmiss : d ∉ good X z U w r) :
    ∃ e ∈ exc z U w, e ∣ d := by
  obtain ⟨hdU, hdw, ho, hsq, hrough, _, _⟩ := leaf_props hz hu hr hd
  by_cases hL : d ≤ 2 * U
  · exact ⟨d, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdU, hL⟩, hdw, ho, hsq, hrough⟩)), dvd_refl _⟩
  by_cases hH : w ≤ 2 * d
  · exact ⟨d, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdw, ho, hsq, hrough⟩)), dvd_refl _⟩
  obtain ⟨u, hmu, him⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨p, hpp, rfl⟩ := Finset.mem_image.mp him
  obtain ⟨hp, _, _⟩ := Finset.mem_filter.mp hpp
  obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpz, hpt⟩ := Finset.mem_Icc.mp hI
  have hu' := active_large hz hu hr hmu
  have hp' := (by omega : u ≠ 1)
  rw [buchstabThr, ite_eq_right hp'] at hpt
  have hpw : p ≤ w := (Nat.le_mul_of_pos_left _ (by omega : 0 < u)).trans hdw
  have huw : u ≤ w := (Nat.le_mul_of_pos_right _ hpr.pos).trans hdw
  obtain ⟨j, hj, hpj⟩ := I_exist hz hpz (hpw.trans hw)
  obtain ⟨i, hi, hui⟩ := I_exist hz hu' (huw.trans hw)
  have hpi := Finset.mem_Ico.mp hpj
  have hstep := geomPt11_step_le (k := j) hz
  by_cases hth : u.minFac < geomPt11 z (j + 1)
  · have hqle := Nat.minFac_le (by omega : 0 < u)
    have hq := Nat.minFac_prime hp'
    have hpq : p * u.minFac ≤ w := by rw [mul_comm]; exact (Nat.mul_le_mul_right _ hqle).trans hdw
    exact ⟨p * u.minFac, near_mem hpr hq hpz hpw (by omega) (by omega) (by omega),
      by rw [mul_comm]; exact Nat.mul_dvd_mul (Nat.minFac_dvd _) (dvd_refl _)⟩
  exfalso
  apply hmiss
  refine Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_product.mpr ⟨hj, hi⟩, cell_mem.mpr
    ⟨p, Finset.mem_filter.mpr ⟨hpj, hpr⟩, u, Finset.mem_filter.mpr ⟨hmu, hui,
      (not_lt.mp hth), ?_, ?_⟩, mul_comm _ _⟩⟩
  · change U ≤ geomPt11 z j * u
    have h := Nat.mul_le_mul_right u (show p ≤ 2 * geomPt11 z j by omega)
    rw [mul_comm u] at hL
    rw [mul_assoc] at h
    omega
  · change (geomPt11 z (j + 1) - 1) * u ≤ w
    have h := Nat.mul_le_mul_right u (show geomPt11 z (j + 1) - 1 ≤ 2 * p by omega)
    rw [mul_comm u] at hH
    rw [mul_assoc] at h
    omega

lemma exception_of_extra {d n : ℕ} (hz : 100 ≤ z) (hu : z ≤ U) (hr : 1 ≤ r)
    (hd : d ∈ good X z U w r) (hm : fits d (lo X z d) n) (hn : ¬ fits d d.minFac n) :
    ∃ e ∈ exc z U w, e ∣ n ∧ e < n := by
  have hleaf := good_sub hz hu hr hd
  have hp := leaf_props hz hu hr hleaf
  obtain ⟨⟨j, i⟩, hji, hdc⟩ := Finset.mem_biUnion.mp hd
  have hmj := (cell_member hz hu hr hdc).2.1
  unfold fits at hn
  have hnr : ¬ rough d.minFac (n / d) := fun h => hn ⟨hm.1, hm.2.1, h⟩
  unfold rough at hnr
  push Not at hnr
  obtain ⟨q, hq, hlt, hdv⟩ := hnr
  have hql : lo X z d ≤ q := le_of_not_gt fun h => hm.2.2 _ hq h hdv
  rw [lo, idx_eq hmj (Finset.mem_product.mp hji).1] at hql
  change geomPt11 z j ≤ q at hql
  change d.minFac ∈ I z j at hmj
  have hqz := (I_lo _ _).trans hql
  have hstep := geomPt11_step_le (k := j) hz
  have hj := Finset.mem_Ico.mp hmj
  have hppr := Nat.minFac_prime (by have := hp.1; omega : d ≠ 1)
  have hpd := Nat.minFac_dvd d
  have hple := Nat.minFac_le (by have := hp.1; omega : 0 < d)
  have hlt' : q * d.minFac < d := lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hlt hppr.pos) (by simpa only [sq] using hp.2.2.2.2.2.2)
  have hdw := hp.2.1
  have hdiv := Nat.mul_dvd_mul hdv hpd
  rw [Nat.div_mul_cancel hm.1] at hdiv
  exact ⟨_, near_mem hq hppr hqz (by omega) hlt (by omega) (by omega), hdiv, hlt'.trans hm.2.1⟩

lemma rough_prime_card {n : ℕ} (hz : 100 ≤ z) (hx : X < z ^ 201) (hn : n ∈ siftSet X z) :
    n.primeFactors.card ≤ 201 := by
  obtain ⟨hnI, hr⟩ := Finset.mem_filter.mp hn
  have hnX := Finset.mem_Icc.mp hnI
  have hle : z ^ n.primeFactors.card ≤ n := by
    refine le_trans ?_ (Nat.le_of_dvd (by omega : 0 < n) (Nat.prod_primeFactors_dvd n))
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod ?_
    intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact le_of_not_gt (fun h => hr p hp' h hd)
  by_contra! h
  have := Nat.pow_le_pow_right (by omega : 0 < z) h.le
  omega

lemma multiplicity {n : ℕ} (hz : 100 ≤ z) (hu : z ≤ U) (hr : 1 ≤ r)
    (hx : X < z ^ 201) (hn : n ∈ siftSet X z) :
    ((buchstabTypeII z U w r).filter (fun d => d ∣ n)).card ≤ 2 ^ 201 := by
  have hn2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hsub : (buchstabTypeII z U w r).filter (fun d => d ∣ n) ⊆
      n.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) := by
    intro d hd
    obtain ⟨hd',hdv⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_image.mpr ⟨d.primeFactors,
      Finset.mem_powerset.mpr (Nat.primeFactors_mono hdv (by omega)),
      Nat.prod_primeFactors_of_squarefree (leaf_props hz hu hr hd').2.2.2.1⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_image_le).trans ?_
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by norm_num) (rough_prime_card hz hx hn)

def raw (z₀ X d n : ℕ) := if fits d d.minFac n then diff X z₀ n else 0
def approxTerm (z₀ X z U w r d n : ℕ) :=
  if d ∈ good X z U w r ∧ fits d (lo X z d) n then diff X z₀ n else 0

lemma level_sum (hz : 100 ≤ z) (hu : z ≤ U) (hr : 1 ≤ r) :
    roughTypeIILevel X z₀ z U w r - gridSum X z₀ z U w r =
    ∑ n ∈ siftSet X z, ∑ d ∈ buchstabTypeII z U w r, (raw z₀ X d n - approxTerm z₀ X z U w r d n) := by
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun d hd => ?_) ?_
  · have hp := leaf_props hz hu hr hd
    have hpos : 1 ≤ d := by have := hp.1; omega
    exact sum_quotient hpos hp.2.2.2.2.1 hp.2.2.2.2.2.1 (diff X z₀)
  · have hsub : good X z U w r ⊆ buchstabTypeII z U w r := good_sub hz hu hr
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hp := leaf_props hz hu hr (hsub hd)
      have hpos : 1 ≤ d := by have := hp.1; omega
      have hge : z ≤ lo X z d := I_lo _ _
      rw [sum_quotient hpos hp.2.2.2.2.1 hge]
      simp only [approxTerm, hd, true_and]
    · intro d _ hnot
      simp only [approxTerm, hnot, false_and, ↓reduceIte, Finset.sum_const_zero]

def err (X z₀ z U w n : ℕ) :=
  ∑ e ∈ exc z U w, if fits e z n then mass X z₀ n else 0

lemma err_nn (X z₀ z U w n : ℕ) : 0 ≤ err X z₀ z U w n :=
  Finset.sum_nonneg (fun _ _ => ite_nonneg (mass_nn ..) le_rfl)

lemma mass_le_err {n e : ℕ} (hn : n ∈ siftSet X z)
    (he : e ∈ exc z U w) (hd : e ∣ n) (hlt : e < n) :
    mass X z₀ n ≤ err X z₀ z U w n := by
  have hr : rough z (n / e) :=
    fun q hq hqz hqn => (Finset.mem_filter.mp hn).2 q hq hqz (dvd_trans hqn (Nat.div_dvd_of_dvd hd))
  have hfit : fits e z n := ⟨hd, hlt, hr⟩
  unfold err
  refine le_trans ?_ (Finset.single_le_sum (f := fun e => if fits e z n then mass X z₀ n else 0)
    (fun _ _ => ite_nonneg (mass_nn ..) le_rfl) he)
  rw [ite_eq_left hfit]

lemma term_bound {d n : ℕ} (hz : 100 ≤ z) (hu : z ≤ U) (hw : w ≤ X) (hr : 1 ≤ r)
    (hn : n ∈ siftSet X z) (hd : d ∈ buchstabTypeII z U w r) :
    |raw z₀ X d n - approxTerm z₀ X z U w r d n| ≤
    if d ∣ n then err X z₀ z U w n else 0 := by
  unfold raw approxTerm
  split_ifs with ha hb hv hv hb hv hv
  all_goals try simp only [sub_self, abs_zero]; first | exact err_nn .. | exact le_rfl
  · have hg : d ∉ good X z U w r := by
      intro hdg
      apply hb
      refine ⟨hdg, ha.1, ha.2.1, ?_⟩
      obtain ⟨t, ht, hdc⟩ := Finset.mem_biUnion.mp hdg
      have hmi := (cell_member hz hu hr hdc).2.1
      have hsmall : lo X z d ≤ d.minFac := by
        rw [lo, idx_eq hmi (Finset.mem_product.mp ht).1]
        exact (Finset.mem_Ico.mp hmi).1
      exact fun q hq hqz => ha.2.2 q hq (hqz.trans_le hsmall)
    obtain ⟨e, he, hev⟩ := exception_of_missing hz hu hw hr hd hg
    have he_lt := (Nat.le_of_dvd (by have := (leaf_props hz hu hr hd).1; omega : 0 < d) hev).trans_lt ha.2.1
    rw [sub_zero]
    exact (diff_le ..).trans (mass_le_err hn he (dvd_trans hev ha.1) he_lt)
  · exact (hv ha.1).elim
  · obtain ⟨e, he, hev, hlt⟩ := exception_of_extra hz hu hr hb.1 hb.2 ha
    rw [zero_sub, abs_neg]
    exact (diff_le ..).trans (mass_le_err hn he hev hlt)
  · exact (hv hb.2.1).elim

lemma level_abs (env : SieveEnv X z₀ z U w D y C δ c)
    (hzX : ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊ ≤ z) (hr : 1 ≤ r) (hr' : r ≤ 51) :
    |roughTypeIILevel X z₀ z U w r| ≤ (2 : ℝ) ^ 201 *
      (∑ n ∈ siftSet X z, err X z₀ z U w n) + (K X : ℝ) ^ 2 * cost X := by
  have hz := env.hz₁_100
  have hu := env.hz₁_le_U
  have hw := env.hz₃_le_sqrt.trans (Nat.sqrt_le_self _)
  have h := level_sum (X := X) (z₀ := z₀) (w := w) hz hu hr
  have hh := congrArg abs (sub_eq_iff_eq_add.mp h)
  rw [hh, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ (gridSum_bound env hzX hr hr'))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun _ hd => term_bound hz hu hw hr hn hd)).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (err_nn ..)
  exact_mod_cast multiplicity (w := w) hz hu hr env.hX_lt_z1_201 hn

lemma bounds_exc (hz : 100 ≤ z) (hu : z ≤ U) (hw : U ≤ w)
    {d : ℕ} (hd : d ∈ exc z U w) :
    z ≤ d ∧ d ≤ 2 * w ∧ Odd d ∧ Squarefree d ∧ rough z d := by
  rcases Finset.mem_union.mp hd with hab | hnear
  · rcases Finset.mem_union.mp hab with h | h
    all_goals
      obtain ⟨hi, hle, ho, hs, hr⟩ := Finset.mem_filter.mp h
      have hI := Finset.mem_Icc.mp hi
      exact ⟨by omega, by omega, ho, hs, hr⟩
  · obtain ⟨p, hpr, him⟩ := Finset.mem_biUnion.mp hnear
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp him
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hpr
    have hzp := (Finset.mem_Icc.mp hi).1
    obtain ⟨hqI, hq', hprod⟩ := Finset.mem_filter.mp hq
    have hpq := (Finset.mem_Ioc.mp hqI).1
    have hc : p.Coprime q := (Nat.coprime_primes hp hq').mpr hpq.ne
    refine ⟨hzp.trans (Nat.le_mul_of_pos_right _ hq'.pos), hprod,
      (hp.odd_of_ne_two (by omega)).mul (hq'.odd_of_ne_two (by omega)),
      (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hq'.squarefree⟩, ?_⟩
    intro t ht htz hdiv
    rcases ht.dvd_mul.mp hdiv with htp | htq
    · have := (hp.eq_one_or_self_of_dvd _ htp).resolve_left ht.ne_one; omega
    · have := (hq'.eq_one_or_self_of_dvd _ htq).resolve_left ht.ne_one; omega

lemma W_union (s t : Finset ℕ) :
    ∑ i ∈ s ∪ t, W i ≤ (∑ i ∈ s, W i) + ∑ i ∈ t, W i := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => W_nn i)

lemma W_biUnion (s : Finset ℕ) (f : ℕ → Finset ℕ) :
    ∑ i ∈ s.biUnion f, W i ≤ ∑ j ∈ s, ∑ i ∈ f j, W i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    exact (W_union _ _).trans (add_le_add (le_refl _) ih)

lemma W_band (env : SieveEnv X z₀ z U w D y C δ c) {A : ℕ} (hA : z ≤ A) :
    ∑ d ∈ band z w A, W d ≤ 600000 / Real.log (X : ℝ) := by
  have hz := env.hz₁_100
  have hw := env.hz₁_le_U.trans env.hU_le_z₃
  have hB := env.hz₃_le_sqrt
  have hV := sieveProd_pos (Nat.sqrt X + 1)
  have hL := env.hlog_z1_ge4
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by have := env.hX100; omega : 1 < X))
  have hrat : sieveProd z / sieveProd (Nat.sqrt X + 1) ≤ 300 := (div_le_iff₀ hV).mpr env.hsieve_z1_le
  have hlog' : (8 : ℝ) / Real.log (z : ℝ) ≤ 2000 / Real.log (X : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) hlog]; linarith [env.hlog_z1_ge]
  refine (sum_rho_div_short_interval_rough_le env.hCmert_pos env.hmert_ratio (by omega : 5 ≤ z)
    (by omega : z ≤ Nat.sqrt X + 1) hA env.hsmall_mert hL (band z w A) ?_).trans ?_
  · intro d hd
    obtain ⟨hi, hdw, ho, hs, hr⟩ := Finset.mem_filter.mp hd
    obtain ⟨hAd, hda⟩ := Finset.mem_Icc.mp hi
    refine ⟨hAd, hda, ho, hs, fun q hq hdq => ⟨le_of_not_gt (fun h => hr q hq h hdq), ?_⟩⟩
    have := Nat.le_of_dvd (by omega : 0 < d) hdq
    omega
  · refine (mul_le_mul hlog' hrat (div_nonneg (sieveProd_pos z).le hV.le) (by positivity)).trans ?_
    exact le_of_eq (by ring)

lemma W_near (env : SieveEnv X z₀ z U w D y C δ c) :
    ∑ d ∈ nearPairs z w, W d ≤ 600000 / Real.log (X : ℝ) := by
  have hz := env.hz₁_100
  have hw := env.hz₁_le_U.trans env.hU_le_z₃
  have hB := env.hz₃_le_sqrt
  have hV := sieveProd_pos (Nat.sqrt X + 1)
  have hL := env.hlog_z1_ge4
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by have := env.hX100; omega : 1 < X))
  have hsum : ∑ p ∈ basePrimes z w, W p ≤ 300 := by
    have hrat : sieveProd z / sieveProd (w + 1) ≤ 300 := by
      apply (div_le_iff₀ (sieveProd_pos _)).mpr
      exact env.hsieve_z1_le.trans (mul_le_mul_of_nonneg_left
        (sieveProd_antitone (Nat.succ_le_succ hB)) (by norm_num))
    refine (sum_rho_div_primes_Icc_le (by omega : 5 ≤ z) hw).trans ?_
    linarith only [hrat]
  unfold nearPairs
  refine (W_biUnion _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ basePrimes z w, W p * (2000 / Real.log (X : ℝ)) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
      have hpz := (Finset.mem_Icc.mp hI).1
      have hlogp := Real.log_le_log (by exact_mod_cast (by omega : 0 < z))
        (by exact_mod_cast hpz : (z : ℝ) ≤ (p : ℝ))
      refine (Finset.sum_image_le_of_nonneg (fun _ _ => W_nn _)).trans ?_
      have heq : ∀ q ∈ partners p w, W (p * q) = W p * W q := by
        intro q hq
        obtain ⟨hi, hqpr, _⟩ := Finset.mem_filter.mp hq
        have hlt := (Finset.mem_Ioc.mp hi).1
        have hc := (Nat.coprime_primes hpr hqpr).mpr hlt.ne
        unfold W
        rw [rho_mul_of_coprime_odd_sqf (hpr.odd_of_ne_two (by omega)) hpr.squarefree
          (hqpr.odd_of_ne_two (by omega)) hqpr.squarefree hc]
        push_cast
        ring
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (W_nn p)
      have hsub : partners p w ⊆ (Finset.Icc p (2 * p)).filter Nat.Prime := by
        intro q hq
        obtain ⟨hi, hqpr, _⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1.le,h2⟩, hqpr⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => W_nn _)).trans ?_
      refine (sum_rho_div_primes_ratio_le env.hCmert_pos env.hmert_ratio (by omega : 5 ≤ p)
        (by omega : p ≤ 2 * p) (by omega) (env.hsmall_mert p hpz) (hL.trans hlogp)).trans ?_
      rw [div_le_div_iff₀ (by linarith) hlog]
      linarith [env.hlog_z1_ge]
    _ ≤ 300 * (2000 / Real.log (X : ℝ)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

lemma W_exc (env : SieveEnv X z₀ z U w D y C δ c) :
    ∑ d ∈ exc z U w, W d ≤ 1800000 / Real.log (X : ℝ) := by
  unfold exc
  refine (W_union _ _).trans ((add_le_add
    ((W_union _ _).trans (add_le_add (W_band env env.hz₁_le_U) (W_band env (le_max_left _ _))))
    (W_near env)).trans ?_)
  exact le_of_eq (by ring)

lemma err_total (env : SieveEnv X z₀ z U w D y C δ c) :
    (∑ n ∈ siftSet X z, err X z₀ z U w n) ≤
      2160000000 / Real.log (X : ℝ) * scale X z₀ +
      101 * boxRoughMainTerm X z₀ / Real.log (X : ℝ) ^ 3 := by
  have hz := env.hz₁_100
  have hu := env.hz₁_le_U
  have hw := env.hU_le_z₃
  have hsum : (∑ n ∈ siftSet X z, err X z₀ z U w n) =
      ∑ d ∈ exc z U w, ∑ m ∈ siftSet (X / d) z, mass X z₀ (d * m) := by
    unfold err
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    obtain ⟨hdz, _, _, _, hr⟩ := bounds_exc hz hu hw hd
    exact (sum_quotient (by omega : 1 ≤ d) hr le_rfl (mass X z₀)).symm
  rw [hsum]
  have hros := shifted_rosser_upper_of_rough_set env (by omega : 1 ≤ 2 * w)
    env.h2z3_le_D env.hP0_le_Dz3 env.hs_diag (exc z U w)
  have hS : ∀ d ∈ exc z U w, 1 ≤ d ∧ d ≤ 2 * w ∧ Odd d ∧ Squarefree d ∧
      (∀ q, Nat.Prime q → q ∣ d → z ≤ q) ∧ (d = 1 ∨ d < (boxP1 X) ^ 4) := by
    intro d hd
    obtain ⟨hdz, h2w, ho, hsq, hr⟩ := bounds_exc hz hu hw hd
    refine ⟨by omega, h2w, ho, hsq,
      fun q hp hdiv => le_of_not_gt (fun h => hr q hp h hdiv), Or.inr ?_⟩
    refine h2w.trans_lt (lt_of_le_of_lt ?_ env.hz3_sq_lt_P1_4)
    nlinarith
  refine (hros hS).trans (add_le_add ?_ (le_refl _))
  have hv := sieveProd_pos z
  have hs := (mul_le_mul_of_nonneg_left (W_exc env) (show (0 : ℝ) ≤ 4 * sieveProd z by positivity))
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by have := env.hX100; omega : 1 < X))
  refine (mul_le_mul_of_nonneg_right hs (boxRoughMainTerm_nonneg X z₀)).trans ?_
  have hv' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left env.hsieve_z1_le
    (by norm_num : (0 : ℝ) ≤ 4)) (by positivity : 0 ≤ 1800000 / Real.log (X : ℝ))
  refine (mul_le_mul_of_nonneg_right hv' (boxRoughMainTerm_nonneg X z₀)).trans ?_
  unfold scale
  exact le_of_eq (by ring)

lemma err_cost (env : SieveEnv X z₀ z U w D y C δ c)
    (hL : 10 ^ 100 ≤ Real.log (X : ℝ)) :
    (2 : ℝ) ^ 201 * (∑ n ∈ siftSet X z, err X z₀ z U w n) ≤
      1 / 100000 * scale X z₀ := by
  let L := Real.log (X : ℝ)
  let M := boxRoughMainTerm X z₀
  let V := sieveProd (Nat.sqrt X + 1)
  have hm : 0 ≤ M := boxRoughMainTerm_nonneg _ _
  have hv : 0 ≤ V := (sieveProd_pos _).le
  have hl : 0 < L := by unfold L; linarith
  have h101 : (101 : ℝ) / L ≤ c := by
    have h0 : (101 : ℝ) / L ≤ 10 ^ 12 / L :=
      div_le_div_of_nonneg_right (by norm_num) hl.le
    exact h0.trans (env.hlog_tail.trans (by linarith [env.hc1_pos]))
  have ht : 101 * M / L ^ 3 ≤ 1 / L * scale X z₀ := by
    calc
      _ = 1 / L * ((101 / L / L) * M) := by ring
      _ ≤ 1 / L * (V * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          ((div_le_div_of_nonneg_right h101 hl.le).trans env.hW_lo) hm) (by positivity)
  have hnum : (2 : ℝ) ^ 201 * (2160000001 / L) ≤ 1 / 100000 := by
    rw [← mul_div_assoc, div_le_iff₀ hl]
    exact (show (2 : ℝ) ^ 201 * 2160000001 ≤ (1 / 100000) * 10 ^ 100 by norm_num).trans
      (mul_le_mul_of_nonneg_left hL (by norm_num))
  have hscale : 0 ≤ scale X z₀ := mul_nonneg hv hm
  refine (mul_le_mul_of_nonneg_left ((err_total env).trans (add_le_add (le_refl _) ht))
    (by positivity : (0 : ℝ) ≤ 2 ^ 201)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hnum hscale)
  unfold L
  ring

lemma bound (env : SieveEnv X z₀ z U w D y C δ c)
    (hzX : ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊ ≤ z)
    (hL : 10 ^ 100 ≤ Real.log (X : ℝ)) :
    |∑ r ∈ Finset.range 51, (-1 : ℝ) ^ (r + 1) *
      roughTypeIILevel X z₀ z U w (r + 1)| ≤
      2 / 1000 * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ := by
  have hgrid : 52 * (K X : ℝ) ^ 2 * cost X ≤ 1 / 10000 * scale X z₀ := by
    rw [scale, ← mul_assoc]
    exact env.hTII_sum_tail
  have hscale : 0 ≤ scale X z₀ :=
    mul_nonneg (sieveProd_pos _).le (boxRoughMainTerm_nonneg _ _)
  let E : ℝ := 1 / 100000 * scale X z₀ + (K X : ℝ) ^ 2 * cost X
  have hper : ∀ j ∈ Finset.range 51,
      |(-1 : ℝ) ^ (j + 1) * roughTypeIILevel X z₀ z U w (j + 1)| ≤ E := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (level_abs env hzX (by omega : 1 ≤ j + 1) (by omega)).trans
      (add_le_add (err_cost env hL) (le_refl _))
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hper)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  change ((51 : ℕ) : ℝ) * E ≤ 2 / 1000 * scale X z₀
  push_cast
  unfold E
  linarith only [hgrid, hscale]

end

end DeepLevel

/-- The total signed contribution of the positive-depth Buchstab leaves. -/
theorem deep_levels_bound {X z₀ z₁ U z₃ D y₀ : ℕ} {C_mert δ c₁ : ℝ}
    (env : SieveEnv X z₀ z₁ U z₃ D y₀ C_mert δ c₁)
    (hz : ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊ ≤ z₁)
    (hL : 10 ^ 100 ≤ Real.log (X : ℝ)) :
    |∑ r ∈ Finset.range 51, (-1 : ℝ) ^ (r + 1) *
      roughTypeIILevel X z₀ z₁ U z₃ (r + 1)| ≤
      2 / 1000 * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ :=
  DeepLevel.bound env hz hL

open Filter

theorem deep_typeII_of_box_cancellation (hII : TypeIIBoxCancellationProp) : DeepTypeIIEstimate := by
  intro δ hd hd'
  have hlim : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_sieve_env hII hd hd').and (hlim.eventually (eventually_ge_atTop (10 ^ 100))))
  refine ⟨N, fun X hx => ?_⟩
  obtain ⟨⟨y, C, c, env⟩, hlog⟩ := hN X hx
  exact ⟨_, _, _, y, C, c, env, deep_levels_bound env le_rfl hlog⟩

theorem heath_brown_li_of_fixed_jacobi (hj : WeightedFixedZJacobiProp) :
    (letI := Classical.propDecidable;
∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
  ((((Finset.Icc 2 X).filter (fun r : ℕ => Nat.Prime r ∧
    ∃ a p : ℕ, a ≥ 1 ∧ Nat.Prime p ∧ a ^ 2 + p ^ 4 = r)).card : ℝ)
    ≥ c * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) :=
  heath_brown_li_of_rough_sift
    (rough_sift_of_deep_typeII (deep_typeII_of_box_cancellation (typeII_box_of_fixed_jacobi hj)))

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
