import Mathlib
import Conjectures.Goldbach.KcShiftLem72MultiplierMass
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Thm113Core

/-!
# Corollary 1.14 (counting form, shifts up to `x / 2000`, sharp `k ≥ 7`, `γ < (k - 6) / 4`)

Derives both uniform-in-`(N, y)` prime-pair counting asymptotics of
`Conjectures.Goldbach.KcShiftLargeShiftSmallRadical` directly from
`KcShiftThm113Proof.thm113_main` at `D = 0`.
-/

namespace KcShiftCor114Proof

open scoped BigOperators
open Finset Filter

private lemma Sa_ge_one (N : ℤ) (a : ℕ) :
    (1 : ℝ) ≤ (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) *
      (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  have hT := KcLem72Hunt.twin_convergence.2
  unfold KcLem72Hunt.twin at hT
  have hpf_ge1 : ∀ n : ℕ, (1 : ℝ) ≤ ∏ p ∈ n.primeFactors,
      (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    intro n
    apply Finset.one_le_prod₀
    intro p _
    split_ifs with h
    · have hh : 2 < (p : ℝ) := by exact_mod_cast h
      rw [le_div_iff₀ (by linarith)]
      linarith
    · exact le_rfl
  have hS1 : (1 : ℝ) ≤ 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    have hm := mul_le_mul hT (hpf_ge1 N.natAbs) (by norm_num) (by linarith)
    linarith
  have ha1 := hpf_ge1 a
  nlinarith only [hS1, ha1]

private lemma cnt_lo_card_le {x y w : ℝ} {N : ℤ} {a : ℕ} (ha : 1 ≤ a) (hw : 0 ≤ w) :
    (((@Finset.filter ℕ
      (fun p : ℕ => (p : ℝ) ≤ w) (Classical.decPred _)
      (@Finset.filter ℕ
        (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
          ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1)))).card) : ℝ) ≤
      (w + (N.natAbs : ℝ)) / (a : ℝ) + 1 := by
  classical
  let S := @Finset.filter ℕ
    (fun p : ℕ => (p : ℝ) ≤ w) (Classical.decPred _)
    (@Finset.filter ℕ
      (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
        ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
      (Classical.decPred _) (Finset.range (Nat.floor x + 1)))
  let Q := Finset.range (Nat.floor ((w + (N.natAbs : ℝ)) / (a : ℝ)) + 1)
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hsub : S ⊆ Q.image (fun q : ℕ => ((a : ℤ) * (q : ℤ) + N).toNat) := by
    intro p hp
    simp only [S, mem_filter] at hp
    obtain ⟨⟨_, _, _, _, q, _, hEq⟩, hple⟩ := hp
    rw [mem_image]
    refine ⟨q, ?_, ?_⟩
    · rw [mem_range]
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [le_div_iff₀ ha0]
      have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast hEq
      have hNle : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
        have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← habs]; exact neg_le_abs _
      linarith only [hple, hEqR, hNle]
    · have hpZ : (a : ℤ) * (q : ℤ) + N = (p : ℤ) := by omega
      rw [hpZ]; exact Int.toNat_natCast p
  have hcard : S.card ≤ Q.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hcard
  have hcardR : (S.card : ℝ) ≤ (Nat.floor ((w + (N.natAbs : ℝ)) / (a : ℝ)) : ℝ) + 1 := by
    exact_mod_cast hcard
  have hfl : (Nat.floor ((w + (N.natAbs : ℝ)) / (a : ℝ)) : ℝ) ≤ (w + (N.natAbs : ℝ)) / (a : ℝ) :=
    Nat.floor_le (by positivity)
  linarith only [hcardR, hfl]

private lemma Rw_between_cnt_ge {x w M δ_log : ℝ} {N : ℤ} {a : ℕ}
    (hx : Real.exp 4 ≤ x) (ha1 : 1 ≤ a) (haM : (a : ℝ) ≤ (Real.log x) ^ M)
    (hM0 : 0 ≤ M) (hw_lo : x / (Real.log x) ^ 3 ≤ w) (hw_hi : w ≤ x)
    (hN_w : 1000 * (N.natAbs : ℝ) ≤ w)
    (hL_large : 4 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧ Real.log 2 ≤ Real.log (Real.log x))
    (hδ_eq : δ_log = (M + 8) * Real.log (Real.log x) / Real.log x)
    (hδ_half : δ_log ≤ 1 / 2) :
    let L := Real.log x
    let cnt_ge := @Finset.filter ℕ
      (fun p : ℕ => Nat.Prime p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
        ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
      (Classical.decPred _) (Finset.range (Nat.floor x + 1))
    let Rw_w := ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
    (1 - δ_log) * L ^ 2 * (cnt_ge.card : ℝ) ≤ Rw_w ∧
      Rw_w ≤ (1 + δ_log) * L ^ 2 * (cnt_ge.card : ℝ) := by
  classical
  intro L cnt_ge Rw_w
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hx
  have hL4 : 4 ≤ L := hL_large.1
  have hL0 : 0 < L := by linarith only [hL4]
  have hlogL1 : 1 ≤ Real.log L := hL_large.2.1
  have hlog2_le : Real.log 2 ≤ Real.log L := hL_large.2.2
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have ha1r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw_lo
  have hsub_rng : cnt_ge ⊆ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1) := by
    intro p hp
    have h1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).1
    rw [mem_range] at h1 ⊢
    exact lt_of_lt_of_le h1 (Nat.add_le_add_right (Nat.floor_mono (by linarith [Nat.cast_nonneg (α := ℝ) N.natAbs])) 1)
  have hRw_eq : Rw_w = ∑ p ∈ cnt_ge, ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      if (Nat.Prime p ∧ Nat.Prime q ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
      then Real.log (p : ℝ) * Real.log (q : ℝ) else 0 := by
    dsimp [Rw_w]
    symm
    refine Finset.sum_subset hsub_rng fun p _ hpnot => ?_
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with h
    · exfalso
      apply hpnot
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.2.2.2.1)),
          h.1, h.2.2.1, h.2.2.2.1, q, h.2.1, h.2.2.2.2⟩
    · rfl
  have hterm : ∀ p ∈ cnt_ge,
      (1 - δ_log) * L ^ 2 ≤
        (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
          if (Nat.Prime p ∧ Nat.Prime q ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ∧
      (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
          if (Nat.Prime p ∧ Nat.Prime q ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ≤
        (1 + δ_log) * L ^ 2 := by
    intro p hp
    obtain ⟨_, hpP, hpw, hpx, q₀, hq₀P, hEq⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp
    have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q₀ : ℝ) := by exact_mod_cast hEq
    have hNabs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    have hN_lo : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [← hNabs]; exact neg_abs_le _
    have hN_hi : (N : ℝ) ≤ (N.natAbs : ℝ) := by rw [← hNabs]; exact le_abs_self _
    have hq₀_le : (q₀ : ℝ) ≤ x + (N.natAbs : ℝ) := by
      have h1 : (a : ℝ) * (q₀ : ℝ) ≤ x + (N.natAbs : ℝ) := by linarith only [hEqR, hpx, hN_lo]
      have hq₀0 : 0 ≤ (q₀ : ℝ) := Nat.cast_nonneg q₀
      nlinarith only [h1, ha1r, hq₀0]
    have hq₀_mem : q₀ ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hq₀_le))
    have hsum_single : (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) =
        Real.log (p : ℝ) * Real.log (q₀ : ℝ) := by
      rw [Finset.sum_eq_single q₀]
      · exact ite_eq_left ⟨hpP, hq₀P, hpw, hpx, hEq⟩
      · intro q _ hqne
        refine ite_eq_right fun h => ?_
        have hqeq : (a : ℤ) * (q : ℤ) = (a : ℤ) * (q₀ : ℤ) := by omega
        have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
        have hqZ : (q : ℤ) = (q₀ : ℤ) := mul_left_cancel₀ haZ hqeq
        exact hqne (by exact_mod_cast hqZ)
      · intro hnot; exact absurd hq₀_mem hnot
    rw [hsum_single]
    have hp_lo : x / L ^ 3 ≤ (p : ℝ) := hw_lo.trans hpw
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp_lo
    have hlogp_hi : Real.log (p : ℝ) ≤ L := Real.log_le_log hp_pos hpx
    have hlogp_lo : L - 3 * Real.log L ≤ Real.log (p : ℝ) := by
      have h := Real.log_le_log (by positivity) hp_lo
      rw [Real.log_div hx0.ne' (by positivity), Real.log_pow] at h
      push_cast at h
      exact h
    have hq₀_hi2 : (q₀ : ℝ) ≤ 2 * x := by linarith only [hq₀_le, hN_w, hw_hi]
    have hq₀_lo : x / (2 * L ^ (M + 3)) ≤ (q₀ : ℝ) := by
      have hp_half : (p : ℝ) / 2 ≤ (a : ℝ) * (q₀ : ℝ) := by linarith only [hEqR, hN_hi, hN_w, hpw]
      have hx_half : x / (2 * L ^ 3) ≤ (a : ℝ) * (q₀ : ℝ) := by
        have h1 : x / (2 * L ^ 3) = (x / L ^ 3) / 2 := by ring
        linarith only [hp_lo, hp_half, h1]
      have h1 : (a : ℝ) * (q₀ : ℝ) ≤ L ^ M * (q₀ : ℝ) :=
        mul_le_mul_of_nonneg_right haM (Nat.cast_nonneg q₀)
      have h2 : x / (2 * L ^ 3) ≤ L ^ M * (q₀ : ℝ) := hx_half.trans h1
      rw [div_le_iff₀ (by positivity)]
      have hpow : L ^ (M + 3) = L ^ M * L ^ (3 : ℕ) := by rw [Real.rpow_add hL0, Real.rpow_ofNat]
      have hL3pos : 0 < 2 * L ^ 3 := by positivity
      have h3 := (div_le_iff₀ hL3pos).mp h2
      rw [hpow]; linarith only [h3]
    have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := lt_of_lt_of_le (by positivity) hq₀_lo
    have hlogq_hi : Real.log (q₀ : ℝ) ≤ L + Real.log L := by
      have h := Real.log_le_log hq₀_pos hq₀_hi2
      rw [Real.log_mul (by norm_num) hx0.ne'] at h
      linarith only [h, hlog2_le]
    have hlogq_lo : L - (M + 4) * Real.log L ≤ Real.log (q₀ : ℝ) := by
      have h := Real.log_le_log (by positivity) hq₀_lo
      rw [Real.log_div hx0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_rpow hL0] at h
      linarith only [h, hlog2_le]
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
    have hlogq_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hq₀P.one_le)
    have hδL : δ_log * L = (M + 8) * Real.log L := by
      rw [hδ_eq]
      exact div_mul_cancel₀ ((M + 8) * Real.log L) hL0.ne'
    have hM4_le : (M + 4) * Real.log L ≤ L := by
      have h1 : δ_log * L ≤ L / 2 := by nlinarith only [hδ_half, hL0]
      linarith only [h1, hδL, hlogL1, hL0]
    have h3_le : 3 * Real.log L ≤ L := by nlinarith only [hM4_le, hM0, hlogL1]
    constructor
    · have hprod := mul_le_mul hlogp_lo hlogq_lo (by linarith only [hM4_le]) hlogp_nn
      have hlb : (1 - δ_log) * L ^ 2 ≤ (L - 3 * Real.log L) * (L - (M + 4) * Real.log L) := by
        have h1 : (L - 3 * Real.log L) * (L - (M + 4) * Real.log L) =
            L ^ 2 - (M + 7) * Real.log L * L + 3 * (M + 4) * (Real.log L) ^ 2 := by ring
        have h2 : (1 - δ_log) * L ^ 2 = L ^ 2 - (M + 8) * Real.log L * L := by
          have : δ_log * L ^ 2 = (δ_log * L) * L := by ring
          rw [sub_mul, one_mul, this, hδL]
        have h3 : 0 ≤ 3 * (M + 4) * (Real.log L) ^ 2 := by positivity
        have h4 : 0 ≤ Real.log L * L := by positivity
        linarith only [h1, h2, h3, h4]
      exact hlb.trans hprod
    · have hprod := mul_le_mul hlogp_hi hlogq_hi hlogq_nn hL0.le
      have hub : L * (L + Real.log L) ≤ (1 + δ_log) * L ^ 2 := by
        have h1 : (1 + δ_log) * L ^ 2 = L ^ 2 + (M + 8) * Real.log L * L := by
          have : δ_log * L ^ 2 = (δ_log * L) * L := by ring
          rw [add_mul, one_mul, this, hδL]
        have h2 : 0 ≤ (M + 7) * Real.log L * L := by positivity
        nlinarith only [h1, h2]
      exact hprod.trans hub
  rw [hRw_eq]
  constructor
  · calc (1 - δ_log) * L ^ 2 * (cnt_ge.card : ℝ)
        = ∑ _p ∈ cnt_ge, (1 - δ_log) * L ^ 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p hp => (hterm p hp).1
  · calc _ ≤ ∑ _p ∈ cnt_ge, (1 + δ_log) * L ^ 2 := Finset.sum_le_sum fun p hp => (hterm p hp).2
      _ = (1 + δ_log) * L ^ 2 * (cnt_ge.card : ℝ) := by simp [mul_comm]

private lemma cnt_hi_disjoint {k : ℕ} {B x w M : ℝ} {N : ℤ}
    (hx : Real.exp 4 ≤ x) (hB : 2 ≤ B) (hM : M = ((7 : ℝ) ^ k - 1) * B / 3)
    (hL_pow : 4 * (Real.log x) ^ (M + 3 + 2 * (7 : ℝ) ^ k * B) < x)
    (hw_lo : x / (Real.log x) ^ 3 ≤ w) (hN_w : 1000 * (N.natAbs : ℝ) ≤ w)
    {a₁ a₂ : ℕ}
    (ha₁ : ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
      (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
        (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a₁ = ∏ i : Fin k, f i)
    (ha₂ : ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
      (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
        (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a₂ = ∏ i : Fin k, f i)
    (hne : a₁ ≠ a₂) :
    Disjoint
      (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
        ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a₁ : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1)))
      (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
        ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a₂ : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1))) := by
  classical
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hx
  set L : ℝ := Real.log x
  have hL4 : 4 ≤ L := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hL0 : 0 < L := by linarith only [hL4]
  have hL1 : 1 ≤ L := by linarith only [hL4]
  have h_bound_a : ∀ a : ℕ, (∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
      (∀ i : Fin k, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
        (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i) →
      (a : ℝ) ≤ L ^ M ∧ ∀ r : ℕ, Nat.Prime r → r ∣ a → (r : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ k * B) := by
    rintro a ⟨f, hfp, hfI, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_prod]
      calc ∏ i : Fin k, ((f i : ℕ) : ℝ)
          ≤ ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hfI i).2)
        _ = L ^ (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B) := (Real.rpow_sum_of_pos hL0 _ _).symm
        _ = L ^ M := by
            congr 1; rw [hM]
            rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
              ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
            ring
    · intro r hrP hrdvd
      obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hrP.prime _).mp hrdvd
      have heq : r = f i := (Nat.prime_dvd_prime_iff_eq hrP (hfp i)).mp hi
      rw [heq]
      have h7ik : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (le_of_lt i.isLt)
      have hle : L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) ≤ L ^ (2 * (7 : ℝ) ^ k * B) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith only [h7ik, hB])
      exact (hfI i).2.trans hle
  obtain ⟨ha₁M, _⟩ := h_bound_a a₁ ha₁
  obtain ⟨_, ha₂p⟩ := h_bound_a a₂ ha₂
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨_, _, hpw, _, q₁, hq₁P, hEq₁⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp₁
  obtain ⟨_, _, _, _, q₂, hq₂P, hEq₂⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp₂
  have hEqR : (p : ℝ) - (N : ℝ) = (a₁ : ℝ) * (q₁ : ℝ) := by exact_mod_cast hEq₁
  have hNabs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hN_hi : (N : ℝ) ≤ (N.natAbs : ℝ) := by rw [← hNabs]; exact le_abs_self _
  have hp_half : x / (2 * L ^ 3) < (a₁ : ℝ) * (q₁ : ℝ) := by
    have h1 : x / (2 * L ^ 3) = (x / L ^ 3) / 2 := by ring
    linarith only [hEqR, hN_hi, hN_w, hpw, hw_lo, h1]
  have hq₁_gt : L ^ (2 * (7 : ℝ) ^ k * B) < (q₁ : ℝ) := by
    have h1 : (a₁ : ℝ) * (q₁ : ℝ) ≤ L ^ M * (q₁ : ℝ) :=
      mul_le_mul_of_nonneg_right ha₁M (Nat.cast_nonneg q₁)
    have h2 : x / (2 * L ^ 3) < L ^ M * (q₁ : ℝ) := lt_of_lt_of_le hp_half h1
    have hpow : L ^ (M + 3 + 2 * (7 : ℝ) ^ k * B) =
        L ^ M * L ^ (3 : ℕ) * L ^ (2 * (7 : ℝ) ^ k * B) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_ofNat]
    have hLpos : 0 < 2 * L ^ 3 := by positivity
    have h3 : x < L ^ M * (q₁ : ℝ) * (2 * L ^ 3) := (div_lt_iff₀ hLpos).mp h2
    have h4 : 2 * L ^ 3 * (L ^ M * L ^ (2 * (7 : ℝ) ^ k * B)) < x := by
      have heq : 2 * L ^ 3 * (L ^ M * L ^ (2 * (7 : ℝ) ^ k * B)) =
          2 * L ^ (M + 3 + 2 * (7 : ℝ) ^ k * B) := by rw [hpow]; ring
      have hpos : 0 < L ^ (M + 3 + 2 * (7 : ℝ) ^ k * B) := Real.rpow_pos_of_pos hL0 _
      linarith only [hL_pow, heq, hpos]
    have h5 : 2 * L ^ 3 * L ^ M * L ^ (2 * (7 : ℝ) ^ k * B) < 2 * L ^ 3 * L ^ M * (q₁ : ℝ) := by
      linarith only [h3, h4]
    exact lt_of_mul_lt_mul_left h5 (by positivity)
  have hq₁_not_dvd : ¬ (q₁ ∣ a₂) := fun hd => not_le_of_gt hq₁_gt (ha₂p q₁ hq₁P hd)
  have hprod_eq : a₁ * q₁ = a₂ * q₂ := by
    have hZ : (a₁ : ℤ) * (q₁ : ℤ) = (a₂ : ℤ) * (q₂ : ℤ) := by omega
    exact_mod_cast hZ
  have hq₁_dvd : q₁ ∣ a₂ * q₂ := ⟨a₁, by rw [← hprod_eq]; ring⟩
  have hq₁_dvd_q₂ : q₁ ∣ q₂ := (hq₁P.dvd_mul.mp hq₁_dvd).resolve_left hq₁_not_dvd
  have hq_eq : q₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hq₁P hq₂P).mp hq₁_dvd_q₂
  rw [hq_eq] at hprod_eq
  exact hne (Nat.eq_of_mul_eq_mul_right hq₂P.pos hprod_eq)

private lemma ev_cor114_params (k : ℕ) (B γ C_T c_m : ℝ)
    (hB : 2 ≤ B) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hCT : 0 < C_T) (hcm : 0 < c_m) :
    let M : ℝ := ((7 : ℝ) ^ k - 1) * B / 3
    let P_exp : ℝ := M + 3 + 2 * (7 : ℝ) ^ k * B
    ∀ᶠ x : ℝ in atTop,
      let L := Real.log x
      Real.exp 4 ≤ x ∧ 4 ≤ L ∧ 1 ≤ Real.log L ∧ Real.log 2 ≤ Real.log L ∧
      4 * L ^ P_exp < x ∧
      (M + 8) * Real.log L / L ≤ (1 / 4) * L ^ (-(γ / 2)) ∧
      8 / L ≤ L ^ (-(γ / 2)) ∧
      L ^ (-(γ / 2)) ≤ 1 / 8 ∧
      4 * C_T / c_m * L ^ (-γ) ≤ L ^ (-(γ / 2)) ∧
      4 * (L ^ M + 2) ≤ c_m * x * L ^ (-2 - γ / 2) := by
  intro M P_exp
  have hM0 : 0 ≤ M := by
    have h7 : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    dsimp [M]; nlinarith only [h7, hB]
  have hP0 : 0 < P_exp := by dsimp [P_exp]; positivity
  have h1g : 0 < 1 - γ / 2 := by linarith only [hγ1]
  have hγh : 0 < γ / 2 := by linarith only [hγ0]
  have hL_pexp : ∀ᶠ x : ℝ in atTop, 4 * (Real.log x) ^ P_exp < x := by
    have ho := (isLittleO_log_rpow_rpow_atTop P_exp one_pos).bound (show (0 : ℝ) < 1 / 8 by norm_num)
    filter_upwards [ho, eventually_ge_atTop (Real.exp 4)] with x hx hxe
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe
    have hL4 : 4 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hL0 : 0 < Real.log x := by linarith only [hL4]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.rpow_one,
      Real.norm_of_nonneg hx0.le] at hx
    linarith only [hx, hx0]
  have hL_cm : ∀ᶠ x : ℝ in atTop,
      4 * ((Real.log x) ^ M + 2) ≤ c_m * x * (Real.log x) ^ (-2 - γ / 2) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (M + 2 + γ / 2) one_pos).bound
      (show (0 : ℝ) < c_m / 12 by positivity)
    filter_upwards [ho, eventually_ge_atTop (Real.exp 4)] with x hx hxe
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe
    have hL4 : 4 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hL0 : 0 < Real.log x := by linarith only [hL4]
    have hL1 : 1 ≤ Real.log x := by linarith only [hL4]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.rpow_one,
      Real.norm_of_nonneg hx0.le] at hx
    have h1LM : 1 ≤ (Real.log x) ^ M := Real.one_le_rpow hL1 hM0
    have hpow : (Real.log x) ^ (M + 2 + γ / 2) * (Real.log x) ^ (-2 - γ / 2) = (Real.log x) ^ M := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hL0.le (-2 - γ / 2))
    rw [hpow] at hmul
    have h2 : 12 * (Real.log x) ^ M ≤ c_m * x * (Real.log x) ^ (-2 - γ / 2) := by
      have heq : 12 * (c_m / 12 * x * (Real.log x) ^ (-2 - γ / 2)) =
          c_m * x * (Real.log x) ^ (-2 - γ / 2) := by ring
      linarith only [mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 12), heq]
    linarith only [h2, h1LM]
  have hL_delta : ∀ᶠ L : ℝ in atTop, (M + 8) * Real.log L / L ≤ (1 / 4) * L ^ (-(γ / 2)) := by
    have hK : 0 < 4 * (M + 8) := by positivity
    have ho := (isLittleO_log_rpow_atTop h1g).bound (show (0 : ℝ) < 1 / (4 * (M + 8)) by positivity)
    filter_upwards [ho, eventually_ge_atTop (4 : ℝ)] with L hL hL4
    have hL0 : 0 < L := by linarith only [hL4]
    have hL1 : 1 ≤ L := by linarith only [hL4]
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hmul := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4 * (M + 8) by positivity)
    have hcan : 4 * (M + 8) * (1 / (4 * (M + 8)) * L ^ (1 - γ / 2)) = L ^ (1 - γ / 2) := by
      field_simp [hK.ne']
    have h1 : 4 * (M + 8) * Real.log L ≤ L ^ (1 - γ / 2) := by linarith only [hmul, hcan]
    have hdiv := div_le_div_of_nonneg_right h1 (show 0 ≤ 4 * L by positivity)
    have hlhs : 4 * (M + 8) * Real.log L / (4 * L) = (M + 8) * Real.log L / L := by
      field_simp [hL0.ne']
    have hrhs : L ^ (1 - γ / 2) / (4 * L) = (1 / 4) * L ^ (-(γ / 2)) := by
      have hpow : L ^ (1 - γ / 2) = L * L ^ (-(γ / 2)) := by
        rw [show (1 - γ / 2 : ℝ) = 1 + -(γ / 2) by ring, Real.rpow_add hL0, Real.rpow_one]
      rw [hpow]; field_simp [hL0.ne']
    linarith only [hdiv, hlhs, hrhs]
  have hL_8 : ∀ᶠ L : ℝ in atTop, 8 / L ≤ L ^ (-(γ / 2)) := by
    have h := (tendsto_rpow_atTop h1g).eventually_ge_atTop (8 : ℝ)
    filter_upwards [h, eventually_ge_atTop (4 : ℝ)] with L hL hL4
    have hL0 : 0 < L := by linarith only [hL4]
    have hdiv := div_le_div_of_nonneg_right hL hL0.le
    have hrhs : L ^ (1 - γ / 2) / L = L ^ (-(γ / 2)) := by
      have hpow : L ^ (1 - γ / 2) = L * L ^ (-(γ / 2)) := by
        rw [show (1 - γ / 2 : ℝ) = 1 + -(γ / 2) by ring, Real.rpow_add hL0, Real.rpow_one]
      rw [hpow]; field_simp [hL0.ne']
    linarith only [hdiv, hrhs]
  have hL_q : ∀ᶠ L : ℝ in atTop, L ^ (-(γ / 2)) ≤ 1 / 8 := by
    have ht : Tendsto (fun L : ℝ => L ^ (-(γ / 2))) atTop (nhds 0) := tendsto_rpow_neg_atTop hγh
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with L hL
    linarith only [hL]
  have hL_CT : ∀ᶠ L : ℝ in atTop, 4 * C_T / c_m * L ^ (-γ) ≤ L ^ (-(γ / 2)) := by
    have h := (tendsto_rpow_atTop hγh).eventually_ge_atTop (4 * C_T / c_m)
    filter_upwards [h, eventually_ge_atTop (4 : ℝ)] with L hL hL4
    have hL0 : 0 < L := by linarith only [hL4]
    have hmul := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le (-γ))
    have hpow : L ^ (γ / 2) * L ^ (-γ) = L ^ (-(γ / 2)) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    linarith only [hmul, hpow]
  have hL_all := Real.tendsto_log_atTop.eventually
    ((eventually_ge_atTop (max 4 (Real.exp 1))).and
      (hL_delta.and (hL_8.and (hL_q.and hL_CT))))
  filter_upwards [eventually_ge_atTop (Real.exp 4), hL_pexp, hL_cm, hL_all]
    with x hxe hpexp hcm_ev ⟨hLmax, hdel, h8, hq, hCT_ev⟩
  have hL4 : 4 ≤ Real.log x := le_trans (le_max_left _ _) hLmax
  have hLe1 : Real.exp 1 ≤ Real.log x := le_trans (le_max_right _ _) hLmax
  have hL0 : 0 < Real.log x := by linarith only [hL4]
  have hlogL1 : 1 ≤ Real.log (Real.log x) := by rw [Real.le_log_iff_exp_le hL0]; exact hLe1
  have hlog2 : Real.log 2 ≤ Real.log (Real.log x) := by
    have := Real.log_two_lt_d9; linarith only [this, hlogL1]
  exact ⟨hxe, hL4, hlogL1, hlog2, hpexp, hdel, h8, hq, hCT_ev, hcm_ev⟩

private lemma count_transfer_bound {R M_main L η δ : ℝ} {cnt_ge : ℝ}
    (hL0 : 0 < L) (hM0 : 0 < M_main) (hη0 : 0 ≤ η) (hη8 : η ≤ 1 / 8)
    (hδ0 : 0 ≤ δ) (hδ4 : δ ≤ (1 / 4) * η)
    (hcmp1 : (1 - δ) * L ^ 2 * cnt_ge ≤ R)
    (hcmp2 : R ≤ (1 + δ) * L ^ 2 * cnt_ge)
    (hR_err : |R - M_main * L ^ 2| ≤ 3 * η * (M_main * L ^ 2)) :
    (1 - 4 * η) * M_main ≤ cnt_ge ∧ cnt_ge ≤ (1 + 8 * η) * M_main := by
  have hL2_pos : 0 < L ^ 2 := by positivity
  have hδ_half : δ ≤ 1 / 2 := by linarith only [hδ4, hη8]
  constructor
  · have h1 : (1 - 3 * η) * (M_main * L ^ 2) ≤ R := by
      have := (abs_le.mp hR_err).1; linarith only [this]
    have h2 : (1 - 3 * η) * M_main ≤ (1 + δ) * cnt_ge := by
      have hle : (1 - 3 * η) * M_main * L ^ 2 ≤ (1 + δ) * cnt_ge * L ^ 2 := by
        linarith only [le_trans h1 hcmp2]
      exact le_of_mul_le_mul_right hle hL2_pos
    have h3 : (1 - 4 * η) * (1 + δ) ≤ 1 - 3 * η := by nlinarith only [hδ4, hδ0, hη0, hη8]
    have h4 : (1 + δ) * ((1 - 4 * η) * M_main) ≤ (1 + δ) * cnt_ge := by
      have hm := mul_le_mul_of_nonneg_right h3 hM0.le
      linarith only [hm, h2]
    exact le_of_mul_le_mul_left h4 (by linarith only [hδ0])
  · have h1 : R ≤ (1 + 3 * η) * (M_main * L ^ 2) := by
      have := (abs_le.mp hR_err).2; linarith only [this]
    have h2 : (1 - δ) * cnt_ge ≤ (1 + 3 * η) * M_main := by
      have hle : (1 - δ) * cnt_ge * L ^ 2 ≤ (1 + 3 * η) * M_main * L ^ 2 := by
        linarith only [le_trans hcmp1 h1]
      exact le_of_mul_le_mul_right hle hL2_pos
    have h3 : 1 + 3 * η ≤ (1 - δ) * (1 + 8 * η) := by nlinarith only [hδ4, hδ0, hη0, hη8]
    have h4 : (1 - δ) * cnt_ge ≤ (1 - δ) * ((1 + 8 * η) * M_main) := by
      have hm := mul_le_mul_of_nonneg_right h3 hM0.le
      linarith only [hm, h2]
    exact le_of_mul_le_mul_left h4 (by linarith only [hδ_half])

set_option maxHeartbeats 1200000 in
theorem cor114_main : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let msetN := fun (k : ℕ) (B x : ℝ) (N : ℤ) => (mset k B x).filter (fun a => Nat.Coprime a N.natAbs); let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; let cntJ := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) (Classical.decPred _) (Finset.range (Nat.floor x + 1)); let cntP := fun (k : ℕ) (B x : ℝ) (N : ℤ) (u v : ℝ) => @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v ∧ ∃ a ∈ msetN k B x N, ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) (Classical.decPred _) (Finset.range (Nat.floor x + 1)); ∀ k : ℕ, 7 ≤ k → ∀ γ : ℝ, 0 < γ → γ ≤ 1 → γ < ((k : ℝ) - 6) / 4 →
  ∃ B₆ : ℝ, 2 ≤ B₆ ∧ ∃ ζ : ℝ, 99 / 100 ≤ ζ ∧ ζ < 1 ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
    ∀ B : ℝ, B₆ ≤ B → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 2000 → ¬ bad x ζ A₀ N.natAbs →
        (∀ y : ℝ, 1000 * (N.natAbs : ℝ) ≤ y → y ≤ x / 2 →
          |(((cntP k B x N y x).card : ℝ)) - (∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)) * (x - y) / (Real.log x) ^ 2| ≤
            C * (Real.log x) ^ (-(γ / 2)) * (∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)) * (x - y) / (Real.log x) ^ 2) ∧
        (∃ E : Finset ℕ, E ⊆ msetN k B x N ∧ (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-(γ / 2)) ∧
          ((E.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ)) ∧
          ∀ a ∈ msetN k B x N, a ∉ E → ∀ y : ℝ, 1000 * (N.natAbs : ℝ) ≤ y → y ≤ x / 2 →
            |(((cntJ x N a y x).card : ℝ)) - Sa N a * (x - y) / ((a : ℝ) * (Real.log x) ^ 2)| ≤ C * (Real.log x) ^ (-(γ / 2)) * Sa N a * (x - y) / ((a : ℝ) * (Real.log x) ^ 2))) := by
  classical
  intro mult mset S Sa msetN bad cntJ cntP k hk γ hγ0 hγ1 hγk
  have hlt : 6 + 4 * ((0 : ℝ) + γ) < (k : ℝ) := by linarith only [hγk]
  obtain ⟨B₆, hB₆, ζ, hζ99, hζ1, A₀, hA₀, hThm⟩ :=
    KcShiftThm113Proof.thm113_main 0 γ le_rfl hγ0 k hlt
  refine ⟨B₆, hB₆, ζ, hζ99, hζ1, A₀, hA₀, ?_⟩
  intro B hB
  have hB2 : 2 ≤ B := le_trans hB₆ hB
  obtain ⟨C_T, hCT, x_T, hx_T3, hThm1, hThm2⟩ := hThm B hB
  obtain ⟨x_m, hx_mT, hMass⟩ := hThm2 (1 / 2) (by norm_num)
  let c_m : ℝ := (1 / 2) * (Real.log 2) ^ k
  have hcm_pos : 0 < c_m := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [c_m]; positivity
  obtain ⟨x_ev, hx_ev⟩ := eventually_atTop.mp (ev_cor114_params k B γ C_T c_m hB2 hγ0 hγ1 hCT hcm_pos)
  let C : ℝ := max 10 C_T
  have hC10 : 10 ≤ C := le_max_left 10 C_T
  have hCCT : C_T ≤ C := le_max_right 10 C_T
  have hC_pos : 0 < C := by linarith only [hC10]
  let x₀ : ℝ := max x_m x_ev
  have hx₀3 : 3 ≤ x₀ := le_trans (le_trans hx_T3 hx_mT) (le_max_left _ _)
  refine ⟨C, hC_pos, x₀, hx₀3, ?_⟩
  intro x hx N hN hNe hN2000 hnb
  have hxm' : x_m ≤ x := le_trans (le_max_left _ _) hx
  have hxT' : x_T ≤ x := le_trans hx_mT hxm'
  have hxev' : x_ev ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hxe4, hL4, hlogL1, hlog2_le, hPexp, hδ_le, h8L, hη8, hCT_le, hcm_card⟩ := hx_ev x hxev'
  let L : ℝ := Real.log x
  let M : ℝ := ((7 : ℝ) ^ k - 1) * B / 3
  let u₀ : ℝ := x / L ^ 3
  let δ_log : ℝ := (M + 8) * Real.log L / L
  let Rw := fun (a : ℕ) (u v : ℝ) =>
    ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hL0 : 0 < L := by linarith only [hL4]
  have hL1 : 1 ≤ L := by linarith only [hL4]
  have hM0 : 0 ≤ M := by
    have h7 : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    dsimp [M]; nlinarith only [h7, hB2]
  have hδ0 : 0 ≤ δ_log := by dsimp [δ_log]; positivity
  have hη0 : 0 ≤ L ^ (-(γ / 2)) := Real.rpow_nonneg hL0.le _
  have hδ_half : δ_log ≤ 1 / 2 := by
    have h1 : δ_log ≤ (1 / 4) * L ^ (-(γ / 2)) := hδ_le
    linarith only [h1, hη8]
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
  have hu₀_half : u₀ ≤ x / 2 := by
    dsimp [u₀]
    have hL2 : (16 : ℝ) ≤ L ^ 2 := by nlinarith only [hL4]
    have hL3 : (2 : ℝ) ≤ L ^ 3 := by nlinarith only [hL2, hL4]
    exact div_le_div_of_nonneg_left hx0.le (by norm_num) hL3
  have hmset_bounds : ∀ a ∈ msetN k B x N, 1 ≤ a ∧ (a : ℝ) ≤ L ^ M := by
    intro a ha
    have ham : a ∈ mset k B x := (Finset.mem_filter.mp ha).1
    obtain ⟨f, hfp, hfI, rfl⟩ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ham).2
    refine ⟨Finset.one_le_prod fun i _ => (hfp i).one_le, ?_⟩
    rw [Nat.cast_prod]
    calc ∏ i : Fin k, ((f i : ℕ) : ℝ)
        ≤ ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hfI i).2)
      _ = L ^ (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B) := (Real.rpow_sum_of_pos hL0 _ _).symm
      _ = L ^ M := by
          congr 1; dsimp [M]
          rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
            ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
          ring
  have hLM_u₀ : L ^ M ≤ u₀ := by
    dsimp [u₀]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 3)]
    have hpow : L ^ M * L ^ 3 = L ^ (M + 3) := by
      rw [Real.rpow_add hL0, Real.rpow_ofNat]
    have hexp : L ^ (M + 3) ≤ L ^ (M + 3 + 2 * (7 : ℝ) ^ k * B) :=
      Real.rpow_le_rpow_of_exponent_le hL1
        (le_add_of_nonneg_right (by positivity))
    have hpos : 0 < L ^ (M + 3 + 2 * (7 : ℝ) ^ k * B) := Real.rpow_pos_of_pos hL0 _
    rw [hpow]; linarith only [hexp, hPexp, hpos]
  have hcard_msetN : ((msetN k B x N).card : ℝ) ≤ L ^ M + 2 := by
    have hsub : msetN k B x N ⊆ Finset.range (Nat.ceil (L ^ M) + 1) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have h1 : (msetN k B x N).card ≤ Nat.ceil (L ^ M) + 1 := by
      simpa only [Finset.card_range] using Finset.card_le_card hsub
    have h2 : ((msetN k B x N).card : ℝ) ≤ (Nat.ceil (L ^ M) : ℝ) + 1 := by exact_mod_cast h1
    have h3 : (Nat.ceil (L ^ M) : ℝ) < L ^ M + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hL0.le M)
    linarith only [h2, h3]
  have hmass_lo : c_m ≤ ∑ a ∈ msetN k B x N, Sa N a / (a : ℝ) := by
    have hm := hMass x hxm' N hN hNe hN2000 hnb
    have hSN1 : 1 ≤ S N := by
      have h1 := Sa_ge_one N 1
      simpa only [Nat.primeFactors_one, Finset.prod_empty, mul_one] using h1
    have hlo := (abs_le.mp hm).1
    have hlog2_nn : 0 ≤ (Real.log 2) ^ k := pow_nonneg (Real.log_nonneg (by norm_num)) k
    dsimp [c_m]
    nlinarith only [hlo, hSN1, hlog2_nn]
  obtain ⟨_, hT2, E, hE_sub, hE_recip, hE_card, hT3⟩ := hThm1 x hxT' N hN hNe hN2000 hnb
  -- Common per-a helper for any y ∈ [1000|N|, x/2]
  have hper_y : ∀ y : ℝ, 1000 * (N.natAbs : ℝ) ≤ y → y ≤ x / 2 →
      let w := max y u₀
      1000 * (N.natAbs : ℝ) ≤ w ∧ u₀ ≤ w ∧ w ≤ x / 2 ∧ w ≤ x ∧ w - y ≤ u₀ ∧ x / 2 ≤ x - y := by
    intro y hyN hy2 w
    refine ⟨le_trans hyN (le_max_left _ _), le_max_right _ _, max_le hy2 hu₀_half,
      le_trans (max_le hy2 hu₀_half) (by linarith only [hx0]), ?_, by linarith only [hy2]⟩
    dsimp [w]
    rcases le_total y u₀ with h | h
    · rw [max_eq_right h]; linarith only [hyN, Nat.cast_nonneg (α := ℝ) N.natAbs]
    · rw [max_eq_left h]; linarith only [hu₀_pos]
  have hlo_a : ∀ (y : ℝ), 1000 * (N.natAbs : ℝ) ≤ y → y ≤ x / 2 → ∀ a ∈ msetN k B x N,
      (((@Finset.filter ℕ (fun p : ℕ => (p : ℝ) ≤ max y u₀) (Classical.decPred _)
        (cntJ x N a y x)).card : ℝ)) ≤
        (6 / L) * (Sa N a * (x - y) / ((a : ℝ) * L ^ 2)) := by
    intro y hyN hy2 a ha
    obtain ⟨ha1, haM⟩ := hmset_bounds a ha
    have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hSa1 : (1 : ℝ) ≤ Sa N a := Sa_ge_one N a
    rcases le_or_gt u₀ y with huy | huy
    · have hmax : max y u₀ = y := max_eq_left huy
      have hemp : @Finset.filter ℕ (fun p : ℕ => (p : ℝ) ≤ max y u₀) (Classical.decPred _)
          (cntJ x N a y x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have h1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2
        have h2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).1).2.2.1
        rw [hmax] at h1
        linarith only [h1, h2]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ x - y := by linarith only [hy2, hx0]
      positivity
    · have hmax : max y u₀ = u₀ := max_eq_right huy.le
      rw [hmax]
      have h1 := cnt_lo_card_le (x := x) (y := y) (w := u₀) (N := N) ha1 hu₀_pos.le
      have hNu : (N.natAbs : ℝ) ≤ u₀ := by linarith only [hyN, huy, Nat.cast_nonneg (α := ℝ) N.natAbs]
      have hau : 1 ≤ u₀ / (a : ℝ) := (one_le_div ha0).mpr (haM.trans hLM_u₀)
      have h2 : (u₀ + (N.natAbs : ℝ)) / (a : ℝ) + 1 ≤ 3 * (u₀ / (a : ℝ)) := by
        have hdiv : (u₀ + (N.natAbs : ℝ)) / (a : ℝ) ≤ (2 * u₀) / (a : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hNu]) ha0.le
        have heq : (2 * u₀) / (a : ℝ) = 2 * (u₀ / (a : ℝ)) := by ring
        linarith only [hdiv, heq, hau]
      have h3 : 3 * (u₀ / (a : ℝ)) ≤ (6 / L) * (Sa N a * (x - y) / ((a : ℝ) * L ^ 2)) := by
        have hxy : x ≤ 2 * (x - y) := by linarith only [hy2]
        have hnum : 3 * x ≤ 6 * (Sa N a * (x - y)) := by
          have hnn : 0 ≤ x - y := by linarith only [hy2, hx0]
          nlinarith only [hxy, hSa1, hnn]
        have hden : (0 : ℝ) < (a : ℝ) * L ^ 3 := by positivity
        have hdiv := div_le_div_of_nonneg_right hnum hden.le
        have hlhs : 3 * x / ((a : ℝ) * L ^ 3) = 3 * (u₀ / (a : ℝ)) := by dsimp [u₀]; field_simp [ha0.ne', hL0.ne']
        have hrhs : 6 * (Sa N a * (x - y)) / ((a : ℝ) * L ^ 3) =
            (6 / L) * (Sa N a * (x - y) / ((a : ℝ) * L ^ 2)) := by field_simp [ha0.ne', hL0.ne']
        linarith only [hdiv, hlhs, hrhs]
      exact h1.trans (h2.trans h3)
  have hge_diff : ∀ (y : ℝ) (a : ℕ), 1000 * (N.natAbs : ℝ) ≤ y → y ≤ x / 2 →
      let w := max y u₀
      let cnt_ge := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
        ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1))
      let cnt_hi := @Finset.filter ℕ (fun p : ℕ => w < (p : ℝ)) (Classical.decPred _) (cntJ x N a y x)
      (cnt_ge.card : ℝ) - 1 ≤ (cnt_hi.card : ℝ) ∧ (cnt_hi.card : ℝ) ≤ (cnt_ge.card : ℝ) := by
    intro y a _ _ w cnt_ge cnt_hi
    have hsub : cnt_hi ⊆ cnt_ge := by
      intro p hp
      obtain ⟨hJ, hpw⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp
      obtain ⟨hR, hpP, _, hpx, hq⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hJ
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hR, hpP, hpw.le, hpx, hq⟩
    have hdiff1 : (cnt_ge \ cnt_hi).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p₁ hp₁ p₂ hp₂
      obtain ⟨hg₁, hn₁⟩ := Finset.mem_sdiff.mp hp₁
      obtain ⟨hg₂, hn₂⟩ := Finset.mem_sdiff.mp hp₂
      have hge₁ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hg₁).2.2.1
      have hge₂ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hg₂).2.2.1
      have hle₁ : (p₁ : ℝ) ≤ w := by
        by_contra hlt; push Not at hlt
        obtain ⟨hR, hpP, _, hpx, hq⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hg₁
        have hy_lt : y < (p₁ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlt
        exact hn₁ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hR, hpP, hy_lt, hpx, hq⟩, hlt⟩)
      have hle₂ : (p₂ : ℝ) ≤ w := by
        by_contra hlt; push Not at hlt
        obtain ⟨hR, hpP, _, hpx, hq⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hg₂
        have hy_lt : y < (p₂ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlt
        exact hn₂ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hR, hpP, hy_lt, hpx, hq⟩, hlt⟩)
      have heqR : (p₁ : ℝ) = (p₂ : ℝ) := by linarith only [hge₁, hle₁, hge₂, hle₂]
      exact_mod_cast heqR
    have hsplit := Finset.card_sdiff_add_card_eq_card hsub
    have hsplitR : ((cnt_ge \ cnt_hi).card : ℝ) + (cnt_hi.card : ℝ) = (cnt_ge.card : ℝ) := by
      exact_mod_cast hsplit
    have hdiffR : ((cnt_ge \ cnt_hi).card : ℝ) ≤ 1 := by exact_mod_cast hdiff1
    have hle : (cnt_hi.card : ℝ) ≤ (cnt_ge.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    exact ⟨by linarith only [hsplitR, hdiffR], hle⟩
  refine ⟨?_, ?_⟩
  · -- Part (i): total prime-pair count cntP k B x N y x
    intro y hyN hy2
    let w : ℝ := max y u₀
    obtain ⟨hwN, hwu₀, hw2, hwx, hwy, hxy_half⟩ := hper_y y hyN hy2
    have hxy_pos : 0 < x - y := by linarith only [hxy_half, hx0]
    let m_tot : ℝ := ∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)
    have hm_pos : 0 < m_tot := lt_of_lt_of_le hcm_pos hmass_lo
    let M_tot : ℝ := m_tot * (x - y) / L ^ 2
    have hMtot_pos : 0 < M_tot := by dsimp [M_tot]; positivity
    have hMtot_L2 : M_tot * L ^ 2 = m_tot * (x - y) := by dsimp [M_tot]; field_simp [hL0.ne']
    let cntP_lo := @Finset.filter ℕ (fun p : ℕ => (p : ℝ) ≤ w) (Classical.decPred _) (cntP k B x N y x)
    let cntP_hi := @Finset.filter ℕ (fun p : ℕ => w < (p : ℝ)) (Classical.decPred _) (cntP k B x N y x)
    have hcardP_split : ((cntP k B x N y x).card : ℝ) = (cntP_lo.card : ℝ) + (cntP_hi.card : ℝ) := by
      have hu : cntP_lo ∪ cntP_hi = cntP k B x N y x := by
        ext p; simp only [cntP_lo, cntP_hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt (p : ℝ) w with h1 | h2
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2⟩
      have hd : Disjoint cntP_lo cntP_hi := by
        rw [Finset.disjoint_left]; intro p h1 h2
        linarith only [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hnat : (cntP k B x N y x).card = cntP_lo.card + cntP_hi.card := by
        rw [← hu, Finset.card_union_of_disjoint hd]
      exact_mod_cast hnat
    let cnt_hi_a : ℕ → Finset ℕ := fun a =>
      @Finset.filter ℕ (fun p : ℕ => w < (p : ℝ)) (Classical.decPred _) (cntJ x N a y x)
    let cnt_ge_a : ℕ → Finset ℕ := fun a =>
      @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
        ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1))
    let cnt_lo_a : ℕ → Finset ℕ := fun a =>
      @Finset.filter ℕ (fun p : ℕ => (p : ℝ) ≤ w) (Classical.decPred _) (cntJ x N a y x)
    have hP_lo_le : (cntP_lo.card : ℝ) ≤ L ^ (-(γ / 2)) * M_tot := by
      have hsub : cntP_lo ⊆ (msetN k B x N).biUnion cnt_lo_a := by
        intro p hp
        obtain ⟨hP, hpw⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp
        obtain ⟨hR, hpP, hpy, hpx, a, ha, hq⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP
        exact Finset.mem_biUnion.mpr ⟨a, ha,
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hR, hpP, hpy, hpx, hq⟩, hpw⟩⟩
      have hcard_nat : cntP_lo.card ≤ ∑ a ∈ msetN k B x N, (cnt_lo_a a).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hcardR : (cntP_lo.card : ℝ) ≤ ∑ a ∈ msetN k B x N, ((cnt_lo_a a).card : ℝ) := by
        exact_mod_cast hcard_nat
      have hsum : ∑ a ∈ msetN k B x N, ((cnt_lo_a a).card : ℝ) ≤ (6 / L) * M_tot := by
        calc ∑ a ∈ msetN k B x N, ((cnt_lo_a a).card : ℝ)
            ≤ ∑ a ∈ msetN k B x N, (6 / L) * (Sa N a * (x - y) / ((a : ℝ) * L ^ 2)) :=
              Finset.sum_le_sum fun a ha => hlo_a y hyN hy2 a ha
          _ = (6 / L) * M_tot := by
              rw [← Finset.mul_sum]; dsimp [M_tot, m_tot]
              rw [Finset.sum_mul, Finset.sum_div]; congr 1
              refine Finset.sum_congr rfl fun a _ => ?_; ring
      have h6L : 6 / L ≤ L ^ (-(γ / 2)) := by
        have h68 : 6 / L ≤ 8 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
        linarith only [h68, h8L]
      exact hcardR.trans (hsum.trans (mul_le_mul_of_nonneg_right h6L hMtot_pos.le))
    have hP_hi_eq : (cntP_hi.card : ℝ) = ∑ a ∈ msetN k B x N, ((cnt_hi_a a).card : ℝ) := by
      have heq_set : cntP_hi = (msetN k B x N).biUnion cnt_hi_a := by
        ext p
        simp only [cntP_hi, cnt_hi_a, cntP, cntJ, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hR, hpP, hpy, hpx, a, ha, hq⟩, hpw⟩
          exact ⟨a, ha, ⟨hR, hpP, hpy, hpx, hq⟩, hpw⟩
        · rintro ⟨a, ha, ⟨hR, hpP, hpy, hpx, hq⟩, hpw⟩
          exact ⟨⟨hR, hpP, hpy, hpx, a, ha, hq⟩, hpw⟩
      have hdisj : Set.PairwiseDisjoint (msetN k B x N : Set ℕ) cnt_hi_a := by
        intro a₁ ha₁ a₂ ha₂ hne
        have hm₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2
        have hm₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2
        have hd := cnt_hi_disjoint hxe4 hB2 rfl hPexp hwu₀ hwN hm₁ hm₂ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        have h1 : p ∈ @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
            ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a₁ : ℤ) * (q : ℤ))
            (Classical.decPred _) (Finset.range (Nat.floor x + 1)) := by
          obtain ⟨hJ, hpw⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp₁
          obtain ⟨hR, hpP, _, hpx, hq⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hJ
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hR, hpP, hpw, hpx, hq⟩
        have h2 : p ∈ @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
            ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a₂ : ℤ) * (q : ℤ))
            (Classical.decPred _) (Finset.range (Nat.floor x + 1)) := by
          obtain ⟨hJ, hpw⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp₂
          obtain ⟨hR, hpP, _, hpx, hq⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hJ
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hR, hpP, hpw, hpx, hq⟩
        exact Finset.disjoint_left.mp hd h1 h2
      have hnat : cntP_hi.card = ∑ a ∈ msetN k B x N, (cnt_hi_a a).card := by
        rw [heq_set, Finset.card_biUnion hdisj]
      exact_mod_cast hnat
    have hRw_tot_cmp : (1 - δ_log) * L ^ 2 * (∑ a ∈ msetN k B x N, ((cnt_ge_a a).card : ℝ)) ≤
        ∑ a ∈ msetN k B x N, Rw a w x ∧
        ∑ a ∈ msetN k B x N, Rw a w x ≤
        (1 + δ_log) * L ^ 2 * (∑ a ∈ msetN k B x N, ((cnt_ge_a a).card : ℝ)) := by
      have hper : ∀ a ∈ msetN k B x N,
          (1 - δ_log) * L ^ 2 * ((cnt_ge_a a).card : ℝ) ≤ Rw a w x ∧
          Rw a w x ≤ (1 + δ_log) * L ^ 2 * ((cnt_ge_a a).card : ℝ) := fun a ha => by
        obtain ⟨ha1, haM⟩ := hmset_bounds a ha
        exact Rw_between_cnt_ge hxe4 ha1 haM hM0 hwu₀ hwx hwN ⟨hL4, hlogL1, hlog2_le⟩ rfl hδ_half
      rw [Finset.mul_sum, Finset.mul_sum]
      exact ⟨Finset.sum_le_sum fun a ha => (hper a ha).1, Finset.sum_le_sum fun a ha => (hper a ha).2⟩
    have hRw_tot_err : |∑ a ∈ msetN k B x N, Rw a w x - M_tot * L ^ 2| ≤
        3 * L ^ (-(γ / 2)) * (M_tot * L ^ 2) := by
      have h2 := hT2 w x hwN hwx le_rfl
      dsimp only at h2
      rw [show (-(0 : ℝ) - γ : ℝ) = -γ by ring] at h2
      have h1_err : C_T * x * L ^ (-γ) ≤ L ^ (-(γ / 2)) * (m_tot * (x - y)) := by
        have hstep1 : C_T * x * L ^ (-γ) ≤ (4 * C_T / c_m * L ^ (-γ)) * (c_m * (x / 2)) := by
          have heq : (4 * C_T / c_m * L ^ (-γ)) * (c_m * (x / 2)) = 2 * (C_T * x * L ^ (-γ)) := by
            field_simp [hcm_pos.ne']; ring
          have hnn : 0 ≤ C_T * x * L ^ (-γ) := by positivity
          linarith only [heq, hnn]
        have hstep2 : (4 * C_T / c_m * L ^ (-γ)) * (c_m * (x / 2)) ≤ L ^ (-(γ / 2)) * (c_m * (x / 2)) :=
          mul_le_mul_of_nonneg_right hCT_le (by positivity)
        have hstep3 : L ^ (-(γ / 2)) * (c_m * (x / 2)) ≤ L ^ (-(γ / 2)) * (m_tot * (x - y)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hmass_lo hxy_half (by positivity) hm_pos.le) hη0
        exact hstep1.trans (hstep2.trans hstep3)
      have hwy_err : (w - y) * m_tot ≤ L ^ (-(γ / 2)) * (m_tot * (x - y)) := by
        have hwy_le : w - y ≤ (2 / L) * (x - y) := by
          have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL4]
          have h1 : x / L ^ 3 ≤ x / L := by
            have hL3 : L ≤ L ^ 3 := by nlinarith only [hL2, hL4]
            exact div_le_div_of_nonneg_left hx0.le hL0 hL3
          have h2 : x / L ≤ (2 / L) * (x - y) := by
            have heq : (2 / L) * (x - y) = (2 * (x - y)) / L := by ring
            rw [heq]; exact div_le_div_of_nonneg_right (by linarith only [hxy_half]) hL0.le
          exact hwy.trans (h1.trans h2)
        have h2L : 2 / L ≤ L ^ (-(γ / 2)) := by
          have h28 : 2 / L ≤ 8 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
          linarith only [h28, h8L]
        have h3 := mul_le_mul_of_nonneg_right hwy_le hm_pos.le
        have h4 := mul_le_mul_of_nonneg_right h2L (show 0 ≤ m_tot * (x - y) by positivity)
        have heq : (2 / L) * (x - y) * m_tot = (2 / L) * (m_tot * (x - y)) := by ring
        linarith only [h3, h4, heq]
      have hsplit : ∑ a ∈ msetN k B x N, Rw a w x - M_tot * L ^ 2 =
          (∑ a ∈ msetN k B x N, Rw a w x - (x - w) * m_tot) - (w - y) * m_tot := by
        rw [hMtot_L2]; ring
      rw [hsplit, hMtot_L2]
      have htri : |(∑ a ∈ msetN k B x N, Rw a w x - (x - w) * m_tot) - (w - y) * m_tot| ≤
          |∑ a ∈ msetN k B x N, Rw a w x - (x - w) * m_tot| + |(w - y) * m_tot| := by
        simpa [sub_eq_add_neg, abs_neg] using
          abs_add_le (∑ a ∈ msetN k B x N, Rw a w x - (x - w) * m_tot) (-((w - y) * m_tot))
      have habs_wy : |(w - y) * m_tot| = (w - y) * m_tot :=
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) hm_pos.le)
      rw [habs_wy] at htri
      have hnn : 0 ≤ L ^ (-(γ / 2)) * (m_tot * (x - y)) := by positivity
      linarith only [htri, h2, h1_err, hwy_err, hnn]
    obtain ⟨hge_lo, hge_hi⟩ := count_transfer_bound hL0 hMtot_pos hη0 hη8 hδ0 hδ_le
      hRw_tot_cmp.1 hRw_tot_cmp.2 hRw_tot_err
    have hhi_lo : (∑ a ∈ msetN k B x N, ((cnt_ge_a a).card : ℝ)) - ((msetN k B x N).card : ℝ) ≤
        (cntP_hi.card : ℝ) := by
      rw [hP_hi_eq]
      have h1 : ∑ a ∈ msetN k B x N, (((cnt_ge_a a).card : ℝ) - 1) ≤
          ∑ a ∈ msetN k B x N, ((cnt_hi_a a).card : ℝ) :=
        Finset.sum_le_sum fun a _ => (hge_diff y a hyN hy2).1
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      exact h1
    have hhi_hi : (cntP_hi.card : ℝ) ≤ ∑ a ∈ msetN k B x N, ((cnt_ge_a a).card : ℝ) := by
      rw [hP_hi_eq]
      exact Finset.sum_le_sum fun a _ => (hge_diff y a hyN hy2).2
    have hmsetN_le : ((msetN k B x N).card : ℝ) ≤ L ^ (-(γ / 2)) * M_tot := by
      have hpow : L ^ (-2 - γ / 2) = L ^ (-(γ / 2)) / L ^ 2 := by
        rw [show (-2 - γ / 2 : ℝ) = -(γ / 2) - (2 : ℝ) by ring, Real.rpow_sub hL0, Real.rpow_two]
      have h1 : 4 * ((msetN k B x N).card : ℝ) ≤ c_m * x * L ^ (-2 - γ / 2) :=
        le_trans (mul_le_mul_of_nonneg_left hcard_msetN (by norm_num)) hcm_card
      have h2 : c_m * x * L ^ (-2 - γ / 2) ≤ 2 * (L ^ (-(γ / 2)) * M_tot) := by
        rw [hpow]; dsimp [M_tot]
        have hstep : c_m * x ≤ 2 * (m_tot * (x - y)) := by
          have hcm_m : c_m * x ≤ m_tot * x := mul_le_mul_of_nonneg_right hmass_lo hx0.le
          nlinarith only [hcm_m, hxy_half, hm_pos]
        have hdiv := mul_le_mul_of_nonneg_right hstep (show 0 ≤ L ^ (-(γ / 2)) / L ^ 2 by positivity)
        have hlhs : c_m * x * (L ^ (-(γ / 2)) / L ^ 2) = c_m * x * (L ^ (-(γ / 2)) / L ^ 2) := rfl
        have hrhs : 2 * (m_tot * (x - y)) * (L ^ (-(γ / 2)) / L ^ 2) =
            2 * (L ^ (-(γ / 2)) * (m_tot * (x - y) / L ^ 2)) := by ring
        linarith only [hdiv, hrhs]
      have hnn : 0 ≤ ((msetN k B x N).card : ℝ) := Nat.cast_nonneg _
      linarith only [h1, h2, hnn]
    have hlo_nn : 0 ≤ (cntP_lo.card : ℝ) := Nat.cast_nonneg _
    have habsP : |((cntP k B x N y x).card : ℝ) - M_tot| ≤ 9 * L ^ (-(γ / 2)) * M_tot := by
      rw [abs_le, hcardP_split]
      constructor <;> linarith only [hge_lo, hge_hi, hhi_lo, hhi_hi, hP_lo_le, hmsetN_le, hlo_nn]
    have hEq_rhs : C * L ^ (-(γ / 2)) * m_tot * (x - y) / L ^ 2 = C * L ^ (-(γ / 2)) * M_tot := by
      dsimp [M_tot]; ring
    rw [hEq_rhs]
    have hmul := mul_le_mul_of_nonneg_right (show 9 ≤ C by linarith only [hC10])
      (show 0 ≤ L ^ (-(γ / 2)) * M_tot by positivity)
    linarith only [habsP, hmul]
  · -- Part (ii): per-multiplier count cntJ x N a y x outside E
    refine ⟨E, hE_sub, ?_, ?_, ?_⟩
    · exact hE_recip.trans (mul_le_mul_of_nonneg_right hCCT hη0)
    · have hnn : 0 ≤ (Real.log L) ^ k * L ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hCCT hnn
      have heq1 : C_T * ((Real.log L) ^ k * L ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ)) =
          C_T * (Real.log L) ^ k * L ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ) := by ring
      have heq2 : C * ((Real.log L) ^ k * L ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ)) =
          C * (Real.log L) ^ k * L ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ) := by ring
      linarith only [hE_card, h1, heq1, heq2]
    · intro a ha haE y hyN hy2
      let w : ℝ := max y u₀
      obtain ⟨hwN, hwu₀, hw2, hwx, hwy, hxy_half⟩ := hper_y y hyN hy2
      obtain ⟨ha1, haM⟩ := hmset_bounds a ha
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      have hSa1 : (1 : ℝ) ≤ Sa N a := Sa_ge_one N a
      have hxy_pos : 0 < x - y := by linarith only [hxy_half, hx0]
      let M_a : ℝ := Sa N a * (x - y) / ((a : ℝ) * L ^ 2)
      have hMa_pos : 0 < M_a := by dsimp [M_a]; positivity
      have hMa_L2 : M_a * L ^ 2 = Sa N a * (x - y) / (a : ℝ) := by
        dsimp [M_a]; field_simp [ha0.ne', hL0.ne']
      let cnt_lo := @Finset.filter ℕ (fun p : ℕ => (p : ℝ) ≤ w) (Classical.decPred _) (cntJ x N a y x)
      let cnt_hi := @Finset.filter ℕ (fun p : ℕ => w < (p : ℝ)) (Classical.decPred _) (cntJ x N a y x)
      let cnt_ge := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
        ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1))
      have hcard_split : ((cntJ x N a y x).card : ℝ) = (cnt_lo.card : ℝ) + (cnt_hi.card : ℝ) := by
        have hu : cnt_lo ∪ cnt_hi = cntJ x N a y x := by
          ext p; simp only [cnt_lo, cnt_hi, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases le_or_gt (p : ℝ) w with h1 | h2
            · exact Or.inl ⟨h, h1⟩
            · exact Or.inr ⟨h, h2⟩
        have hd : Disjoint cnt_lo cnt_hi := by
          rw [Finset.disjoint_left]; intro p h1 h2
          linarith only [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        have hnat : (cntJ x N a y x).card = cnt_lo.card + cnt_hi.card := by
          rw [← hu, Finset.card_union_of_disjoint hd]
        exact_mod_cast hnat
      have hRw_cmp := Rw_between_cnt_ge hxe4 ha1 haM hM0 hwu₀ hwx hwN ⟨hL4, hlogL1, hlog2_le⟩ rfl hδ_half
      have hRw_err : |Rw a w x - M_a * L ^ 2| ≤ 3 * L ^ (-(γ / 2)) * (M_a * L ^ 2) := by
        have h3 := hT3 a ha haE w x hwN hwx le_rfl
        dsimp only at h3
        rw [show (-(0 : ℝ) - γ / 2 : ℝ) = -(γ / 2) by ring] at h3
        have h3_xy : L ^ (-(γ / 2)) * Sa N a * x / (a : ℝ) ≤ 2 * L ^ (-(γ / 2)) * (M_a * L ^ 2) := by
          rw [hMa_L2]
          have hx_le : x ≤ 2 * (x - y) := by linarith only [hxy_half]
          have h1 := mul_le_mul_of_nonneg_left hx_le (show 0 ≤ L ^ (-(γ / 2)) * Sa N a / (a : ℝ) by positivity)
          have he1 : L ^ (-(γ / 2)) * Sa N a / (a : ℝ) * x = L ^ (-(γ / 2)) * Sa N a * x / (a : ℝ) := by ring
          have he2 : L ^ (-(γ / 2)) * Sa N a / (a : ℝ) * (2 * (x - y)) =
              2 * L ^ (-(γ / 2)) * (Sa N a * (x - y) / (a : ℝ)) := by ring
          linarith only [h1, he1, he2]
        have hwy_a : Sa N a * (w - y) / (a : ℝ) ≤ L ^ (-(γ / 2)) * (M_a * L ^ 2) := by
          rw [hMa_L2]
          have hwy_le : w - y ≤ (2 / L) * (x - y) := by
            have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL4]
            have h1 : x / L ^ 3 ≤ x / L := by
              have hL3 : L ≤ L ^ 3 := by nlinarith only [hL2, hL4]
              exact div_le_div_of_nonneg_left hx0.le hL0 hL3
            have h2 : x / L ≤ (2 / L) * (x - y) := by
              have heq : (2 / L) * (x - y) = (2 * (x - y)) / L := by ring
              rw [heq]; exact div_le_div_of_nonneg_right (by linarith only [hxy_half]) hL0.le
            exact hwy.trans (h1.trans h2)
          have h2L : 2 / L ≤ L ^ (-(γ / 2)) := by
            have h28 : 2 / L ≤ 8 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
            linarith only [h28, h8L]
          have h1 := mul_le_mul_of_nonneg_left hwy_le (show 0 ≤ Sa N a / (a : ℝ) by positivity)
          have h2 := mul_le_mul_of_nonneg_right h2L (show 0 ≤ Sa N a * (x - y) / (a : ℝ) by positivity)
          have he1 : Sa N a / (a : ℝ) * (w - y) = Sa N a * (w - y) / (a : ℝ) := by ring
          have he2 : Sa N a / (a : ℝ) * ((2 / L) * (x - y)) =
              (2 / L) * (Sa N a * (x - y) / (a : ℝ)) := by ring
          linarith only [h1, h2, he1, he2]
        have hsplit : Rw a w x - M_a * L ^ 2 =
            (Rw a w x - Sa N a * (x - w) / (a : ℝ)) - Sa N a * (w - y) / (a : ℝ) := by
          rw [hMa_L2]; ring
        rw [hsplit]
        have htri : |(Rw a w x - Sa N a * (x - w) / (a : ℝ)) - Sa N a * (w - y) / (a : ℝ)| ≤
            |Rw a w x - Sa N a * (x - w) / (a : ℝ)| + |Sa N a * (w - y) / (a : ℝ)| := by
          simpa [sub_eq_add_neg, abs_neg] using
            abs_add_le (Rw a w x - Sa N a * (x - w) / (a : ℝ)) (-(Sa N a * (w - y) / (a : ℝ)))
        have habs_wy : |Sa N a * (w - y) / (a : ℝ)| = Sa N a * (w - y) / (a : ℝ) :=
          abs_of_nonneg (div_nonneg (mul_nonneg (by linarith only [hSa1]) (sub_nonneg.mpr (le_max_left _ _))) ha0.le)
        rw [habs_wy] at htri
        linarith only [htri, h3, h3_xy, hwy_a]
      obtain ⟨hge_lo, hge_hi⟩ := count_transfer_bound hL0 hMa_pos hη0 hη8 hδ0 hδ_le
        hRw_cmp.1 hRw_cmp.2 hRw_err
      obtain ⟨hhi_lo, hhi_hi⟩ := hge_diff y a hyN hy2
      have hlo_le : (cnt_lo.card : ℝ) ≤ L ^ (-(γ / 2)) * M_a := by
        have h1 := hlo_a y hyN hy2 a ha
        have h6L : 6 / L ≤ L ^ (-(γ / 2)) := by
          have h68 : 6 / L ≤ 8 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
          linarith only [h68, h8L]
        exact h1.trans (mul_le_mul_of_nonneg_right h6L hMa_pos.le)
      have hone_le : (1 : ℝ) ≤ L ^ (-(γ / 2)) * M_a := by
        have h1 : (a : ℝ) * L ^ 3 ≤ x := by
          have h := mul_le_mul_of_nonneg_right (haM.trans hLM_u₀) (show 0 ≤ L ^ 3 by positivity)
          have hu : u₀ * L ^ 3 = x := by dsimp [u₀]; field_simp [hL0.ne']
          linarith only [h, hu]
        have h2 : (a : ℝ) * L ^ 3 ≤ 2 * (Sa N a * (x - y)) := by
          have h3 : x ≤ 2 * (Sa N a * (x - y)) := by nlinarith only [hxy_half, hSa1, hxy_pos]
          linarith only [h1, h3]
        have h3 : (1 : ℝ) ≤ (2 / L) * M_a := by
          have hden : (0 : ℝ) < (a : ℝ) * L ^ 3 := by positivity
          have hdiv := (one_le_div hden).mpr h2
          have hrhs : 2 * (Sa N a * (x - y)) / ((a : ℝ) * L ^ 3) = (2 / L) * M_a := by
            dsimp [M_a]; field_simp [ha0.ne', hL0.ne']
          linarith only [hdiv, hrhs]
        have h2L : 2 / L ≤ L ^ (-(γ / 2)) := by
          have h28 : 2 / L ≤ 8 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
          linarith only [h28, h8L]
        exact h3.trans (mul_le_mul_of_nonneg_right h2L hMa_pos.le)
      have hlo_nn : 0 ≤ (cnt_lo.card : ℝ) := Nat.cast_nonneg _
      have habsJ : |((cntJ x N a y x).card : ℝ) - M_a| ≤ 9 * L ^ (-(γ / 2)) * M_a := by
        rw [abs_le, hcard_split]
        constructor <;> linarith only [hge_lo, hge_hi, hhi_lo, hhi_hi, hlo_le, hone_le, hlo_nn]
      have hEq_rhs : C * L ^ (-(γ / 2)) * Sa N a * (x - y) / ((a : ℝ) * L ^ 2) =
          C * L ^ (-(γ / 2)) * M_a := by dsimp [M_a]; ring
      rw [hEq_rhs]
      have hmul := mul_le_mul_of_nonneg_right (show 9 ≤ C by linarith only [hC10])
        (show 0 ≤ L ^ (-(γ / 2)) * M_a by positivity)
      linarith only [habsJ, hmul]

end KcShiftCor114Proof
