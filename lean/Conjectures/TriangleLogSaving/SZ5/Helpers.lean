import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.SelbergSieve

open MeasureTheory Finset Real Set Filter
open scoped BigOperators

namespace TriangleLogSavingSZ5

/-! ### Elementary real & Chebyshev bounds -/

lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [Real.exp_neg] at h1
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at this; linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have ha : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [Real.exp_neg] at ha
    have := mul_le_mul_of_nonneg_right ha hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at this; linarith
  have := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at this

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

lemma sum_vonMangoldt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ 6 * (N : ℝ) := by
  have hEq : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n = Chebyshev.psi (N : ℝ) := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    congr 1
  rw [hEq]
  have hcheb := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have hlog4 : Real.log 4 ≤ 2 := by
    have : Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
    rw [this, Real.log_pow]; push_cast; linarith [log_two_le_one]
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

lemma sum_inv_sq_Ico_le_one (M : ℕ) :
    ∑ m ∈ Finset.Ico 2 M, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 := by
  have hle : ∑ m ∈ Finset.Ico 2 M, (1 : ℝ) / ((m : ℝ) ^ 2) ≤
      ∑ m ∈ Finset.Ico 2 M, ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
    apply Finset.sum_le_sum; intro m hm
    simp only [Finset.mem_Ico] at hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
    have h1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (m : ℝ) := by linarith
    have hEq : (1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [hEq, one_div_le_one_div (sq_pos_of_pos h2) (mul_pos h1 h2)]
    nlinarith
  refine hle.trans ?_
  by_cases hM : M ≤ 2
  · have : Finset.Ico 2 M = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num
  · push Not at hM
    have htel : ∑ m ∈ Finset.Ico 2 M, ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
        1 - 1 / ((M - 1 : ℕ) : ℝ) := by
      have hre : ∑ m ∈ Finset.Ico 2 M, ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
          ∑ k ∈ Finset.range (M - 2), ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
        apply Finset.sum_bij (fun m _ => m - 2)
        · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          refine ⟨k + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          simp only [Finset.mem_Ico] at hm
          have h1 : ((m - 2 + 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            have : m - 2 + 1 = m - 1 := by omega
            rw [this, Nat.cast_sub (by omega : 1 ≤ m)]; simp
          have h2 : ((m - 2 + 2 : ℕ) : ℝ) = (m : ℝ) := by
            have : m - 2 + 2 = m := by omega
            rw [this]
          rw [h1, h2]
      rw [hre]
      have hsum := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (M - 2)
      simp only [Nat.cast_add, Nat.cast_one] at hsum ⊢
      have hM1 : ((M - 1 : ℕ) : ℝ) = ((M - 2 : ℕ) : ℝ) + 1 := by
        have : M - 1 = (M - 2) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hM1]
      convert hsum using 1
      · apply Finset.sum_congr rfl; intro k _; push_cast; ring
      · simp
    rw [htel]
    have : 0 ≤ (1 : ℝ) / ((M - 1 : ℕ) : ℝ) := by positivity
    linarith

lemma sum_two_pow_lt_le {N : ℕ} :
    ∑ j ∈ (Finset.range N).filter (fun j => 2 ^ j < N), ((2 : ℝ) ^ j) ≤ 2 * (N : ℝ) := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hpos : 0 < N := Nat.pos_of_ne_zero hN
    set K := Nat.log 2 N
    have hsub : (Finset.range N).filter (fun j => 2 ^ j < N) ⊆ Finset.range (K + 1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have : j ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hj.2.le
      omega
    have hle1 : ∑ j ∈ (Finset.range N).filter (fun j => 2 ^ j < N), ((2 : ℝ) ^ j) ≤
        ∑ j ∈ Finset.range (K + 1), ((2 : ℝ) ^ j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hgeom : ∑ j ∈ Finset.range (K + 1), ((2 : ℝ) ^ j) = (2 : ℝ) ^ (K + 1) - 1 := by
      have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (K + 1)
      linarith
    have hpow : (2 : ℝ) ^ K ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hN
    have hpow1 : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by ring
    linarith

lemma sum_geom_inv_sqrt2_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / Real.sqrt 2) ^ k ≤ 4 := by
  have hlt : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact this
  have hnn : 0 ≤ (1 / Real.sqrt 2 : ℝ) := by positivity
  have hsum := (summable_geometric_of_lt_one hnn hlt).sum_le_tsum (Finset.range n) (fun k _ => pow_nonneg hnn k)
  rw [tsum_geometric_of_lt_one hnn hlt] at hsum
  refine hsum.trans ?_
  rw [← one_div, div_le_iff₀ (by linarith)]
  have hsq : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hinv : 1 / Real.sqrt 2 ≤ 5 / 7 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  linarith

lemma sum_geom_half_le (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  have hsum := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum (Finset.range n) (fun k _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum
  linarith

/-! ### Part 1: Exact dyadic double sum equivalence -/

noncomputable def gInner (s R : ℝ) (b : ℕ) : ℝ :=
  (2 / (2 : ℝ) ^ b) * min 1 (((2 : ℝ) ^ b / R) ^ s)

lemma gInner_nonneg {s R : ℝ} (hR : 0 < R) (b : ℕ) : 0 ≤ gInner s R b := by
  unfold gInner
  apply mul_nonneg (by positivity)
  exact le_min zero_le_one (Real.rpow_nonneg (by positivity) s)

lemma gInner_le_two_div {s R : ℝ} (b : ℕ) : gInner s R b ≤ 2 / (2 : ℝ) ^ b := by
  unfold gInner
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

lemma summable_gInner {s R : ℝ} (hR : 0 < R) : Summable (gInner s R) := by
  have hdom : Summable (fun b : ℕ => 2 / (2 : ℝ) ^ b) := by
    have hEq : (fun b : ℕ => 2 / (2 : ℝ) ^ b) = fun b => 2 * (1 / 2 : ℝ) ^ b := by
      ext b; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hEq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  exact Summable.of_nonneg_of_le (gInner_nonneg hR) gInner_le_two_div hdom

lemma tsum_two_div_two_pow : (∑' b : ℕ, (2 : ℝ) / (2 : ℝ) ^ b) = 4 := by
  have hEq : (fun b : ℕ => (2 : ℝ) / (2 : ℝ) ^ b) = fun b => 2 * (1 / 2 : ℝ) ^ b := by
    ext b; rw [one_div, inv_pow, div_eq_mul_inv]
  rw [hEq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma tsum_gInner_of_le_one {s R : ℝ} (hs0 : 0 < s) (hR0 : 0 < R) (hR1 : R ≤ 1) :
    (∑' b : ℕ, gInner s R b) = 4 := by
  have hEq : gInner s R = fun b : ℕ => 2 / (2 : ℝ) ^ b := by
    ext b
    unfold gInner
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ b / R := by
      rw [one_le_div hR0]
      exact hR1.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ b / R) ^ s := Real.one_le_rpow h1 hs0.le
    rw [min_eq_left h2, mul_one]
  rw [hEq, tsum_two_div_two_pow]

lemma tsum_gInner_bounds_of_one_le {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 1 ≤ R) :
    2 * R ^ (-s) ≤ (∑' b : ℕ, gInner s R b) ∧
    (∑' b : ℕ, gInner s R b) ≤ (2 / (1 - (2 : ℝ) ^ (s - 1)) + 4) * R ^ (-s) := by
  have hR0 : 0 < R := by linarith
  have hsum : Summable (gInner s R) := summable_gInner hR0
  constructor
  · have h0 := hsum.le_tsum 0 (fun b _ => gInner_nonneg hR0 b)
    have hg0 : gInner s R 0 = 2 * R ^ (-s) := by
      unfold gInner
      simp only [pow_zero, div_one, one_div]
      rw [Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le]
      have hle1 : R ^ (-s) ≤ 1 := by
        rw [Real.rpow_neg hR0.le, inv_le_one₀ (Real.rpow_pos_of_pos hR0 s)]
        exact Real.one_le_rpow hR hs0.le
      rw [min_eq_right hle1]
    linarith
  · set b0 : ℕ := ⌊Real.log R / Real.log 2⌋₊
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv_nn : 0 ≤ Real.log R / Real.log 2 := div_nonneg (Real.log_nonneg hR) hlog2_pos.le
    have hR_lt : R < (2 : ℝ) ^ (b0 + 1) := by
      have h1 : Real.log R / Real.log 2 < (b0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : Real.log R < ((b0 + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [div_lt_iff₀ hlog2_pos] at h1; push_cast; linarith
      have h3 : Real.log R < Real.log ((2 : ℝ) ^ (b0 + 1)) := by
        rw [Real.log_pow]; exact h2
      exact (Real.log_lt_log_iff hR0 (by positivity)).mp h3
    rw [← hsum.sum_add_tsum_nat_add (b0 + 1)]
    -- Head bound
    set r1 : ℝ := (2 : ℝ) ^ (s - 1)
    have hr1_nn : 0 ≤ r1 := Real.rpow_nonneg (by norm_num) _
    have hr1_lt : r1 < 1 := by
      dsimp only [r1]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hhead : ∑ b ∈ Finset.range (b0 + 1), gInner s R b ≤
        (2 / (1 - r1)) * R ^ (-s) := by
      have hterm : ∀ b ∈ Finset.range (b0 + 1),
          gInner s R b ≤ (2 * R ^ (-s)) * r1 ^ b := by
        intro b _
        unfold gInner
        calc (2 / (2 : ℝ) ^ b) * min 1 (((2 : ℝ) ^ b / R) ^ s)
            ≤ (2 / (2 : ℝ) ^ b) * ((2 : ℝ) ^ b / R) ^ s :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = (2 * R ^ (-s)) * r1 ^ b := by
              rw [Real.div_rpow (by positivity) hR0.le, ← Real.rpow_natCast (2 : ℝ) b,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, div_eq_mul_inv,
                ← Real.rpow_neg hR0.le, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              dsimp only [r1]
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (s - 1)) b, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              have hcomb : (2 : ℝ) ^ (-(b : ℝ)) * (2 : ℝ) ^ ((b : ℝ) * s) =
                  (2 : ℝ) ^ ((s - 1) * (b : ℝ)) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1; ring
              calc 2 * (2 : ℝ) ^ (-(b : ℝ)) * ((2 : ℝ) ^ ((b : ℝ) * s) * R ^ (-s))
                  = (2 * R ^ (-s)) * ((2 : ℝ) ^ (-(b : ℝ)) * (2 : ℝ) ^ ((b : ℝ) * s)) := by ring
                _ = (2 * R ^ (-s)) * (2 : ℝ) ^ ((s - 1) * (b : ℝ)) := by rw [hcomb]
      calc ∑ b ∈ Finset.range (b0 + 1), gInner s R b
          ≤ ∑ b ∈ Finset.range (b0 + 1), (2 * R ^ (-s)) * r1 ^ b := Finset.sum_le_sum hterm
        _ ≤ ∑' b : ℕ, (2 * R ^ (-s)) * r1 ^ b :=
            ((summable_geometric_of_lt_one hr1_nn hr1_lt).mul_left _).sum_le_tsum (Finset.range (b0 + 1)) (fun b _ => by positivity)
        _ = (2 * R ^ (-s)) * (1 - r1)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr1_nn hr1_lt]
        _ = (2 / (1 - r1)) * R ^ (-s) := by ring
    -- Tail bound
    have htail : (∑' k : ℕ, gInner s R (k + (b0 + 1))) ≤ 4 * R ^ (-s) := by
      have hdom : Summable (fun k : ℕ => (2 / (2 : ℝ) ^ (b0 + 1)) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hle_t : (∑' k : ℕ, gInner s R (k + (b0 + 1))) ≤
          ∑' k : ℕ, (2 / (2 : ℝ) ^ (b0 + 1)) * (1 / 2 : ℝ) ^ k := by
        apply Summable.tsum_le_tsum _ (hsum.comp_injective (add_left_injective (b0 + 1))) hdom
        intro k
        calc gInner s R (k + (b0 + 1))
            ≤ 2 / (2 : ℝ) ^ (k + (b0 + 1)) := gInner_le_two_div _
          _ = (2 / (2 : ℝ) ^ (b0 + 1)) * (1 / 2 : ℝ) ^ k := by
              rw [pow_add, one_div, inv_pow]; ring
      refine hle_t.trans ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      have h4 : (2 / (2 : ℝ) ^ (b0 + 1)) * (1 - 1 / 2)⁻¹ = 4 / (2 : ℝ) ^ (b0 + 1) := by ring
      rw [h4]
      have h1 : 4 / (2 : ℝ) ^ (b0 + 1) ≤ 4 / R :=
        div_le_div_of_nonneg_left (by norm_num) hR0 hR_lt.le
      have h2 : 4 / R = 4 * R ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      have h3 : R ^ (-1 : ℝ) ≤ R ^ (-s) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      linarith
    linarith

lemma part1_sz5 :
    ∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ, 0 < C ∧ ∀ B H : ℝ, 1 ≤ B → 1 ≤ H →
      let f : ℕ × ℕ → ℝ := fun p =>
        if H < (2 : ℝ) ^ p.1 then 2 / (2 : ℝ) ^ p.2 * min 1
          (((2 : ℝ) ^ p.2 * B / (2 * (2 : ℝ) ^ p.1)) ^ s) else 0
      let q := if B ≤ H then (B / H) ^ s else 1 + Real.log (B / H)
      Summable f ∧ q / C ≤ (∑' p, f p) ∧ (∑' p, f p) ≤ C * q := by
  intro s hs0 hs1
  set r1 : ℝ := (2 : ℝ) ^ (s - 1)
  set r2 : ℝ := (2 : ℝ) ^ (-s)
  have hr1_lt : r1 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr2_nn : 0 ≤ r2 := Real.rpow_nonneg (by norm_num) _
  have hr2_lt : r2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set K1 : ℝ := 2 / (1 - r1) + 4
  have hK1_pos : 0 < K1 := by
    have : 0 < 1 - r1 := by linarith
    dsimp only [K1]; positivity
  set C : ℝ := max (8 + K1 / (1 - r2)) (3 * (4 : ℝ) ^ s / 2)
  have hC_pos : 0 < C := by
    have h1 : 0 < 3 * (4 : ℝ) ^ s / 2 := by positivity
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  refine ⟨C, hC_pos, fun B H hB hH => ?_⟩
  dsimp only
  have hB0 : 0 < B := by linarith
  have hH0 : 0 < H := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f : ℕ × ℕ → ℝ := fun p =>
    if H < (2 : ℝ) ^ p.1 then 2 / (2 : ℝ) ^ p.2 * min 1
      (((2 : ℝ) ^ p.2 * B / (2 * (2 : ℝ) ^ p.1)) ^ s) else 0
  have hf_eq_inner : ∀ a b : ℕ, f (a, b) =
      if H < (2 : ℝ) ^ a then gInner s (2 * (2 : ℝ) ^ a / B) b else 0 := by
    intro a b
    dsimp only [f, gInner]
    split_ifs with h
    · congr 3
      field_simp [hB0.ne']
    · rfl
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ f p := by
    intro ⟨a, b⟩
    rw [hf_eq_inner]
    split_ifs
    · exact gInner_nonneg (by positivity) b
    · exact le_refl 0
  have hrow_sum : ∀ a : ℕ, Summable (fun b : ℕ => f (a, b)) := by
    intro a
    have hEq : (fun b : ℕ => f (a, b)) =
        fun b => if H < (2 : ℝ) ^ a then gInner s (2 * (2 : ℝ) ^ a / B) b else 0 :=
      funext (hf_eq_inner a)
    rw [hEq]
    split_ifs
    · exact summable_gInner (by positivity)
    · exact summable_zero
  let F : ℕ → ℝ := fun a => ∑' b : ℕ, f (a, b)
  have hF_eq : ∀ a : ℕ, F a = if H < (2 : ℝ) ^ a then ∑' b : ℕ, gInner s (2 * (2 : ℝ) ^ a / B) b else 0 := by
    intro a
    dsimp only [F]
    have hEq : (fun b : ℕ => f (a, b)) =
        fun b => if H < (2 : ℝ) ^ a then gInner s (2 * (2 : ℝ) ^ a / B) b else 0 :=
      funext (hf_eq_inner a)
    rw [hEq]
    split_ifs <;> simp
  have hF_nn : ∀ a : ℕ, 0 ≤ F a := fun a => tsum_nonneg fun b => hf_nn (a, b)
  -- Thresholds a0 (for H < 2^a) and a1 (for 2^a1 ≤ B < 2^(a1+1))
  set a0 : ℕ := ⌊Real.log H / Real.log 2⌋₊ + 1
  set a1 : ℕ := ⌊Real.log B / Real.log 2⌋₊
  have ha0_gt : H < (2 : ℝ) ^ a0 := by
    have h1 : Real.log H / Real.log 2 < (a0 : ℝ) := by
      dsimp only [a0]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : Real.log H < Real.log ((2 : ℝ) ^ a0) := by
      rw [Real.log_pow]; rw [div_lt_iff₀ hlog2_pos] at h1; exact h1
    exact (Real.log_lt_log_iff hH0 (by positivity)).mp h2
  have ha0_le : (2 : ℝ) ^ a0 ≤ 2 * H := by
    have h1 : ((⌊Real.log H / Real.log 2⌋₊ : ℕ) : ℝ) ≤ Real.log H / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hH) hlog2_pos.le)
    have h2 : Real.log ((2 : ℝ) ^ ⌊Real.log H / Real.log 2⌋₊) ≤ Real.log H := by
      rw [Real.log_pow]; exact (le_div_iff₀ hlog2_pos).mp h1
    have h3 : (2 : ℝ) ^ ⌊Real.log H / Real.log 2⌋₊ ≤ H :=
      (Real.log_le_log_iff (by positivity) hH0).mp h2
    dsimp only [a0]; rw [pow_succ]; linarith
  have ha0_iff : ∀ a : ℕ, H < (2 : ℝ) ^ a ↔ a0 ≤ a := by
    intro a
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have hle : a ≤ ⌊Real.log H / Real.log 2⌋₊ := by dsimp only [a0] at hlt; omega
      have h2a : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ ⌊Real.log H / Real.log 2⌋₊ :=
        pow_le_pow_right₀ (by norm_num) hle
      have h3 : (2 : ℝ) ^ ⌊Real.log H / Real.log 2⌋₊ ≤ H := by
        have h1 : ((⌊Real.log H / Real.log 2⌋₊ : ℕ) : ℝ) ≤ Real.log H / Real.log 2 :=
          Nat.floor_le (div_nonneg (Real.log_nonneg hH) hlog2_pos.le)
        have h2 : Real.log ((2 : ℝ) ^ ⌊Real.log H / Real.log 2⌋₊) ≤ Real.log H := by
          rw [Real.log_pow]; exact (le_div_iff₀ hlog2_pos).mp h1
        exact (Real.log_le_log_iff (by positivity) hH0).mp h2
      linarith
    · intro hge
      exact lt_of_lt_of_le ha0_gt (pow_le_pow_right₀ (by norm_num) hge)
  have ha1_le : (2 : ℝ) ^ a1 ≤ B := by
    have h1 : (a1 : ℝ) ≤ Real.log B / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hB) hlog2_pos.le)
    have h2 : Real.log ((2 : ℝ) ^ a1) ≤ Real.log B := by
      rw [Real.log_pow]; exact (le_div_iff₀ hlog2_pos).mp h1
    exact (Real.log_le_log_iff (by positivity) hB0).mp h2
  have ha1_gt : B < 2 * (2 : ℝ) ^ a1 := by
    have h1 : Real.log B / Real.log 2 < (a1 : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : Real.log B < Real.log ((2 : ℝ) ^ (a1 + 1)) := by
      rw [Real.log_pow]; push_cast; exact (div_lt_iff₀ hlog2_pos).mp h1
    have h3 : B < (2 : ℝ) ^ (a1 + 1) := (Real.log_lt_log_iff hB0 (by positivity)).mp h2
    rw [pow_succ] at h3; linarith
  -- Helper for tail sum starting at m ≥ max a0 a1
  have htail_eq_r2 : ∀ m k : ℕ, (2 * (2 : ℝ) ^ (m + k) / B) ^ (-s) =
      (B / (2 * (2 : ℝ) ^ m)) ^ s * r2 ^ k := by
    intro m k
    have hpos : 0 < 2 * (2 : ℝ) ^ (m + k) / B := by positivity
    rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div]
    rw [pow_add, show B / (2 * ((2 : ℝ) ^ m * (2 : ℝ) ^ k)) =
      (B / (2 * (2 : ℝ) ^ m)) * ((2 : ℝ) ^ k)⁻¹ by ring]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [r2]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2; ring
  have hF_summable : Summable F := by
    rw [← summable_nat_add_iff (max a0 a1)]
    have hdom : Summable (fun k : ℕ => (K1 * (B / (2 * (2 : ℝ) ^ max a0 a1)) ^ s) * r2 ^ k) :=
      (summable_geometric_of_lt_one hr2_nn hr2_lt).mul_left _
    refine Summable.of_nonneg_of_le (fun k => hF_nn _) (fun k => ?_) hdom
    have hHlt : H < (2 : ℝ) ^ (k + max a0 a1) := (ha0_iff _).mpr ((le_max_left a0 a1).trans (Nat.le_add_left _ k))
    rw [hF_eq]
    simp only [hHlt, ↓reduceIte]
    have hRge1 : 1 ≤ 2 * (2 : ℝ) ^ (k + max a0 a1) / B := by
      rw [one_le_div hB0]
      have h1 : (2 : ℝ) ^ a1 ≤ (2 : ℝ) ^ (k + max a0 a1) :=
        pow_le_pow_right₀ (by norm_num) ((le_max_right a0 a1).trans (Nat.le_add_left _ k))
      linarith
    have hbd := (tsum_gInner_bounds_of_one_le hs0 hs1 hRge1).2
    rw [add_comm k (max a0 a1), htail_eq_r2 (max a0 a1) k] at hbd
    rw [add_comm k (max a0 a1)]
    exact hbd.trans_eq (by dsimp only [K1, r1]; ring)
  have hf_summable : Summable f :=
    (summable_prod_of_nonneg hf_nn).mpr ⟨hrow_sum, hF_summable⟩
  have htsum_eq : (∑' p, f p) = ∑' a, F a := hf_summable.tsum_prod' hrow_sum
  refine ⟨hf_summable, ?_, ?_⟩
  -- Now split on B ≤ H vs H < B
  · rw [htsum_eq]
    by_cases hBH : B ≤ H
    · simp only [hBH, ↓reduceIte]
      have hRge1 : 1 ≤ 2 * (2 : ℝ) ^ a0 / B := by
        rw [one_le_div hB0]; linarith
      have hFa0 : 2 * (2 * (2 : ℝ) ^ a0 / B) ^ (-s) ≤ F a0 := by
        rw [hF_eq]; simp only [ha0_gt, ↓reduceIte]
        exact (tsum_gInner_bounds_of_one_le hs0 hs1 hRge1).1
      have hle_tsum : F a0 ≤ ∑' a, F a := hF_summable.le_tsum a0 (fun a _ => hF_nn a)
      have hpow_le : (B / (4 * H)) ^ s ≤ (2 * (2 : ℝ) ^ a0 / B) ^ (-s) := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        apply Real.rpow_le_rpow (by positivity) _ hs0.le
        exact div_le_div_of_nonneg_left hB0.le (by positivity) (by linarith)
      have h4s : (B / (4 * H)) ^ s = (B / H) ^ s / (4 : ℝ) ^ s := by
        rw [show B / (4 * H) = (B / H) / 4 by ring, Real.div_rpow (by positivity) (by norm_num)]
      have hC_ge : (4 : ℝ) ^ s / 2 ≤ C := by
        have h1 : (4 : ℝ) ^ s / 2 ≤ 3 * (4 : ℝ) ^ s / 2 := by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) s]
        exact h1.trans (le_max_right _ _)
      have hstep : (B / H) ^ s / C ≤ (B / H) ^ s / ((4 : ℝ) ^ s / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hC_ge
      have hEq : (B / H) ^ s / ((4 : ℝ) ^ s / 2) = 2 * ((B / H) ^ s / (4 : ℝ) ^ s) := by ring
      linarith
    · simp only [hBH, ↓reduceIte]
      push Not at hBH
      set m : ℕ := max a0 a1
      rw [← hF_summable.sum_add_tsum_nat_add m]
      -- Each a ∈ [a0, m) contributes 4
      have hhead : 4 * ((m - a0 : ℕ) : ℝ) ≤ ∑ a ∈ Finset.range m, F a := by
        have hsub : Finset.Ico a0 m ⊆ Finset.range m := by
          intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
        have h1 : ∑ a ∈ Finset.Ico a0 m, F a ≤ ∑ a ∈ Finset.range m, F a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hF_nn _
        have h2 : ∑ a ∈ Finset.Ico a0 m, F a = ∑ _a ∈ Finset.Ico a0 m, (4 : ℝ) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          simp only [Finset.mem_Ico] at ha
          rw [hF_eq]; simp only [(ha0_iff a).mpr ha.1, ↓reduceIte]
          have ha_lt_a1 : a < a1 := by dsimp only [m] at ha; omega
          have hRle1 : 2 * (2 : ℝ) ^ a / B ≤ 1 := by
            rw [div_le_one hB0]
            have hpow : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ a1 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            rw [pow_succ] at hpow; linarith
          exact tsum_gInner_of_le_one hs0 (by positivity) hRle1
        rw [h2, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm] at h1
        exact h1
      -- Tail ≥ F m ≥ 2 / 4^s
      have htail : 2 / (4 : ℝ) ^ s ≤ ∑' k, F (k + m) := by
        have hFm_le : F m ≤ ∑' k, F (k + m) := by
          have := (hF_summable.comp_injective (add_left_injective m)).le_tsum 0 (fun k _ => hF_nn _)
          simpa using this
        have hRge1 : 1 ≤ 2 * (2 : ℝ) ^ m / B := by
          rw [one_le_div hB0]
          have : (2 : ℝ) ^ a1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
          linarith
        have hFm_ge : 2 * (2 * (2 : ℝ) ^ m / B) ^ (-s) ≤ F m := by
          rw [hF_eq]; simp only [(ha0_iff m).mpr (le_max_left _ _), ↓reduceIte]
          exact (tsum_gInner_bounds_of_one_le hs0 hs1 hRge1).1
        have h2m_le : 2 * (2 : ℝ) ^ m ≤ 4 * B := by
          rcases le_total a0 a1 with h | h
          · have hm : m = a1 := max_eq_right h
            rw [hm]; linarith
          · have hm : m = a0 := max_eq_left h
            rw [hm]; linarith
        have hRle4 : 2 * (2 : ℝ) ^ m / B ≤ 4 := by
          rw [div_le_iff₀ hB0]; linarith
        have hpow : (4 : ℝ) ^ (-s) ≤ (2 * (2 : ℝ) ^ m / B) ^ (-s) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hRle4 hs0.le)
        have h4s : 2 * (4 : ℝ) ^ (-s) = 2 / (4 : ℝ) ^ s := by
          rw [Real.rpow_neg (by norm_num), div_eq_mul_inv]
        linarith
      -- Relate 1 + log(B/H) ≤ (m - a0) + 3
      have hlog_le : 1 + Real.log (B / H) ≤ ((m - a0 : ℕ) : ℝ) + 3 := by
        have hBH_lt : B / H < (2 : ℝ) ^ (m - a0 + 2) := by
          rw [div_lt_iff₀ hH0]
          have h1 : (2 : ℝ) ^ a1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
          have h2 : (2 : ℝ) ^ (m - a0 + 2) * (2 : ℝ) ^ a0 = 4 * (2 : ℝ) ^ m := by
            rw [← pow_add]
            have hidx : m - a0 + 2 + a0 = m + 2 := by dsimp only [m]; omega
            rw [hidx, pow_add]; ring
          have h3 : (2 : ℝ) ^ a0 ≤ 2 * H := ha0_le
          have h4 : 4 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m - a0 + 2) * (2 * H) := by
            rw [← h2]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
          linarith
        have hlog1 : Real.log (B / H) < Real.log ((2 : ℝ) ^ (m - a0 + 2)) :=
          Real.log_lt_log (by positivity) hBH_lt
        rw [Real.log_pow] at hlog1
        push_cast at hlog1
        have hnn : (0 : ℝ) ≤ ((m - a0 : ℕ) : ℝ) + 2 := by positivity
        nlinarith [log_two_le_one]
      have hC_ge : 3 * (4 : ℝ) ^ s / 2 ≤ C := le_max_right _ _
      have h4s_pos : (0 : ℝ) < (4 : ℝ) ^ s := by positivity
      have hstep : (1 + Real.log (B / H)) / C ≤ (1 + Real.log (B / H)) / (3 * (4 : ℝ) ^ s / 2) :=
        div_le_div_of_nonneg_left (by linarith [Real.log_nonneg ((one_le_div hH0).mpr hBH.le)])
          (by positivity) hC_ge
      have hstep2 : (1 + Real.log (B / H)) / (3 * (4 : ℝ) ^ s / 2) ≤
          (((m - a0 : ℕ) : ℝ) + 3) / (3 * (4 : ℝ) ^ s / 2) :=
        div_le_div_of_nonneg_right hlog_le (by positivity)
      have hstep3 : (((m - a0 : ℕ) : ℝ) + 3) / (3 * (4 : ℝ) ^ s / 2) ≤
          4 * ((m - a0 : ℕ) : ℝ) + 2 / (4 : ℝ) ^ s := by
        have h1 : (((m - a0 : ℕ) : ℝ) + 3) / (3 * (4 : ℝ) ^ s / 2) =
            ((m - a0 : ℕ) : ℝ) * (2 / (3 * (4 : ℝ) ^ s)) + 2 / (4 : ℝ) ^ s := by
          field_simp [h4s_pos.ne']
        rw [h1]
        have h4s_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs0.le
        have hcoef : 2 / (3 * (4 : ℝ) ^ s) ≤ 4 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (m - a0)]
      linarith
  -- Upper bound
  · rw [htsum_eq]
    by_cases hBH : B ≤ H
    · simp only [hBH, ↓reduceIte]
      rw [← hF_summable.sum_add_tsum_nat_add a0]
      have hhead0 : ∑ a ∈ Finset.range a0, F a = 0 := by
        apply Finset.sum_eq_zero; intro a ha
        simp only [Finset.mem_range] at ha
        have hnot : ¬ (H < (2 : ℝ) ^ a) := by rw [ha0_iff]; omega
        rw [hF_eq]; simp only [hnot, ↓reduceIte]
      rw [hhead0, zero_add]
      have hdom : Summable (fun k : ℕ => (K1 * (B / (2 * (2 : ℝ) ^ a0)) ^ s) * r2 ^ k) :=
        (summable_geometric_of_lt_one hr2_nn hr2_lt).mul_left _
      have hle : (∑' k : ℕ, F (k + a0)) ≤ ∑' k : ℕ, (K1 * (B / (2 * (2 : ℝ) ^ a0)) ^ s) * r2 ^ k := by
        apply Summable.tsum_le_tsum _ (hF_summable.comp_injective (add_left_injective a0)) hdom
        intro k
        dsimp only [Function.comp_apply]
        rw [hF_eq]; simp only [(ha0_iff _).mpr (Nat.le_add_left a0 k), ↓reduceIte]
        have hRge1 : 1 ≤ 2 * (2 : ℝ) ^ (k + a0) / B := by
          rw [one_le_div hB0]
          have : (2 : ℝ) ^ a0 ≤ (2 : ℝ) ^ (k + a0) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left a0 k)
          linarith
        have hbd := (tsum_gInner_bounds_of_one_le hs0 hs1 hRge1).2
        rw [add_comm k a0, htail_eq_r2 a0 k] at hbd
        rw [add_comm k a0]
        exact hbd.trans_eq (by dsimp only [K1, r1]; ring)
      refine hle.trans ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr2_nn hr2_lt]
      have hpow : (B / (2 * (2 : ℝ) ^ a0)) ^ s ≤ (B / H) ^ s := by
        apply Real.rpow_le_rpow (by positivity) _ hs0.le
        exact div_le_div_of_nonneg_left hB0.le hH0 (by linarith)
      have hC_ge : K1 / (1 - r2) ≤ C := by
        have : K1 / (1 - r2) ≤ 8 + K1 / (1 - r2) := by linarith
        exact this.trans (le_max_left _ _)
      have hEq : K1 * (B / (2 * (2 : ℝ) ^ a0)) ^ s * (1 - r2)⁻¹ =
          (K1 / (1 - r2)) * (B / (2 * (2 : ℝ) ^ a0)) ^ s := by ring
      rw [hEq]
      calc (K1 / (1 - r2)) * (B / (2 * (2 : ℝ) ^ a0)) ^ s
          ≤ (K1 / (1 - r2)) * (B / H) ^ s := mul_le_mul_of_nonneg_left hpow (div_nonneg hK1_pos.le (by linarith))
        _ ≤ C * (B / H) ^ s := mul_le_mul_of_nonneg_right hC_ge (by positivity)
    · simp only [hBH, ↓reduceIte]
      push Not at hBH
      set m : ℕ := max a0 a1
      rw [← hF_summable.sum_add_tsum_nat_add m]
      have hhead : ∑ a ∈ Finset.range m, F a ≤ 8 * Real.log (B / H) := by
        have hsplit : ∑ a ∈ Finset.range m, F a = ∑ a ∈ Finset.Ico a0 m, F a := by
          symm
          apply Finset.sum_subset (fun a ha => Finset.mem_range.mpr (Finset.mem_Ico.mp ha).2)
          intro a ha hnot
          simp only [Finset.mem_range, Finset.mem_Ico, not_and, not_lt] at ha hnot
          have hlt : a < a0 := by by_contra hge; exact absurd ha (not_lt.mpr (hnot (not_lt.mp hge)))
          have hnotH : ¬ (H < (2 : ℝ) ^ a) := by rw [ha0_iff]; omega
          rw [hF_eq]; simp only [hnotH, ↓reduceIte]
        rw [hsplit]
        have hle4 : ∑ a ∈ Finset.Ico a0 m, F a ≤ 4 * ((m - a0 : ℕ) : ℝ) := by
          calc ∑ a ∈ Finset.Ico a0 m, F a
              ≤ ∑ _a ∈ Finset.Ico a0 m, (4 : ℝ) := by
                apply Finset.sum_le_sum; intro a ha
                simp only [Finset.mem_Ico] at ha
                rw [hF_eq]; simp only [(ha0_iff a).mpr ha.1, ↓reduceIte]
                have ha_lt : a < a1 := by dsimp only [m] at ha; omega
                have hRle1 : 2 * (2 : ℝ) ^ a / B ≤ 1 := by
                  rw [div_le_one hB0]
                  have hpow : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ a1 := pow_le_pow_right₀ (by norm_num) (by omega)
                  rw [pow_succ] at hpow; linarith
                rw [tsum_gInner_of_le_one hs0 (by positivity) hRle1]
            _ = 4 * ((m - a0 : ℕ) : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
        have hm_le : ((m - a0 : ℕ) : ℝ) ≤ 2 * Real.log (B / H) := by
          by_cases hle : a1 ≤ a0
          · have : m - a0 = 0 := by dsimp only [m]; omega
            rw [this, Nat.cast_zero]
            have := Real.log_nonneg ((one_le_div hH0).mpr hBH.le)
            linarith
          · push Not at hle
            have hm_eq : m = a1 := max_eq_right hle.le
            have hpow : (2 : ℝ) ^ (m - a0) ≤ B / H := by
              rw [le_div_iff₀ hH0]
              have h1 : (2 : ℝ) ^ (m - a0) * (2 : ℝ) ^ a0 = (2 : ℝ) ^ a1 := by
                rw [← pow_add, hm_eq]; congr 1; omega
              have h2 : (2 : ℝ) ^ (m - a0) * H ≤ (2 : ℝ) ^ (m - a0) * (2 : ℝ) ^ a0 :=
                mul_le_mul_of_nonneg_left ha0_gt.le (by positivity)
              linarith
            have hlog1 : Real.log ((2 : ℝ) ^ (m - a0)) ≤ Real.log (B / H) :=
              Real.log_le_log (by positivity) hpow
            rw [Real.log_pow] at hlog1
            nlinarith [half_le_log_two, Nat.cast_nonneg (α := ℝ) (m - a0)]
        linarith
      have htail : (∑' k : ℕ, F (k + m)) ≤ K1 / (1 - r2) := by
        have hdom : Summable (fun k : ℕ => (K1 * (B / (2 * (2 : ℝ) ^ m)) ^ s) * r2 ^ k) :=
          (summable_geometric_of_lt_one hr2_nn hr2_lt).mul_left _
        have hle : (∑' k : ℕ, F (k + m)) ≤ ∑' k : ℕ, (K1 * (B / (2 * (2 : ℝ) ^ m)) ^ s) * r2 ^ k := by
          apply Summable.tsum_le_tsum _ (hF_summable.comp_injective (add_left_injective m)) hdom
          intro k
          dsimp only [Function.comp_apply]
          rw [hF_eq]; simp only [(ha0_iff _).mpr ((le_max_left a0 a1).trans (Nat.le_add_left m k)), ↓reduceIte]
          have hRge1 : 1 ≤ 2 * (2 : ℝ) ^ (k + m) / B := by
            rw [one_le_div hB0]
            have : (2 : ℝ) ^ a1 ≤ (2 : ℝ) ^ (k + m) :=
              pow_le_pow_right₀ (by norm_num) ((le_max_right a0 a1).trans (Nat.le_add_left m k))
            linarith
          have hbd := (tsum_gInner_bounds_of_one_le hs0 hs1 hRge1).2
          rw [add_comm k m, htail_eq_r2 m k] at hbd
          rw [add_comm k m]
          exact hbd.trans_eq (by dsimp only [K1, r1]; ring)
        refine hle.trans ?_
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr2_nn hr2_lt]
        have hB_le : B / (2 * (2 : ℝ) ^ m) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (2 : ℝ) ^ a1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
          linarith
        have hpow1 : (B / (2 * (2 : ℝ) ^ m)) ^ s ≤ 1 := Real.rpow_le_one (by positivity) hB_le hs0.le
        have hEq : K1 * (B / (2 * (2 : ℝ) ^ m)) ^ s * (1 - r2)⁻¹ =
            (K1 / (1 - r2)) * (B / (2 * (2 : ℝ) ^ m)) ^ s := by ring
        rw [hEq]
        exact mul_le_of_le_one_right (div_nonneg hK1_pos.le (by linarith)) hpow1
      have hlog_nn : 0 ≤ Real.log (B / H) := Real.log_nonneg ((one_le_div hH0).mpr hBH.le)
      have hC_ge : 8 + K1 / (1 - r2) ≤ C := le_max_left _ _
      have hK_nn : 0 ≤ K1 / (1 - r2) := div_nonneg hK1_pos.le (by linarith)
      nlinarith

/-! ### Part 2: Definitions matching the target theorem -/

noncomputable def loF (Y : ℝ) (m : ℕ) : ℝ :=
  2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))

noncomputable def hiF (Y : ℝ) (m : ℕ) : ℝ :=
  512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))

noncomputable def idxF (Y : ℝ) : Finset ℕ :=
  Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊

noncomputable def ψF (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

noncomputable def JF (X H : ℝ) : ℝ :=
  ∫ x in Set.Icc X (2 * X), (ψF (x + H) - ψF x - H) ^ 2

noncomputable def VF (X H : ℝ) : ℝ :=
  let l := Real.log (2 * X)
  let T := X / H
  H * X * (l + l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) +
    ∑ m ∈ idxF (2 * X), (l / (m : ℝ)) ^ 2 * min 1
      (min (Real.sqrt (T / (loF X m / 4))) (2 * hiF (2 * X) m / T)))

noncomputable def zF (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - 1

noncomputable def RF (k : ℕ) : ℝ := ∑ n ∈ Finset.Ico 1 k, zF n * zF (k - n)

noncomputable def LF (N h : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (2 * h), (min t (2 * h - t) : ℝ) / (2 * (h : ℝ)) * RF (N + 1 - t)

noncomputable def Dint (k h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (k + 1) (k + h), zF n

noncomputable def Dplus (M h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (max 1 (M + 1 - h)) M, zF n

/-! ### Exact discrete convolution identity & trivial Chebyshev bound for `LF` -/

lemma abs_RF_le (k : ℕ) (hk : 1 ≤ k) :
    |RF k| ≤ 7 * (k : ℝ) * (Real.log (2 * (k : ℝ)) + 1) := by
  unfold RF
  have hlog_nn : 0 ≤ Real.log (2 * (k : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact Real.log_nonneg (by linarith)
  have hmax : ∀ m ∈ Finset.Icc 1 k, |zF m| ≤ Real.log (2 * (k : ℝ)) + 1 := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    unfold zF
    have hnn : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
    have hle : ArithmeticFunction.vonMangoldt m ≤ Real.log (2 * (k : ℝ)) := by
      have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
      have hm_le : (m : ℝ) ≤ 2 * (k : ℝ) := by
        have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm.2
        linarith
      exact h1.trans (Real.log_le_log hm_pos hm_le)
    rw [abs_le]; constructor <;> linarith
  calc |∑ n ∈ Finset.Ico 1 k, zF n * zF (k - n)|
      ≤ ∑ n ∈ Finset.Ico 1 k, |zF n * zF (k - n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Ico 1 k, (ArithmeticFunction.vonMangoldt n + 1) * (Real.log (2 * (k : ℝ)) + 1) := by
        apply Finset.sum_le_sum; intro n hn
        simp only [Finset.mem_Ico] at hn
        rw [abs_mul]
        have h1 : |zF n| ≤ ArithmeticFunction.vonMangoldt n + 1 := by
          unfold zF; rw [abs_le]; constructor <;> linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
        have h2 : |zF (k - n)| ≤ Real.log (2 * (k : ℝ)) + 1 :=
          hmax (k - n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)])
    _ = (∑ n ∈ Finset.Ico 1 k, (ArithmeticFunction.vonMangoldt n + 1)) * (Real.log (2 * (k : ℝ)) + 1) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (7 * (k : ℝ)) * (Real.log (2 * (k : ℝ)) + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        have hsub : Finset.Ico 1 k ⊆ Finset.Icc 1 k := fun n hn => by
          simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢; omega
        have h1 : ∑ n ∈ Finset.Ico 1 k, (ArithmeticFunction.vonMangoldt n + 1) ≤
            ∑ n ∈ Finset.Icc 1 k, (ArithmeticFunction.vonMangoldt n + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
            by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
        have h2 : ∑ n ∈ Finset.Icc 1 k, (ArithmeticFunction.vonMangoldt n + 1) =
            (∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n) + (k : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          congr 1
        linarith [sum_vonMangoldt_le k]

lemma zProd_le_three_sum_inv_divisors (k : ℕ) (hk : 1 ≤ k) :
    ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) ≤
      3 * ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) := by
  let s := k.primeFactors.filter (fun p => 2 < p)
  let zFac : ℕ → ℝ := fun p => ((p : ℝ) - 1) * (p : ℝ) / (((p : ℝ) - 2) * ((p : ℝ) + 1))
  have hzFac_ge1 : ∀ p : ℕ, 3 ≤ p → 1 ≤ zFac p := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    dsimp only [zFac]
    rw [one_le_div (mul_pos (by linarith) (by linarith))]
    nlinarith
  have hzTel : ∀ n : ℕ, ∏ p ∈ Finset.Icc 3 (n + 2), zFac p = 3 * ((n : ℝ) + 1) / ((n : ℝ) + 3) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        have hIcc : Finset.Icc 3 (n + 1 + 2) = insert (n + 3) (Finset.Icc 3 (n + 2)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), ih]
        dsimp only [zFac]
        push_cast
        have h1 : (n : ℝ) + 3 - 2 = (n : ℝ) + 1 := by ring
        have h2 : (n : ℝ) + 3 - 1 = (n : ℝ) + 2 := by ring
        have h3 : (n : ℝ) + 3 + 1 = (n : ℝ) + 4 := by ring
        have h4 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
        have h5 : (n : ℝ) + 1 + 3 = (n : ℝ) + 4 := by ring
        rw [h1, h2, h3, h4, h5]
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 3 ≠ 0 by positivity,
          show (n : ℝ) + 4 ≠ 0 by positivity]
  have hfac_eq : ∀ p ∈ s, 1 + 1 / ((p : ℝ) - 2) = (1 + 1 / (p : ℝ)) * zFac p := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    dsimp only [zFac]
    field_simp [show (p : ℝ) - 2 ≠ 0 by linarith, show (p : ℝ) ≠ 0 by linarith,
      show (p : ℝ) + 1 ≠ 0 by linarith]
    ring
  rw [Finset.prod_congr rfl hfac_eq, Finset.prod_mul_distrib]
  have hzFac_prod_le : ∏ p ∈ s, zFac p ≤ 3 := by
    have hsub : s ⊆ Finset.Icc 3 (k + 2) := by
      intro p hp
      have h1 := (Finset.mem_filter.mp hp).1
      have h2 := (Finset.mem_filter.mp hp).2
      have hle : p ≤ k := Nat.le_of_dvd hk (Nat.mem_primeFactors.mp h1).2.1
      exact Finset.mem_Icc.mpr ⟨h2, by omega⟩
    have hle1 : ∏ p ∈ s, zFac p ≤ ∏ p ∈ Finset.Icc 3 (k + 2), zFac p := by
      rw [← Finset.prod_sdiff hsub]
      refine le_mul_of_one_le_left
        (Finset.prod_nonneg fun p hp => le_trans zero_le_one (hzFac_ge1 p (Finset.mem_filter.mp hp).2))
        (Finset.prod_induction zFac (fun x => 1 ≤ x) (fun a b ha hb => by nlinarith) le_rfl
          (fun p hp => hzFac_ge1 p (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp).1).1))
    rw [hzTel k] at hle1
    refine hle1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1p_le : ∏ p ∈ s, (1 + 1 / (p : ℝ)) ≤ ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) := by
    rw [Finset.prod_one_add]
    have hEq : ∑ t ∈ s.powerset, ∏ p ∈ t, (1 : ℝ) / (p : ℝ) =
        ∑ t ∈ s.powerset, (1 : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl; intro t _
      rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl; intro p _; rw [one_div]
    rw [hEq]
    have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (s.powerset : Set (Finset ℕ)) := by
      intro t1 ht1 t2 ht2 heq
      dsimp only at heq
      have hp1 : ∀ p ∈ t1, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp ht1 hp)).1
      have hp2 : ∀ p ∈ t2, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp ht2 hp)).1
      have hpf1 : (∏ p ∈ t1, p).primeFactors = t1 := Nat.primeFactors_prod hp1
      have hpf2 : (∏ p ∈ t2, p).primeFactors = t2 := Nat.primeFactors_prod hp2
      rw [← hpf1, ← hpf2, heq]
    have hmaps : (s.powerset).image (fun t => ∏ p ∈ t, p) ⊆ k.divisors := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨t, ht, rfl⟩
      refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
      have htsub : t ⊆ k.primeFactors := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).1
      exact (Finset.prod_dvd_prod_of_subset t k.primeFactors id htsub).trans (Nat.prod_primeFactors_dvd k)
    rw [← Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (fun t1 ht1 t2 ht2 h => hinj ht1 ht2 h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
  have h1p_nn : 0 ≤ ∏ p ∈ s, (1 + 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hz_nn : 0 ≤ ∏ p ∈ s, zFac p :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (hzFac_ge1 p (Finset.mem_filter.mp hp).2)
  have hsum_nn : 0 ≤ ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  nlinarith

lemma log_le_six_rpow_sixth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 6 * x ^ (1 / 6 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ (1 / 6 : ℝ)) ≤ x ^ (1 / 6 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
  rw [Real.log_rpow hx0] at h1
  linarith

lemma sum_inv_divisors_ge_one (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) := by
  have h1 : (1 : ℕ) ∈ k.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (fun _ _ => by positivity) h1
  simpa using hle

lemma abs_RF_sieve_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      |RF k| ≤ C * (k : ℝ) * ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) := by
  obtain ⟨Cs, hCs_pos, hselb⟩ := LixiangAnalyticNumberTheory.SieveMethods.selberg_goldbach_upper_bound
  refine ⟨6 * Cs + 2000, by linarith, fun k hk => ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiv_ge1 : 1 ≤ ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) := sum_inv_divisors_ge_one k hk
  -- First expand |RF k| ≤ ∑ Λ(n) Λ(k-n) + 13 k
  have hexpand : |RF k| ≤
      (∑ n ∈ Finset.Ico 1 k, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n)) +
      13 * (k : ℝ) := by
    unfold RF zF
    calc |∑ n ∈ Finset.Ico 1 k, (ArithmeticFunction.vonMangoldt n - 1) * (ArithmeticFunction.vonMangoldt (k - n) - 1)|
        ≤ ∑ n ∈ Finset.Ico 1 k, |(ArithmeticFunction.vonMangoldt n - 1) * (ArithmeticFunction.vonMangoldt (k - n) - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico 1 k, (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) +
            ArithmeticFunction.vonMangoldt n + ArithmeticFunction.vonMangoldt (k - n) + 1) := by
          apply Finset.sum_le_sum; intro n _
          have h1 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
          have h2 : 0 ≤ ArithmeticFunction.vonMangoldt (k - n) := ArithmeticFunction.vonMangoldt_nonneg
          rw [abs_mul]
          have ha : |ArithmeticFunction.vonMangoldt n - 1| ≤ ArithmeticFunction.vonMangoldt n + 1 := by
            rw [abs_le]; constructor <;> linarith
          have hb : |ArithmeticFunction.vonMangoldt (k - n) - 1| ≤ ArithmeticFunction.vonMangoldt (k - n) + 1 := by
            rw [abs_le]; constructor <;> linarith
          have hmul := mul_le_mul ha hb (abs_nonneg _) (by linarith)
          linarith
      _ = (∑ n ∈ Finset.Ico 1 k, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n)) +
          (∑ n ∈ Finset.Ico 1 k, ArithmeticFunction.vonMangoldt n) +
          (∑ n ∈ Finset.Ico 1 k, ArithmeticFunction.vonMangoldt (k - n)) +
          (∑ _n ∈ Finset.Ico 1 k, (1 : ℝ)) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ (∑ n ∈ Finset.Ico 1 k, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n)) +
          13 * (k : ℝ) := by
          have hsub : Finset.Ico 1 k ⊆ Finset.Icc 1 k := fun n hn => by
            simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢; omega
          have hs1 : ∑ n ∈ Finset.Ico 1 k, ArithmeticFunction.vonMangoldt n ≤ 6 * (k : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans
              (sum_vonMangoldt_le k)
          have hs2 : ∑ n ∈ Finset.Ico 1 k, ArithmeticFunction.vonMangoldt (k - n) =
              ∑ n ∈ Finset.Ico 1 k, ArithmeticFunction.vonMangoldt n := by
            apply Finset.sum_bij (fun n _ => k - n)
            · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
            · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
            · intro m hm; simp only [Finset.mem_Ico] at hm
              exact ⟨k - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
          have hs3 : ∑ _n ∈ Finset.Ico 1 k, (1 : ℝ) ≤ (k : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
            exact_mod_cast Nat.sub_le k 1
          linarith
  -- Split ∑ Λ(n) Λ(k-n) into prime-prime pairs and non-prime-power pairs
  have hsplit : ∑ n ∈ Finset.Ico 1 k, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) ≤
      (∑ n ∈ (Finset.Ico 1 k).filter (fun n => n.Prime ∧ (k - n).Prime),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n)) +
      2 * (∑ n ∈ (Finset.Ico 1 k).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n * Real.log (k : ℝ)) := by
    have h1 : ∀ n ∈ Finset.Ico 1 k,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) ≤
        (if n.Prime ∧ (k - n).Prime then
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) else 0) +
        (if ¬ n.Prime then ArithmeticFunction.vonMangoldt n * Real.log (k : ℝ) else 0) +
        (if ¬ (k - n).Prime then ArithmeticFunction.vonMangoldt (k - n) * Real.log (k : ℝ) else 0) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      have hLn : ArithmeticFunction.vonMangoldt n ≤ Real.log (k : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2.le))
      have hLm : ArithmeticFunction.vonMangoldt (k - n) ≤ Real.log (k : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (show 0 < k - n by omega)) (by exact_mod_cast Nat.sub_le k n))
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
      have hnn1 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hnn2 : 0 ≤ ArithmeticFunction.vonMangoldt (k - n) := ArithmeticFunction.vonMangoldt_nonneg
      by_cases hp : n.Prime
      · by_cases hq : (k - n).Prime
        · simp [hp, hq]
        · simp only [hp, hq, and_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, zero_add]
          nlinarith
      · simp only [hp, false_and, ↓reduceIte, not_false_eq_true, zero_add]
        have hA : ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) ≤
            ArithmeticFunction.vonMangoldt n * Real.log (k : ℝ) := mul_le_mul_of_nonneg_left hLm hnn1
        split_ifs <;> nlinarith
    have hsum := Finset.sum_le_sum h1
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
    have hsym : ∑ n ∈ (Finset.Ico 1 k).filter (fun n => ¬ (k - n).Prime),
        ArithmeticFunction.vonMangoldt (k - n) * Real.log (k : ℝ) =
        ∑ n ∈ (Finset.Ico 1 k).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n * Real.log (k : ℝ) := by
      apply Finset.sum_bij (fun n _ => k - n)
      · intro n hn; simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢; exact ⟨⟨by omega, by omega⟩, hn.2⟩
      · intro a ha b hb h; simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb; omega
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ico] at hm
        refine ⟨k - m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [Nat.sub_sub_self hm.1.2.le]; exact hm.2
      · intro _ _; rfl
    linarith
  -- Bound non-prime term: ∑_{n < k, ¬ n.Prime} Λ(n) * log k ≤ 900 * k
  have hnonprime : ∑ n ∈ (Finset.Ico 1 k).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n * Real.log (k : ℝ) ≤ 900 * (k : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
    have hpsi_sub : ∑ n ∈ (Finset.Ico 1 k).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n ≤ Chebyshev.psi (k : ℝ) - Chebyshev.theta (k : ℝ) := by
      have hpsi : Chebyshev.psi (k : ℝ) = ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n := by
        unfold Chebyshev.psi; rw [Nat.floor_natCast]; congr 1
      have htheta : Chebyshev.theta (k : ℝ) =
          ∑ n ∈ (Finset.Icc 1 k).filter Nat.Prime, ArithmeticFunction.vonMangoldt n := by
        unfold Chebyshev.theta
        rw [Nat.floor_natCast]
        have hI : Finset.Ioc 0 k = Finset.Icc 1 k := by ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [hI]
        refine Finset.sum_congr rfl fun p hp => ?_
        exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
      rw [hpsi, htheta, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) Nat.Prime, add_sub_cancel_left]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢; exact ⟨⟨hn.1.1, hn.1.2.le⟩, hn.2⟩
      · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
    have habs : Chebyshev.psi (k : ℝ) - Chebyshev.theta (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) :=
      (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by exact_mod_cast hk))
    rw [← Finset.sum_mul]
    have hmul : (∑ n ∈ (Finset.Ico 1 k).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n) *
        Real.log (k : ℝ) ≤ (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_right (hpsi_sub.trans habs) hlog_nn
    refine hmul.trans ?_
    have hlog6 : Real.log (k : ℝ) ≤ 6 * (k : ℝ) ^ (1 / 6 : ℝ) :=
      log_le_six_rpow_sixth (by exact_mod_cast hk)
    have hsq_rpow : ((k : ℝ) ^ (1 / 6 : ℝ)) ^ 2 ≤ Real.sqrt (k : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((k : ℝ) ^ (1 / 6 : ℝ)) 2,
        ← Real.rpow_mul hkpos.le]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
      norm_num
    have hlog_sq : (Real.log (k : ℝ)) ^ 2 ≤ 36 * Real.sqrt (k : ℝ) := by
      calc (Real.log (k : ℝ)) ^ 2 ≤ (6 * (k : ℝ) ^ (1 / 6 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlog_nn hlog6 2
        _ = 36 * ((k : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by ring
        _ ≤ 36 * Real.sqrt (k : ℝ) := by linarith
    have hsqk : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkpos.le
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  -- Bound prime-prime term using selberg_goldbach_upper_bound
  have hprime : ∑ n ∈ (Finset.Ico 1 k).filter (fun n => n.Prime ∧ (k - n).Prime),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) ≤
      (6 * Cs + 100) * (k : ℝ) * ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
    have hcard_le : ∑ n ∈ (Finset.Ico 1 k).filter (fun n => n.Prime ∧ (k - n).Prime),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) ≤
        (LixiangAnalyticNumberTheory.SieveMethods.goldbachRepCount k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
      calc ∑ n ∈ (Finset.Ico 1 k).filter (fun n => n.Prime ∧ (k - n).Prime),
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n)
          ≤ ∑ _n ∈ (Finset.Ico 1 k).filter (fun n => n.Prime ∧ (k - n).Prime), (Real.log (k : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum; intro n hn
            simp only [Finset.mem_filter, Finset.mem_Ico] at hn
            have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (k : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn.1.1) (by exact_mod_cast hn.1.2.le))
            have h2 : ArithmeticFunction.vonMangoldt (k - n) ≤ Real.log (k : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast (show 0 < k - n by omega)) (by exact_mod_cast Nat.sub_le k n))
            rw [sq]
            exact mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg hlog_nn
        _ = (((Finset.Ico 1 k).filter (fun n => n.Prime ∧ (k - n).Prime)).card : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (LixiangAnalyticNumberTheory.SieveMethods.goldbachRepCount k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            unfold LixiangAnalyticNumberTheory.SieveMethods.goldbachRepCount
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ fun n hn => by
              simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢; omega)
    refine hcard_le.trans ?_
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
    · rw [← two_mul] at *
      by_cases hm : m < 2
      · have hm1 : m = 1 := by omega
        subst hm1
        have h0 : LixiangAnalyticNumberTheory.SieveMethods.goldbachRepCount 2 = 0 := by decide
        rw [mul_one, h0, Nat.cast_zero, zero_mul]
        have : 0 ≤ (6 * Cs + 100) * ((2 : ℕ) : ℝ) * ∑ d ∈ (2 : ℕ).divisors, (1 : ℝ) / (d : ℝ) :=
          by positivity
        linarith
      · push Not at hm
        have hgb := hselb m hm
        have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
        have hlog2m : Real.log ((2 * m : ℕ) : ℝ) ≤ 2 * Real.log (m : ℝ) := by
          push_cast; rw [Real.log_mul (by norm_num) (by positivity)]
          have : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hm)
          linarith
        have hpf_eq : m.primeFactors.filter (fun p => 2 < p) = (2 * m).primeFactors.filter (fun p => 2 < p) := by
          ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
          constructor
          · rintro ⟨⟨hp, hd, hm0⟩, h2⟩; exact ⟨⟨hp, hd.trans (dvd_mul_left m 2), by omega⟩, h2⟩
          · rintro ⟨⟨hp, hd, _⟩, h2⟩
            refine ⟨⟨hp, ?_, by omega⟩, h2⟩
            rcases hp.dvd_mul.mp hd with h | h
            · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
            · exact h
        rw [hpf_eq] at hgb
        have hz_le := zProd_le_three_sum_inv_divisors (2 * m) (by omega)
        have hz_nn : 0 ≤ ∏ p ∈ (2 * m).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) :=
          Finset.prod_nonneg fun p hp => by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
            have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
            positivity
        have hgb2 : (LixiangAnalyticNumberTheory.SieveMethods.goldbachRepCount (2 * m) : ℝ) *
            (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 ≤
            4 * Cs * (m : ℝ) * ∏ p ∈ (2 * m).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) := by
          have hsq_le : (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (m : ℝ)) ^ 2 := by
            nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ 2 * m))]
          calc (LixiangAnalyticNumberTheory.SieveMethods.goldbachRepCount (2 * m) : ℝ) *
                (Real.log ((2 * m : ℕ) : ℝ)) ^ 2
              ≤ (Cs * ((m : ℝ) / (Real.log (m : ℝ)) ^ 2) *
                  ∏ p ∈ (2 * m).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))) *
                (4 * (Real.log (m : ℝ)) ^ 2) :=
                mul_le_mul hgb hsq_le (sq_nonneg _) (by positivity)
            _ = 4 * Cs * (m : ℝ) *
                ∏ p ∈ (2 * m).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) := by
                field_simp [hlogm_pos.ne']
        have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        have h1 : 4 * Cs * (m : ℝ) * ∏ p ∈ (2 * m).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) ≤
            4 * Cs * (m : ℝ) * (3 * ∑ d ∈ (2 * m).divisors, (1 : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hz_le (by positivity)
        have h2 : 4 * Cs * (m : ℝ) * (3 * ∑ d ∈ (2 * m).divisors, (1 : ℝ) / (d : ℝ)) ≤
            (6 * Cs + 100) * ((2 * m : ℕ) : ℝ) * ∑ d ∈ (2 * m).divisors, (1 : ℝ) / (d : ℝ) := by
          rw [hcast]
          nlinarith [show 0 ≤ (m : ℝ) by positivity, show 0 ≤ ∑ d ∈ (2 * m).divisors, (1 : ℝ) / (d : ℝ) by positivity]
        linarith
    · have hodd_le : LixiangAnalyticNumberTheory.SieveMethods.goldbachRepCount k ≤ 2 := by
        unfold LixiangAnalyticNumberTheory.SieveMethods.goldbachRepCount
        have hsub : (Finset.Icc 1 k).filter (fun p => p.Prime ∧ (k - p).Prime) ⊆ {2, k - 2} := by
          intro p hp
          obtain ⟨hi, hp', hq'⟩ := Finset.mem_filter.mp hp
          have hle := (Finset.mem_Icc.mp hi).2
          rcases hp'.eq_two_or_odd with he | he
          · simp [he]
          · rcases hq'.eq_two_or_odd with hf | hf
            · simp [show p = k - 2 by omega]
            · obtain ⟨c, hc⟩ := hodd; omega
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans_eq (by simp))
      have hlog_sq : (Real.log (k : ℝ)) ^ 2 ≤ 36 * (k : ℝ) := by
        have h6 := log_le_six_rpow_sixth (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)
        have hr : ((k : ℝ) ^ (1 / 6 : ℝ)) ^ 2 ≤ (k : ℝ) := by
          rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hkpos.le]
          calc (k : ℝ) ^ ((1 / 6 : ℝ) * 2) ≤ (k : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num)
            _ = (k : ℝ) := Real.rpow_one _
        calc (Real.log (k : ℝ)) ^ 2 ≤ (6 * (k : ℝ) ^ (1 / 6 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlog_nn h6 2
          _ = 36 * ((k : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by ring
          _ ≤ 36 * (k : ℝ) := by linarith
      have h2 : (LixiangAnalyticNumberTheory.SieveMethods.goldbachRepCount k : ℝ) ≤ 2 := by exact_mod_cast hodd_le
      have hprod : (LixiangAnalyticNumberTheory.SieveMethods.goldbachRepCount k : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤
          72 * (k : ℝ) := by nlinarith [sq_nonneg (Real.log (k : ℝ))]
      have h3 : (6 * Cs + 100) * (k : ℝ) ≤ (6 * Cs + 100) * (k : ℝ) * ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) :=
        le_mul_of_one_le_right (by positivity) hdiv_ge1
      nlinarith
  nlinarith

lemma sum_inv_divisors_window (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) ≤
      2 * ((b - a : ℕ) : ℝ) + 2 + 2 * Real.log (2 * (b : ℝ)) := by
  have h1 : ∑ k ∈ Finset.Icc a b, ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) =
      ∑ k ∈ Finset.Icc a b, ∑ d ∈ Finset.Icc 1 b, if d ∣ k then (1 : ℝ) / (d : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter]
    congr 1; ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hk.2⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [h1, Finset.sum_comm]
  have hcard : ∀ d ∈ Finset.Icc 1 b,
      (((Finset.Icc a b).filter (fun k => d ∣ k)).card : ℝ) ≤ ((b - a : ℕ) : ℝ) / (d : ℝ) + 1 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hc_exact : ((Finset.Icc a b).filter (fun k => d ∣ k)).card ≤ (b - a) / d + 1 := by
      by_cases hempty : ((Finset.Icc a b).filter (fun k => d ∣ k)).Nonempty
      · set k0 := ((Finset.Icc a b).filter (fun k => d ∣ k)).min' hempty
        have hk0_mem := Finset.min'_mem _ hempty
        have hk0_ge : a ≤ k0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk0_mem).1).1
        have hk0_dvd : d ∣ k0 := (Finset.mem_filter.mp hk0_mem).2
        have hinj2 : Set.InjOn (fun k => (k - k0) / d) (((Finset.Icc a b).filter (fun k => d ∣ k)) : Set ℕ) := by
          intro x hx y hy hxy
          dsimp only at hxy
          have hxk0 : k0 ≤ x := Finset.min'_le _ x hx
          have hyk0 : k0 ≤ y := Finset.min'_le _ y hy
          have hdx : d ∣ x - k0 := Nat.dvd_sub (Finset.mem_filter.mp hx).2 hk0_dvd
          have hdy : d ∣ y - k0 := Nat.dvd_sub (Finset.mem_filter.mp hy).2 hk0_dvd
          have heq : x - k0 = y - k0 := by
            calc x - k0 = d * ((x - k0) / d) := (Nat.mul_div_cancel' hdx).symm
              _ = d * ((y - k0) / d) := by rw [hxy]
              _ = y - k0 := Nat.mul_div_cancel' hdy
          omega
        have hmaps2 : ((Finset.Icc a b).filter (fun k => d ∣ k)).image (fun k => (k - k0) / d) ⊆
            Finset.range ((b - a) / d + 1) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
          have hkb : k ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
          have hle : k - k0 ≤ b - a := by omega
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
        rw [← Finset.card_image_of_injOn hinj2]
        exact (Finset.card_le_card hmaps2).trans (by simp)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]; exact Nat.zero_le _
    have hcast : (((Finset.Icc a b).filter (fun k => d ∣ k)).card : ℝ) ≤ (((b - a) / d : ℕ) : ℝ) + 1 := by
      exact_mod_cast hc_exact
    have hdiv_le : (((b - a) / d : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]
      exact_mod_cast Nat.div_mul_le_self (b - a) d
    linarith
  have hsum_step : ∑ d ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc a b, (if d ∣ k then (1 : ℝ) / (d : ℝ) else 0) ≤
      ((b - a : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 b, (1 : ℝ) / (d : ℝ) ^ 2) +
      ∑ d ∈ Finset.Icc 1 b, (1 : ℝ) / (d : ℝ) := by
    have hinner : ∀ d ∈ Finset.Icc 1 b,
        ∑ k ∈ Finset.Icc a b, (if d ∣ k then (1 : ℝ) / (d : ℝ) else 0) ≤
          ((b - a : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) + (1 : ℝ) / (d : ℝ) := by
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_right (hcard d hd) (by positivity : 0 ≤ (1 : ℝ) / (d : ℝ))
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      have hEq : (((b - a : ℕ) : ℝ) / (d : ℝ) + 1) * ((1 : ℝ) / (d : ℝ)) =
          ((b - a : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) + (1 : ℝ) / (d : ℝ) := by
        field_simp [show (d : ℝ) ≠ 0 by linarith]
      linarith
    calc ∑ d ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc a b, (if d ∣ k then (1 : ℝ) / (d : ℝ) else 0)
        ≤ ∑ d ∈ Finset.Icc 1 b, (((b - a : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) + (1 : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum hinner
      _ = ((b - a : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 b, (1 : ℝ) / (d : ℝ) ^ 2) +
          ∑ d ∈ Finset.Icc 1 b, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Bound ∑_{d=1}^b 1/d^2 ≤ 2 and ∑_{d=1}^b 1/d ≤ 1 + log b ≤ 2 + 2 log(2 b)
  have hsq2 : ∑ d ∈ Finset.Icc 1 b, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
    have hsplit : Finset.Icc 1 b = insert 1 (Finset.Ico 2 (b + 1)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 := sum_inv_sq_Ico_le_one (b + 1)
    norm_num at h1 ⊢
    linarith
  have hharm_gen : ∀ m : ℕ, 1 ≤ m → ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)))
          rw [Real.log_div hn_pos.ne' (by positivity)] at h1
          have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = - (1 / ((n + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
          rw [h2] at h1
          linarith
        linarith
  have hharm : ∑ d ∈ Finset.Icc 1 b, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (b : ℝ) :=
    hharm_gen b (le_trans ha hab)
  have hlog_le : Real.log (b : ℝ) ≤ Real.log (2 * (b : ℝ)) := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (le_trans ha hab)
    exact Real.log_le_log hb_pos (by linarith)
  have hlog_nn : 0 ≤ Real.log (2 * (b : ℝ)) := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans ha hab)
    exact Real.log_nonneg (by linarith)
  nlinarith [Nat.cast_nonneg (α := ℝ) (b - a)]

lemma sum_LF_small_h :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ i ∈ (Finset.range N).filter (fun i : ℕ => 2 * 2 ^ i ≤ N ∧ (2 : ℝ) ^ i ≤ (Real.log (2 * (N : ℝ))) ^ 2),
        |LF N (2 ^ i)| ≤ C * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by
  obtain ⟨CR, hCR_pos, hRF⟩ := abs_RF_sieve_bound
  refine ⟨20 * CR, by linarith, fun N hN => ?_⟩
  set l : ℝ := Real.log (2 * (N : ℝ))
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hl1 : 1 ≤ l := by
    have h4 : Real.log 4 ≤ l := Real.log_le_log (by norm_num) (by linarith)
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [half_le_log_two]
  have hLF_bd : ∀ h : ℕ, 1 ≤ h → 2 * h ≤ N → |LF N h| ≤ CR * (N : ℝ) * (2 * (h : ℝ) + 2 * l) := by
    intro h hh h2h
    unfold LF
    have h1 : |∑ t ∈ Finset.Icc 1 (2 * h), (min t (2 * h - t) : ℝ) / (2 * (h : ℝ)) * RF (N + 1 - t)| ≤
        ∑ t ∈ Finset.Icc 1 (2 * h), (1 / 2 : ℝ) * |RF (N + 1 - t)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
      have ht_le : (t : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
      have hmin_nn : 0 ≤ (min (t : ℝ) (2 * (h : ℝ) - (t : ℝ))) := le_min (by positivity) (by linarith)
      have hmin_le : (min (t : ℝ) (2 * (h : ℝ) - (t : ℝ))) ≤ (h : ℝ) := by
        by_cases hth : (t : ℝ) ≤ (h : ℝ)
        · exact (min_le_left _ _).trans hth
        · exact (min_le_right _ _).trans (by linarith)
      have hcoef_nn : 0 ≤ (min (t : ℝ) (2 * (h : ℝ) - (t : ℝ))) / (2 * (h : ℝ)) :=
        div_nonneg hmin_nn (by positivity)
      rw [abs_mul, abs_of_nonneg hcoef_nn]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : ∑ t ∈ Finset.Icc 1 (2 * h), |RF (N + 1 - t)| ≤
        CR * (N : ℝ) * ∑ k ∈ Finset.Icc (N + 1 - 2 * h) N, ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) := by
      have hbij : ∑ t ∈ Finset.Icc 1 (2 * h), |RF (N + 1 - t)| =
          ∑ k ∈ Finset.Icc (N + 1 - 2 * h) N, |RF k| := by
        apply Finset.sum_bij (fun t _ => N + 1 - t)
        · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨N + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij, Finset.mul_sum]
      apply Finset.sum_le_sum; intro k hk
      simp only [Finset.mem_Icc] at hk
      have h1 := hRF k (by omega)
      have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
      have hdiv_nn : 0 ≤ ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      calc |RF k| ≤ CR * (k : ℝ) * ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) := h1
        _ ≤ CR * (N : ℝ) * ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hdiv_nn
            exact mul_le_mul_of_nonneg_left hkN hCR_pos.le
    have hwin := sum_inv_divisors_window (N + 1 - 2 * h) N (by omega) (by omega)
    have hsub : ((N - (N + 1 - 2 * h) : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by
      exact_mod_cast (show N - (N + 1 - 2 * h) ≤ 2 * h by omega)
    rw [← Finset.mul_sum] at h1
    have htot : ∑ k ∈ Finset.Icc (N + 1 - 2 * h) N, ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) ≤
        4 * (h : ℝ) + 4 * l := by linarith
    have h3 : (1 / 2 : ℝ) * (CR * (N : ℝ) * (4 * (h : ℝ) + 4 * l)) =
        CR * (N : ℝ) * (2 * (h : ℝ) + 2 * l) := by ring
    nlinarith [show 0 ≤ CR * (N : ℝ) by positivity]
  set S_sm := (Finset.range N).filter (fun i : ℕ => 2 * 2 ^ i ≤ N ∧ (2 : ℝ) ^ i ≤ l ^ 2)
  have hsum1 : ∑ i ∈ S_sm, |LF N (2 ^ i)| ≤
      2 * CR * (N : ℝ) * (∑ i ∈ S_sm, ((2 : ℝ) ^ i)) +
      2 * CR * (N : ℝ) * l * (S_sm.card : ℝ) := by
    have hle : ∑ i ∈ S_sm, |LF N (2 ^ i)| ≤
        ∑ i ∈ S_sm, (2 * CR * (N : ℝ) * ((2 : ℝ) ^ i) + 2 * CR * (N : ℝ) * l) := by
      apply Finset.sum_le_sum; intro i hi
      have hmem := (Finset.mem_filter.mp hi).2
      have h1 := hLF_bd (2 ^ i) (Nat.one_le_pow i 2 (by norm_num)) hmem.1
      push_cast at h1
      linarith
    refine hle.trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (S_sm.card : ℝ)]
  -- Bound ∑_{i ∈ S_sm} 2^i ≤ 2 * l^2 and S_sm.card ≤ 5 * l
  set K := Nat.log 2 ⌊l ^ 2⌋₊
  have hS_sub : S_sm ⊆ Finset.range (K + 1) := by
    intro i hi
    have hle : (2 : ℝ) ^ i ≤ l ^ 2 := (Finset.mem_filter.mp hi).2.2
    have hnat : 2 ^ i ≤ ⌊l ^ 2⌋₊ := Nat.le_floor (by exact_mod_cast hle)
    have hlog := Nat.le_log_of_pow_le (by norm_num) hnat
    exact Finset.mem_range.mpr (by omega)
  have hpow_sum : ∑ i ∈ S_sm, ((2 : ℝ) ^ i) ≤ 2 * l ^ 2 := by
    have h1 : ∑ i ∈ S_sm, ((2 : ℝ) ^ i) ≤ ∑ i ∈ Finset.range (K + 1), ((2 : ℝ) ^ i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity
    have hgeom : ∑ i ∈ Finset.range (K + 1), ((2 : ℝ) ^ i) = (2 : ℝ) ^ (K + 1) - 1 := by
      have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (K + 1); linarith
    have hfl_pos : ⌊l ^ 2⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊l ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
      omega
    have hK_le : (2 : ℝ) ^ K ≤ l ^ 2 := by
      have hnat : (2 : ℝ) ^ K ≤ (⌊l ^ 2⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hfl_pos
      exact hnat.trans (Nat.floor_le (sq_nonneg l))
    rw [pow_succ] at hgeom
    linarith
  have hcard_le : (S_sm.card : ℝ) ≤ 5 * l := by
    have hc1 : S_sm.card ≤ K + 1 := (Finset.card_le_card hS_sub).trans (by simp)
    have hfl_pos : ⌊l ^ 2⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊l ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
      omega
    have hK_pow : (2 : ℝ) ^ K ≤ l ^ 2 := by
      have hnat : (2 : ℝ) ^ K ≤ (⌊l ^ 2⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hfl_pos
      exact hnat.trans (Nat.floor_le (sq_nonneg l))
    have hK_log : (K : ℝ) * Real.log 2 ≤ 2 * Real.log l := by
      have h1 := Real.log_le_log (by positivity) hK_pow
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1; exact h1
    have hlogl : Real.log l ≤ l := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < l)]
    have hK_le4 : (K : ℝ) ≤ 4 * l := by nlinarith [half_le_log_two, Nat.cast_nonneg (α := ℝ) K]
    have hcR : (S_sm.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hc1
    linarith
  have hCRN_nn : 0 ≤ 2 * CR * (N : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hpow_sum hCRN_nn,
    mul_le_mul_of_nonneg_left hcard_le (mul_nonneg hCRN_nn (by linarith : 0 ≤ l))]

/-! ### Exact convolution identity & discrete `JF` representation -/


end TriangleLogSavingSZ5
