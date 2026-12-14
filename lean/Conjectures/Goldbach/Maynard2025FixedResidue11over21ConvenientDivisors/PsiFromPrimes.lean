import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PsiFromPrimesPart1
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter
open scoped BigOperators Classical
noncomputable section
private lemma thetaDisc_subinterval_split_le
    {a : ℤ} {x δ : ℝ} {K : ℕ} {t : ℕ → ℝ} {u : ℕ → ℕ} (q : ℕ)
    (hx16 : 16 ≤ x) (hδ0 : 0 ≤ δ) (huK : u K = ⌊x⌋₊) (huMono : Monotone u)
    (htBounds : ∀ j ∈ Finset.range K, 3 ≤ t j ∧ t j ≤ x)
    (hLogDiff : ∀ j ∈ Finset.range K, ∀ p ∈ Finset.Ioc (u j) (u (j + 1)),
      0 ≤ Real.log (p : ℝ) - Real.log (t j) ∧ Real.log (p : ℝ) - Real.log (t j) ≤ δ) :
    |thetaDisc a x q| ≤
      Real.log x * (∑ p ∈ (Finset.Icc 1 (u 0)).filter Nat.Prime, |apWeightR a q p|) +
      (∑ j ∈ Finset.range K, Real.log x *
        |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p|) +
      δ * (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, |apWeightR a q p|) := by
  have hxPos : 0 < x := by linarith
  dsimp [thetaDisc]
  have hPart1 : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) =
      (∑ p ∈ (Finset.Icc 1 (u 0)).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) +
      ∑ j ∈ Finset.range K, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime,
        Real.log (p : ℝ) * apWeightR a q p := by
    have hIccSplit : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 (u 0) ∪ Finset.Ioc (u 0) (u K) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have h0K : u 0 ≤ u K := huMono (Nat.zero_le K)
      rw [huK]; omega
    have hDisj0 : Disjoint (Finset.Icc 1 (u 0)) (Finset.Ioc (u 0) (u K)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hIccSplit, Finset.filter_union, Finset.sum_union (hDisj0.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    have hTel : ∀ m : ℕ, (∑ p ∈ (Finset.Ioc (u 0) (u m)).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) =
        ∑ j ∈ Finset.range m, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime,
          Real.log (p : ℝ) * apWeightR a q p := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hU : Finset.Ioc (u 0) (u (m + 1)) = Finset.Ioc (u 0) (u m) ∪ Finset.Ioc (u m) (u (m + 1)) :=
          (Finset.Ioc_union_Ioc_eq_Ioc (huMono (Nat.zero_le m)) (huMono (Nat.le_succ m))).symm
        have hD : Disjoint (Finset.Ioc (u 0) (u m)) (Finset.Ioc (u m) (u (m + 1))) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
        rw [hU, Finset.filter_union, Finset.sum_union (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    exact hTel K
  rw [hPart1]
  have hA : |∑ p ∈ (Finset.Icc 1 (u 0)).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p| ≤
      Real.log x * ∑ p ∈ (Finset.Icc 1 (u 0)).filter Nat.Prime, |apWeightR a q p| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [abs_mul]
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hpLeX : (p : ℝ) ≤ x :=
      ((Nat.cast_le.mpr ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans (huMono (Nat.zero_le K)))).trans
        (by rw [huK]; exact Nat.floor_le hxPos.le))
    have hlogP : |Real.log (p : ℝ)| ≤ Real.log x := by
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp1))]
      exact Real.log_le_log (by exact_mod_cast hp1) hpLeX
    exact mul_le_mul_of_nonneg_right hlogP (abs_nonneg _)
  have hB : |∑ j ∈ Finset.range K, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime,
        Real.log (p : ℝ) * apWeightR a q p| ≤
      (∑ j ∈ Finset.range K, Real.log x *
        |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p|) +
      δ * (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, |apWeightR a q p|) := by
    have hEachJ : ∀ j ∈ Finset.range K,
        |∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p| ≤
        Real.log x * |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p| +
        δ * ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p| := by
      intro j hj
      have hEq : (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) =
          Real.log (t j) * (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, apWeightR a q p) +
          ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime,
            (Real.log (p : ℝ) - Real.log (t j)) * apWeightR a q p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hEq]
      have hIocEq : Finset.Ioc (u j) (u (j + 1)) = Finset.Icc (u j + 1) (u (j + 1)) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      obtain ⟨htjLo, htjHi⟩ := htBounds j hj
      have hlogTj : |Real.log (t j)| ≤ Real.log x := by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by linarith) htjHi
      have h1 : |Real.log (t j) * ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, apWeightR a q p| ≤
          Real.log x * |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p| := by
        rw [abs_mul, hIocEq]; exact mul_le_mul_of_nonneg_right hlogTj (abs_nonneg _)
      have h2 : |∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime,
            (Real.log (p : ℝ) - Real.log (t j)) * apWeightR a q p| ≤
          δ * ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p| := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        rw [abs_mul]
        obtain ⟨h0, hhi⟩ := hLogDiff j hj p (Finset.mem_filter.mp hp).1
        rw [abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_right hhi (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hSumJ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hEachJ)
    rw [Finset.sum_add_distrib] at hSumJ
    have hPull2 :
        (∑ j ∈ Finset.range K, δ * ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p|) =
        δ * ∑ j ∈ Finset.range K, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p| :=
      (Finset.mul_sum _ _ _).symm
    have hTel2 : (∑ j ∈ Finset.range K, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p|) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, |apWeightR a q p| := by
      have hEq : (∑ j ∈ Finset.range K, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p|) =
          ∑ p ∈ (Finset.Ioc (u 0) (u K)).filter Nat.Prime, |apWeightR a q p| := by
        have hTel : ∀ m : ℕ, (∑ j ∈ Finset.range m, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p|) =
            ∑ p ∈ (Finset.Ioc (u 0) (u m)).filter Nat.Prime, |apWeightR a q p| := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            have hU : Finset.Ioc (u 0) (u (m + 1)) = Finset.Ioc (u 0) (u m) ∪ Finset.Ioc (u m) (u (m + 1)) :=
              (Finset.Ioc_union_Ioc_eq_Ioc (huMono (Nat.zero_le m)) (huMono (Nat.le_succ m))).symm
            have hD : Disjoint (Finset.Ioc (u 0) (u m)) (Finset.Ioc (u m) (u (m + 1))) := by
              rw [Finset.disjoint_left]; intro n h1 h2
              have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
            rw [hU, Finset.filter_union, Finset.sum_union (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        exact hTel K
      rw [hEq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ ?_) (fun _ _ _ => abs_nonneg _)
      intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn; rw [huK] at h2; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hmul := mul_le_mul_of_nonneg_left hTel2 hδ0
    linarith only [hSumJ, hPull2, hmul]
  exact ((abs_add_le _ _).trans (add_le_add hA hB)).trans_eq (add_assoc _ _ _).symm


private lemma grh_thetaDisc_piece2_le {a : ℤ} {ε A C_grh x Q : ℝ} {K : ℕ} {u : ℕ → ℕ}
    (hCgrhPos : 0 < C_grh)
    (hGrh : ∀ (a : ℤ) (q L U : ℕ), 1 ≤ q → Nat.Coprime q a.natAbs → 3 ≤ L → L ≤ U →
      |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a q p| ≤
        C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 + 16 * (q : ℝ) ^ ((1 : ℝ) / 3))
    (hx16 : 16 ≤ x) (hQ1 : 1 ≤ Q) (hQhi : Q ≤ x ^ ((1 : ℝ) / 2 - 25 * ε))
    (hQleX : Q ≤ x) (hlogGe2 : 2 ≤ Real.log x)
    (hPowEps : (Real.log x) ^ (3 * A + 15) ≤ x ^ (25 * ε))
    (hu0ge3 : 3 ≤ u 0) (huK : u K = ⌊x⌋₊) (huMono : Monotone u)
    (hKlePow : (K : ℝ) ≤ (Real.log x) ^ (2 * A + 10)) :
    (∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ∑ j ∈ Finset.range K, Real.log x *
        |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p|) ≤
    (25 * C_grh + 16) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := by linarith
  let S_Q := (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)
  have hSQcard : (S_Q.card : ℝ) ≤ Q := by
    have hc : S_Q.card ≤ ⌊Q⌋₊ := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc])
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))
  have hEachQJ : ∀ q ∈ S_Q, ∀ j ∈ Finset.range K,
      |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p| ≤
      (25 * C_grh + 16) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by
    intro q hq j hj
    by_cases hLU : u j + 1 ≤ u (j + 1)
    · obtain ⟨hqI, hcop⟩ := Finset.mem_filter.mp hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hqLeX : (q : ℝ) ≤ x := ((Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le (by linarith))).trans hQleX
      have hL3 : 3 ≤ u j + 1 := by have := huMono (Nat.zero_le j); omega
      have hUleX : (u (j + 1) : ℝ) ≤ x := by
        have hjK : j + 1 ≤ K := Finset.mem_range.mp hj
        have := huMono hjK
        rw [huK] at this; exact (Nat.cast_le.mpr this).trans (Nat.floor_le hxPos.le)
      have h1 := hGrh a q (u j + 1) (u (j + 1)) hq1 hcop hL3 hLU
      have hSqrt : Real.sqrt (u (j + 1) : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hUleX
      have hLog : Real.log (2 * (q : ℝ) * (u (j + 1) : ℝ)) ≤ 5 * Real.log x := by
        have hprod : 2 * (q : ℝ) * (u (j + 1) : ℝ) ≤ x ^ 5 := by
          have huNn : (0 : ℝ) ≤ (u (j + 1) : ℝ) := Nat.cast_nonneg _
          have h2 : 2 * (q : ℝ) * (u (j + 1) : ℝ) ≤ 2 * x ^ 2 := by
            have := mul_le_mul hqLeX hUleX huNn hxPos.le
            nlinarith only [this]
          have hx3 : (2 : ℝ) ≤ x ^ 3 := by
            calc (2 : ℝ) ≤ x := by linarith
              _ = x ^ 1 := (pow_one x).symm
              _ ≤ x ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have h5 : 2 * x ^ 2 ≤ x ^ 5 := (mul_le_mul_of_nonneg_right hx3 (sq_nonneg x)).trans_eq (by ring)
          linarith
        have hpos : (0 : ℝ) < 2 * (q : ℝ) * (u (j + 1) : ℝ) := by
          have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          have : (3 : ℝ) ≤ (u (j + 1) : ℝ) := by exact_mod_cast (hL3.trans hLU)
          positivity
        calc Real.log (2 * (q : ℝ) * (u (j + 1) : ℝ)) ≤ Real.log (x ^ 5) := Real.log_le_log hpos hprod
          _ = 5 * Real.log x := by rw [Real.log_pow]; ring
      have hLogSq : (Real.log (2 * (q : ℝ) * (u (j + 1) : ℝ))) ^ 2 ≤ 25 * (Real.log x) ^ 2 := by
        have hnn : 0 ≤ Real.log (2 * (q : ℝ) * (u (j + 1) : ℝ)) := by
          have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          have hu3R : (3 : ℝ) ≤ (u (j + 1) : ℝ) := by exact_mod_cast (hL3.trans hLU)
          exact Real.log_nonneg (by nlinarith only [hq1R, hu3R])
        calc (Real.log (2 * (q : ℝ) * (u (j + 1) : ℝ))) ^ 2
            ≤ (5 * Real.log x) ^ 2 := pow_le_pow_left₀ hnn hLog 2
          _ = 25 * (Real.log x) ^ 2 := by ring
      have hq13 : (q : ℝ) ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by
        have h1' : (q : ℝ) ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 2) :=
          (Real.rpow_le_rpow (Nat.cast_nonneg q) hqLeX (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        have h2' : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogGe2]
        calc (q : ℝ) ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 2) * 1 := by linarith only [h1']
          _ ≤ x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_left h2' (by positivity)
      have hT1 : C_grh * Real.sqrt (u (j + 1) : ℝ) * (Real.log (2 * (q : ℝ) * (u (j + 1) : ℝ))) ^ 2 ≤
          25 * C_grh * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by
        calc _ ≤ (C_grh * x ^ ((1 : ℝ) / 2)) * (25 * (Real.log x) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hSqrt hCgrhPos.le) hLogSq (sq_nonneg _) (by positivity)
          _ = _ := by ring
      linarith only [h1, hT1, hq13]
    · have hEmpty : Finset.Icc (u j + 1) (u (j + 1)) = ∅ := Finset.Icc_eq_empty hLU
      rw [hEmpty]; simp; positivity
  have hTot : (∑ q ∈ S_Q, ∑ j ∈ Finset.range K, Real.log x *
        |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p|) ≤
      (25 * C_grh + 16) * x ^ (1 - 25 * ε) * (Real.log x) ^ (2 * A + 13) := by
    calc
      _ ≤ ∑ _q ∈ S_Q, ∑ _j ∈ Finset.range K,
            (Real.log x * ((25 * C_grh + 16) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2)) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hEachQJ q hq j hj) hlogPos.le
      _ = (S_Q.card : ℝ) * (K : ℝ) * ((25 * C_grh + 16) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 3) := by
        simp; ring
      _ ≤ Q * (Real.log x) ^ (2 * A + 10) * ((25 * C_grh + 16) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hSQcard hKlePow (Nat.cast_nonneg K) (by linarith)) (by positivity)
      _ ≤ x ^ ((1 : ℝ) / 2 - 25 * ε) * (Real.log x) ^ (2 * A + 10) *
            ((25 * C_grh + 16) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQhi (by positivity)) (by positivity)
      _ = (25 * C_grh + 16) * x ^ (1 - 25 * ε) * (Real.log x) ^ (2 * A + 13) := by
        have hXeq : x ^ ((1 : ℝ) / 2 - 25 * ε) * x ^ ((1 : ℝ) / 2) = x ^ (1 - 25 * ε) := by
          rw [← Real.rpow_add hxPos]; congr 1; ring
        have hLeq : (Real.log x) ^ (2 * A + 10) * (Real.log x) ^ 3 = (Real.log x) ^ (2 * A + 13) := by
          rw [show (2 * A + 13 : ℝ) = (2 * A + 10) + ((3 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_add hlogPos (2 * A + 10) ((3 : ℕ) : ℝ), Real.rpow_natCast]
        calc _ = (25 * C_grh + 16) * (x ^ ((1 : ℝ) / 2 - 25 * ε) * x ^ ((1 : ℝ) / 2)) *
              ((Real.log x) ^ (2 * A + 10) * (Real.log x) ^ 3) := by ring
          _ = _ := by rw [hXeq, hLeq]
  have hFin : x ^ (1 - 25 * ε) * (Real.log x) ^ (2 * A + 13) ≤ x / (Real.log x) ^ A := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
    have hL : (Real.log x) ^ (2 * A + 13) * (Real.log x) ^ A ≤ (Real.log x) ^ (3 * A + 15) := by
      rw [← Real.rpow_add hlogPos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc
      x ^ (1 - 25 * ε) * (Real.log x) ^ (2 * A + 13) * (Real.log x) ^ A
          = x ^ (1 - 25 * ε) * ((Real.log x) ^ (2 * A + 13) * (Real.log x) ^ A) := by ring
      _ ≤ x ^ (1 - 25 * ε) * (Real.log x) ^ (3 * A + 15) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ x ^ (1 - 25 * ε) * x ^ (25 * ε) := mul_le_mul_of_nonneg_left hPowEps (by positivity)
      _ = x := by rw [← Real.rpow_add hxPos]; ring_nf; exact Real.rpow_one x
  calc
    _ ≤ (25 * C_grh + 16) * (x ^ (1 - 25 * ε) * (Real.log x) ^ (2 * A + 13)) := by linarith
    _ ≤ (25 * C_grh + 16) * (x / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hFin (by positivity)
    _ = (25 * C_grh + 16) * x / (Real.log x) ^ A := by ring



lemma grh_sum_abs_thetaDisc_small_Q_le (hGRH : ExploreCentralWindowType2.GrhHyp)
    (a : ℤ) (ε A : ℝ) (hε0 : 0 < ε) (hA0 : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q : ℝ), 16 ≤ x → 1 ≤ Q → Q ≤ x ^ ((1 : ℝ) / 2 - 25 * ε) →
        ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), |thetaDisc a x q| ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C_grh, hCgrhPos, hGrh⟩ := grh_apWeightR_prime_Icc_le hGRH
  obtain ⟨C_M, hCMpos, N₀, _hN03, hMert⟩ := inv_totient_le_mertens_log

  have hEv : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (3 * A + 15) ≤ x ^ (25 * ε) ∧
      (Real.log x) ^ (A + 8) ≤ x ^ ((1 : ℝ) / 4) ∧
      max ((N₀ : ℝ) + 4) ((a.natAbs : ℝ) + 16) ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (3 * A + 15) ≤ x ^ (25 * ε) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (3 * A + 15) (by positivity : (0 : ℝ) < 25 * ε)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
    have h2 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (A + 8) ≤ x ^ ((1 : ℝ) / 4) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 8) (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
    filter_upwards [h1, h2, eventually_ge_atTop (max ((N₀ : ℝ) + 4) ((a.natAbs : ℝ) + 16))] with x a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let C_big : ℝ := 100 + 20 * C_M + 50 * C_grh
  let C_small : ℝ := (2 * X₀ ^ 2 * Real.log X₀ + 1) * (Real.log X₀) ^ A
  have hLogX0pos : 0 < Real.log X₀ := Real.log_pos (by linarith [le_max_left (16 : ℝ) x₁])
  refine ⟨max C_big C_small, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro x Q hx16 hQ1 hQhi
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  let S_Q := (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)
  have hQleX : Q ≤ x := hQhi.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (1 : ℝ) / 2 - 25 * ε ≤ 1 by linarith))
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hPowEps, hPow14, hXbase⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)

    let T₀ : ℝ := x / (Real.log x) ^ (A + 5)
    let K : ℕ := ⌊(Real.log x) ^ (2 * A + 10)⌋₊
    let t : ℕ → ℝ := fun j => T₀ + (j : ℝ) * (x - T₀) / (K : ℝ)
    let u : ℕ → ℕ := fun j => ⌊t j⌋₊
    have hT0ge3 : 3 ≤ T₀ := by
      have h1 : x ^ ((3 : ℝ) / 4) ≤ T₀ := by
        dsimp [T₀]; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos _)]
        have hle : (Real.log x) ^ (A + 5) ≤ (Real.log x) ^ (A + 8) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        calc
          x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 5) ≤ x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 8) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
          _ ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hPow14 (by positivity)
          _ = x := by rw [← Real.rpow_add hxPos]; norm_num
      have h2 : (3 : ℝ) ≤ x ^ ((3 : ℝ) / 4) := by
        have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
          have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith [Real.rpow_le_rpow (by norm_num) hx16 (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      linarith
    have hT0leX : T₀ ≤ x := div_le_self hxPos.le (Real.one_le_rpow (by linarith) (by linarith))
    have hKge2 : 2 ≤ K := by
      apply Nat.le_floor
      exact (show (2 : ℝ) ≤ Real.log x by linarith).trans
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (1 : ℝ) ≤ 2 * A + 10 by linarith))
    have hK1 : 1 ≤ K := by omega
    have hKRpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hKlePow : (K : ℝ) ≤ (Real.log x) ^ (2 * A + 10) := Nat.floor_le (by positivity)
    have hKgeHalf : (1 / 2) * (Real.log x) ^ (2 * A + 10) ≤ (K : ℝ) := by
      have h1 : (Real.log x) ^ (2 * A + 10) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKge2
      linarith
    have hu0 : u 0 = ⌊T₀⌋₊ := by dsimp [u, t]; simp
    have huK : u K = ⌊x⌋₊ := by dsimp [u, t]; rw [mul_div_cancel_left₀ _ hKRpos.ne']; simp
    have huMono : Monotone u := fun i j hij => Nat.floor_mono (by
      dsimp [t]
      have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      have := mul_le_mul_of_nonneg_right hijR (div_nonneg (show 0 ≤ x - T₀ by linarith) hKRpos.le)
      linarith [show (i : ℝ) * (x - T₀) / (K : ℝ) = (i : ℝ) * ((x - T₀) / (K : ℝ)) by ring,
        show (j : ℝ) * (x - T₀) / (K : ℝ) = (j : ℝ) * ((x - T₀) / (K : ℝ)) by ring])
    have hLogDiff : ∀ j ∈ Finset.range K, ∀ p ∈ Finset.Ioc (u j) (u (j + 1)),
        0 ≤ Real.log (p : ℝ) - Real.log (t j) ∧
        Real.log (p : ℝ) - Real.log (t j) ≤ 2 / (Real.log x) ^ (A + 5) := by
      intro j _ p hp
      have htjLo : T₀ ≤ t j := by
        dsimp [t]
        have hnn : 0 ≤ (j : ℝ) * (x - T₀) / (K : ℝ) := by positivity
        linarith
      have htj1Lo : T₀ ≤ t (j + 1) := by
        dsimp [t]
        have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * (x - T₀) / (K : ℝ) := by positivity
        linarith
      have hpGt : t j < (p : ℝ) := by
        have h1 : (u j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp).1
        linarith [Nat.lt_floor_add_one (t j)]
      have hpLe : (p : ℝ) ≤ t (j + 1) := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp).2).trans (Nat.floor_le (by linarith))
      constructor
      · linarith [Real.log_le_log (by linarith) hpGt.le]
      · have h1 : Real.log (p : ℝ) - Real.log (t j) ≤ Real.log (t (j + 1) / t j) := by
          rw [Real.log_div (by linarith) (by linarith)]
          linarith [Real.log_le_log (by linarith) hpLe]
        have h2 : Real.log (t (j + 1) / t j) ≤ t (j + 1) / t j - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h3 : t (j + 1) / t j - 1 = (x - T₀) / ((K : ℝ) * t j) := by
          have htjPos : (0 : ℝ) < t j := by linarith
          dsimp [t]; push_cast
          field_simp [htjPos.ne', hKRpos.ne']; ring
        have hKT : (1 / 2) * (Real.log x) ^ (A + 5) * x ≤ (K : ℝ) * t j := by
          have h1' : (1 / 2) * (Real.log x) ^ (2 * A + 10) * T₀ ≤ (K : ℝ) * t j :=
            mul_le_mul hKgeHalf htjLo (by linarith) (by positivity)
          have hEq : (1 / 2) * (Real.log x) ^ (2 * A + 10) * T₀ = (1 / 2) * (Real.log x) ^ (A + 5) * x := by
            dsimp [T₀]
            rw [show 2 * A + 10 = (A + 5) + (A + 5) by ring, Real.rpow_add hlogPos (A + 5) (A + 5)]
            field_simp [(Real.rpow_pos_of_pos hlogPos (A + 5)).ne']
          linarith
        have h4 : (x - T₀) / ((K : ℝ) * t j) ≤ x / ((1 / 2) * (Real.log x) ^ (A + 5) * x) :=
          (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
            (div_le_div_of_nonneg_left hxPos.le (by positivity) hKT)
        have h5 : x / ((1 / 2) * (Real.log x) ^ (A + 5) * x) = 2 / (Real.log x) ^ (A + 5) := by
          field_simp [hxPos.ne', (Real.rpow_pos_of_pos hlogPos (A + 5)).ne']
        linarith

    have hHarmQ : (∑ q ∈ S_Q, (1 : ℝ) / (q : ℝ)) ≤ 2 * Real.log x := by
      have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hSub : S_Q ⊆ Finset.Icc 1 ⌊x⌋₊ :=
        (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_right (Nat.floor_mono hQleX))
      have hle : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le hxPos.le)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)).trans
        ((harmonic_le_log_add_one hN1).trans (by linarith [hlogGe2]))
    have hSumInvPhi : (∑ q ∈ S_Q, (1 : ℝ) / (Nat.totient q : ℝ)) ≤ 2 * C_M * (Real.log x) ^ 2 := by
      have hN0Le : N₀ ≤ ⌊x⌋₊ := Nat.le_floor (by linarith [le_max_left ((N₀ : ℝ) + 4) ((a.natAbs : ℝ) + 16)])
      have hEach : ∀ q ∈ S_Q, (1 : ℝ) / (Nat.totient q : ℝ) ≤ (C_M * Real.log x) * ((1 : ℝ) / (q : ℝ)) := by
        intro q hq
        obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        have hqX : q ≤ ⌊x⌋₊ := hqQ.trans (Nat.floor_mono hQleX)
        have h1 := hMert ⌊x⌋₊ q hN0Le hq1 hqX
        have hlogLe : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
          Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) (Nat.floor_le hxPos.le)
        rw [mul_one_div]
        exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogLe hCMpos.le) (Nat.cast_nonneg q))
      calc
        _ ≤ ∑ q ∈ S_Q, (C_M * Real.log x) * ((1 : ℝ) / (q : ℝ)) := Finset.sum_le_sum hEach
        _ = (C_M * Real.log x) * ∑ q ∈ S_Q, (1 : ℝ) / (q : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (C_M * Real.log x) * (2 * Real.log x) := mul_le_mul_of_nonneg_left hHarmQ (by positivity)
        _ = 2 * C_M * (Real.log x) ^ 2 := by ring
    have hSumApIcc : ∀ M : ℕ, (M : ℝ) ≤ x →
        (∑ q ∈ S_Q, ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, |apWeightR a q p|) ≤
        2 * (M : ℝ) * Real.log x + 2 * Q + 2 * C_M * (M : ℝ) * (Real.log x) ^ 2 := by
      intro M _
      have hEach : ∀ q ∈ S_Q, (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, |apWeightR a q p|) ≤
          ((M : ℝ) / (q : ℝ) + 2) + (M : ℝ) * ((1 : ℝ) / (Nat.totient q : ℝ)) := by
        intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have h1 : (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, |apWeightR a q p|) ≤
            (((Finset.Icc 1 M).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
            (M : ℝ) * ((1 : ℝ) / (Nat.totient q : ℝ)) := by
          calc
            _ ≤ ∑ p ∈ Finset.Icc 1 M, ((if (q : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) + (1 : ℝ) / (Nat.totient q : ℝ)) := by
              refine (Finset.sum_le_sum fun p _ => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by split_ifs <;> positivity))
              simpa [apWeightC, Complex.norm_real, Real.norm_eq_abs] using norm_apWeightC_le a q p
            _ = (((Finset.Icc 1 M).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
                (M : ℝ) * ((1 : ℝ) / (Nat.totient q : ℝ)) := by
              have hCardIcc : (Finset.Icc 1 M).card = M := by simp [Nat.card_Icc]
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
                nsmul_eq_mul, nsmul_eq_mul, mul_one, hCardIcc]
        have hCap := card_ap_Icc_le M q a hq1
        linarith [h1, hCap]
      have hSQcard : (S_Q.card : ℝ) ≤ Q := by
        have hc : S_Q.card ≤ ⌊Q⌋₊ := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc])
        exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))
      calc
        _ ≤ ∑ q ∈ S_Q, (((M : ℝ) * ((1 : ℝ) / (q : ℝ)) + 2) + (M : ℝ) * ((1 : ℝ) / (Nat.totient q : ℝ))) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have h := hEach q hq; rw [mul_one_div]; exact h
        _ = (M : ℝ) * (∑ q ∈ S_Q, (1 : ℝ) / (q : ℝ)) + (S_Q.card : ℝ) * 2 +
            (M : ℝ) * (∑ q ∈ S_Q, (1 : ℝ) / (Nat.totient q : ℝ)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
        _ ≤ (M : ℝ) * (2 * Real.log x) + Q * 2 + (M : ℝ) * (2 * C_M * (Real.log x) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hHarmQ (Nat.cast_nonneg M)
          have h2 := mul_le_mul_of_nonneg_left hSumInvPhi (Nat.cast_nonneg M)
          linarith
        _ = 2 * (M : ℝ) * Real.log x + 2 * Q + 2 * C_M * (M : ℝ) * (Real.log x) ^ 2 := by ring

    have hPointQ : ∀ q ∈ S_Q,
        |thetaDisc a x q| ≤
        Real.log x * (∑ p ∈ (Finset.Icc 1 (u 0)).filter Nat.Prime, |apWeightR a q p|) +
        (∑ j ∈ Finset.range K, Real.log x *
          |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p|) +
        (2 / (Real.log x) ^ (A + 5)) * (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, |apWeightR a q p|) := by
      intro q _
      refine thetaDisc_subinterval_split_le q hx16 (by positivity) huK huMono (fun j hj => ?_) hLogDiff
      have htjLo : T₀ ≤ t j := by
        dsimp [t]
        have hnn : 0 ≤ (j : ℝ) * (x - T₀) / (K : ℝ) := by positivity
        linarith only [hnn]
      have htjHi : t j ≤ x := by
        have hjLe : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        dsimp [t]
        have h1 : (j : ℝ) * (x - T₀) / (K : ℝ) ≤ (K : ℝ) * (x - T₀) / (K : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjLe (by linarith)) hKRpos.le
        have h2 : (K : ℝ) * (x - T₀) / (K : ℝ) = x - T₀ := by field_simp [hKRpos.ne']
        linarith
      exact ⟨by linarith, htjHi⟩

    have hSum3 := Finset.sum_le_sum hPointQ
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum3
    have hPiece1 : Real.log x * (∑ q ∈ S_Q, ∑ p ∈ (Finset.Icc 1 (u 0)).filter Nat.Prime, |apWeightR a q p|) ≤
        (4 + 2 * C_M) * x / (Real.log x) ^ A := by
      have hu0Le : (u 0 : ℝ) ≤ T₀ := by rw [hu0]; exact Nat.floor_le (by linarith)
      have h1 := hSumApIcc (u 0) (hu0Le.trans hT0leX)
      have hQleT : Q ≤ T₀ := by
        have hQ5 : Q ≤ x ^ ((1 : ℝ) / 2) :=
          hQhi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        have hx34 : x ^ ((1 : ℝ) / 2) ≤ x ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hT34 : x ^ ((3 : ℝ) / 4) ≤ T₀ := by
          dsimp [T₀]; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos _)]
          calc x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 5) ≤ x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 8) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
            _ ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hPow14 (by positivity)
            _ = x := by rw [← Real.rpow_add hxPos]; norm_num
        linarith
      have h2 : 2 * (u 0 : ℝ) * Real.log x + 2 * Q + 2 * C_M * (u 0 : ℝ) * (Real.log x) ^ 2 ≤
          (4 + 2 * C_M) * T₀ * (Real.log x) ^ 2 := by
        have hlog1 : (1 : ℝ) ≤ Real.log x := by linarith
        have hlogSq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith only [hlog1]
        have hu0Nn : (0 : ℝ) ≤ (u 0 : ℝ) := Nat.cast_nonneg _
        have h1' : 2 * (u 0 : ℝ) * Real.log x ≤ 2 * T₀ * (Real.log x) ^ 2 := by
          nlinarith only [hu0Le, hlogSq, hT0ge3, hlog1, hu0Nn]
        have h2' : 2 * Q ≤ 2 * T₀ * (Real.log x) ^ 2 := by
          nlinarith only [hQleT, hlogSq, hlog1, hT0ge3]
        have h3' : 2 * C_M * (u 0 : ℝ) * (Real.log x) ^ 2 ≤ 2 * C_M * T₀ * (Real.log x) ^ 2 := by
          have : 0 ≤ 2 * C_M * (Real.log x) ^ 2 := by positivity
          nlinarith only [hu0Le, this]
        linarith
      have h3 : Real.log x * ((4 + 2 * C_M) * T₀ * (Real.log x) ^ 2) ≤ (4 + 2 * C_M) * x / (Real.log x) ^ A := by
        have hEq : Real.log x * ((4 + 2 * C_M) * T₀ * (Real.log x) ^ 2) =
            (4 + 2 * C_M) * x / (Real.log x) ^ (A + 2) := by
          dsimp [T₀]
          rw [show A + 5 = (A + 2) + ((3 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_add hlogPos (A + 2) ((3 : ℕ) : ℝ), Real.rpow_natCast]
          field_simp [(Real.rpow_pos_of_pos hlogPos (A + 2)).ne', hlogPos.ne']
        rw [hEq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) hlogPos.le).trans h3
    have hPiece2 : (∑ q ∈ S_Q, ∑ j ∈ Finset.range K, Real.log x *
          |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p|) ≤
        (25 * C_grh + 16) * x / (Real.log x) ^ A :=
      grh_thetaDisc_piece2_le hCgrhPos hGrh hx16 hQ1 hQhi hQleX hlogGe2 hPowEps
        (by rw [hu0]; exact Nat.le_floor hT0ge3) huK huMono hKlePow
    have hPiece3 : (2 / (Real.log x) ^ (A + 5)) *
          (∑ q ∈ S_Q, ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, |apWeightR a q p|) ≤
        (8 + 4 * C_M) * x / (Real.log x) ^ A := by
      have h1 := hSumApIcc ⌊x⌋₊ (Nat.floor_le hxPos.le)
      have h2 : 2 * (⌊x⌋₊ : ℝ) * Real.log x + 2 * Q + 2 * C_M * (⌊x⌋₊ : ℝ) * (Real.log x) ^ 2 ≤
          (4 + 2 * C_M) * x * (Real.log x) ^ 2 := by
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxPos.le
        have hflNn : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
        have hlog1 : (1 : ℝ) ≤ Real.log x := by linarith only [hlogGe2]
        have hlogSq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith only [hlog1]
        have h1' : 2 * (⌊x⌋₊ : ℝ) * Real.log x ≤ 2 * x * (Real.log x) ^ 2 := by
          nlinarith only [hfl, hflNn, hlogSq, hlog1, hxPos]
        have h2' : 2 * Q ≤ 2 * x * (Real.log x) ^ 2 := by
          nlinarith only [hQleX, hlogSq, hlog1, hxPos]
        have h3' : 2 * C_M * (⌊x⌋₊ : ℝ) * (Real.log x) ^ 2 ≤ 2 * C_M * x * (Real.log x) ^ 2 := by
          have hc : 0 ≤ 2 * C_M * (Real.log x) ^ 2 := by positivity
          nlinarith only [hfl, hc]
        linarith only [h1', h2', h3']
      have h3 : (2 / (Real.log x) ^ (A + 5)) * ((4 + 2 * C_M) * x * (Real.log x) ^ 2) ≤
          (8 + 4 * C_M) * x / (Real.log x) ^ A := by
        have hEq : (2 / (Real.log x) ^ (A + 5)) * ((4 + 2 * C_M) * x * (Real.log x) ^ 2) =
            (8 + 4 * C_M) * x / (Real.log x) ^ (A + 3) := by
          rw [show A + 5 = (A + 3) + 2 by ring, Real.rpow_add hlogPos (A + 3) 2, Real.rpow_two]
          field_simp [(Real.rpow_pos_of_pos hlogPos (A + 3)).ne', hlogPos.ne']; ring
        rw [hEq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans h3
    have hComb : (4 + 2 * C_M) * x / (Real.log x) ^ A + (25 * C_grh + 16) * x / (Real.log x) ^ A +
        (8 + 4 * C_M) * x / (Real.log x) ^ A ≤ C_big * x / (Real.log x) ^ A := by
      have hEq : (4 + 2 * C_M) * x / (Real.log x) ^ A + (25 * C_grh + 16) * x / (Real.log x) ^ A +
          (8 + 4 * C_M) * x / (Real.log x) ^ A = (28 + 6 * C_M + 25 * C_grh) * x / (Real.log x) ^ A := by ring
      rw [hEq]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C_big]; linarith) hxPos.le) (by positivity)
    have hEqP2 :
        Real.log x * (∑ i ∈ S_Q, ∑ i_1 ∈ Finset.range K,
          |∑ p ∈ (Finset.Icc (u i_1 + 1) (u (i_1 + 1))).filter Nat.Prime, apWeightR a i p|) =
        ∑ q ∈ S_Q, ∑ j ∈ Finset.range K, Real.log x *
          |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p| := by
      simp only [Finset.mul_sum]
    have hBigRes : (∑ q ∈ S_Q, |thetaDisc a x q|) ≤ C_big * x / (Real.log x) ^ A :=
      hSum3.trans (by
        rw [hEqP2]
        exact (add_le_add (add_le_add hPiece1 hPiece2) hPiece3).trans hComb)
    exact hBigRes.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le)
        (Real.rpow_nonneg hlogPos.le A))
  ·
    have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hLogLe : Real.log x ≤ Real.log X₀ := Real.log_le_log hxPos hxLt.le
    have hEach : ∀ q ∈ S_Q, |thetaDisc a x q| ≤ 2 * X₀ * Real.log X₀ := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      dsimp [thetaDisc]
      calc
        |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p|
            ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, |Real.log (p : ℝ) * apWeightR a q p| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (2 * Real.log X₀) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpI := (Finset.mem_filter.mp hp).1
          have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hpI).1
          have hpX : (p : ℝ) ≤ X₀ := ((Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le hxPos.le)).trans hxLt.le
          have hlogP : |Real.log (p : ℝ)| ≤ Real.log X₀ := by
            rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp1))]
            exact Real.log_le_log (by exact_mod_cast hp1) hpX
          have hap : |apWeightR a q p| ≤ 2 := by
            have h1 := norm_apWeightC_le a q p
            have h2 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
            have h3 : (if (q : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
            have h4 : |apWeightR a q p| ≤ (if (q : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) + (1 : ℝ) / (q.totient : ℝ) := by
              simpa [apWeightC, Complex.norm_real, Real.norm_eq_abs] using h1
            linarith
          rw [abs_mul]
          calc
            |Real.log (p : ℝ)| * |apWeightR a q p| ≤ Real.log X₀ * 2 :=
              mul_le_mul hlogP hap (abs_nonneg _) hLogX0pos.le
            _ = 2 * Real.log X₀ := mul_comm _ _
        _ ≤ (⌊x⌋₊ : ℝ) * (2 * Real.log X₀) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card ≤ ⌊x⌋₊ :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc])
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
        _ ≤ X₀ * (2 * Real.log X₀) := mul_le_mul_of_nonneg_right ((Nat.floor_le hxPos.le).trans hxLt.le) (by positivity)
        _ = 2 * X₀ * Real.log X₀ := by ring
    have hSQcard : (S_Q.card : ℝ) ≤ X₀ := by
      have hc : S_Q.card ≤ ⌊Q⌋₊ :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc])
      exact ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))).trans (hQleX.trans hxLt.le)
    have hPowLe : (Real.log x) ^ A ≤ (Real.log X₀) ^ A := Real.rpow_le_rpow hlogPos.le hLogLe hA0.le
    calc
      (∑ q ∈ S_Q, |thetaDisc a x q|) ≤ (S_Q.card : ℝ) * (2 * X₀ * Real.log X₀) := by
        simpa using Finset.sum_le_sum hEach
      _ ≤ X₀ * (2 * X₀ * Real.log X₀) := mul_le_mul_of_nonneg_right hSQcard (by positivity)
      _ ≤ (2 * X₀ ^ 2 * Real.log X₀ + 1) * x := by
        have hnn : 0 ≤ 2 * X₀ ^ 2 * Real.log X₀ := by positivity
        nlinarith only [hx16, hnn]
      _ ≤ C_small * x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
        dsimp [C_small]
        have hEq : (2 * X₀ ^ 2 * Real.log X₀ + 1) * (Real.log X₀) ^ A * x =
            (2 * X₀ ^ 2 * Real.log X₀ + 1) * x * (Real.log X₀) ^ A := by ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hPowLe (by positivity)
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hxPos.le) (by positivity)




lemma maynardModuliRegion_bounds {x ε Q₁ Q₂ : ℝ} (hx : 3 ≤ x) (hε : 0 < ε)
    (hReg : MaynardModuliRegion x ε Q₁ Q₂) :
    ε < (1 : ℝ) / 100 ∧
    Q₁ * Q₂ < x ^ ((11 : ℝ) / 21) ∧
    Q₁ < x ^ ((1 : ℝ) / 2 - 25 * ε) ∧
    Q₂ < x ^ ((1 : ℝ) / 2 - 25 * ε) ∧
    Q₁ ≤ x ∧ Q₂ ≤ x := by
  obtain ⟨hQ1, hQ2, hC1, hC2, hC3⟩ := hReg
  have hxPos : 0 < x := by linarith
  have hxGt1 : 1 < x := by linarith
  have hEpsLt : ε < (1 : ℝ) / 100 := by
    by_contra hge
    have hExp : 1 - 100 * ε ≤ 0 := by linarith
    have hPow : x ^ (1 - 100 * ε) ≤ 1 := by
      calc x ^ (1 - 100 * ε) ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxGt1.le hExp
        _ = 1 := Real.rpow_zero x
    have hOneLe : 1 ≤ Q₁ * Q₂ ^ 2 := by nlinarith
    linarith
  have hProd : Q₁ * Q₂ < x ^ ((11 : ℝ) / 21) := by
    have h21 : (Q₁ * Q₂) ^ 21 < (x ^ ((11 : ℝ) / 21)) ^ 21 := by
      have hMul : (Q₁ * Q₂) ^ 21 = (Q₁ * Q₂ ^ 2) * (Q₁ ^ 20 * Q₂ ^ 19) := by ring
      have hRhs : (x ^ ((11 : ℝ) / 21)) ^ 21 = x ^ (11 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; norm_num
      rw [hMul, hRhs]
      calc
        (Q₁ * Q₂ ^ 2) * (Q₁ ^ 20 * Q₂ ^ 19)
            < x ^ (1 - 100 * ε) * x ^ (10 - 100 * ε) :=
          mul_lt_mul'' hC1 hC3 (by positivity) (by positivity)
        _ = x ^ (11 - 200 * ε) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ ≤ x ^ (11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxGt1.le (by linarith)
    exact lt_of_pow_lt_pow_left₀ 21 (Real.rpow_nonneg hxPos.le _) h21
  have hQ2lt : Q₂ < x ^ ((1 : ℝ) / 2 - 25 * ε) := by
    have hSq : Q₂ ^ 2 < (x ^ ((1 : ℝ) / 2 - 25 * ε)) ^ 2 := by
      have hRhs : (x ^ ((1 : ℝ) / 2 - 25 * ε)) ^ 2 = x ^ (1 - 50 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; ring
      rw [hRhs]
      calc
        Q₂ ^ 2 ≤ Q₁ * Q₂ ^ 2 := by nlinarith
        _ < x ^ (1 - 100 * ε) := hC1
        _ ≤ x ^ (1 - 50 * ε) := Real.rpow_le_rpow_of_exponent_le hxGt1.le (by linarith)
    exact lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg hxPos.le _) hSq
  have hQ1lt : Q₁ < x ^ ((1 : ℝ) / 2 - 25 * ε) := by
    have h12 : Q₁ ^ 12 < (x ^ ((1 : ℝ) / 2 - 25 * ε)) ^ 12 := by
      have hRhs : (x ^ ((1 : ℝ) / 2 - 25 * ε)) ^ 12 = x ^ (6 - 300 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; ring
      rw [hRhs]
      have hQ2p : (1 : ℝ) ≤ Q₂ ^ 7 := one_le_pow₀ hQ2
      calc
        Q₁ ^ 12 ≤ Q₁ ^ 12 * Q₂ ^ 7 := by nlinarith [pow_nonneg (show 0 ≤ Q₁ by linarith) 12]
        _ < x ^ (4 - 100 * ε) := hC2
        _ ≤ x ^ (6 - 300 * ε) := Real.rpow_le_rpow_of_exponent_le hxGt1.le (by linarith)
    exact lt_of_pow_lt_pow_left₀ 12 (Real.rpow_nonneg hxPos.le _) h12
  have hPowLeX : x ^ ((1 : ℝ) / 2 - 25 * ε) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hxGt1.le (show (1 : ℝ) / 2 - 25 * ε ≤ 1 by linarith)
  exact ⟨hEpsLt, hProd, hQ1lt, hQ2lt, hQ1lt.le.trans hPowLeX, hQ2lt.le.trans hPowLeX⟩


lemma maynardModuliRegion_mono {x ε Q₁ Q₂ Q₁' Q₂' : ℝ}
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (h1lo : 1 ≤ Q₁') (h1hi : Q₁' ≤ Q₁) (h2lo : 1 ≤ Q₂') (h2hi : Q₂' ≤ Q₂) :
    MaynardModuliRegion x ε Q₁' Q₂' := by
  obtain ⟨_, _, hC1, hC2, hC3⟩ := hReg
  refine ⟨h1lo, h2lo, ?_, ?_, ?_⟩
  · exact (mul_le_mul h1hi (pow_le_pow_left₀ (by linarith) h2hi 2) (by positivity) (by linarith)).trans_lt hC1
  · exact (mul_le_mul (pow_le_pow_left₀ (by linarith) h1hi 12) (pow_le_pow_left₀ (by linarith) h2hi 7)
      (by positivity) (by positivity)).trans_lt hC2
  · exact (mul_le_mul (pow_le_pow_left₀ (by linarith) h1hi 20) (pow_le_pow_left₀ (by linarith) h2hi 19)
      (by positivity) (by positivity)).trans_lt hC3


lemma maynardModuliRegion_scale_down {x y ε B Q₁ Q₂ : ℝ}
    (hx16 : 16 ≤ x) (hε : 0 < ε) (hB : 0 < B)
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hLogPow : (Real.log x) ^ (10 * B) ≤ x ^ (50 * ε))
    (hyLo : x / (Real.log x) ^ B ≤ y) :
    MaynardModuliRegion y (ε / 2) Q₁ Q₂ := by
  have hEpsLt : ε < (1 : ℝ) / 100 := (maynardModuliRegion_bounds (by linarith) hε hReg).1
  obtain ⟨hQ1, hQ2, hC1, hC2, hC3⟩ := hReg
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe1 : 1 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hStep : ∀ c : ℝ, 1 ≤ c → c ≤ 10 → x ^ (c - 100 * ε) ≤ y ^ (c - 100 * (ε / 2)) := by
    intro c hc1 hc10
    have hcExpPos : 0 ≤ c - 50 * ε := by linarith
    have hcExpLe10 : c - 50 * ε ≤ 10 := by linarith
    have hDen : ((Real.log x) ^ B) ^ (c - 50 * ε) ≤ x ^ (50 * ε) := by
      rw [← Real.rpow_mul hlogPos.le]
      exact (Real.rpow_le_rpow_of_exponent_le hlogGe1 (by nlinarith)).trans hLogPow
    have hEqL : x ^ (c - 100 * ε) = x ^ (c - 50 * ε) / x ^ (50 * ε) := by
      rw [← Real.rpow_sub hxPos]; congr 1; ring
    have hEqR : (x / (Real.log x) ^ B) ^ (c - 50 * ε) =
        x ^ (c - 50 * ε) / ((Real.log x) ^ B) ^ (c - 50 * ε) :=
      Real.div_rpow hxPos.le (Real.rpow_nonneg hlogPos.le B) _
    have hCe : c - 100 * (ε / 2) = c - 50 * ε := by ring
    rw [hCe, hEqL]
    calc
      x ^ (c - 50 * ε) / x ^ (50 * ε)
          ≤ x ^ (c - 50 * ε) / ((Real.log x) ^ B) ^ (c - 50 * ε) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hxPos.le _) (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hlogPos B) _) hDen
      _ = (x / (Real.log x) ^ B) ^ (c - 50 * ε) := hEqR.symm
      _ ≤ y ^ (c - 50 * ε) := Real.rpow_le_rpow (by positivity) hyLo hcExpPos
  exact ⟨hQ1, hQ2, hC1.trans_le (hStep 1 (by norm_num) (by norm_num)),
    hC2.trans_le (hStep 4 (by norm_num) (by norm_num)),
    hC3.trans_le (hStep 10 (by norm_num) (by norm_num))⟩



private lemma sum_abs_apWeightR_q1q2_Icc_le (a : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ) (M : ℕ), x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        (M : ℝ) ≤ x →
        ∑ q₁ ∈ (Finset.Icc 1 ⌊Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (Finset.Icc 1 ⌊Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| ≤
          C * (x ^ ((3 : ℝ) / 4) + ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4) := by
  obtain ⟨C_M, hCMpos, N₀, _hN03, hMert⟩ := inv_totient_le_mertens_log
  let x₀ : ℝ := max 16 (max ((N₀ : ℝ) + 4) ((a.natAbs : ℝ) + 4))
  let C : ℝ := 1 + 162 + 4 * C_M ^ 2
  refine ⟨C, by positivity, x₀, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ M hx hQ1 hQ2 hQprod hMleX
  have hx16 : 16 ≤ x := (le_max_left 16 _).trans hx
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  let S₁ := (Finset.Icc 1 ⌊Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  let S₂ := (Finset.Icc 1 ⌊Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  let Pset := (Finset.Icc 1 M).filter Nat.Prime
  have hEachQ : ∀ q₁ ∈ S₁, ∀ q₂ ∈ S₂,
      (∑ p ∈ Pset, |apWeightR a (q₁ * q₂) p|) ≤
      (∑ p ∈ Pset, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) +
      ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * (M : ℝ) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).1
    have hq2_1 : 1 ≤ q₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1).1
    have hPhiMul : (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ) ≤
        ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) := by
      have hsup : q₁.totient * q₂.totient ≤ (q₁ * q₂).totient := Nat.totient_super_multiplicative q₁ q₂
      have hp1 : (0 : ℝ) < (q₁.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hp2 : (0 : ℝ) < (q₂.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (mul_pos hp1 hp2) (by exact_mod_cast hsup)
    have hPcard : (Pset.card : ℝ) ≤ (M : ℝ) := by
      have hc : Pset.card ≤ M := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc])
      exact_mod_cast hc
    calc
      (∑ p ∈ Pset, |apWeightR a (q₁ * q₂) p|)
          ≤ ∑ p ∈ Pset, ((if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) +
              ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ))) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h1 : |apWeightR a (q₁ * q₂) p| ≤
            (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) +
            (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ) := by
          simpa [apWeightC, Complex.norm_real, Real.norm_eq_abs] using norm_apWeightC_le a (q₁ * q₂) p
        linarith
      _ = (∑ p ∈ Pset, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) +
          (Pset.card : ℝ) * (((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ p ∈ Pset, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) +
          ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * (M : ℝ) := by
        have := mul_le_mul_of_nonneg_right hPcard
          (show 0 ≤ ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) by positivity)
        linarith
  have hMain := Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2
  simp_rw [Finset.sum_add_distrib] at hMain

  have hPartA :
      (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, ∑ p ∈ Pset, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) ≤
      x ^ ((3 : ℝ) / 4) + 162 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by
    have hSwap : (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, ∑ p ∈ Pset, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) =
        ∑ p ∈ Pset, ∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0 := by
      calc
        _ = ∑ q₁ ∈ S₁, ∑ p ∈ Pset, ∑ q₂ ∈ S₂, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hSwap]
    have hEachP : ∀ p ∈ Pset,
        (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) ≤
        (if (p : ℤ) = a then x ^ ((3 : ℝ) / 4) else 0) +
        (if (p : ℤ) ≠ a then ((((p : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) else 0) := by
      intro p _
      by_cases hpa : (p : ℤ) = a
      · simp [hpa]
        have hc1 : (S₁.card : ℝ) ≤ Q₁ :=
          (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc]))).trans
            (Nat.floor_le (by linarith))
        have hc2 : (S₂.card : ℝ) ≤ Q₂ :=
          (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc]))).trans
            (Nat.floor_le (by linarith))
        exact (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by linarith)).trans hQprod
      · simp only [hpa, ne_eq, not_false_eq_true, ↓reduceIte, zero_add]
        let m : ℕ := ((p : ℤ) - a).natAbs
        have hm0 : m ≠ 0 := by dsimp [m]; omega
        have hSub : (S₁ ×ˢ S₂).filter (fun qq => ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((p : ℤ) - a)) ⊆
            m.divisors ×ˢ m.divisors := by
          intro qq hqq
          have hdvdM : qq.1 * qq.2 ∣ m := Int.natCast_dvd.mp (Finset.mem_filter.mp hqq).2
          exact Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right qq.1 qq.2).trans hdvdM, hm0⟩,
             Nat.mem_divisors.mpr ⟨(dvd_mul_left qq.2 qq.1).trans hdvdM, hm0⟩⟩
        calc
          _ = ∑ qq ∈ S₁ ×ˢ S₂, if ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0 := by
            rw [Finset.sum_product]
          _ = (((S₁ ×ˢ S₂).filter (fun qq => ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) := by
            rw [← Finset.sum_filter]; simp
          _ ≤ ((m.divisors ×ˢ m.divisors).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hSub)
          _ = ((m.divisors.card : ℝ) ^ 2) := by rw [Finset.card_product, Nat.cast_mul, sq]
    have hSp := (Finset.sum_le_sum hEachP).trans_eq Finset.sum_add_distrib
    have hA1 : (∑ p ∈ Pset, if (p : ℤ) = a then x ^ ((3 : ℝ) / 4) else 0) ≤ x ^ ((3 : ℝ) / 4) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Pset.filter (fun p : ℕ => (p : ℤ) = a)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun p₁ h1 p₂ h2 => ?_
        have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
      have h1 : ((Pset.filter (fun p : ℕ => (p : ℤ) = a)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      calc _ ≤ 1 * x ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = x ^ ((3 : ℝ) / 4) := one_mul _
    have hA2 : (∑ p ∈ Pset, if (p : ℤ) ≠ a then ((((p : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) else 0) ≤
        162 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by
      rw [← Finset.sum_filter]
      let Pne := Pset.filter (fun p : ℕ => (p : ℤ) ≠ a)
      let Y : ℕ := M + a.natAbs + 1
      have hY1 : 1 ≤ Y := by dsimp [Y]; omega
      have hYle : (Y : ℝ) ≤ 3 * x := by
        have haLe : (a.natAbs : ℝ) ≤ x := by
          have : (a.natAbs : ℝ) + 4 ≤ x := (le_max_right _ _).trans ((le_max_right 16 _).trans hx)
          linarith
        dsimp [Y]; push_cast; linarith
      have h2to1 : (∑ p ∈ Pne, ((((p : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ≤
          2 * ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 2) := by
        let Spos := Pne.filter (fun p : ℕ => a < (p : ℤ))
        let Sneg := Pne.filter (fun p : ℕ => ¬ a < (p : ℤ))
        have hSplit := (Finset.sum_filter_add_sum_filter_not Pne (fun p : ℕ => a < (p : ℤ))
          (fun p => ((((p : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))).symm
        have hSide : ∀ S : Finset ℕ, S ⊆ Pne →
            Set.InjOn (fun p : ℕ => ((p : ℤ) - a).natAbs) (S : Set ℕ) →
            (∑ p ∈ S, ((((p : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ≤
            ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 2) := by
          intro S hSsub hInj
          have hImg : S.image (fun p : ℕ => ((p : ℤ) - a).natAbs) ⊆ Finset.Icc 1 Y := by
            intro m hm
            obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hm
            have hpP := (Finset.mem_filter.mp (hSsub hpS)).1
            have hne := (Finset.mem_filter.mp (hSsub hpS)).2
            have hpM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
            refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
            dsimp [Y]; omega
          rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 2))
            (fun x hx y hy h => hInj hx hy h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
        have hP := hSide Spos (Finset.filter_subset _ _) (fun p₁ h1 p₂ h2 heq => by
          dsimp only at heq
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
        have hN' := hSide Sneg (Finset.filter_subset _ _) (fun p₁ h1 p₂ h2 heq => by
          dsimp only at heq
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega)
        linarith
      have hYbd := sum_divisors_pow_le_log 2 hY1
      have hLogY : Real.log (Y : ℝ) ≤ 2 * Real.log x := by
        have hle : (Y : ℝ) ≤ x ^ 2 := by nlinarith [hYle, hx16]
        calc Real.log (Y : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) hle
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      have hlogNn : 0 ≤ Real.log (Y : ℝ) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY1)
        linarith
      have hpow := pow_le_pow_left₀ hlogNn (show Real.log (Y : ℝ) + 1 ≤ 3 * Real.log x by linarith) 4
      calc
        _ ≤ 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 4) :=
          h2to1.trans (mul_le_mul_of_nonneg_left (by simpa using hYbd) (by norm_num))
        _ ≤ 2 * ((Y : ℝ) * (3 * Real.log x) ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg Y)) (by norm_num)
        _ = 162 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by dsimp [Y]; push_cast; ring
    linarith [hSp, hA1, hA2]

  have hPartB :
      (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂,
        ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * (M : ℝ)) ≤
      4 * C_M ^ 2 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by
    have hInvPhiSum : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
        (∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), (1 : ℝ) / (Nat.totient q : ℝ)) ≤
        2 * C_M * (Real.log x) ^ 2 := by
      intro Q _ hQleX
      let N := ⌊x⌋₊
      have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
      have hN0Le : N₀ ≤ N := Nat.le_floor (by
        have : (N₀ : ℝ) + 4 ≤ x := (le_max_left _ _).trans ((le_max_right 16 _).trans hx)
        linarith)
      have hSubN : (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 N :=
        (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_right (Nat.floor_mono hQleX))
      have hlogN : Real.log (N : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le hxPos.le)
      have hHarm : (∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ)) ≤ 2 * Real.log x :=
        (harmonic_le_log_add_one hN1).trans (by linarith)
      calc
        _ ≤ ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubN (fun _ _ _ => by positivity)
        _ ≤ ∑ q ∈ Finset.Icc 1 N, (C_M * Real.log x) * ((1 : ℝ) / (q : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hq
          rw [mul_one_div]
          exact (hMert N q hN0Le hq1 hqN).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogN hCMpos.le) (Nat.cast_nonneg q))
        _ = (C_M * Real.log x) * ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (C_M * Real.log x) * (2 * Real.log x) := mul_le_mul_of_nonneg_left hHarm (by positivity)
        _ = 2 * C_M * (Real.log x) ^ 2 := by ring
    have hx34 : x ^ ((3 : ℝ) / 4) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    have hS1 := hInvPhiSum Q₁ hQ1 (by nlinarith [hQ1, hQ2, hQprod, hx34])
    have hS2 := hInvPhiSum Q₂ hQ2 (by nlinarith [hQ1, hQ2, hQprod, hx34])
    have hFact :
        (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂,
          ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * (M : ℝ)) =
        (∑ q₁ ∈ S₁, (1 : ℝ) / (Nat.totient q₁ : ℝ)) *
        (∑ q₂ ∈ S₂, (1 : ℝ) / (Nat.totient q₂ : ℝ)) * (M : ℝ) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
    rw [hFact]
    calc
      _ ≤ (2 * C_M * (Real.log x) ^ 2) * (2 * C_M * (Real.log x) ^ 2) * (M : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hS1 hS2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
          (Nat.cast_nonneg M)
      _ = 4 * C_M ^ 2 * (M : ℝ) * (Real.log x) ^ 4 := by ring
      _ ≤ 4 * C_M ^ 2 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by
        have hMle : (M : ℝ) ≤ (M : ℝ) + (a.natAbs : ℝ) + 1 := by
          linarith [(Nat.cast_nonneg a.natAbs : (0 : ℝ) ≤ (a.natAbs : ℝ))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by positivity)) (by positivity)
  have hComb :
      x ^ ((3 : ℝ) / 4) + 162 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 +
      4 * C_M ^ 2 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 ≤
      C * (x ^ ((3 : ℝ) / 4) + ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4) := by
    have hnn1 : 0 ≤ x ^ ((3 : ℝ) / 4) := by positivity
    have hnn2 : 0 ≤ ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by positivity
    dsimp [C]; nlinarith
  linarith [hMain, hPartA, hPartB, hComb]



private lemma thetaDisc_single_dyadic_y_le
    {a : ℤ} {ε A C_p x y Q₁ Q₂ : ℝ}
    (hA0 : 0 < A) (hCpPos : 0 < C_p)
    (hx16 : 16 ≤ x) (hy16 : 16 ≤ y) (hyLeX : y ≤ x)
    (hLogY : (1 / 2) * Real.log x ≤ Real.log y)
    (_hRegY : MaynardModuliRegion y (ε / 2) Q₁ Q₂)
    (hPrimeAt : ∀ L U : ℕ, ⌊y / 2⌋₊ ≤ L → U ≤ ⌊y⌋₊ →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a (q₁ * q₂) p| ≤
        C_p * y / (Real.log y) ^ (2 * A + 20)) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        |∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a (q₁ * q₂) p| ≤
      (C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (A + 9) +
      (4 / (Real.log x) ^ (A + 10)) *
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
  have hxPos : 0 < x := by linarith
  have hyPos : 0 < y := by linarith
  have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogYpos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogXge2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  let K : ℕ := ⌊(Real.log x) ^ (A + 10)⌋₊
  have hKge2 : 2 ≤ K := by
    apply Nat.le_floor
    exact (show (2 : ℝ) ≤ Real.log x by linarith).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (1 : ℝ) ≤ A + 10 by linarith))
  have hK1 : 1 ≤ K := by omega
  have hKRpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hKlePow : (K : ℝ) ≤ (Real.log x) ^ (A + 10) := Nat.floor_le (by positivity)
  have hKgeHalf : (1 / 2) * (Real.log x) ^ (A + 10) ≤ (K : ℝ) := by
    have h1 : (Real.log x) ^ (A + 10) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKge2
    linarith
  let t : ℕ → ℝ := fun j => y / 2 + (j : ℝ) * (y / 2) / (K : ℝ)
  let u : ℕ → ℕ := fun j => ⌊t j⌋₊
  have hu0 : u 0 = ⌊y / 2⌋₊ := by dsimp [u, t]; simp
  have huK : u K = ⌊y⌋₊ := by
    dsimp [u, t]; rw [mul_div_cancel_left₀ _ hKRpos.ne']; congr 1; ring
  have huMono : Monotone u := fun i j hij => Nat.floor_mono (by
    dsimp [t]
    have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have := mul_le_mul_of_nonneg_right hijR (div_nonneg (show 0 ≤ y / 2 by linarith) hKRpos.le)
    linarith [show (i : ℝ) * (y / 2) / (K : ℝ) = (i : ℝ) * ((y / 2) / (K : ℝ)) by ring,
      show (j : ℝ) * (y / 2) / (K : ℝ) = (j : ℝ) * ((y / 2) / (K : ℝ)) by ring])
  have hLogDiff : ∀ j ∈ Finset.range K, ∀ p ∈ Finset.Ioc (u j) (u (j + 1)),
      0 ≤ Real.log (p : ℝ) - Real.log (t j) ∧
      Real.log (p : ℝ) - Real.log (t j) ≤ 4 / (Real.log x) ^ (A + 10) := by
    intro j _ p hp
    have htjLo : y / 2 ≤ t j := by
      dsimp [t]
      have hnn : 0 ≤ (j : ℝ) * (y / 2) / (K : ℝ) := by positivity
      linarith
    have htj1Lo : y / 2 ≤ t (j + 1) := by
      dsimp [t]
      have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * (y / 2) / (K : ℝ) := by positivity
      linarith
    have hpGt : t j < (p : ℝ) := by
      have h1 : (u j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp).1
      linarith [Nat.lt_floor_add_one (t j)]
    have hpLe : (p : ℝ) ≤ t (j + 1) := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp).2).trans (Nat.floor_le (by linarith))
    constructor
    · linarith [Real.log_le_log (by linarith) hpGt.le]
    · have h1 : Real.log (p : ℝ) - Real.log (t j) ≤ Real.log (t (j + 1) / t j) := by
        rw [Real.log_div (by linarith) (by linarith)]
        linarith [Real.log_le_log (by linarith) hpLe]
      have h2 : Real.log (t (j + 1) / t j) ≤ t (j + 1) / t j - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h3 : t (j + 1) / t j - 1 = (y / 2) / ((K : ℝ) * t j) := by
        have htjPos : (0 : ℝ) < t j := by linarith
        dsimp [t]; push_cast
        field_simp [htjPos.ne', hKRpos.ne']; ring
      have h4 : (y / 2) / ((K : ℝ) * t j) ≤ 1 / (K : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hKRpos, one_mul]
        nlinarith [htjLo, hKRpos]
      have h5 : 1 / (K : ℝ) ≤ 2 / (Real.log x) ^ (A + 10) := by
        rw [div_le_div_iff₀ hKRpos (Real.rpow_pos_of_pos hlogXpos _), one_mul]
        linarith [hKgeHalf]
      have h6 : 2 / (Real.log x) ^ (A + 10) ≤ 4 / (Real.log x) ^ (A + 10) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
  have hPointQ : ∀ q : ℕ,
      |∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p| ≤
      (∑ j ∈ Finset.range K, Real.log x *
        |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p|) +
      (4 / (Real.log x) ^ (A + 10)) *
        ∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, |apWeightR a q p| := by
    intro q
    have hTel : ∀ f : ℕ → ℝ,
        (∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, f p) =
        ∑ j ∈ Finset.range K, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, f p := by
      intro f
      rw [← hu0, ← huK]
      suffices ∀ m : ℕ, (∑ p ∈ (Finset.Ioc (u 0) (u m)).filter Nat.Prime, f p) =
          ∑ j ∈ Finset.range m, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, f p from this K
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hU : Finset.Ioc (u 0) (u (m + 1)) = Finset.Ioc (u 0) (u m) ∪ Finset.Ioc (u m) (u (m + 1)) :=
          (Finset.Ioc_union_Ioc_eq_Ioc (huMono (Nat.zero_le m)) (huMono (Nat.le_succ m))).symm
        have hD : Disjoint (Finset.Ioc (u 0) (u m)) (Finset.Ioc (u m) (u (m + 1))) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
        rw [hU, Finset.filter_union, Finset.sum_union (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hTel (fun p => Real.log (p : ℝ) * apWeightR a q p)]
    have hEachJ : ∀ j ∈ Finset.range K,
        |∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p| ≤
        Real.log x * |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p| +
        (4 / (Real.log x) ^ (A + 10)) *
          ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p| := by
      intro j hj
      have hEq : (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) =
          Real.log (t j) * (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, apWeightR a q p) +
          ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime,
            (Real.log (p : ℝ) - Real.log (t j)) * apWeightR a q p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hEq]
      have hIocEq : Finset.Ioc (u j) (u (j + 1)) = Finset.Icc (u j + 1) (u (j + 1)) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      have htjLo : y / 2 ≤ t j := by
        dsimp [t]
        have hnn : 0 ≤ (j : ℝ) * (y / 2) / (K : ℝ) := by positivity
        linarith
      have htjHi : t j ≤ x := by
        have hjLe : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        dsimp [t]
        have h1 : (j : ℝ) * (y / 2) / (K : ℝ) ≤ (K : ℝ) * (y / 2) / (K : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjLe (by linarith)) hKRpos.le
        rw [mul_div_cancel_left₀ _ hKRpos.ne'] at h1
        linarith
      have hlogTj : |Real.log (t j)| ≤ Real.log x := by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by linarith) htjHi
      have h1 : |Real.log (t j) * ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, apWeightR a q p| ≤
          Real.log x * |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p| := by
        rw [abs_mul, hIocEq]; exact mul_le_mul_of_nonneg_right hlogTj (abs_nonneg _)
      have h2 : |∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime,
            (Real.log (p : ℝ) - Real.log (t j)) * apWeightR a q p| ≤
          (4 / (Real.log x) ^ (A + 10)) * ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p| := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        rw [abs_mul]
        obtain ⟨h0, hhi⟩ := hLogDiff j hj p (Finset.mem_filter.mp hp).1
        rw [abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_right hhi (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hSumJ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hEachJ)
    rw [Finset.sum_add_distrib] at hSumJ
    have hPull2 :
        (∑ j ∈ Finset.range K, (4 / (Real.log x) ^ (A + 10)) *
          ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p|) =
        (4 / (Real.log x) ^ (A + 10)) *
          ∑ j ∈ Finset.range K, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p| :=
      (Finset.mul_sum _ _ _).symm
    have hTelAbs := hTel (fun p => |apWeightR a q p|)
    linarith [hSumJ, hPull2, show (4 / (Real.log x) ^ (A + 10)) *
        (∑ j ∈ Finset.range K, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p|) =
      (4 / (Real.log x) ^ (A + 10)) *
        (∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, |apWeightR a q p|) by rw [← hTelAbs]]

  let SQ1 := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  let SQ2 := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  have hSumQ := Finset.sum_le_sum fun q₁ (_ : q₁ ∈ SQ1) => Finset.sum_le_sum fun q₂ (_ : q₂ ∈ SQ2) => hPointQ (q₁ * q₂)
  simp_rw [Finset.sum_add_distrib] at hSumQ
  have hPullErr :
      (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, (4 / (Real.log x) ^ (A + 10)) *
        ∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) =
      (4 / (Real.log x) ^ (A + 10)) *
        ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          ∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
    simp_rw [← Finset.mul_sum]
  have hSwapMain :
      (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ j ∈ Finset.range K, Real.log x *
        |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p|) =
      ∑ j ∈ Finset.range K, Real.log x *
        (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p|) := by
    calc
      _ = ∑ q₁ ∈ SQ1, ∑ j ∈ Finset.range K, ∑ q₂ ∈ SQ2, Real.log x *
            |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p| :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range K, ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, Real.log x *
            |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p| :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp_rw [← Finset.mul_sum]
  have hMainTerm :
      (∑ j ∈ Finset.range K, Real.log x *
        (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p|)) ≤
      (C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (A + 9) := by
    have hDen : ((1 : ℝ) / 2) ^ (2 * A + 20) * (Real.log x) ^ (2 * A + 20) ≤ (Real.log y) ^ (2 * A + 20) := by
      rw [← Real.mul_rpow (by norm_num) hlogXpos.le]
      exact Real.rpow_le_rpow (by positivity) hLogY (by linarith)
    have hEachJ : ∀ j ∈ Finset.range K,
        Real.log x * (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p|) ≤
        Real.log x * ((C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20)) := by
      intro j hj
      have hLo : ⌊y / 2⌋₊ ≤ u j + 1 := by rw [← hu0]; have := huMono (Nat.zero_le j); omega
      have hHi : u (j + 1) ≤ ⌊y⌋₊ := by rw [← huK]; exact huMono (Finset.mem_range.mp hj)
      have hP := hPrimeAt (u j + 1) (u (j + 1)) hLo hHi
      have hP2 : C_p * y / (Real.log y) ^ (2 * A + 20) ≤
          (C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20) := by
        have h1 : C_p * y / (Real.log y) ^ (2 * A + 20) ≤
            C_p * y / (((1 : ℝ) / 2) ^ (2 * A + 20) * (Real.log x) ^ (2 * A + 20)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
        have hEq : C_p * y / (((1 : ℝ) / 2) ^ (2 * A + 20) * (Real.log x) ^ (2 * A + 20)) =
            (C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20) := by
          have hInv : ((1 : ℝ) / 2) ^ (2 * A + 20) = ((2 : ℝ) ^ (2 * A + 20))⁻¹ := by
            rw [one_div, Real.inv_rpow (by norm_num)]
          rw [hInv]
          field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
            (Real.rpow_pos_of_pos hlogXpos _).ne']
        linarith
      exact mul_le_mul_of_nonneg_left (hP.trans hP2) hlogXpos.le
    calc
      _ ≤ ∑ _j ∈ Finset.range K,
            Real.log x * ((C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20)) :=
        Finset.sum_le_sum hEachJ
      _ = (K : ℝ) * (Real.log x * ((C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20))) := by simp
      _ ≤ (Real.log x) ^ (A + 10) *
            (Real.log x * ((C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20))) :=
        mul_le_mul_of_nonneg_right hKlePow (by positivity)
      _ = (C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (A + 9) := by
        have hPow : (Real.log x) ^ (2 * A + 20) =
            (Real.log x) ^ (A + 10) * Real.log x * (Real.log x) ^ (A + 9) := by
          rw [show (2 * A + 20 : ℝ) = (A + 10) + 1 + (A + 9) by ring,
            Real.rpow_add hlogXpos, Real.rpow_add hlogXpos, Real.rpow_one]
        rw [hPow]
        field_simp [(Real.rpow_pos_of_pos hlogXpos (A + 10)).ne', hlogXpos.ne',
          (Real.rpow_pos_of_pos hlogXpos (A + 9)).ne']
  rw [hSwapMain, hPullErr] at hSumQ
  linarith [hSumQ, hMainTerm]


lemma thetaDisc_dyadic_q1q2_of_prime_interval
    (hPrime : Theorem11PrimeIntervalHyp)
    (a : ℤ) (ha : a ≠ 0) (ε A : ℝ) (hε0 : 0 < ε) (hA0 : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ), x₀ ≤ x → MaynardModuliRegion x ε Q₁ Q₂ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            |thetaDisc a x (q₁ * q₂)| ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C_p, hCpPos, hP⟩ := hPrime a ha (ε / 2) (2 * A + 20) (by linarith) (by linarith)
  obtain ⟨C_tv, hCtvPos, x_tv, _hx_tv, hTV⟩ := sum_abs_apWeightR_q1q2_Icc_le a
  have hEv : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (10 * (A + 10)) ≤ x ^ (50 * ε) ∧
      (Real.log x) ^ (A + 10) ≤ x ^ ((1 : ℝ) / 2) ∧
      (Real.log x) ^ (A + 10) ≤ x ^ ((1 : ℝ) / 4) ∧
      4 * x ^ ((11 : ℝ) / 21) ≤ x ^ ((3 : ℝ) / 4) ∧
      max x_tv (max (16 * 16 : ℝ) (((a.natAbs : ℝ) + 1) ^ 2 + 16)) ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (10 * (A + 10)) ≤ x ^ (50 * ε) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (10 * (A + 10)) (by positivity : (0 : ℝ) < 50 * ε)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
    have h2 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (A + 10) ≤ x ^ ((1 : ℝ) / 2) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 10) (by norm_num : (0 : ℝ) < 1 / 2)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
    have h3 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (A + 10) ≤ x ^ ((1 : ℝ) / 4) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 10) (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
    have h4 : ∀ᶠ x : ℝ in atTop, 4 * x ^ ((11 : ℝ) / 21) ≤ x ^ ((3 : ℝ) / 4) := by
      filter_upwards [eventually_ge_atTop ((4 : ℝ) ^ (5 : ℝ))] with x hx
      have hxPos : 0 < x := by positivity
      have h4le : (4 : ℝ) ≤ x ^ ((19 : ℝ) / 84) := by
        have h1' : (4 : ℝ) = ((4 : ℝ) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        have h2' : ((4 : ℝ) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 5) :=
          Real.rpow_le_rpow (by positivity) hx (by norm_num)
        have h3' : x ^ ((1 : ℝ) / 5) ≤ x ^ ((19 : ℝ) / 84) :=
          Real.rpow_le_rpow_of_exponent_le (by
            have : (1 : ℝ) ≤ (4 : ℝ) ^ (5 : ℝ) := by norm_num
            linarith) (by norm_num)
        linarith
      calc 4 * x ^ ((11 : ℝ) / 21) ≤ x ^ ((19 : ℝ) / 84) * x ^ ((11 : ℝ) / 21) :=
            mul_le_mul_of_nonneg_right h4le (by positivity)
        _ = x ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hxPos]; norm_num
    filter_upwards [h1, h2, h3, h4,
      eventually_ge_atTop (max x_tv (max (16 * 16 : ℝ) (((a.natAbs : ℝ) + 1) ^ 2 + 16)))] with x a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max 16 x₁
  let C : ℝ := 2 * (C_p * (2 : ℝ) ^ (2 * A + 20)) + 20 * C_tv
  refine ⟨C, by positivity, x₀, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ hx hReg
  have hx16 : 16 ≤ x := (le_max_left 16 x₁).trans hx
  have hxPos : 0 < x := by linarith
  have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogXge2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  obtain ⟨hLog50, hLogHalf, hLog14, h4Prod, hxBase⟩ := hx₁ x ((le_max_right 16 x₁).trans hx)
  have hxTV : x_tv ≤ x := (le_max_left _ _).trans hxBase
  have h256 : 256 ≤ x := by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hxBase)]
  have hAbsSq : ((a.natAbs : ℝ) + 1) ^ 2 ≤ x := by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hxBase)]
  have hBds := maynardModuliRegion_bounds (by linarith) hε0 hReg
  have h2Qprod : (2 * Q₁) * (2 * Q₂) ≤ x ^ ((3 : ℝ) / 4) := by
    have h1 : (2 * Q₁) * (2 * Q₂) = 4 * (Q₁ * Q₂) := by ring
    linarith [hBds.2.1, h4Prod]

  let T₀ : ℝ := x / (Real.log x) ^ (A + 10)
  let R : ℕ := ⌊(Real.log x) ^ (A + 10)⌋₊
  have hRge2 : 2 ≤ R := by
    apply Nat.le_floor
    exact (show (2 : ℝ) ≤ Real.log x by linarith).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (1 : ℝ) ≤ A + 10 by linarith))
  let M_dyad : ℕ := Nat.log 2 R + 1
  let y : ℕ → ℝ := fun m => x / (2 : ℝ) ^ m
  have hy0 : y 0 = x := by simp [y]
  have hyAnti : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → y m₂ ≤ y m₁ := fun m₁ m₂ h =>
    div_le_div_of_nonneg_left hxPos.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have hyLeX : ∀ m : ℕ, y m ≤ x := fun m => by simpa [hy0] using hyAnti 0 m (Nat.zero_le m)
  have hyTailLeT0 : y M_dyad ≤ T₀ := by
    have h1 : (Real.log x) ^ (A + 10) < (2 : ℝ) ^ M_dyad := by
      have hlt1 : (Real.log x) ^ (A + 10) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlt2 : R + 1 ≤ 2 ^ M_dyad := Nat.lt_pow_succ_log_self (by norm_num) R
      have hlt2R : (R : ℝ) + 1 ≤ (2 : ℝ) ^ M_dyad := by exact_mod_cast hlt2
      linarith
    exact div_le_div_of_nonneg_left hxPos.le (Real.rpow_pos_of_pos hlogXpos _) h1.le
  have hyGeT0 : ∀ m ∈ Finset.range M_dyad, T₀ ≤ y m := by
    intro m hm
    have hmLe : m ≤ Nat.log 2 R := by have := Finset.mem_range.mp hm; dsimp [M_dyad] at this; omega
    have h1 : (2 : ℝ) ^ m ≤ (Real.log x) ^ (A + 10) := by
      have h2m : 2 ^ m ≤ 2 ^ (Nat.log 2 R) := Nat.pow_le_pow_right (by norm_num) hmLe
      have hR : 2 ^ (Nat.log 2 R) ≤ R := Nat.pow_log_le_self 2 (by omega)
      have hRle : (R : ℝ) ≤ (Real.log x) ^ (A + 10) := Nat.floor_le (by positivity)
      exact (show (2 : ℝ) ^ m ≤ (R : ℝ) by exact_mod_cast (h2m.trans hR)).trans hRle
    exact div_le_div_of_nonneg_left hxPos.le (by positivity) h1
  have hT0geSqrt : Real.sqrt x ≤ T₀ := by
    dsimp [T₀]; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos _), Real.sqrt_eq_rpow]
    calc x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (A + 10)
        ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hLogHalf (by positivity)
      _ = x := by rw [← Real.rpow_add hxPos]; norm_num
  have hT0ge16 : 16 ≤ T₀ := by
    have h1 : (16 : ℝ) ≤ Real.sqrt x := by
      rw [show (16 : ℝ) = Real.sqrt 256 by rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h256
    linarith
  have hAbsLeT0 : (a.natAbs : ℝ) + 1 ≤ T₀ := by
    have h1 : (a.natAbs : ℝ) + 1 ≤ Real.sqrt x := by
      have := Real.sqrt_le_sqrt hAbsSq
      rwa [Real.sqrt_sq (by positivity)] at this
    linarith

  let SQ1 := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  let SQ2 := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  have hSplitTheta : ∀ q : ℕ,
      |thetaDisc a x q| ≤
      Real.log x * (∑ p ∈ (Finset.Icc 1 ⌊y M_dyad⌋₊).filter Nat.Prime, |apWeightR a q p|) +
      ∑ m ∈ Finset.range M_dyad,
        |∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p| := by
    intro q
    dsimp [thetaDisc]
    have hEq : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) =
        (∑ p ∈ (Finset.Icc 1 ⌊y M_dyad⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) +
        ∑ m ∈ Finset.range M_dyad,
          ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p := by
      have hTailLe : ⌊y M_dyad⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (hyLeX M_dyad)
      have hU0 : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊y M_dyad⌋₊ ∪ Finset.Ioc ⌊y M_dyad⌋₊ ⌊x⌋₊ := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hD0 : Disjoint (Finset.Icc 1 ⌊y M_dyad⌋₊) (Finset.Ioc ⌊y M_dyad⌋₊ ⌊x⌋₊) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hU0, Finset.filter_union, Finset.sum_union (hD0.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      congr 1
      suffices ∀ k : ℕ, (∑ p ∈ (Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) =
          ∑ m ∈ Finset.range k, ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p from
        this M_dyad
      intro k
      induction k with
      | zero => simp [y]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hyNext : y k / 2 = y (k + 1) := by dsimp [y]; rw [pow_succ]; ring
        rw [hyNext]
        have hLe1 : ⌊y (k + 1)⌋₊ ≤ ⌊y k⌋₊ := Nat.floor_mono (hyAnti k (k + 1) (Nat.le_succ k))
        have hLe2 : ⌊y k⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (hyLeX k)
        have hU : Finset.Ioc ⌊y (k + 1)⌋₊ ⌊x⌋₊ = Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊ ∪ Finset.Ioc ⌊y (k + 1)⌋₊ ⌊y k⌋₊ := by
          rw [Finset.union_comm]; exact (Finset.Ioc_union_Ioc_eq_Ioc hLe1 hLe2).symm
        have hD : Disjoint (Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊) (Finset.Ioc ⌊y (k + 1)⌋₊ ⌊y k⌋₊) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          have := (Finset.mem_Ioc.mp h1).1; have := (Finset.mem_Ioc.mp h2).2; omega
        rw [hU, Finset.filter_union, Finset.sum_union (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hEq]
    have hInit : |∑ p ∈ (Finset.Icc 1 ⌊y M_dyad⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p| ≤
        Real.log x * ∑ p ∈ (Finset.Icc 1 ⌊y M_dyad⌋₊).filter Nat.Prime, |apWeightR a q p| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [abs_mul]
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hpX : (p : ℝ) ≤ x := ((Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans
        (Nat.floor_le (by positivity))).trans (hyLeX M_dyad)
      have hlogP : |Real.log (p : ℝ)| ≤ Real.log x := by
        rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp1))]
        exact Real.log_le_log (by exact_mod_cast hp1) hpX
      exact mul_le_mul_of_nonneg_right hlogP (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add hInit (Finset.abs_sum_le_sum_abs _ _))

  have hSumQ := Finset.sum_le_sum fun q₁ (_ : q₁ ∈ SQ1) => Finset.sum_le_sum fun q₂ (_ : q₂ ∈ SQ2) => hSplitTheta (q₁ * q₂)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hSumQ

  have hSubQ1 : SQ1 ⊆ (Finset.Icc 1 ⌊2 * Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) := by
    intro q hq
    obtain ⟨hqD, hcop⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hqD
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hcop⟩
  have hSubQ2 : SQ2 ⊆ (Finset.Icc 1 ⌊2 * Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) := by
    intro q hq
    obtain ⟨hqD, hcop⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hqD
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hcop⟩
  have hTVdyad : ∀ M : ℕ, (M : ℝ) ≤ x →
      (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) ≤
      C_tv * (x ^ ((3 : ℝ) / 4) + ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4) := by
    intro M hMx
    have hMono : (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) ≤
        ∑ q₁ ∈ (Finset.Icc 1 ⌊2 * Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (Finset.Icc 1 ⌊2 * Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| :=
      (Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hSubQ2
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hSubQ1
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
    exact hMono.trans (hTV x (2 * Q₁) (2 * Q₂) M hxTV (by linarith [hReg.1]) (by linarith [hReg.2.1]) h2Qprod hMx)

  have hInitPiece :
      Real.log x * (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
        ∑ p ∈ (Finset.Icc 1 ⌊y M_dyad⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) ≤
      4 * C_tv * x / (Real.log x) ^ A := by
    have hMleT0 : (⌊y M_dyad⌋₊ : ℝ) ≤ T₀ := (Nat.floor_le (by positivity)).trans hyTailLeT0
    have hT0leX : T₀ ≤ x := div_le_self hxPos.le (Real.one_le_rpow (by linarith) (by linarith))
    have h1 := hTVdyad ⌊y M_dyad⌋₊ (hMleT0.trans hT0leX)
    have hX34 : x ^ ((3 : ℝ) / 4) ≤ T₀ := by
      dsimp [T₀]; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos _)]
      calc x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 10)
          ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hLog14 (by positivity)
        _ = x := by rw [← Real.rpow_add hxPos]; norm_num
    have hIn : x ^ ((3 : ℝ) / 4) + ((⌊y M_dyad⌋₊ : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 ≤
        4 * T₀ * (Real.log x) ^ 4 := by
      have hlog4 : (1 : ℝ) ≤ (Real.log x) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith only [hX34, hMleT0, hAbsLeT0, hlog4, hT0ge16]
    have hPow : Real.log x * (C_tv * (4 * T₀ * (Real.log x) ^ 4)) ≤ 4 * C_tv * x / (Real.log x) ^ A := by
      have hEq : Real.log x * (C_tv * (4 * T₀ * (Real.log x) ^ 4)) =
          4 * C_tv * x / (Real.log x) ^ (A + 5) := by
        dsimp [T₀]
        rw [show (A + 10 : ℝ) = (A + 5) + ((5 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add hlogXpos (A + 5) ((5 : ℕ) : ℝ), Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogXpos (A + 5)).ne', hlogXpos.ne']
      rw [hEq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hIn hCtvPos.le)) hlogXpos.le).trans hPow

  have hSwapM :
      (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ m ∈ Finset.range M_dyad,
        |∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a (q₁ * q₂) p|) =
      ∑ m ∈ Finset.range M_dyad, ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
        |∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a (q₁ * q₂) p| := by
    calc
      _ = ∑ q₁ ∈ SQ1, ∑ m ∈ Finset.range M_dyad, ∑ q₂ ∈ SQ2,
            |∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a (q₁ * q₂) p| :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hEachM : ∀ m ∈ Finset.range M_dyad,
      (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
        |∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a (q₁ * q₂) p|) ≤
      (C_p * (2 : ℝ) ^ (2 * A + 20)) * y m / (Real.log x) ^ (A + 9) +
      (4 / (Real.log x) ^ (A + 10)) *
        ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
    intro m hm
    have hymT0 : T₀ ≤ y m := hyGeT0 m hm
    have hym16 : 16 ≤ y m := hT0ge16.trans hymT0
    have hymX : y m ≤ x := hyLeX m
    have hLogYm : (1 / 2) * Real.log x ≤ Real.log (y m) := by
      have h1 : Real.sqrt x ≤ y m := hT0geSqrt.trans hymT0
      have h2 := Real.log_le_log (Real.sqrt_pos.mpr hxPos) h1
      rwa [Real.log_sqrt hxPos.le, div_eq_mul_inv, mul_comm, ← one_div] at h2
    have hRegYm : MaynardModuliRegion (y m) (ε / 2) Q₁ Q₂ :=
      maynardModuliRegion_scale_down hx16 hε0 (by linarith) hReg hLog50 hymT0
    exact thetaDisc_single_dyadic_y_le hA0 hCpPos hx16 hym16 hymX hLogYm hRegYm
      (fun L U hL hU => hP (y m) Q₁ Q₂ hym16 hRegYm L U hL hU)
  have hDyadSum := (Finset.sum_le_sum hEachM).trans_eq Finset.sum_add_distrib

  have hGeoY : (∑ m ∈ Finset.range M_dyad, y m) ≤ 2 * x := by
    have hEq : (∑ m ∈ Finset.range M_dyad, y m) = x * ∑ m ∈ Finset.range M_dyad, ((1 : ℝ) / 2) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [y]; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hEq, geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
    have h1 : (((1 : ℝ) / 2) ^ M_dyad - 1) / ((1 : ℝ) / 2 - 1) = 2 * (1 - ((1 : ℝ) / 2) ^ M_dyad) := by ring
    rw [h1]
    have hnn : 0 ≤ ((1 : ℝ) / 2) ^ M_dyad := by positivity
    nlinarith [hxPos]
  have hDyadMain :
      (∑ m ∈ Finset.range M_dyad, (C_p * (2 : ℝ) ^ (2 * A + 20)) * y m / (Real.log x) ^ (A + 9)) ≤
      2 * (C_p * (2 : ℝ) ^ (2 * A + 20)) * x / (Real.log x) ^ A := by
    have hFact : (∑ m ∈ Finset.range M_dyad, (C_p * (2 : ℝ) ^ (2 * A + 20)) * y m / (Real.log x) ^ (A + 9)) =
        ((C_p * (2 : ℝ) ^ (2 * A + 20)) / (Real.log x) ^ (A + 9)) * (∑ m ∈ Finset.range M_dyad, y m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hFact]
    calc
      _ ≤ ((C_p * (2 : ℝ) ^ (2 * A + 20)) / (Real.log x) ^ (A + 9)) * (2 * x) :=
        mul_le_mul_of_nonneg_left hGeoY (by positivity)
      _ = 2 * (C_p * (2 : ℝ) ^ (2 * A + 20)) * x / (Real.log x) ^ (A + 9) := by ring
      _ ≤ 2 * (C_p * (2 : ℝ) ^ (2 * A + 20)) * x / (Real.log x) ^ A :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

  have hDyadErr :
      (∑ m ∈ Finset.range M_dyad, (4 / (Real.log x) ^ (A + 10)) *
        ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) ≤
      16 * C_tv * x / (Real.log x) ^ A := by
    rw [← Finset.mul_sum]
    have hTelQ :
        (∑ m ∈ Finset.range M_dyad, ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) ≤
        ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
      have hSw : (∑ m ∈ Finset.range M_dyad, ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
            ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) =
          ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ m ∈ Finset.range M_dyad,
            ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
        calc
          _ = ∑ q₁ ∈ SQ1, ∑ m ∈ Finset.range M_dyad, ∑ q₂ ∈ SQ2,
                ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hSw]
      refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => ?_
      have hT : ∀ k : ℕ, (∑ m ∈ Finset.range k,
            ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) =
          ∑ p ∈ (Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
        intro k
        induction k with
        | zero => simp [y]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have hyNext : y k / 2 = y (k + 1) := by dsimp [y]; rw [pow_succ]; ring
          rw [hyNext]
          have hLe1 : ⌊y (k + 1)⌋₊ ≤ ⌊y k⌋₊ := Nat.floor_mono (hyAnti k (k + 1) (Nat.le_succ k))
          have hLe2 : ⌊y k⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (hyLeX k)
          have hU : Finset.Ioc ⌊y (k + 1)⌋₊ ⌊x⌋₊ = Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊ ∪ Finset.Ioc ⌊y (k + 1)⌋₊ ⌊y k⌋₊ := by
            rw [Finset.union_comm]; exact (Finset.Ioc_union_Ioc_eq_Ioc hLe1 hLe2).symm
          have hD : Disjoint (Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊) (Finset.Ioc ⌊y (k + 1)⌋₊ ⌊y k⌋₊) := by
            rw [Finset.disjoint_left]; intro n h1 h2
            have := (Finset.mem_Ioc.mp h1).1; have := (Finset.mem_Ioc.mp h2).2; omega
          rw [hU, Finset.filter_union, Finset.sum_union (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      rw [hT M_dyad]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ ?_) (fun _ _ _ => abs_nonneg _)
      intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hTVx := hTVdyad ⌊x⌋₊ (Nat.floor_le hxPos.le)
    have hIn : x ^ ((3 : ℝ) / 4) + ((⌊x⌋₊ : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 ≤
        4 * x * (Real.log x) ^ 4 := by
      have hx34 : x ^ ((3 : ℝ) / 4) ≤ x := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxPos.le
      have hAbsX : (a.natAbs : ℝ) + 1 ≤ x := hAbsLeT0.trans (div_le_self hxPos.le (Real.one_le_rpow (by linarith) (by linarith)))
      have hlog4 : (1 : ℝ) ≤ (Real.log x) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith only [hx34, hfl, hAbsX, hlog4, hxPos]
    have hPow : (4 / (Real.log x) ^ (A + 10)) * (C_tv * (4 * x * (Real.log x) ^ 4)) ≤
        16 * C_tv * x / (Real.log x) ^ A := by
      have hEq : (4 / (Real.log x) ^ (A + 10)) * (C_tv * (4 * x * (Real.log x) ^ 4)) =
          16 * C_tv * x / (Real.log x) ^ (A + 6) := by
        rw [show (A + 10 : ℝ) = (A + 6) + ((4 : ℕ) : ℝ) by norm_num; ring,
          Real.rpow_add hlogXpos (A + 6) ((4 : ℕ) : ℝ), Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogXpos (A + 6)).ne', hlogXpos.ne']; ring
      rw [hEq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    exact (mul_le_mul_of_nonneg_left (hTelQ.trans (hTVx.trans (mul_le_mul_of_nonneg_left hIn hCtvPos.le)))
      (by positivity)).trans hPow
  rw [hSwapM] at hSumQ
  have hFinalEq : 4 * C_tv * x / (Real.log x) ^ A +
      (2 * (C_p * (2 : ℝ) ^ (2 * A + 20)) * x / (Real.log x) ^ A + 16 * C_tv * x / (Real.log x) ^ A) =
      C * x / (Real.log x) ^ A := by dsimp [C]; ring
  linarith [hSumQ, hInitPiece, hDyadSum, hDyadMain, hDyadErr, hFinalEq]




private lemma Icc_two_subset_biUnion_dyadicIoc (M : ℕ) :
    Finset.Icc 2 M ⊆ (Finset.range (Nat.log 2 M + 1)).biUnion (fun k => dyadicIoc ((2 : ℝ) ^ k)) := by
  intro n hn
  obtain ⟨hn2, hnM⟩ := Finset.mem_Icc.mp hn
  let k : ℕ := Nat.log 2 (n - 1)
  have hkRng : k ∈ Finset.range (Nat.log 2 M + 1) := by
    rw [Finset.mem_range]
    have hmono : Nat.log 2 (n - 1) ≤ Nat.log 2 M := Nat.log_mono_right (by omega)
    omega
  refine Finset.mem_biUnion.mpr ⟨k, hkRng, ?_⟩
  dsimp [dyadicIoc]
  have hFl1 : ⌊(2 : ℝ) ^ k⌋₊ = 2 ^ k := by
    rw [show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  have hFl2 : ⌊2 * (2 : ℝ) ^ k⌋₊ = 2 ^ (k + 1) := by
    rw [show 2 * (2 : ℝ) ^ k = ((2 ^ (k + 1) : ℕ) : ℝ) by rw [pow_succ]; push_cast; ring, Nat.floor_natCast]
  rw [hFl1, hFl2, Finset.mem_Ioc]
  have hLo : 2 ^ k ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
  have hHi : n - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n - 1)
  omega



theorem thm11_psi_of_prime_interval_grh
    (hPrime : Theorem11PrimeIntervalHyp)
    (hGRH : ExploreCentralWindowType2.GrhHyp) :
    Theorem11PsiHyp := by
  intro a ha ε A hε0 hA0
  obtain ⟨C_pp, hCppPos, x_pp, _hx_pp, hPP⟩ := sum_abs_thetaDisc_sub_psiDisc_q1q2_le a
  obtain ⟨C_grh, hCgrhPos, hGrh1⟩ := grh_sum_abs_thetaDisc_small_Q_le hGRH a ε A hε0 hA0
  obtain ⟨C_dy, hCdyPos, x_dy, _hx_dy, hDyad⟩ :=
    thetaDisc_dyadic_q1q2_of_prime_interval hPrime a ha ε (A + 2) hε0 (by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (A + 10) ≤ x ^ ((1 : ℝ) / 4) ∧
      max x_pp x_dy ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (A + 10) ≤ x ^ ((1 : ℝ) / 4) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 10) (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
    filter_upwards [h1, eventually_ge_atTop (max x_pp x_dy)] with x a1 a2
    exact ⟨a1, a2⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  have hLogX0pos : 0 < Real.log X₀ := Real.log_pos (by linarith [le_max_left (16 : ℝ) x₁])
  let C_big : ℝ := C_pp + 2 * C_grh + 9 * C_dy
  let C_small : ℝ := (2 * X₀ ^ 3 * Real.log X₀ + 1) * (Real.log X₀) ^ A
  refine ⟨max C_big C_small, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ hx3 hReg
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hBds := maynardModuliRegion_bounds hx3 hε0 hReg
  let S₁ := (Finset.Icc 1 ⌊Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  let S₂ := (Finset.Icc 1 ⌊Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  by_cases hxBig : X₀ ≤ x
  · have hx16 : 16 ≤ x := (le_max_left 16 x₁).trans hxBig
    have hlogGe2 : 2 ≤ Real.log x := by
      have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
      have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    obtain ⟨hLog14, hMaxX⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)

    have hTriPsi :
        (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, |psiDisc a x (q₁ * q₂)|) ≤
        (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, |thetaDisc a x (q₁ * q₂) - psiDisc a x (q₁ * q₂)|) +
        (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, |thetaDisc a x (q₁ * q₂)|) := by
      have hEach : ∀ q₁ q₂ : ℕ, |psiDisc a x (q₁ * q₂)| ≤
          |thetaDisc a x (q₁ * q₂) - psiDisc a x (q₁ * q₂)| + |thetaDisc a x (q₁ * q₂)| := fun q₁ q₂ => by
        have := abs_sub_le (psiDisc a x (q₁ * q₂)) (thetaDisc a x (q₁ * q₂)) 0
        rw [abs_sub_comm (psiDisc a x (q₁ * q₂)) (thetaDisc a x (q₁ * q₂)), sub_zero, sub_zero] at this
        exact this
      have h1 := Finset.sum_le_sum fun q₁ (_ : q₁ ∈ S₁) => Finset.sum_le_sum fun q₂ (_ : q₂ ∈ S₂) => hEach q₁ q₂
      simpa only [Finset.sum_add_distrib] using h1
    have hPPterm :
        (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, |thetaDisc a x (q₁ * q₂) - psiDisc a x (q₁ * q₂)|) ≤
        C_pp * x / (Real.log x) ^ A := by
      have hProd34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
        hBds.2.1.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      have h1 := hPP x Q₁ Q₂ ((le_max_left _ _).trans hMaxX) hReg.1 hReg.2.1 hProd34
      have h2 : x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 ≤ x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
        have hL : (Real.log x) ^ 10 * (Real.log x) ^ A = (Real.log x) ^ (A + 10) := by
          rw [show (A + 10 : ℝ) = ((10 : ℕ) : ℝ) + A by norm_num; ring,
            Real.rpow_add hlogPos ((10 : ℕ) : ℝ) A, Real.rpow_natCast]
        calc x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 * (Real.log x) ^ A
            = x ^ ((3 : ℝ) / 4) * ((Real.log x) ^ 10 * (Real.log x) ^ A) := by ring
          _ = x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 10) := by rw [hL]
          _ ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hLog14 (by positivity)
          _ = x := by rw [← Real.rpow_add hxPos]; norm_num
      exact h1.trans (by
        have := mul_le_mul_of_nonneg_left h2 hCppPos.le
        linarith [show C_pp * (x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10) = C_pp * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 by ring,
          show C_pp * (x / (Real.log x) ^ A) = C_pp * x / (Real.log x) ^ A by ring])

    let S₁' := (Finset.Icc 2 ⌊Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
    let S₂' := (Finset.Icc 2 ⌊Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
    have hSplitS :
        (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, |thetaDisc a x (q₁ * q₂)|) ≤
        (∑ q₂ ∈ S₂, |thetaDisc a x q₂|) +
        (∑ q₁ ∈ S₁, |thetaDisc a x q₁|) +
        (∑ q₁ ∈ S₁', ∑ q₂ ∈ S₂', |thetaDisc a x (q₁ * q₂)|) := by
      have hS1sub : S₁ ⊆ insert 1 S₁' := by
        intro q hq
        obtain ⟨hqI, hcop⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hqI
        by_cases hq1 : q = 1
        · subst hq1; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hcop⟩)
      have hS2sub : S₂ ⊆ insert 1 S₂' := by
        intro q hq
        obtain ⟨hqI, hcop⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hqI
        by_cases hq1 : q = 1
        · subst hq1; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hcop⟩)
      have h1notS1' : 1 ∉ S₁' := fun h => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega
      have h1notS2' : 1 ∉ S₂' := fun h => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega
      have h1 : (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, |thetaDisc a x (q₁ * q₂)|) ≤
          (∑ q₂ ∈ S₂, |thetaDisc a x q₂|) + ∑ q₁ ∈ S₁', ∑ q₂ ∈ S₂, |thetaDisc a x (q₁ * q₂)| := by
        calc
          _ ≤ ∑ q₁ ∈ insert 1 S₁', ∑ q₂ ∈ S₂, |thetaDisc a x (q₁ * q₂)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hS1sub (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ = (∑ q₂ ∈ S₂, |thetaDisc a x (1 * q₂)|) + ∑ q₁ ∈ S₁', ∑ q₂ ∈ S₂, |thetaDisc a x (q₁ * q₂)| :=
            Finset.sum_insert h1notS1'
          _ = _ := by simp only [one_mul]
      have h2 : (∑ q₁ ∈ S₁', ∑ q₂ ∈ S₂, |thetaDisc a x (q₁ * q₂)|) ≤
          (∑ q₁ ∈ S₁, |thetaDisc a x q₁|) + ∑ q₁ ∈ S₁', ∑ q₂ ∈ S₂', |thetaDisc a x (q₁ * q₂)| := by
        have hSub1 : S₁' ⊆ S₁ := fun q hq => by
          obtain ⟨hqI, hcop⟩ := Finset.mem_filter.mp hq
          obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hqI
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hcop⟩
        calc
          _ ≤ ∑ q₁ ∈ S₁', ∑ q₂ ∈ insert 1 S₂', |thetaDisc a x (q₁ * q₂)| :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hS2sub (fun _ _ _ => abs_nonneg _)
          _ = (∑ q₁ ∈ S₁', |thetaDisc a x q₁|) + ∑ q₁ ∈ S₁', ∑ q₂ ∈ S₂', |thetaDisc a x (q₁ * q₂)| := by
            simp_rw [Finset.sum_insert h1notS2', mul_one, Finset.sum_add_distrib]
          _ ≤ (∑ q₁ ∈ S₁, |thetaDisc a x q₁|) + ∑ q₁ ∈ S₁', ∑ q₂ ∈ S₂', |thetaDisc a x (q₁ * q₂)| := add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hSub1 (fun _ _ _ => abs_nonneg _)) le_rfl

      linarith
    have hStripe1 : (∑ q₂ ∈ S₂, |thetaDisc a x q₂|) ≤ C_grh * x / (Real.log x) ^ A :=
      hGrh1 x Q₂ hx16 hReg.2.1 hBds.2.2.2.1.le
    have hStripe2 : (∑ q₁ ∈ S₁, |thetaDisc a x q₁|) ≤ C_grh * x / (Real.log x) ^ A :=
      hGrh1 x Q₁ hx16 hReg.1 hBds.2.2.1.le

    have hDyadPiece : (∑ q₁ ∈ S₁', ∑ q₂ ∈ S₂', |thetaDisc a x (q₁ * q₂)|) ≤ 9 * C_dy * x / (Real.log x) ^ A := by
      let K₁ := Nat.log 2 ⌊Q₁⌋₊ + 1
      let K₂ := Nat.log 2 ⌊Q₂⌋₊ + 1
      have hCov1 : S₁' ⊆ (Finset.range K₁).biUnion (fun k => (dyadicIoc ((2 : ℝ) ^ k)).filter (fun q => Nat.Coprime q a.natAbs)) := by
        intro q hq
        obtain ⟨hqI, hcop⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, hk, hqD⟩ := Finset.mem_biUnion.mp (Icc_two_subset_biUnion_dyadicIoc ⌊Q₁⌋₊ hqI)
        exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hqD, hcop⟩⟩
      have hCov2 : S₂' ⊆ (Finset.range K₂).biUnion (fun k => (dyadicIoc ((2 : ℝ) ^ k)).filter (fun q => Nat.Coprime q a.natAbs)) := by
        intro q hq
        obtain ⟨hqI, hcop⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, hk, hqD⟩ := Finset.mem_biUnion.mp (Icc_two_subset_biUnion_dyadicIoc ⌊Q₂⌋₊ hqI)
        exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hqD, hcop⟩⟩
      have hBiUnionLe : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℝ),
          (∀ b, 0 ≤ f b) → (∑ b ∈ s.biUnion t, f b) ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
        intro s t f hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hUnion := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
          have hInterNn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
          linarith only [hUnion, hInterNn, ih]
      have hStepCov :
          (∑ q₁ ∈ S₁', ∑ q₂ ∈ S₂', |thetaDisc a x (q₁ * q₂)|) ≤
          ∑ k₁ ∈ Finset.range K₁, ∑ k₂ ∈ Finset.range K₂,
            ∑ q₁ ∈ (dyadicIoc ((2 : ℝ) ^ k₁)).filter (fun q => Nat.Coprime q a.natAbs),
              ∑ q₂ ∈ (dyadicIoc ((2 : ℝ) ^ k₂)).filter (fun q => Nat.Coprime q a.natAbs),
                |thetaDisc a x (q₁ * q₂)| := by
        calc
          _ ≤ ∑ q₁ ∈ (Finset.range K₁).biUnion (fun k => (dyadicIoc ((2 : ℝ) ^ k)).filter (fun q => Nat.Coprime q a.natAbs)),
                ∑ q₂ ∈ S₂', |thetaDisc a x (q₁ * q₂)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hCov1 (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ ≤ ∑ k₁ ∈ Finset.range K₁, ∑ q₁ ∈ (dyadicIoc ((2 : ℝ) ^ k₁)).filter (fun q => Nat.Coprime q a.natAbs),
                ∑ q₂ ∈ S₂', |thetaDisc a x (q₁ * q₂)| :=
            hBiUnionLe _ _ _ (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ ≤ ∑ k₁ ∈ Finset.range K₁, ∑ q₁ ∈ (dyadicIoc ((2 : ℝ) ^ k₁)).filter (fun q => Nat.Coprime q a.natAbs),
                ∑ k₂ ∈ Finset.range K₂, ∑ q₂ ∈ (dyadicIoc ((2 : ℝ) ^ k₂)).filter (fun q => Nat.Coprime q a.natAbs),
                  |thetaDisc a x (q₁ * q₂)| := by
            refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun q₁ _ => ?_
            exact (Finset.sum_le_sum_of_subset_of_nonneg hCov2 (fun _ _ _ => abs_nonneg _)).trans
              (hBiUnionLe _ _ _ (fun _ => abs_nonneg _))
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have hEachPair : ∀ k₁ ∈ Finset.range K₁, ∀ k₂ ∈ Finset.range K₂,
          (∑ q₁ ∈ (dyadicIoc ((2 : ℝ) ^ k₁)).filter (fun q => Nat.Coprime q a.natAbs),
            ∑ q₂ ∈ (dyadicIoc ((2 : ℝ) ^ k₂)).filter (fun q => Nat.Coprime q a.natAbs),
              |thetaDisc a x (q₁ * q₂)|) ≤
          C_dy * x / (Real.log x) ^ (A + 2) := by
        intro k₁ hk1 k₂ hk2
        have h1lo : (1 : ℝ) ≤ (2 : ℝ) ^ k₁ := one_le_pow₀ (by norm_num)
        have h2lo : (1 : ℝ) ≤ (2 : ℝ) ^ k₂ := one_le_pow₀ (by norm_num)
        have h1hi : (2 : ℝ) ^ k₁ ≤ Q₁ := by
          have hfl1 : 1 ≤ ⌊Q₁⌋₊ := Nat.le_floor hReg.1
          have hle : k₁ ≤ Nat.log 2 ⌊Q₁⌋₊ := by have := Finset.mem_range.mp hk1; dsimp [K₁] at this; omega
          have hp : 2 ^ k₁ ≤ ⌊Q₁⌋₊ := (Nat.pow_le_pow_right (by norm_num) hle).trans (Nat.pow_log_le_self 2 (by omega))
          exact (show (2 : ℝ) ^ k₁ ≤ (⌊Q₁⌋₊ : ℝ) by exact_mod_cast hp).trans (Nat.floor_le (by linarith [hReg.1]))
        have h2hi : (2 : ℝ) ^ k₂ ≤ Q₂ := by
          have hfl2 : 1 ≤ ⌊Q₂⌋₊ := Nat.le_floor hReg.2.1
          have hle : k₂ ≤ Nat.log 2 ⌊Q₂⌋₊ := by have := Finset.mem_range.mp hk2; dsimp [K₂] at this; omega
          have hp : 2 ^ k₂ ≤ ⌊Q₂⌋₊ := (Nat.pow_le_pow_right (by norm_num) hle).trans (Nat.pow_log_le_self 2 (by omega))
          exact (show (2 : ℝ) ^ k₂ ≤ (⌊Q₂⌋₊ : ℝ) by exact_mod_cast hp).trans (Nat.floor_le (by linarith [hReg.2.1]))
        exact hDyad x ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂) ((le_max_right _ _).trans hMaxX)
          (maynardModuliRegion_mono hReg h1lo h1hi h2lo h2hi)
      have hKbd : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → ((Nat.log 2 ⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
        intro Q hQge1 hQleX
        have hfl1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor hQge1
        have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊Q⌋₊) ≤ x :=
          (show (2 : ℝ) ^ (Nat.log 2 ⌊Q⌋₊) ≤ (⌊Q⌋₊ : ℝ) by exact_mod_cast Nat.pow_log_le_self 2 (by omega)).trans
            ((Nat.floor_le (by linarith)).trans hQleX)
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hlog
        have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        push_cast; nlinarith only [hlog, hlog2, hlogGe2]
      have hK1bd : (K₁ : ℝ) ≤ 3 * Real.log x := hKbd Q₁ hReg.1 hBds.2.2.2.2.1
      have hK2bd : (K₂ : ℝ) ≤ 3 * Real.log x := hKbd Q₂ hReg.2.1 hBds.2.2.2.2.2
      calc
        _ ≤ ∑ _k₁ ∈ Finset.range K₁, ∑ _k₂ ∈ Finset.range K₂, (C_dy * x / (Real.log x) ^ (A + 2)) :=
          hStepCov.trans (Finset.sum_le_sum fun k₁ hk1 => Finset.sum_le_sum fun k₂ hk2 => hEachPair k₁ hk1 k₂ hk2)
        _ = (K₁ : ℝ) * (K₂ : ℝ) * (C_dy * x / (Real.log x) ^ (A + 2)) := by simp [mul_assoc]
        _ ≤ (3 * Real.log x) * (3 * Real.log x) * (C_dy * x / (Real.log x) ^ (A + 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hK1bd hK2bd (Nat.cast_nonneg K₂) (by positivity)) (by positivity)
        _ = 9 * C_dy * x / (Real.log x) ^ A := by
          rw [Real.rpow_add hlogPos A 2, Real.rpow_two]
          field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']; ring
    have hEqBig : C_pp * x / (Real.log x) ^ A +
        (C_grh * x / (Real.log x) ^ A + C_grh * x / (Real.log x) ^ A + 9 * C_dy * x / (Real.log x) ^ A) =
        C_big * x / (Real.log x) ^ A := by dsimp [C_big]; ring
    exact (by linarith only [hTriPsi, hPPterm, hSplitS, hStripe1, hStripe2, hDyadPiece, hEqBig] :
      (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, |psiDisc a x (q₁ * q₂)|) ≤ C_big * x / (Real.log x) ^ A).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  ·
    have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hLogLe : Real.log x ≤ Real.log X₀ := Real.log_le_log hxPos hxLt.le
    have hEach : ∀ q₁ ∈ S₁, ∀ q₂ ∈ S₂, |psiDisc a x (q₁ * q₂)| ≤ 2 * X₀ * Real.log X₀ := by
      intro q₁ hq1 q₂ hq2
      have hq1_1 : 1 ≤ q₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).1
      have hq2_1 : 1 ≤ q₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1).1
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by positivity)
      have hPsiEq : psiDisc a x (q₁ * q₂) =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * apWeightR a (q₁ * q₂) n := by
        dsimp [psiDisc, apWeightR]
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          ← Finset.sum_filter, Finset.mul_sum, mul_comm (1 / ((q₁ * q₂).totient : ℝ))]
      rw [hPsiEq]
      calc
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * apWeightR a (q₁ * q₂) n|
            ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |ArithmeticFunction.vonMangoldt n * apWeightR a (q₁ * q₂) n| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (2 * Real.log X₀) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
          have hvm : |ArithmeticFunction.vonMangoldt n| ≤ Real.log X₀ := by
            rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast hn1) (((Nat.cast_le.mpr hnX).trans (Nat.floor_le hxPos.le)).trans hxLt.le))
          have hap : |apWeightR a (q₁ * q₂) n| ≤ 2 := by
            have h1 : |apWeightR a (q₁ * q₂) n| ≤
                (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0) + (1 : ℝ) / ((q₁ * q₂).totient : ℝ) := by
              simpa [apWeightC, Complex.norm_real, Real.norm_eq_abs] using norm_apWeightC_le a (q₁ * q₂) n
            have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
            have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
            linarith
          rw [abs_mul]
          calc |ArithmeticFunction.vonMangoldt n| * |apWeightR a (q₁ * q₂) n| ≤ Real.log X₀ * 2 :=
                mul_le_mul hvm hap (abs_nonneg _) hLogX0pos.le
            _ = 2 * Real.log X₀ := mul_comm _ _
        _ = (⌊x⌋₊ : ℝ) * (2 * Real.log X₀) := by simp [Nat.card_Icc]
        _ ≤ X₀ * (2 * Real.log X₀) := mul_le_mul_of_nonneg_right ((Nat.floor_le hxPos.le).trans hxLt.le) (by positivity)
        _ = 2 * X₀ * Real.log X₀ := by ring
    have hS1c : (S₁.card : ℝ) ≤ X₀ :=
      (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc]))).trans
        ((Nat.floor_le (by linarith [hReg.1])).trans (hBds.2.2.2.2.1.trans hxLt.le))
    have hS2c : (S₂.card : ℝ) ≤ X₀ :=
      (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc]))).trans
        ((Nat.floor_le (by linarith [hReg.2.1])).trans (hBds.2.2.2.2.2.trans hxLt.le))
    have hPowLe : (Real.log x) ^ A ≤ (Real.log X₀) ^ A := Real.rpow_le_rpow hlogPos.le hLogLe hA0.le
    calc
      (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, |psiDisc a x (q₁ * q₂)|)
          ≤ (S₁.card : ℝ) * (S₂.card : ℝ) * (2 * X₀ * Real.log X₀) := by
        calc _ ≤ ∑ _q₁ ∈ S₁, ∑ _q₂ ∈ S₂, (2 * X₀ * Real.log X₀) :=
              Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEach q₁ hq1 q₂ hq2
          _ = _ := by simp [mul_assoc]
      _ ≤ X₀ * X₀ * (2 * X₀ * Real.log X₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hS1c hS2c (Nat.cast_nonneg _) (by linarith [hxLt])) (by positivity)
      _ ≤ (2 * X₀ ^ 3 * Real.log X₀ + 1) * x := by
        have hnn : 0 ≤ X₀ ^ 3 * Real.log X₀ := by positivity
        nlinarith only [hx3, hnn]
      _ ≤ C_small * x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
        dsimp [C_small]
        have hEq : (2 * X₀ ^ 3 * Real.log X₀ + 1) * (Real.log X₀) ^ A * x =
            (2 * X₀ ^ 3 * Real.log X₀ + 1) * x * (Real.log X₀) ^ A := by ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hPowLe (by positivity)
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hxPos.le) (by positivity)

end

end Conjectures.Goldbach.Maynard11over21
