import Mathlib
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.MertensPnt
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.VaughanSplit
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.TypeIEngine

/-!
# Type II bilinear engine for shifted Moebius and Liouville sums

Combines `VaughanSplit`, `TypeIEngine`, and the GRH major/minor-arc Type II bilinear engine
(`ChowlaMajor.major_arc_chowla_bound`, `ChowlaMinor.minor_arc_chowla_bound`,
`ChowlaLiouvilleTop.build_pool_data_of_3k`, `ChowlaLiouvilleTop.typeII_single_dyadic_box_bound`)
to prove arbitrary log-power cancellation for both `moebius` and `liouville` on typical shifts `N - n`.
-/

namespace KcOmegaParityExceptionalIntervalV2.TypeIIEngine

open Finset ArithmeticFunction KcOmegaParityExceptionalIntervalV2.MertensPnt
  KcOmegaParityExceptionalIntervalV2.VaughanSplit KcOmegaParityExceptionalIntervalV2.TypeIEngine
open scoped BigOperators Classical

/-- Moebius value on any product `a ∈ ChowlaMinor.prodSet P` of `k` primes from disjoint pools. -/
lemma moebius_prodSet {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {a : ℕ} (ha : a ∈ ChowlaMinor.prodSet P) :
    ArithmeticFunction.moebius a = (-1 : ℤ) ^ k := by
  rcases Finset.mem_image.mp ha with ⟨f, hf, rfl⟩
  have hf_mem : ∀ i : Fin k, f i ∈ P.pool i := Fintype.mem_piFinset.mp hf
  have hgen : ∀ s : Finset (Fin k),
      ArithmeticFunction.moebius (∏ i ∈ s, f i) = (-1 : ℤ) ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have hpr : (f i).Prime := P.prime_mem i (f i) (hf_mem i)
      have hcop : (f i).Coprime (∏ j ∈ s, f j) := by
        refine Nat.Coprime.prod_right fun j hj => ?_
        have hne_idx : i ≠ j := fun h => hi (h ▸ hj)
        have hpr_j : (f j).Prime := P.prime_mem j (f j) (hf_mem j)
        have hne_p : f i ≠ f j := fun heq =>
          Finset.disjoint_left.mp (P.disjoint_pools i j hne_idx) (hf_mem i) (heq ▸ hf_mem j)
        exact (Nat.coprime_primes hpr hpr_j).mpr hne_p
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hpr, ih, pow_succ']
  simpa only [Finset.card_univ, Fintype.card_fin] using hgen Finset.univ

/-- Unified factorization of `F_J` for both `moebius` (`isLiou = false`) and `liouville` (`isLiou = true`),
deduced directly from the `build_pool_data_of_3k` factorization for `liouville`. -/
lemma unified_pool_factorization {ε : ℝ} {N k : ℕ}
    (P : GoldbachQuasiRh.PrimePoolData k) (J Avoid J_ram : Finset ℕ)
    (hFac_liou :
      let F_J_l : ℕ → ℂ := fun v =>
        if (∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ v) ∧
           ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j v) ∧
            (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j v))
        then ((ArithmeticFunction.liouville v : ℤ) : ℂ) else 0
      let F_q_l : ℕ → ℂ := fun q =>
        if (∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ q) ∧
           ((∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε N j q) ∧
            (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j q))
        then ((-1 : ℂ) ^ k) * ((ArithmeticFunction.liouville q : ℤ) : ℂ) else 0
      (∀ v, ‖F_J_l v‖ ≤ 1) ∧ (∀ q, ‖F_q_l q‖ ≤ 1) ∧
      (∀ v, F_J_l v ≠ 0 → ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card) ∧
      (∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F_J_l (a * q) = F_q_l q))
    (isLiou : Bool) :
    let F_J : ℕ → ℂ := fun v =>
      if (∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j v) ∧
         (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j v)
      then ((targetFn isLiou v : ℤ) : ℂ) else 0
    let F_q : ℕ → ℂ := fun q =>
      if (∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε N j q) ∧
         (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j q)
      then ((-1 : ℂ) ^ k) * ((targetFn isLiou q : ℤ) : ℂ) else 0
    (∀ v, ‖F_J v‖ ≤ 1) ∧
    (∀ q, ‖F_q q‖ ≤ 1) ∧
    (∀ v, F_J v ≠ 0 → ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card) ∧
    (∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F_J (a * q) = F_q q) := by
  intro F_J F_q
  have hliou_ne : ∀ v : ℕ, v ≠ 0 → ((ArithmeticFunction.liouville v : ℤ) : ℂ) ≠ 0 := fun v hv =>
    Int.cast_ne_zero.mpr (ArithmeticFunction.liouville_ne_zero hv)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    dsimp only [F_J]
    split_ifs
    · rw [Complex.norm_intCast]; exact abs_targetFn_le_one isLiou v
    · simp
  · intro q
    dsimp only [F_q]
    split_ifs
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_intCast]
      exact abs_targetFn_le_one isLiou q
    · simp
  · intro v hv
    dsimp only [F_J] at hv
    have hv_ne : v ≠ 0 := by
      rintro rfl
      have h0 : targetFn isLiou 0 = 0 := by cases isLiou <;> simp [targetFn]
      simp [h0] at hv
    have hpred : (∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j v) ∧
        (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j v) := by
      by_contra hnot
      rw [if_neg hnot] at hv
      exact hv rfl
    apply hFac_liou.2.2.1 v
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and, if_pos hpred]
    exact hliou_ne v hv_ne
  · intro a ha q hq hcop
    have ha_ne : a ≠ 0 := by
      rcases Finset.mem_image.mp ha with ⟨f, hf, rfl⟩
      exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        (P.prime_mem i (f i) (Fintype.mem_piFinset.mp hf i)).ne_zero
    have hq_ne : q ≠ 0 := by omega
    have haq_ne : a * q ≠ 0 := mul_ne_zero ha_ne hq_ne
    have hEq_l := hFac_liou.2.2.2 a ha q hq hcop
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and] at hEq_l
    -- Deduce predicate equivalence from hEq_l since liouville is nonzero on positive integers
    have hpred_iff :
        ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j (a * q)) ∧
         (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j (a * q))) ↔
        ((∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε N j q) ∧
         (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j q)) := by
      constructor
      · intro h1
        by_contra h2
        rw [if_pos h1, if_neg h2] at hEq_l
        exact hliou_ne (a * q) haq_ne hEq_l
      · intro h2
        by_contra h1
        rw [if_neg h1, if_pos h2] at hEq_l
        have hne : ((-1 : ℂ) ^ k) * ((ArithmeticFunction.liouville q : ℤ) : ℂ) ≠ 0 :=
          mul_ne_zero (pow_ne_zero k (by norm_num)) (hliou_ne q hq_ne)
        exact hne hEq_l.symm
    dsimp only [F_J, F_q]
    by_cases h2 : (∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε N j q) ∧
        (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j q)
    · rw [if_pos (hpred_iff.mpr h2), if_pos h2]
      cases isLiou
      · simp only [targetFn, Bool.false_eq_true, ↓reduceIte]
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          moebius_prodSet P ha]
        push_cast; ring
      · simp only [targetFn, ↓reduceIte]
        rw [if_pos (hpred_iff.mpr h2), if_pos h2] at hEq_l
        exact hEq_l
    · rw [if_neg (mt hpred_iff.mp h2), if_neg h2]

set_option maxHeartbeats 1600000 in
/-- Type II total bound for a fixed `(J, Avoid)` pattern: combines geometric slicing on `u`,
boundary strip counting, `dyadic_halving_decomp` on `m`, `typeII_single_dyadic_box_bound` on
interior dyadic boxes, odd-singleton trivial bound, and `typeII_bottom_vaughan_bound`. -/
lemma typeII_vaughan_bound {ε A0 A_pos A_t A_box : ℝ} {N z W k : ℕ}
    (hε0 : 0 < ε) (hN : 100 ≤ N) (hW4 : 4 ≤ W) (h2W_le_N : 2 * W ≤ N)
    (hW_ge : (N : ℝ) ^ (1 / 50 : ℝ) ≤ (W : ℝ))
    (h2W2_le : ((2 * W * W : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ))
    (hApos : 0 < A_pos) (hAbox : 1 ≤ A_box)
    (hL4 : 4 ≤ Real.log (N : ℝ))
    (hκW : 2 / (W : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ A_box)
    (hz_eq : z = ⌊Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 - ε / 16))⌋₊)
    (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_bd : ∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (hpool_hi : ∀ i : Fin k, ∀ p ∈ P.pool i,
      p.Coprime N ∧ Real.exp ((Real.log (N : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ≤ W)
    (hpMin4 : 4 ≤ Real.exp ((Real.log (N : ℝ)) ^ (ε / 8)))
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ (⌊2 * Real.log (N : ℝ)⌋₊ + 1))
    (F_J_R : ℕ → ℝ) (F_J F_q : ℕ → ℂ)
    (hFJ_cast : ∀ v, F_J v = (F_J_R v : ℂ))
    (hFJ_bd : ∀ v, |F_J_R v| ≤ 1) (hFq_bd : ∀ q, ‖F_q q‖ ≤ 1)
    (hF_supp : ∀ v, F_J v ≠ 0 → ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card)
    (hF_fac : ∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F_J (a * q) = F_q q)
    (hTypeI : ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime N → (q : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) →
      N₁ ≤ N₂ → q * N₂ < N →
      |∑ c ∈ Finset.Ioc N₁ N₂,
        if c.Coprime N ∧ ChowlaCore.isRough z c then F_J_R (N - q * c) else 0| ≤
        ((N₂ - N₁ : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ))
    (hMaj :
      let L : ℝ := Real.log (N : ℝ)
      ∀ (M N' : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W ≤ M → W ≤ N' → M * N' ≤ N →
        (∀ u ∈ Finset.Ioc N' (2 * N'), ‖β u‖ ≤ L ^ (1 : ℝ)) →
        (∀ u ∈ Finset.Ioc N' (2 * N'), β u ≠ 0 → u.Coprime N) →
        j ∈ Finset.Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMajor.majSum P N M N' z j A0 L β‖ ≤ (N : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos))
    (hMin :
      let L : ℝ := Real.log (N : ℝ)
      let α : ℕ → ℂ := fun m =>
        (if m.Coprime N then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 z m
      ∀ (M N' : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W ≤ M → W ≤ N' → M * N' ≤ N →
        (N : ℝ) / L ^ (A_pos + 5) ≤ ((M * N' : ℕ) : ℝ) →
        (∀ u ∈ Finset.Ioc N' (2 * N'), ‖β u‖ ≤ L ^ (1 : ℝ)) →
        (∀ u ∈ Finset.Ioc N' (2 * N'), β u ≠ 0 → u.Coprime N) →
        j ∈ Finset.Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMinor.minorSum P N M N' α β j A0 L‖ ≤ ((M * N' : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) :
    let L : ℝ := Real.log (N : ℝ)
    let κ : ℝ := 1 / L ^ A_box
    let K : ℕ := ⌈L / Real.log (1 + κ)⌉₊ + 1
    let α₀ : ℕ → ℝ := fun m =>
      if m.Coprime N ∧ ChowlaCore.isRough z m then (ArithmeticFunction.moebius m : ℝ) else 0
    let β₀ : ℕ → ℝ := fun u =>
      if u.Coprime N ∧ ChowlaCore.isRough z u then
        ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r
      else 0
    |∑ m ∈ Finset.Ioo W N, ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
      α₀ m * β₀ u * F_J_R (N - m * u)| ≤
      (9 * L * (N : ℝ) * κ ^ 2 * (K : ℝ) + 4 * L * (N : ℝ) / (W : ℝ)) +
      ((K : ℝ) * (2 * L) *
        (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (N : ℝ) * L ^ (-A_pos / 2) +
         8 * (k : ℝ) * L * (N : ℝ) / Real.exp (L ^ (ε / 8)) +
         (N : ℝ) * L ^ (1 - A_pos - 5))) +
      (2 * L ^ 2 * (N : ℝ) / (W : ℝ)) +
      (2 * L * ((N : ℝ) * (1 + L) / L ^ A_t + (2 * W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) +
       L * ((N : ℝ) * (1 + L) ^ 2 / L ^ A_t + (2 * W : ℝ) * (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ))) := by
  intro L κ K α₀ β₀
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hW1 : 1 ≤ W := by omega
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 / 4 := by
    dsimp [κ]
    have h4 : (4 : ℝ) ≤ L ^ A_box := by
      calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hL4 zero_le_one
        _ ≤ L ^ A_box := Real.rpow_le_rpow_of_exponent_le hL1 hAbox
    exact one_div_le_one_div_of_le (by norm_num) h4
  -- Pointwise bounds on α₀ and β₀
  have hα₀_bd : ∀ m, |α₀ m| ≤ 1 := fun m => by
    dsimp only [α₀]; split_ifs
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    · simp
  have hβ₀_bd : ∀ u, u < N → |β₀ u| ≤ L := fun u hu => by
    dsimp only [β₀]; split_ifs with hc
    · have hu1 : 1 ≤ u := hc.2.1
      have hnn : 0 ≤ ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      rw [abs_of_nonneg hnn]
      calc _ ≤ ∑ r ∈ u.divisors, ArithmeticFunction.vonMangoldt r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              ArithmeticFunction.vonMangoldt_nonneg
        _ = Real.log (u : ℝ) := ArithmeticFunction.vonMangoldt_sum
        _ ≤ L := Real.log_le_log (Nat.cast_pos.mpr hu1) (by exact_mod_cast hu.le)
    · simp [hLpos.le]
  -- Geometric grid pt b = geomPt W κ b covers [W, N - 1]
  let pt : ℕ → ℕ := ChowlaBoxRamare.geomPt W κ
  have hpt_mono : ∀ a b, a ≤ b → pt a ≤ pt b := fun a b hab => ChowlaBoxRamare.geomPt_mono hκ0.le hab
  have hpt_ge_W : ∀ b, W ≤ pt b := fun b => by
    have := hpt_mono 0 b (Nat.zero_le b)
    dsimp only [pt] at this
    rwa [ChowlaBoxRamare.geomPt_zero] at this
  have hN_le_ptK : N - 1 ≤ pt K := by
    have hlog1 : 0 < Real.log (1 + κ) := Real.log_pos (by linarith)
    have hK_ge : L / Real.log (1 + κ) ≤ (K : ℝ) := by
      have : L / Real.log (1 + κ) ≤ (⌈L / Real.log (1 + κ)⌉₊ : ℝ) := Nat.le_ceil _
      have : (⌈L / Real.log (1 + κ)⌉₊ : ℝ) ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
      linarith
    have hpow : (N : ℝ) ≤ (1 + κ) ^ K := by
      have h1 : L ≤ (K : ℝ) * Real.log (1 + κ) := (div_le_iff₀ hlog1).mp hK_ge
      calc (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
        _ ≤ Real.exp ((K : ℝ) * Real.log (1 + κ)) := Real.exp_le_exp.mpr h1
        _ = (1 + κ) ^ K := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    unfold pt ChowlaBoxRamare.geomPt
    refine Nat.le_floor ?_
    have h1 : (N : ℝ) ≤ (W : ℝ) * (1 + κ) ^ K := by
      have hW1R : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + κ) K]
    have hNsub : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    exact hNsub.trans h1
  -- Swap m and u, then partition u ∈ Ioc W (N - 1) into blocks I_b
  let Ib : ℕ → Finset ℕ := fun b => (Finset.Ioc (pt b) (pt (b + 1))).filter (fun u => u < N)
  let Ub : ℕ → ℕ := fun b => (N - 1) / pt (b + 1)
  have hswap_mu :
      (∑ m ∈ Finset.Ioo W N, ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
        α₀ m * β₀ u * F_J_R (N - m * u)) =
      ∑ u ∈ Finset.Ioc W (N - 1), ∑ m ∈ Finset.Ioc W ((N - 1) / u),
        α₀ m * β₀ u * F_J_R (N - m * u) := by
    have hIoo_eq : Finset.Ioo W N = Finset.Ioc W (N - 1) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_Ioc]; omega
    rw [hIoo_eq]
    have h1 : ∀ m ∈ Finset.Ioc W (N - 1),
        (∑ u ∈ (Finset.Ioc W (N - 1)).filter (fun u => m * u < N), α₀ m * β₀ u * F_J_R (N - m * u)) =
        ∑ u ∈ Finset.Ioc W (N - 1), if m * u < N then α₀ m * β₀ u * F_J_R (N - m * u) else 0 := by
      intro m _; rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    have hu_pos : 0 < u := by have := (Finset.mem_Ioc.mp hu).1; omega
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hWm, _⟩, hmu⟩
      exact ⟨hWm, (Nat.le_div_iff_mul_le hu_pos).mpr (by omega)⟩
    · rintro ⟨hWm, hmdiv⟩
      have hmul : m * u ≤ N - 1 := (Nat.le_div_iff_mul_le hu_pos).mp hmdiv
      have hm_le : m ≤ N - 1 := le_trans (Nat.le_mul_of_pos_right m hu_pos) hmul
      exact ⟨⟨hWm, hm_le⟩, by omega⟩
  -- Partition u ∈ Ioc W (N - 1) into b ∈ range K, u ∈ Ib b
  have hpart_u : ∀ g : ℕ → ℝ,
      ∑ u ∈ Finset.Ioc W (N - 1), g u = ∑ b ∈ Finset.range K, ∑ u ∈ Ib b, g u := by
    intro g
    have hC := ChowlaBoxRamare.Ioc_partition_geomPt hκ0.le hN_le_ptK (fun u => (g u : ℂ))
    have hre := congr_arg Complex.re hC
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp only [Ib, pt, Finset.mem_filter, Finset.mem_Ioc]; omega
  -- Split each block's m-sum into safe range Ioc W (Ub b) and boundary strip Ioc (max W (Ub b)) ((N-1)/u)
  have hsplit_safe : ∀ b ∈ Finset.range K, ∀ u ∈ Ib b,
      (∑ m ∈ Finset.Ioc W ((N - 1) / u), α₀ m * β₀ u * F_J_R (N - m * u)) =
      (∑ m ∈ Finset.Ioc W (Ub b), α₀ m * β₀ u * F_J_R (N - m * u)) +
      (∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), α₀ m * β₀ u * F_J_R (N - m * u)) := by
    intro b _ u hu
    have hu_le : u ≤ pt (b + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).2
    have hu_pos : 0 < u := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1; omega
    have hUb_le : Ub b ≤ (N - 1) / u := Nat.div_le_div_left hu_le hu_pos
    by_cases hWUb : W ≤ Ub b
    · rw [max_eq_right hWUb]
      have hdisj : Disjoint (Finset.Ioc W (Ub b)) (Finset.Ioc (Ub b) ((N - 1) / u)) := by
        refine Finset.disjoint_left.mpr fun m hm1 hm2 => by
          have := (Finset.mem_Ioc.mp hm1).2; have := (Finset.mem_Ioc.mp hm2).1; omega
      have hunion : Finset.Ioc W ((N - 1) / u) =
          Finset.Ioc W (Ub b) ∪ Finset.Ioc (Ub b) ((N - 1) / u) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      rw [hunion, Finset.sum_union hdisj]
    · rw [max_eq_left (by omega)]
      have hempty : Finset.Ioc W (Ub b) = ∅ := by
        ext m; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty, zero_add]
  -- Define boundary sum, interior dyadic box sum, odd singleton sum, and bottom remainder sum
  let S_bdry : ℝ := ∑ b ∈ Finset.range K, ∑ u ∈ Ib b,
    ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), α₀ m * β₀ u * F_J_R (N - m * u)
  let T_b : ℕ → ℕ := fun b => if W ≤ Ub b then Nat.log 2 (Ub b / W) else 0
  let u_seq : ℕ → ℕ → ℕ := fun b t => Ub b / 2 ^ t
  let S_box : ℝ := ∑ b ∈ Finset.range K, ∑ t ∈ Finset.range (T_b b),
    ∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
      ∑ u ∈ Ib b, α₀ m * β₀ u * F_J_R (N - m * u)
  let S_odd : ℝ := ∑ b ∈ Finset.range K, ∑ t ∈ Finset.range (T_b b),
    if Odd (u_seq b t) then ∑ u ∈ Ib b, α₀ (u_seq b t) * β₀ u * F_J_R (N - u_seq b t * u) else 0
  let S_bot : ℝ := ∑ b ∈ Finset.range K, ∑ m ∈ Finset.Ioc W (u_seq b (T_b b)),
    ∑ u ∈ Ib b, α₀ m * β₀ u * F_J_R (N - m * u)
  have hdecomp :
      (∑ m ∈ Finset.Ioo W N, ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
        α₀ m * β₀ u * F_J_R (N - m * u)) = S_bdry + S_box + S_odd + S_bot := by
    rw [hswap_mu, hpart_u]
    have h1 : ∀ b ∈ Finset.range K,
        (∑ u ∈ Ib b, ∑ m ∈ Finset.Ioc W ((N - 1) / u), α₀ m * β₀ u * F_J_R (N - m * u)) =
        (∑ u ∈ Ib b, ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), α₀ m * β₀ u * F_J_R (N - m * u)) +
        (∑ m ∈ Finset.Ioc W (Ub b), ∑ u ∈ Ib b, α₀ m * β₀ u * F_J_R (N - m * u)) := by
      intro b hb
      rw [Finset.sum_congr rfl (hsplit_safe b hb), Finset.sum_add_distrib, add_comm]
      congr 1
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have h2 : ∀ b ∈ Finset.range K,
        (∑ m ∈ Finset.Ioc W (Ub b), ∑ u ∈ Ib b, α₀ m * β₀ u * F_J_R (N - m * u)) =
        (∑ t ∈ Finset.range (T_b b), ∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
          ∑ u ∈ Ib b, α₀ m * β₀ u * F_J_R (N - m * u)) +
        (∑ t ∈ Finset.range (T_b b), if Odd (u_seq b t) then
          ∑ u ∈ Ib b, α₀ (u_seq b t) * β₀ u * F_J_R (N - u_seq b t * u) else 0) +
        (∑ m ∈ Finset.Ioc W (u_seq b (T_b b)), ∑ u ∈ Ib b, α₀ m * β₀ u * F_J_R (N - m * u)) := by
      intro b _
      have hd := (ChowlaLiouvilleTop.dyadic_halving_decomp W (Ub b) hW1
        (fun m => ((∑ u ∈ Ib b, α₀ m * β₀ u * F_J_R (N - m * u) : ℝ) : ℂ))).2.2
      have hre := congr_arg Complex.re hd
      simp only [Complex.re_sum, Complex.add_re, Complex.ofReal_re] at hre
      rw [hre]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp [u_seq]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
    dsimp only [S_bdry, S_box, S_odd, S_bot]; ring
  rw [hdecomp]
  -- Bound 1: Boundary strip |S_bdry|
  have hSbdry_bd : |S_bdry| ≤ 9 * L * (N : ℝ) * κ ^ 2 * (K : ℝ) + 4 * L * (N : ℝ) / (W : ℝ) := by
    let lo : ℕ → ℕ := fun b => min (pt b) (N - 1)
    let hi : ℕ → ℕ := fun b => min (pt (b + 1)) (N - 1)
    have hIb_card_eq : ∀ b, (Ib b).card = hi b - lo b := by
      intro b
      have hEq : Ib b = Finset.Ioc (lo b) (hi b) := by
        ext u; simp only [Ib, lo, hi, Finset.mem_filter, Finset.mem_Ioc, lt_min_iff, le_min_iff]; omega
      rw [hEq, Nat.card_Ioc]
    have hper_b : ∀ b ∈ Finset.range K,
        |∑ u ∈ Ib b, ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), α₀ m * β₀ u * F_J_R (N - m * u)| ≤
        if pt b < N / W then
          9 * L * (N : ℝ) * κ ^ 2 + 2 * L * ((hi b - lo b : ℕ) : ℝ)
        else 0 := by
      intro b _
      by_cases hpt_lt : pt b < N / W
      · rw [if_pos hpt_lt]
        have hptb_pos : (0 : ℝ) < (pt b : ℝ) := Nat.cast_pos.mpr (by have := hpt_ge_W b; omega)
        have hpt_3k : (pt (b + 1) : ℝ) ≤ (1 + 3 * κ) * (pt b : ℝ) :=
          ChowlaBoxRamare.geomPt_succ_le_three_mul hW4 hκ0 hκ1 hκW b
        have hIb_le_3k : ((Ib b).card : ℝ) ≤ 3 * κ * (pt b : ℝ) := by
          have h1 : (Ib b).card ≤ pt (b + 1) - pt b := by
            have hsub : Ib b ⊆ Finset.Ioc (pt b) (pt (b + 1)) := Finset.filter_subset _ _
            exact (Finset.card_le_card hsub).trans_eq (Nat.card_Ioc _ _)
          have h2 : ((pt (b + 1) - pt b : ℕ) : ℝ) = (pt (b + 1) : ℝ) - (pt b : ℝ) :=
            Nat.cast_sub (hpt_mono b (b + 1) (Nat.le_succ b))
          have h3 : ((Ib b).card : ℝ) ≤ (pt (b + 1) : ℝ) - (pt b : ℝ) := by
            rw [← h2]; exact_mod_cast h1
          linarith
        have hper_u : ∀ u ∈ Ib b,
            |∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), α₀ m * β₀ u * F_J_R (N - m * u)| ≤
            L * (3 * κ * ((N : ℝ) / (pt b : ℝ)) + 2) := by
          intro u hu
          have hu_lt_N : u < N := (Finset.mem_filter.mp hu).2
          have hu_gt : pt b < u := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
          have hcard_m : ((Finset.Ioc (max W (Ub b)) ((N - 1) / u)).card : ℝ) ≤
              3 * κ * ((N : ℝ) / (pt b : ℝ)) + 2 := by
            have hle_diff : (Finset.Ioc (max W (Ub b)) ((N - 1) / u)).card ≤ (N - 1) / u - Ub b := by
              rw [Nat.card_Ioc]; exact Nat.sub_le_sub_left (le_max_right W (Ub b)) _
            have hdiv_hi : (((N - 1) / u : ℕ) : ℝ) ≤ (N : ℝ) / (pt b : ℝ) := by
              rw [le_div_iff₀ hptb_pos]
              have h1 : ((N - 1) / u) * pt b ≤ ((N - 1) / u) * u := Nat.mul_le_mul_left _ hu_gt.le
              have h2 : ((N - 1) / u) * u ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) u
              exact_mod_cast h1.trans (h2.trans (Nat.sub_le N 1))
            have hUb_lo : (N : ℝ) / ((1 + 3 * κ) * (pt b : ℝ)) - 2 ≤ (Ub b : ℝ) := by
              have hpt1_pos : (0 : ℝ) < (pt (b + 1) : ℝ) :=
                Nat.cast_pos.mpr (by have := hpt_ge_W (b + 1); omega)
              have h1 : ((N - 1 : ℕ) : ℝ) / (pt (b + 1) : ℝ) - 1 < (Ub b : ℝ) := by
                have hdiv_mod := Nat.div_add_mod (N - 1) (pt (b + 1))
                have hmod_lt : (((N - 1) % pt (b + 1) : ℕ) : ℝ) < (pt (b + 1) : ℝ) := by
                  exact_mod_cast Nat.mod_lt (N - 1) (by have := hpt_ge_W (b + 1); omega)
                have hcast : ((N - 1 : ℕ) : ℝ) = (pt (b + 1) : ℝ) * (Ub b : ℝ) + (((N - 1) % pt (b + 1) : ℕ) : ℝ) := by
                  exact_mod_cast hdiv_mod.symm
                have h2 : ((N - 1 : ℕ) : ℝ) / (pt (b + 1) : ℝ) = (Ub b : ℝ) + (((N - 1) % pt (b + 1) : ℕ) : ℝ) / (pt (b + 1) : ℝ) := by
                  rw [hcast]; field_simp [hpt1_pos.ne']
                have h3 : (((N - 1) % pt (b + 1) : ℕ) : ℝ) / (pt (b + 1) : ℝ) < 1 := (div_lt_one hpt1_pos).mpr hmod_lt
                linarith
              have h2 : (N : ℝ) / (pt (b + 1) : ℝ) - 1 ≤ ((N - 1 : ℕ) : ℝ) / (pt (b + 1) : ℝ) := by
                have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
                rw [hcast, sub_div]
                have : 1 / (pt (b + 1) : ℝ) ≤ 1 := by
                  rw [div_le_one hpt1_pos]; exact_mod_cast (by have := hpt_ge_W (b + 1); omega : 1 ≤ pt (b + 1))
                linarith
              have h3 : (N : ℝ) / ((1 + 3 * κ) * (pt b : ℝ)) ≤ (N : ℝ) / (pt (b + 1) : ℝ) :=
                div_le_div_of_nonneg_left hNpos.le hpt1_pos hpt_3k
              linarith
            have hdiff_frac : (N : ℝ) / (pt b : ℝ) - (N : ℝ) / ((1 + 3 * κ) * (pt b : ℝ)) ≤
                3 * κ * ((N : ℝ) / (pt b : ℝ)) := by
              have h1pos : 0 < 1 + 3 * κ := by linarith
              have heq : (N : ℝ) / (pt b : ℝ) - (N : ℝ) / ((1 + 3 * κ) * (pt b : ℝ)) =
                  (3 * κ / (1 + 3 * κ)) * ((N : ℝ) / (pt b : ℝ)) := by
                field_simp [hptb_pos.ne', h1pos.ne']; ring
              rw [heq]
              have hle : 3 * κ / (1 + 3 * κ) ≤ 3 * κ := div_le_self (by positivity) (by linarith)
              exact mul_le_mul_of_nonneg_right hle (by positivity)
            by_cases hle : Ub b ≤ (N - 1) / u
            · have hcast : (((N - 1) / u - Ub b : ℕ) : ℝ) = (((N - 1) / u : ℕ) : ℝ) - (Ub b : ℝ) :=
                Nat.cast_sub hle
              have hsub : ((Finset.Ioc (max W (Ub b)) ((N - 1) / u)).card : ℝ) ≤
                  (((N - 1) / u : ℕ) : ℝ) - (Ub b : ℝ) := by
                rw [← hcast]; exact_mod_cast hle_diff
              linarith
            · have : (N - 1) / u - Ub b = 0 := by omega
              have h0 : (Finset.Ioc (max W (Ub b)) ((N - 1) / u)).card = 0 := by omega
              rw [h0, Nat.cast_zero]; positivity
          calc |∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), α₀ m * β₀ u * F_J_R (N - m * u)|
              ≤ ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), |α₀ m * β₀ u * F_J_R (N - m * u)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), L := by
                refine Finset.sum_le_sum fun m _ => ?_
                rw [abs_mul, abs_mul]
                have h1 : |α₀ m| * |β₀ u| ≤ L := by
                  calc |α₀ m| * |β₀ u| ≤ 1 * L := mul_le_mul (hα₀_bd m) (hβ₀_bd u hu_lt_N) (abs_nonneg _) zero_le_one
                    _ = L := one_mul L
                exact (mul_le_mul h1 (hFJ_bd _) (abs_nonneg _) hLpos.le).trans_eq (mul_one L)
            _ = ((Finset.Ioc (max W (Ub b)) ((N - 1) / u)).card : ℝ) * L := by simp
            _ ≤ (3 * κ * ((N : ℝ) / (pt b : ℝ)) + 2) * L := mul_le_mul_of_nonneg_right hcard_m hLpos.le
            _ = L * (3 * κ * ((N : ℝ) / (pt b : ℝ)) + 2) := mul_comm _ _
        calc |∑ u ∈ Ib b, ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), α₀ m * β₀ u * F_J_R (N - m * u)|
            ≤ ∑ u ∈ Ib b, |∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), α₀ m * β₀ u * F_J_R (N - m * u)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u ∈ Ib b, L * (3 * κ * ((N : ℝ) / (pt b : ℝ)) + 2) := Finset.sum_le_sum hper_u
          _ = ((Ib b).card : ℝ) * (L * (3 * κ * ((N : ℝ) / (pt b : ℝ)))) +
              2 * L * ((Ib b).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (3 * κ * (pt b : ℝ)) * (L * (3 * κ * ((N : ℝ) / (pt b : ℝ)))) +
              2 * L * ((hi b - lo b : ℕ) : ℝ) := by
              have hIb_hi : ((hi b - lo b : ℕ) : ℝ) ≤ 3 * κ * (pt b : ℝ) := by rwa [← hIb_card_eq b]
              rw [hIb_card_eq b]
              exact add_le_add (mul_le_mul_of_nonneg_right hIb_hi (by positivity)) le_rfl
          _ = 9 * L * (N : ℝ) * κ ^ 2 + 2 * L * ((hi b - lo b : ℕ) : ℝ) := by
              field_simp [hptb_pos.ne']; ring
      · rw [if_neg hpt_lt]
        have hzero : ∀ u ∈ Ib b,
            ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), α₀ m * β₀ u * F_J_R (N - m * u) = 0 := by
          intro u hu
          have hu_gt : pt b < u := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
          have hdiv_le : (N - 1) / u ≤ W := by
            have h1 : N / W ≤ pt b := Nat.le_of_not_lt hpt_lt
            have h2 : N < (N / W + 1) * W := by
              have := Nat.div_add_mod N W
              have := Nat.mod_lt N (by omega : 0 < W)
              nlinarith
            have h3 : N ≤ u * W := by
              have : N / W + 1 ≤ u := by omega
              have : (N / W + 1) * W ≤ u * W := Nat.mul_le_mul_right W this
              omega
            exact Nat.div_le_of_le_mul ((Nat.sub_le N 1).trans h3)
          have hempty : Finset.Ioc (max W (Ub b)) ((N - 1) / u) = ∅ := by
            ext m; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
            have := le_max_left W (Ub b); omega
          rw [hempty, Finset.sum_empty]
        rw [Finset.sum_eq_zero hzero, abs_zero]
    set S_small := (Finset.range K).filter (fun b => pt b < N / W)
    have hhi_max : ∀ b ∈ S_small, hi b ≤ 2 * (N / W) := by
      intro b hb
      have hlt : pt b < N / W := (Finset.mem_filter.mp hb).2
      have h2 : pt (b + 1) ≤ 2 * pt b := ChowlaBoxRamare.geomPt_succ_le_two_mul hW4 hκ0.le (by linarith) b
      exact (min_le_left _ _).trans (by omega)
    have hsum_hi : ∑ b ∈ S_small, ((hi b - lo b : ℕ) : ℝ) ≤ 2 * ((N : ℝ) / (W : ℝ)) := by
      have h1 := sum_chain_diff_le lo hi id
        (fun b _ => min_le_min_right (N - 1) (hpt_mono b (b + 1) (Nat.le_succ b)))
        (fun _ _ => rfl) monotone_id S_small (Finset.filter_subset _ _) hhi_max
      refine h1.trans ?_
      have hdiv : ((N / W : ℕ) : ℝ) ≤ (N : ℝ) / (W : ℝ) := by
        rw [le_div_iff₀ hWpos]; exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N W)
      dsimp only [id]; push_cast; linarith
    calc |S_bdry|
        ≤ ∑ b ∈ Finset.range K, |∑ u ∈ Ib b, ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u),
            α₀ m * β₀ u * F_J_R (N - m * u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.range K, if pt b < N / W then
            9 * L * (N : ℝ) * κ ^ 2 + 2 * L * ((hi b - lo b : ℕ) : ℝ) else 0 :=
          Finset.sum_le_sum hper_b
      _ = ∑ b ∈ S_small, (9 * L * (N : ℝ) * κ ^ 2 + 2 * L * ((hi b - lo b : ℕ) : ℝ)) := by
          rw [← Finset.sum_filter]
      _ = (S_small.card : ℝ) * (9 * L * (N : ℝ) * κ ^ 2) + 2 * L * ∑ b ∈ S_small, ((hi b - lo b : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (K : ℝ) * (9 * L * (N : ℝ) * κ ^ 2) + 2 * L * (2 * ((N : ℝ) / (W : ℝ))) := by
          have hcard : (S_small.card : ℝ) ≤ (K : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range K)
          exact add_le_add (mul_le_mul_of_nonneg_right hcard (by positivity))
            (mul_le_mul_of_nonneg_left hsum_hi (by positivity))
      _ = 9 * L * (N : ℝ) * κ ^ 2 * (K : ℝ) + 4 * L * (N : ℝ) / (W : ℝ) := by ring
  -- Bound 2: Interior dyadic boxes |S_box| via typeII_single_dyadic_box_bound
  have hSbox_bd :
      |S_box| ≤ (K : ℝ) * (2 * L) *
        (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (N : ℝ) * L ^ (-A_pos / 2) +
         8 * (k : ℝ) * L * (N : ℝ) / Real.exp (L ^ (ε / 8)) +
         (N : ℝ) * L ^ (1 - A_pos - 5)) := by
    set boxBd : ℝ :=
      6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (N : ℝ) * L ^ (-A_pos / 2) +
      8 * (k : ℝ) * L * (N : ℝ) / Real.exp (L ^ (ε / 8)) +
      (N : ℝ) * L ^ (1 - A_pos - 5)
    have hboxBd_nn : 0 ≤ boxBd := by dsimp [boxBd]; positivity
    have hTb_le : ∀ b, (T_b b : ℝ) ≤ 2 * L := by
      intro b
      dsimp only [T_b]
      split_ifs with hWUb
      · have hle : Ub b / W ≤ N := (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le N 1))
        have hlog_le : Nat.log 2 (Ub b / W) ≤ Nat.log 2 N := Nat.log_mono_right hle
        have h2pow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
        have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ L :=
          Real.log_le_log (by positivity) (by exact_mod_cast h2pow)
        rw [Real.log_pow] at hlog
        have h2 := log_two_gt_half
        have hN2 : (Nat.log 2 N : ℝ) ≤ 2 * L := by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
        exact (Nat.cast_le.mpr hlog_le).trans hN2
      · simp; positivity
    have hper_bt : ∀ b ∈ Finset.range K, ∀ t ∈ Finset.range (T_b b),
        |∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
          ∑ u ∈ Ib b, α₀ m * β₀ u * F_J_R (N - m * u)| ≤ boxBd := by
      intro b _ t ht
      have ht_lt : t < T_b b := Finset.mem_range.mp ht
      have hd := (ChowlaLiouvilleTop.dyadic_halving_decomp W (Ub b) hW1 (fun _ => (0 : ℂ))).1 t ht_lt
      set M_t := u_seq b (t + 1)
      set N_b := pt b
      have hMt_ge_W : W ≤ M_t := hd.1
      have h2Mt_le : 2 * M_t ≤ Ub b := hd.2
      have hNb_ge_W : W ≤ N_b := hpt_ge_W b
      have hMN_le : M_t * N_b ≤ N := by
        have h1 : M_t * N_b ≤ Ub b * pt (b + 1) :=
          Nat.mul_le_mul (by omega) (hpt_mono b (b + 1) (Nat.le_succ b))
        have h2 : Ub b * pt (b + 1) ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) (pt (b + 1))
        omega
      let β_b : ℕ → ℂ := fun u => if u ∈ Ib b then (β₀ u : ℂ) else 0
      have hβ_bd : ∀ u ∈ Finset.Ioc N_b (2 * N_b), ‖β_b u‖ ≤ L ^ (1 : ℝ) := by
        intro u _
        rw [Real.rpow_one]
        dsimp only [β_b]
        split_ifs with huIb
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact hβ₀_bd u (Finset.mem_filter.mp huIb).2
        · simp [hLpos.le]
      have hβ_cop : ∀ u ∈ Finset.Ioc N_b (2 * N_b), β_b u ≠ 0 → u.Coprime N := by
        intro u _ hne
        dsimp only [β_b] at hne
        split_ifs at hne with huIb
        · dsimp only [β₀] at hne
          by_contra hnc
          simp [hnc] at hne
        · exact (hne rfl).elim
      have hmn_lt : ∀ m ∈ Finset.Ioc M_t (2 * M_t), ∀ u ∈ Finset.Ioc N_b (2 * N_b),
          β_b u ≠ 0 → m * u < N := by
        intro m hm u _ hne
        dsimp only [β_b] at hne
        by_cases huIb : u ∈ Ib b
        · have hm_le : m ≤ Ub b := (Finset.mem_Ioc.mp hm).2.trans h2Mt_le
          have hu_le : u ≤ pt (b + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp huIb).1).2
          have h1 : m * u ≤ Ub b * pt (b + 1) := Nat.mul_le_mul hm_le hu_le
          have h2 : Ub b * pt (b + 1) ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) (pt (b + 1))
          omega
        · rw [if_neg huIb] at hne; exact (hne rfl).elim
      have hbox_C := ChowlaLiouvilleTop.typeII_single_dyadic_box_bound
        (ε := ε) (A0 := A0) (A_pos := A_pos) (C_beta := 1)
        (H := N) (h := N) (M := M_t) (N := N_b) (k := k)
        hε0 hN (by omega) (by omega) (by omega) hMN_le hApos (by norm_num) P hV_bd
        (fun i p hp => ⟨(hpool_hi i p hp).1, (hpool_hi i p hp).2.1, (hpool_hi i p hp).2.2.trans hMt_ge_W⟩)
        hpMin4 ha_lt β_b F_J F_q hβ_bd hmn_lt
        (fun v => by rw [hFJ_cast v, Complex.norm_real, Real.norm_eq_abs]; exact hFJ_bd v)
        hFq_bd hF_supp hF_fac
        (fun j hj => by
          rw [← hz_eq]
          exact hMaj M_t N_b β_b j hMt_ge_W hNb_ge_W hMN_le hβ_bd hβ_cop hj)
        (fun hMN_big j hj => by
          rw [← hz_eq]
          exact hMin M_t N_b β_b j hMt_ge_W hNb_ge_W hMN_le hMN_big hβ_bd hβ_cop hj)
      dsimp only at hbox_C
      rw [← hz_eq, Real.rpow_one] at hbox_C
      -- Identify the real sum with the complex sum in hbox_C
      have hsum_cast :
          ((∑ m ∈ Finset.Ioc M_t (2 * M_t), ∑ u ∈ Ib b, α₀ m * β₀ u * F_J_R (N - m * u) : ℝ) : ℂ) =
          ∑ m ∈ Finset.Ioc M_t (2 * M_t), ∑ u ∈ Finset.Ioc N_b (2 * N_b),
            ((if m.Coprime N then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
              GoldbachQuasiRh.q25 z m) * β_b u * F_J (N - m * u) := by
        push_cast
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hα_eq : (α₀ m : ℂ) =
            (if m.Coprime N then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
              GoldbachQuasiRh.q25 z m := by
          dsimp only [α₀, ChowlaCore.isRough, GoldbachQuasiRh.q25]
          by_cases h1 : m.Coprime N
          · by_cases h2 : ∀ p ∈ m.primeFactors, z < p
            · simp only [eq_true h1, eq_true hm1, eq_true h2, and_self, ↓reduceIte, one_mul, mul_one]; push_cast; rfl
            · simp only [eq_true h1, eq_true hm1, eq_false h2, and_false, ↓reduceIte, mul_zero, Complex.ofReal_zero]
          · simp only [eq_false h1, false_and, ↓reduceIte, zero_mul, Complex.ofReal_zero]
        have hIb_sub : Ib b ⊆ Finset.Ioc N_b (2 * N_b) := by
          intro u hu
          rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1 with ⟨hlo, hhi⟩
          have h2 : pt (b + 1) ≤ 2 * pt b := ChowlaBoxRamare.geomPt_succ_le_two_mul hW4 hκ0.le (by linarith) b
          exact Finset.mem_Ioc.mpr ⟨hlo, hhi.trans h2⟩
        rw [← Finset.sum_subset hIb_sub]
        · refine Finset.sum_congr rfl fun u hu => ?_
          rw [hα_eq, hFJ_cast]
          dsimp only [β_b]
          rw [if_pos hu]
        · intro u _ hunot
          dsimp only [β_b]; rw [if_neg hunot]; ring
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hsum_cast]
      exact hbox_C
    calc |S_box|
        ≤ ∑ b ∈ Finset.range K, |∑ t ∈ Finset.range (T_b b),
            ∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
              ∑ u ∈ Ib b, α₀ m * β₀ u * F_J_R (N - m * u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.range K, ∑ t ∈ Finset.range (T_b b),
            |∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
              ∑ u ∈ Ib b, α₀ m * β₀ u * F_J_R (N - m * u)| :=
          Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.range K, ∑ _t ∈ Finset.range (T_b b), boxBd :=
          Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun t ht => hper_bt b hb t ht
      _ = ∑ b ∈ Finset.range K, (T_b b : ℝ) * boxBd := by simp
      _ ≤ ∑ _b ∈ Finset.range K, (2 * L) * boxBd :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hTb_le b) hboxBd_nn
      _ = (K : ℝ) * (2 * L) * boxBd := by simp [mul_assoc]
  -- Bound 3: Odd singletons |S_odd| ≤ 2 * L^2 * N / W
  have hSodd_bd : |S_odd| ≤ 2 * L ^ 2 * (N : ℝ) / (W : ℝ) := by
    let lo : ℕ → ℕ := fun b => min (pt b) (N - 1)
    let hi : ℕ → ℕ := fun b => min (pt (b + 1)) (N - 1)
    have hIb_card_eq : ∀ b, (Ib b).card = hi b - lo b := by
      intro b
      have hEq : Ib b = Finset.Ioc (lo b) (hi b) := by
        ext u; simp only [Ib, lo, hi, Finset.mem_filter, Finset.mem_Ioc, lt_min_iff, le_min_iff]; omega
      rw [hEq, Nat.card_Ioc]
    have hTb_le : ∀ b, (T_b b : ℝ) ≤ 2 * L := by
      intro b
      dsimp only [T_b]
      split_ifs with hWUb
      · have hle : Ub b / W ≤ N := (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le N 1))
        have hlog_le : Nat.log 2 (Ub b / W) ≤ Nat.log 2 N := Nat.log_mono_right hle
        have h2pow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
        have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ L :=
          Real.log_le_log (by positivity) (by exact_mod_cast h2pow)
        rw [Real.log_pow] at hlog
        have h2 := log_two_gt_half
        have hN2 : (Nat.log 2 N : ℝ) ≤ 2 * L := by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
        exact (Nat.cast_le.mpr hlog_le).trans hN2
      · simp; positivity
    set S_act := (Finset.range K).filter (fun b => W ≤ Ub b)
    have hhi_max : ∀ b ∈ S_act, hi b ≤ N / W := by
      intro b hb
      have hWUb : W ≤ Ub b := (Finset.mem_filter.mp hb).2
      have h1 : W * pt (b + 1) ≤ Ub b * pt (b + 1) := Nat.mul_le_mul_right _ hWUb
      have h2 : Ub b * pt (b + 1) ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) (pt (b + 1))
      have h3 : pt (b + 1) ≤ N / W := (Nat.le_div_iff_mul_le hW1).mpr (by rw [mul_comm]; omega)
      exact (min_le_left _ _).trans h3
    have hsum_hi : ∑ b ∈ S_act, ((hi b - lo b : ℕ) : ℝ) ≤ (N : ℝ) / (W : ℝ) := by
      have h1 := sum_chain_diff_le lo hi id
        (fun b _ => min_le_min_right (N - 1) (hpt_mono b (b + 1) (Nat.le_succ b)))
        (fun _ _ => rfl) monotone_id S_act (Finset.filter_subset _ _) hhi_max
      refine h1.trans ?_
      rw [le_div_iff₀ hWpos]; exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N W)
    have hper_b : ∀ b ∈ Finset.range K,
        |∑ t ∈ Finset.range (T_b b),
          if Odd (u_seq b t) then ∑ u ∈ Ib b, α₀ (u_seq b t) * β₀ u * F_J_R (N - u_seq b t * u) else 0| ≤
        if W ≤ Ub b then (2 * L ^ 2) * ((hi b - lo b : ℕ) : ℝ) else 0 := by
      intro b _
      by_cases hWUb : W ≤ Ub b
      · rw [if_pos hWUb]
        have hper_t : ∀ t ∈ Finset.range (T_b b),
            |if Odd (u_seq b t) then ∑ u ∈ Ib b, α₀ (u_seq b t) * β₀ u * F_J_R (N - u_seq b t * u) else 0| ≤
            L * ((Ib b).card : ℝ) := by
          intro t _
          split_ifs
          · calc _ ≤ ∑ u ∈ Ib b, |α₀ (u_seq b t) * β₀ u * F_J_R (N - u_seq b t * u)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _u ∈ Ib b, L := by
                  refine Finset.sum_le_sum fun u hu => ?_
                  rw [abs_mul, abs_mul]
                  have h1 : |α₀ (u_seq b t)| * |β₀ u| ≤ L :=
                    (mul_le_mul (hα₀_bd _) (hβ₀_bd u (Finset.mem_filter.mp hu).2) (abs_nonneg _) zero_le_one).trans_eq (one_mul L)
                  exact (mul_le_mul h1 (hFJ_bd _) (abs_nonneg _) hLpos.le).trans_eq (mul_one L)
              _ = ((Ib b).card : ℝ) * L := by simp
              _ = L * ((Ib b).card : ℝ) := mul_comm _ _
          · simp; positivity
        calc _ ≤ ∑ t ∈ Finset.range (T_b b),
                |if Odd (u_seq b t) then ∑ u ∈ Ib b, α₀ (u_seq b t) * β₀ u * F_J_R (N - u_seq b t * u) else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ Finset.range (T_b b), L * ((Ib b).card : ℝ) := Finset.sum_le_sum hper_t
          _ = (T_b b : ℝ) * (L * ((Ib b).card : ℝ)) := by simp
          _ ≤ (2 * L) * (L * ((hi b - lo b : ℕ) : ℝ)) := by
              rw [hIb_card_eq b]
              exact mul_le_mul_of_nonneg_right (hTb_le b) (by positivity)
          _ = (2 * L ^ 2) * ((hi b - lo b : ℕ) : ℝ) := by ring
      · rw [if_neg hWUb]
        have h0 : T_b b = 0 := by simp [T_b, hWUb]
        rw [h0, Finset.range_zero, Finset.sum_empty, abs_zero]
    calc |S_odd|
        ≤ ∑ b ∈ Finset.range K, |∑ t ∈ Finset.range (T_b b),
            if Odd (u_seq b t) then ∑ u ∈ Ib b, α₀ (u_seq b t) * β₀ u * F_J_R (N - u_seq b t * u) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.range K, if W ≤ Ub b then (2 * L ^ 2) * ((hi b - lo b : ℕ) : ℝ) else 0 :=
          Finset.sum_le_sum hper_b
      _ = ∑ b ∈ S_act, (2 * L ^ 2) * ((hi b - lo b : ℕ) : ℝ) := by rw [← Finset.sum_filter]
      _ = (2 * L ^ 2) * ∑ b ∈ S_act, ((hi b - lo b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * L ^ 2) * ((N : ℝ) / (W : ℝ)) := mul_le_mul_of_nonneg_left hsum_hi (by positivity)
      _ = 2 * L ^ 2 * (N : ℝ) / (W : ℝ) := by ring
  -- Bound 4: Bottom remainder |S_bot| via TypeIEngine.typeII_bottom_vaughan_bound
  have hSbot_bd :
      |S_bot| ≤
      2 * L * ((N : ℝ) * (1 + L) / L ^ A_t + (2 * W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) +
      L * ((N : ℝ) * (1 + L) ^ 2 / L ^ A_t + (2 * W : ℝ) * (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
    refine typeII_bottom_vaughan_bound (by omega) hW1 h2W_le_N h2W2_le pt (fun b => u_seq b (T_b b))
      (fun b _ => hpt_mono b (b + 1) (Nat.le_succ b))
      (fun b _ => by
        by_cases hWUb : W ≤ Ub b
        · exact ((ChowlaLiouvilleTop.dyadic_halving_decomp W (Ub b) hW1 (fun _ => (0 : ℂ))).2.1 hWUb).2
        · have h0 : T_b b = 0 := by simp [T_b, hWUb]
          dsimp only [u_seq]; rw [h0, pow_zero, Nat.div_one]; omega)
      (fun b _ m hm => by
        have hm_le : m ≤ Ub b := by
          have h1 : m ≤ u_seq b (T_b b) := (Finset.mem_Ioc.mp hm).2
          have h2 : u_seq b (T_b b) ≤ Ub b := Nat.div_le_self _ _
          omega
        have h1 : m * min (pt (b + 1)) (N - 1) ≤ Ub b * pt (b + 1) :=
          Nat.mul_le_mul hm_le (min_le_left _ _)
        have h2 : Ub b * pt (b + 1) ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) (pt (b + 1))
        omega)
      F_J_R hTypeI
  -- Combine all four bounds by triangle inequality
  have h1 := abs_add_le (S_bdry + S_box + S_odd) S_bot
  have h2 := abs_add_le (S_bdry + S_box) S_odd
  have h3 := abs_add_le S_bdry S_box
  linarith

end KcOmegaParityExceptionalIntervalV2.TypeIIEngine
