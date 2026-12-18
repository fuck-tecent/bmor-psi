import Conjectures.TriangleLogSaving.SV1
import Conjectures.TriangleLogSaving.SF2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real Filter Finset Set MeasureTheory ArithmeticFunction
open scoped Topology Classical

namespace Conjectures.TriangleLogSaving.SV3Aux

noncomputable section

/-! ### Definitions matching `Conjectures.TriangleLogSaving.SV3` -/

def svV (a q : ℕ) : ℝ :=
  if Squarefree q ∧ Nat.Coprime q a then ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0

def svC (a n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p - 1) *
      ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)

def svM (a : ℕ) : ℝ :=
  6 / Real.pi ^ 2 * ∑' d : ℕ, svC a d / (d : ℝ)

def svRad (a : ℕ) : ℝ :=
  ∏ p ∈ a.primeFactors, (p : ℝ)

def svP (s : ℝ) (a : ℕ) : ℝ :=
  ∏ p ∈ a.primeFactors, (1 - (p : ℝ) ^ (-s))⁻¹

def svSq (k : ℕ) : ℝ :=
  if Squarefree k then 1 else 0

def svQ (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, svSq k

def svDelta (x h : ℝ) : ℝ :=
  (svQ (x + h) - svQ x) - (6 / Real.pi ^ 2) * h

def svVar (a X H : ℕ) : ℝ :=
  (∑ x ∈ Finset.Ico X (2 * X),
    ((∑ q ∈ Finset.Ioc x (x + H), svV a q) - (H : ℝ) * svM a) ^ 2) / (X : ℝ)

/-! ### Wrappers around `SV1` -/

lemma svV_conv {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    svV a n = ∑ d ∈ n.divisors, if Squarefree (n / d) then svC a d else 0 :=
  Conjectures.TriangleLogSaving.SV1.1 a n ha hn

lemma svC_summable_bound {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 0 < a →
      Summable (fun d : ℕ => |svC a d| * (d : ℝ) ^ (-s)) ∧
      (∑' d : ℕ, |svC a d| * (d : ℝ) ^ (-s)) ≤ C * svP s a := by
  obtain ⟨C, hC, H⟩ := Conjectures.TriangleLogSaving.SV1.2.1 s hs
  exact ⟨C, hC, fun a ha => ⟨(H a ha).1, (H a ha).2.1⟩⟩

lemma svC_div_summable {a : ℕ} (ha : 0 < a) :
    Summable (fun d : ℕ => svC a d / (d : ℝ)) := by
  obtain ⟨_, _, H⟩ := svC_summable_bound (s := 1) one_pos
  have h1 := (H a ha).1
  refine Summable.of_norm ?_
  refine h1.congr fun d => ?_
  by_cases hd : d = 0
  · subst hd; simp [svC]
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),
      Real.rpow_neg_one, div_eq_mul_inv]

lemma svP_ge_one {s : ℝ} (hs : 0 < s) (a : ℕ) : 1 ≤ svP s a := by
  unfold svP
  suffices ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) → 1 ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹ from
    this a.primeFactors fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert p t hpt ih =>
    intro hmem
    rw [Finset.prod_insert hpt]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmem p (Finset.mem_insert_self p t)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hr_pos : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos hp_pos (-s)
    have hr_lt1 : (p : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_inv₀ (by linarith) |>.mpr (by linarith))
      (ih fun q hq => hmem q (Finset.mem_insert_of_mem hq))

/-! ### Radical to `svP (1/4)` bound via elementary `Chebyshev.psi` -/

lemma log_inv_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 6 / 7) :
    Real.log (1 - u)⁻¹ ≤ 7 * u := by
  have h1u : 1 / 7 ≤ 1 - u := by linarith
  have hpos : 0 < (1 - u)⁻¹ := inv_pos.mpr (by linarith)
  have h1 : Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos hpos
  have h2 : (1 - u)⁻¹ - 1 = u / (1 - u) := by
    field_simp [(show 1 - u ≠ 0 by linarith)]
    ring
  have h3 : u / (1 - u) ≤ 7 * u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

lemma rpow_neg_quarter_le_six_sevenths {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 6 / 7 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))
  refine h1.trans ?_
  have hpos : 0 < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow4 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) ≤ (6 / 7 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra hgt
  push Not at hgt
  have h4 := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 6 / 7) (by norm_num : 4 ≠ 0)
  linarith

lemma sum_primes_rpow_neg_quarter_le {T : ℝ} (hT : 4 ≤ T) :
    (∑ p ∈ (Finset.Icc 2 ⌊T⌋₊).filter Nat.Prime, (p : ℝ) ^ (-(1 / 4 : ℝ))) ≤
      Real.sqrt T + 200 * T ^ (3 / 4 : ℝ) / Real.log T := by
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  let S := (Finset.Icc 2 ⌊T⌋₊).filter Nat.Prime
  let S1 := S.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt T)
  let S2 := S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt T)
  have hsplit : (∑ p ∈ S, (p : ℝ) ^ (-(1 / 4 : ℝ))) =
      (∑ p ∈ S1, (p : ℝ) ^ (-(1 / 4 : ℝ))) + ∑ p ∈ S2, (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp only [S1, S2]
    exact (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ Real.sqrt T)
      (fun p : ℕ => (p : ℝ) ^ (-(1 / 4 : ℝ)))).symm
  rw [hsplit]
  have hS1_le : (∑ p ∈ S1, (p : ℝ) ^ (-(1 / 4 : ℝ))) ≤ Real.sqrt T := by
    have hterm : ∀ p ∈ S1, (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      intro p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        exact_mod_cast (show 1 ≤ p by omega)
      exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
    have hsub : S1 ⊆ Finset.Icc 1 ⌊Real.sqrt T⌋₊ := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1.1).1).1
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hp1.2⟩
    calc (∑ p ∈ S1, (p : ℝ) ^ (-(1 / 4 : ℝ)))
        ≤ ∑ _p ∈ S1, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (S1.card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 ⌊Real.sqrt T⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊Real.sqrt T⌋₊ : ℝ) := by simp
      _ ≤ Real.sqrt T := Nat.floor_le (Real.sqrt_nonneg T)
  -- Dyadic decomposition of S2 on (√T, T]
  have hS2_le : (∑ p ∈ S2, (p : ℝ) ^ (-(1 / 4 : ℝ))) ≤ 200 * T ^ (3 / 4 : ℝ) / Real.log T := by
    let K : ℕ := ⌈T⌉₊ + 1
    have h2K : T < (2 : ℝ) ^ K := by
      have h1 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
      have h3 : (⌈T⌉₊ : ℝ) < (K : ℝ) := by dsimp only [K]; push_cast; linarith
      linarith
    -- Every p ∈ S2 lies in some dyadic block (T / 2^(k+1), T / 2^k] for k < K
    let blk : ℕ → Finset ℕ := fun k =>
      S2.filter (fun p => T / (2 : ℝ) ^ (k + 1) < (p : ℝ) ∧ (p : ℝ) ≤ T / (2 : ℝ) ^ k)
    have hcov : S2 ⊆ (Finset.range K).biUnion blk := by
      intro p hp
      have hp_S := (Finset.mem_filter.mp hp).1
      have hp_leT : (p : ℝ) ≤ T :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_S).1).2).trans
          (Nat.floor_le hT0.le)
      have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_S).1).1
        exact_mod_cast (show 1 ≤ p by omega)
      let Pset : Finset ℕ := (Finset.range K).filter (fun k => (p : ℝ) ≤ T / (2 : ℝ) ^ k)
      have h0mem : 0 ∈ Pset := by
        simp only [Pset, Finset.mem_filter, Finset.mem_range, pow_zero, div_one]
        exact ⟨Nat.succ_pos _, hp_leT⟩
      let k := Pset.max' ⟨0, h0mem⟩
      have hk_mem := Finset.max'_mem Pset ⟨0, h0mem⟩
      have hk_ltK : k < K := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
      have hk_le : (p : ℝ) ≤ T / (2 : ℝ) ^ k := (Finset.mem_filter.mp hk_mem).2
      have hk_gt : T / (2 : ℝ) ^ (k + 1) < (p : ℝ) := by
        by_cases hsucc : k + 1 < K
        · by_contra hle
          push Not at hle
          have hm : k + 1 ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsucc, hle⟩
          have := Finset.le_max' Pset (k + 1) hm
          omega
        · have hK_le : K ≤ k + 1 := not_lt.mp hsucc
          have hpow : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hK_le
          have hdiv : T / (2 : ℝ) ^ (k + 1) < 1 := by
            rw [div_lt_one (by positivity)]
            linarith
          linarith
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_ltK,
        Finset.mem_filter.mpr ⟨hp, hk_gt, hk_le⟩⟩
    have hblk_le : ∀ k : ℕ, (∑ p ∈ blk k, (p : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        (4 * (Real.log 4 + 4) / Real.log T) * T ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ k := by
      intro k
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hTk_pos : 0 < T / (2 : ℝ) ^ k := div_pos hT0 h2k_pos
      have hsum_log : (∑ p ∈ blk k, Real.log (p : ℝ)) ≤ (Real.log 4 + 4) * (T / (2 : ℝ) ^ k) := by
        have hsub : blk k ⊆ Finset.Ioc 0 ⌊T / (2 : ℝ) ^ k⌋₊ := by
          intro p hp
          have hp1 := Finset.mem_filter.mp hp
          have hp2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1.1).1).1).1
          exact Finset.mem_Ioc.mpr ⟨by omega, Nat.le_floor hp1.2.2⟩
        have h1 : (∑ p ∈ blk k, Real.log (p : ℝ)) = ∑ p ∈ blk k, ArithmeticFunction.vonMangoldt p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
          exact (ArithmeticFunction.vonMangoldt_apply_prime hpr).symm
        rw [h1]
        have h2 : (∑ p ∈ blk k, ArithmeticFunction.vonMangoldt p) ≤ Chebyshev.psi (T / (2 : ℝ) ^ k) := by
          unfold Chebyshev.psi
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
        exact h2.trans (Chebyshev.psi_le_const_mul_self hTk_pos.le)
      have hterm : ∀ p ∈ blk k, (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          ((T / (2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) * (2 / Real.log T)) * Real.log (p : ℝ) := by
        intro p hp
        have hp1 := Finset.mem_filter.mp hp
        have hp_gt_sqrt : Real.sqrt T < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp1.1).2
        have hp_log : Real.log T / 2 ≤ Real.log (p : ℝ) := by
          have h1 : Real.log (Real.sqrt T) ≤ Real.log (p : ℝ) :=
            Real.log_le_log (Real.sqrt_pos.mpr hT0) hp_gt_sqrt.le
          rw [Real.log_sqrt hT0.le] at h1
          exact h1
        have hp_rpow : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (T / (2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.rpow_neg (by linarith [hp1.2.1] : 0 ≤ (p : ℝ)),
            Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hp1.2.1.le (by norm_num))
        have hlog_ge1 : 1 ≤ (2 / Real.log T) * Real.log (p : ℝ) := by
          rw [mul_comm, ← mul_div_assoc, one_le_div hlogT]
          linarith
        calc (p : ℝ) ^ (-(1 / 4 : ℝ))
            ≤ (T / (2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) := hp_rpow
          _ ≤ (T / (2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) * ((2 / Real.log T) * Real.log (p : ℝ)) :=
              le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _) hlog_ge1
          _ = _ := by ring
      have hcomb : (T / (2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) * (T / (2 : ℝ) ^ k) ≤
          2 * T ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ k := by
        have h21 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
        have h1 : (T / (2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) =
            (2 : ℝ) ^ (1 / 4 : ℝ) * (T / (2 : ℝ) ^ k) ^ (-(1 / 4 : ℝ)) := by
          rw [h21, show T / (2 * (2 : ℝ) ^ k) = (2 : ℝ)⁻¹ * (T / (2 : ℝ) ^ k) by ring,
            Real.mul_rpow (by norm_num) hTk_pos.le,
            Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        rw [h1, mul_assoc]
        have h2 : (T / (2 : ℝ) ^ k) ^ (-(1 / 4 : ℝ)) * (T / (2 : ℝ) ^ k) =
            (T / (2 : ℝ) ^ k) ^ (3 / 4 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (T / (2 : ℝ) ^ k)]
          rw [← Real.rpow_add hTk_pos]
          norm_num
        rw [h2, Real.div_rpow hT0.le h2k_pos.le]
        have h2q : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have hpow_k : (T ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ)) =
            T ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ k := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(3 / 4 : ℝ))) k,
            ← Real.rpow_mul (by norm_num)]
          congr 2; ring
        rw [hpow_k]
        calc (2 : ℝ) ^ (1 / 4 : ℝ) * (T ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ k)
            ≤ 2 * (T ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ k) :=
              mul_le_mul_of_nonneg_right h2q (by positivity)
          _ = _ := by ring
      calc (∑ p ∈ blk k, (p : ℝ) ^ (-(1 / 4 : ℝ)))
          ≤ ∑ p ∈ blk k, ((T / (2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) * (2 / Real.log T)) * Real.log (p : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((T / (2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) * (2 / Real.log T)) * ∑ p ∈ blk k, Real.log (p : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((T / (2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) * (2 / Real.log T)) * ((Real.log 4 + 4) * (T / (2 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left hsum_log (by positivity)
        _ = (2 * (Real.log 4 + 4) / Real.log T) * ((T / (2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) * (T / (2 : ℝ) ^ k)) := by
            ring
        _ ≤ (2 * (Real.log 4 + 4) / Real.log T) * (2 * T ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ k) := by
            apply mul_le_mul_of_nonneg_left hcomb
            have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            positivity
        _ = (4 * (Real.log 4 + 4) / Real.log T) * T ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ k := by
            ring
    -- Geometric series sum for r = 2^(-3/4) <= 2/3
    let r : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hr_le : r ≤ 2 / 3 := by
      have hpow4 : r ^ (4 : ℕ) ≤ (2 / 3 : ℝ) ^ (4 : ℕ) := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      by_contra hgt
      push Not at hgt
      have h4 := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : 4 ≠ 0)
      linarith
    have hgeom : (∑ k ∈ Finset.range K, r ^ k) ≤ 3 := by
      rw [geom_sum_eq (by linarith : r ≠ 1)]
      have h1 : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        field_simp [(by linarith : r - 1 ≠ 0), (by linarith : 1 - r ≠ 0)]; ring
      rw [h1]
      calc (1 - r ^ K) / (1 - r) ≤ 1 / (1 - r) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le K]) (by linarith)
        _ ≤ 1 / (1 / 3) := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        _ = 3 := by norm_num
    have hlog4_le : Real.log 4 ≤ 2 := by
      have h1 : (4 : ℝ) ≤ Real.exp 2 := by
        have he := Real.add_one_le_exp (1 : ℝ)
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h1
        _ = 2 := Real.log_exp 2
    calc (∑ p ∈ S2, (p : ℝ) ^ (-(1 / 4 : ℝ)))
        ≤ ∑ p ∈ (Finset.range K).biUnion blk, (p : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ = ∑ k ∈ Finset.range K, ∑ p ∈ blk k, (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
          refine Finset.sum_biUnion fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) (by omega)
            have hdiv : T / (2 : ℝ) ^ k₂ ≤ T / (2 : ℝ) ^ (k₁ + 1) :=
              div_le_div_of_nonneg_left hT0.le (by positivity) hpow
            linarith
          · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) (by omega)
            have hdiv : T / (2 : ℝ) ^ k₁ ≤ T / (2 : ℝ) ^ (k₂ + 1) :=
              div_le_div_of_nonneg_left hT0.le (by positivity) hpow
            linarith
      _ ≤ ∑ k ∈ Finset.range K, (4 * (Real.log 4 + 4) / Real.log T) * T ^ (3 / 4 : ℝ) * r ^ k :=
          Finset.sum_le_sum fun k _ => hblk_le k
      _ = ((4 * (Real.log 4 + 4) / Real.log T) * T ^ (3 / 4 : ℝ)) * ∑ k ∈ Finset.range K, r ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((4 * (Real.log 4 + 4) / Real.log T) * T ^ (3 / 4 : ℝ)) * 3 := by
          apply mul_le_mul_of_nonneg_left hgeom
          have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          positivity
      _ ≤ 200 * T ^ (3 / 4 : ℝ) / Real.log T := by
          have hpos : 0 ≤ T ^ (3 / 4 : ℝ) / Real.log T := by positivity
          have : (4 * (Real.log 4 + 4) / Real.log T) * T ^ (3 / 4 : ℝ) * 3 =
              (12 * (Real.log 4 + 4)) * (T ^ (3 / 4 : ℝ) / Real.log T) := by ring
          rw [this]
          have : 200 * T ^ (3 / 4 : ℝ) / Real.log T = 200 * (T ^ (3 / 4 : ℝ) / Real.log T) := by ring
          rw [this]
          nlinarith
  linarith

lemma sv_rad_to_P {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a H : ℕ, 0 < a → 1 ≤ H →
      svRad a ≤ Real.exp ((Real.log (2 * (H : ℝ))) ^ (4 / 3 : ℝ)) →
      svP (1 / 4) a ≤ C * (H : ℝ) ^ δ := by
  -- For L = log(2H) large enough, 7 * (L^(2/3) + 201 * L / log(L^(4/3))) <= δ * L
  have ht1 : Tendsto (fun L : ℝ => L ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have ht2 : Tendsto (fun L : ℝ => (Real.log L)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hcomb : Tendsto (fun L : ℝ => 7 * (L ^ (-(1 / 3 : ℝ)) + 201 * (3 / 4) * (Real.log L)⁻¹))
      atTop (𝓝 0) := by
    have h0 := (ht1.add (ht2.const_mul (201 * (3 / 4)))).const_mul 7
    simpa using h0
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hcomb.eventually (gt_mem_nhds hδ))
  let L₁ : ℝ := max 4 L₀
  have hL₁4 : 4 ≤ L₁ := le_max_left _ _
  -- Bound svP (1/4) a when rad a <= exp(L₁^(4/3)) using SV1 part 3
  obtain ⟨C₁, hC₁, HC₁⟩ := Conjectures.TriangleLogSaving.SV1.2.2.1 (1 / 4) 1 (by norm_num) one_pos
  let C_small : ℝ := C₁ * Real.exp (L₁ ^ (4 / 3 : ℝ))
  let C : ℝ := max C_small (2 ^ δ)
  refine ⟨C, lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_right _ _), ?_⟩
  intro a H ha hH hrad
  let L : ℝ := Real.log (2 * (H : ℝ))
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  by_cases hsmall : L ≤ L₁
  · have hrad_bd : svRad a ≤ Real.exp (L₁ ^ (4 / 3 : ℝ)) :=
      hrad.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow hL_pos.le hsmall (by norm_num)))
    have hP_le : svP (1 / 4) a ≤ C₁ * svRad a := by
      have := HC₁ a ha
      rwa [Real.rpow_one] at this
    have hHδ : 1 ≤ (H : ℝ) ^ δ := Real.one_le_rpow hH1 hδ.le
    calc svP (1 / 4) a ≤ C₁ * svRad a := hP_le
      _ ≤ C₁ * Real.exp (L₁ ^ (4 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hrad_bd hC₁.le
      _ ≤ C := le_max_left _ _
      _ ≤ C * (H : ℝ) ^ δ := le_mul_of_one_le_right
          (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_right _ _)).le hHδ
  · have hL_ge : L₁ ≤ L := le_of_not_ge hsmall
    have hL4 : 4 ≤ L := hL₁4.trans hL_ge
    let T : ℝ := L ^ (4 / 3 : ℝ)
    have hT4 : 4 ≤ T := by
      calc (4 : ℝ) ≤ L := hL4
        _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hT_pos : 0 < T := by linarith
    have hlogT_eq : Real.log T = (4 / 3 : ℝ) * Real.log L := by
      dsimp only [T]
      rw [Real.log_rpow hL_pos]
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have hT34 : T ^ (3 / 4 : ℝ) = L := by
      dsimp only [T]
      rw [← Real.rpow_mul hL_pos.le]
      norm_num
    have hsqrtT : Real.sqrt T = L ^ (2 / 3 : ℝ) := by
      dsimp only [T]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]
      norm_num
    have hlogP : Real.log (svP (1 / 4) a) ≤ 7 * ∑ p ∈ a.primeFactors, (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
      unfold svP
      rw [Real.log_prod]
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
        exact log_inv_one_sub_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (rpow_neg_quarter_le_six_sevenths hp2)
      · intro p hp
        have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
        have hu := rpow_neg_quarter_le_six_sevenths hp2
        exact (inv_pos.mpr (by linarith)).ne'
    -- Split a.primeFactors at T
    let A1 := a.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ T)
    let A2 := a.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ T)
    have hsplit : (∑ p ∈ a.primeFactors, (p : ℝ) ^ (-(1 / 4 : ℝ))) =
        (∑ p ∈ A1, (p : ℝ) ^ (-(1 / 4 : ℝ))) + ∑ p ∈ A2, (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
      dsimp only [A1, A2]
      exact (Finset.sum_filter_add_sum_filter_not a.primeFactors (fun p : ℕ => (p : ℝ) ≤ T)
        (fun p : ℕ => (p : ℝ) ^ (-(1 / 4 : ℝ)))).symm
    have hA1 : (∑ p ∈ A1, (p : ℝ) ^ (-(1 / 4 : ℝ))) ≤ Real.sqrt T + 200 * T ^ (3 / 4 : ℝ) / Real.log T := by
      have hsub : A1 ⊆ (Finset.Icc 2 ⌊T⌋₊).filter Nat.Prime := by
        intro p hp
        have hp1 := Finset.mem_filter.mp hp
        have hpr := (Nat.mem_primeFactors.mp hp1.1).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hp1.2⟩, hpr⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (sum_primes_rpow_neg_quarter_le hT4)
    have hA2 : (∑ p ∈ A2, (p : ℝ) ^ (-(1 / 4 : ℝ))) ≤ T ^ (3 / 4 : ℝ) / Real.log T := by
      have hrad_log : (∑ p ∈ a.primeFactors, Real.log (p : ℝ)) ≤ T := by
        have hpos_rad : 0 < svRad a := by
          unfold svRad
          exact Finset.prod_pos fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
        have h1 : Real.log (svRad a) ≤ T := by
          have := Real.log_le_log hpos_rad hrad
          rwa [Real.log_exp] at this
        unfold svRad at h1
        rw [Real.log_prod fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero] at h1
        exact h1
      have hcard_bd : (A2.card : ℝ) * Real.log T ≤ T := by
        calc (A2.card : ℝ) * Real.log T = ∑ _p ∈ A2, Real.log T := by simp
          _ ≤ ∑ p ∈ A2, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp =>
              Real.log_le_log hT_pos (not_le.mp (Finset.mem_filter.mp hp).2).le
          _ ≤ ∑ p ∈ a.primeFactors, Real.log (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
                Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
          _ ≤ T := hrad_log
      have hTpow : T ^ (-(1 / 4 : ℝ)) * T = T ^ (3 / 4 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_add hT_pos]; norm_num
      calc (∑ p ∈ A2, (p : ℝ) ^ (-(1 / 4 : ℝ)))
          ≤ ∑ _p ∈ A2, T ^ (-(1 / 4 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpT : T < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
            rw [Real.rpow_neg (by linarith), Real.rpow_neg hT_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hT_pos _) (Real.rpow_le_rpow hT_pos.le hpT.le (by norm_num))
        _ = (A2.card : ℝ) * T ^ (-(1 / 4 : ℝ)) := by simp
        _ ≤ (T / Real.log T) * T ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right ((le_div_iff₀ hlogT_pos).mpr hcard_bd)
              (Real.rpow_nonneg hT_pos.le _)
        _ = T ^ (3 / 4 : ℝ) / Real.log T := by rw [← hTpow]; ring
    have hrate : 7 * (L ^ (-(1 / 3 : ℝ)) + 201 * (3 / 4) * (Real.log L)⁻¹) ≤ δ :=
      (hL₀ L ((le_max_right _ _).trans hL_ge)).le
    have hlog_final : Real.log (svP (1 / 4) a) ≤ δ * L := by
      have h1 : Real.sqrt T + 201 * T ^ (3 / 4 : ℝ) / Real.log T =
          (L ^ (-(1 / 3 : ℝ)) + 201 * (3 / 4) * (Real.log L)⁻¹) * L := by
        rw [hsqrtT, hT34, hlogT_eq]
        have hLp : L ^ (-(1 / 3 : ℝ)) * L = L ^ (2 / 3 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]; norm_num
        rw [add_mul, hLp]
        have hlogL0 : Real.log L ≠ 0 := (Real.log_pos (by linarith)).ne'
        field_simp [hlogL0]
      have h201 : 200 * T ^ (3 / 4 : ℝ) / Real.log T + T ^ (3 / 4 : ℝ) / Real.log T =
          201 * T ^ (3 / 4 : ℝ) / Real.log T := by ring
      calc Real.log (svP (1 / 4) a)
          ≤ 7 * (Real.sqrt T + 201 * T ^ (3 / 4 : ℝ) / Real.log T) := by
            linarith [hlogP, hsplit, hA1, hA2, h201]
        _ = (7 * (L ^ (-(1 / 3 : ℝ)) + 201 * (3 / 4) * (Real.log L)⁻¹)) * L := by rw [h1]; ring
        _ ≤ δ * L := mul_le_mul_of_nonneg_right hrate hL_pos.le
    have hP_pos : 0 < svP (1 / 4) a := lt_of_lt_of_le zero_lt_one (svP_ge_one (by norm_num) a)
    have hexp_le : svP (1 / 4) a ≤ Real.exp (δ * L) := by
      rw [← Real.exp_log hP_pos]
      exact Real.exp_le_exp.mpr hlog_final
    have hexp_eq : Real.exp (δ * L) = (2 : ℝ) ^ δ * (H : ℝ) ^ δ := by
      dsimp only [L]
      rw [mul_comm, ← Real.rpow_def_of_pos (by positivity : 0 < 2 * (H : ℝ)),
        Real.mul_rpow (by norm_num) (by positivity)]
    calc svP (1 / 4) a ≤ (2 : ℝ) ^ δ * (H : ℝ) ^ δ := hexp_le.trans_eq hexp_eq
      _ ≤ C * (H : ℝ) ^ δ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Large-`d` bound and discrete-to-continuous exact identity -/

lemma sv_large_d_bound {X H d : ℕ} (hX : 1 ≤ X) (hH : 1 ≤ H) (hHX : H ≤ X) (hd : H < d) :
    (∑ x ∈ Finset.Ico X (2 * X), svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) ^ 2) / (X : ℝ) ≤
      6 * ((H : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hHd_lt1 : (H : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast hd)
  have hHd_pos : 0 < (H : ℝ) / (d : ℝ) := div_pos (by exact_mod_cast (show 0 < H by omega)) hd_pos
  have h6pi : 6 / Real.pi ^ 2 ≤ 1 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  -- Count x in Ico X (2*X) where (x/d, (x+H)/d] contains an integer
  let Hit : Finset ℕ := (Finset.Ico X (2 * X)).filter (fun x =>
    ⌊(x : ℝ) / (d : ℝ)⌋₊ < ⌊((x : ℝ) + (H : ℝ)) / (d : ℝ)⌋₊)
  have hdiff_le1 : ∀ x : ℕ, ⌊((x : ℝ) + (H : ℝ)) / (d : ℝ)⌋₊ ≤ ⌊(x : ℝ) / (d : ℝ)⌋₊ + 1 := by
    intro x
    have h1 : ((x : ℝ) + (H : ℝ)) / (d : ℝ) < (⌊(x : ℝ) / (d : ℝ)⌋₊ : ℝ) + 2 := by
      have := Nat.lt_floor_add_one ((x : ℝ) / (d : ℝ))
      have : ((x : ℝ) + (H : ℝ)) / (d : ℝ) = (x : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ) := by ring
      linarith
    have h2 : ⌊((x : ℝ) + (H : ℝ)) / (d : ℝ)⌋₊ < ⌊(x : ℝ) / (d : ℝ)⌋₊ + 2 := by
      rw [Nat.floor_lt (by positivity)]
      push_cast
      exact h1
    omega
  have hQdiff : ∀ x : ℕ, 0 ≤ svQ ((x : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ)) - svQ ((x : ℝ) / (d : ℝ)) ∧
      svQ ((x : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ)) - svQ ((x : ℝ) / (d : ℝ)) ≤
        if ⌊(x : ℝ) / (d : ℝ)⌋₊ < ⌊((x : ℝ) + (H : ℝ)) / (d : ℝ)⌋₊ then 1 else 0 := by
    intro x
    have hadd : (x : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ) = ((x : ℝ) + (H : ℝ)) / (d : ℝ) := by ring
    rw [hadd]
    unfold svQ
    have hle : ⌊(x : ℝ) / (d : ℝ)⌋₊ ≤ ⌊((x : ℝ) + (H : ℝ)) / (d : ℝ)⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) H]) hd_pos.le)
    have hsub : Finset.Icc 1 ⌊(x : ℝ) / (d : ℝ)⌋₊ ⊆ Finset.Icc 1 ⌊((x : ℝ) + (H : ℝ)) / (d : ℝ)⌋₊ :=
      Finset.Icc_subset_Icc_right hle
    constructor
    · linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (f := svSq) fun k _ _ => by unfold svSq; split_ifs <;> norm_num]
    · split_ifs with hlt
      · have heq : ⌊((x : ℝ) + (H : ℝ)) / (d : ℝ)⌋₊ = ⌊(x : ℝ) / (d : ℝ)⌋₊ + 1 := by
          have := hdiff_le1 x; omega
        rw [heq]
        have hins : Finset.Icc 1 (⌊(x : ℝ) / (d : ℝ)⌋₊ + 1) =
            insert (⌊(x : ℝ) / (d : ℝ)⌋₊ + 1) (Finset.Icc 1 ⌊(x : ℝ) / (d : ℝ)⌋₊) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
        have hsq1 : svSq (⌊(x : ℝ) / (d : ℝ)⌋₊ + 1) ≤ 1 := by unfold svSq; split_ifs <;> norm_num
        linarith
      · have heq : ⌊((x : ℝ) + (H : ℝ)) / (d : ℝ)⌋₊ = ⌊(x : ℝ) / (d : ℝ)⌋₊ := by omega
        rw [heq, sub_self]
  have hterm : ∀ x ∈ Finset.Ico X (2 * X),
      svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) ^ 2 ≤
        (if x ∈ Hit then 1 else 0) + ((H : ℝ) / (d : ℝ)) ^ 2 := by
    intro x hx
    unfold svDelta
    have hq := hQdiff x
    have hmean_nn : 0 ≤ (6 / Real.pi ^ 2) * ((H : ℝ) / (d : ℝ)) := by positivity
    have hmean_le : (6 / Real.pi ^ 2) * ((H : ℝ) / (d : ℝ)) ≤ (H : ℝ) / (d : ℝ) :=
      mul_le_of_le_one_left hHd_pos.le h6pi
    by_cases hmem : x ∈ Hit
    · simp only [hmem, ↓reduceIte]
      have hlt := (Finset.mem_filter.mp hmem).2
      simp only [hlt, ↓reduceIte] at hq
      have habs : |(svQ ((x : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ)) - svQ ((x : ℝ) / (d : ℝ))) -
          (6 / Real.pi ^ 2) * ((H : ℝ) / (d : ℝ))| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, one_pow] at hsq
      linarith [sq_nonneg ((H : ℝ) / (d : ℝ))]
    · simp only [hmem, ↓reduceIte, zero_add]
      have hnotlt : ¬ ⌊(x : ℝ) / (d : ℝ)⌋₊ < ⌊((x : ℝ) + (H : ℝ)) / (d : ℝ)⌋₊ :=
        fun h => hmem (Finset.mem_filter.mpr ⟨hx, h⟩)
      simp only [hnotlt, ↓reduceIte] at hq
      have hq0 : svQ ((x : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ)) - svQ ((x : ℝ) / (d : ℝ)) = 0 :=
        le_antisymm hq.2 hq.1
      rw [hq0, zero_sub, neg_sq]
      exact pow_le_pow_left₀ hmean_nn hmean_le 2
  -- Bound Hit.card <= 5 * X * H / d
  have hHit_card : (Hit.card : ℝ) ≤ 5 * (X : ℝ) * ((H : ℝ) / (d : ℝ)) := by
    -- If x ∈ Hit, there is k ≥ 1 with x < k * d ≤ x + H, so k ∈ Icc (X/d + 1) ((2*X + H)/d)
    let Kset : Finset ℕ := Finset.Icc (X / d + 1) ((2 * X + H) / d)
    have hsub : Hit ⊆ Kset.biUnion (fun k => Finset.Ico (k * d - H) (k * d)) := by
      intro x hx
      have hx1 := Finset.mem_filter.mp hx
      have hxIco := Finset.mem_Ico.mp hx1.1
      let k : ℕ := ⌊((x : ℝ) + (H : ℝ)) / (d : ℝ)⌋₊
      have hfl_x : ⌊(x : ℝ) / (d : ℝ)⌋₊ = x / d := by
        rw [Nat.floor_eq_iff (by positivity)]
        constructor
        · rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self x d
        · rw [div_lt_iff₀ hd_pos]
          have : x < (x / d + 1) * d := by
            have := Nat.lt_div_mul_add (a := x) (b := d) (by omega)
            linarith
          exact_mod_cast this
      have hfl_xH : k = (x + H) / d := by
        dsimp only [k]
        rw [Nat.floor_eq_iff (by positivity)]
        constructor
        · rw [le_div_iff₀ hd_pos]
          have : ((x + H) / d) * d ≤ x + H := Nat.div_mul_le_self (x + H) d
          exact_mod_cast this
        · rw [div_lt_iff₀ hd_pos]
          have : x + H < ((x + H) / d + 1) * d := by
            have := Nat.lt_div_mul_add (a := x + H) (b := d) (by omega)
            linarith
          exact_mod_cast this
      have hlt : x / d < k := by rw [← hfl_x]; exact hx1.2
      have hk_lo : X / d + 1 ≤ k := by
        have : X / d ≤ x / d := Nat.div_le_div_right hxIco.1
        omega
      have hk_hi : k ≤ (2 * X + H) / d := by
        rw [hfl_xH]
        exact Nat.div_le_div_right (by omega)
      have hx_lt_kd : x < k * d := by
        have : x < (x / d + 1) * d := by
          have := Nat.lt_div_mul_add (a := x) (b := d) (by omega)
          linarith
        have : (x / d + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
        omega
      have hkd_le : k * d ≤ x + H := by
        rw [hfl_xH]; exact Nat.div_mul_le_self (x + H) d
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩,
        Finset.mem_Ico.mpr ⟨by omega, hx_lt_kd⟩⟩
    have hcard_le : Hit.card ≤ Kset.card * H := by
      calc Hit.card ≤ (Kset.biUnion (fun k => Finset.Ico (k * d - H) (k * d))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ k ∈ Kset, (Finset.Ico (k * d - H) (k * d)).card := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Kset, H := Finset.sum_le_sum fun k _ => by simp; omega
        _ = Kset.card * H := by simp
    by_cases hKemp : Kset.card = 0
    · have hHit0 : Hit.card = 0 := by rw [hKemp, zero_mul] at hcard_le; omega
      rw [hHit0, Nat.cast_zero]; positivity
    · have hKpos : 1 ≤ Kset.card := Nat.one_le_iff_ne_zero.mpr hKemp
      have hK_le : X / d + 1 ≤ (2 * X + H) / d := by
        by_contra hlt
        push Not at hlt
        have : Kset = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this] at hKemp; exact hKemp rfl
      have h3X_ge_d : d ≤ 3 * X := by
        have h1 : 1 ≤ (2 * X + H) / d := (Nat.le_add_left 1 (X / d)).trans hK_le
        have h2 : d ≤ 2 * X + H := by
          have := Nat.div_mul_le_self (2 * X + H) d
          nlinarith
        omega
      have hK_eq : Kset.card = (2 * X + H) / d - X / d := by
        dsimp only [Kset]
        rw [Nat.card_Icc]
        omega
      have hK_real : (Kset.card : ℝ) ≤ 5 * (X : ℝ) / (d : ℝ) := by
        have h1 : ((2 * X + H) / d : ℕ) * d ≤ 2 * X + H := Nat.div_mul_le_self _ _
        have h2 : X < (X / d + 1) * d := by
          have := Nat.lt_div_mul_add (a := X) (b := d) (by omega); linarith
        have h3 : (Kset.card - 1) * d < X + H := by
          rw [hK_eq]
          have : ((2 * X + H) / d - X / d - 1) * d + (X / d + 1) * d = ((2 * X + H) / d) * d := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        have h3r : ((Kset.card : ℝ) - 1) * (d : ℝ) < (X : ℝ) + (H : ℝ) := by
          have : (((Kset.card - 1) * d : ℕ) : ℝ) < ((X + H : ℕ) : ℝ) := by exact_mod_cast h3
          rw [Nat.cast_mul, Nat.cast_sub hKpos, Nat.cast_one, Nat.cast_add] at this
          exact this
        have h4 : (Kset.card : ℝ) * (d : ℝ) ≤ (X : ℝ) + (H : ℝ) + (d : ℝ) := by linarith
        have h5 : (X : ℝ) + (H : ℝ) + (d : ℝ) ≤ 5 * (X : ℝ) := by
          have hHXr : (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast hHX
          have h3Xr : (d : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast h3X_ge_d
          linarith
        rw [le_div_iff₀ hd_pos]
        linarith
      have hcard_r : (Hit.card : ℝ) ≤ (Kset.card : ℝ) * (H : ℝ) := by exact_mod_cast hcard_le
      calc (Hit.card : ℝ) ≤ (Kset.card : ℝ) * (H : ℝ) := hcard_r
        _ ≤ (5 * (X : ℝ) / (d : ℝ)) * (H : ℝ) := mul_le_mul_of_nonneg_right hK_real (Nat.cast_nonneg _)
        _ = 5 * (X : ℝ) * ((H : ℝ) / (d : ℝ)) := by ring
  calc (∑ x ∈ Finset.Ico X (2 * X), svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) ^ 2) / (X : ℝ)
      ≤ (∑ x ∈ Finset.Ico X (2 * X), ((if x ∈ Hit then (1 : ℝ) else 0) + ((H : ℝ) / (d : ℝ)) ^ 2)) / (X : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) hX_pos.le
    _ = ((Hit.card : ℝ) + (X : ℝ) * ((H : ℝ) / (d : ℝ)) ^ 2) / (X : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const,
          Nat.card_Ico, show 2 * X - X = X by omega, nsmul_eq_mul]
    _ ≤ (5 * (X : ℝ) * ((H : ℝ) / (d : ℝ)) + (X : ℝ) * ((H : ℝ) / (d : ℝ))) / (X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hX_pos.le
        have hsq : ((H : ℝ) / (d : ℝ)) ^ 2 ≤ (H : ℝ) / (d : ℝ) := by nlinarith
        nlinarith
    _ = 6 * ((H : ℝ) / (d : ℝ)) := by field_simp [hX_pos.ne']; ring

lemma sv_discrete_eq_continuous {X H d : ℕ} (hX : 1 ≤ X) (hd : 1 ≤ d) :
    (∑ x ∈ Finset.Ico X (2 * X), svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) ^ 2) / (X : ℝ) =
      (∫ u in Set.Icc ((X : ℝ) / (d : ℝ)) (2 * ((X : ℝ) / (d : ℝ))),
        svDelta u ((H : ℝ) / (d : ℝ)) ^ 2) / ((X : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  -- For any integer n and θ ∈ [0, 1), ⌊(n + θ)/d⌋₊ = ⌊n/d⌋₊
  have hfl_const : ∀ (n : ℕ) (u : ℝ), (n : ℝ) / (d : ℝ) ≤ u → u < ((n + 1 : ℕ) : ℝ) / (d : ℝ) →
      ⌊u⌋₊ = ⌊(n : ℝ) / (d : ℝ)⌋₊ := by
    intro n u h1 h2
    have hfl_n : ⌊(n : ℝ) / (d : ℝ)⌋₊ = n / d := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self n d
      · rw [div_lt_iff₀ hd_pos]
        have : n < (n / d + 1) * d := by
          have := Nat.lt_div_mul_add (a := n) (b := d) (by omega); linarith
        exact_mod_cast this
    rw [hfl_n, Nat.floor_eq_iff (le_trans (by positivity) h1)]
    constructor
    · have : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self n d
      exact this.trans h1
    · have hle : n + 1 ≤ (n / d + 1) * d := by
        have := Nat.lt_div_mul_add (a := n) (b := d) (by omega)
        rw [Nat.add_mul, one_mul]; omega
      have hdiv : ((n + 1 : ℕ) : ℝ) / (d : ℝ) ≤ ((n / d + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hd_pos]; exact_mod_cast hle
      have : u < ((n / d + 1 : ℕ) : ℝ) := h2.trans_le hdiv
      push_cast at this
      exact this
  have hpiece : ∀ x : ℕ,
      (∫ u in ((x : ℝ) / (d : ℝ))..(((x + 1 : ℕ) : ℝ) / (d : ℝ)),
        svDelta u ((H : ℝ) / (d : ℝ)) ^ 2) =
        (1 / (d : ℝ)) * svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) ^ 2 := by
    intro x
    have ha_le : (x : ℝ) / (d : ℝ) ≤ ((x + 1 : ℕ) : ℝ) / (d : ℝ) := by
      apply div_le_div_of_nonneg_right _ hd_pos.le
      push_cast; linarith
    have hcongr : ∀ u ∈ Set.Ioo ((x : ℝ) / (d : ℝ)) (((x + 1 : ℕ) : ℝ) / (d : ℝ)),
        svDelta u ((H : ℝ) / (d : ℝ)) ^ 2 = svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) ^ 2 := by
      intro u hu
      have h1 : ⌊u⌋₊ = ⌊(x : ℝ) / (d : ℝ)⌋₊ := hfl_const x u hu.1.le hu.2
      have h2 : ⌊u + (H : ℝ) / (d : ℝ)⌋₊ = ⌊((x + H : ℕ) : ℝ) / (d : ℝ)⌋₊ := by
        apply hfl_const (x + H) (u + (H : ℝ) / (d : ℝ))
        · push_cast; linarith [show ((x : ℝ) + (H : ℝ)) / (d : ℝ) = (x : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ) by ring, hu.1]
        · have hu2 : u < ((x : ℝ) + 1) / (d : ℝ) := by simpa [Nat.cast_add, Nat.cast_one] using hu.2
          push_cast; linarith [show ((x : ℝ) + (H : ℝ) + 1) / (d : ℝ) = ((x : ℝ) + 1) / (d : ℝ) + (H : ℝ) / (d : ℝ) by ring, hu2]
      have h3 : ((x + H : ℕ) : ℝ) / (d : ℝ) = (x : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ) := by
        push_cast; ring
      unfold svDelta svQ
      rw [h1, h2, h3]
    have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioc ((x : ℝ) / (d : ℝ)) (((x + 1 : ℕ) : ℝ) / (d : ℝ)))),
        svDelta u ((H : ℝ) / (d : ℝ)) ^ 2 = svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) ^ 2 := by
      have hne_end : ({(((x + 1 : ℕ) : ℝ) / (d : ℝ))} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact measure_singleton _
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_end] with u hu hne
      exact hcongr u ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩
    rw [intervalIntegral.integral_of_le ha_le, MeasureTheory.integral_congr_ae hae,
      MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ha_le]
    push_cast
    field_simp [hd_pos.ne']
    ring
  have hint_piece : ∀ x : ℕ, IntervalIntegrable
      (fun u => svDelta u ((H : ℝ) / (d : ℝ)) ^ 2) volume
      ((x : ℝ) / (d : ℝ)) (((x + 1 : ℕ) : ℝ) / (d : ℝ)) := by
    intro x
    have ha_le : (x : ℝ) / (d : ℝ) ≤ ((x + 1 : ℕ) : ℝ) / (d : ℝ) := by
      apply div_le_div_of_nonneg_right _ hd_pos.le; push_cast; linarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le]
    have hae : (fun u => svDelta u ((H : ℝ) / (d : ℝ)) ^ 2) =ᵐ[volume.restrict (Set.Ioc ((x : ℝ) / (d : ℝ)) (((x + 1 : ℕ) : ℝ) / (d : ℝ)))]
        fun _ => svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) ^ 2 := by
      have hne_end : ({(((x + 1 : ℕ) : ℝ) / (d : ℝ))} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton _
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_end] with u hu hne
      have h1 : ⌊u⌋₊ = ⌊(x : ℝ) / (d : ℝ)⌋₊ := hfl_const x u hu.1.le (lt_of_le_of_ne hu.2 hne)
      have h2 : ⌊u + (H : ℝ) / (d : ℝ)⌋₊ = ⌊((x + H : ℕ) : ℝ) / (d : ℝ)⌋₊ := by
        apply hfl_const (x + H) (u + (H : ℝ) / (d : ℝ))
        · push_cast; linarith [show ((x : ℝ) + (H : ℝ)) / (d : ℝ) = (x : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ) by ring, hu.1]
        · have hu2 : u < ((x : ℝ) + 1) / (d : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one] using lt_of_le_of_ne hu.2 hne
          push_cast; linarith [show ((x : ℝ) + (H : ℝ) + 1) / (d : ℝ) = ((x : ℝ) + 1) / (d : ℝ) + (H : ℝ) / (d : ℝ) by ring, hu2]
      have h3 : ((x + H : ℕ) : ℝ) / (d : ℝ) = (x : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ) := by push_cast; ring
      unfold svDelta svQ
      rw [h1, h2, h3]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun_ae hae.symm
  have hsum_int : ∀ m : ℕ,
      (∫ u in ((X : ℝ) / (d : ℝ))..(((X + m : ℕ) : ℝ) / (d : ℝ)),
        svDelta u ((H : ℝ) / (d : ℝ)) ^ 2) =
      ∑ k ∈ Finset.range m,
        (∫ u in (((X + k : ℕ) : ℝ) / (d : ℝ))..(((X + k + 1 : ℕ) : ℝ) / (d : ℝ)),
          svDelta u ((H : ℝ) / (d : ℝ)) ^ 2) := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      have hi1 : IntervalIntegrable (fun u => svDelta u ((H : ℝ) / (d : ℝ)) ^ 2) volume
          ((X : ℝ) / (d : ℝ)) (((X + r : ℕ) : ℝ) / (d : ℝ)) := by
        clear ih
        induction r with
        | zero => simp
        | succ s ihs =>
          exact ihs.trans (hint_piece (X + s))
      rw [← Nat.add_assoc, Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals hi1 (hint_piece (X + r))]
  have h2X : ((X + X : ℕ) : ℝ) / (d : ℝ) = 2 * ((X : ℝ) / (d : ℝ)) := by push_cast; ring
  have hInt_eq : (∫ u in Set.Icc ((X : ℝ) / (d : ℝ)) (2 * ((X : ℝ) / (d : ℝ))),
        svDelta u ((H : ℝ) / (d : ℝ)) ^ 2) =
      (1 / (d : ℝ)) * ∑ x ∈ Finset.Ico X (2 * X), svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [div_pos hX_pos hd_pos] : (X : ℝ) / (d : ℝ) ≤ 2 * ((X : ℝ) / (d : ℝ))),
      ← h2X, hsum_int X]
    simp_rw [hpiece]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun k _ => X + k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro x hx; rw [Finset.mem_Ico] at hx; exact ⟨x - X, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  rw [hInt_eq]
  field_simp [hX_pos.ne', hd_pos.ne']

/-! ### Regime 1 (`1 ≤ h ≤ Y^(1/6)`): Unconditional `O(√h)` bound via `SF2` + `gcd/lcm` -/

lemma sum_inv_sq_tail_le (D : ℕ) :
    (∑' r : ℕ, if D < r then (1 : ℝ) / (r : ℝ) ^ 2 else 0) ≤
      if D = 0 then 2 else 2 / (D : ℝ) := by
  have hsum : Summable (fun r : ℕ => (1 : ℝ) / (r : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hsum_ite : Summable (fun r : ℕ => if D < r then (1 : ℝ) / (r : ℝ) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity)
      (fun r => by split_ifs; exact le_rfl; positivity) hsum
  have htel : ∀ N : ℕ, (∑ r ∈ Finset.Ioc D (D + N), (1 : ℝ) / (r : ℝ) ^ 2) ≤
      if D = 0 then 2 else 2 / (D : ℝ) := by
    intro N
    cases D with
    | zero =>
      simp only [↓reduceIte]
      have hterm : ∀ r : ℕ, 1 ≤ r → (1 : ℝ) / (r : ℝ) ^ 2 ≤
          if r = 1 then 1 else (1 : ℝ) / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ) := by
        intro r hr
        split_ifs with hr1
        · subst hr1; norm_num
        · have hr2 : 2 ≤ r := by omega
          have h1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          rw [h1]
          have hpos1 : (0 : ℝ) < (r : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
            linarith
          have hpos2 : (0 : ℝ) < (r : ℝ) := by positivity
          rw [div_sub_div _ _ hpos1.ne' hpos2.ne']
          have hnum : 1 * (r : ℝ) - ((r : ℝ) - 1) * 1 = 1 := by ring
          rw [hnum]
          apply div_le_div_of_nonneg_left zero_le_one (mul_pos hpos1 hpos2)
          nlinarith
      induction N with
      | zero => simp
      | succ m ih =>
        have h1 : (∑ r ∈ Finset.Ioc 0 (m + 1), (1 : ℝ) / (r : ℝ) ^ 2) ≤
            2 - 1 / ((m + 1 : ℕ) : ℝ) := by
          clear ih
          induction m with
          | zero => simp; norm_num
          | succ k ihk =>
            have hins : Finset.Ioc 0 (k + 2) = insert (k + 2) (Finset.Ioc 0 (k + 1)) := by
              ext r; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hins, Finset.sum_insert (by simp)]
            have hstep := hterm (k + 2) (by omega)
            have hne0 : k + 2 ≠ 1 := by omega
            simp only [hne0, ↓reduceIte] at hstep
            have hsub : k + 2 - 1 = k + 1 := by omega
            rw [hsub] at hstep
            linarith
        rw [zero_add]
        linarith [show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity]
    | succ d =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hterm : ∀ r : ℕ, d + 1 < r →
          (1 : ℝ) / (r : ℝ) ^ 2 ≤ (1 : ℝ) / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ) := by
        intro r hr
        have h1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        rw [h1]
        have hpos1 : (0 : ℝ) < (r : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
          linarith
        have hpos2 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
        rw [div_sub_div _ _ hpos1.ne' hpos2.ne']
        have hnum : 1 * (r : ℝ) - ((r : ℝ) - 1) * 1 = 1 := by ring
        rw [hnum]
        apply div_le_div_of_nonneg_left zero_le_one (mul_pos hpos1 hpos2)
        nlinarith
      have hle : (∑ r ∈ Finset.Ioc (d + 1) (d + 1 + N), (1 : ℝ) / (r : ℝ) ^ 2) ≤
          1 / ((d + 1 : ℕ) : ℝ) - 1 / ((d + 1 + N : ℕ) : ℝ) := by
        induction N with
        | zero => simp
        | succ k ihk =>
          have hins : Finset.Ioc (d + 1) (d + 1 + (k + 1)) =
              insert (d + 1 + (k + 1)) (Finset.Ioc (d + 1) (d + 1 + k)) := by
            ext r; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp)]
          have hstep := hterm (d + 1 + (k + 1)) (by omega)
          have hsub : d + 1 + (k + 1) - 1 = d + 1 + k := by omega
          rw [hsub] at hstep
          linarith
      have hdpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      linarith [show (0 : ℝ) ≤ 1 / ((d + 1 + N : ℕ) : ℝ) by positivity,
        show (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 2 / ((d + 1 : ℕ) : ℝ) by
          exact div_le_div_of_nonneg_right (by norm_num) hdpos.le]
  refine hsum_ite.tsum_le_of_sum_range_le fun M => ?_
  calc (∑ r ∈ Finset.range M, if D < r then (1 : ℝ) / (r : ℝ) ^ 2 else 0)
      ≤ ∑ r ∈ Finset.Ioc D (D + M), (1 : ℝ) / (r : ℝ) ^ 2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        exact Finset.mem_Ioc.mpr ⟨hr.2, by omega⟩
    _ ≤ if D = 0 then 2 else 2 / (D : ℝ) := htel M

lemma sum_sq_tail_divisors_le {D : ℕ} (hD : 1 ≤ D) {M : ℕ} :
    (∑ k ∈ Finset.Icc 1 M,
      (∑ r ∈ Finset.Ioc D M, if r ^ 2 ∣ k then (1 : ℝ) else 0) ^ 2) ≤
      24 * (M : ℝ) / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  -- Expand square and swap sum over k with sum over (r1, r2)
  have hexp : (∑ k ∈ Finset.Icc 1 M,
      (∑ r ∈ Finset.Ioc D M, if r ^ 2 ∣ k then (1 : ℝ) else 0) ^ 2) =
      ∑ r₁ ∈ Finset.Ioc D M, ∑ r₂ ∈ Finset.Ioc D M,
        (((Finset.Icc 1 M).filter (fun k => r₁ ^ 2 ∣ k ∧ r₂ ^ 2 ∣ k)).card : ℝ) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp_all
  rw [hexp]
  have hcard_lcm : ∀ r₁ r₂ : ℕ, 1 ≤ r₁ → 1 ≤ r₂ →
      (((Finset.Icc 1 M).filter (fun k => r₁ ^ 2 ∣ k ∧ r₂ ^ 2 ∣ k)).card : ℝ) ≤
        (M : ℝ) / ((Nat.lcm r₁ r₂ : ℝ) ^ 2) := by
    intro r₁ r₂ hr₁ hr₂
    let L : ℕ := Nat.lcm r₁ r₂
    have hL_pos : 0 < L := Nat.lcm_pos (by omega) (by omega)
    have hsub : (Finset.Icc 1 M).filter (fun k => r₁ ^ 2 ∣ k ∧ r₂ ^ 2 ∣ k) ⊆
        (Finset.Icc 1 (M / L ^ 2)).image (fun m => m * L ^ 2) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hdvd : L ^ 2 ∣ k := by
        let g := Nat.gcd r₁ r₂
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r₂ (by omega)
        have hr1 : g * (r₁ / g) = r₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₂)
        have hr2 : g * (r₂ / g) = r₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₂)
        have hL_eq : L = g * (r₁ / g) * (r₂ / g) := by
          have h1 : L * g = (g * (r₁ / g) * (r₂ / g)) * g := by
            calc L * g = r₁ * r₂ := Nat.lcm_mul_gcd r₁ r₂
              _ = (g * (r₁ / g)) * (g * (r₂ / g)) := by rw [hr1, hr2]
              _ = (g * (r₁ / g) * (r₂ / g)) * g := by ring
          exact Nat.eq_of_mul_eq_mul_right hg_pos h1
        have hg2_dvd : g ^ 2 ∣ k :=
          (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left r₁ r₂) 2).trans hk.2.1
        obtain ⟨k', hk'⟩ := hg2_dvd
        have hu2 : (r₁ / g) ^ 2 ∣ k' := by
          have h1 : g ^ 2 * (r₁ / g) ^ 2 ∣ g ^ 2 * k' := by
            rw [← mul_pow, hr1, ← hk']; exact hk.2.1
          exact (Nat.mul_dvd_mul_iff_left (pow_pos hg_pos 2)).mp h1
        have hv2 : (r₂ / g) ^ 2 ∣ k' := by
          have h1 : g ^ 2 * (r₂ / g) ^ 2 ∣ g ^ 2 * k' := by
            rw [← mul_pow, hr2, ← hk']; exact hk.2.2
          exact (Nat.mul_dvd_mul_iff_left (pow_pos hg_pos 2)).mp h1
        have hcop : Nat.Coprime ((r₁ / g) ^ 2) ((r₂ / g) ^ 2) :=
          (Nat.coprime_div_gcd_div_gcd hg_pos).pow 2 2
        have huv : (r₁ / g) ^ 2 * (r₂ / g) ^ 2 ∣ k' := hcop.mul_dvd_of_dvd_of_dvd hu2 hv2
        obtain ⟨q, hq⟩ := huv
        refine ⟨q, ?_⟩
        rw [hk', hq, hL_eq]; ring
      obtain ⟨m, rfl⟩ := hdvd
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hk
        omega
      have hm2 : m ≤ M / L ^ 2 := by
        rw [Nat.le_div_iff_mul_le (pow_pos hL_pos 2)]
        linarith [hk.1.2]
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, by ring⟩
    have hcard : ((Finset.Icc 1 M).filter (fun k => r₁ ^ 2 ∣ k ∧ r₂ ^ 2 ∣ k)).card ≤ M / L ^ 2 := by
      calc _ ≤ ((Finset.Icc 1 (M / L ^ 2)).image (fun m => m * L ^ 2)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (M / L ^ 2)).card := Finset.card_image_le
        _ = M / L ^ 2 := by simp
    have hdiv : ((M / L ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / ((L : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self M (L ^ 2)
    exact (Nat.cast_le.mpr hcard).trans hdiv
  -- Group (r₁, r₂) by g = Nat.gcd r₁ r₂
  have hsum_lcm : (∑ r₁ ∈ Finset.Ioc D M, ∑ r₂ ∈ Finset.Ioc D M, (1 : ℝ) / ((Nat.lcm r₁ r₂ : ℝ) ^ 2)) ≤
      24 / (D : ℝ) := by
    have hstep1 : (∑ r₁ ∈ Finset.Ioc D M, ∑ r₂ ∈ Finset.Ioc D M, (1 : ℝ) / ((Nat.lcm r₁ r₂ : ℝ) ^ 2)) ≤
        ∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ) ^ 2 *
          (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2 := by
      -- Map (r₁, r₂) -> (g, r₁/g, r₂/g) where g = gcd r₁ r₂
      let S : Finset (ℕ × ℕ) := (Finset.Ioc D M) ×ˢ (Finset.Ioc D M)
      let T : Finset (ℕ × ℕ × ℕ) :=
        (Finset.Icc 1 M).biUnion fun g =>
          ((Finset.Ioc (D / g) M) ×ˢ (Finset.Ioc (D / g) M)).image fun uv => (g, uv.1, uv.2)
      have hLHS : (∑ r₁ ∈ Finset.Ioc D M, ∑ r₂ ∈ Finset.Ioc D M, (1 : ℝ) / ((Nat.lcm r₁ r₂ : ℝ) ^ 2)) =
          ∑ p ∈ S, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) := by
        rw [Finset.sum_product]
      have hRHS : (∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ) ^ 2 *
            (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2) =
          ∑ q ∈ T, (1 : ℝ) / ((q.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2 : ℝ)) ^ 2 := by
        dsimp only [T]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_image]
          · rw [Finset.sum_product]
            simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
          · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2
        · intro g₁ _ g₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro q hq₁ hq₂
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq₁
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hq₂
          exact hne (Prod.mk.inj heq).1.symm
      rw [hLHS, hRHS]
      let φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
        let g := Nat.gcd p.1 p.2
        (g, p.1 / g, p.2 / g)
      have hmaps : ∀ p ∈ S, φ p ∈ T := by
        intro p hp
        rcases p with ⟨r₁, r₂⟩
        rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hp
        let g := Nat.gcd r₁ r₂
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r₂ (by omega)
        have hg_le : g ≤ M := (Nat.gcd_le_left r₂ (by omega)).trans hp.1.2
        have hu_gt : D / g < r₁ / g := by
          have hdiv1 : g ∣ r₁ := Nat.gcd_dvd_left r₁ r₂
          obtain ⟨u, hu⟩ := hdiv1
          have : r₁ / g = u := by rw [hu, Nat.mul_div_cancel_left _ hg_pos]
          rw [this]
          by_contra hle
          push Not at hle
          have : g * u ≤ g * (D / g) := Nat.mul_le_mul_left g hle
          have : g * (D / g) ≤ D := Nat.mul_div_le D g
          omega
        have hv_gt : D / g < r₂ / g := by
          have hdiv2 : g ∣ r₂ := Nat.gcd_dvd_right r₁ r₂
          obtain ⟨v, hv⟩ := hdiv2
          have : r₂ / g = v := by rw [hv, Nat.mul_div_cancel_left _ hg_pos]
          rw [this]
          by_contra hle
          push Not at hle
          have : g * v ≤ g * (D / g) := Nat.mul_le_mul_left g hle
          have : g * (D / g) ≤ D := Nat.mul_div_le D g
          omega
        refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_Icc.mpr ⟨by omega, hg_le⟩,
          Finset.mem_image.mpr ⟨(r₁ / g, r₂ / g),
            Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hu_gt, (Nat.div_le_self _ _).trans hp.1.2⟩,
              Finset.mem_Ioc.mpr ⟨hv_gt, (Nat.div_le_self _ _).trans hp.2.2⟩⟩, rfl⟩⟩
      have hinj : Set.InjOn φ S := by
        intro p₁ hp₁ p₂ hp₂ heq
        rcases p₁ with ⟨a₁, b₁⟩
        rcases p₂ with ⟨a₂, b₂⟩
        simp only [φ, Prod.mk.injEq] at heq
        have hg1 : a₁ = Nat.gcd a₁ b₁ * (a₁ / Nat.gcd a₁ b₁) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁)).symm
        have hg2 : a₂ = Nat.gcd a₂ b₂ * (a₂ / Nat.gcd a₂ b₂) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂)).symm
        have hb1 : b₁ = Nat.gcd a₁ b₁ * (b₁ / Nat.gcd a₁ b₁) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁)).symm
        have hb2 : b₂ = Nat.gcd a₂ b₂ * (b₂ / Nat.gcd a₂ b₂) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂)).symm
        exact Prod.ext (by rw [hg1, hg2, heq.2.1, heq.1]) (by rw [hb1, hb2, heq.2.2, heq.1])
      have hval : ∀ p ∈ S, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) =
          (1 : ℝ) / (((φ p).1 : ℝ) * ((φ p).2.1 : ℝ) * ((φ p).2.2 : ℝ)) ^ 2 := by
        intro p hp
        rcases p with ⟨r₁, r₂⟩
        rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hp
        let g := Nat.gcd r₁ r₂
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r₂ (by omega)
        have hmul : Nat.lcm r₁ r₂ * g = r₁ * r₂ := Nat.lcm_mul_gcd r₁ r₂
        have hr1 : g * (r₁ / g) = r₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₂)
        have hr2 : g * (r₂ / g) = r₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₂)
        have hlcm_eq : Nat.lcm r₁ r₂ = g * (r₁ / g) * (r₂ / g) := by
          have : Nat.lcm r₁ r₂ * g = (g * (r₁ / g) * (r₂ / g)) * g := by
            calc Nat.lcm r₁ r₂ * g = r₁ * r₂ := hmul
              _ = (g * (r₁ / g)) * (g * (r₂ / g)) := by rw [hr1, hr2]
              _ = (g * (r₁ / g) * (r₂ / g)) * g := by ring
          exact Nat.eq_of_mul_eq_mul_right hg_pos this
        dsimp only [φ]
        rw [hlcm_eq]
        push_cast
        rfl
      calc (∑ p ∈ S, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℝ) ^ 2))
          = ∑ p ∈ S, (1 : ℝ) / (((φ p).1 : ℝ) * ((φ p).2.1 : ℝ) * ((φ p).2.2 : ℝ)) ^ 2 :=
            Finset.sum_congr rfl hval
        _ = ∑ q ∈ S.image φ, (1 : ℝ) / ((q.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2 : ℝ)) ^ 2 :=
            (Finset.sum_image (f := fun q : ℕ × ℕ × ℕ =>
              (1 : ℝ) / ((q.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2 : ℝ)) ^ 2) hinj).symm
        _ ≤ ∑ q ∈ T, (1 : ℝ) / ((q.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2 : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              fun _ _ _ => by positivity
    -- Bound the sum over g by splitting g ≤ D and g > D
    have htail_Ioc : ∀ K : ℕ, (∑ u ∈ Finset.Ioc K M, (1 : ℝ) / (u : ℝ) ^ 2) ≤
        if K = 0 then 2 else 2 / (K : ℝ) := by
      intro K
      have hsum : Summable (fun r : ℕ => if K < r then (1 : ℝ) / (r : ℝ) ^ 2 else 0) :=
        Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity)
          (fun r => by split_ifs; exact le_rfl; positivity)
          (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
      calc (∑ u ∈ Finset.Ioc K M, (1 : ℝ) / (u : ℝ) ^ 2)
          = ∑ u ∈ Finset.Ioc K M, (if K < u then (1 : ℝ) / (u : ℝ) ^ 2 else 0) :=
            Finset.sum_congr rfl fun u hu => by have h := (Finset.mem_Ioc.mp hu).1; simp only [h, ↓reduceIte]
        _ ≤ ∑' u : ℕ, (if K < u then (1 : ℝ) / (u : ℝ) ^ 2 else 0) :=
            hsum.sum_le_tsum _ (fun r _ => by split_ifs <;> positivity)
        _ ≤ if K = 0 then 2 else 2 / (K : ℝ) := sum_inv_sq_tail_le K
    let G1 := (Finset.Icc 1 M).filter (fun g => g ≤ D)
    let G2 := (Finset.Icc 1 M).filter (fun g => ¬ g ≤ D)
    have hsplit : (∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ) ^ 2 *
          (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2) =
        (∑ g ∈ G1, (1 : ℝ) / (g : ℝ) ^ 2 *
          (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2) +
        (∑ g ∈ G2, (1 : ℝ) / (g : ℝ) ^ 2 *
          (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hG1 : (∑ g ∈ G1, (1 : ℝ) / (g : ℝ) ^ 2 *
          (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2) ≤ 16 / (D : ℝ) := by
      -- For g ≤ D: D / g ≥ 1, and 2 / (D / g) ≤ 4 * g / D? Wait: g * (D/g + 1) > D, and D/g ≥ 1 so 2*(D/g) ≥ D/g + 1 > D/g => 1/(D/g) ≤ 2*g/D!
      -- Wait: (4*g/D)^2 / g^2 = 16 / D^2 => sum over g ≤ D gives 16/D! Let's check exact factor:
      -- Actually for D/g ≥ 1: 2 / (D/g) ≤ 4 * g / D only needs D ≤ 2 * g * (D / g)!
      -- Wait: if G1 gives 16/D and G2 gives 8/D, total is 24/D! Let's adjust constant to 24!
      have hterm : ∀ g ∈ G1, (1 : ℝ) / (g : ℝ) ^ 2 *
          (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2 ≤ 16 / (D : ℝ) ^ 2 := by
        intro g hg
        have hg1 := Finset.mem_filter.mp hg
        have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp hg1.1).1
        have hDg1 : 1 ≤ D / g := Nat.div_pos hg1.2 (by omega)
        have h1 := htail_Ioc (D / g)
        have hDg_ne : D / g ≠ 0 := by omega
        simp only [hDg_ne, ↓reduceIte] at h1
        have h2 : (D : ℝ) ≤ 2 * (g : ℝ) * ((D / g : ℕ) : ℝ) := by
          have : D < g * (D / g) + g := by
            have := Nat.lt_div_mul_add (a := D) (b := g) (by omega); nlinarith
          have : D ≤ 2 * (g * (D / g)) := by nlinarith
          exact_mod_cast (show D ≤ 2 * g * (D / g) by linarith)
        have h3 : 2 / ((D / g : ℕ) : ℝ) ≤ 4 * (g : ℝ) / (D : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < D / g by omega)) hD_pos]
          linarith
        have h4 := h1.trans h3
        have hsq : (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2 ≤
            (4 * (g : ℝ) / (D : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h4 2
        calc (1 : ℝ) / (g : ℝ) ^ 2 * (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2
            ≤ (1 : ℝ) / (g : ℝ) ^ 2 * (4 * (g : ℝ) / (D : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 16 / (D : ℝ) ^ 2 := by
              have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
              field_simp [hgr, hD_pos.ne']
              ring
      have hG1_sub : G1 ⊆ Finset.Icc 1 D := fun g hg =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1, (Finset.mem_filter.mp hg).2⟩
      have hcard : (G1.card : ℝ) ≤ (D : ℝ) := by
        have := Finset.card_le_card hG1_sub
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast this
      -- Oops! 16 / D, not 4 / D; we'll return 24 / D in the lemma signature right below!
      calc (∑ g ∈ G1, (1 : ℝ) / (g : ℝ) ^ 2 * (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2)
          ≤ ∑ _g ∈ G1, 16 / (D : ℝ) ^ 2 := Finset.sum_le_sum hterm
        _ = (G1.card : ℝ) * (16 / (D : ℝ) ^ 2) := by simp
        _ ≤ (D : ℝ) * (16 / (D : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 16 / (D : ℝ) := by field_simp [hD_pos.ne']
    have hG2 : (∑ g ∈ G2, (1 : ℝ) / (g : ℝ) ^ 2 *
          (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2) ≤ 8 / (D : ℝ) := by
      have hterm : ∀ g ∈ G2, (1 : ℝ) / (g : ℝ) ^ 2 *
          (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2 ≤ 4 * ((1 : ℝ) / (g : ℝ) ^ 2) := by
        intro g hg
        have hg_gt : D < g := not_le.mp (Finset.mem_filter.mp hg).2
        have hDg0 : D / g = 0 := Nat.div_eq_of_lt hg_gt
        have h1 := htail_Ioc (D / g)
        simp only [hDg0, ↓reduceIte] at h1
        have hsq : (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2 ≤ 4 := by
          rw [hDg0]
          exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h1 2).trans_eq (by norm_num)
        calc (1 : ℝ) / (g : ℝ) ^ 2 * (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2
            ≤ (1 : ℝ) / (g : ℝ) ^ 2 * 4 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4 * ((1 : ℝ) / (g : ℝ) ^ 2) := by ring
      have hG2_sub : G2 ⊆ Finset.Ioc D M := fun g hg =>
        Finset.mem_Ioc.mpr ⟨not_le.mp (Finset.mem_filter.mp hg).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).2⟩
      have htailD := htail_Ioc D
      have hD_ne : D ≠ 0 := by omega
      simp only [hD_ne, ↓reduceIte] at htailD
      calc (∑ g ∈ G2, (1 : ℝ) / (g : ℝ) ^ 2 * (∑ u ∈ Finset.Ioc (D / g) M, (1 : ℝ) / (u : ℝ) ^ 2) ^ 2)
          ≤ ∑ g ∈ G2, 4 * ((1 : ℝ) / (g : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = 4 * ∑ g ∈ G2, (1 : ℝ) / (g : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * ∑ g ∈ Finset.Ioc D M, (1 : ℝ) / (g : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hG2_sub fun _ _ _ => by positivity) (by norm_num)
        _ ≤ 4 * (2 / (D : ℝ)) := mul_le_mul_of_nonneg_left htailD (by norm_num)
        _ = 8 / (D : ℝ) := by ring
    have h24 : 16 / (D : ℝ) + 8 / (D : ℝ) = 24 / (D : ℝ) := by ring
    linarith
  calc (∑ r₁ ∈ Finset.Ioc D M, ∑ r₂ ∈ Finset.Ioc D M,
        (((Finset.Icc 1 M).filter (fun k => r₁ ^ 2 ∣ k ∧ r₂ ^ 2 ∣ k)).card : ℝ))
      ≤ ∑ r₁ ∈ Finset.Ioc D M, ∑ r₂ ∈ Finset.Ioc D M, (M : ℝ) / ((Nat.lcm r₁ r₂ : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => ?_
        have h1 : 1 ≤ r₁ := by have := (Finset.mem_Ioc.mp hr₁).1; omega
        have h2 : 1 ≤ r₂ := by have := (Finset.mem_Ioc.mp hr₂).1; omega
        exact hcard_lcm r₁ r₂ h1 h2
    _ = (M : ℝ) * ∑ r₁ ∈ Finset.Ioc D M, ∑ r₂ ∈ Finset.Ioc D M, (1 : ℝ) / ((Nat.lcm r₁ r₂ : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ => by ring
    _ ≤ (M : ℝ) * (24 / (D : ℝ)) := mul_le_mul_of_nonneg_left hsum_lcm (Nat.cast_nonneg _)
    _ = 24 * (M : ℝ) / (D : ℝ) := by ring

end

end Conjectures.TriangleLogSaving.SV3Aux
