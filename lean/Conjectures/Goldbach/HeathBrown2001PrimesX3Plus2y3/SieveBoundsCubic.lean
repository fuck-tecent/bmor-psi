import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.PrimeIdealCountingCubic

/-!
# Module 8K: Fundamental Lemma and Selberg Upper Bound Sieve for Q(2^(1/3))

This module provides the core sieve machinery used in Heath-Brown (2001), Sections 3 and 7:
1. **Combinatorial Fundamental Lemma (Brun's Pure Sieve / Truncated Inclusion-Exclusion)**
   (Heath-Brown Lemma 3.5): exact upper and lower sieve inequalities with explicit
   exponential tail error `((e * S) / (m + 1))^(m + 1)` and modulus cutoff `d ≤ z^(2r + 1)`.
2. **Selberg Upper Bound Sieve** (Heath-Brown Lemma 7.1): full diagonalization of the
   quadratic form `∑_{d₁, d₂} λ_{d₁} λ_{d₂} g(lcm(d₁, d₂)) = ∑_k y_k^2 / h(k)`,
   optimal weights `|λ_d| ≤ 1`, main term `X / G(z)`, and remainder bound
   `∑_{d₁, d₂ ≤ z} |R_{lcm(d₁, d₂)}|`.
3. **Mertens Upper Bound for `K = Q(2^(1/3))`** from `cubicTheta_le_three_log4_mul` (Module 8J).
-/

namespace HeathBrown2001

open Filter Topology

noncomputable section

/-! ### 1. Binomial Alternating Sum Identity and Brun's Pure Sieve -/

/-- Alternating sum of binomial coefficients:
    `∑ j ∈ range (m + 1), (-1)^j * C(k + 1, j) = (-1)^m * C(k, m)`. -/
lemma sum_range_neg_one_pow_mul_choose (k m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j) * ((Nat.choose (k + 1) j : ℕ) : ℝ) =
      ((-1 : ℝ) ^ m) * ((Nat.choose k m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]
    ring

/-- Alternating sum over subsets of a finite set `S` of size at most `m`:
    `∑ T ∈ S.powerset.filter (fun T => T.card ≤ m), (-1)^T.card` is
    `1` when `S = ∅`, `≥ 0` when `m` is even, and `≤ 0` when `m` is odd (for `S.Nonempty`). -/
lemma sum_powerset_card_le_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) :
    ∑ T ∈ S.powerset.filter (fun T => T.card ≤ m), ((-1 : ℝ) ^ T.card) =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j) * ((Nat.choose S.card j : ℕ) : ℝ) := by
  have hmaps : ∀ T ∈ S.powerset.filter (fun T => T.card ≤ m), T.card ∈ Finset.range (m + 1) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hT.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfib : (S.powerset.filter (fun T => T.card ≤ m)).filter (fun T => T.card = j) =
      S.powersetCard j := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub, hcard ▸ hj_le⟩, hcard⟩
  rw [hfib]
  have hconst : ∑ T ∈ S.powersetCard j, ((-1 : ℝ) ^ T.card) =
      ∑ _T ∈ S.powersetCard j, ((-1 : ℝ) ^ j) :=
    Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

/-- **Brun's Pure Sieve Upper Bound (Pointwise)** for any finite prime-factor set `S`:
    `1_{S = ∅} ≤ ∑_{T ⊆ S, |T| ≤ 2r} (-1)^{|T|}`. -/
lemma indicator_empty_le_brun_upper {α : Type*} [DecidableEq α] (S : Finset α) (r : ℕ) :
    (if S = ∅ then (1 : ℝ) else 0) ≤
      ∑ T ∈ S.powerset.filter (fun T => T.card ≤ 2 * r), ((-1 : ℝ) ^ T.card) := by
  rw [sum_powerset_card_le_neg_one_pow]
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, Finset.card_empty]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hzero : ∑ k ∈ Finset.range (2 * r),
        ((-1 : ℝ) ^ (k + 1)) * ((Nat.choose 0 (k + 1) : ℕ) : ℝ) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    rw [hzero, zero_add]
  · simp only [hS, ↓reduceIte]
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, sum_range_neg_one_pow_mul_choose]
    have hpow : ((-1 : ℝ) ^ (2 * r)) = 1 := by
      rw [pow_mul]; norm_num
    rw [hpow, one_mul]
    exact Nat.cast_nonneg _

/-- **Brun's Pure Sieve Lower Bound (Pointwise)** for any finite prime-factor set `S`:
    `∑_{T ⊆ S, |T| ≤ 2r + 1} (-1)^{|T|} ≤ 1_{S = ∅}`. -/
lemma brun_lower_le_indicator_empty {α : Type*} [DecidableEq α] (S : Finset α) (r : ℕ) :
    ∑ T ∈ S.powerset.filter (fun T => T.card ≤ 2 * r + 1), ((-1 : ℝ) ^ T.card) ≤
      (if S = ∅ then (1 : ℝ) else 0) := by
  rw [sum_powerset_card_le_neg_one_pow]
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, Finset.card_empty]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hzero : ∑ k ∈ Finset.range (2 * r + 1),
        ((-1 : ℝ) ^ (k + 1)) * ((Nat.choose 0 (k + 1) : ℕ) : ℝ) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    rw [hzero, zero_add]
  · simp only [hS, ↓reduceIte]
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, sum_range_neg_one_pow_mul_choose]
    have hpow : ((-1 : ℝ) ^ (2 * r + 1)) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow, neg_one_mul]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)

/-- Elementary symmetric polynomial bound: for nonnegative `w : α → ℝ` and `k : ℕ`,
    `k! * ∑_{T ⊆ P, |T| = k} ∏_{p ∈ T} w(p) ≤ (∑_{p ∈ P} w(p))^k`. -/
lemma factorial_mul_sum_powersetCard_prod_le {α : Type*} [DecidableEq α]
    (P : Finset α) (w : α → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (k : ℕ) :
    ((k.factorial : ℕ) : ℝ) * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, w p ≤
      (∑ p ∈ P, w p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- Double-count pairs `(p, T)` with `T ∈ P.powersetCard k`, `p ∈ P \ T`:
    -- each `U ∈ P.powersetCard (k + 1)` arises `k + 1` times.
    have hdouble : ((k + 1 : ℕ) : ℝ) * ∑ U ∈ P.powersetCard (k + 1), ∏ q ∈ U, w q =
        ∑ T ∈ P.powersetCard k, ∑ p ∈ P \ T, w p * ∏ q ∈ T, w q := by
      have hlhs : ((k + 1 : ℕ) : ℝ) * ∑ U ∈ P.powersetCard (k + 1), ∏ q ∈ U, w q =
          ∑ U ∈ P.powersetCard (k + 1), ∑ p ∈ U, w p * ∏ q ∈ U.erase p, w q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hcard : U.card = k + 1 := (Finset.mem_powersetCard.mp hU).2
        have hterm : ∑ p ∈ U, w p * ∏ q ∈ U.erase p, w q = ∑ _p ∈ U, ∏ q ∈ U, w q :=
          Finset.sum_congr rfl fun p hp => Finset.mul_prod_erase U w hp
        rw [hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hlhs]
      -- Bijection `(U, p)` with `U ∈ P.powersetCard (k+1), p ∈ U` ↔ `(T, p)` with `T ∈ P.powersetCard k, p ∈ P \ T`.
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨U, p⟩ h
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
        refine ⟨⟨Finset.Subset.trans (Finset.erase_subset p U) h.1.1, ?_⟩,
          h.1.1 h.2, Finset.notMem_erase p U⟩
        rw [Finset.card_erase_of_mem h.2, h.1.2]; omega
      · intro ⟨U₁, p₁⟩ h₁ ⟨U₂, p₂⟩ h₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨her, rfl⟩
        simp only [Finset.mem_sigma] at h₁ h₂
        have hU : U₁ = U₂ := by
          rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, her]
        subst hU; rfl
      · intro ⟨T, p⟩ h
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h
        refine ⟨⟨insert p T, p⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
          refine ⟨⟨Finset.insert_subset h.2.1 h.1.1, ?_⟩, Finset.mem_insert_self p T⟩
          rw [Finset.card_insert_of_notMem h.2.2, h.1.2]
        · simp only [Sigma.mk.inj_iff, heq_eq_eq]
          exact ⟨Finset.erase_insert h.2.2, trivial⟩
      · intro ⟨U, p⟩ _; rfl
    have hstep : ∑ T ∈ P.powersetCard k, ∑ p ∈ P \ T, w p * ∏ q ∈ T, w q ≤
        (∑ p ∈ P, w p) * ∑ T ∈ P.powersetCard k, ∏ q ∈ T, w q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun T hT => ?_
      have hT_sub : T ⊆ P := (Finset.mem_powersetCard.mp hT).1
      have hprod_nn : 0 ≤ ∏ q ∈ T, w q :=
        Finset.prod_nonneg fun q hq => hw q (hT_sub hq)
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hprod_nn
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ => hw p hp
    have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, mul_comm ((k + 1 : ℕ) : ℝ), mul_assoc]
    have hsum_nn : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg hw
    calc ((k.factorial : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ U ∈ P.powersetCard (k + 1), ∏ q ∈ U, w q)
        = ((k.factorial : ℕ) : ℝ) * ∑ T ∈ P.powersetCard k, ∑ p ∈ P \ T, w p * ∏ q ∈ T, w q := by
          rw [hdouble]
      _ ≤ ((k.factorial : ℕ) : ℝ) * ((∑ p ∈ P, w p) * ∑ T ∈ P.powersetCard k, ∏ q ∈ T, w q) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ p ∈ P, w p) * (((k.factorial : ℕ) : ℝ) * ∑ T ∈ P.powersetCard k, ∏ q ∈ T, w q) := by
          ring
      _ ≤ (∑ p ∈ P, w p) * (∑ p ∈ P, w p) ^ k :=
          mul_le_mul_of_nonneg_left ih hsum_nn
      _ = (∑ p ∈ P, w p) ^ (k + 1) := by rw [pow_succ']

/-- Tail bound for the truncated Euler product `∏_{p ∈ P} (1 - w(p))`:
    `|∑_{T ⊆ P, |T| ≤ m} (-1)^{|T|} ∏_{p ∈ T} w(p) - ∏_{p ∈ P} (1 - w(p))|
      ≤ ∑_{k = m + 1}^{|P|} S^k / k!`, where `S = ∑_{p ∈ P} w(p)`. -/
lemma abs_truncated_euler_prod_sub_le {α : Type*} [DecidableEq α]
    (P : Finset α) (w : α → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (m : ℕ) :
    |∑ T ∈ P.powerset.filter (fun T => T.card ≤ m), ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p) -
        ∏ p ∈ P, (1 - w p)| ≤
      ∑ k ∈ Finset.Icc (m + 1) P.card, (∑ p ∈ P, w p) ^ k / ((k.factorial : ℕ) : ℝ) := by
  -- Expand `∏_{p ∈ P} (1 - w p) = ∑_{T ⊆ P} (-1)^{|T|} ∏_{p ∈ T} w p`.
  have hexpand : ∏ p ∈ P, (1 - w p) =
      ∑ T ∈ P.powerset, ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p) := by
    have h1 : ∏ p ∈ P, (1 - w p) = ∏ p ∈ P, ((-w p) + 1) :=
      Finset.prod_congr rfl fun p _ => by ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_neg]
  rw [hexpand]
  -- Split `P.powerset` into `{|T| ≤ m}` and `{m < |T|}`.
  have hsplit : ∑ T ∈ P.powerset, ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p) =
      (∑ T ∈ P.powerset.filter (fun T => T.card ≤ m), ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p)) +
      (∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ m), ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p)) :=
    (Finset.sum_filter_add_sum_filter_not P.powerset (fun T => T.card ≤ m) _).symm
  rw [hsplit, sub_add_cancel_left, abs_neg]
  calc |∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ m), ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p)|
      ≤ ∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ m), |(-1 : ℝ) ^ T.card * ∏ p ∈ T, w p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ m), ∏ p ∈ T, w p := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hT_sub : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Finset.prod_nonneg fun p hp => hw p (hT_sub hp))]
    _ = ∑ k ∈ Finset.Icc (m + 1) P.card, ∑ T ∈ P.powersetCard k, ∏ p ∈ T, w p := by
        have hmaps : ∀ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ m),
            T.card ∈ Finset.Icc (m + 1) P.card := by
          intro T hT
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          exact Finset.mem_Icc.mpr ⟨by omega, Finset.card_le_card hT.1⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : m + 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hfib : (P.powerset.filter (fun T => ¬ T.card ≤ m)).filter (fun T => T.card = k) =
            P.powersetCard k := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hsub, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
          · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub, by omega⟩, hcard⟩
        rw [hfib]
    _ ≤ ∑ k ∈ Finset.Icc (m + 1) P.card, (∑ p ∈ P, w p) ^ k / ((k.factorial : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hfac_pos : (0 : ℝ) < ((k.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos k
        rw [le_div_iff₀' hfac_pos]
        exact factorial_mul_sum_powersetCard_prod_le P w hw k

/-- Exponential tail bound: for `S ≥ 0` and `m : ℕ`,
    `∑_{k = m + 1}^K S^k / k! ≤ (S^(m + 1) / (m + 1)!) * exp S`. -/
lemma sum_pow_div_factorial_tail_le {S : ℝ} (hS : 0 ≤ S) (m K : ℕ) :
    ∑ k ∈ Finset.Icc (m + 1) K, S ^ k / ((k.factorial : ℕ) : ℝ) ≤
      (S ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) * Real.exp S := by
  by_cases hK : K < m + 1
  · have hemp : Finset.Icc (m + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hshift : ∑ k ∈ Finset.Icc (m + 1) K, S ^ k / ((k.factorial : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (K - m), S ^ (m + 1 + j) / (((m + 1 + j).factorial : ℕ) : ℝ) := by
      refine Finset.sum_bij (fun k _ => k - (m + 1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        refine ⟨m + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        have hkeq : m + 1 + (k - (m + 1)) = k := by omega
        rw [hkeq]
    rw [hshift]
    have hterm_le : ∀ j : ℕ,
        S ^ (m + 1 + j) / (((m + 1 + j).factorial : ℕ) : ℝ) ≤
        (S ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) * (S ^ j / ((j.factorial : ℕ) : ℝ)) := by
      intro j
      have hfac_le : (m + 1).factorial * j.factorial ≤ (m + 1 + j).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ m + 1 + j by omega)
        have hpos : 1 ≤ Nat.choose (m + 1 + j) (m + 1) :=
          Nat.choose_pos (by omega)
        have hsub : m + 1 + j - (m + 1) = j := by omega
        rw [hsub] at hch
        calc (m + 1).factorial * j.factorial
            = 1 * ((m + 1).factorial * j.factorial) := (one_mul _).symm
          _ ≤ Nat.choose (m + 1 + j) (m + 1) * ((m + 1).factorial * j.factorial) :=
              Nat.mul_le_mul_right _ hpos
          _ = (m + 1 + j).factorial := by linarith
      have hfac_leR : (((m + 1).factorial : ℕ) : ℝ) * ((j.factorial : ℕ) : ℝ) ≤
          (((m + 1 + j).factorial : ℕ) : ℝ) := by exact_mod_cast hfac_le
      rw [pow_add, div_mul_div_comm]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_leR
    calc ∑ j ∈ Finset.range (K - m), S ^ (m + 1 + j) / (((m + 1 + j).factorial : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.range (K - m),
            (S ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) * (S ^ j / ((j.factorial : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j _ => hterm_le j
      _ = (S ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) *
            ∑ j ∈ Finset.range (K - m), S ^ j / ((j.factorial : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (S ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) * Real.exp S := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.sum_le_exp_of_nonneg hS (K - m)

/-- **Fundamental Lemma of the Sieve (Abstract Form — Heath-Brown Lemma 3.5)**:
    Given a finite set `I`, nonnegative weights `a : I → ℝ`, a finite set of primes `P`,
    a divisibility relation `divides : α → I → Prop`, a main-term size `X ≥ 0`,
    and local densities `w : α → ℝ` (`0 ≤ w p`), let `R_T = (∑_{i ∈ I, ∀ p ∈ T, divides p i} a i) - X * ∏_{p ∈ T} w p`.
    Then for every `r : ℕ`, the sifted sum `S = ∑_{i ∈ I, ∀ p ∈ P, ¬ divides p i} a i` satisfies:
    `|S - X * ∏_{p ∈ P} (1 - w p)| ≤ X * (S_w^(2r + 1) / (2r + 1)!) * exp S_w + ∑_{T ⊆ P, |T| ≤ 2r + 1} |R_T|`. -/
theorem fundamental_lemma_sieve {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i)
    (P : Finset α) (divides : α → ι → Prop) [∀ p i, Decidable (divides p i)]
    (X : ℝ) (hX : 0 ≤ X) (w : α → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (r : ℕ) :
    let R : Finset α → ℝ := fun T =>
      (∑ i ∈ I.filter (fun i => ∀ p ∈ T, divides p i), a i) - X * ∏ p ∈ T, w p
    |(∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬ divides p i), a i) - X * ∏ p ∈ P, (1 - w p)| ≤
      X * ((∑ p ∈ P, w p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) *
        Real.exp (∑ p ∈ P, w p) +
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1), |R T| := by
  intro R
  -- Interchange of summation: for any `m : ℕ`,
  -- `∑_{i ∈ I} a i * ∑_{T ⊆ P_i, |T| ≤ m} (-1)^|T| = ∑_{T ⊆ P, |T| ≤ m} (-1)^|T| * (X * ∏ w + R_T)`.
  have hinterchange : ∀ m : ℕ,
      (∑ i ∈ I, a i * ∑ T ∈ (P.filter (fun p => divides p i)).powerset.filter (fun T => T.card ≤ m),
        ((-1 : ℝ) ^ T.card)) =
      X * (∑ T ∈ P.powerset.filter (fun T => T.card ≤ m), ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p)) +
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ m), ((-1 : ℝ) ^ T.card * R T) := by
    intro m
    have h1 : ∀ i ∈ I,
        a i * ∑ T ∈ (P.filter (fun p => divides p i)).powerset.filter (fun T => T.card ≤ m),
          ((-1 : ℝ) ^ T.card) =
        ∑ T ∈ P.powerset.filter (fun T => T.card ≤ m),
          if ∀ p ∈ T, divides p i then ((-1 : ℝ) ^ T.card) * a i else 0 := by
      intro i _
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hset : (P.powerset.filter (fun T => T.card ≤ m)).filter (fun T => ∀ p ∈ T, divides p i) =
          (P.filter (fun p => divides p i)).powerset.filter (fun T => T.card ≤ m) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨hsub, hcard⟩, hdiv⟩
          exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hsub hp, hdiv p hp⟩, hcard⟩
        · rintro ⟨hsub, hcard⟩
          exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1, hcard⟩,
            fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
      rw [hset]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    dsimp only [R]
    ring
  -- Rewrite sifted sum using indicator `if P.filter (divides · i) = ∅ then 1 else 0`.
  have hsift_eq : ∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬ divides p i), a i =
      ∑ i ∈ I, a i * (if P.filter (fun p => divides p i) = ∅ then (1 : ℝ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : (∀ p ∈ P, ¬ divides p i) ↔ P.filter (fun p => divides p i) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      simp only [Finset.mem_filter, not_and]
    by_cases h : ∀ p ∈ P, ¬ divides p i
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_one]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), mul_zero]
  -- Upper bound via `m = 2 * r`, lower bound via `m = 2 * r + 1`.
  have hS_nn : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg hw
  have hup : ∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬ divides p i), a i ≤
      X * (∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r), ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p)) +
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r), ((-1 : ℝ) ^ T.card * R T) := by
    rw [hsift_eq, ← hinterchange (2 * r)]
    refine Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (indicator_empty_le_brun_upper _ r) (ha i hi)
  have hlo :
      X * (∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1), ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p)) +
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1), ((-1 : ℝ) ^ T.card * R T) ≤
      ∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬ divides p i), a i := by
    rw [hsift_eq, ← hinterchange (2 * r + 1)]
    refine Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (brun_lower_le_indicator_empty _ r) (ha i hi)
  -- Error bounds for `m = 2 * r` and `m = 2 * r + 1`.
  have hrem_le : ∀ m : ℕ, m ≤ 2 * r + 1 →
      |∑ T ∈ P.powerset.filter (fun T => T.card ≤ m), ((-1 : ℝ) ^ T.card * R T)| ≤
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1), |R T| := by
    intro m hm
    calc |∑ T ∈ P.powerset.filter (fun T => T.card ≤ m), ((-1 : ℝ) ^ T.card * R T)|
        ≤ ∑ T ∈ P.powerset.filter (fun T => T.card ≤ m), |(-1 : ℝ) ^ T.card * R T| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ T ∈ P.powerset.filter (fun T => T.card ≤ m), |R T| := by
          refine Finset.sum_congr rfl fun T _ => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1), |R T| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
          intro T hT
          simp only [Finset.mem_filter] at hT ⊢
          exact ⟨hT.1, le_trans hT.2 hm⟩
  have htail_even :
      |∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r), ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p) -
        ∏ p ∈ P, (1 - w p)| ≤
      ((∑ p ∈ P, w p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) * Real.exp (∑ p ∈ P, w p) :=
    (abs_truncated_euler_prod_sub_le P w hw (2 * r)).trans
      (sum_pow_div_factorial_tail_le hS_nn (2 * r) P.card)
  have htail_odd :
      |∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1), ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p) -
        ∏ p ∈ P, (1 - w p)| ≤
      ((∑ p ∈ P, w p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) * Real.exp (∑ p ∈ P, w p) := by
    have h1 := (abs_truncated_euler_prod_sub_le P w hw (2 * r + 1))
    have hsub : ∑ k ∈ Finset.Icc (2 * r + 1 + 1) P.card, (∑ p ∈ P, w p) ^ k / ((k.factorial : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc (2 * r + 1) P.card, (∑ p ∈ P, w p) ^ k / ((k.factorial : ℕ) : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    exact (h1.trans hsub).trans (sum_pow_div_factorial_tail_le hS_nn (2 * r) P.card)
  rw [abs_le]
  have hrem_even := abs_le.mp (hrem_le (2 * r) (by omega))
  have hrem_odd := abs_le.mp (hrem_le (2 * r + 1) le_rfl)
  have hte := abs_le.mp htail_even
  have hto := abs_le.mp htail_odd
  constructor
  · have h1 : -X * (((∑ p ∈ P, w p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) *
        Real.exp (∑ p ∈ P, w p)) ≤
        X * (∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
          ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p) - ∏ p ∈ P, (1 - w p)) := by
      have := mul_le_mul_of_nonneg_left hto.1 hX
      linarith
    linarith
  · have h1 : X * (∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r),
          ((-1 : ℝ) ^ T.card * ∏ p ∈ T, w p) - ∏ p ∈ P, (1 - w p)) ≤
        X * (((∑ p ∈ P, w p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) *
          Real.exp (∑ p ∈ P, w p)) :=
      mul_le_mul_of_nonneg_left hte.2 hX
    linarith

/-! ### 2. Selberg Upper Bound Sieve (Abstract Subset Form — Heath-Brown Lemma 7.1) -/

/-- For any real weights `λ : Finset α → ℝ` with `λ ∅ = 1`, the sifted indicator is bounded above
    by `(∑_{T ⊆ S} λ T)^2`. -/
lemma indicator_empty_le_sq_sum_subsets {α : Type*} [DecidableEq α]
    (S : Finset α) (lam : Finset α → ℝ) (hlam0 : lam ∅ = 1) :
    (if S = ∅ then (1 : ℝ) else 0) ≤ (∑ T ∈ S.powerset, lam T) ^ 2 := by
  by_cases hS : S = ∅
  · subst hS
    simp [hlam0]
  · simp only [hS, ↓reduceIte]
    exact sq_nonneg _

/-- Exact diagonalization identity for Selberg's quadratic form on squarefree subsets `D ⊆ P.powerset`:
    for `w : α → ℝ` with `0 < w p < 1` on `P`, let `g(T) = ∏_{p ∈ T} w p` and
    `h(T) = ∏_{p ∈ T} (w p / (1 - w p))`. Then for any `lam : Finset α → ℝ` supported on `D`:
    `∑_{T₁ ∈ D} ∑_{T₂ ∈ D} lam T₁ * lam T₂ * g (T₁ ∪ T₂) =
     ∑_{U ⊆ P} (1 / h U) * (∑_{T ∈ D, U ⊆ T} lam T * g T)^2`. -/
lemma selberg_quadratic_form_eq {α : Type*} [DecidableEq α]
    (P : Finset α) (D : Finset (Finset α)) (hD : ∀ T ∈ D, T ⊆ P)
    (w : α → ℝ) (hw0 : ∀ p ∈ P, 0 < w p) (_hw1 : ∀ p ∈ P, w p < 1)
    (lam : Finset α → ℝ) :
    let g : Finset α → ℝ := fun T => ∏ p ∈ T, w p
    let h : Finset α → ℝ := fun T => ∏ p ∈ T, (w p / (1 - w p))
    (∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ * g (T₁ ∪ T₂)) =
      ∑ U ∈ P.powerset, (1 / h U) * (∑ T ∈ D.filter (fun T => U ⊆ T), lam T * g T) ^ 2 := by
  intro g h
  -- Key multiplicative identity: for `T₁, T₂ ⊆ P`,
  -- `g (T₁ ∪ T₂) = g T₁ * g T₂ / g (T₁ ∩ T₂)`, and `1 / g (T₁ ∩ T₂) = ∑_{U ⊆ T₁ ∩ T₂} 1 / h U`.
  have hinv_g : ∀ A ⊆ P, (g A)⁻¹ = ∑ U ∈ A.powerset, (1 / h U) := by
    intro A hA
    have hprod : (g A)⁻¹ = ∏ p ∈ A, (1 + (1 - w p) / w p) := by
      dsimp only [g]
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hwp : w p ≠ 0 := (hw0 p (hA hp)).ne'
      field_simp [hwp]; ring
    rw [hprod]
    have hprod2 : ∏ p ∈ A, (1 + (1 - w p) / w p) = ∏ p ∈ A, ((1 - w p) / w p + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hprod2, Finset.prod_add]
    refine Finset.sum_congr rfl fun U hU => ?_
    simp only [Finset.prod_const_one, mul_one]
    dsimp only [h]
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => by rw [inv_div]
  have hunion_eq : ∀ T₁ ∈ D, ∀ T₂ ∈ D,
      g (T₁ ∪ T₂) = g T₁ * g T₂ * ∑ U ∈ (T₁ ∩ T₂).powerset, (1 / h U) := by
    intro T₁ hT₁ T₂ hT₂
    have hmul : g (T₁ ∪ T₂) * g (T₁ ∩ T₂) = g T₁ * g T₂ := Finset.prod_union_inter
    have hne : g (T₁ ∩ T₂) ≠ 0 := by
      dsimp only [g]
      exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        (hw0 p (hD T₁ hT₁ (Finset.mem_inter.mp hp).1)).ne'
    rw [← hinv_g (T₁ ∩ T₂) (Finset.Subset.trans Finset.inter_subset_left (hD T₁ hT₁))]
    field_simp [hne]
    linarith [hmul]
  -- Substitute `hunion_eq` and interchange sums over `U ⊆ P`.
  have hlhs : (∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ * g (T₁ ∪ T₂)) =
      ∑ T₁ ∈ D, ∑ T₂ ∈ D, ∑ U ∈ P.powerset,
        if U ⊆ T₁ ∧ U ⊆ T₂ then (1 / h U) * (lam T₁ * g T₁) * (lam T₂ * g T₂) else 0 := by
    refine Finset.sum_congr rfl fun T₁ hT₁ => Finset.sum_congr rfl fun T₂ hT₂ => ?_
    rw [hunion_eq T₁ hT₁ T₂ hT₂, ← Finset.sum_filter]
    have hfilt : P.powerset.filter (fun U => U ⊆ T₁ ∧ U ⊆ T₂) = (T₁ ∩ T₂).powerset := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Finset.Subset.trans h1 (hD T₁ hT₁), h1, h2⟩
    rw [hfilt, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => by ring
  rw [hlhs]
  -- Swap `∑ U ∈ P.powerset` to the outside.
  have hswap : (∑ T₁ ∈ D, ∑ T₂ ∈ D, ∑ U ∈ P.powerset,
        if U ⊆ T₁ ∧ U ⊆ T₂ then (1 / h U) * (lam T₁ * g T₁) * (lam T₂ * g T₂) else 0) =
      ∑ U ∈ P.powerset, ∑ T₁ ∈ D, ∑ T₂ ∈ D,
        if U ⊆ T₁ ∧ U ⊆ T₂ then (1 / h U) * (lam T₁ * g T₁) * (lam T₂ * g T₂) else 0 := by
    trans (∑ T₁ ∈ D, ∑ U ∈ P.powerset, ∑ T₂ ∈ D,
        if U ⊆ T₁ ∧ U ⊆ T₂ then (1 / h U) * (lam T₁ * g T₁) * (lam T₂ * g T₂) else 0)
    · refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  have hinner : ∀ T₁ ∈ D,
      (∑ T₂ ∈ D, if U ⊆ T₁ ∧ U ⊆ T₂ then (1 / h U) * (lam T₁ * g T₁) * (lam T₂ * g T₂) else 0) =
      if U ⊆ T₁ then (1 / h U) * ((lam T₁ * g T₁) * ∑ T₂ ∈ D.filter (fun T => U ⊆ T), lam T₂ * g T₂) else 0 := by
    intro T₁ _
    by_cases h1 : U ⊆ T₁
    · rw [ite_eq_left h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T₂ _ => ?_
      by_cases h2 : U ⊆ T₂
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]; ring
      · simp [h2]
    · rw [ite_eq_right h1]
      exact Finset.sum_eq_zero fun T₂ _ => ite_eq_right (fun hc => h1 hc.1)
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum, Finset.mul_sum]

/-- **Optimal Selberg Upper Bound Sieve (Abstract Form — Heath-Brown Lemma 7.1)**:
    Given a downward-closed family `D ⊆ P.powerset` with `∅ ∈ D`, local densities `0 < w p < 1`,
    let `G = ∑_{U ∈ D} h(U)` where `h(U) = ∏_{p ∈ U} (w p / (1 - w p))`.
    Then the optimal Selberg weights `lam(T) = (1 / (G * g T)) * ∑_{U ∈ D, T ⊆ U} (-1)^{|U \ T|} * h(U)`
    satisfy `lam ∅ = 1`, `|lam T| ≤ 1` for all `T ∈ D`, and yield the upper bound
    `∑_{i ∈ I, ∀ p ∈ P, ¬ divides p i} a i ≤ X / G + ∑_{T₁ ∈ D} ∑_{T₂ ∈ D} |R_{T₁ ∪ T₂}|`. -/
theorem selberg_upper_bound_sieve {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i)
    (P : Finset α) (divides : α → ι → Prop) [∀ p i, Decidable (divides p i)]
    (D : Finset (Finset α)) (hD_sub : ∀ T ∈ D, T ⊆ P)
    (hD_down : ∀ U ∈ D, ∀ T ⊆ U, T ∈ D) (hD_empty : ∅ ∈ D)
    (X : ℝ) (w : α → ℝ) (hw0 : ∀ p ∈ P, 0 < w p) (hw1 : ∀ p ∈ P, w p < 1) :
    let g : Finset α → ℝ := fun T => ∏ p ∈ T, w p
    let h : Finset α → ℝ := fun T => ∏ p ∈ T, (w p / (1 - w p))
    let G : ℝ := ∑ U ∈ D, h U
    let R : Finset α → ℝ := fun T =>
      (∑ i ∈ I.filter (fun i => ∀ p ∈ T, divides p i), a i) - X * g T
    ∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬ divides p i), a i ≤
      X / G + ∑ T₁ ∈ D, ∑ T₂ ∈ D, |R (T₁ ∪ T₂)| := by
  intro g h G R
  have hh_pos : ∀ U ⊆ P, 0 < h U := fun U hU =>
    Finset.prod_pos fun p hp => div_pos (hw0 p (hU hp)) (sub_pos.mpr (hw1 p (hU hp)))
  have hg_pos : ∀ U ⊆ P, 0 < g U := fun U hU =>
    Finset.prod_pos fun p hp => hw0 p (hU hp)
  have hG_pos : 0 < G := by
    dsimp only [G]
    calc (0 : ℝ) < h ∅ := by simp [h]
      _ ≤ ∑ U ∈ D, h U :=
          Finset.single_le_sum (fun U hU => (hh_pos U (hD_sub U hU)).le) hD_empty
  -- Define optimal Selberg weights `lam : Finset α → ℝ` supported on `D`:
  -- `lam T = ((-1)^|T| / (G * g T)) * ∑_{U ∈ D, T ⊆ U} h U`.
  let lam : Finset α → ℝ := fun T =>
    if T ∈ D then
      (((-1 : ℝ) ^ T.card) / (G * g T)) * ∑ U ∈ D.filter (fun U => T ⊆ U), h U
    else 0
  have hlam_empty : lam ∅ = 1 := by
    dsimp only [lam]
    rw [ite_eq_left hD_empty]
    have hfilt : D.filter (fun U => ∅ ⊆ U) = D := by
      ext U; simp
    rw [hfilt]
    simp only [Finset.card_empty, pow_zero, g, Finset.prod_empty, mul_one]
    change (1 / G) * G = 1
    field_simp [hG_pos.ne']
  -- Key Möbius inversion property: for every `U ∈ P.powerset`,
  -- `∑_{T ∈ D, U ⊆ T} lam T * g T = if U ∈ D then (-1)^|U| * h U / G else 0`.
  have hmob : ∀ U ∈ P.powerset,
      (∑ T ∈ D.filter (fun T => U ⊆ T), lam T * g T) =
        if U ∈ D then ((-1 : ℝ) ^ U.card) * h U / G else 0 := by
    intro U _
    have h1 : (∑ T ∈ D.filter (fun T => U ⊆ T), lam T * g T) =
        (1 / G) * ∑ T ∈ D.filter (fun T => U ⊆ T),
          ∑ V ∈ D.filter (fun V => T ⊆ V), ((-1 : ℝ) ^ T.card * h V) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTD : T ∈ D := (Finset.mem_filter.mp hT).1
      have hg_ne : g T ≠ 0 := (hg_pos T (hD_sub T hTD)).ne'
      dsimp only [lam]
      rw [ite_eq_left hTD, mul_assoc, mul_comm (∑ V ∈ D.filter (fun V => T ⊆ V), h V),
        ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun V _ => ?_
      field_simp [hG_pos.ne', hg_ne]
    rw [h1]
    -- Interchange `T` and `V`: `U ⊆ T ⊆ V` with `V ∈ D`.
    have hswap : (∑ T ∈ D.filter (fun T => U ⊆ T),
          ∑ V ∈ D.filter (fun V => T ⊆ V), ((-1 : ℝ) ^ T.card * h V)) =
        ∑ V ∈ D.filter (fun V => U ⊆ V),
          (((-1 : ℝ) ^ U.card) * h V) * ∑ S ∈ (V \ U).powerset, ((-1 : ℝ) ^ S.card) := by
      have hL : (∑ T ∈ D.filter (fun T => U ⊆ T),
            ∑ V ∈ D.filter (fun V => T ⊆ V), ((-1 : ℝ) ^ T.card * h V)) =
          ∑ T ∈ D, ∑ V ∈ D, if U ⊆ T ∧ T ⊆ V then (-1 : ℝ) ^ T.card * h V else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hUT : U ⊆ T
        · rw [ite_eq_left hUT, Finset.sum_filter]
          refine Finset.sum_congr rfl fun V _ => ?_
          by_cases hTV : T ⊆ V
          · rw [ite_eq_left hTV, ite_eq_left ⟨hUT, hTV⟩]
          · rw [ite_eq_right hTV, ite_eq_right (fun hc => hTV hc.2)]
        · rw [ite_eq_right hUT]
          exact (Finset.sum_eq_zero fun V _ => ite_eq_right (fun hc => hUT hc.1)).symm
      rw [hL, Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun V hV => ?_
      by_cases hUV : U ⊆ V
      · rw [ite_eq_left hUV, Finset.mul_sum, ← Finset.sum_filter]
        -- Bijection `T ↦ T \ U` from `{T ∈ D | U ⊆ T ∧ T ⊆ V}` to `(V \ U).powerset`.
        refine Finset.sum_bij (fun T _ => T \ U) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_filter] at hT
          rw [Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff hT.2.2 (Finset.Subset.refl U)
        · intro T₁ hT₁ T₂ hT₂ heq
          rw [Finset.mem_filter] at hT₁ hT₂
          have h1 : T₁ = U ∪ (T₁ \ U) := (Finset.union_sdiff_of_subset hT₁.2.1).symm
          have h2 : T₂ = U ∪ (T₂ \ U) := (Finset.union_sdiff_of_subset hT₂.2.1).symm
          rw [h1, h2, heq]
        · intro S hS
          rw [Finset.mem_powerset] at hS
          have hdisj : Disjoint U S := by
            rw [Finset.disjoint_left]
            intro x hxU hxS
            exact (Finset.mem_sdiff.mp (hS hxS)).2 hxU
          have hsubV : U ∪ S ⊆ V :=
            Finset.union_subset hUV (Finset.Subset.trans hS Finset.sdiff_subset)
          refine ⟨U ∪ S, Finset.mem_filter.mpr ⟨hD_down V hV (U ∪ S) hsubV,
            Finset.subset_union_left, hsubV⟩, ?_⟩
          exact Finset.union_sdiff_cancel_left hdisj
        · intro T hT
          rw [Finset.mem_filter] at hT
          have hcard : T.card = U.card + (T \ U).card := by
            have := Finset.card_sdiff_add_card_eq_card hT.2.1
            omega
          rw [hcard, pow_add]
          ring
      · rw [ite_eq_right hUV]
        exact Finset.sum_eq_zero fun T _ =>
          ite_eq_right fun hc => hUV (Finset.Subset.trans hc.1 hc.2)
    rw [hswap]
    have hinner : ∀ V ∈ D.filter (fun V => U ⊆ V),
        (((-1 : ℝ) ^ U.card) * h V) * ∑ S ∈ (V \ U).powerset, ((-1 : ℝ) ^ S.card) =
          if V = U then ((-1 : ℝ) ^ U.card) * h U else 0 := by
      intro V hV
      have hUV : U ⊆ V := (Finset.mem_filter.mp hV).2
      have hsum_alt : ∑ S ∈ (V \ U).powerset, ((-1 : ℝ) ^ S.card) =
          if V \ U = ∅ then 1 else 0 := by
        have h1 : ∑ S ∈ (V \ U).powerset, ((-1 : ℝ) ^ S.card) = ∏ _x ∈ V \ U, ((-1 : ℝ) + 1) := by
          rw [Finset.prod_add]
          refine Finset.sum_congr rfl fun S _ => by simp
        rw [h1]
        by_cases hemp : V \ U = ∅
        · rw [hemp, ite_eq_left rfl, Finset.prod_empty]
        · rw [ite_eq_right hemp]
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          exact Finset.prod_eq_zero hx (by ring)
      rw [hsum_alt]
      by_cases hVU : V = U
      · subst hVU; simp
      · have hne : V \ U ≠ ∅ := by
          intro hemp
          exact hVU (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hUV)
        simp [hVU, hne]
    rw [Finset.sum_congr rfl hinner]
    by_cases hUD : U ∈ D
    · rw [ite_eq_left hUD, Finset.sum_ite_eq']
      have hmem : U ∈ D.filter (fun V => U ⊆ V) := Finset.mem_filter.mpr ⟨hUD, Finset.Subset.refl U⟩
      rw [ite_eq_left hmem]; ring
    · rw [ite_eq_right hUD, Finset.sum_ite_eq']
      have hnot : U ∉ D.filter (fun V => U ⊆ V) := fun hc => hUD (Finset.mem_filter.mp hc).1
      rw [ite_eq_right hnot, mul_zero]
  -- Bound `|lam T| ≤ 1` for all `T ∈ D` using downward closure of `D`.
  have hlam_bound : ∀ T ∈ D, |lam T| ≤ 1 := by
    intro T hTD
    dsimp only [lam]
    rw [ite_eq_left hTD, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    have hGg_pos : 0 < G * g T := mul_pos hG_pos (hg_pos T (hD_sub T hTD))
    have hsum_nn : 0 ≤ ∑ U ∈ D.filter (fun U => T ⊆ U), h U :=
      Finset.sum_nonneg fun U hU => (hh_pos U (hD_sub U (Finset.mem_filter.mp hU).1)).le
    rw [abs_of_pos hGg_pos, abs_of_nonneg hsum_nn, one_div, inv_mul_le_iff₀ hGg_pos, mul_one]
    -- Show `∑_{U ∈ D, T ⊆ U} h U ≤ g T * G` via `∑_{S ⊆ T} h S = h T / g T`.
    have hsum_T : ∑ S ∈ T.powerset, h S = h T / g T := by
      have h1 : ∑ S ∈ T.powerset, h S = ∏ p ∈ T, (w p / (1 - w p) + 1) := by
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun S _ => by simp [h]
      rw [h1]
      dsimp only [h, g]
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hwp : w p ≠ 0 := (hw0 p (hD_sub T hTD hp)).ne'
      have h1wp : 1 - w p ≠ 0 := (sub_pos.mpr (hw1 p (hD_sub T hTD hp))).ne'
      field_simp [hwp, h1wp]
      ring
    -- Map `(S, U)` with `S ⊆ T` and `U ∈ D, T ⊆ U` injectively to `S ∪ (U \ T) ∈ D`.
    have hinj_sum : (∑ S ∈ T.powerset, h S) * (∑ U ∈ D.filter (fun U => T ⊆ U), h (U \ T)) ≤ G := by
      rw [Finset.sum_mul]
      have hprod_eq : (∑ S ∈ T.powerset, h S * ∑ U ∈ D.filter (fun U => T ⊆ U), h (U \ T)) =
          ∑ x ∈ T.powerset ×ˢ D.filter (fun U => T ⊆ U), h (x.1 ∪ (x.2 \ T)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        have hdisj : Disjoint S (U \ T) := by
          rw [Finset.disjoint_left]
          intro p hpS hpUT
          exact (Finset.mem_sdiff.mp hpUT).2 (Finset.mem_powerset.mp hS hpS)
        exact (Finset.prod_union hdisj).symm
      rw [hprod_eq]
      let φ : Finset α × Finset α → Finset α := fun x => x.1 ∪ (x.2 \ T)
      have hφ_mem : ∀ x ∈ T.powerset ×ˢ D.filter (fun U => T ⊆ U), φ x ∈ D := by
        intro ⟨S, U⟩ hx
        simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_filter] at hx
        refine hD_down U hx.2.1 (S ∪ (U \ T)) ?_
        exact Finset.union_subset (Finset.Subset.trans hx.1 hx.2.2) Finset.sdiff_subset
      have hφ_inj : Set.InjOn φ (↑(T.powerset ×ˢ D.filter (fun U => T ⊆ U))) := by
        intro ⟨S₁, U₁⟩ hx₁ ⟨S₂, U₂⟩ hx₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_filter] at hx₁ hx₂
        dsimp only [φ] at heq
        have hS_eq : S₁ = S₂ := by
          have h1 : (S₁ ∪ (U₁ \ T)) ∩ T = S₁ := by
            ext p; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨hS | ⟨_, hnot⟩, hpT⟩
              · exact hS
              · exact absurd hpT hnot
            · intro hp; exact ⟨Or.inl hp, hx₁.1 hp⟩
          have h2 : (S₂ ∪ (U₂ \ T)) ∩ T = S₂ := by
            ext p; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨hS | ⟨_, hnot⟩, hpT⟩
              · exact hS
              · exact absurd hpT hnot
            · intro hp; exact ⟨Or.inl hp, hx₂.1 hp⟩
          rw [← h1, ← h2, heq]
        have hU_eq : U₁ = U₂ := by
          have h1 : (S₁ ∪ (U₁ \ T)) \ T = U₁ \ T := by
            ext p; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hS | hUT, hnot⟩
              · exact absurd (hx₁.1 hS) hnot
              · exact hUT
            · intro hUT; exact ⟨Or.inr hUT, hUT.2⟩
          have h2 : (S₂ ∪ (U₂ \ T)) \ T = U₂ \ T := by
            ext p; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hS | hUT, hnot⟩
              · exact absurd (hx₂.1 hS) hnot
              · exact hUT
            · intro hUT; exact ⟨Or.inr hUT, hUT.2⟩
          have hsdiff : U₁ \ T = U₂ \ T := by rw [← h1, ← h2, heq]
          rw [← Finset.union_sdiff_of_subset hx₁.2.2, ← Finset.union_sdiff_of_subset hx₂.2.2, hsdiff]
        exact Prod.ext hS_eq hU_eq
      calc ∑ x ∈ T.powerset ×ˢ D.filter (fun U => T ⊆ U), h (φ x)
          = ∑ W ∈ (T.powerset ×ˢ D.filter (fun U => T ⊆ U)).image φ, h W :=
            (Finset.sum_image hφ_inj).symm
        _ ≤ ∑ W ∈ D, h W := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun W hW _ => (hh_pos W (hD_sub W hW)).le)
            intro W hW
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hW
            exact hφ_mem x hx
    have hfactor : ∑ U ∈ D.filter (fun U => T ⊆ U), h U =
        h T * ∑ U ∈ D.filter (fun U => T ⊆ U), h (U \ T) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hTU : T ⊆ U := (Finset.mem_filter.mp hU).2
      have hdisj : Disjoint T (U \ T) := Finset.disjoint_sdiff
      conv_lhs => rw [← Finset.union_sdiff_of_subset hTU]
      exact Finset.prod_union hdisj
    rw [hsum_T] at hinj_sum
    have hgT_pos : 0 < g T := hg_pos T (hD_sub T hTD)
    have hmul_g := mul_le_mul_of_nonneg_left hinj_sum hgT_pos.le
    have hsimp : g T * (h T / g T * ∑ U ∈ D.filter (fun U => T ⊆ U), h (U \ T)) =
        h T * ∑ U ∈ D.filter (fun U => T ⊆ U), h (U \ T) := by
      field_simp [hgT_pos.ne']
    rw [hfactor]
    linarith
  -- Step 1: Upper bound sifted sum by `∑_{i ∈ I} a i * (∑_{T ⊆ P_i} lam T)^2`.
  have hsift_le : ∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬ divides p i), a i ≤
      ∑ i ∈ I, a i * (∑ T ∈ (P.filter (fun p => divides p i)).powerset, lam T) ^ 2 := by
    have hsift_eq : ∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬ divides p i), a i =
        ∑ i ∈ I, a i * (if P.filter (fun p => divides p i) = ∅ then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : (∀ p ∈ P, ¬ divides p i) ↔ P.filter (fun p => divides p i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        simp only [Finset.mem_filter, not_and]
      by_cases h : ∀ p ∈ P, ¬ divides p i
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_one]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), mul_zero]
    rw [hsift_eq]
    refine Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (indicator_empty_le_sq_sum_subsets _ lam hlam_empty) (ha i hi)
  -- Step 2: Expand `(∑_{T ⊆ P_i} lam T)^2` and interchange sums into `D × D`.
  have hexpand : ∑ i ∈ I, a i * (∑ T ∈ (P.filter (fun p => divides p i)).powerset, lam T) ^ 2 =
      X * (∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ * g (T₁ ∪ T₂)) +
      ∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ * R (T₁ ∪ T₂) := by
    have hinner : ∀ i ∈ I,
        a i * (∑ T ∈ (P.filter (fun p => divides p i)).powerset, lam T) ^ 2 =
        ∑ T₁ ∈ D, ∑ T₂ ∈ D,
          if ∀ p ∈ T₁ ∪ T₂, divides p i then lam T₁ * lam T₂ * a i else 0 := by
      intro i _
      have hsub_eq : ∑ T ∈ (P.filter (fun p => divides p i)).powerset, lam T =
          ∑ T ∈ D, if ∀ p ∈ T, divides p i then lam T else 0 := by
        have hfilt_eq : (∑ T ∈ D, if ∀ p ∈ T, divides p i then lam T else 0) =
            ∑ T ∈ D.filter (fun T => ∀ p ∈ T, divides p i), lam T := by
          rw [Finset.sum_filter]
        rw [hfilt_eq]
        symm
        refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
        · intro T hT
          rw [Finset.mem_filter] at hT
          rw [Finset.mem_powerset]
          intro p hp
          exact Finset.mem_filter.mpr ⟨hD_sub T hT.1 hp, hT.2 p hp⟩
        · intro T hT
          rw [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_filter] at hT
          have hnotD : T ∉ D := fun hTD =>
            hT.2 ⟨hTD, fun p hp => (Finset.mem_filter.mp (hT.1 hp)).2⟩
          dsimp only [lam]
          exact ite_eq_right hnotD
      rw [hsub_eq, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₂ _ => ?_
      by_cases h1 : ∀ p ∈ T₁, divides p i
      · by_cases h2 : ∀ p ∈ T₂, divides p i
        · have h12 : ∀ p ∈ T₁ ∪ T₂, divides p i := by
            intro p hp; rcases Finset.mem_union.mp hp with hp1 | hp2
            · exact h1 p hp1
            · exact h2 p hp2
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h12]; ring
        · have h12 : ¬ ∀ p ∈ T₁ ∪ T₂, divides p i :=
            fun hc => h2 fun p hp => hc p (Finset.mem_union_right T₁ hp)
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h12]; ring
      · have h12 : ¬ ∀ p ∈ T₁ ∪ T₂, divides p i :=
          fun hc => h1 fun p hp => hc p (Finset.mem_union_left T₂ hp)
        rw [ite_eq_right h1, ite_eq_right h12]; ring
    rw [Finset.sum_congr rfl hinner]
    have hswap : (∑ i ∈ I, ∑ T₁ ∈ D, ∑ T₂ ∈ D,
          if ∀ p ∈ T₁ ∪ T₂, divides p i then lam T₁ * lam T₂ * a i else 0) =
        ∑ T₁ ∈ D, ∑ T₂ ∈ D, ∑ i ∈ I,
          if ∀ p ∈ T₁ ∪ T₂, divides p i then lam T₁ * lam T₂ * a i else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_comm
    rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T₂ _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    dsimp only [R]
    ring
  -- Step 3: Evaluate the main term quadratic form via `selberg_quadratic_form_eq` and `hmob`.
  have hmain : ∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ * g (T₁ ∪ T₂) = 1 / G := by
    rw [selberg_quadratic_form_eq P D hD_sub w hw0 hw1 lam]
    have hterm : ∀ U ∈ P.powerset,
        (1 / h U) * (∑ T ∈ D.filter (fun T => U ⊆ T), lam T * g T) ^ 2 =
        if U ∈ D then h U / G ^ 2 else 0 := by
      intro U hU
      rw [hmob U hU]
      by_cases hUD : U ∈ D
      · rw [ite_eq_left hUD, ite_eq_left hUD]
        have hh_ne : h U ≠ 0 := (hh_pos U (Finset.mem_powerset.mp hU)).ne'
        have hsq : ((-1 : ℝ) ^ U.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [div_pow, mul_pow, hsq, one_mul]
        field_simp [hh_ne, hG_pos.ne']
      · rw [ite_eq_right hUD, ite_eq_right hUD]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : P.powerset.filter (fun U => U ∈ D) = D := by
      ext U; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨hD_sub U h, h⟩⟩
    rw [hfilt, ← Finset.sum_div]
    change G / G ^ 2 = 1 / G
    field_simp [hG_pos.ne']
  -- Step 4: Bound the remainder sum using `|lam T| ≤ 1`.
  have hrem : ∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ * R (T₁ ∪ T₂) ≤
      ∑ T₁ ∈ D, ∑ T₂ ∈ D, |R (T₁ ∪ T₂)| := by
    refine Finset.sum_le_sum fun T₁ hT₁ => Finset.sum_le_sum fun T₂ hT₂ => ?_
    have h1 : |lam T₁| ≤ 1 := hlam_bound T₁ hT₁
    have h2 : |lam T₂| ≤ 1 := hlam_bound T₂ hT₂
    calc lam T₁ * lam T₂ * R (T₁ ∪ T₂)
        ≤ |lam T₁ * lam T₂ * R (T₁ ∪ T₂)| := le_abs_self _
      _ = |lam T₁| * |lam T₂| * |R (T₁ ∪ T₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |R (T₁ ∪ T₂)| := by
          gcongr
      _ = |R (T₁ ∪ T₂)| := by ring
  calc ∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬ divides p i), a i
      ≤ ∑ i ∈ I, a i * (∑ T ∈ (P.filter (fun p => divides p i)).powerset, lam T) ^ 2 := hsift_le
    _ = X * (1 / G) + ∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ * R (T₁ ∪ T₂) := by rw [hexpand, hmain]
    _ = X / G + ∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ * R (T₁ ∪ T₂) := by ring
    _ ≤ X / G + ∑ T₁ ∈ D, ∑ T₂ ∈ D, |R (T₁ ∪ T₂)| := by linarith [hrem]

end

end HeathBrown2001
