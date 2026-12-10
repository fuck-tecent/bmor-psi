import Mathlib

/- Adapted from zicanc, KcTargetThm12Asymptotic, verified at d0eb482f7 (Apache-2.0). -/

/-!
Brun's pure sieve in an abstract form: a weighted set, a finite set of sifting primes, and
a level-of-distribution hypothesis for the subsets of bounded size.
-/

namespace KcSieveInterior

open Finset

/-- Truncated alternating sums of binomial coefficients. -/
theorem brun_alt_choose (t R : ℕ) :
    ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * ((t + 1).choose j : ℝ) =
      (-1) ^ R * (t.choose R : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' t R]
    push_cast
    ring

/-- Bonferroni's inequality for the truncated alternating sum of binomial coefficients. -/
theorem brun_bonferroni (s R : ℕ) :
    |(if s = 0 then (1 : ℝ) else 0) - ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * (s.choose j : ℝ)|
      ≤ (s.choose (R + 1) : ℝ) := by
  cases s with
  | zero =>
    have h : ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ) = 1 := by
      rw [Finset.sum_range_succ']
      simp
    rw [h]
    simp
  | succ t =>
    have h1 : t.choose R ≤ (t + 1).choose (R + 1) := by
      rw [Nat.choose_succ_succ']
      exact Nat.le_add_right _ _
    rw [brun_alt_choose, ite_eq_right (Nat.succ_ne_zero t), zero_sub, abs_neg, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    exact_mod_cast h1

/-- Bonferroni's inequality for the subsets of a finite set, counted by size. -/
theorem brun_bonferroni_finset {α : Type*} [DecidableEq α] (S : Finset α) (R : ℕ) :
    |(if S = ∅ then (1 : ℝ) else 0) -
        ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * (S.card.choose j : ℝ)|
      ≤ (S.card.choose (R + 1) : ℝ) := by
  have h := brun_bonferroni S.card R
  by_cases hS : S = ∅
  · rw [ite_eq_left hS]
    rw [ite_eq_left (Finset.card_eq_zero.mpr hS)] at h
    exact h
  · rw [ite_eq_right hS]
    rw [ite_eq_right (fun h0 => hS (Finset.card_eq_zero.mp h0))] at h
    exact h

/-- Weighted form of Bonferroni's inequality. -/
theorem brun_weighted {ι α : Type*} [DecidableEq α] (Ω : Finset ι) (x : ι → ℝ)
    (hx : ∀ n ∈ Ω, 0 ≤ x n) (D : ι → Finset α) (R : ℕ) :
    |(∑ n ∈ Ω.filter (fun n => D n = ∅), x n) -
        ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * ∑ n ∈ Ω, x n * ((D n).card.choose j : ℝ)|
      ≤ ∑ n ∈ Ω, x n * ((D n).card.choose (R + 1) : ℝ) := by
  have e1 : ∑ n ∈ Ω.filter (fun n => D n = ∅), x n
      = ∑ n ∈ Ω, x n * (if D n = ∅ then (1 : ℝ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : D n = ∅
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have e2 : ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * ∑ n ∈ Ω, x n * ((D n).card.choose j : ℝ)
      = ∑ n ∈ Ω, x n * ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * ((D n).card.choose j : ℝ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have key : (∑ n ∈ Ω.filter (fun n => D n = ∅), x n) -
        ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * ∑ n ∈ Ω, x n * ((D n).card.choose j : ℝ)
      = ∑ n ∈ Ω, x n * ((if D n = ∅ then (1 : ℝ) else 0) -
          ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * ((D n).card.choose j : ℝ)) := by
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [key]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [abs_mul, abs_of_nonneg (hx n hn)]
  exact mul_le_mul_of_nonneg_left (brun_bonferroni_finset (D n) R) (hx n hn)

/-- The number of `j`-element subsets of `S ⊆ P`, as a sum over the `j`-element subsets
of `P`. -/
theorem brun_choose_eq_sum {α : Type*} [DecidableEq α] {P S : Finset α} (hS : S ⊆ P) (j : ℕ) :
    (S.card.choose j : ℝ) = ∑ T ∈ powersetCard j P, if T ⊆ S then (1 : ℝ) else 0 := by
  have h : powersetCard j S = (powersetCard j P).filter (fun T => T ⊆ S) := by
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans hS, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  rw [Finset.sum_boole, ← h, Finset.card_powersetCard]

/-- Exchange of the order of summation. -/
theorem brun_exchange {ι α : Type*} [DecidableEq α] (Ω : Finset ι) (x : ι → ℝ)
    (P : Finset α) (D : ι → Finset α) (hD : ∀ n ∈ Ω, D n ⊆ P) (j : ℕ) :
    ∑ n ∈ Ω, x n * ((D n).card.choose j : ℝ)
      = ∑ T ∈ powersetCard j P, ∑ n ∈ Ω.filter (fun n => T ⊆ D n), x n := by
  have h1 : ∀ n ∈ Ω, x n * ((D n).card.choose j : ℝ)
      = ∑ T ∈ powersetCard j P, if T ⊆ D n then x n else 0 := by
    intro n hn
    rw [brun_choose_eq_sum (hD n hn) j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : T ⊆ D n
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_filter]

/-- Bonferroni truncation of the sifted sum. -/
theorem brun_truncate {ι α : Type*} [DecidableEq α] (Ω : Finset ι) (x : ι → ℝ)
    (hx : ∀ n ∈ Ω, 0 ≤ x n) (P : Finset α) (D : ι → Finset α) (hD : ∀ n ∈ Ω, D n ⊆ P)
    (R : ℕ) :
    |(∑ n ∈ Ω.filter (fun n => D n = ∅), x n) -
        ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j *
          ∑ T ∈ powersetCard j P, ∑ n ∈ Ω.filter (fun n => T ⊆ D n), x n|
      ≤ ∑ T ∈ powersetCard (R + 1) P, ∑ n ∈ Ω.filter (fun n => T ⊆ D n), x n := by
  have h := brun_weighted Ω x hx D R
  simp only [brun_exchange Ω x P D hD] at h
  exact h

/-- The level hypothesis summed over the subsets of a given size. -/
theorem brun_level_sum {ι α : Type*} [DecidableEq α] (Ω : Finset ι) (x : ι → ℝ)
    (P : Finset α) (D : ι → Finset α) (g : α → ℝ) (X : ℝ) (R : ℕ) (r : ℝ)
    (hlevel : ∀ T : Finset α, T ⊆ P → T.card ≤ R + 1 →
      |(∑ n ∈ Ω.filter (fun n => T ⊆ D n), x n) - X * ∏ l ∈ T, g l| ≤ r)
    (j : ℕ) (hj : j ≤ R + 1) :
    |(∑ T ∈ powersetCard j P, ∑ n ∈ Ω.filter (fun n => T ⊆ D n), x n) -
        X * ∑ T ∈ powersetCard j P, ∏ l ∈ T, g l| ≤ r * (P.card.choose j : ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ T ∈ powersetCard j P,
      |(∑ n ∈ Ω.filter (fun n => T ⊆ D n), x n) - X * ∏ l ∈ T, g l| ≤ r := by
    intro T hT
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hT
    exact hlevel T h1 (by omega)
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

/-- Expansion of the sieve product into elementary symmetric sums. -/
theorem brun_prod_expand {α : Type*} [DecidableEq α] (g : α → ℝ) (P : Finset α) (M : ℕ)
    (hM : P.card < M) :
    ∏ l ∈ P, (1 - g l) =
      ∑ j ∈ range M, (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, ∏ l ∈ T, g l := by
  have h1 : ∏ l ∈ P, (1 - g l) = ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ l ∈ T, g l := by
    have h0 : ∏ l ∈ P, (1 - g l) = ∏ l ∈ P, (1 + -g l) := by
      refine Finset.prod_congr rfl fun l _ => ?_
      ring
    rw [h0, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_neg]
  have h2 : ∀ j ∈ range (P.card + 1),
      ∑ T ∈ powersetCard j P, (-1 : ℝ) ^ T.card * ∏ l ∈ T, g l
        = (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j P, ∏ l ∈ T, g l := by
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_powersetCard.mp hT).2]
  rw [h1, Finset.sum_powerset, Finset.sum_congr rfl h2]
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j _ hj
    rw [Finset.mem_range] at hj
    have h3 : powersetCard j P = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    rw [h3, Finset.sum_empty, mul_zero]

/-- Recursion for the elementary symmetric sums when one element is added. -/
theorem brun_esymm_insert {α : Type*} [DecidableEq α] (g : α → ℝ) {a : α} {s : Finset α}
    (ha : a ∉ s) (j : ℕ) :
    ∑ T ∈ powersetCard (j + 1) (insert a s), ∏ l ∈ T, g l
      = (∑ T ∈ powersetCard (j + 1) s, ∏ l ∈ T, g l) +
        g a * ∑ T ∈ powersetCard j s, ∏ l ∈ T, g l := by
  have hnot : ∀ T ∈ powersetCard j s, a ∉ T := fun T hT h =>
    ha ((Finset.mem_powersetCard.mp hT).1 h)
  have hdisj : Disjoint (powersetCard (j + 1) s) ((powersetCard j s).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro T hT hT'
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT'
    exact ha ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self a U))
  have hinj : Set.InjOn (insert a) (powersetCard j s : Set (Finset α)) := by
    intro T1 hT1 T2 hT2 h
    have e1 : (insert a T1).erase a = T1 := Finset.erase_insert (hnot T1 (Finset.mem_coe.mp hT1))
    have e2 : (insert a T2).erase a = T2 := Finset.erase_insert (hnot T2 (Finset.mem_coe.mp hT2))
    exact e1.symm.trans ((congrArg (fun U => Finset.erase U a) h).trans e2)
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.prod_insert (hnot T hT)]

/-- A Bernoulli-type lower bound for a power of a sum. -/
theorem brun_pow_add_ge (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (n : ℕ) :
    a ^ (n + 1) + ((n : ℝ) + 1) * a ^ n * h ≤ (a + h) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (a + h) * (a ^ (n + 1) + ((n : ℝ) + 1) * a ^ n * h)
        ≤ (a + h) * (a + h) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left ih (add_nonneg ha hh)
    have h3 : 0 ≤ ((n : ℝ) + 1) * (a ^ n * h ^ 2) := by positivity
    calc a ^ (n + 1 + 1) + (((n + 1 : ℕ) : ℝ) + 1) * a ^ (n + 1) * h
        = (a + h) * (a ^ (n + 1) + ((n : ℝ) + 1) * a ^ n * h)
            - ((n : ℝ) + 1) * (a ^ n * h ^ 2) := by
          push_cast
          ring
      _ ≤ (a + h) * (a + h) ^ (n + 1) := by linarith
      _ = (a + h) ^ (n + 1 + 1) := by ring

/-- The elementary symmetric sum of degree `j` is at most the `j`-th power of the sum
divided by `j!`. -/
theorem brun_esymm_le {α : Type*} [DecidableEq α] (g : α → ℝ) (P : Finset α)
    (hg : ∀ l ∈ P, 0 ≤ g l) (j : ℕ) :
    ∑ T ∈ powersetCard j P, ∏ l ∈ T, g l ≤ (∑ l ∈ P, g l) ^ j / (j.factorial : ℝ) := by
  have key : ∀ Q : Finset α, (∀ l ∈ Q, 0 ≤ g l) → ∀ j : ℕ,
      ∑ T ∈ powersetCard j Q, ∏ l ∈ T, g l ≤ (∑ l ∈ Q, g l) ^ j / (j.factorial : ℝ) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      intro _ j
      cases j with
      | zero => simp
      | succ j =>
        have h0 : powersetCard (j + 1) (∅ : Finset α) = ∅ :=
          Finset.powersetCard_eq_empty.mpr (by simp)
        rw [h0, Finset.sum_empty, Finset.sum_empty]
        positivity
    | insert a s ha ih =>
      intro hg j
      have hg' : ∀ l ∈ s, 0 ≤ g l := fun l hl => hg l (Finset.mem_insert_of_mem hl)
      have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
      have hG0 : 0 ≤ ∑ l ∈ s, g l := Finset.sum_nonneg hg'
      cases j with
      | zero => simp
      | succ j =>
        have h1 := ih hg' (j + 1)
        have h2 := ih hg' j
        have h3 := brun_pow_add_ge (∑ l ∈ s, g l) (g a) hG0 hga j
        have hf : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hfp : (0 : ℝ) < (j.factorial : ℝ) := by positivity
        have hfp' : (0 : ℝ) < ((j + 1).factorial : ℝ) := by positivity
        rw [le_div_iff₀ hfp'] at h1
        rw [le_div_iff₀ hfp] at h2
        rw [brun_esymm_insert g ha j, Finset.sum_insert ha, le_div_iff₀ hfp']
        have h4 : ((j : ℝ) + 1) * g a *
              ((∑ T ∈ powersetCard j s, ∏ l ∈ T, g l) * (j.factorial : ℝ))
            ≤ ((j : ℝ) + 1) * g a * (∑ l ∈ s, g l) ^ j :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) hga)
        have h5 : ((∑ T ∈ powersetCard (j + 1) s, ∏ l ∈ T, g l) +
              g a * ∑ T ∈ powersetCard j s, ∏ l ∈ T, g l) * ((j + 1).factorial : ℝ)
            = (∑ T ∈ powersetCard (j + 1) s, ∏ l ∈ T, g l) * ((j + 1).factorial : ℝ)
              + ((j : ℝ) + 1) * g a *
                ((∑ T ∈ powersetCard j s, ∏ l ∈ T, g l) * (j.factorial : ℝ)) := by
          rw [hf]
          ring
        have h6 : (g a + ∑ l ∈ s, g l) ^ (j + 1) = ((∑ l ∈ s, g l) + g a) ^ (j + 1) := by
          rw [add_comm]
        rw [h5, h6]
        linarith
  exact key P hg j

/-- A sequence that at least halves at each step from `k` on has tail sums at most twice
its value at `k`. -/
theorem brun_geom_tail (c : ℕ → ℝ) (k : ℕ) (h : ∀ j, k ≤ j → 2 * c (j + 1) ≤ c j) (m : ℕ) :
    ∑ i ∈ range m, c (k + i) + 2 * c (k + m) ≤ 2 * c k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := h (k + m) (Nat.le_add_right k m)
    have e : k + (m + 1) = k + m + 1 := rfl
    rw [Finset.sum_range_succ, e]
    linarith

/-- The ratio of consecutive terms `G ^ j / j!`. -/
theorem brun_ratio (G : ℝ) (hG : 0 ≤ G) (j : ℕ) (h : 2 * G ≤ (j : ℝ) + 1) :
    2 * (G ^ (j + 1) / ((j + 1).factorial : ℝ)) ≤ G ^ j / (j.factorial : ℝ) := by
  have hf : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hfp : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have h0 : 0 ≤ G ^ j * (j.factorial : ℝ) := mul_nonneg (pow_nonneg hG j) hfp.le
  have h1 := mul_le_mul_of_nonneg_left h h0
  rw [hf, pow_succ, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hj hfp) hfp]
  linarith

/-- The tail of the elementary symmetric sums beyond degree `R`. -/
theorem brun_tail_sum {α : Type*} [DecidableEq α] (g : α → ℝ) (P : Finset α)
    (hg0 : ∀ l ∈ P, 0 ≤ g l) (G : ℝ) (hG : ∑ l ∈ P, g l ≤ G) (R : ℕ)
    (hGR : 2 * G ≤ (R : ℝ) + 2) (m : ℕ) :
    ∑ i ∈ range m, ∑ T ∈ powersetCard (R + 1 + i) P, ∏ l ∈ T, g l
      ≤ 2 * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) := by
  have hG0 : 0 ≤ ∑ l ∈ P, g l := Finset.sum_nonneg hg0
  have hGnn : 0 ≤ G := hG0.trans hG
  have hle : ∀ j : ℕ,
      ∑ T ∈ powersetCard j P, ∏ l ∈ T, g l ≤ G ^ j / (j.factorial : ℝ) := by
    intro j
    refine (brun_esymm_le g P hg0 j).trans ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hG0 hG j) (by positivity)
  have hrat : ∀ j, R + 1 ≤ j →
      2 * (G ^ (j + 1) / ((j + 1).factorial : ℝ)) ≤ G ^ j / (j.factorial : ℝ) := by
    intro j hj
    refine brun_ratio G hGnn j ?_
    have h1 : ((R : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hgeo : ∑ i ∈ range m, G ^ (R + 1 + i) / ((R + 1 + i).factorial : ℝ)
        + 2 * (G ^ (R + 1 + m) / ((R + 1 + m).factorial : ℝ))
      ≤ 2 * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) :=
    brun_geom_tail (fun j => G ^ j / (j.factorial : ℝ)) (R + 1) hrat m
  have hlast : 0 ≤ G ^ (R + 1 + m) / ((R + 1 + m).factorial : ℝ) :=
    div_nonneg (pow_nonneg hGnn _) (by positivity)
  calc ∑ i ∈ range m, ∑ T ∈ powersetCard (R + 1 + i) P, ∏ l ∈ T, g l
      ≤ ∑ i ∈ range m, G ^ (R + 1 + i) / ((R + 1 + i).factorial : ℝ) :=
        Finset.sum_le_sum fun i _ => hle (R + 1 + i)
    _ ≤ 2 * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) := by linarith

/-- The number of subsets with at most `m` elements of a set with `p` elements. -/
theorem brun_sum_choose_le (p m : ℕ) : ∑ j ∈ range (m + 1), p.choose j ≤ (p + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : p.choose (m + 1) ≤ p ^ (m + 1) := Nat.choose_le_pow p (m + 1)
    have h2 : p ^ (m + 1) ≤ p * (p + 1) ^ m := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left p (Nat.pow_le_pow_left (Nat.le_succ p) m)
    rw [Finset.sum_range_succ]
    calc ∑ j ∈ range (m + 1), p.choose j + p.choose (m + 1)
        ≤ (p + 1) ^ m + p * (p + 1) ^ m := Nat.add_le_add ih (h1.trans h2)
      _ = (p + 1) ^ (m + 1) := by ring

/-- Abstract combination of the estimates of the pure sieve. -/
theorem brun_combine (S0 X r c : ℝ) (hX : 0 ≤ X) (hr : 0 ≤ r) (R m p : ℕ) (a e : ℕ → ℝ)
    (he : ∀ j, 0 ≤ e j)
    (h1 : |S0 - ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * a j| ≤ a (R + 1))
    (h2 : ∀ j, j ≤ R + 1 → |a j - X * e j| ≤ r * (p.choose j : ℝ))
    (h4 : ∑ i ∈ range m, e (R + 1 + i) ≤ 2 * c)
    (h5 : e (R + 1) ≤ c) :
    |S0 - X * ∑ j ∈ range (R + 1 + m), (-1 : ℝ) ^ j * e j|
      ≤ 3 * X * c + r * ((p : ℝ) + 1) ^ (R + 1) := by
  have k1 : ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * (a j - X * e j)
      = ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * a j
        - X * ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * e j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have b1 : |S0 - ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * a j|
      ≤ X * c + r * (p.choose (R + 1) : ℝ) := by
    have h := (abs_le.mp (h2 (R + 1) le_rfl)).2
    have h' : X * e (R + 1) ≤ X * c := mul_le_mul_of_nonneg_left h5 hX
    linarith
  have b2 : |∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * (a j - X * e j)|
      ≤ ∑ j ∈ range (R + 1), r * (p.choose j : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact h2 j (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have b3 : |∑ i ∈ range m, (-1 : ℝ) ^ (R + 1 + i) * e (R + 1 + i)| ≤ 2 * c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_trans (Finset.sum_le_sum fun i _ => ?_) h4)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (he _)]
  have b3' : |X * ∑ i ∈ range m, (-1 : ℝ) ^ (R + 1 + i) * e (R + 1 + i)| ≤ X * (2 * c) := by
    rw [abs_mul, abs_of_nonneg hX]
    exact mul_le_mul_of_nonneg_left b3 hX
  have b6 : (∑ j ∈ range (R + 1), r * (p.choose j : ℝ)) + r * (p.choose (R + 1) : ℝ)
      ≤ r * ((p : ℝ) + 1) ^ (R + 1) := by
    have e1 : ∑ j ∈ range (R + 1 + 1), r * (p.choose j : ℝ)
        = (∑ j ∈ range (R + 1), r * (p.choose j : ℝ)) + r * (p.choose (R + 1) : ℝ) :=
      Finset.sum_range_succ _ _
    rw [← e1, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hr
    have h := brun_sum_choose_le p (R + 1)
    exact_mod_cast h
  have key : S0 - X * ∑ j ∈ range (R + 1 + m), (-1 : ℝ) ^ j * e j
      = (S0 - ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * a j)
        + ∑ j ∈ range (R + 1), (-1 : ℝ) ^ j * (a j - X * e j)
        - X * ∑ i ∈ range m, (-1 : ℝ) ^ (R + 1 + i) * e (R + 1 + i) := by
    rw [Finset.sum_range_add, k1]
    ring
  rw [key]
  have c1 := abs_le.mp b1
  have c2 := abs_le.mp b2
  have c3 := abs_le.mp b3'
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

/-- Brun's pure sieve.  `D n` is the set of sifting primes attached to `n`. -/
theorem brun_pure {ι : Type*} (Ω : Finset ι) (x : ι → ℝ) (hx : ∀ n ∈ Ω, 0 ≤ x n)
    (P : Finset ℕ) (D : ι → Finset ℕ) (hD : ∀ n ∈ Ω, D n ⊆ P)
    (g : ℕ → ℝ) (hg0 : ∀ l ∈ P, 0 ≤ g l)
    (X : ℝ) (hX : 0 ≤ X) (R : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hlevel : ∀ T : Finset ℕ, T ⊆ P → T.card ≤ R + 1 →
      |(∑ n ∈ Ω.filter (fun n => T ⊆ D n), x n) - X * ∏ l ∈ T, g l| ≤ r)
    (G : ℝ) (hG : ∑ l ∈ P, g l ≤ G) (hGR : 2 * G ≤ (R : ℝ) + 2) :
    |(∑ n ∈ Ω.filter (fun n => D n = ∅), x n) - X * ∏ l ∈ P, (1 - g l)| ≤
      3 * X * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) + r * ((P.card : ℝ) + 1) ^ (R + 1) := by
  have hG0 : 0 ≤ ∑ l ∈ P, g l := Finset.sum_nonneg hg0
  have he : ∀ j : ℕ, 0 ≤ ∑ T ∈ powersetCard j P, ∏ l ∈ T, g l := by
    intro j
    refine Finset.sum_nonneg fun T hT => Finset.prod_nonneg fun l hl => ?_
    exact hg0 l ((Finset.mem_powersetCard.mp hT).1 hl)
  have h5 : ∑ T ∈ powersetCard (R + 1) P, ∏ l ∈ T, g l
      ≤ G ^ (R + 1) / ((R + 1).factorial : ℝ) := by
    refine (brun_esymm_le g P hg0 (R + 1)).trans ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hG0 hG _) (by positivity)
  rw [brun_prod_expand g P (R + 1 + (P.card + 1)) (by omega)]
  exact brun_combine _ X r _ hX hr R (P.card + 1) P.card
    (fun j => ∑ T ∈ powersetCard j P, ∑ n ∈ Ω.filter (fun n => T ⊆ D n), x n)
    (fun j => ∑ T ∈ powersetCard j P, ∏ l ∈ T, g l) he
    (brun_truncate Ω x hx P D hD R)
    (fun j hj => brun_level_sum Ω x P D g X R r hlevel j hj)
    (brun_tail_sum g P hg0 G hG R hGR (P.card + 1))
    h5

/-- The truncation term is exponentially small once `R + 1 ≥ 8 G`. -/
theorem brun_tail (G : ℝ) (R : ℕ) (hG : 0 ≤ G) (h : 8 * G ≤ (R : ℝ) + 1) :
    G ^ (R + 1) / ((R + 1).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (R + 1) := by
  have hm : (0 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by positivity
  have h1 : ((R + 1 : ℕ) : ℝ) ^ (R + 1) / ((R + 1).factorial : ℝ)
      ≤ Real.exp ((R + 1 : ℕ) : ℝ) := Real.pow_div_factorial_le_exp _ hm (R + 1)
  have h2 : Real.exp ((R + 1 : ℕ) : ℝ) = Real.exp 1 ^ (R + 1) := (Real.exp_one_pow (R + 1)).symm
  have h3 : Real.exp 1 ≤ 4 := by
    have h30 := Real.exp_one_lt_three
    linarith
  have h4 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hG' : G ≤ ((R + 1 : ℕ) : ℝ) / 8 := by
    push_cast
    linarith
  have hf : (0 : ℝ) < ((R + 1).factorial : ℝ) := by positivity
  have h8 : (0 : ℝ) < (8 : ℝ) ^ (R + 1) := by positivity
  calc G ^ (R + 1) / ((R + 1).factorial : ℝ)
      ≤ (((R + 1 : ℕ) : ℝ) / 8) ^ (R + 1) / ((R + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hG hG' _) hf.le
    _ = (((R + 1 : ℕ) : ℝ) ^ (R + 1) / ((R + 1).factorial : ℝ)) / (8 : ℝ) ^ (R + 1) := by
        rw [div_pow]
        ring
    _ ≤ Real.exp 1 ^ (R + 1) / (8 : ℝ) ^ (R + 1) := by
        rw [← h2]
        exact div_le_div_of_nonneg_right h1 h8.le
    _ ≤ (4 : ℝ) ^ (R + 1) / (8 : ℝ) ^ (R + 1) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ h4 h3 _) h8.le
    _ = (1 / 2 : ℝ) ^ (R + 1) := by
        rw [← div_pow]
        norm_num

end KcSieveInterior
