import Mathlib
/-
Authors: Claude Opus 4.5, GPT 5.1 Pro, GPT 5.2, Cameron Freer
https://github.com/cameronfreer/erdos124/tree/dc24b54bc8bc024a74faec43788550859f59f38e
MIT License

Copyright (c) 2025

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ’Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ’AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
namespace Brown124
open Finset BigOperators
def largestExp (b n : ℕ) : ℕ := (Nat.digits b n).length - 1

lemma pow_largestExp_le {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    b ^ (largestExp b n) ≤ n := by
  unfold largestExp
  have h1 : 1 < b := by omega
  have hne : n ≠ 0 := hn.ne'
  have hlen : 0 < (Nat.digits b n).length := by
    rw [List.length_pos_iff_ne_nil]
    exact Nat.digits_ne_nil_iff_ne_zero.mpr hne
  have hle := Nat.base_pow_length_digits_le b n h1 hne
  have hpow : b ^ (Nat.digits b n).length = b ^ ((Nat.digits b n).length - 1 + 1) := by
    congr 1; omega
  rw [hpow, pow_succ] at hle
  have hb_pos : 0 < b := by omega
  calc b ^ ((Nat.digits b n).length - 1) ≤ b ^ ((Nat.digits b n).length - 1) * b / b := by
         rw [Nat.mul_div_cancel _ hb_pos]
       _ ≤ b * n / b := Nat.div_le_div_right hle
       _ = n := Nat.mul_div_cancel_left n hb_pos

lemma lt_pow_largestExp_succ {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    n < b ^ (largestExp b n + 1) := by
  unfold largestExp
  have h1 : 1 < b := by omega
  have hne : n ≠ 0 := hn.ne'
  have hlen : 0 < (Nat.digits b n).length := by
    rw [List.length_pos_iff_ne_nil]
    exact Nat.digits_ne_nil_iff_ne_zero.mpr hne
  have hlt : n < b ^ (Nat.digits b n).length := Nat.lt_base_pow_length_digits h1
  calc n < b ^ (Nat.digits b n).length := hlt
       _ = b ^ ((Nat.digits b n).length - 1 + 1) := by congr 1; omega

lemma capacity_lemma {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    (hsum : 1 ≤ ∑ i : Fin k, (1 : ℚ) / (d i - 1))
    {n : ℕ} (hn : 0 < n) :
    (n : ℚ) ≤ ∑ i : Fin k, ((d i) ^ (largestExp (d i) n + 1) - 1 : ℚ) / ((d i) - 1) := by

  have h1 : ∀ i, (n : ℚ) / ((d i : ℚ) - 1) ≤
      ((d i) ^ (largestExp (d i) n + 1) - 1 : ℚ) / ((d i : ℚ) - 1) := by
    intro i
    have hdi : 2 ≤ d i := hd i
    have hd_pos : 0 < (d i : ℚ) - 1 := by
      have : 1 < d i := by omega
      simp only [sub_pos, Nat.one_lt_cast, this]
    apply div_le_div_of_nonneg_right _ (le_of_lt hd_pos)
    have hlt := lt_pow_largestExp_succ hdi hn

    have hpow_ge_one : 1 ≤ (d i) ^ (largestExp (d i) n + 1) :=
      Nat.one_le_pow _ _ (by omega : 0 < d i)
    have hle : n ≤ (d i) ^ (largestExp (d i) n + 1) - 1 := by omega

    have hpow_pos : 0 < (d i) ^ (largestExp (d i) n + 1) := by positivity
    calc (n : ℚ) ≤ ((d i) ^ (largestExp (d i) n + 1) - 1 : ℕ) := by exact_mod_cast hle
      _ = (d i : ℚ) ^ (largestExp (d i) n + 1) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < d i))]
          simp [Nat.cast_pow]
  have h2 : ∀ i, (1 : ℚ) / ((d i : ℚ) - 1) = 1 / (d i - 1 : ℚ) := fun i => rfl
  calc (n : ℚ) = n * 1 := by ring
    _ ≤ n * ∑ i : Fin k, (1 : ℚ) / (d i - 1) := by
        have hn' : (0 : ℚ) ≤ n := Nat.cast_nonneg n
        nlinarith
    _ = ∑ i : Fin k, n * (1 / ((d i : ℚ) - 1)) := by rw [Finset.mul_sum]
    _ = ∑ i : Fin k, (n : ℚ) / ((d i : ℚ) - 1) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ ∑ i : Fin k, ((d i) ^ (largestExp (d i) n + 1) - 1 : ℚ) / ((d i : ℚ) - 1) := by
        apply Finset.sum_le_sum
        intro i _
        exact h1 i

def partialSum (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, a i

lemma brown_achievable_range (a : ℕ → ℕ) (h0 : a 0 = 1)
    (hstep : ∀ m, a (m + 1) ≤ 1 + partialSum a (m + 1)) :
    ∀ n, ∀ k ≤ partialSum a n,
      ∃ s : Finset ℕ, (∀ i ∈ s, i < n) ∧ ∑ i ∈ s, a i = k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [partialSum, Finset.range_zero, Finset.sum_empty, Nat.le_zero] at hk
    subst hk
    exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    intro k hk

    have hsum_succ : partialSum a (n + 1) = partialSum a n + a n := by
      simp only [partialSum, Finset.sum_range_succ]
    by_cases hk_small : k ≤ partialSum a n
    ·
      obtain ⟨s, hs_bound, hs_sum⟩ := ih k hk_small
      exact ⟨s, fun i hi => Nat.lt_succ_of_lt (hs_bound i hi), hs_sum⟩
    ·
      push Not at hk_small
      have hk_bound : k - a n ≤ partialSum a n := by
        rw [hsum_succ] at hk
        omega

      obtain ⟨s, hs_bound, hs_sum⟩ := ih (k - a n) hk_bound
      have hn_notin : n ∉ s := fun h => Nat.lt_irrefl n (hs_bound n h)
      use insert n s
      constructor
      · intro i hi
        simp only [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hs_bound i hi)
      · rw [Finset.sum_insert hn_notin, hs_sum]
        have han_le : a n ≤ k := by

          have hstep_n : a n ≤ 1 + partialSum a n := by
            have := hstep (n - 1)
            cases n with
            | zero => simp [h0, partialSum]
            | succ n' =>
              simp only [Nat.succ_sub_one] at this
              exact this
          omega
        omega

theorem brown_complete (a : ℕ → ℕ) (h0 : a 0 = 1)
    (hpos : ∀ n, 0 < a n)
    (hstep : ∀ m, a (m + 1) ≤ 1 + partialSum a (m + 1)) :
    ∀ N, ∃ s : Finset ℕ, ∑ i ∈ s, a i = N := by
  intro N

  have hgrows : ∀ n, n ≤ partialSum a n := by
    intro n
    induction n with
    | zero => simp [partialSum]
    | succ n ih =>
      have hsum_succ : partialSum a (n + 1) = partialSum a n + a n := by
        simp only [partialSum, Finset.sum_range_succ]
      have han_pos : 0 < a n := hpos n
      omega
  have hN_le : N ≤ partialSum a N := hgrows N
  obtain ⟨s, _, hs_sum⟩ := brown_achievable_range a h0 hstep N N hN_le
  exact ⟨s, hs_sum⟩

structure BasePower (k : ℕ) where
  idx : Fin k
  exp : ℕ
  deriving DecidableEq

def BasePower.val {k : ℕ} (d : Fin k → ℕ) (p : BasePower k) : ℕ :=
  d p.idx ^ p.exp

def powersUpTo (k : ℕ) (d : Fin k → ℕ) (M : ℕ) : Finset (BasePower k) :=
  (Finset.univ (α := Fin k) ×ˢ Finset.range (M + 1)).filter (fun p => d p.1 ^ p.2 ≤ M)
    |>.map ⟨fun p => ⟨p.1, p.2⟩, fun _ _ h => by
      simp only [BasePower.mk.injEq] at h; ext <;> simp [h.1, h.2]⟩

lemma geom_series_eq_sum (d : ℕ) (_hd : 2 ≤ d) (e : ℕ) :
    ((d : ℚ) ^ (e + 1) - 1) / ((d : ℚ) - 1) =
      ∑ j ∈ Finset.range (e + 1), (d : ℚ) ^ j := by
  have hd_ne_one : (d : ℚ) ≠ 1 := by
    have : (1 : ℕ) < d := by omega
    exact_mod_cast (ne_of_gt this)
  have hd1 : (d : ℚ) - 1 ≠ 0 := by
    linarith [show (1 : ℚ) < d from by exact_mod_cast (by omega : 1 < d)]
  have hgeom := geom_sum_eq hd_ne_one (e + 1)

  rw [hgeom]

lemma pow_le_of_le_largestExp {d n j : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (hj : j ≤ largestExp d n) : d ^ j ≤ n := by
  have hle := pow_largestExp_le hd hn
  calc d ^ j ≤ d ^ largestExp d n := Nat.pow_le_pow_right (by omega : 1 ≤ d) hj
       _ ≤ n := hle

lemma mem_powersUpTo_iff {k : ℕ} {d : Fin k → ℕ} {M : ℕ} (p : BasePower k) :
    p ∈ powersUpTo k d M ↔ d p.idx ^ p.exp ≤ M ∧ p.exp ≤ M := by
  unfold powersUpTo
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    Finset.mem_range, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨i, e⟩, ⟨he_range, hpow⟩, heq⟩
    cases p with | mk idx exp =>
    change BasePower.mk i e = BasePower.mk idx exp at heq
    simp only [BasePower.mk.injEq] at heq
    obtain ⟨hi, he⟩ := heq
    subst hi he
    exact ⟨hpow, Nat.lt_succ_iff.mp he_range⟩
  · intro ⟨hpow, he_range⟩
    exact ⟨⟨p.idx, p.exp⟩, ⟨Nat.lt_succ_of_le he_range, hpow⟩, rfl⟩

def onesInP (k : ℕ) (_d : Fin k → ℕ) (_M : ℕ) : Finset (BasePower k) :=
  (Finset.univ : Finset (Fin k)).map
    ⟨fun i => ⟨i, 0⟩, fun _ _ h => congrArg BasePower.idx h⟩

lemma onesInP_subset {k : ℕ} {d : Fin k → ℕ} {M : ℕ} (hM : 0 < M) :
    onesInP k d M ⊆ powersUpTo k d M := by
  intro p hp
  simp only [onesInP, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hp
  obtain ⟨i, hi⟩ := hp
  change BasePower.mk i 0 = p at hi
  rw [← hi, mem_powersUpTo_iff]
  simp only [pow_zero]
  exact ⟨hM, Nat.zero_le M⟩

lemma onesInP_card {k : ℕ} {d : Fin k → ℕ} {M : ℕ} :
    (onesInP k d M).card = k := by
  simp only [onesInP, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma onesInP_sum {k : ℕ} {d : Fin k → ℕ} {M : ℕ} :
    ∑ p ∈ onesInP k d M, p.val d = k := by
  unfold onesInP
  rw [sum_map]
  change (∑ i : Fin k, d i ^ 0) = k
  simp

lemma density_key' {k : ℕ} {d : Fin k → ℕ} (_hd : ∀ i, 2 ≤ d i) (hk : 2 ≤ k)
    (hsum : 1 ≤ ∑ i : Fin k, (1 : ℚ) / (d i - 1)) :
    ∃ i : Fin k, d i ≤ k + 1 := by

  by_contra h
  push Not at h
  have hall_large : ∀ i : Fin k, d i ≥ k + 2 := fun i => Nat.lt_iff_add_one_le.mp (h i)
  have hbound : ∀ i : Fin k, (1 : ℚ) / (d i - 1) ≤ 1 / (k + 1) := by
    intro i
    have hdi : d i ≥ k + 2 := hall_large i
    have hpos : (0 : ℚ) < k + 1 := by positivity
    have hge : (d i : ℚ) - 1 ≥ k + 1 := by
      have : (k + 2 : ℕ) ≤ d i := hdi
      have h1 : (k + 2 : ℚ) ≤ (d i : ℚ) := by exact_mod_cast this
      linarith
    exact one_div_le_one_div_of_le hpos hge
  have htotal : ∑ i : Fin k, (1 : ℚ) / (d i - 1) ≤ k * (1 / (k + 1)) := by
    calc ∑ i : Fin k, (1 : ℚ) / (d i - 1)
        ≤ ∑ _i : Fin k, (1 : ℚ) / (k + 1) := Finset.sum_le_sum (fun i _ => hbound i)
      _ = k * (1 / (k + 1)) := by simp [Finset.sum_const]
  have hlt : k * (1 / (k + 1 : ℚ)) < 1 := by
    have hk_pos : (0 : ℚ) < k + 1 := by positivity
    rw [mul_one_div, div_lt_one hk_pos]
    exact_mod_cast (Nat.lt_succ_self k)
  linarith

lemma density_duplicate_when_max {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    (hk : 2 ≤ k) (hsum : 1 ≤ ∑ i : Fin k, (1 : ℚ) / (d i - 1)) (i₀ : Fin k)
    (hi₀_eq : d i₀ = k + 1) (hi₀_min : ∀ j, d i₀ ≤ d j) :
    ∃ j : Fin k, j ≠ i₀ ∧ d j = k + 1 := by

  by_contra h
  push Not at h

  have hothers : ∀ j, j ≠ i₀ → d j ≥ k + 2 := by
    intro j hj
    have hne : d j ≠ k + 1 := h j hj
    have hge : d j ≥ d i₀ := hi₀_min j
    rw [hi₀_eq] at hge
    omega

  have hi₀_contrib : (1 : ℚ) / (d i₀ - 1) = 1 / k := by
    rw [hi₀_eq]; simp

  have hother_contrib : ∀ j, j ≠ i₀ → (1 : ℚ) / (d j - 1) ≤ 1 / (k + 1) := by
    intro j hj
    have hge : d j ≥ k + 2 := hothers j hj
    have hpos : (0 : ℚ) < k + 1 := by positivity
    have hcast : (d j : ℚ) - 1 ≥ k + 1 := by
      have : (k + 2 : ℕ) ≤ d j := hge
      have h1 : (k + 2 : ℚ) ≤ (d j : ℚ) := by exact_mod_cast this
      linarith
    exact one_div_le_one_div_of_le hpos hcast

  have htotal_lt : ∑ i : Fin k, (1 : ℚ) / (d i - 1) < 1 := by

    have hsplit := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i₀)
           (f := fun i : Fin k => (1 : ℚ) / (d i - 1))
    rw [hsplit]

    have hcard : (Finset.univ \ {i₀} : Finset (Fin k)).card = k - 1 := by
      simp [Finset.card_sdiff, Finset.singleton_inter_of_mem (Finset.mem_univ i₀),
        Fintype.card_fin]
    calc 1 / (d i₀ - 1) + ∑ j ∈ Finset.univ \ {i₀}, (1 : ℚ) / (d j - 1)
        = 1 / k + ∑ j ∈ Finset.univ \ {i₀}, (1 : ℚ) / (d j - 1) := by rw [hi₀_contrib]
      _ ≤ 1 / k + ∑ _j ∈ Finset.univ \ {i₀}, (1 : ℚ) / (k + 1) := by
          gcongr with j hj
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hj

          have hge := hothers j hj
          have h1 : (k + 2 : ℕ) ≤ d j := hge
          have h2 : (k + 2 : ℚ) ≤ (d j : ℚ) := by exact_mod_cast h1
          have hd_pos : 2 ≤ d j := hd j
          have h3 : (d j : ℚ) - 1 ≥ 1 := by
            have : (2 : ℕ) ≤ d j := hd_pos
            have h4 : (2 : ℚ) ≤ (d j : ℚ) := by exact_mod_cast this
            linarith
          linarith
      _ = 1 / k + (k - 1) / (k + 1) := by
          rw [Finset.sum_const, hcard]
          simp only [nsmul_eq_mul]
          rw [Nat.cast_sub (by omega : 1 ≤ k)]
          ring
      _ < 1 := by
          have hk_pos : (0 : ℚ) < k := by positivity
          have hk1_pos : (0 : ℚ) < k + 1 := by positivity
          have hkk1_pos : (0 : ℚ) < k * (k + 1) := by positivity
          rw [div_add_div _ _ (ne_of_gt hk_pos) (ne_of_gt hk1_pos)]
          rw [div_lt_one hkk1_pos]
          have hk2 : (k : ℚ) ≥ 2 := by exact_mod_cast hk
          ring_nf

          nlinarith
  linarith

lemma density_small_or_dup {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i) (hk : 2 ≤ k)
    (hsum : 1 ≤ ∑ i : Fin k, (1 : ℚ) / (d i - 1)) (i₀ : Fin k) (hi₀ : d i₀ ≤ k + 1)
    (hi₀_min : ∀ j, d i₀ ≤ d j) :
    d i₀ ≤ k ∨ ∃ j : Fin k, j ≠ i₀ ∧ d j = d i₀ := by
  by_cases hle : d i₀ ≤ k
  · left; exact hle
  · right
    push Not at hle
    have heq : d i₀ = k + 1 := by omega
    obtain ⟨j, hj_ne, hj_eq⟩ := density_duplicate_when_max hd hk hsum i₀ heq hi₀_min
    exact ⟨j, hj_ne, by rw [heq]; exact hj_eq⟩

lemma sum_powers_at_least {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    (hsum : 1 ≤ ∑ i : Fin k, (1 : ℚ) / (d i - 1)) (T : ℕ) (hT : 0 < T) :
    T ≤ ∑ p ∈ powersUpTo k d T, p.val d := by

  have hcap : (T : ℚ) ≤
      ∑ i : Fin k, ((d i) ^ (largestExp (d i) T + 1) - 1 : ℚ) / ((d i) - 1) :=
    capacity_lemma hd hsum hT
  have hcap' : (T : ℚ) ≤
      ∑ i : Fin k, ∑ j ∈ Finset.range (largestExp (d i) T + 1), (d i : ℚ) ^ j := by
    calc (T : ℚ) ≤ ∑ i, ((d i) ^ (largestExp (d i) T + 1) - 1 : ℚ) / ((d i) - 1) := hcap
      _ = ∑ i, ∑ j ∈ Finset.range (largestExp (d i) T + 1), (d i : ℚ) ^ j := by
          apply Finset.sum_congr rfl; intro i _
          exact geom_series_eq_sum (d i) (hd i) (largestExp (d i) T)

  have hP_contains : ∀ i : Fin k, ∀ j ∈ Finset.range (largestExp (d i) T + 1),
      ⟨i, j⟩ ∈ powersUpTo k d T := by
    intro i j hj
    simp only [Finset.mem_range] at hj
    have hj_le : j ≤ largestExp (d i) T := Nat.lt_succ_iff.mp hj
    have hpow_le := pow_le_of_le_largestExp (hd i) hT hj_le
    rw [mem_powersUpTo_iff]
    constructor
    · exact hpow_le
    · have hd_ge_2 : d i ≥ 2 := hd i
      calc j ≤ largestExp (d i) T := hj_le
           _ ≤ d i ^ largestExp (d i) T := by
               rcases Nat.eq_zero_or_pos (largestExp (d i) T) with hzero | hpos
               · simp [hzero]
               · exact Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < d i))
           _ ≤ T := pow_largestExp_le (hd i) hT

  have hle_sum : (∑ i : Fin k, ∑ j ∈ Finset.range (largestExp (d i) T + 1), d i ^ j : ℕ) ≤
      ∑ p ∈ powersUpTo k d T, p.val d := by
    let S := Finset.univ.sigma (fun i : Fin k => Finset.range (largestExp (d i) T + 1))
    have hinj : ∀ x ∈ S, (⟨x.1, x.2⟩ : BasePower k) ∈ powersUpTo k d T := by
      intro ⟨i, j⟩ hx
      simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and] at hx
      exact hP_contains i j hx
    have hsum_eq : ∑ i : Fin k, ∑ j ∈ Finset.range (largestExp (d i) T + 1), d i ^ j =
        ∑ x ∈ S, d x.1 ^ x.2 := by rw [Finset.sum_sigma]
    rw [hsum_eq]
    let f : ((_ : Fin k) × ℕ) → BasePower k := fun x => ⟨x.1, x.2⟩
    let S' := S.image f
    have hf_inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y := by
      intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ hxy
      simp only [f, BasePower.mk.injEq] at hxy
      simp [hxy.1, hxy.2]
    have hS'_sub : S' ⊆ powersUpTo k d T := by
      intro p hp
      simp only [S', Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact hinj x hx
    have hsum_S_S' : ∑ x ∈ S, d x.1 ^ x.2 = ∑ p ∈ S', p.val d := by
      rw [Finset.sum_image]
      · simp only [f, BasePower.val]
      · intro x hx y hy hxy; exact hf_inj x hx y hy hxy
    rw [hsum_S_S']
    exact Finset.sum_le_sum_of_subset hS'_sub

  have hnat_eq : (∑ i : Fin k, ∑ j ∈ Finset.range (largestExp (d i) T + 1), d i ^ j : ℕ) =
      (∑ i : Fin k, ∑ j ∈ Finset.range (largestExp (d i) T + 1), (d i : ℚ) ^ j : ℚ) := by
    push_cast; rfl
  have hT_le_nat :
      T ≤ ∑ i : Fin k, ∑ j ∈ Finset.range (largestExp (d i) T + 1), d i ^ j := by
    rw [← hnat_eq] at hcap'; exact_mod_cast hcap'
  exact Nat.le_trans hT_le_nat hle_sum

lemma power_step_condition {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i) (_hk : 2 ≤ k)
    (hsum : 1 ≤ ∑ i : Fin k, (1 : ℚ) / (d i - 1))
    {n : ℕ} (_hn : 0 < n) (v : ℕ) (hv_pos : 0 < v) (hv_le : v ≤ n)
    (_hv_in : ∃ p ∈ powersUpTo k d n, p.val d = v) :
    v ≤ 1 + ∑ p ∈ (powersUpTo k d n).filter (fun q => q.val d < v), p.val d := by

  by_cases hv1 : v = 1
  · subst hv1; simp

  have hv_ge_2 : 2 ≤ v := by omega
  have hvm1_pos : 0 < v - 1 := by omega

  have hkey := sum_powers_at_least hd hsum (v - 1) hvm1_pos

  have hsubset : powersUpTo k d (v - 1) ⊆ (powersUpTo k d n).filter (fun q => q.val d < v) := by
    intro p hp
    rw [mem_powersUpTo_iff] at hp
    rw [Finset.mem_filter, mem_powersUpTo_iff]
    unfold BasePower.val
    constructor
    · constructor
      · have h1 : d p.idx ^ p.exp ≤ v - 1 := hp.1
        have h2 : v - 1 < v := by omega
        have h3 : v ≤ n := hv_le
        omega
      · have h1 : p.exp ≤ v - 1 := hp.2
        have h2 : v - 1 < v := by omega
        have h3 : v ≤ n := hv_le
        omega
    · calc d p.idx ^ p.exp ≤ v - 1 := hp.1
           _ < v := by omega

  have hge : v - 1 ≤ ∑ p ∈ (powersUpTo k d n).filter (fun q => q.val d < v), p.val d := by
    calc v - 1 ≤ ∑ p ∈ powersUpTo k d (v - 1), p.val d := hkey
         _ ≤ ∑ p ∈ (powersUpTo k d n).filter (fun q => q.val d < v), p.val d :=
             Finset.sum_le_sum_of_subset hsubset
  omega
set_option maxHeartbeats 2000000 in

lemma subset_sum_exists {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i) (hk : 2 ≤ k)
    (hsum : 1 ≤ ∑ i : Fin k, (1 : ℚ) / (d i - 1))
    {n : ℕ} (hn : 0 < n) :
    ∃ S : Finset (BasePower k), S ⊆ powersUpTo k d n ∧ ∑ p ∈ S, p.val d = n := by
  classical

  let key : BasePower k → Lex (ℕ × Lex (Fin k × ℕ)) :=
    fun p => toLex (p.val d, toLex (p.idx, p.exp))
  have key_inj : Function.Injective key := by
    intro p q h
    have h' : (p.idx, p.exp) = (q.idx, q.exp) := by
      have h₁ : (p.val d, toLex (p.idx, p.exp)) = (q.val d, toLex (q.idx, q.exp)) := by
        simpa [key] using congrArg (fun x => (ofLex x)) h
      have h₂ : toLex (p.idx, p.exp) = toLex (q.idx, q.exp) := by
        simpa using congrArg Prod.snd h₁
      simpa using congrArg (fun x => (ofLex x)) h₂
    have h_idx : p.idx = q.idx := congrArg Prod.fst h'
    have h_exp : p.exp = q.exp := congrArg Prod.snd h'
    cases p with
    | mk pidx pexp =>
      cases q with
      | mk qidx qexp =>
        cases h_idx
        cases h_exp
        rfl
  letI : Ord (BasePower k) := ⟨fun p q => compare (key p) (key q)⟩
  let compare_f : ∀ a b : BasePower k, compare a b = compare (key a) (key b) := by
    intro a b; rfl
  letI : LinearOrder (BasePower k) := LinearOrder.liftWithOrd' key key_inj compare_f

  let P : Finset (BasePower k) := powersUpTo k d n
  let m : ℕ := P.card
  have hm : P.card = m := rfl
  let e : Fin m ≃o ↥P := Finset.orderIsoOfFin P hm

  let a : ℕ → ℕ :=
    fun i =>
      if h : i < m then ((e ⟨i, h⟩).1).val d else 1

  have hk_pos : 0 < k := by omega
  let i0 : Fin k := ⟨0, hk_pos⟩
  let p1 : BasePower k := ⟨i0, 0⟩
  have hp1_mem : p1 ∈ P := by
    rw [mem_powersUpTo_iff]
    refine ⟨?_, Nat.zero_le _⟩
    simpa [P, p1, BasePower.val, pow_zero] using (Nat.succ_le_of_lt hn)
  have hp1_val : p1.val d = 1 := by simp [p1, BasePower.val]

  have hm_pos : 0 < m := by
    have : P.Nonempty := ⟨p1, hp1_mem⟩
    exact Nat.pos_of_ne_zero (Finset.card_ne_zero.mpr this)

  have ha0 : a 0 = 1 := by
    have hmin : (e ⟨0, hm_pos⟩) ≤ (⟨p1, hp1_mem⟩ : ↥P) := by
      haveI : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
      have h0 : (0 : Fin m) ≤ e.symm ⟨p1, hp1_mem⟩ := Fin.zero_le _
      have h0' : (⟨0, hm_pos⟩ : Fin m) ≤ e.symm ⟨p1, hp1_mem⟩ := by
        simp [h0]
      simpa using e.monotone h0'
    have hkey_le : key ((e ⟨0, hm_pos⟩).1) ≤ key p1 := by

      have : (e ⟨0, hm_pos⟩ : ↥P) ≤ ⟨p1, hp1_mem⟩ := hmin
      have : (e ⟨0, hm_pos⟩).1 ≤ p1 := (Subtype.mk_le_mk).1 this

      change key ((e ⟨0, hm_pos⟩).1) ≤ key p1
      exact this
    have hval_le : ((e ⟨0, hm_pos⟩).1).val d ≤ 1 := by
      have := (Prod.Lex.le_iff).1 hkey_le
      rcases this with hlt | ⟨heq, _⟩
      · exact Nat.le_of_lt hlt
      · exact Nat.le_of_eq heq
    have hval_ge : 1 ≤ ((e ⟨0, hm_pos⟩).1).val d := by
      have hd_pos : 0 < d ((e ⟨0, hm_pos⟩).1).idx := by
        have := hd ((e ⟨0, hm_pos⟩).1).idx; omega
      have : 0 < ((e ⟨0, hm_pos⟩).1).val d := by
        simp [BasePower.val, Nat.pow_pos hd_pos]
      omega
    have hval_eq : ((e ⟨0, hm_pos⟩).1).val d = 1 := Nat.le_antisymm hval_le hval_ge
    simp [a, hm_pos, hval_eq]

  have hstep : ∀ t, a (t + 1) ≤ 1 + partialSum a (t + 1) := by
    intro t
    by_cases ht : t + 1 < m
    · let iFin : Fin m := ⟨t + 1, ht⟩
      let p : BasePower k := (e iFin).1
      let v : ℕ := p.val d
      have hv_pos : 0 < v := by
        have hd_pos : 0 < d p.idx := by have := hd p.idx; omega
        have : 0 < p.val d := by simp [BasePower.val, p, Nat.pow_pos hd_pos]
        simpa [v] using this
      have hv_le : v ≤ n := by
        have hp_mem : p ∈ P := (e iFin).2
        have hp_mem' : p ∈ powersUpTo k d n := by simpa [P] using hp_mem
        exact (mem_powersUpTo_iff p).1 hp_mem' |>.1
      have hv_in : ∃ q ∈ powersUpTo k d n, q.val d = v := by
        have hp_mem : p ∈ powersUpTo k d n := by
          have hp_memP : p ∈ P := (e iFin).2
          simpa [P] using hp_memP
        exact ⟨p, hp_mem, rfl⟩
      have hv_step :
          v ≤ 1 + ∑ q ∈ (powersUpTo k d n).filter (fun q => q.val d < v), q.val d :=
        power_step_condition hd hk hsum hn v hv_pos hv_le hv_in

      let idxSmall : Finset (Fin m) :=
        (Finset.univ : Finset (Fin m)).filter (fun j => ((e j).1).val d < v)

      have hsum_small :
          (∑ q ∈ P.filter (fun q => q.val d < v), q.val d) =
            ∑ j ∈ idxSmall, ((e j).1).val d := by
        classical

        refine Finset.sum_bij (s := P.filter (fun q => q.val d < v)) (t := idxSmall)
          (i := fun q hq => e.symm ⟨q, (Finset.mem_filter.mp hq).1⟩) ?_ ?_ ?_ ?_
        · intro q hq
          have hqP : q ∈ P := (Finset.mem_filter.mp hq).1
          have hqv : q.val d < v := (Finset.mem_filter.mp hq).2
          have heq : (e (e.symm ⟨q, hqP⟩) : ↥P) = ⟨q, hqP⟩ := e.apply_symm_apply _
          have : ((e (e.symm ⟨q, hqP⟩)).1).val d < v := by
            simpa [heq] using hqv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
        · intro q1 hq1 q2 hq2 hEq
          have hEq' : (⟨q1, (Finset.mem_filter.mp hq1).1⟩ : ↥P) =
              (⟨q2, (Finset.mem_filter.mp hq2).1⟩ : ↥P) := by
            have := congrArg e hEq
            simpa using this
          have : q1 = q2 := by
            simpa using congrArg Subtype.val hEq'
          exact this
        · intro j hj
          have hj' : ((e j).1).val d < v := by
            simpa [idxSmall] using (Finset.mem_filter.mp hj).2
          refine ⟨(e j).1, ?_, ?_⟩
          · have : (e j).1 ∈ P := (e j).2
            have : (e j).1 ∈ P.filter (fun q => q.val d < v) := by
              exact Finset.mem_filter.mpr ⟨this, hj'⟩
            exact this
          · ext
            simp
        · intro q hq
          have hqP : q ∈ P := (Finset.mem_filter.mp hq).1
          have heq : (e (e.symm ⟨q, hqP⟩) : ↥P) = ⟨q, hqP⟩ := e.apply_symm_apply _
          simp [heq]

      have hidxSmall_sub : idxSmall ⊆ Finset.Iio iFin := by
        intro j hj
        have hjv : ((e j).1).val d < v := (Finset.mem_filter.mp hj).2

        have hlt_key : key (e j).1 < key p := by
          have : (ofLex (key (e j).1)).1 < (ofLex (key p)).1 := by
            simpa [key, v, p] using hjv

          have : key (e j).1 < key p := by
            exact (Prod.Lex.lt_iff).2 (Or.inl this)
          exact this
        have hlt : (e j).1 < p := by
          change key (e j).1 < key p
          exact hlt_key
        have hlt' : (e j) < e iFin := by

          exact (Subtype.mk_lt_mk).2 hlt
        have : j < iFin := by
          simpa using (e.lt_iff_lt).1 hlt'
        simpa [Finset.mem_Iio] using this

      have hsum_small_le :
          (∑ q ∈ P.filter (fun q => q.val d < v), q.val d) ≤ partialSum a (t + 1) := by

        have h1 :
            (∑ q ∈ P.filter (fun q => q.val d < v), q.val d) ≤
              ∑ j ∈ Finset.Iio iFin, ((e j).1).val d := by
          rw [hsum_small]
          exact Finset.sum_le_sum_of_subset hidxSmall_sub
        have h2 : ∑ j ∈ Finset.Iio iFin, ((e j).1).val d = partialSum a (t + 1) := by
          unfold partialSum

          classical
          refine (Finset.sum_bij (s := Finset.range (t + 1)) (t := Finset.Iio iFin)
            (i := fun j hj => (⟨j, Nat.lt_trans (Finset.mem_range.mp hj) ht⟩ : Fin m))
            ?_ ?_ ?_ ?_).symm
          · intro j hj
            have hj' : j < t + 1 := Finset.mem_range.mp hj
            have : (⟨j, Nat.lt_trans hj' ht⟩ : Fin m) < iFin := by
              simpa [iFin] using hj'
            simpa [Finset.mem_Iio] using this
          · intro j1 hj1 j2 hj2 hEq
            simp only [Fin.ext_iff] at hEq
            exact hEq
          · intro j hj
            have hj' : (j : ℕ) < t + 1 := by
              have : (j : Fin m) < iFin := by simpa [Finset.mem_Iio] using hj
              exact this
            refine ⟨j.1, ?_, ?_⟩
            · exact Finset.mem_range.mpr hj'
            · ext; simp
          · intro j hj
            have hj' : j < t + 1 := Finset.mem_range.mp hj
            have hjm : j < m := Nat.lt_trans hj' ht
            simp [a, hjm]
        exact le_trans h1 (le_of_eq h2)

      have hv_step' :
          v ≤ 1 + partialSum a (t + 1) := by

        have hsum_rewrite :
            (∑ q ∈ (powersUpTo k d n).filter (fun q => q.val d < v), q.val d) =
              ∑ q ∈ P.filter (fun q => q.val d < v), q.val d := by
          rfl

        have : v ≤ 1 + ∑ q ∈ P.filter (fun q => q.val d < v), q.val d := by
          simpa [hsum_rewrite] using hv_step
        exact le_trans this (Nat.add_le_add_left hsum_small_le 1)

      have hat : a (t + 1) = v := by
        have : t + 1 < m := ht
        simp [a, this, v, p, iFin]
      simpa [hat] using hv_step'
    ·
      have : ¬ (t + 1 < m) := ht
      simp [a, this]

  have hn_le_partial : n ≤ partialSum a m := by

    have htot : partialSum a m = ∑ p ∈ P, p.val d := by
      unfold partialSum

      have hsum_range : (∑ i ∈ Finset.range m, a i) = ∑ i : Fin m, a i := by
        exact (Fin.sum_univ_eq_sum_range a m).symm
      rw [hsum_range]

      have ha_fin : (∑ i : Fin m, a i) = ∑ i : Fin m, ((e i).1).val d := by
        apply Finset.sum_congr rfl
        intro i _
        simp [a, i.isLt]
      rw [ha_fin]

      have hsum_equiv :
          (∑ i : Fin m, ((e i).1).val d) = ∑ p : ↥P, (p : BasePower k).val d := by
        simpa using (Equiv.sum_comp (e.toEquiv) (fun p : ↥P => (p : BasePower k).val d))
      rw [hsum_equiv]

      simpa using (Finset.sum_coe_sort (s := P) (f := fun p : BasePower k => p.val d))
    have hn_le : n ≤ ∑ p ∈ P, p.val d := by
      simpa [P] using sum_powers_at_least (k := k) (d := d) hd hsum n hn
    simpa [htot] using hn_le

  obtain ⟨s, hs_bound, hs_sum⟩ :=
    brown_achievable_range a ha0 hstep m n hn_le_partial

  let g : ℕ → BasePower k :=
    fun i => if h : i < m then (e ⟨i, h⟩).1 else (e ⟨0, hm_pos⟩).1
  let S : Finset (BasePower k) := s.image g
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hi' : i < m := hs_bound i hi
    simp only [g, dite_eq_left hi']
    exact (e ⟨i, hi'⟩).property
  ·
    have hg_inj : Set.InjOn g (↑s : Set ℕ) := by
      intro i hi j hj hij
      have hi' : i < m := hs_bound i (by simpa using hi)
      have hj' : j < m := hs_bound j (by simpa using hj)
      have : (e ⟨i, hi'⟩ : ↥P) = e ⟨j, hj'⟩ := by
        apply Subtype.ext
        simpa [g, hi', hj'] using hij
      have : (⟨i, hi'⟩ : Fin m) = ⟨j, hj'⟩ := e.injective this
      simpa using congrArg Fin.val this

    have hsum_image :
        (∑ p ∈ S, p.val d) = ∑ i ∈ s, (g i).val d := by
      simpa [S] using
        (Finset.sum_image (f := fun p : BasePower k => p.val d) (s := s) (g := g) hg_inj)
    rw [hsum_image]

    have : (∑ i ∈ s, (g i).val d) = ∑ i ∈ s, a i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < m := hs_bound i hi
      simp [g, a, hi', P]
    rw [this, hs_sum]
end Brown124
