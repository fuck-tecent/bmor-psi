import Mathlib
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.LocalLemmas

/-!
# Shao (2014) Local 5/8 Theorem: Mod 15 Proposition 3.2, Proposition 1.4, and Part 2

Proves:
- `prop_3_2`: Shao Proposition 3.2 (mod 15 via exact rational LP dual certificates)
- `prop_1_4`: Shao Proposition 1.4 (any odd squarefree modulus m)
- `part2_local_5over8`: Part 2 of the main theorem (any odd modulus m >= 1)
-/

namespace Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Local5over8

open Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.LocalLemmas

/-- LP dual certificate lemma for Proposition 3.2:
    Given decreasing y1, y2, y3 on 1..n1, 1..n2, 1..n3 in [0, 1] with y1 j1 + y2 j2 + y3 j3 <= 3/2
    for all (j1, j2, j3) in J, any nonnegative dual (u1, u2, u3, terms) satisfying
    u_i + sum_{t : t_i <= k} w_t >= k for all 1 <= k <= n_i gives
    F1 + F2 + F3 <= u1 + u2 + u3 + (3/2) * sum w_t. -/
private lemma lp_dual_bound (n1 n2 n3 : ℕ) (y1 y2 y3 : ℕ → ℝ)
    (hy1_le1 : 1 ≤ n1 → y1 1 ≤ 1) (hy2_le1 : 1 ≤ n2 → y2 1 ≤ 1) (hy3_le1 : 1 ≤ n3 → y3 1 ≤ 1)
    (hy1_0 : ∀ j, n1 < j → y1 j = 0) (hy2_0 : ∀ j, n2 < j → y2 j = 0) (hy3_0 : ∀ j, n3 < j → y3 j = 0)
    (hy1_dec : ∀ j, 1 ≤ j → y1 (j + 1) ≤ y1 j)
    (hy2_dec : ∀ j, 1 ≤ j → y2 (j + 1) ≤ y2 j)
    (hy3_dec : ∀ j, 1 ≤ j → y3 (j + 1) ≤ y3 j)
    (hJ : ∀ j1 j2 j3 : ℕ, 1 ≤ j1 → j1 ≤ n1 → 1 ≤ j2 → j2 ≤ n2 → 1 ≤ j3 → j3 ≤ n3 →
      5 * (j1 + j2 + j3) < j1 * j2 + j2 * j3 + j3 * j1 →
      y1 j1 + y2 j2 + y3 j3 ≤ (3 / 2 : ℝ))
    (u1 u2 u3 : ℝ) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3)
    (terms : List (ℕ × ℕ × ℕ × ℝ))
    (hterms_valid : ∀ t ∈ terms,
      1 ≤ t.1 ∧ t.1 ≤ n1 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ n2 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ n3 ∧
      5 * (t.1 + t.2.1 + t.2.2.1) < t.1 * t.2.1 + t.2.1 * t.2.2.1 + t.2.2.1 * t.1 ∧
      0 ≤ t.2.2.2)
    (hc1 : ∀ k ∈ Finset.Icc 1 n1,
      (k : ℝ) ≤ u1 + (terms.map (fun t => if t.1 ≤ k then t.2.2.2 else 0)).sum)
    (hc2 : ∀ k ∈ Finset.Icc 1 n2,
      (k : ℝ) ≤ u2 + (terms.map (fun t => if t.2.1 ≤ k then t.2.2.2 else 0)).sum)
    (hc3 : ∀ k ∈ Finset.Icc 1 n3,
      (k : ℝ) ≤ u3 + (terms.map (fun t => if t.2.2.1 ≤ k then t.2.2.2 else 0)).sum) :
    (∑ j ∈ Finset.Icc 1 n1, y1 j) + (∑ j ∈ Finset.Icc 1 n2, y2 j) +
      (∑ j ∈ Finset.Icc 1 n3, y3 j) ≤
      u1 + u2 + u3 + (3 / 2 : ℝ) * (terms.map (fun t => t.2.2.2)).sum := by
  have habel : ∀ (n : ℕ) (y : ℕ → ℝ), (∀ j, n < j → y j = 0) →
      (∑ j ∈ Finset.Icc 1 n, y j) = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (y k - y (k + 1)) := by
    intro n y hy0
    have htele : ∀ N : ℕ, (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (y k - y (k + 1))) =
        (∑ j ∈ Finset.Icc 1 N, y j) - (N : ℝ) * y (N + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ r ihr =>
        have hs : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn : r + 1 ∉ Finset.Icc 1 r := by simp
        rw [hs, Finset.sum_insert hn, Finset.sum_insert hn, ihr]
        push_cast; ring
    have h := htele n
    rw [hy0 (n + 1) (by omega), mul_zero, sub_zero] at h
    exact h.symm
  have htail : ∀ (n j : ℕ) (y : ℕ → ℝ), (∀ i, n < i → y i = 0) → 1 ≤ j → j ≤ n →
      y j = ∑ k ∈ Finset.Icc 1 n, (if j ≤ k then (y k - y (k + 1)) else 0) := by
    intro n j y hy0 hj1 hjn
    have htele : ∀ N : ℕ, j ≤ N →
        (∑ k ∈ Finset.Icc j N, (y k - y (k + 1))) = y j - y (N + 1) := by
      intro N hN
      induction N with
      | zero => omega
      | succ r ihr =>
        by_cases hjr : j = r + 1
        · subst hjr; simp
        · have hs : Finset.Icc j (r + 1) = insert (r + 1) (Finset.Icc j r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn : r + 1 ∉ Finset.Icc j r := by simp
          rw [hs, Finset.sum_insert hn, ihr (by omega)]; ring
    have hfilt : (∑ k ∈ Finset.Icc 1 n, (if j ≤ k then (y k - y (k + 1)) else 0)) =
        ∑ k ∈ Finset.Icc j n, (y k - y (k + 1)) := by
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, htele n hjn, hy0 (n + 1) (by omega), sub_zero]
  have hbound_one : ∀ (n : ℕ) (y : ℕ → ℝ) (u : ℝ) (proj : ℕ × ℕ × ℕ × ℝ → ℕ)
      (ts : List (ℕ × ℕ × ℕ × ℝ)),
      (1 ≤ n → y 1 ≤ 1) → (∀ j, n < j → y j = 0) → (∀ j, 1 ≤ j → y (j + 1) ≤ y j) →
      0 ≤ u → (∀ t ∈ ts, 1 ≤ proj t ∧ proj t ≤ n) →
      (∀ k ∈ Finset.Icc 1 n,
        (k : ℝ) ≤ u + (ts.map (fun t => if proj t ≤ k then t.2.2.2 else 0)).sum) →
      (∑ j ∈ Finset.Icc 1 n, y j) ≤ u + (ts.map (fun t => t.2.2.2 * y (proj t))).sum := by
    intro n y u proj ts hy_le1 hy0 hy_dec hu hproj hc
    rw [habel n y hy0]
    have hd_nonneg : ∀ k ∈ Finset.Icc 1 n, 0 ≤ y k - y (k + 1) := by
      intro k hk; simp only [Finset.mem_Icc] at hk; linarith [hy_dec k hk.1]
    calc ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (y k - y (k + 1))
        ≤ ∑ k ∈ Finset.Icc 1 n,
            (u + (ts.map (fun t => if proj t ≤ k then t.2.2.2 else 0)).sum) *
            (y k - y (k + 1)) :=
          Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_right (hc k hk) (hd_nonneg k hk))
      _ = u * (∑ k ∈ Finset.Icc 1 n, (y k - y (k + 1))) +
          ∑ k ∈ Finset.Icc 1 n,
            (ts.map (fun t => if proj t ≤ k then t.2.2.2 else 0)).sum * (y k - y (k + 1)) := by
          simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ u + (ts.map (fun t => t.2.2.2 * y (proj t))).sum := by
          have hfirst : u * (∑ k ∈ Finset.Icc 1 n, (y k - y (k + 1))) ≤ u := by
            by_cases hn0 : n = 0
            · subst hn0; simp [hu]
            · have h1n : 1 ≤ n := by omega
              have hsum1 : ∑ k ∈ Finset.Icc 1 n, (y k - y (k + 1)) = y 1 := by
                have h := htail n 1 y hy0 le_rfl h1n
                have hif : ∀ k ∈ Finset.Icc 1 n, (if 1 ≤ k then y k - y (k + 1) else 0) = y k - y (k + 1) := by
                  intro k hk; rw [if_pos (Finset.mem_Icc.1 hk).1]
                rw [Finset.sum_congr rfl hif] at h
                exact h.symm
              rw [hsum1]
              nlinarith [hy_le1 h1n]
          have hsecond : ∀ (ls : List (ℕ × ℕ × ℕ × ℝ)),
              (∀ t ∈ ls, 1 ≤ proj t ∧ proj t ≤ n) →
              (∑ k ∈ Finset.Icc 1 n,
                (ls.map (fun t => if proj t ≤ k then t.2.2.2 else 0)).sum * (y k - y (k + 1))) =
              (ls.map (fun t => t.2.2.2 * y (proj t))).sum := by
            intro ls
            induction ls with
            | nil => intro _; simp
            | cons t rest ih =>
              intro hls
              simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
              rw [ih (fun s hs => hls s (List.mem_cons_of_mem t hs))]
              congr 1
              have ht := hls t (List.mem_cons_self ..)
              rw [htail n (proj t) y hy0 ht.1 ht.2, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              split_ifs <;> ring
          linarith [hsecond ts hproj]
  have hB1 := hbound_one n1 y1 u1 (fun t => t.1) terms hy1_le1 hy1_0 hy1_dec hu1
    (fun t ht => ⟨(hterms_valid t ht).1, (hterms_valid t ht).2.1⟩) hc1
  have hB2 := hbound_one n2 y2 u2 (fun t => t.2.1) terms hy2_le1 hy2_0 hy2_dec hu2
    (fun t ht => ⟨(hterms_valid t ht).2.2.1, (hterms_valid t ht).2.2.2.1⟩) hc2
  have hB3 := hbound_one n3 y3 u3 (fun t => t.2.2.1) terms hy3_le1 hy3_0 hy3_dec hu3
    (fun t ht => ⟨(hterms_valid t ht).2.2.2.2.1, (hterms_valid t ht).2.2.2.2.2.1⟩) hc3
  have hterms_sum : ∀ (ls : List (ℕ × ℕ × ℕ × ℝ)),
      (∀ t ∈ ls,
        1 ≤ t.1 ∧ t.1 ≤ n1 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ n2 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ n3 ∧
        5 * (t.1 + t.2.1 + t.2.2.1) < t.1 * t.2.1 + t.2.1 * t.2.2.1 + t.2.2.1 * t.1 ∧
        0 ≤ t.2.2.2) →
      (ls.map (fun t => t.2.2.2 * y1 t.1)).sum +
      (ls.map (fun t => t.2.2.2 * y2 t.2.1)).sum +
      (ls.map (fun t => t.2.2.2 * y3 t.2.2.1)).sum ≤
      (3 / 2 : ℝ) * (ls.map (fun t => t.2.2.2)).sum := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons t rest ih =>
      intro hls
      simp only [List.map_cons, List.sum_cons]
      have ht := hls t (List.mem_cons_self ..)
      have h32 := hJ t.1 t.2.1 t.2.2.1 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
        ht.2.2.2.2.1 ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.1
      have hw := ht.2.2.2.2.2.2.2
      have hih := ih (fun s hs => hls s (List.mem_cons_of_mem t hs))
      nlinarith
  linarith [hterms_sum terms hterms_valid]

set_option maxHeartbeats 800000 in
/-- Core LP/casework step of Shao Proposition 3.2 on sorted positive sequences of lengths
    n1 <= n2 <= n3 <= 8. -/
private lemma prop_3_2_sorted (n1 n2 n3 : ℕ) (hn12 : n1 ≤ n2) (hn23 : n2 ≤ n3) (hn3 : n3 ≤ 8)
    (y1 y2 y3 : ℕ → ℝ)
    (hy1_pos : ∀ j, 1 ≤ j → j ≤ n1 → 0 < y1 j)
    (hy2_pos : ∀ j, 1 ≤ j → j ≤ n2 → 0 < y2 j)
    (hy3_pos : ∀ j, 1 ≤ j → j ≤ n3 → 0 < y3 j)
    (hy1_le1 : ∀ j, 1 ≤ j → j ≤ n1 → y1 j ≤ 1)
    (hy2_le1 : ∀ j, 1 ≤ j → j ≤ n2 → y2 j ≤ 1)
    (hy3_le1 : ∀ j, 1 ≤ j → j ≤ n3 → y3 j ≤ 1)
    (hy1_0 : ∀ j, n1 < j → y1 j = 0)
    (hy2_0 : ∀ j, n2 < j → y2 j = 0)
    (hy3_0 : ∀ j, n3 < j → y3 j = 0)
    (hy1_dec : ∀ j, 1 ≤ j → y1 (j + 1) ≤ y1 j)
    (hy2_dec : ∀ j, 1 ≤ j → y2 (j + 1) ≤ y2 j)
    (hy3_dec : ∀ j, 1 ≤ j → y3 (j + 1) ≤ y3 j)
    (hF : let F1 := ∑ j ∈ Finset.Icc 1 n1, y1 j
          let F2 := ∑ j ∈ Finset.Icc 1 n2, y2 j
          let F3 := ∑ j ∈ Finset.Icc 1 n3, y3 j
          5 * (F1 + F2 + F3) < F1 * F2 + F2 * F3 + F3 * F1) :
    ∃ j1 j2 j3 : ℕ, 1 ≤ j1 ∧ j1 ≤ n1 ∧ 1 ≤ j2 ∧ j2 ≤ n2 ∧ 1 ≤ j3 ∧ j3 ≤ n3 ∧
      5 * (j1 + j2 + j3) < j1 * j2 + j2 * j3 + j3 * j1 ∧
      (3 / 2 : ℝ) < y1 j1 + y2 j2 + y3 j3 := by
  by_contra hno
  push Not at hno
  set F1 := ∑ j ∈ Finset.Icc 1 n1, y1 j with hF1_def
  set F2 := ∑ j ∈ Finset.Icc 1 n2, y2 j with hF2_def
  set F3 := ∑ j ∈ Finset.Icc 1 n3, y3 j with hF3_def
  have hF1_le : F1 ≤ (n1 : ℝ) := by
    calc F1 ≤ ∑ _j ∈ Finset.Icc 1 n1, (1 : ℝ) :=
          Finset.sum_le_sum (fun j hj => hy1_le1 j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2)
      _ = (n1 : ℝ) := by simp
  have hF2_le : F2 ≤ (n2 : ℝ) := by
    calc F2 ≤ ∑ _j ∈ Finset.Icc 1 n2, (1 : ℝ) :=
          Finset.sum_le_sum (fun j hj => hy2_le1 j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2)
      _ = (n2 : ℝ) := by simp
  have hF3_le : F3 ≤ (n3 : ℝ) := by
    calc F3 ≤ ∑ _j ∈ Finset.Icc 1 n3, (1 : ℝ) :=
          Finset.sum_le_sum (fun j hj => hy3_le1 j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2)
      _ = (n3 : ℝ) := by simp
  have hF1_nn : 0 ≤ F1 := Finset.sum_nonneg (fun j hj =>
    le_of_lt (hy1_pos j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2))
  have hF2_nn : 0 ≤ F2 := Finset.sum_nonneg (fun j hj =>
    le_of_lt (hy2_pos j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2))
  have hF3_nn : 0 ≤ F3 := Finset.sum_nonneg (fun j hj =>
    le_of_lt (hy3_pos j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2))
  have hS15_contra : F1 + F2 + F3 ≤ 15 → False := by
    intro hS
    have hsq : 3 * (F1 * F2 + F2 * F3 + F3 * F1) ≤ (F1 + F2 + F3) ^ 2 := by
      nlinarith [sq_nonneg (F1 - F2), sq_nonneg (F2 - F3), sq_nonneg (F3 - F1)]
    nlinarith
  have hn_cond : 5 * (n1 + n2 + n3) < n1 * n2 + n2 * n3 + n3 * n1 := by
    have hmono : (5 : ℝ) * ((n1 : ℝ) + n2 + n3) <
        (n1 : ℝ) * n2 + n2 * n3 + n3 * n1 := by
      have h1 : (5 : ℝ) ≤ F1 + F2 := by
        by_contra h; push Not at h
        have : F1 * F2 ≤ (1 / 4 : ℝ) * (F1 + F2) ^ 2 := by nlinarith [sq_nonneg (F1 - F2)]
        nlinarith
      have h2 : (5 : ℝ) ≤ F2 + F3 := by
        by_contra h; push Not at h
        have : F2 * F3 ≤ (1 / 4 : ℝ) * (F2 + F3) ^ 2 := by nlinarith [sq_nonneg (F2 - F3)]
        nlinarith
      have h3 : (5 : ℝ) ≤ F3 + F1 := by
        by_contra h; push Not at h
        have : F3 * F1 ≤ (1 / 4 : ℝ) * (F3 + F1) ^ 2 := by nlinarith [sq_nonneg (F3 - F1)]
        nlinarith
      nlinarith
    exact_mod_cast hmono
  have hcert : ∀ (u1 u2 u3 : ℝ) (terms : List (ℕ × ℕ × ℕ × ℝ)),
      0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 →
      (∀ t ∈ terms, 1 ≤ t.1 ∧ t.1 ≤ n1 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ n2 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ n3 ∧
        5 * (t.1 + t.2.1 + t.2.2.1) < t.1 * t.2.1 + t.2.1 * t.2.2.1 + t.2.2.1 * t.1 ∧
        0 ≤ t.2.2.2) →
      (∀ k ∈ Finset.Icc 1 n1,
        (k : ℝ) ≤ u1 + (terms.map (fun t => if t.1 ≤ k then t.2.2.2 else 0)).sum) →
      (∀ k ∈ Finset.Icc 1 n2,
        (k : ℝ) ≤ u2 + (terms.map (fun t => if t.2.1 ≤ k then t.2.2.2 else 0)).sum) →
      (∀ k ∈ Finset.Icc 1 n3,
        (k : ℝ) ≤ u3 + (terms.map (fun t => if t.2.2.1 ≤ k then t.2.2.2 else 0)).sum) →
      F1 + F2 + F3 ≤ u1 + u2 + u3 + (3 / 2 : ℝ) * (terms.map (fun t => t.2.2.2)).sum := by
    intro u1 u2 u3 terms hu1 hu2 hu3 hv hc1 hc2 hc3
    exact lp_dual_bound n1 n2 n3 y1 y2 y3
      (fun h => hy1_le1 1 le_rfl h) (fun h => hy2_le1 1 le_rfl h) (fun h => hy3_le1 1 le_rfl h)
      hy1_0 hy2_0 hy3_0 hy1_dec hy2_dec hy3_dec hno u1 u2 u3 hu1 hu2 hu3 terms hv hc1 hc2 hc3
  have hT_bound : ∀ (c S : ℝ), 3 * c ≤ 15 → F1 ≤ c → F1 + F2 + F3 ≤ S →
      c * (S - c) + ((S - c) / 2) ^ 2 ≤ 5 * S → False := by
    intro c S hc4 hFc hFS hCS
    have hF23 : F2 * F3 ≤ ((F2 + F3) / 2) ^ 2 := by nlinarith [sq_nonneg (F2 - F3)]
    by_cases hT15 : F1 + F2 + F3 ≤ 15
    · exact hS15_contra hT15
    · push Not at hT15
      set T := F1 + F2 + F3
      have h1 : F1 * (T - F1) + ((T - F1) / 2) ^ 2 - 5 * T ≤
          c * (T - c) + ((T - c) / 2) ^ 2 - 5 * T := by nlinarith
      have h2 : c * (T - c) + ((T - c) / 2) ^ 2 - 5 * T ≤
          c * (S - c) + ((S - c) / 2) ^ 2 - 5 * S := by nlinarith
      linarith
  have hn1 : n1 ≤ 8 := by omega
  have hn2 : n2 ≤ 8 := by omega
  interval_cases n1 <;> interval_cases n2 <;> interval_cases n3 <;> try omega
  · -- (2, 7, 8)
    have hS := hcert 1 6 7 [(2, 7, 8, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl; norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS
    exact hT_bound 2 16 (by norm_num) (by simpa using hF1_le) (by linarith) (by norm_num)
  · -- (2, 8, 8)
    have hS := hcert 1 6 6 [(2, 7, 8, 1), (2, 8, 7, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS
    exact hT_bound 2 16 (by norm_num) (by simpa using hF1_le) (by linarith) (by norm_num)
  · -- (3, 6, 7)
    have hS := hcert 2 5 6 [(3, 6, 7, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl; norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (3, 6, 8)
    have hS := hcert 2 5 7 [(3, 6, 7, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl; norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS
    exact hT_bound 3 (31 / 2) (by norm_num) (by simpa using hF1_le) (by linarith) (by norm_num)
  · -- (3, 7, 7)
    have hS := hcert 2 5 5 [(3, 6, 7, 1), (3, 7, 6, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (3, 7, 8)
    have hS := hcert 1 5 6 [(2, 7, 8, 1), (3, 6, 7, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (3, 8, 8)
    have hS := hcert 1 5 5 [(2, 7, 8, 1), (3, 6, 7, 1), (3, 7, 6, 1)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS
    exact hT_bound 3 (31 / 2) (by norm_num) (by simpa using hF1_le) (by linarith) (by norm_num)
  · -- (4, 5, 7)
    have hS := hcert 3 4 6 [(4, 5, 7, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl; norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (4, 5, 8)
    have hS := hcert 3 4 7 [(4, 5, 7, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl; norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS
    by_cases h12 : 8 ≤ F1 + F2
    · have h457 : y1 4 + y2 5 + y3 7 ≤ 3 / 2 := hno 4 5 7 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hI4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
      have hI5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
      have hI8 : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
      have hF1_exp : F1 = y1 1 + y1 2 + y1 3 + y1 4 := by
        rw [hF1_def, hI4]; simp [add_assoc]
      have hF2_exp : F2 = y2 1 + y2 2 + y2 3 + y2 4 + y2 5 := by
        rw [hF2_def, hI5]; simp [add_assoc]
      have hF3_exp : F3 = y3 1 + y3 2 + y3 3 + y3 4 + y3 5 + y3 6 + y3 7 + y3 8 := by
        rw [hF3_def, hI8]; simp [add_assoc]
      have hy38 : y3 8 ≤ y3 7 := hy3_dec 7 (by omega)
      have hS15 : F1 + F2 + F3 ≤ 15 := by
        linarith [hy1_le1 1 (by omega) (by omega), hy1_le1 2 (by omega) (by omega),
          hy1_le1 3 (by omega) (by omega), hy2_le1 1 (by omega) (by omega),
          hy2_le1 2 (by omega) (by omega), hy2_le1 3 (by omega) (by omega),
          hy2_le1 4 (by omega) (by omega), hy3_le1 1 (by omega) (by omega),
          hy3_le1 2 (by omega) (by omega), hy3_le1 3 (by omega) (by omega),
          hy3_le1 4 (by omega) (by omega), hy3_le1 5 (by omega) (by omega),
          hy3_le1 6 (by omega) (by omega)]
      exact hS15_contra hS15
    · push Not at h12
      have h12_prod : F1 * F2 ≤ ((F1 + F2) / 2) ^ 2 := by nlinarith [sq_nonneg (F1 - F2)]
      set U12 := F1 + F2
      have hT_le : F1 * F2 + F2 * F3 + F3 * F1 - 5 * (F1 + F2 + F3) ≤
          (U12 / 2) ^ 2 + U12 * F3 - 5 * (U12 + F3) := by linarith
      by_cases hS15 : U12 + F3 ≤ 15
      · exact hS15_contra hS15
      · nlinarith
  · -- (4, 6, 6)
    have hS := hcert 3 5 5 [(4, 6, 6, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl; norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (4, 6, 7)
    have hS := hcert (5/2) (9/2) (11/2) [(3, 6, 7, 1/2), (4, 5, 7, 1/2), (4, 6, 6, 1/2)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (4, 6, 8)
    have hS := hcert 2 4 6 [(3, 6, 7, 1), (4, 5, 7, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (4, 7, 7)
    have hS := hcert 2 (9/2) (9/2)
      [(3, 6, 7, 1/2), (3, 7, 6, 1/2), (4, 5, 7, 1/2), (4, 6, 6, 1/2), (4, 7, 5, 1/2)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (4, 7, 8)
    have hS := hcert (3/2) 4 5
      [(2, 7, 8, 1/2), (3, 6, 7, 1/2), (3, 7, 6, 1/2), (4, 5, 7, 1), (4, 6, 6, 1/2)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (4, 8, 8)
    have hS := hcert 1 (9/2) (9/2)
      [(2, 7, 8, 1), (3, 6, 7, 1/2), (3, 7, 6, 1/2), (4, 5, 7, 1/2), (4, 6, 6, 1/2), (4, 7, 5, 1/2)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS
    by_cases hF1_3 : 3 ≤ F1
    · have h457 : y1 4 + y2 5 + y3 7 ≤ 3 / 2 := hno 4 5 7 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have h475 : y1 4 + y2 7 + y3 5 ≤ 3 / 2 := hno 4 7 5 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have h368 : y1 3 + y2 6 + y3 8 ≤ 3 / 2 := hno 3 6 8 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have h386 : y1 3 + y2 8 + y3 6 ≤ 3 / 2 := hno 3 8 6 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hI4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
      have hI8 : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
      have hF1_exp : F1 = y1 1 + y1 2 + y1 3 + y1 4 := by
        rw [hF1_def, hI4]; simp [add_assoc]
      have hF2_exp : F2 = y2 1 + y2 2 + y2 3 + y2 4 + y2 5 + y2 6 + y2 7 + y2 8 := by
        rw [hF2_def, hI8]; simp [add_assoc]
      have hF3_exp : F3 = y3 1 + y3 2 + y3 3 + y3 4 + y3 5 + y3 6 + y3 7 + y3 8 := by
        rw [hF3_def, hI8]; simp [add_assoc]
      have hS15 : F1 + F2 + F3 ≤ 15 := by
        linarith [hy1_le1 1 (by omega) (by omega), hy1_le1 2 (by omega) (by omega),
          hy2_le1 1 (by omega) (by omega), hy2_le1 2 (by omega) (by omega),
          hy2_le1 3 (by omega) (by omega), hy2_le1 4 (by omega) (by omega),
          hy3_le1 1 (by omega) (by omega), hy3_le1 2 (by omega) (by omega),
          hy3_le1 3 (by omega) (by omega), hy3_le1 4 (by omega) (by omega)]
      exact hS15_contra hS15
    · exact hT_bound 3 (31 / 2) (by norm_num) (by linarith) (by linarith) (by norm_num)
  · -- (5, 5, 6)
    have hS := hcert 4 4 5 [(5, 5, 6, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl; norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (5, 5, 7)
    have hS := hcert (7/2) (7/2) (11/2) [(4, 5, 7, 1/2), (5, 4, 7, 1/2), (5, 5, 6, 1/2)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (5, 5, 8)
    have hS := hcert 3 3 6 [(4, 5, 7, 1), (5, 4, 7, 1)] (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (5, 6, 6)
    have hS := hcert (7/2) (9/2) (9/2) [(4, 6, 6, 1/2), (5, 5, 6, 1/2), (5, 6, 5, 1/2)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (5, 6, 7)
    have hS := hcert (11/4) (15/4) (19/4)
      [(3, 6, 7, 1/4), (4, 5, 7, 1/2), (4, 6, 6, 1/2), (5, 4, 7, 1/4), (5, 5, 6, 1/2), (5, 6, 5, 1/4)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (5, 6, 8)
    have hS := hcert (5/2) 3 5
      [(3, 6, 7, 1/2), (4, 5, 7, 1/2), (4, 6, 6, 1/2), (5, 4, 7, 1), (5, 5, 6, 1/2)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (5, 7, 7)
    have hS := hcert 2 4 4 [(3, 7, 6, 1), (4, 5, 7, 1), (5, 6, 5, 1)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (5, 7, 8)
    have hS := hcert (8/5) (18/5) (23/5)
      [(2, 7, 8, 2/5), (3, 6, 7, 2/5), (3, 7, 6, 3/5), (4, 5, 7, 4/5),
       (4, 6, 6, 1/5), (5, 4, 7, 2/5), (5, 5, 6, 1/5), (5, 6, 5, 2/5)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (5, 8, 8)
    have hS := hcert 1 4 4 [(2, 7, 8, 1), (3, 7, 6, 1), (4, 5, 7, 1), (5, 6, 5, 1)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (6, 6, 6)
    have hS := hcert (15/4) (15/4) (15/4)
      [(4, 6, 6, 1/4), (5, 5, 6, 1/2), (5, 6, 5, 1/2), (6, 4, 6, 1/4), (6, 5, 5, 1/2), (6, 6, 4, 1/4)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (6, 6, 7)
    have hS := hcert 3 3 4 [(4, 6, 6, 1), (5, 4, 7, 1), (6, 5, 5, 1)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (6, 6, 8)
    have hS := hcert (13/5) (13/5) (23/5)
      [(3, 6, 7, 2/5), (4, 5, 7, 2/5), (4, 6, 6, 3/5), (5, 4, 7, 4/5),
       (5, 5, 6, 1/5), (6, 3, 7, 2/5), (6, 4, 6, 1/5), (6, 5, 5, 2/5)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (6, 7, 7)
    have hS := hcert (12/5) (17/5) (17/5)
      [(3, 6, 7, 1/5), (3, 7, 6, 2/5), (4, 5, 7, 1/5), (4, 6, 6, 3/5), (4, 7, 5, 1/5),
       (5, 4, 7, 3/5), (5, 7, 4, 2/5), (6, 5, 5, 4/5), (6, 6, 4, 1/5)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (6, 7, 8)
    have hS := hcert (13/7) (20/7) (27/7)
      [(2, 7, 8, 1/7), (3, 6, 7, 3/7), (3, 7, 6, 4/7), (4, 5, 7, 2/7), (4, 6, 6, 3/7),
       (4, 7, 5, 2/7), (5, 4, 7, 1), (6, 3, 7, 1/7), (6, 5, 5, 5/7), (6, 6, 4, 1/7)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (6, 8, 8)
    have hS := hcert (3/2) 3 3
      [(2, 7, 8, 1/2), (3, 7, 6, 1), (4, 5, 7, 1/2), (4, 7, 5, 1/2),
       (5, 4, 7, 1), (6, 5, 5, 1/2), (6, 6, 4, 1)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (7, 7, 7)
    have hS := hcert (19/7) (19/7) (19/7)
      [(3, 6, 7, 1/7), (3, 7, 6, 1/7), (4, 6, 6, 3/7), (4, 7, 5, 4/7), (5, 4, 7, 4/7),
       (5, 6, 5, 3/7), (6, 3, 7, 2/7), (6, 4, 6, 3/7), (6, 7, 3, 2/7), (7, 5, 4, 1)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (7, 7, 8)
    have hS := hcert (9/4) 2 3
      [(3, 6, 7, 1/2), (3, 7, 6, 1/4), (4, 6, 6, 1/4), (4, 7, 5, 3/4), (5, 4, 7, 3/4),
       (5, 6, 5, 1/4), (6, 3, 7, 3/4), (6, 4, 6, 1/4), (7, 3, 6, 1/4), (7, 5, 4, 1)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (7, 8, 8)
    have hS := hcert (13/8) (21/8) (21/8)
      [(2, 7, 8, 3/8), (3, 6, 7, 1/2), (3, 7, 6, 1/2), (4, 6, 6, 1/4), (4, 7, 5, 3/4),
       (5, 4, 7, 3/4), (5, 6, 5, 1/4), (6, 3, 7, 3/8), (6, 4, 6, 1/4), (6, 7, 3, 3/8), (7, 5, 4, 1)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)
  · -- (8, 8, 8)
    have hS := hcert 2 2 2
      [(3, 7, 6, 1), (4, 7, 5, 1), (5, 4, 7, 1), (6, 3, 7, 1), (7, 5, 4, 1), (7, 6, 3, 1)]
      (by norm_num) (by norm_num) (by norm_num)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
      (by intro k hk; fin_cases hk <;> norm_num)
    norm_num at hS; exact hS15_contra (by linarith)

/-- Shao Proposition 3.2 (ordered support sizes n1 <= n2 <= n3). -/
private lemma prop_3_2_aux (f1 f2 f3 : ZMod 15 → ℝ)
    (hf1_0 : ∀ x ∈ unitsFinset 15, 0 ≤ f1 x) (hf1_1 : ∀ x ∈ unitsFinset 15, f1 x ≤ 1)
    (hf2_0 : ∀ x ∈ unitsFinset 15, 0 ≤ f2 x) (hf2_1 : ∀ x ∈ unitsFinset 15, f2 x ≤ 1)
    (hf3_0 : ∀ x ∈ unitsFinset 15, 0 ≤ f3 x) (hf3_1 : ∀ x ∈ unitsFinset 15, f3 x ≤ 1)
    (hord : ((unitsFinset 15).filter (fun x => 0 < f1 x)).card ≤
            ((unitsFinset 15).filter (fun x => 0 < f2 x)).card ∧
            ((unitsFinset 15).filter (fun x => 0 < f2 x)).card ≤
            ((unitsFinset 15).filter (fun x => 0 < f3 x)).card)
    (hF : let F1 := ∑ x ∈ unitsFinset 15, f1 x
          let F2 := ∑ x ∈ unitsFinset 15, f2 x
          let F3 := ∑ x ∈ unitsFinset 15, f3 x
          5 * (F1 + F2 + F3) < F1 * F2 + F2 * F3 + F3 * F1) :
    ∀ r : ZMod 15, ∃ a ∈ unitsFinset 15, ∃ b ∈ unitsFinset 15, ∃ c ∈ unitsFinset 15,
      a + b + c = r ∧ 0 < f1 a ∧ 0 < f2 b ∧ 0 < f3 c ∧
      (3 / 2 : ℝ) < f1 a + f2 b + f3 c := by
  classical
  have hmain : ∀ (A1 A2 A3 : Finset (ZMod 15)),
      A1 = (unitsFinset 15).filter (fun x => 0 < f1 x) →
      A2 = (unitsFinset 15).filter (fun x => 0 < f2 x) →
      A3 = (unitsFinset 15).filter (fun x => 0 < f3 x) →
      A1.card ≤ A2.card → A2.card ≤ A3.card →
      ∀ r : ZMod 15, ∃ a ∈ unitsFinset 15, ∃ b ∈ unitsFinset 15, ∃ c ∈ unitsFinset 15,
        a + b + c = r ∧ 0 < f1 a ∧ 0 < f2 b ∧ 0 < f3 c ∧
        (3 / 2 : ℝ) < f1 a + f2 b + f3 c := by
    intro A1 A2 A3 hA1 hA2 hA3 h12 h23
    have hcard15 : (unitsFinset 15).card = 8 := by rw [card_unitsFinset 15]; decide
    have hA1_sub : A1 ⊆ unitsFinset 15 := hA1 ▸ Finset.filter_subset _ _
    have hA2_sub : A2 ⊆ unitsFinset 15 := hA2 ▸ Finset.filter_subset _ _
    have hA3_sub : A3 ⊆ unitsFinset 15 := hA3 ▸ Finset.filter_subset _ _
    have hA1_pos : ∀ x ∈ A1, 0 < f1 x := fun x hx => by rw [hA1] at hx; exact (Finset.mem_filter.1 hx).2
    have hA2_pos : ∀ x ∈ A2, 0 < f2 x := fun x hx => by rw [hA2] at hx; exact (Finset.mem_filter.1 hx).2
    have hA3_pos : ∀ x ∈ A3, 0 < f3 x := fun x hx => by rw [hA3] at hx; exact (Finset.mem_filter.1 hx).2
    have hn3 : A3.card ≤ 8 := by
      calc A3.card ≤ (unitsFinset 15).card := Finset.card_le_card hA3_sub
        _ = 8 := hcard15
    rcases exists_antitone_equiv A1 f1 with ⟨e1, hanti1⟩
    rcases exists_antitone_equiv A2 f2 with ⟨e2, hanti2⟩
    rcases exists_antitone_equiv A3 f3 with ⟨e3, hanti3⟩
    let y1 : ℕ → ℝ := fun j => if h : 1 ≤ j ∧ j ≤ A1.card then f1 (e1 ⟨j - 1, by omega⟩).1 else 0
    let y2 : ℕ → ℝ := fun j => if h : 1 ≤ j ∧ j ≤ A2.card then f2 (e2 ⟨j - 1, by omega⟩).1 else 0
    let y3 : ℕ → ℝ := fun j => if h : 1 ≤ j ∧ j ≤ A3.card then f3 (e3 ⟨j - 1, by omega⟩).1 else 0
    have hsum_y : ∀ (f : ZMod 15 → ℝ) (hf0 : ∀ x ∈ unitsFinset 15, 0 ≤ f x)
        (A : Finset (ZMod 15)) (hA : A = (unitsFinset 15).filter (fun x => 0 < f x))
        (e : Fin A.card ≃ A),
        (∑ j ∈ Finset.Icc 1 A.card,
          if h : 1 ≤ j ∧ j ≤ A.card then f (e ⟨j - 1, by omega⟩).1 else 0) =
        ∑ x ∈ unitsFinset 15, f x := by
      intro f hf0 A hA e
      have h1 : (∑ j ∈ Finset.Icc 1 A.card,
          if h : 1 ≤ j ∧ j ≤ A.card then f (e ⟨j - 1, by omega⟩).1 else 0) =
          ∑ i : Fin A.card, f (e i).1 := by
        refine Finset.sum_bij (fun j hj => ⟨j - 1, by simp only [Finset.mem_Icc] at hj; omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro j1 hj1 j2 hj2 h
          simp only [Finset.mem_Icc] at hj1 hj2
          have hval : j1 - 1 = j2 - 1 := congrArg Fin.val h
          omega
        · intro i _
          exact ⟨i.1 + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by ext; simp⟩
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          rw [dif_pos hj]
      have h2 : ∑ i : Fin A.card, f (e i).1 = ∑ x : A, f x.1 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [h1, h2, Finset.sum_coe_sort, hA]
      refine Finset.sum_filter_of_ne (fun x hx hne => ?_)
      exact lt_of_le_of_ne (hf0 x hx) (Ne.symm hne)
    have hF' : let F1 := ∑ j ∈ Finset.Icc 1 A1.card, y1 j
               let F2 := ∑ j ∈ Finset.Icc 1 A2.card, y2 j
               let F3 := ∑ j ∈ Finset.Icc 1 A3.card, y3 j
               5 * (F1 + F2 + F3) < F1 * F2 + F2 * F3 + F3 * F1 := by
      dsimp only [y1, y2, y3]
      rw [hsum_y f1 hf1_0 A1 hA1 e1, hsum_y f2 hf2_0 A2 hA2 e2, hsum_y f3 hf3_0 A3 hA3 e3]
      exact hF
    have hy_dec_gen : ∀ (f : ZMod 15 → ℝ) (A : Finset (ZMod 15))
        (hA_pos : ∀ x ∈ A, 0 < f x)
        (e : Fin A.card ≃ A) (hanti : Antitone (fun i : Fin A.card => f (e i).1)),
        ∀ j, 1 ≤ j →
          (if h : 1 ≤ j + 1 ∧ j + 1 ≤ A.card then f (e ⟨j + 1 - 1, by omega⟩).1 else 0) ≤
          (if h : 1 ≤ j ∧ j ≤ A.card then f (e ⟨j - 1, by omega⟩).1 else 0) := by
      intro f A hA_pos e hanti j hj
      split_ifs with h1 h2 h2
      · exact hanti (show j - 1 ≤ j + 1 - 1 by omega)
      · omega
      · exact le_of_lt (hA_pos _ (e ⟨j - 1, by omega⟩).2)
      · exact le_rfl
    rcases prop_3_2_sorted A1.card A2.card A3.card h12 h23 hn3 y1 y2 y3
      (fun j hj1 hj2 => by dsimp only [y1]; rw [dif_pos ⟨hj1, hj2⟩]; exact hA1_pos _ (e1 _).2)
      (fun j hj1 hj2 => by dsimp only [y2]; rw [dif_pos ⟨hj1, hj2⟩]; exact hA2_pos _ (e2 _).2)
      (fun j hj1 hj2 => by dsimp only [y3]; rw [dif_pos ⟨hj1, hj2⟩]; exact hA3_pos _ (e3 _).2)
      (fun j hj1 hj2 => by dsimp only [y1]; rw [dif_pos ⟨hj1, hj2⟩]; exact hf1_1 _ (hA1_sub (e1 _).2))
      (fun j hj1 hj2 => by dsimp only [y2]; rw [dif_pos ⟨hj1, hj2⟩]; exact hf2_1 _ (hA2_sub (e2 _).2))
      (fun j hj1 hj2 => by dsimp only [y3]; rw [dif_pos ⟨hj1, hj2⟩]; exact hf3_1 _ (hA3_sub (e3 _).2))
      (fun j hj => by dsimp only [y1]; rw [dif_neg (by omega)])
      (fun j hj => by dsimp only [y2]; rw [dif_neg (by omega)])
      (fun j hj => by dsimp only [y3]; rw [dif_neg (by omega)])
      (hy_dec_gen f1 A1 hA1_pos e1 hanti1)
      (hy_dec_gen f2 A2 hA2_pos e2 hanti2)
      (hy_dec_gen f3 A3 hA3_pos e3 hanti3) hF' with
      ⟨j1, j2, j3, hj1_1, hj1_n, hj2_1, hj2_n, hj3_1, hj3_n, hj_cond, hj_sum⟩
    have hS_props : ∀ (f : ZMod 15 → ℝ) (A : Finset (ZMod 15))
        (hA_sub : A ⊆ unitsFinset 15) (hA_pos : ∀ x ∈ A, 0 < f x)
        (e : Fin A.card ≃ A) (hanti : Antitone (fun i : Fin A.card => f (e i).1))
        (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ A.card),
        let S := (Finset.Icc 1 j).image (fun k => if h : k ≤ A.card then (e ⟨k - 1, by omega⟩).1 else 0)
        S ⊆ unitsFinset 15 ∧ S.card = j ∧
        ∀ x ∈ S, 0 < f x ∧ f (e ⟨j - 1, by omega⟩).1 ≤ f x := by
      intro f A hA_sub hA_pos e hanti j hj1 hjn S
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩
        simp only [Finset.mem_Icc] at hk
        rw [dif_pos (by omega)]
        exact hA_sub (e ⟨k - 1, by omega⟩).2
      · rw [Finset.card_image_of_injOn]
        · simp
        · intro k1 hk1 k2 hk2 h
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
          dsimp only at h
          rw [dif_pos (by omega), dif_pos (by omega)] at h
          have h' : k1 - 1 = k2 - 1 := congrArg Fin.val (e.injective (Subtype.ext h))
          omega
      · intro x hx
        rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩
        simp only [Finset.mem_Icc] at hk
        rw [dif_pos (by omega)]
        exact ⟨hA_pos _ (e ⟨k - 1, by omega⟩).2, hanti (show k - 1 ≤ j - 1 by omega)⟩
    rcases hS_props f1 A1 hA1_sub hA1_pos e1 hanti1 j1 hj1_1 hj1_n with ⟨hS1_sub, hS1_card, hS1_mem⟩
    rcases hS_props f2 A2 hA2_sub hA2_pos e2 hanti2 j2 hj2_1 hj2_n with ⟨hS2_sub, hS2_card, hS2_mem⟩
    rcases hS_props f3 A3 hA3_sub hA3_pos e3 hanti3 j3 hj3_1 hj3_n with ⟨hS3_sub, hS3_card, hS3_mem⟩
    intro r
    rcases lemma_2_3 hS1_sub hS2_sub hS3_sub (by rw [hS1_card, hS2_card, hS3_card]; exact hj_cond) r with
      ⟨a, ha, b, hb, c, hc, habc⟩
    dsimp only [y1, y2, y3] at hj_sum
    rw [dif_pos ⟨hj1_1, hj1_n⟩, dif_pos ⟨hj2_1, hj2_n⟩, dif_pos ⟨hj3_1, hj3_n⟩] at hj_sum
    refine ⟨a, hS1_sub ha, b, hS2_sub hb, c, hS3_sub hc, habc,
      (hS1_mem a ha).1, (hS2_mem b hb).1, (hS3_mem c hc).1, ?_⟩
    linarith [(hS1_mem a ha).2, (hS2_mem b hb).2, (hS3_mem c hc).2]
  exact hmain _ _ _ rfl rfl rfl hord.1 hord.2

/-- Shao Proposition 3.2 (arbitrary order of f1, f2, f3). -/
theorem prop_3_2 (f1 f2 f3 : ZMod 15 → ℝ)
    (hf1_0 : ∀ x ∈ unitsFinset 15, 0 ≤ f1 x) (hf1_1 : ∀ x ∈ unitsFinset 15, f1 x ≤ 1)
    (hf2_0 : ∀ x ∈ unitsFinset 15, 0 ≤ f2 x) (hf2_1 : ∀ x ∈ unitsFinset 15, f2 x ≤ 1)
    (hf3_0 : ∀ x ∈ unitsFinset 15, 0 ≤ f3 x) (hf3_1 : ∀ x ∈ unitsFinset 15, f3 x ≤ 1)
    (hF : let F1 := ∑ x ∈ unitsFinset 15, f1 x
          let F2 := ∑ x ∈ unitsFinset 15, f2 x
          let F3 := ∑ x ∈ unitsFinset 15, f3 x
          5 * (F1 + F2 + F3) < F1 * F2 + F2 * F3 + F3 * F1) :
    ∀ r : ZMod 15, ∃ a ∈ unitsFinset 15, ∃ b ∈ unitsFinset 15, ∃ c ∈ unitsFinset 15,
      a + b + c = r ∧ 0 < f1 a ∧ 0 < f2 b ∧ 0 < f3 c ∧
      (3 / 2 : ℝ) < f1 a + f2 b + f3 c := by
  classical
  set n1 := ((unitsFinset 15).filter (fun x => 0 < f1 x)).card
  set n2 := ((unitsFinset 15).filter (fun x => 0 < f2 x)).card
  set n3 := ((unitsFinset 15).filter (fun x => 0 < f3 x)).card
  intro r
  rcases le_total n1 n2 with h12 | h21
  · rcases le_total n2 n3 with h23 | h32
    · exact prop_3_2_aux f1 f2 f3 hf1_0 hf1_1 hf2_0 hf2_1 hf3_0 hf3_1 ⟨h12, h23⟩ hF r
    · rcases le_total n1 n3 with h13 | h31
      · rcases prop_3_2_aux f1 f3 f2 hf1_0 hf1_1 hf3_0 hf3_1 hf2_0 hf2_1 ⟨h13, h32⟩
          (by dsimp only at hF ⊢; linarith) r with ⟨a, ha, c, hc, b, hb, habc, h1, h3, h2, hs⟩
        exact ⟨a, ha, b, hb, c, hc, by rw [← habc]; ring, h1, h2, h3, by linarith⟩
      · rcases prop_3_2_aux f3 f1 f2 hf3_0 hf3_1 hf1_0 hf1_1 hf2_0 hf2_1 ⟨h31, h12⟩
          (by dsimp only at hF ⊢; linarith) r with ⟨c, hc, a, ha, b, hb, habc, h3, h1, h2, hs⟩
        exact ⟨a, ha, b, hb, c, hc, by rw [← habc]; ring, h1, h2, h3, by linarith⟩
  · rcases le_total n1 n3 with h13 | h31
    · rcases prop_3_2_aux f2 f1 f3 hf2_0 hf2_1 hf1_0 hf1_1 hf3_0 hf3_1 ⟨h21, h13⟩
        (by dsimp only at hF ⊢; linarith) r with ⟨b, hb, a, ha, c, hc, habc, h2, h1, h3, hs⟩
      exact ⟨a, ha, b, hb, c, hc, by rw [← habc]; ring, h1, h2, h3, by linarith⟩
    · rcases le_total n2 n3 with h23 | h32
      · rcases prop_3_2_aux f2 f3 f1 hf2_0 hf2_1 hf3_0 hf3_1 hf1_0 hf1_1 ⟨h23, h31⟩
          (by dsimp only at hF ⊢; linarith) r with ⟨b, hb, c, hc, a, ha, habc, h2, h3, h1, hs⟩
        exact ⟨a, ha, b, hb, c, hc, by rw [← habc]; ring, h1, h2, h3, by linarith⟩
      · rcases prop_3_2_aux f3 f2 f1 hf3_0 hf3_1 hf2_0 hf2_1 hf1_0 hf1_1 ⟨h32, h21⟩
          (by dsimp only at hF ⊢; linarith) r with ⟨c, hc, b, hb, a, ha, habc, h3, h2, h1, hs⟩
        exact ⟨a, ha, b, hb, c, hc, by rw [← habc]; ring, h1, h2, h3, by linarith⟩

/-- Shao Proposition 1.4 when 15 | m (m odd squarefree). -/
private theorem prop_1_4_mul_15 (m' : ℕ) [NeZero m'] (hsq' : Squarefree m') (hcop30 : Nat.Coprime m' 30)
    (f : ZMod (m' * 15) → ℝ)
    (hf0 : ∀ x ∈ unitsFinset (m' * 15), 0 ≤ f x)
    (hf1 : ∀ x ∈ unitsFinset (m' * 15), f x ≤ 1)
    (havg : (5 / 8 : ℝ) * (Nat.totient (m' * 15) : ℝ) < ∑ x ∈ unitsFinset (m' * 15), f x) :
    ∀ r : ZMod (m' * 15), ∃ a ∈ unitsFinset (m' * 15), ∃ b ∈ unitsFinset (m' * 15),
      ∃ c ∈ unitsFinset (m' * 15),
      a + b + c = r ∧ 0 < f a ∧ 0 < f b ∧ 0 < f c ∧
      (3 / 2 : ℝ) < f a + f b + f c := by
  classical
  have hcop15 : Nat.Coprime m' 15 := hcop30.coprime_dvd_right (by norm_num : 15 ∣ 30)
  let e : ZMod (m' * 15) ≃+* ZMod m' × ZMod 15 := ZMod.chineseRemainder hcop15
  have he_unit : ∀ x : ZMod (m' * 15), IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
    intro x
    rw [← Prod.isUnit_iff]
    exact ⟨fun h => h.map e, fun h => by simpa [e.symm_apply_apply] using h.map e.symm⟩
  let f' : ZMod m' → ℝ := fun x => (∑ y ∈ unitsFinset 15, f (e.symm (x, y))) / 8
  have hcard15 : (unitsFinset 15).card = 8 := by rw [card_unitsFinset 15]; decide
  have hf'0 : ∀ x ∈ unitsFinset m', 0 ≤ f' x := by
    intro x hx
    apply div_nonneg _ (by norm_num)
    refine Finset.sum_nonneg (fun y hy => hf0 _ ?_)
    simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    rw [he_unit, e.apply_symm_apply]; exact ⟨hx, hy⟩
  have hf'1 : ∀ x ∈ unitsFinset m', f' x ≤ 1 := by
    intro x hx
    rw [div_le_one (by norm_num : (0 : ℝ) < 8)]
    calc ∑ y ∈ unitsFinset 15, f (e.symm (x, y))
        ≤ ∑ _y ∈ unitsFinset 15, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun y hy => hf1 _ ?_)
          simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
          rw [he_unit, e.apply_symm_apply]; exact ⟨hx, hy⟩
      _ = 8 := by simp [hcard15]
  have hsum_f' : ∑ x ∈ unitsFinset m', f' x = (∑ z ∈ unitsFinset (m' * 15), f z) / 8 := by
    dsimp [f']; rw [← Finset.sum_div]; congr 1; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun xy _ => e.symm xy) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro xy hxy
      simp only [Finset.mem_product, unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      rw [he_unit, e.apply_symm_apply]; exact hxy
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro z hz
      refine ⟨e z, ?_, e.symm_apply_apply z⟩
      simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ((he_unit z).1 hz).1⟩,
         Finset.mem_filter.2 ⟨Finset.mem_univ _, ((he_unit z).1 hz).2⟩⟩
  have havg' : (5 / 8 : ℝ) * (Nat.totient m' : ℝ) < ∑ x ∈ unitsFinset m', f' x := by
    rw [hsum_f', lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have htot : (Nat.totient (m' * 15) : ℝ) = (Nat.totient m' : ℝ) * 8 := by
      rw [Nat.totient_mul hcop15]; have : Nat.totient 15 = 8 := by decide
      rw [this, Nat.cast_mul]; norm_num
    linarith [htot]
  intro r
  rcases prop_3_1 m' hsq' hcop30 f' hf'0 hf'1 havg' (e r).1 with
    ⟨a, ha, b, hb, c, hc, habc, h58⟩
  have hF15 : let F1 := ∑ y ∈ unitsFinset 15, f (e.symm (a, y))
              let F2 := ∑ y ∈ unitsFinset 15, f (e.symm (b, y))
              let F3 := ∑ y ∈ unitsFinset 15, f (e.symm (c, y))
              5 * (F1 + F2 + F3) < F1 * F2 + F2 * F3 + F3 * F1 := by
    dsimp [f'] at h58; dsimp only; linarith
  rcases prop_3_2
    (fun y => f (e.symm (a, y))) (fun y => f (e.symm (b, y))) (fun y => f (e.symm (c, y)))
    (fun y hy => hf0 _ (by
      simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hy ⊢
      rw [he_unit, e.apply_symm_apply]; exact ⟨ha, hy⟩))
    (fun y hy => hf1 _ (by
      simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hy ⊢
      rw [he_unit, e.apply_symm_apply]; exact ⟨ha, hy⟩))
    (fun y hy => hf0 _ (by
      simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb hy ⊢
      rw [he_unit, e.apply_symm_apply]; exact ⟨hb, hy⟩))
    (fun y hy => hf1 _ (by
      simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb hy ⊢
      rw [he_unit, e.apply_symm_apply]; exact ⟨hb, hy⟩))
    (fun y hy => hf0 _ (by
      simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc hy ⊢
      rw [he_unit, e.apply_symm_apply]; exact ⟨hc, hy⟩))
    (fun y hy => hf1 _ (by
      simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc hy ⊢
      rw [he_unit, e.apply_symm_apply]; exact ⟨hc, hy⟩))
    hF15 (e r).2 with ⟨u, hu, v, hv, w, hw, huvw, h1, h2, h3, hs⟩
  refine ⟨e.symm (a, u), ?_, e.symm (b, v), ?_, e.symm (c, w), ?_, ?_, h1, h2, h3, hs⟩
  · simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hu ⊢
    rw [he_unit, e.apply_symm_apply]; exact ⟨ha, hu⟩
  · simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb hv ⊢
    rw [he_unit, e.apply_symm_apply]; exact ⟨hb, hv⟩
  · simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc hw ⊢
    rw [he_unit, e.apply_symm_apply]; exact ⟨hc, hw⟩
  · apply e.injective
    rw [map_add, map_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    exact Prod.ext habc huvw

/-- Shao Proposition 1.4: for ANY odd squarefree m >= 1. -/
theorem prop_1_4 (m : ℕ) [NeZero m] (hodd : m % 2 = 1) (hsq : Squarefree m)
    (f : ZMod m → ℝ)
    (hf0 : ∀ x ∈ unitsFinset m, 0 ≤ f x)
    (hf1 : ∀ x ∈ unitsFinset m, f x ≤ 1)
    (havg : (5 / 8 : ℝ) * (Nat.totient m : ℝ) < ∑ x ∈ unitsFinset m, f x) :
    ∀ r : ZMod m, ∃ a ∈ unitsFinset m, ∃ b ∈ unitsFinset m, ∃ c ∈ unitsFinset m,
      a + b + c = r ∧ 0 < f a ∧ 0 < f b ∧ 0 < f c ∧
      (3 / 2 : ℝ) < f a + f b + f c := by
  classical
  set g := Nat.gcd m 15
  set m' := m / g
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m 15
  have hg_dvd_15 : g ∣ 15 := Nat.gcd_dvd_right m 15
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m (by norm_num)
  have hm_eq : m = m' * g := (Nat.div_mul_cancel hg_dvd_m).symm
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hg_dvd_m) hg_pos
  haveI : NeZero m' := ⟨by omega⟩
  have hsq' : Squarefree m' := hsq.squarefree_of_dvd ⟨g, hm_eq⟩
  have hcop30 : Nat.Coprime m' 30 := by
    have hcop2 : Nat.Coprime m' 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h2
      have : 2 ∣ m := dvd_trans h2 ⟨g, hm_eq⟩
      omega
    have hcop3 : Nat.Coprime m' 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
      intro h3
      have h3m : 3 ∣ m := dvd_trans h3 ⟨g, hm_eq⟩
      have h3g : 3 ∣ g := Nat.dvd_gcd h3m (by norm_num)
      have h9 : 3 * 3 ∣ m := by rw [hm_eq]; exact mul_dvd_mul h3 h3g
      exact (by decide : ¬ IsUnit (3 : ℕ)) (hsq 3 h9)
    have hcop5 : Nat.Coprime m' 5 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]
      intro h5
      have h5m : 5 ∣ m := dvd_trans h5 ⟨g, hm_eq⟩
      have h5g : 5 ∣ g := Nat.dvd_gcd h5m (by norm_num)
      have h25 : 5 * 5 ∣ m := by rw [hm_eq]; exact mul_dvd_mul h5 h5g
      exact (by decide : ¬ IsUnit (5 : ℕ)) (hsq 5 h25)
    have h6 : Nat.Coprime m' 6 := hcop2.mul_right hcop3
    exact h6.mul_right hcop5
  have hm_dvd_M : m ∣ m' * 15 := by rw [hm_eq]; exact mul_dvd_mul_left m' hg_dvd_15
  let π : ZMod (m' * 15) →+* ZMod m := ZMod.castHom hm_dvd_M (ZMod m)
  let F : ZMod (m' * 15) → ℝ := fun z => f (π z)
  have hπ_unit : ∀ z ∈ unitsFinset (m' * 15), π z ∈ unitsFinset m := by
    intro z hz
    simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.map π
  set d := 15 / g
  have h15_eq : 15 = g * d := (Nat.mul_div_cancel' hg_dvd_15).symm
  have hcop_gd : Nat.Coprime g d := by
    have hg_le : g ≤ 15 := Nat.le_of_dvd (by norm_num) hg_dvd_15
    dsimp only [d]
    interval_cases g <;> try (exfalso; revert hg_dvd_15; decide)
    all_goals decide
  have hcop_md : Nat.Coprime m d := by
    rw [hm_eq]
    have hcop_m'd : Nat.Coprime m' d :=
      (hcop30.coprime_dvd_right (by norm_num : 15 ∣ 30)).coprime_dvd_right ⟨g, by rw [mul_comm, ← h15_eq]⟩
    exact hcop_m'd.mul_left hcop_gd
  have hM_eq : m' * 15 = m * d := by rw [h15_eq, hm_eq]; ring
  let e : ZMod (m' * 15) ≃+* ZMod m × ZMod d :=
    (ZMod.ringEquivCongr hM_eq).trans (ZMod.chineseRemainder hcop_md)
  have hπ_eq : ∀ z : ZMod (m' * 15), π z = (e z).1 := by
    intro z
    have h1 : π = (RingHom.fst (ZMod m) (ZMod d)).comp e.toRingHom :=
      Subsingleton.elim _ _
    exact RingHom.congr_fun h1 z
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by norm_num) hg_dvd_15) hg_pos
  haveI : NeZero d := ⟨by omega⟩
  have hsum_F : ∑ z ∈ unitsFinset (m' * 15), F z =
      (Nat.totient d : ℝ) * ∑ x ∈ unitsFinset m, f x := by
    have he_unit : ∀ z : ZMod (m' * 15), IsUnit z ↔ IsUnit (e z).1 ∧ IsUnit (e z).2 := by
      intro z
      rw [← Prod.isUnit_iff]
      exact ⟨fun h => h.map e, fun h => by simpa [e.symm_apply_apply] using h.map e.symm⟩
    have hbij : ∑ z ∈ unitsFinset (m' * 15), F z =
        ∑ xy ∈ (unitsFinset m) ×ˢ (unitsFinset d), f xy.1 := by
      refine Finset.sum_bij (fun z _ => e z) ?_ ?_ ?_ ?_
      · intro z hz
        simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ((he_unit z).1 hz).1⟩,
           Finset.mem_filter.2 ⟨Finset.mem_univ _, ((he_unit z).1 hz).2⟩⟩
      · intro _ _ _ _ h; exact e.injective h
      · intro xy hxy
        refine ⟨e.symm xy, ?_, e.apply_symm_apply xy⟩
        simp only [Finset.mem_product, unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
        rw [he_unit, e.apply_symm_apply]; exact hxy
      · intro z _; dsimp [F]; rw [hπ_eq]
    rw [hbij, Finset.sum_product]
    simp_rw [Finset.sum_const, card_unitsFinset d, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have htot_M : (Nat.totient (m' * 15) : ℝ) = (Nat.totient d : ℝ) * (Nat.totient m : ℝ) := by
    rw [hM_eq, Nat.totient_mul hcop_md, Nat.cast_mul, mul_comm]
  have htot_d_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 hd_pos
  have havg_F : (5 / 8 : ℝ) * (Nat.totient (m' * 15) : ℝ) < ∑ z ∈ unitsFinset (m' * 15), F z := by
    rw [htot_M, hsum_F]; nlinarith
  intro r
  rcases prop_1_4_mul_15 m' hsq' hcop30 F
    (fun z hz => hf0 _ (hπ_unit z hz)) (fun z hz => hf1 _ (hπ_unit z hz)) havg_F (e.symm (r, 0)) with
    ⟨a, ha, b, hb, c, hc, habc, h1, h2, h3, hs⟩
  refine ⟨π a, hπ_unit a ha, π b, hπ_unit b hb, π c, hπ_unit c hc, ?_, h1, h2, h3, hs⟩
  rw [← map_add, ← map_add, habc, hπ_eq, e.apply_symm_apply]

/-- Part 2 of the main theorem: for ANY odd m >= 1 and S subseteq U_m with |S| > (5/8) phi(m),
    every residue r mod m is a sum of three elements of S. -/
theorem part2_local_5over8 :
    ∀ (m : ℕ), 1 ≤ m → m % 2 = 1 →
    ∀ (S : Finset ℕ),
      S ⊆ (Finset.Icc 1 m).filter (fun a : ℕ => Nat.Coprime a m) →
      ((5 : ℝ) / 8) * (Nat.totient m : ℝ) < (S.card : ℝ) →
      ∀ r ∈ Finset.range m,
        ∃ a₁ ∈ S, ∃ a₂ ∈ S, ∃ a₃ ∈ S, (a₁ + a₂ + a₃) % m = r := by
  classical
  intro m hm1 hodd S hS hcard r hr
  haveI : NeZero m := ⟨by omega⟩
  let Sz : Finset (ZMod m) := S.image (fun a : ℕ => (a : ZMod m))
  have hSz_sub : Sz ⊆ unitsFinset m := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
    have ha' := Finset.mem_filter.1 (hS ha)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime a m).2 ha'.2⟩
  have hSz_card : Sz.card = S.card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.1 (Finset.mem_filter.1 (hS ha)).1
    have hb' := Finset.mem_Icc.1 (Finset.mem_filter.1 (hS hb)).1
    have hmod : a % m = b % m := by
      have := congrArg ZMod.val hab
      simpa [ZMod.val_natCast] using this
    by_cases ham : a = m <;> by_cases hbm : b = m
    · omega
    · rw [ham, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [hbm, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
  let m0 : ℕ := ∏ p ∈ m.primeFactors, p
  have hm0_pos : 0 < m0 := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  haveI : NeZero m0 := ⟨by omega⟩
  have hm0_dvd : m0 ∣ m := Nat.prod_primeFactors_dvd m
  have hm0_odd : m0 % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ m0 := by omega
    have h2m : 2 ∣ m := dvd_trans h2 hm0_dvd
    omega
  have hm0_sq : Squarefree m0 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    have hpdvd : p ∣ m0 := dvd_trans (dvd_mul_right p p) hp2
    have hpmem : p ∈ m.primeFactors := by
      rcases hp.prime.exists_mem_finset_dvd hpdvd with ⟨q, hq, hpq⟩
      have hqp := Nat.prime_of_mem_primeFactors hq
      rcases (Nat.dvd_prime hqp).1 hpq with h1 | rfl
      · exact absurd h1 hp.ne_one
      · exact hq
    have hm0_split : m0 = p * ∏ q ∈ m.primeFactors.erase p, q :=
      (Finset.mul_prod_erase _ _ hpmem).symm
    rw [hm0_split] at hp2
    have hpdvd_rest : p ∣ ∏ q ∈ m.primeFactors.erase p, q := (mul_dvd_mul_iff_left hp.ne_zero).1 hp2
    rcases hp.prime.exists_mem_finset_dvd hpdvd_rest with ⟨q, hq, hpq⟩
    have hq_ne : q ≠ p := (Finset.mem_erase.1 hq).1
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.1 hq).2
    rcases (Nat.dvd_prime hqp).1 hpq with h1 | hEq
    · exact absurd h1 hp.ne_one
    · exact hq_ne hEq.symm
  set k := m / m0
  have hm_eq : m = m0 * k := (Nat.mul_div_cancel' hm0_dvd).symm
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hm0_dvd) hm0_pos
  haveI : NeZero k := ⟨by omega⟩
  let π : ZMod m →+* ZMod m0 := ZMod.castHom hm0_dvd (ZMod m0)
  have hunit_iff : ∀ x : ZMod m, IsUnit x ↔ IsUnit (π x) := by
    intro x
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]
    constructor
    · intro h; exact h.coprime_dvd_right hm0_dvd
    · intro h
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      rcases Nat.exists_prime_and_dvd hne with ⟨p, hp, hpg⟩
      have hpx : p ∣ x.val := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hpm0 : p ∣ m0 := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hpm, NeZero.ne m⟩)
      have := Nat.dvd_gcd hpx hpm0
      rw [h.gcd_eq_one] at this
      exact hp.not_dvd_one this
  -- Every full fiber {x : ZMod m | π x = y} has cardinality k
  have hfib_all_card : ∀ y : ZMod m0, (Finset.univ.filter (fun x : ZMod m => π x = y)).card = k := by
    intro y
    rcases ZMod.ringHom_surjective π y with ⟨x0, rfl⟩
    have hbi : (Finset.univ.filter (fun x : ZMod m => π x = π x0)).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij
        (fun x _ => ⟨(x - x0).val / m0, by
          have hlt : (x - x0).val < m0 * k := hm_eq ▸ ZMod.val_lt (x - x0)
          exact Nat.div_lt_of_lt_mul hlt⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x1 hx1 x2 hx2 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        have hd1 : m0 ∣ (x1 - x0).val := by
          have h0 : π (x1 - x0) = 0 := by rw [map_sub, hx1, sub_self]
          rw [← ZMod.natCast_zmod_val (x1 - x0), map_natCast, ZMod.natCast_eq_zero_iff] at h0
          exact h0
        have hd2 : m0 ∣ (x2 - x0).val := by
          have h0 : π (x2 - x0) = 0 := by rw [map_sub, hx2, sub_self]
          rw [← ZMod.natCast_zmod_val (x2 - x0), map_natCast, ZMod.natCast_eq_zero_iff] at h0
          exact h0
        have hval : (x1 - x0).val = (x2 - x0).val := by
          have hdiv : (x1 - x0).val / m0 = (x2 - x0).val / m0 := congrArg Fin.val h
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hdiv]
        exact sub_left_inj.1 (ZMod.val_injective m hval)
      · intro t _
        refine ⟨x0 + ((t.1 * m0 : ℕ) : ZMod m), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, map_natCast]
          have : ((t.1 * m0 : ℕ) : ZMod m0) = 0 := by
            rw [ZMod.natCast_eq_zero_iff]; exact dvd_mul_left m0 t.1
          rw [this, add_zero]
        · ext
          simp only [add_sub_cancel_left]
          have hlt : t.1 * m0 < m := by
            rw [hm_eq, mul_comm m0 k]; exact Nat.mul_lt_mul_of_pos_right t.2 hm0_pos
          have hval : (((t.1 * m0 : ℕ) : ZMod m)).val = t.1 * m0 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          rw [hval, Nat.mul_div_cancel _ hm0_pos]
    simpa using hbi
  let fib (y : ZMod m0) : Finset (ZMod m) := Sz.filter (fun x => π x = y)
  let f : ZMod m0 → ℝ := fun y => ((fib y).card : ℝ) / (k : ℝ)
  have hfib_le_k : ∀ y : ZMod m0, (fib y).card ≤ k := by
    intro y
    have hsub : fib y ⊆ Finset.univ.filter (fun x : ZMod m => π x = y) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    linarith [Finset.card_le_card hsub, hfib_all_card y]
  have hf0 : ∀ y ∈ unitsFinset m0, 0 ≤ f y := fun y _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hf1 : ∀ y ∈ unitsFinset m0, f y ≤ 1 := fun y _ => by
    dsimp [f]
    rw [div_le_one (by exact_mod_cast hk_pos : (0 : ℝ) < (k : ℝ))]
    exact_mod_cast hfib_le_k y
  have hsum_f : ∑ y ∈ unitsFinset m0, f y = (S.card : ℝ) / (k : ℝ) := by
    dsimp [f]; rw [← Finset.sum_div, ← hSz_card]
    congr 1
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, fib, Finset.mem_filter]
      constructor
      · rintro ⟨y, _, hx, _⟩; exact hx
      · intro hx
        refine ⟨π x, ?_, hx, rfl⟩
        have hu : IsUnit x := (Finset.mem_filter.1 (hSz_sub hx)).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hunit_iff x).1 hu⟩
    · intro y1 _ y2 _ hne
      show Disjoint (fib y1) (fib y2)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.1 hx1).2.symm.trans (Finset.mem_filter.1 hx2).2)
  have htot_eq : Nat.totient m = Nat.totient m0 * k := by
    have h1 : (unitsFinset m).card = (unitsFinset m0).card * k := by
      have hpart : (unitsFinset m).card =
          ∑ y ∈ unitsFinset m0, ((unitsFinset m).filter (fun x => π x = y)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, unitsFinset, Finset.mem_univ, true_and]
          constructor
          · intro hx; exact ⟨π x, (hunit_iff x).1 hx, hx, rfl⟩
          · rintro ⟨_, _, hx, _⟩; exact hx
        · intro y1 _ y2 _ hne
          show Disjoint ((unitsFinset m).filter (fun x => π x = y1))
            ((unitsFinset m).filter (fun x => π x = y2))
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hne ((Finset.mem_filter.1 hx1).2.symm.trans (Finset.mem_filter.1 hx2).2)
      rw [hpart]
      have heach : ∀ y ∈ unitsFinset m0,
          ((unitsFinset m).filter (fun x => π x = y)).card = k := by
        intro y hy
        have heq_filt : (unitsFinset m).filter (fun x => π x = y) =
            Finset.univ.filter (fun x : ZMod m => π x = y) := by
          ext x
          simp only [Finset.mem_filter, unitsFinset, Finset.mem_univ, true_and]
          constructor
          · intro h; exact h.2
          · intro h; refine ⟨(hunit_iff x).2 ?_, h⟩
            rw [h]; exact (Finset.mem_filter.1 hy).2
        rw [heq_filt, hfib_all_card y]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
    rw [card_unitsFinset m, card_unitsFinset m0] at h1
    exact h1
  have havg : (5 / 8 : ℝ) * (Nat.totient m0 : ℝ) < ∑ y ∈ unitsFinset m0, f y := by
    rw [hsum_f, lt_div_iff₀ (by exact_mod_cast hk_pos : (0 : ℝ) < (k : ℝ))]
    have htot_r : (Nat.totient m : ℝ) = (Nat.totient m0 : ℝ) * (k : ℝ) := by
      rw [htot_eq, Nat.cast_mul]
    linarith [htot_r]
  rcases prop_1_4 m0 hm0_odd hm0_sq f hf0 hf1 havg (π (r : ZMod m)) with
    ⟨y1, hy1, y2, hy2, y3, hy3, hy123, hf1_pos, hf2_pos, hf3_pos, hf_sum⟩
  have hcard_sum : 3 * k < 2 * ((fib y1).card + (fib y2).card + (fib y3).card) := by
    dsimp [f] at hf_sum
    have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hmul : (3 / 2 : ℝ) * (k : ℝ) < ((fib y1).card : ℝ) + (fib y2).card + (fib y3).card := by
      have : ((fib y1).card : ℝ) / (k : ℝ) + ((fib y2).card : ℝ) / (k : ℝ) +
          ((fib y3).card : ℝ) / (k : ℝ) =
          (((fib y1).card : ℝ) + (fib y2).card + (fib y3).card) / (k : ℝ) := by ring
      rw [this, lt_div_iff₀ hk_r] at hf_sum; exact hf_sum
    have hmul2 : (3 * k : ℝ) < 2 * (((fib y1).card : ℝ) + (fib y2).card + (fib y3).card) := by linarith
    exact_mod_cast hmul2
  have hne1 : (fib y1).Nonempty := Finset.card_pos.1 (by
    dsimp [f] at hf1_pos
    have : (0 : ℝ) < ((fib y1).card : ℝ) := by
      have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      exact (div_pos_iff_of_pos_right hk_r).1 hf1_pos
    exact_mod_cast this)
  have hne2 : (fib y2).Nonempty := Finset.card_pos.1 (by
    dsimp [f] at hf2_pos
    have : (0 : ℝ) < ((fib y2).card : ℝ) := by
      have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      exact (div_pos_iff_of_pos_right hk_r).1 hf2_pos
    exact_mod_cast this)
  have hne3 : (fib y3).Nonempty := Finset.card_pos.1 (by
    dsimp [f] at hf3_pos
    have : (0 : ℝ) < ((fib y3).card : ℝ) := by
      have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      exact (div_pos_iff_of_pos_right hk_r).1 hf3_pos
    exact_mod_cast this)
  have hpigeon : ∀ (u v : ZMod m0) (s : ZMod m), π s = u + v →
      k < (fib u).card + (fib v).card →
      ∃ x ∈ fib u, ∃ y ∈ fib v, x + y = s := by
    intro u v s hs huv
    let Fu := Finset.univ.filter (fun x : ZMod m => π x = u)
    let T := (fib v).image (fun y => s - y)
    have hFu_card : Fu.card = k := hfib_all_card u
    have h1_sub : fib u ⊆ Fu := fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
    have hT_sub : T ⊆ Fu := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [map_sub, hs, (Finset.mem_filter.1 hy).2]; ring
    have hT_card : T.card = (fib v).card := by
      rw [Finset.card_image_of_injective]; intro a b h; exact sub_right_injective h
    have hnot_disj : ¬ Disjoint (fib u) T := by
      intro hdisj
      have hle := Finset.card_le_card (Finset.union_subset h1_sub hT_sub)
      rw [Finset.card_union_of_disjoint hdisj, hT_card, hFu_card] at hle
      omega
    rcases Finset.not_disjoint_iff.1 hnot_disj with ⟨x, hxu, hxT⟩
    rcases Finset.mem_image.1 hxT with ⟨y, hyv, hyx⟩
    exact ⟨x, hxu, y, hyv, by rw [← hyx]; ring⟩
  have htriple_zmod : ∃ z1 ∈ Sz, ∃ z2 ∈ Sz, ∃ z3 ∈ Sz, z1 + z2 + z3 = (r : ZMod m) := by
    by_cases h12 : k < (fib y1).card + (fib y2).card
    · rcases hne3 with ⟨z3, hz3⟩
      rcases hpigeon y1 y2 ((r : ZMod m) - z3)
        (by rw [map_sub, (Finset.mem_filter.1 hz3).2, ← hy123]; ring) h12 with
        ⟨z1, hz1, z2, hz2, hsum⟩
      exact ⟨z1, (Finset.mem_filter.1 hz1).1, z2, (Finset.mem_filter.1 hz2).1,
        z3, (Finset.mem_filter.1 hz3).1, by rw [hsum]; ring⟩
    · by_cases h23 : k < (fib y2).card + (fib y3).card
      · rcases hne1 with ⟨z1, hz1⟩
        rcases hpigeon y2 y3 ((r : ZMod m) - z1)
          (by rw [map_sub, (Finset.mem_filter.1 hz1).2, ← hy123]; ring) h23 with
          ⟨z2, hz2, z3, hz3, hsum⟩
        exact ⟨z1, (Finset.mem_filter.1 hz1).1, z2, (Finset.mem_filter.1 hz2).1,
          z3, (Finset.mem_filter.1 hz3).1, by rw [add_assoc, hsum]; ring⟩
      · have h31 : k < (fib y3).card + (fib y1).card := by omega
        rcases hne2 with ⟨z2, hz2⟩
        rcases hpigeon y3 y1 ((r : ZMod m) - z2)
          (by rw [map_sub, (Finset.mem_filter.1 hz2).2, ← hy123]; ring) h31 with
          ⟨z3, hz3, z1, hz1, hsum⟩
        exact ⟨z1, (Finset.mem_filter.1 hz1).1, z2, (Finset.mem_filter.1 hz2).1,
          z3, (Finset.mem_filter.1 hz3).1, by
            have : z1 + z2 + z3 = z2 + (z3 + z1) := by ring
            rw [this, hsum]; ring⟩
  rcases htriple_zmod with ⟨z1, hz1, z2, hz2, z3, hz3, hsum⟩
  rcases Finset.mem_image.1 hz1 with ⟨a1, ha1, rfl⟩
  rcases Finset.mem_image.1 hz2 with ⟨a2, ha2, rfl⟩
  rcases Finset.mem_image.1 hz3 with ⟨a3, ha3, rfl⟩
  refine ⟨a1, ha1, a2, ha2, a3, ha3, ?_⟩
  have hcast : ((a1 + a2 + a3 : ℕ) : ZMod m) = (r : ZMod m) := by push_cast; exact hsum
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.1 hr)] at hval
  exact hval

end Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Local5over8
