import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeIIReductionCubic
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.FejerKernel3D

/-!
# Module 9A: Sharp Dyadic 3D Rational Large Sieve via 3D Fejer Kernel Duality

Establishes the sharp dyadic 3D rational large sieve inequality over
`q in (D/2, D]` and `a in primModTriples q` for sequences supported on a 3D box
of side length `h`:
  `sum_{D/2 < q <= D} sum_{a in primModTriples q} ||trigPoly3 C c (a/q)||^2`
    `<= C0 * (h^3 + h^2 * D^2 * (log(2*D) + 1) + h * D^3 * (log(2*D) + 1)^2`
            `+ D^4 * (log(2*D) + 1)^3) * sum_{n in C} ||c n||^2`.
-/

namespace HeathBrown2001

open scoped Classical

noncomputable section

/-! ## Section 3: Row-Sum Bounds for Dyadic Primitive Rational Triples -/

private lemma harmonic_Icc_le_log {N : ℕ} (hN : 1 ≤ N) :
    (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) ≤ Real.log (N : ℝ) + 1 := by
  have h1 : (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) =
      1 + ∑ j ∈ Finset.Ioc 1 N, (1 : ℝ) / (j : ℝ) := by
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    norm_num
  rw [h1]
  have hlog : ∀ M : ℕ, 1 ≤ M → (∑ j ∈ Finset.Ioc 1 M, (1 : ℝ) / (j : ℝ)) ≤ Real.log (M : ℝ) := by
    intro M hM
    induction M with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn1 : 1 ≤ n := by omega
        have hIoc : Finset.Ioc 1 (n + 1) = insert (n + 1) (Finset.Ioc 1 n) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ)) - Real.log (n : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hlog_ub := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
          rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog_ub
          have hsub_eq : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
            rw [hcast]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
          linarith
        linarith [ih hn1]
  linarith [hlog N hN]

/-- Telescoping bound `sum_{k in Icc a b} 1/k^2 <= 1/(a - 1)` for `2 <= a`. -/
private lemma sum_inv_sq_Icc_le {a b : ℕ} (ha : 2 ≤ a) :
    (∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ (1 : ℝ) / ((a - 1 : ℕ) : ℝ) := by
  have hterm : ∀ k ∈ Finset.Icc a b,
      (1 : ℝ) / ((k : ℝ) ^ 2) ≤ (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := le_trans ha (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hsub : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) =
        1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
        have h1lt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
        linarith
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      field_simp [hk_pos.ne', hk1_ne]
      ring
    rw [hsub]
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    nlinarith
  have htel : ∀ n : ℕ, a ≤ n + 1 →
      (∑ k ∈ Finset.Icc a n, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ))) ≤
        (1 : ℝ) / ((a - 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro h; omega
    | succ m ih =>
      intro hm
      by_cases hlt : m + 1 < a
      · have hempty : Finset.Icc a (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hempty, Finset.sum_empty]; positivity
      · by_cases heq : m + 1 = a
        · rw [heq, Finset.Icc_self, Finset.sum_singleton]
          have : (0 : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by positivity
          linarith
        · have ham : a ≤ m := by omega
          have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hsub_tel : ∀ N : ℕ, a ≤ N →
              (∑ k ∈ Finset.Icc a N, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ))) =
                (1 : ℝ) / ((a - 1 : ℕ) : ℝ) - (1 : ℝ) / (N : ℝ) := by
            intro N hN
            induction N with
            | zero => omega
            | succ t iht =>
              by_cases ht : t + 1 = a
              · rw [ht, Finset.Icc_self, Finset.sum_singleton]
              · have hat : a ≤ t := by omega
                have hI : Finset.Icc a (t + 1) = insert (t + 1) (Finset.Icc a t) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), iht hat]
                have : t + 1 - 1 = t := by omega
                rw [this]; ring
          rw [hsub_tel m ham]
          have : m + 1 - 1 = m := by omega
          rw [this]
          have : (0 : ℝ) ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
          linarith
  calc (∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) ^ 2))
      ≤ ∑ k ∈ Finset.Icc a b, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ (1 : ℝ) / ((a - 1 : ℕ) : ℝ) := by
        by_cases hba : b < a
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
        · exact htel b (by omega)

/-- `L^2` bound on truncated reciprocals:
    `sum_{k in Icc 1 Q} (min H (M / k))^2 <= 3 * H * M` for `H > 0`, `M >= 0`. -/
private lemma sum_min_inv_sq_le {H M : ℝ} (hH : 0 < H) (hM : 0 ≤ M) (Q : ℕ) :
    (∑ k ∈ Finset.Icc 1 Q, (min H (M / (k : ℝ))) ^ 2) ≤ 3 * H * M := by
  set K0 : ℕ := Nat.floor (M / H)
  let S1 := (Finset.Icc 1 Q).filter (fun k => k ≤ K0)
  let S2 := (Finset.Icc 1 Q).filter (fun k => ¬ k ≤ K0)
  have hsplit : (∑ k ∈ Finset.Icc 1 Q, (min H (M / (k : ℝ))) ^ 2) =
      (∑ k ∈ S1, (min H (M / (k : ℝ))) ^ 2) + (∑ k ∈ S2, (min H (M / (k : ℝ))) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS1 : (∑ k ∈ S1, (min H (M / (k : ℝ))) ^ 2) ≤ H * M := by
    have hcard : (S1.card : ℝ) ≤ M / H := by
      have hsub : S1 ⊆ Finset.Icc 1 K0 := fun k hk => by
        rcases Finset.mem_filter.mp hk with ⟨hI, hle⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hle⟩
      have hc : S1.card ≤ K0 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (div_nonneg hM hH.le))
    calc (∑ k ∈ S1, (min H (M / (k : ℝ))) ^ 2)
        ≤ ∑ _k ∈ S1, H ^ 2 := Finset.sum_le_sum fun k _ => by
            have hnn : 0 ≤ min H (M / (k : ℝ)) := le_min hH.le (by positivity)
            exact pow_le_pow_left₀ hnn (min_le_left _ _) 2
      _ = (S1.card : ℝ) * H ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M / H) * H ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = H * M := by field_simp [hH.ne']
  have hS2 : (∑ k ∈ S2, (min H (M / (k : ℝ))) ^ 2) ≤ 2 * H * M := by
    -- Split `S2` into the single element `k = K0 + 1` (if present) and `k >= K0 + 2`.
    let S2a := S2.filter (fun k => k = K0 + 1)
    let S2b := S2.filter (fun k => k ≠ K0 + 1)
    have hsp2 : (∑ k ∈ S2, (min H (M / (k : ℝ))) ^ 2) =
        (∑ k ∈ S2a, (min H (M / (k : ℝ))) ^ 2) + (∑ k ∈ S2b, (min H (M / (k : ℝ))) ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hS2a : (∑ k ∈ S2a, (min H (M / (k : ℝ))) ^ 2) ≤ H * M := by
      have hcard : S2a.card ≤ 1 := by
        have hsub : S2a ⊆ {K0 + 1} := fun k hk => by
          rw [Finset.mem_singleton]; exact (Finset.mem_filter.mp hk).2
        exact (Finset.card_le_card hsub).trans (by simp)
      calc (∑ k ∈ S2a, (min H (M / (k : ℝ))) ^ 2)
          ≤ ∑ _k ∈ S2a, H * M := Finset.sum_le_sum fun k hk => by
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).1
              have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              have hnn : 0 ≤ min H (M / (k : ℝ)) := le_min hH.le (by positivity)
              have hle1 : min H (M / (k : ℝ)) ≤ H := min_le_left _ _
              have hle2 : min H (M / (k : ℝ)) ≤ M :=
                (min_le_right _ _).trans (div_le_self hM hk_ge1)
              rw [sq]; exact mul_le_mul hle1 hle2 hnn hH.le
        _ = (S2a.card : ℝ) * (H * M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (H * M) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hH.le hM)
        _ = H * M := one_mul _
    have hS2b : (∑ k ∈ S2b, (min H (M / (k : ℝ))) ^ 2) ≤ H * M := by
      have hsub : S2b ⊆ Finset.Icc (K0 + 2) Q := fun k hk => by
        rcases Finset.mem_filter.mp hk with ⟨hS2m, hne⟩
        rcases Finset.mem_filter.mp hS2m with ⟨hI, hgt⟩
        exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hI).2⟩
      calc (∑ k ∈ S2b, (min H (M / (k : ℝ))) ^ 2)
          ≤ ∑ k ∈ S2b, M ^ 2 * ((1 : ℝ) / ((k : ℝ) ^ 2)) := Finset.sum_le_sum fun k _ => by
              have hnn : 0 ≤ min H (M / (k : ℝ)) := le_min hH.le (by positivity)
              have h1 : (min H (M / (k : ℝ))) ^ 2 ≤ (M / (k : ℝ)) ^ 2 :=
                pow_le_pow_left₀ hnn (min_le_right _ _) 2
              have h2 : (M / (k : ℝ)) ^ 2 = M ^ 2 * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by ring
              linarith
        _ ≤ ∑ k ∈ Finset.Icc (K0 + 2) Q, M ^ 2 * ((1 : ℝ) / ((k : ℝ) ^ 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = M ^ 2 * ∑ k ∈ Finset.Icc (K0 + 2) Q, (1 : ℝ) / ((k : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ M ^ 2 * ((1 : ℝ) / ((K0 + 1 : ℕ) : ℝ)) := by
            have htel := sum_inv_sq_Icc_le (a := K0 + 2) (b := Q) (by omega)
            have : K0 + 2 - 1 = K0 + 1 := by omega
            rw [this] at htel
            exact mul_le_mul_of_nonneg_left htel (sq_nonneg _)
        _ ≤ H * M := by
            have hlt : M / H < ((K0 + 1 : ℕ) : ℝ) := by
              push_cast; exact Nat.lt_floor_add_one (M / H)
            have hK1_pos : (0 : ℝ) < ((K0 + 1 : ℕ) : ℝ) := by positivity
            have hM_le : M ≤ H * ((K0 + 1 : ℕ) : ℝ) := by
              have := (div_lt_iff₀ hH).mp hlt; linarith
            have : M ^ 2 * ((1 : ℝ) / ((K0 + 1 : ℕ) : ℝ)) ≤ (H * ((K0 + 1 : ℕ) : ℝ)) * M * ((1 : ℝ) / ((K0 + 1 : ℕ) : ℝ)) := by
              rw [sq]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le hM) (by positivity)
            have hsimp : (H * ((K0 + 1 : ℕ) : ℝ)) * M * ((1 : ℝ) / ((K0 + 1 : ℕ) : ℝ)) = H * M := by
              field_simp [hK1_pos.ne']
            linarith
    linarith [hsp2, hS2a, hS2b]
  linarith [hsplit, hS1, hS2]

/-- `L^3` bound on truncated reciprocals: immediate corollary of `sum_min_inv_sq_le`. -/
private lemma sum_min_inv_cube_le {H M : ℝ} (hH : 0 < H) (hM : 0 ≤ M) (Q : ℕ) :
    (∑ k ∈ Finset.Icc 1 Q, (min H (M / (k : ℝ))) ^ 3) ≤ 3 * H ^ 2 * M := by
  have h1 : (∑ k ∈ Finset.Icc 1 Q, (min H (M / (k : ℝ))) ^ 3) ≤
      H * ∑ k ∈ Finset.Icc 1 Q, (min H (M / (k : ℝ))) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hnn : 0 ≤ min H (M / (k : ℝ)) := le_min hH.le (by positivity)
    have hle : min H (M / (k : ℝ)) ≤ H := min_le_left _ _
    have : (min H (M / (k : ℝ))) ^ 3 = min H (M / (k : ℝ)) * (min H (M / (k : ℝ))) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have h2 := sum_min_inv_sq_le hH hM Q
  nlinarith

/-- Residue-fiber cardinality bound: for `Nat.Coprime c m` (`m >= 1`), `k in [1, m]`, and `S >= 0`,
    at most `2 * (S / m + 1)` integers `s in [1, S]` satisfy `min (Nat.mod (c * s) m) (m - Nat.mod (c * s) m) = k`. -/
private lemma card_mul_mod_dist_eq_le {c m S k : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime c m) :
    ((Finset.Icc 1 S).filter (fun s => min ((c * s) % m) (m - (c * s) % m) = k)).card ≤
      2 * (S / m + 1) := by
  -- Every `s` in the filter satisfies `(c * s) % m = k` or `(c * s) % m = m - k`.
  let F1 := (Finset.Icc 1 S).filter (fun s => (c * s) % m = k)
  let F2 := (Finset.Icc 1 S).filter (fun s => (c * s) % m = m - k)
  have hsub : (Finset.Icc 1 S).filter (fun s => min ((c * s) % m) (m - (c * s) % m) = k) ⊆ F1 ∪ F2 := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hI, hmin⟩
    rw [Finset.mem_union]
    by_cases hle : (c * s) % m ≤ m - (c * s) % m
    · left; rw [min_eq_left hle] at hmin; exact Finset.mem_filter.mpr ⟨hI, hmin⟩
    · right
      rw [min_eq_right (by omega : m - (c * s) % m ≤ (c * s) % m)] at hmin
      have hlt : (c * s) % m < m := Nat.mod_lt _ hm
      exact Finset.mem_filter.mpr ⟨hI, by omega⟩
  -- For any fixed `t : ℕ`, at most `S / m + 1` elements `s in [1, S]` satisfy `(c * s) % m = t`
  -- because `s |-> s / m` is injective on such `s` and maps into `range (S / m + 1)`.
  have hsingle : ∀ t : ℕ, ((Finset.Icc 1 S).filter (fun s => (c * s) % m = t)).card ≤ S / m + 1 := by
    intro t
    have hinj : Set.InjOn (fun s => s / m)
        (((Finset.Icc 1 S).filter (fun s => (c * s) % m = t)) : Set ℕ) := by
      intro s1 hs1 s2 hs2 hdiv
      have hm1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).2
      have hm2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).2
      have hcong : c * s1 ≡ c * s2 [MOD m] := hm1.trans hm2.symm
      have hs_cong : s1 ≡ s2 [MOD m] := Nat.ModEq.cancel_left_of_coprime hcop.symm hcong
      have hmod_eq : s1 % m = s2 % m := hs_cong
      have h1 := Nat.div_add_mod s1 m
      have h2 := Nat.div_add_mod s2 m
      dsimp only at hdiv
      rw [← h1, ← h2, hdiv, hmod_eq]
    have hmaps : ∀ s ∈ (Finset.Icc 1 S).filter (fun s => (c * s) % m = t),
        s / m ∈ Finset.range (S / m + 1) := by
      intro s hs
      have hsS : s ≤ S := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsS))
    calc ((Finset.Icc 1 S).filter (fun s => (c * s) % m = t)).card
        = (((Finset.Icc 1 S).filter (fun s => (c * s) % m = t)).image (fun s => s / m)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (S / m + 1)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = S / m + 1 := Finset.card_range _
  calc ((Finset.Icc 1 S).filter (fun s => min ((c * s) % m) (m - (c * s) % m) = k)).card
      ≤ (F1 ∪ F2).card := Finset.card_le_card hsub
    _ ≤ F1.card + F2.card := Finset.card_union_le F1 F2
    _ ≤ (S / m + 1) + (S / m + 1) := Nat.add_le_add (hsingle k) (hsingle (m - k))
    _ = 2 * (S / m + 1) := by ring

/-- Modular sum of `(min H (q0 * r / (2 * k(r))))^p` over `r in (D/2, D]` with `L | r` and `¬ q0 | r`,
    for `p = 1, 2, 3`. -/
private lemma sum_nondiv_min_pow_le {H D L a0 q0 : ℕ} (hH : 1 ≤ H) (hD : 1 ≤ D)
    (hL : 1 ≤ L) (hq0 : 1 ≤ q0) (hq0_le : q0 ≤ D) (hcop : Nat.Coprime a0 q0) :
    let g := Nat.gcd L q0
    let q0' := q0 / g
    let S := (Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ q0 ∣ r)
    let term : ℕ → ℝ := fun r =>
      let m := (a0 * r) % q0
      let k := min m (q0 - m)
      min (H : ℝ) ((q0 : ℝ) * (r : ℝ) / (2 * (k : ℝ)))
    (∑ r ∈ S, term r) ≤
      ((D / (L * q0') + 1 : ℕ) : ℝ) * ((q0' : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1)) ∧
    (∑ r ∈ S, (term r) ^ 2) ≤ 6 * (H : ℝ) * (D : ℝ) ^ 2 ∧
    (∑ r ∈ S, (term r) ^ 3) ≤ 6 * (H : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
  intro g q0' S term
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left q0 hL
  have hg_dvd_L : g ∣ L := Nat.gcd_dvd_left L q0
  have hg_dvd_q0 : g ∣ q0 := Nat.gcd_dvd_right L q0
  have hq0'_pos : 1 ≤ q0' := Nat.div_pos (Nat.le_of_dvd hq0 hg_dvd_q0) hg_pos
  have hq0'_le : q0' ≤ D := (Nat.div_le_self q0 g).trans hq0_le
  set L' := L / g
  have hL_eq : L = g * L' := (Nat.mul_div_cancel' hg_dvd_L).symm
  have hq0_eq : q0 = g * q0' := (Nat.mul_div_cancel' hg_dvd_q0).symm
  have hcop_Lq : Nat.Coprime L' q0' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_a0q : Nat.Coprime a0 q0' := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hg_dvd_q0)
  have hcop_c : Nat.Coprime (a0 * L') q0' := hcop_a0q.mul_left hcop_Lq
  -- Map `r in S` injectively to `s = r / L in Icc 1 (D / L)` with `k'(s) = min (Nat.mod (a0 * L' * s) q0') (q0' - ...)`.
  let kOf : ℕ → ℕ := fun s => min ((a0 * L' * s) % q0') (q0' - (a0 * L' * s) % q0')
  have hterm_le : ∀ r ∈ S,
      term r ≤ min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (kOf (r / L) : ℝ))) ∧
      1 ≤ kOf (r / L) ∧ kOf (r / L) ≤ q0' ∧ r / L ∈ Finset.Icc 1 (D / L) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hI, hLr, hndvd⟩
    rcases Finset.mem_Ioc.mp hI with ⟨hr_lo, hr_hi⟩
    set s := r / L
    have hr_eq : r = L * s := (Nat.mul_div_cancel' hLr).symm
    have hs1 : 1 ≤ s := by
      have : 1 ≤ r := by omega
      exact Nat.div_pos (Nat.le_of_dvd this hLr) hL
    have hs_hi : s ≤ D / L := Nat.div_le_div_right hr_hi
    have hndvd_s : ¬ q0' ∣ s := by
      intro hd
      apply hndvd
      rw [hr_eq, hL_eq, hq0_eq]
      rcases hd with ⟨t, ht⟩
      exact ⟨L' * t, by rw [ht]; ring⟩
    have hm'_pos : 0 < (a0 * L' * s) % q0' := by
      by_contra h0
      have hd : q0' ∣ a0 * L' * s := Nat.dvd_of_mod_eq_zero (by omega)
      exact hndvd_s (hcop_c.symm.dvd_of_dvd_mul_left hd)
    have hm'_lt : (a0 * L' * s) % q0' < q0' := Nat.mod_lt _ hq0'_pos
    have hk'_pos : 1 ≤ kOf s := by dsimp only [kOf]; omega
    have hk'_le : kOf s ≤ q0' := by dsimp only [kOf]; omega
    have hmod_mul : (a0 * r) % q0 = g * ((a0 * L' * s) % q0') := by
      have : a0 * r = g * (a0 * L' * s) := by rw [hr_eq, hL_eq]; ring
      rw [this, hq0_eq, Nat.mul_mod_mul_left]
    have hk_eq : min ((a0 * r) % q0) (q0 - (a0 * r) % q0) = g * kOf s := by
      rw [hmod_mul, hq0_eq, ← Nat.mul_sub_left_distrib]
      dsimp only [kOf]
      exact Nat.mul_min_mul_left g _ _
    refine ⟨?_, hk'_pos, hk'_le, Finset.mem_Icc.mpr ⟨hs1, hs_hi⟩⟩
    dsimp only [term]
    rw [hk_eq]
    apply min_le_min_left
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    have hq0_cast : (q0 : ℝ) = (g : ℝ) * (q0' : ℝ) := by exact_mod_cast hq0_eq
    have hrew : (q0 : ℝ) * (r : ℝ) / (2 * ((g * kOf s : ℕ) : ℝ)) =
        (q0' : ℝ) * (r : ℝ) / (2 * (kOf s : ℝ)) := by
      rw [hq0_cast, Nat.cast_mul]; field_simp [hg_ne]
    rw [hrew]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hr_hi) (by positivity))
      (by positivity)
  -- Reindex `S` into `S_nat = S.image (· / L) subset Icc 1 (D / L)`.
  have hinj_div : Set.InjOn (fun r => r / L) (S : Set ℕ) := by
    intro r1 hr1 r2 hr2 heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).2.1
    dsimp only at heq
    calc r1 = L * (r1 / L) := (Nat.mul_div_cancel' h1).symm
      _ = L * (r2 / L) := by rw [heq]
      _ = r2 := Nat.mul_div_cancel' h2
  -- Generic fiberwise upper bound for any `p : ℕ` (`1 <= p`).
  have hfiber : ∀ p : ℕ, (∑ r ∈ S, (term r) ^ p) ≤
      2 * ((D / (L * q0') + 1 : ℕ) : ℝ) *
        ∑ k ∈ Finset.Icc 1 q0', (min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (k : ℝ)))) ^ p := by
    intro p
    have hstep1 : (∑ r ∈ S, (term r) ^ p) ≤
        ∑ r ∈ S, (min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (kOf (r / L) : ℝ)))) ^ p := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hnn : 0 ≤ term r := le_min (by positivity) (by positivity)
      exact pow_le_pow_left₀ hnn (hterm_le r hr).1 p
    have hstep2 : (∑ r ∈ S, (min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (kOf (r / L) : ℝ)))) ^ p) =
        ∑ s ∈ S.image (fun r => r / L), (min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (kOf s : ℝ)))) ^ p := by
      rw [Finset.sum_image (fun r1 hr1 r2 hr2 heq => hinj_div hr1 hr2 heq)]
    have hmaps : ∀ s ∈ S.image (fun r => r / L), kOf s ∈ Finset.Icc 1 q0' := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
      have h := hterm_le r hr
      exact Finset.mem_Icc.mpr ⟨h.2.1, h.2.2.1⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hstep2
    have hsub_S : S.image (fun r => r / L) ⊆ Finset.Icc 1 (D / L) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
      exact (hterm_le r hr).2.2.2
    have hstep3 : (∑ k ∈ Finset.Icc 1 q0',
          ∑ s ∈ (S.image (fun r => r / L)).filter (fun s => kOf s = k),
            (min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (kOf s : ℝ)))) ^ p) ≤
        ∑ k ∈ Finset.Icc 1 q0',
          (2 * ((D / (L * q0') + 1 : ℕ) : ℝ)) *
            (min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (k : ℝ)))) ^ p := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hcongr : (∑ s ∈ (S.image (fun r => r / L)).filter (fun s => kOf s = k),
            (min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (kOf s : ℝ)))) ^ p) =
          (((S.image (fun r => r / L)).filter (fun s => kOf s = k)).card : ℝ) *
            (min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (k : ℝ)))) ^ p := by
        rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hcard : ((S.image (fun r => r / L)).filter (fun s => kOf s = k)).card ≤
          2 * (D / (L * q0') + 1) := by
        have hsubf : (S.image (fun r => r / L)).filter (fun s => kOf s = k) ⊆
            (Finset.Icc 1 (D / L)).filter (fun s => kOf s = k) :=
          Finset.filter_subset_filter _ hsub_S
        have hc := (Finset.card_le_card hsubf).trans
          (card_mul_mod_dist_eq_le (c := a0 * L') (m := q0') (S := D / L) (k := k) hq0'_pos hcop_c)
        rw [Nat.div_div_eq_div_mul] at hc
        exact hc
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg (le_min (by positivity) (by positivity)) p)
    rw [← Finset.mul_sum] at hstep3
    exact (hstep1.trans (le_of_eq hstep2)).trans hstep3
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hmult_le : ((D / (L * q0') + 1 : ℕ) : ℝ) * (q0' : ℝ) ≤ 2 * (D : ℝ) := by
    have h1 : (D / (L * q0') : ℕ) * q0' ≤ D := by
      calc (D / (L * q0')) * q0' ≤ (D / (L * q0')) * (L * q0') :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left q0' hL)
        _ ≤ D := Nat.div_mul_le_self D (L * q0')
    have h1R : ((D / (L * q0') : ℕ) : ℝ) * (q0' : ℝ) ≤ (D : ℝ) := by exact_mod_cast h1
    have h2R : (q0' : ℝ) ≤ (D : ℝ) := by exact_mod_cast hq0'_le
    push_cast; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- `p = 1`
    have h1 := hfiber 1
    simp only [pow_one] at h1
    have hsum1 : (∑ k ∈ Finset.Icc 1 q0', min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (k : ℝ)))) ≤
        ((q0' : ℝ) * (D : ℝ) / 2) * (Real.log (D : ℝ) + 1) := by
      calc (∑ k ∈ Finset.Icc 1 q0', min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (k : ℝ))))
          ≤ ∑ k ∈ Finset.Icc 1 q0', (q0' : ℝ) * (D : ℝ) / (2 * (k : ℝ)) :=
            Finset.sum_le_sum fun _ _ => min_le_right _ _
        _ = ((q0' : ℝ) * (D : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 q0', (1 : ℝ) / (k : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ((q0' : ℝ) * (D : ℝ) / 2) * (Real.log (q0' : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (harmonic_Icc_le_log hq0'_pos) (by positivity)
        _ ≤ ((q0' : ℝ) * (D : ℝ) / 2) * (Real.log (D : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left
              (by
                have hq0'_posR : (0 : ℝ) < (q0' : ℝ) := by exact_mod_cast (show 0 < q0' by omega)
                have hq0'_leR : (q0' : ℝ) ≤ (D : ℝ) := by exact_mod_cast hq0'_le
                linarith [Real.log_le_log hq0'_posR hq0'_leR])
              (by positivity)
    have hmul1 := mul_le_mul_of_nonneg_left hsum1 (show (0 : ℝ) ≤ 2 * ((D / (L * q0') + 1 : ℕ) : ℝ) by positivity)
    linarith [h1.trans hmul1]
  · -- `p = 2`
    have h2 := hfiber 2
    have hsum2 : (∑ k ∈ Finset.Icc 1 q0', (min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (k : ℝ)))) ^ 2) ≤
        3 * (H : ℝ) * ((q0' : ℝ) * (D : ℝ) / 2) := by
      have hrew : ∀ k ∈ Finset.Icc 1 q0',
          (q0' : ℝ) * (D : ℝ) / (2 * (k : ℝ)) = ((q0' : ℝ) * (D : ℝ) / 2) / (k : ℝ) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl (fun k hk => by rw [hrew k hk])]
      exact sum_min_inv_sq_le hH_pos (by positivity) q0'
    have hmul2 := mul_le_mul_of_nonneg_left hsum2 (show (0 : ℝ) ≤ 2 * ((D / (L * q0') + 1 : ℕ) : ℝ) by positivity)
    have hfinal : 2 * ((D / (L * q0') + 1 : ℕ) : ℝ) * (3 * (H : ℝ) * ((q0' : ℝ) * (D : ℝ) / 2)) ≤
        6 * (H : ℝ) * (D : ℝ) ^ 2 := by
      have hEq : 2 * ((D / (L * q0') + 1 : ℕ) : ℝ) * (3 * (H : ℝ) * ((q0' : ℝ) * (D : ℝ) / 2)) =
          3 * (H : ℝ) * (D : ℝ) * (((D / (L * q0') + 1 : ℕ) : ℝ) * (q0' : ℝ)) := by ring
      rw [hEq]
      have h1 := mul_le_mul_of_nonneg_left hmult_le (show 0 ≤ 3 * (H : ℝ) * (D : ℝ) by positivity)
      linarith
    exact (h2.trans hmul2).trans hfinal
  · -- `p = 3`
    have h3 := hfiber 3
    have hsum3 : (∑ k ∈ Finset.Icc 1 q0', (min (H : ℝ) ((q0' : ℝ) * (D : ℝ) / (2 * (k : ℝ)))) ^ 3) ≤
        3 * (H : ℝ) ^ 2 * ((q0' : ℝ) * (D : ℝ) / 2) := by
      have hrew : ∀ k ∈ Finset.Icc 1 q0',
          (q0' : ℝ) * (D : ℝ) / (2 * (k : ℝ)) = ((q0' : ℝ) * (D : ℝ) / 2) / (k : ℝ) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl (fun k hk => by rw [hrew k hk])]
      exact sum_min_inv_cube_le hH_pos (by positivity) q0'
    have hmul3 := mul_le_mul_of_nonneg_left hsum3 (show (0 : ℝ) ≤ 2 * ((D / (L * q0') + 1 : ℕ) : ℝ) by positivity)
    have hfinal : 2 * ((D / (L * q0') + 1 : ℕ) : ℝ) * (3 * (H : ℝ) ^ 2 * ((q0' : ℝ) * (D : ℝ) / 2)) ≤
        6 * (H : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
      have hEq : 2 * ((D / (L * q0') + 1 : ℕ) : ℝ) * (3 * (H : ℝ) ^ 2 * ((q0' : ℝ) * (D : ℝ) / 2)) =
          3 * (H : ℝ) ^ 2 * (D : ℝ) * (((D / (L * q0') + 1 : ℕ) : ℝ) * (q0' : ℝ)) := by ring
      rw [hEq]
      have h1 := mul_le_mul_of_nonneg_left hmult_le (show 0 ≤ 3 * (H : ℝ) ^ 2 * (D : ℝ) by positivity)
      linarith
    exact (h3.trans hmul3).trans hfinal

/-- For `gcd(a1, a2, a3, q) = 1`, the reduced denominators `q_i = q / gcd(a_i, q)` satisfy
    `lcm(q1, lcm(q2, q3)) = q`. -/
private lemma lcm_reduced_denoms_eq {a1 a2 a3 q : ℕ} (hq : 1 ≤ q)
    (hgcd : Nat.gcd a1 (Nat.gcd a2 (Nat.gcd a3 q)) = 1) :
    Nat.lcm (q / Nat.gcd a1 q) (Nat.lcm (q / Nat.gcd a2 q) (q / Nat.gcd a3 q)) = q := by
  set q1 := q / Nat.gcd a1 q
  set q2 := q / Nat.gcd a2 q
  set q3 := q / Nat.gcd a3 q
  set L := Nat.lcm q1 (Nat.lcm q2 q3)
  have hL_dvd_q : L ∣ q :=
    Nat.lcm_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a1 q))
      (Nat.lcm_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a2 q))
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a3 q)))
  have hL_pos : 1 ≤ L := by
    have hq1_pos : 1 ≤ q1 := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right a1 q)) (Nat.gcd_pos_of_pos_right a1 hq)
    have hq2_pos : 1 ≤ q2 := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right a2 q)) (Nat.gcd_pos_of_pos_right a2 hq)
    have hq3_pos : 1 ≤ q3 := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right a3 q)) (Nat.gcd_pos_of_pos_right a3 hq)
    have h23 : 1 ≤ Nat.lcm q2 q3 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  -- Show `q / L | gcd(a1, gcd(a2, gcd(a3, q))) = 1`, hence `q = L`.
  set d := q / L
  have hd_mul : L * d = q := Nat.mul_div_cancel' hL_dvd_q
  have hd_dvd_q : d ∣ q := ⟨L, by linarith⟩
  have hd_dvd_a : ∀ a : ℕ, (q / Nat.gcd a q) ∣ L → d ∣ a := by
    intro a hdiv
    rcases hdiv with ⟨t, ht⟩
    have h1 : (q / Nat.gcd a q) * (t * d) = (q / Nat.gcd a q) * Nat.gcd a q := by
      calc (q / Nat.gcd a q) * (t * d) = ((q / Nat.gcd a q) * t) * d := by ring
        _ = L * d := by rw [ht]
        _ = q := hd_mul
        _ = (q / Nat.gcd a q) * Nat.gcd a q := (Nat.div_mul_cancel (Nat.gcd_dvd_right a q)).symm
    have hpos : 0 < q / Nat.gcd a q := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right a q)) (Nat.gcd_pos_of_pos_right a hq)
    have htd : t * d = Nat.gcd a q := Nat.eq_of_mul_eq_mul_left hpos h1
    have hd_gcd : d ∣ Nat.gcd a q := ⟨t, by linarith⟩
    exact hd_gcd.trans (Nat.gcd_dvd_left a q)
  have hd1 : d ∣ a1 := hd_dvd_a a1 (Nat.dvd_lcm_left q1 _)
  have hd2 : d ∣ a2 := hd_dvd_a a2 ((Nat.dvd_lcm_left q2 q3).trans (Nat.dvd_lcm_right q1 _))
  have hd3 : d ∣ a3 := hd_dvd_a a3 ((Nat.dvd_lcm_right q2 q3).trans (Nat.dvd_lcm_right q1 _))
  have hd_dvd_1 : d ∣ 1 := by
    rw [← hgcd]
    exact Nat.dvd_gcd hd1 (Nat.dvd_gcd hd2 (Nat.dvd_gcd hd3 hd_dvd_q))
  have hd_eq : d = 1 := Nat.dvd_one.mp hd_dvd_1
  rw [hd_eq, mul_one] at hd_mul
  exact hd_mul

private lemma am_gm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  have h3 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by positivity
  linarith

private lemma fejer3_row_combine_le {H D Llog : ℝ} (hH : 1 ≤ H) (hD : 1 ≤ D) (hL : 1 ≤ Llog) :
    (2 * H + D) ^ 3 +
    3 * ((2 * H + D) ^ 2 * (7 * D ^ 2 * Llog)) +
    3 * ((2 * H + D) * (48 * H * D ^ 2 + 2 * D ^ 3 * Llog ^ 2)) +
    (192 * H ^ 2 * D ^ 2 + 4 * D ^ 4 * Llog ^ 3) ≤
    8 * H ^ 3 + 5000 * H ^ 2 * D ^ 2 * Llog + 5000 * H * D ^ 3 * Llog ^ 2 +
      5000 * D ^ 4 * Llog ^ 3 := by
  have hL2 : Llog ≤ Llog ^ 2 := by nlinarith
  have hL3 : Llog ^ 2 ≤ Llog ^ 3 := by nlinarith
  have hL13 : Llog ≤ Llog ^ 3 := hL2.trans hL3
  have h1 : H ^ 2 * D ≤ H ^ 2 * D ^ 2 * Llog := by
    have : 1 ≤ D * Llog := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ H ^ 2 * D by positivity); linarith
  have h2 : H * D ^ 2 ≤ H * D ^ 3 * Llog ^ 2 := by
    have : 1 ≤ D * Llog ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ H * D ^ 2 by positivity); linarith
  have h3 : D ^ 3 ≤ D ^ 4 * Llog ^ 3 := by
    have : 1 ≤ D * Llog ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ D ^ 3 by positivity); linarith
  have h4 : H * D ^ 3 * Llog ≤ H * D ^ 3 * Llog ^ 2 := mul_le_mul_of_nonneg_left hL2 (by positivity)
  have h5 : D ^ 4 * Llog ≤ D ^ 4 * Llog ^ 3 := mul_le_mul_of_nonneg_left hL13 (by positivity)
  have h6 : H ^ 2 * D ^ 2 ≤ H ^ 2 * D ^ 2 * Llog := by
    have := mul_le_mul_of_nonneg_left hL (show 0 ≤ H ^ 2 * D ^ 2 by positivity); linarith
  have h7 : H * D ^ 3 ≤ H * D ^ 3 * Llog ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hL.trans hL2) (show 0 ≤ H * D ^ 3 by positivity); linarith
  have h8 : D ^ 4 * Llog ^ 2 ≤ D ^ 4 * Llog ^ 3 := mul_le_mul_of_nonneg_left hL3 (by positivity)
  have hexp :
      (2 * H + D) ^ 3 +
      3 * ((2 * H + D) ^ 2 * (7 * D ^ 2 * Llog)) +
      3 * ((2 * H + D) * (48 * H * D ^ 2 + 2 * D ^ 3 * Llog ^ 2)) +
      (192 * H ^ 2 * D ^ 2 + 4 * D ^ 4 * Llog ^ 3) =
      8 * H ^ 3 + 12 * (H ^ 2 * D) + 6 * (H * D ^ 2) + D ^ 3 +
      84 * H ^ 2 * D ^ 2 * Llog + 84 * (H * D ^ 3 * Llog) + 21 * (D ^ 4 * Llog) +
      480 * (H ^ 2 * D ^ 2) + 144 * (H * D ^ 3) + 12 * H * D ^ 3 * Llog ^ 2 +
      6 * (D ^ 4 * Llog ^ 2) + 4 * D ^ 4 * Llog ^ 3 := by ring
  have hp1 : 0 ≤ H ^ 2 * D ^ 2 * Llog := by positivity
  have hp2 : 0 ≤ H * D ^ 3 * Llog ^ 2 := by positivity
  have hp3 : 0 ≤ D ^ 4 * Llog ^ 3 := by positivity
  linarith

private lemma fejer3_caseB_sum_le {H D q L ai qi : ℕ} (hH : 1 ≤ H) (hD : 1 ≤ D)
    (hq_lo : D / 2 < q) (hL : 1 ≤ L) (hqi : 1 ≤ qi) (hqi_le : qi ≤ D)
    (hcopi : Nat.Coprime ai qi) (hlcm : Nat.lcm L qi = q) (Fi : ℕ → ℝ)
    (hFi : ∀ r ∈ Finset.Ioc (D / 2) D, ¬ qi ∣ r →
      Fi r ≤ 2 * min (H : ℝ) ((qi : ℝ) * (r : ℝ) / (2 * ((min ((ai * r) % qi) (qi - (ai * r) % qi) : ℕ) : ℝ))) +
             (D : ℝ) * (Real.log (D : ℝ) + 1)) :
    (∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r), Fi r) ≤
      7 * (D : ℝ) ^ 2 * (Real.log (D : ℝ) + 1) := by
  have hq : 1 ≤ q := by omega
  set Llog : ℝ := Real.log (D : ℝ) + 1
  have hLlog_pos : 0 < Llog := by
    dsimp only [Llog]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD)]
  have hnb := (sum_nondiv_min_pow_le (H := H) (D := D) (L := L) (a0 := ai) (q0 := qi)
    hH hD hL hqi hqi_le hcopi).1
  have hLq_eq : L * (qi / Nat.gcd L qi) = q := by
    have hg_pos : 1 ≤ Nat.gcd L qi := Nat.gcd_pos_of_pos_left qi hL
    have h1 : Nat.gcd L qi * (L * (qi / Nat.gcd L qi)) = L * qi := by
      calc Nat.gcd L qi * (L * (qi / Nat.gcd L qi)) = L * (Nat.gcd L qi * (qi / Nat.gcd L qi)) := by ring
        _ = L * qi := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right L qi)]
    have h2 : Nat.gcd L qi * q = L * qi := by rw [← hlcm, Nat.gcd_mul_lcm]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans h2.symm)
  have hdiv_le : D / (L * (qi / Nat.gcd L qi)) ≤ 1 := by
    rw [hLq_eq]
    have hlt : D / q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    omega
  have hcard_S : (((Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r)).card : ℝ) ≤ (D : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Ioc (D / 2) D) (fun r => L ∣ r ∧ ¬ qi ∣ r)
    have h2 : (Finset.Ioc (D / 2) D).card ≤ D := by rw [Nat.card_Ioc]; omega
    exact_mod_cast h1.trans h2
  have hqi'_le : ((qi / Nat.gcd L qi : ℕ) : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (Nat.div_le_self qi _).trans hqi_le
  calc (∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r), Fi r)
      ≤ ∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r),
          (2 * min (H : ℝ) ((qi : ℝ) * (r : ℝ) / (2 * ((min ((ai * r) % qi) (qi - (ai * r) % qi) : ℕ) : ℝ))) +
           (D : ℝ) * Llog) :=
        Finset.sum_le_sum fun r hr => hFi r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2.2
    _ = 2 * (∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r),
            min (H : ℝ) ((qi : ℝ) * (r : ℝ) / (2 * ((min ((ai * r) % qi) (qi - (ai * r) % qi) : ℕ) : ℝ)))) +
        (((Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r)).card : ℝ) * ((D : ℝ) * Llog) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (((D / (L * (qi / Nat.gcd L qi)) + 1 : ℕ) : ℝ) *
            (((qi / Nat.gcd L qi : ℕ) : ℝ) * (D : ℝ) * Llog)) + (D : ℝ) * ((D : ℝ) * Llog) := by
        gcongr
    _ ≤ 2 * (2 * ((D : ℝ) * (D : ℝ) * Llog)) + (D : ℝ) * ((D : ℝ) * Llog) := by
        have hdivR : ((D / (L * (qi / Nat.gcd L qi)) + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.add_le_add_right hdiv_le 1
        have h1 : (((qi / Nat.gcd L qi : ℕ) : ℝ) * (D : ℝ) * Llog) ≤ (D : ℝ) * (D : ℝ) * Llog := by
          have := mul_le_mul_of_nonneg_right hqi'_le (show 0 ≤ (D : ℝ) * Llog by positivity); linarith
        have hprod : ((D / (L * (qi / Nat.gcd L qi)) + 1 : ℕ) : ℝ) * (((qi / Nat.gcd L qi : ℕ) : ℝ) * (D : ℝ) * Llog) ≤
            2 * ((D : ℝ) * (D : ℝ) * Llog) :=
          mul_le_mul hdivR h1 (by positivity) (by positivity)
        linarith
    _ ≤ 7 * (D : ℝ) ^ 2 * Llog := by
        have : 0 ≤ (D : ℝ) ^ 2 * Llog := by positivity
        linarith [sq (D : ℝ)]

private lemma fejer3_caseC_sq_le {H D L ai qi : ℕ} (hH : 1 ≤ H) (hD : 1 ≤ D)
    (hL : 1 ≤ L) (hqi : 1 ≤ qi) (hqi_le : qi ≤ D) (hcopi : Nat.Coprime ai qi) (Fi : ℕ → ℝ)
    (hFi_nn : ∀ r ∈ Finset.Ioc (D / 2) D, 0 ≤ Fi r)
    (hFi : ∀ r ∈ Finset.Ioc (D / 2) D, ¬ qi ∣ r →
      Fi r ≤ 2 * min (H : ℝ) ((qi : ℝ) * (r : ℝ) / (2 * ((min ((ai * r) % qi) (qi - (ai * r) % qi) : ℕ) : ℝ))) +
             (D : ℝ) * (Real.log (D : ℝ) + 1)) :
    (∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r), (Fi r) ^ 2) ≤
      48 * (H : ℝ) * (D : ℝ) ^ 2 + 2 * (D : ℝ) ^ 3 * (Real.log (D : ℝ) + 1) ^ 2 := by
  set Llog : ℝ := Real.log (D : ℝ) + 1
  have hnb := (sum_nondiv_min_pow_le (H := H) (D := D) (L := L) (a0 := ai) (q0 := qi)
    hH hD hL hqi hqi_le hcopi).2.1
  have hcard_S : (((Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r)).card : ℝ) ≤ (D : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Ioc (D / 2) D) (fun r => L ∣ r ∧ ¬ qi ∣ r)
    have h2 : (Finset.Ioc (D / 2) D).card ≤ D := by rw [Nat.card_Ioc]; omega
    exact_mod_cast h1.trans h2
  calc (∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r), (Fi r) ^ 2)
      ≤ ∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r),
          (8 * (min (H : ℝ) ((qi : ℝ) * (r : ℝ) / (2 * ((min ((ai * r) % qi) (qi - (ai * r) % qi) : ℕ) : ℝ)))) ^ 2 +
           2 * ((D : ℝ) * Llog) ^ 2) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have h1 := hFi r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2.2
        have h0 := hFi_nn r (Finset.mem_filter.mp hr).1
        set A := min (H : ℝ) ((qi : ℝ) * (r : ℝ) / (2 * ((min ((ai * r) % qi) (qi - (ai * r) % qi) : ℕ) : ℝ)))
        have hsq : (Fi r) ^ 2 ≤ (2 * A + (D : ℝ) * Llog) ^ 2 := pow_le_pow_left₀ h0 h1 2
        nlinarith [sq_nonneg (2 * A - (D : ℝ) * Llog)]
    _ = 8 * (∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r),
            (min (H : ℝ) ((qi : ℝ) * (r : ℝ) / (2 * ((min ((ai * r) % qi) (qi - (ai * r) % qi) : ℕ) : ℝ)))) ^ 2) +
        (((Finset.Ioc (D / 2) D).filter (fun r => L ∣ r ∧ ¬ qi ∣ r)).card : ℝ) * (2 * ((D : ℝ) * Llog) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * (6 * (H : ℝ) * (D : ℝ) ^ 2) + (D : ℝ) * (2 * ((D : ℝ) * Llog) ^ 2) := by gcongr
    _ = 48 * (H : ℝ) * (D : ℝ) ^ 2 + 2 * (D : ℝ) ^ 3 * Llog ^ 2 := by ring

private lemma fejer3_caseD_cube_le {H D ai qi : ℕ} (hH : 1 ≤ H) (hD : 1 ≤ D)
    (hqi : 1 ≤ qi) (hqi_le : qi ≤ D) (hcopi : Nat.Coprime ai qi) (Fi : ℕ → ℝ)
    (hFi_nn : ∀ r ∈ Finset.Ioc (D / 2) D, 0 ≤ Fi r)
    (hFi : ∀ r ∈ Finset.Ioc (D / 2) D, ¬ qi ∣ r →
      Fi r ≤ 2 * min (H : ℝ) ((qi : ℝ) * (r : ℝ) / (2 * ((min ((ai * r) % qi) (qi - (ai * r) % qi) : ℕ) : ℝ))) +
             (D : ℝ) * (Real.log (D : ℝ) + 1)) :
    (∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => ¬ qi ∣ r), (Fi r) ^ 3) ≤
      192 * (H : ℝ) ^ 2 * (D : ℝ) ^ 2 + 4 * (D : ℝ) ^ 4 * (Real.log (D : ℝ) + 1) ^ 3 := by
  set Llog : ℝ := Real.log (D : ℝ) + 1
  have hLlog_pos : 0 < Llog := by
    dsimp only [Llog]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD)]
  have hnb := (sum_nondiv_min_pow_le (H := H) (D := D) (L := 1) (a0 := ai) (q0 := qi)
    hH hD le_rfl hqi hqi_le hcopi).2.2
  have hfilt_eq : (Finset.Ioc (D / 2) D).filter (fun r => 1 ∣ r ∧ ¬ qi ∣ r) =
      (Finset.Ioc (D / 2) D).filter (fun r => ¬ qi ∣ r) := by
    ext r; simp
  rw [hfilt_eq] at hnb
  have hcard_S : (((Finset.Ioc (D / 2) D).filter (fun r => ¬ qi ∣ r)).card : ℝ) ≤ (D : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Ioc (D / 2) D) (fun r => ¬ qi ∣ r)
    have h2 : (Finset.Ioc (D / 2) D).card ≤ D := by rw [Nat.card_Ioc]; omega
    exact_mod_cast h1.trans h2
  calc (∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => ¬ qi ∣ r), (Fi r) ^ 3)
      ≤ ∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => ¬ qi ∣ r),
          (32 * (min (H : ℝ) ((qi : ℝ) * (r : ℝ) / (2 * ((min ((ai * r) % qi) (qi - (ai * r) % qi) : ℕ) : ℝ)))) ^ 3 +
           4 * ((D : ℝ) * Llog) ^ 3) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have h1 := hFi r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2
        have h0 := hFi_nn r (Finset.mem_filter.mp hr).1
        set A := min (H : ℝ) ((qi : ℝ) * (r : ℝ) / (2 * ((min ((ai * r) % qi) (qi - (ai * r) % qi) : ℕ) : ℝ)))
        have hA_nn : 0 ≤ A := le_min (by positivity) (by positivity)
        have hB_nn : 0 ≤ (D : ℝ) * Llog := by positivity
        have hcu : (Fi r) ^ 3 ≤ (2 * A + (D : ℝ) * Llog) ^ 3 := pow_le_pow_left₀ h0 h1 3
        have h3 : (2 * A + (D : ℝ) * Llog) ^ 3 ≤ 4 * ((2 * A) ^ 3 + ((D : ℝ) * Llog) ^ 3) := by
          have : 0 ≤ 3 * (2 * A + (D : ℝ) * Llog) * (2 * A - (D : ℝ) * Llog) ^ 2 := by positivity
          linarith
        linarith
    _ = 32 * (∑ r ∈ (Finset.Ioc (D / 2) D).filter (fun r => ¬ qi ∣ r),
            (min (H : ℝ) ((qi : ℝ) * (r : ℝ) / (2 * ((min ((ai * r) % qi) (qi - (ai * r) % qi) : ℕ) : ℝ)))) ^ 3) +
        (((Finset.Ioc (D / 2) D).filter (fun r => ¬ qi ∣ r)).card : ℝ) * (4 * ((D : ℝ) * Llog) ^ 3) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 32 * (6 * (H : ℝ) ^ 2 * (D : ℝ) ^ 2) + (D : ℝ) * (4 * ((D : ℝ) * Llog) ^ 3) := by gcongr
    _ = 192 * (H : ℝ) ^ 2 * (D : ℝ) ^ 2 + 4 * (D : ℝ) ^ 4 * Llog ^ 3 := by ring

/-- Row-sum bound for the 3D Fejer kernel over dyadic primitive rational triples `D/2 < r <= D`. -/
theorem sum_fejer3_dyadic_prim_le {H D q : ℕ} (hH : 1 ≤ H) (hD : 1 ≤ D)
    (hq_lo : D / 2 < q) (hq_hi : q ≤ D)
    {a : ℕ × ℕ × ℕ} (ha : a ∈ primModTriples q) :
    (∑ r ∈ Finset.Ioc (D / 2) D,
      ∑ b ∈ primModTriples r,
        fejer3 H ((a.1 : ℝ) / (q : ℝ) - (b.1 : ℝ) / (r : ℝ),
                  (a.2.1 : ℝ) / (q : ℝ) - (b.2.1 : ℝ) / (r : ℝ),
                  (a.2.2 : ℝ) / (q : ℝ) - (b.2.2 : ℝ) / (r : ℝ))) ≤
      8 * (H : ℝ) ^ 3 +
      5000 * (H : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log (D : ℝ) + 1) +
      5000 * (H : ℝ) * (D : ℝ) ^ 3 * (Real.log (D : ℝ) + 1) ^ 2 +
      5000 * (D : ℝ) ^ 4 * (Real.log (D : ℝ) + 1) ^ 3 := by
  have hq : 1 ≤ q := by omega
  have hgcd : Nat.gcd a.1 (Nat.gcd a.2.1 (Nat.gcd a.2.2 q)) = 1 :=
    (mem_primModTriples.mp ha).2.2.2
  set g1 := Nat.gcd a.1 q; set a1' := a.1 / g1; set q1 := q / g1
  set g2 := Nat.gcd a.2.1 q; set a2' := a.2.1 / g2; set q2 := q / g2
  set g3 := Nat.gcd a.2.2 q; set a3' := a.2.2 / g3; set q3 := q / g3
  have hq1 : 1 ≤ q1 := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hq)
  have hq2 : 1 ≤ q2 := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hq)
  have hq3 : 1 ≤ q3 := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hq)
  have hq1_le : q1 ≤ D := (Nat.div_le_self q g1).trans hq_hi
  have hq2_le : q2 ≤ D := (Nat.div_le_self q g2).trans hq_hi
  have hq3_le : q3 ≤ D := (Nat.div_le_self q g3).trans hq_hi
  have hcop1 : Nat.Coprime a1' q1 := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hq)
  have hcop2 : Nat.Coprime a2' q2 := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hq)
  have hcop3 : Nat.Coprime a3' q3 := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hq)
  have hlcm_all : Nat.lcm q1 (Nat.lcm q2 q3) = q := lcm_reduced_denoms_eq hq hgcd
  have hfrac1 : (a.1 : ℝ) / (q : ℝ) = (a1' : ℝ) / (q1 : ℝ) := by
    have h1 : (a.1 : ℝ) = (g1 : ℝ) * (a1' : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a.1 q)).symm
    have h2 : (q : ℝ) = (g1 : ℝ) * (q1 : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right a.1 q)).symm
    have hg_ne : (g1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right a.1 hq).ne'
    rw [h1, h2]; field_simp [hg_ne]
  have hfrac2 : (a.2.1 : ℝ) / (q : ℝ) = (a2' : ℝ) / (q2 : ℝ) := by
    have h1 : (a.2.1 : ℝ) = (g2 : ℝ) * (a2' : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a.2.1 q)).symm
    have h2 : (q : ℝ) = (g2 : ℝ) * (q2 : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right a.2.1 q)).symm
    have hg_ne : (g2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right a.2.1 hq).ne'
    rw [h1, h2]; field_simp [hg_ne]
  have hfrac3 : (a.2.2 : ℝ) / (q : ℝ) = (a3' : ℝ) / (q3 : ℝ) := by
    have h1 : (a.2.2 : ℝ) = (g3 : ℝ) * (a3' : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a.2.2 q)).symm
    have h2 : (q : ℝ) = (g3 : ℝ) * (q3 : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right a.2.2 q)).symm
    have hg_ne : (g3 : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right a.2.2 hq).ne'
    rw [h1, h2]; field_simp [hg_ne]
  -- Define the 1D coordinate sums `F1, F2, F3`.
  let F1 : ℕ → ℝ := fun r => ∑ b ∈ Finset.range r, fejer1 H ((a1' : ℝ) / (q1 : ℝ) - (b : ℝ) / (r : ℝ))
  let F2 : ℕ → ℝ := fun r => ∑ b ∈ Finset.range r, fejer1 H ((a2' : ℝ) / (q2 : ℝ) - (b : ℝ) / (r : ℝ))
  let F3 : ℕ → ℝ := fun r => ∑ b ∈ Finset.range r, fejer1 H ((a3' : ℝ) / (q3 : ℝ) - (b : ℝ) / (r : ℝ))
  have hF_nn : ∀ r, 0 ≤ F1 r ∧ 0 ≤ F2 r ∧ 0 ≤ F3 r := fun r =>
    ⟨Finset.sum_nonneg fun _ _ => fejer1_nonneg _ _,
     Finset.sum_nonneg fun _ _ => fejer1_nonneg _ _,
     Finset.sum_nonneg fun _ _ => fejer1_nonneg _ _⟩
  have hprod_le : (∑ r ∈ Finset.Ioc (D / 2) D,
      ∑ b ∈ primModTriples r,
        fejer3 H ((a.1 : ℝ) / (q : ℝ) - (b.1 : ℝ) / (r : ℝ),
                  (a.2.1 : ℝ) / (q : ℝ) - (b.2.1 : ℝ) / (r : ℝ),
                  (a.2.2 : ℝ) / (q : ℝ) - (b.2.2 : ℝ) / (r : ℝ))) ≤
      ∑ r ∈ Finset.Ioc (D / 2) D, F1 r * F2 r * F3 r := by
    refine Finset.sum_le_sum fun r _ => ?_
    have hsub : primModTriples r ⊆ Finset.range r ×ˢ (Finset.range r ×ˢ Finset.range r) := by
      intro b hb
      rcases mem_primModTriples.mp hb with ⟨h1, h2, h3, _⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr h2, Finset.mem_range.mpr h3⟩⟩
    calc (∑ b ∈ primModTriples r,
            fejer3 H ((a.1 : ℝ) / (q : ℝ) - (b.1 : ℝ) / (r : ℝ),
                      (a.2.1 : ℝ) / (q : ℝ) - (b.2.1 : ℝ) / (r : ℝ),
                      (a.2.2 : ℝ) / (q : ℝ) - (b.2.2 : ℝ) / (r : ℝ)))
        ≤ ∑ b ∈ Finset.range r ×ˢ (Finset.range r ×ˢ Finset.range r),
            fejer3 H ((a.1 : ℝ) / (q : ℝ) - (b.1 : ℝ) / (r : ℝ),
                      (a.2.1 : ℝ) / (q : ℝ) - (b.2.1 : ℝ) / (r : ℝ),
                      (a.2.2 : ℝ) / (q : ℝ) - (b.2.2 : ℝ) / (r : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => fejer3_nonneg _ _)
      _ = F1 r * F2 r * F3 r := by
          unfold fejer3
          rw [hfrac1, hfrac2, hfrac3]
          dsimp only [F1, F2, F3]
          rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b3 _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  set Llog : ℝ := Real.log (D : ℝ) + 1
  have hLlog_ge1 : 1 ≤ Llog := by
    dsimp only [Llog]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD)]
  have hLlog_pos : 0 < Llog := by linarith
  have hF_triv : ∀ r ∈ Finset.Ioc (D / 2) D,
      F1 r ≤ 2 * (H : ℝ) + (D : ℝ) ∧ F2 r ≤ 2 * (H : ℝ) + (D : ℝ) ∧ F3 r ≤ 2 * (H : ℝ) + (D : ℝ) := by
    intro r hr
    rcases Finset.mem_Ioc.mp hr with ⟨hr_lo, hr_hi⟩
    have hr1 : 1 ≤ r := by omega
    have hrD : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hr_hi
    refine ⟨(sum_fejer1_mod_le hH hr1 _).trans (by linarith),
            (sum_fejer1_mod_le hH hr1 _).trans (by linarith),
            (sum_fejer1_mod_le hH hr1 _).trans (by linarith)⟩
  -- Nondiv pointwise bounds for `F1, F2, F3`.
  have hF1_nd : ∀ r ∈ Finset.Ioc (D / 2) D, ¬ q1 ∣ r →
      F1 r ≤ 2 * min (H : ℝ) ((q1 : ℝ) * (r : ℝ) / (2 * ((min ((a1' * r) % q1) (q1 - (a1' * r) % q1) : ℕ) : ℝ))) +
             (D : ℝ) * Llog := by
    intro r hr hnd
    rcases Finset.mem_Ioc.mp hr with ⟨hr_lo, hr_hi⟩
    have hr1 : 1 ≤ r := by omega
    have h1 := sum_fejer1_mod_nondiv_le hH hq1 hr1 hcop1 hnd
    have hlog_le : (r : ℝ) * (Real.log (r : ℝ) + 1) ≤ (D : ℝ) * Llog := by
      dsimp only [Llog]
      have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hr_leR : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hr_hi
      exact mul_le_mul hr_leR
        (by linarith [Real.log_le_log hr_posR hr_leR])
        (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1)]) (by positivity)
    linarith
  have hF2_nd : ∀ r ∈ Finset.Ioc (D / 2) D, ¬ q2 ∣ r →
      F2 r ≤ 2 * min (H : ℝ) ((q2 : ℝ) * (r : ℝ) / (2 * ((min ((a2' * r) % q2) (q2 - (a2' * r) % q2) : ℕ) : ℝ))) +
             (D : ℝ) * Llog := by
    intro r hr hnd
    rcases Finset.mem_Ioc.mp hr with ⟨hr_lo, hr_hi⟩
    have hr1 : 1 ≤ r := by omega
    have h1 := sum_fejer1_mod_nondiv_le hH hq2 hr1 hcop2 hnd
    have hlog_le : (r : ℝ) * (Real.log (r : ℝ) + 1) ≤ (D : ℝ) * Llog := by
      dsimp only [Llog]
      have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hr_leR : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hr_hi
      exact mul_le_mul hr_leR
        (by linarith [Real.log_le_log hr_posR hr_leR])
        (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1)]) (by positivity)
    linarith
  have hF3_nd : ∀ r ∈ Finset.Ioc (D / 2) D, ¬ q3 ∣ r →
      F3 r ≤ 2 * min (H : ℝ) ((q3 : ℝ) * (r : ℝ) / (2 * ((min ((a3' * r) % q3) (q3 - (a3' * r) % q3) : ℕ) : ℝ))) +
             (D : ℝ) * Llog := by
    intro r hr hnd
    rcases Finset.mem_Ioc.mp hr with ⟨hr_lo, hr_hi⟩
    have hr1 : 1 ≤ r := by omega
    have h1 := sum_fejer1_mod_nondiv_le hH hq3 hr1 hcop3 hnd
    have hlog_le : (r : ℝ) * (Real.log (r : ℝ) + 1) ≤ (D : ℝ) * Llog := by
      dsimp only [Llog]
      have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hr_leR : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hr_hi
      exact mul_le_mul hr_leR
        (by linarith [Real.log_le_log hr_posR hr_leR])
        (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1)]) (by positivity)
    linarith
  -- Split `Ioc (D/2) D` into the 8 divisibility cases by bounding each `r` by the sum of indicators.
  let I := Finset.Ioc (D / 2) D
  let S_A := I.filter (fun r => q1 ∣ r ∧ q2 ∣ r ∧ q3 ∣ r)
  let S_B1 := I.filter (fun r => ¬ q1 ∣ r ∧ q2 ∣ r ∧ q3 ∣ r)
  let S_B2 := I.filter (fun r => q1 ∣ r ∧ ¬ q2 ∣ r ∧ q3 ∣ r)
  let S_B3 := I.filter (fun r => q1 ∣ r ∧ q2 ∣ r ∧ ¬ q3 ∣ r)
  let S_C1 := I.filter (fun r => q1 ∣ r ∧ ¬ q2 ∣ r ∧ ¬ q3 ∣ r)
  let S_C2 := I.filter (fun r => ¬ q1 ∣ r ∧ q2 ∣ r ∧ ¬ q3 ∣ r)
  let S_C3 := I.filter (fun r => ¬ q1 ∣ r ∧ ¬ q2 ∣ r ∧ q3 ∣ r)
  let S_D := I.filter (fun r => ¬ q1 ∣ r ∧ ¬ q2 ∣ r ∧ ¬ q3 ∣ r)
  have h8 : (∑ r ∈ I, F1 r * F2 r * F3 r) ≤
      (∑ r ∈ S_A, F1 r * F2 r * F3 r) +
      (∑ r ∈ S_B1, F1 r * F2 r * F3 r) + (∑ r ∈ S_B2, F1 r * F2 r * F3 r) + (∑ r ∈ S_B3, F1 r * F2 r * F3 r) +
      (∑ r ∈ S_C1, F1 r * F2 r * F3 r) + (∑ r ∈ S_C2, F1 r * F2 r * F3 r) + (∑ r ∈ S_C3, F1 r * F2 r * F3 r) +
      (∑ r ∈ S_D, F1 r * F2 r * F3 r) := by
    simp only [S_A, S_B1, S_B2, S_B3, S_C1, S_C2, S_C3, S_D, Finset.sum_filter]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have hnn : 0 ≤ F1 r * F2 r * F3 r := mul_nonneg (mul_nonneg (hF_nn r).1 (hF_nn r).2.1) (hF_nn r).2.2
    by_cases h1 : q1 ∣ r <;> by_cases h2 : q2 ∣ r <;> by_cases h3 : q3 ∣ r <;> simp [h1, h2, h3]
  -- Bound Case A (`S_A subset {q}`):
  have hA_le : (∑ r ∈ S_A, F1 r * F2 r * F3 r) ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 3 := by
    have hsubA : S_A ⊆ {q} := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hI, h1, h2, h3⟩
      rcases Finset.mem_Ioc.mp hI with ⟨hr_lo, hr_hi⟩
      have hq_dvd_r : q ∣ r := by
        rw [← hlcm_all]; exact Nat.lcm_dvd h1 (Nat.lcm_dvd h2 h3)
      rcases hq_dvd_r with ⟨t, ht⟩
      have ht1 : t = 1 := by
        have h2q : D < 2 * q := by omega
        by_contra hne
        by_cases ht0 : t = 0
        · rw [ht0, mul_zero] at ht; omega
        · have ht2 : 2 ≤ t := by omega
          have : 2 * q ≤ q * t := by nlinarith
          omega
      rw [Finset.mem_singleton, ht, ht1, mul_one]
    have hcardA : S_A.card ≤ 1 := (Finset.card_le_card hsubA).trans (by simp)
    calc (∑ r ∈ S_A, F1 r * F2 r * F3 r)
        ≤ ∑ _r ∈ S_A, (2 * (H : ℝ) + (D : ℝ)) ^ 3 := Finset.sum_le_sum fun r hr => by
            have htr := hF_triv r (Finset.mem_filter.mp hr).1
            have hnn := hF_nn r
            have h12 : F1 r * F2 r ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 := by
              rw [sq]; exact mul_le_mul htr.1 htr.2.1 hnn.2.1 (by positivity)
            have h123 : F1 r * F2 r * F3 r ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 * (2 * (H : ℝ) + (D : ℝ)) :=
              mul_le_mul h12 htr.2.2 hnn.2.2 (by positivity)
            linarith [show (2 * (H : ℝ) + (D : ℝ)) ^ 2 * (2 * (H : ℝ) + (D : ℝ)) = (2 * (H : ℝ) + (D : ℝ)) ^ 3 by ring]
      _ = (S_A.card : ℝ) * (2 * (H : ℝ) + (D : ℝ)) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (2 * (H : ℝ) + (D : ℝ)) ^ 3 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardA) (by positivity)
      _ = (2 * (H : ℝ) + (D : ℝ)) ^ 3 := one_mul _
  -- Bound Cases B1, B2, B3:
  have hB1_le : (∑ r ∈ S_B1, F1 r * F2 r * F3 r) ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 * (7 * (D : ℝ) ^ 2 * Llog) := by
    have hL23_pos : 1 ≤ Nat.lcm q2 q3 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hlcm1 : Nat.lcm (Nat.lcm q2 q3) q1 = q := by rw [Nat.lcm_comm]; exact hlcm_all
    have hsub : S_B1 ⊆ I.filter (fun r => Nat.lcm q2 q3 ∣ r ∧ ¬ q1 ∣ r) := fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨hI, h1, h2, h3⟩
      exact Finset.mem_filter.mpr ⟨hI, Nat.lcm_dvd h2 h3, h1⟩
    calc (∑ r ∈ S_B1, F1 r * F2 r * F3 r)
        ≤ ∑ r ∈ S_B1, (2 * (H : ℝ) + (D : ℝ)) ^ 2 * F1 r := Finset.sum_le_sum fun r hr => by
            have htr := hF_triv r (Finset.mem_filter.mp hr).1
            have hnn := hF_nn r
            have h23 : F2 r * F3 r ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 := by
              rw [sq]; exact mul_le_mul htr.2.1 htr.2.2 hnn.2.2 (by positivity)
            calc F1 r * F2 r * F3 r = (F2 r * F3 r) * F1 r := by ring
              _ ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 * F1 r := mul_le_mul_of_nonneg_right h23 hnn.1
      _ = (2 * (H : ℝ) + (D : ℝ)) ^ 2 * ∑ r ∈ S_B1, F1 r := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 *
            ∑ r ∈ I.filter (fun r => Nat.lcm q2 q3 ∣ r ∧ ¬ q1 ∣ r), F1 r :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => (hF_nn r).1)) (by positivity)
      _ ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 * (7 * (D : ℝ) ^ 2 * Llog) :=
          mul_le_mul_of_nonneg_left (fejer3_caseB_sum_le hH hD hq_lo hL23_pos hq1 hq1_le hcop1 hlcm1 F1 hF1_nd) (by positivity)
  have hB2_le : (∑ r ∈ S_B2, F1 r * F2 r * F3 r) ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 * (7 * (D : ℝ) ^ 2 * Llog) := by
    have hL13_pos : 1 ≤ Nat.lcm q1 q3 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hlcm2 : Nat.lcm (Nat.lcm q1 q3) q2 = q := by
      calc Nat.lcm (Nat.lcm q1 q3) q2 = Nat.lcm q1 (Nat.lcm q3 q2) := Nat.lcm_assoc q1 q3 q2
        _ = Nat.lcm q1 (Nat.lcm q2 q3) := by rw [Nat.lcm_comm q3 q2]
        _ = q := hlcm_all
    have hsub : S_B2 ⊆ I.filter (fun r => Nat.lcm q1 q3 ∣ r ∧ ¬ q2 ∣ r) := fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨hI, h1, h2, h3⟩
      exact Finset.mem_filter.mpr ⟨hI, Nat.lcm_dvd h1 h3, h2⟩
    calc (∑ r ∈ S_B2, F1 r * F2 r * F3 r)
        ≤ ∑ r ∈ S_B2, (2 * (H : ℝ) + (D : ℝ)) ^ 2 * F2 r := Finset.sum_le_sum fun r hr => by
            have htr := hF_triv r (Finset.mem_filter.mp hr).1
            have hnn := hF_nn r
            have h13 : F1 r * F3 r ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 := by
              rw [sq]; exact mul_le_mul htr.1 htr.2.2 hnn.2.2 (by positivity)
            calc F1 r * F2 r * F3 r = (F1 r * F3 r) * F2 r := by ring
              _ ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 * F2 r := mul_le_mul_of_nonneg_right h13 hnn.2.1
      _ = (2 * (H : ℝ) + (D : ℝ)) ^ 2 * ∑ r ∈ S_B2, F2 r := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 *
            ∑ r ∈ I.filter (fun r => Nat.lcm q1 q3 ∣ r ∧ ¬ q2 ∣ r), F2 r :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => (hF_nn r).2.1)) (by positivity)
      _ ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 * (7 * (D : ℝ) ^ 2 * Llog) :=
          mul_le_mul_of_nonneg_left (fejer3_caseB_sum_le hH hD hq_lo hL13_pos hq2 hq2_le hcop2 hlcm2 F2 hF2_nd) (by positivity)
  have hB3_le : (∑ r ∈ S_B3, F1 r * F2 r * F3 r) ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 * (7 * (D : ℝ) ^ 2 * Llog) := by
    have hL12_pos : 1 ≤ Nat.lcm q1 q2 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hlcm3 : Nat.lcm (Nat.lcm q1 q2) q3 = q := by rw [Nat.lcm_assoc]; exact hlcm_all
    have hsub : S_B3 ⊆ I.filter (fun r => Nat.lcm q1 q2 ∣ r ∧ ¬ q3 ∣ r) := fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨hI, h1, h2, h3⟩
      exact Finset.mem_filter.mpr ⟨hI, Nat.lcm_dvd h1 h2, h3⟩
    calc (∑ r ∈ S_B3, F1 r * F2 r * F3 r)
        ≤ ∑ r ∈ S_B3, (2 * (H : ℝ) + (D : ℝ)) ^ 2 * F3 r := Finset.sum_le_sum fun r hr => by
            have htr := hF_triv r (Finset.mem_filter.mp hr).1
            have hnn := hF_nn r
            have h12 : F1 r * F2 r ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 := by
              rw [sq]; exact mul_le_mul htr.1 htr.2.1 hnn.2.1 (by positivity)
            exact mul_le_mul_of_nonneg_right h12 hnn.2.2
      _ = (2 * (H : ℝ) + (D : ℝ)) ^ 2 * ∑ r ∈ S_B3, F3 r := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 *
            ∑ r ∈ I.filter (fun r => Nat.lcm q1 q2 ∣ r ∧ ¬ q3 ∣ r), F3 r :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => (hF_nn r).2.2)) (by positivity)
      _ ≤ (2 * (H : ℝ) + (D : ℝ)) ^ 2 * (7 * (D : ℝ) ^ 2 * Llog) :=
          mul_le_mul_of_nonneg_left (fejer3_caseB_sum_le hH hD hq_lo hL12_pos hq3 hq3_le hcop3 hlcm3 F3 hF3_nd) (by positivity)
  -- Bound Cases C1, C2, C3 via AM-GM `x * y <= (x^2 + y^2) / 2`:
  have hC_bound : ∀ (SC : Finset ℕ) (Fa Fb Fc : ℕ → ℝ) (qa ab qb ac qc : ℕ),
      1 ≤ qa → 1 ≤ qb → qb ≤ D → Nat.Coprime ab qb → 1 ≤ qc → qc ≤ D → Nat.Coprime ac qc →
      (∀ r ∈ SC, r ∈ I ∧ qa ∣ r ∧ ¬ qb ∣ r ∧ ¬ qc ∣ r) →
      (∀ r ∈ I, 0 ≤ Fb r ∧ 0 ≤ Fc r) →
      (∀ r ∈ I, Fa r ≤ 2 * (H : ℝ) + (D : ℝ)) →
      (∀ r ∈ I, ¬ qb ∣ r → Fb r ≤ 2 * min (H : ℝ) ((qb : ℝ) * (r : ℝ) / (2 * ((min ((ab * r) % qb) (qb - (ab * r) % qb) : ℕ) : ℝ))) + (D : ℝ) * Llog) →
      (∀ r ∈ I, ¬ qc ∣ r → Fc r ≤ 2 * min (H : ℝ) ((qc : ℝ) * (r : ℝ) / (2 * ((min ((ac * r) % qc) (qc - (ac * r) % qc) : ℕ) : ℝ))) + (D : ℝ) * Llog) →
      (∑ r ∈ SC, Fa r * Fb r * Fc r) ≤
        (2 * (H : ℝ) + (D : ℝ)) * (48 * (H : ℝ) * (D : ℝ) ^ 2 + 2 * (D : ℝ) ^ 3 * Llog ^ 2) := by
    intro SC Fa Fb Fc qa ab qb ac qc hqa hqb hqb_le hcopb hqc hqc_le hcopc hSC hnn hFa hFb hFc
    have hsub_b : SC ⊆ I.filter (fun r => qa ∣ r ∧ ¬ qb ∣ r) := fun r hr => by
      have h := hSC r hr; exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.1⟩
    have hsub_c : SC ⊆ I.filter (fun r => qa ∣ r ∧ ¬ qc ∣ r) := fun r hr => by
      have h := hSC r hr; exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.2⟩
    have hSb := fejer3_caseC_sq_le hH hD hqa hqb hqb_le hcopb Fb (fun r hr => (hnn r hr).1) hFb
    have hSc := fejer3_caseC_sq_le hH hD hqa hqc hqc_le hcopc Fc (fun r hr => (hnn r hr).2) hFc
    calc (∑ r ∈ SC, Fa r * Fb r * Fc r)
        ≤ ∑ r ∈ SC, (2 * (H : ℝ) + (D : ℝ)) * (((Fb r) ^ 2 + (Fc r) ^ 2) / 2) := Finset.sum_le_sum fun r hr => by
            have hI := (hSC r hr).1
            have hbc : Fb r * Fc r ≤ ((Fb r) ^ 2 + (Fc r) ^ 2) / 2 := by
              have := sq_nonneg (Fb r - Fc r); linarith
            have hbc_nn : 0 ≤ Fb r * Fc r := mul_nonneg (hnn r hI).1 (hnn r hI).2
            calc Fa r * Fb r * Fc r = Fa r * (Fb r * Fc r) := by ring
              _ ≤ (2 * (H : ℝ) + (D : ℝ)) * (((Fb r) ^ 2 + (Fc r) ^ 2) / 2) :=
                mul_le_mul (hFa r hI) hbc hbc_nn (by positivity)
      _ = ((2 * (H : ℝ) + (D : ℝ)) / 2) * ((∑ r ∈ SC, (Fb r) ^ 2) + (∑ r ∈ SC, (Fc r) ^ 2)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ((2 * (H : ℝ) + (D : ℝ)) / 2) *
            ((48 * (H : ℝ) * (D : ℝ) ^ 2 + 2 * (D : ℝ) ^ 3 * Llog ^ 2) +
             (48 * (H : ℝ) * (D : ℝ) ^ 2 + 2 * (D : ℝ) ^ 3 * Llog ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub_b (fun _ _ _ => sq_nonneg _)).trans hSb)
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub_c (fun _ _ _ => sq_nonneg _)).trans hSc)
      _ = (2 * (H : ℝ) + (D : ℝ)) * (48 * (H : ℝ) * (D : ℝ) ^ 2 + 2 * (D : ℝ) ^ 3 * Llog ^ 2) := by ring
  have hC1_le : (∑ r ∈ S_C1, F1 r * F2 r * F3 r) ≤
      (2 * (H : ℝ) + (D : ℝ)) * (48 * (H : ℝ) * (D : ℝ) ^ 2 + 2 * (D : ℝ) ^ 3 * Llog ^ 2) :=
    hC_bound S_C1 F1 F2 F3 q1 a2' q2 a3' q3 hq1 hq2 hq2_le hcop2 hq3 hq3_le hcop3
      (fun r hr => by rcases Finset.mem_filter.mp hr with ⟨hI, h1, h2, h3⟩; exact ⟨hI, h1, h2, h3⟩)
      (fun r _ => ⟨(hF_nn r).2.1, (hF_nn r).2.2⟩) (fun r hr => (hF_triv r hr).1) hF2_nd hF3_nd
  have hC2_le : (∑ r ∈ S_C2, F1 r * F2 r * F3 r) ≤
      (2 * (H : ℝ) + (D : ℝ)) * (48 * (H : ℝ) * (D : ℝ) ^ 2 + 2 * (D : ℝ) ^ 3 * Llog ^ 2) := by
    have hrew : (∑ r ∈ S_C2, F1 r * F2 r * F3 r) = ∑ r ∈ S_C2, F2 r * F1 r * F3 r :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    exact hC_bound S_C2 F2 F1 F3 q2 a1' q1 a3' q3 hq2 hq1 hq1_le hcop1 hq3 hq3_le hcop3
      (fun r hr => by rcases Finset.mem_filter.mp hr with ⟨hI, h1, h2, h3⟩; exact ⟨hI, h2, h1, h3⟩)
      (fun r _ => ⟨(hF_nn r).1, (hF_nn r).2.2⟩) (fun r hr => (hF_triv r hr).2.1) hF1_nd hF3_nd
  have hC3_le : (∑ r ∈ S_C3, F1 r * F2 r * F3 r) ≤
      (2 * (H : ℝ) + (D : ℝ)) * (48 * (H : ℝ) * (D : ℝ) ^ 2 + 2 * (D : ℝ) ^ 3 * Llog ^ 2) := by
    have hrew : (∑ r ∈ S_C3, F1 r * F2 r * F3 r) = ∑ r ∈ S_C3, F3 r * F1 r * F2 r :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    exact hC_bound S_C3 F3 F1 F2 q3 a1' q1 a2' q2 hq3 hq1 hq1_le hcop1 hq2 hq2_le hcop2
      (fun r hr => by rcases Finset.mem_filter.mp hr with ⟨hI, h1, h2, h3⟩; exact ⟨hI, h3, h1, h2⟩)
      (fun r _ => ⟨(hF_nn r).1, (hF_nn r).2.1⟩) (fun r hr => (hF_triv r hr).2.2) hF1_nd hF2_nd
  -- Bound Case D via 3-variable AM-GM `x*y*z <= (x^3 + y^3 + z^3)/3`:
  have hD_le : (∑ r ∈ S_D, F1 r * F2 r * F3 r) ≤
      192 * (H : ℝ) ^ 2 * (D : ℝ) ^ 2 + 4 * (D : ℝ) ^ 4 * Llog ^ 3 := by
    have hsub1 : S_D ⊆ I.filter (fun r => ¬ q1 ∣ r) := fun r hr =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
    have hsub2 : S_D ⊆ I.filter (fun r => ¬ q2 ∣ r) := fun r hr =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.2.1⟩
    have hsub3 : S_D ⊆ I.filter (fun r => ¬ q3 ∣ r) := fun r hr =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.2.2⟩
    have hD1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun r _ _ => pow_nonneg (hF_nn r).1 3)).trans
      (fejer3_caseD_cube_le hH hD hq1 hq1_le hcop1 F1 (fun r _ => (hF_nn r).1) hF1_nd)
    have hD2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun r _ _ => pow_nonneg (hF_nn r).2.1 3)).trans
      (fejer3_caseD_cube_le hH hD hq2 hq2_le hcop2 F2 (fun r _ => (hF_nn r).2.1) hF2_nd)
    have hD3 := (Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun r _ _ => pow_nonneg (hF_nn r).2.2 3)).trans
      (fejer3_caseD_cube_le hH hD hq3 hq3_le hcop3 F3 (fun r _ => (hF_nn r).2.2) hF3_nd)
    calc (∑ r ∈ S_D, F1 r * F2 r * F3 r)
        ≤ ∑ r ∈ S_D, ((F1 r) ^ 3 + (F2 r) ^ 3 + (F3 r) ^ 3) / 3 :=
          Finset.sum_le_sum fun r _ => am_gm_three (hF_nn r).1 (hF_nn r).2.1 (hF_nn r).2.2
      _ = ((∑ r ∈ S_D, (F1 r) ^ 3) + (∑ r ∈ S_D, (F2 r) ^ 3) + (∑ r ∈ S_D, (F3 r) ^ 3)) / 3 := by
          simp only [← Finset.sum_div, ← Finset.sum_add_distrib]
      _ ≤ 192 * (H : ℝ) ^ 2 * (D : ℝ) ^ 2 + 4 * (D : ℝ) ^ 4 * Llog ^ 3 := by linarith
  -- Combine all 8 bounds cleanly.
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hcomb := fejer3_row_combine_le hH_ge1 hD_ge1 hLlog_ge1
  have htot := hprod_le.trans h8
  linarith

/-! ## Section 4: Sharp Dyadic 3D Rational Large Sieve Theorem -/

/-- **Sharp Dyadic 3D Rational Large Sieve (`large_sieve_3d_rational_dyadic`)**:
    For any `C subset [x0, x0 + h) x [y0, y0 + h) x [z0, z0 + h)` (`h >= 1`) and `D >= 1`:
      `sum_{D/2 < q <= D} sum_{a in primModTriples q} ||trigPoly3 C c (a/q)||^2`
        `<= 200000 * (h^3 + h^2 * D^2 * (log D + 1) + h * D^3 * (log D + 1)^2 + D^4 * (log D + 1)^3)`
           `* sum_{n in C} ||c n||^2`. -/
theorem large_sieve_3d_rational_dyadic {h D : ℕ} (hh : 1 ≤ h) (hD : 1 ≤ D)
    (C : Finset Vec3Z) (c : Vec3Z → ℂ) (x0 y0 z0 : ℤ)
    (hC : ∀ n ∈ C, x0 ≤ n.1 ∧ n.1 < x0 + (h : ℤ) ∧
                   y0 ≤ n.2.1 ∧ n.2.1 < y0 + (h : ℤ) ∧
                   z0 ≤ n.2.2 ∧ n.2.2 < z0 + (h : ℤ)) :
    (∑ q ∈ Finset.Ioc (D / 2) D,
      ∑ a ∈ primModTriples q,
        ‖trigPoly3 C c ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2) ≤
      200000 * ((h : ℝ) ^ 3 +
        (h : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log (D : ℝ) + 1) +
        (h : ℝ) * (D : ℝ) ^ 3 * (Real.log (D : ℝ) + 1) ^ 2 +
        (D : ℝ) ^ 4 * (Real.log (D : ℝ) + 1) ^ 3) *
      ∑ n ∈ C, ‖c n‖ ^ 2 := by
  -- Translate `C` to `C0 subset [0, h)^3` preserving `||trigPoly3||` and `||c||^2`.
  let shift : Vec3Z → Vec3Z := fun n => (n.1 - x0, n.2.1 - y0, n.2.2 - z0)
  let unshift : Vec3Z → Vec3Z := fun m => (m.1 + x0, m.2.1 + y0, m.2.2 + z0)
  let C0 : Finset Vec3Z := C.image shift
  let c0 : Vec3Z → ℂ := fun m => c (unshift m)
  have hC0 : ∀ m ∈ C0, 0 ≤ m.1 ∧ m.1 < (h : ℤ) ∧
      0 ≤ m.2.1 ∧ m.2.1 < (h : ℤ) ∧ 0 ≤ m.2.2 ∧ m.2.2 < (h : ℤ) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    have h := hC n hn
    dsimp only [shift]; omega
  have hshift_inj : Set.InjOn shift (C : Set Vec3Z) := by
    intro n1 _ n2 _ heq
    dsimp only [shift] at heq
    ext <;> simp only [Prod.mk.injEq] at heq <;> omega
  have hnorm_trig : ∀ u : ℝ × ℝ × ℝ, ‖trigPoly3 C c u‖ = ‖trigPoly3 C0 c0 u‖ := by
    intro u
    have hfac : trigPoly3 C c u =
        eChar (u.1 * (x0 : ℝ) + u.2.1 * (y0 : ℝ) + u.2.2 * (z0 : ℝ)) * trigPoly3 C0 c0 u := by
      unfold trigPoly3
      rw [Finset.mul_sum]
      dsimp only [C0]
      rw [Finset.sum_image (fun n1 hn1 n2 hn2 heq => hshift_inj hn1 hn2 heq)]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hun : unshift (shift n) = n := by dsimp only [unshift, shift]; ext <;> ring
      dsimp only [c0]
      rw [hun]
      have harg : u.1 * (n.1 : ℝ) + u.2.1 * (n.2.1 : ℝ) + u.2.2 * (n.2.2 : ℝ) =
          (u.1 * (x0 : ℝ) + u.2.1 * (y0 : ℝ) + u.2.2 * (z0 : ℝ)) +
          (u.1 * ((shift n).1 : ℝ) + u.2.1 * ((shift n).2.1 : ℝ) + u.2.2 * ((shift n).2.2 : ℝ)) := by
        dsimp only [shift]; push_cast; ring
      rw [harg, eChar_add]; ring
    rw [hfac, norm_mul, norm_eChar, one_mul]
  have hL2_eq : (∑ m ∈ C0, ‖c0 m‖ ^ 2) = ∑ n ∈ C, ‖c n‖ ^ 2 := by
    dsimp only [C0]
    rw [Finset.sum_image (fun n1 hn1 n2 hn2 heq => hshift_inj hn1 hn2 heq)]
    refine Finset.sum_congr rfl fun n _ => by
      dsimp only [c0]
      have hun : unshift (shift n) = n := by dsimp only [unshift, shift]; ext <;> ring
      rw [hun]
  -- Build the injective point set `A subset R^3` for `(q, a)` with `q in Ioc (D/2) D, a in primModTriples q`.
  let idxSet : Finset (Σ _ : ℕ, ℕ × ℕ × ℕ) := (Finset.Ioc (D / 2) D).sigma primModTriples
  let pt : (Σ _ : ℕ, ℕ × ℕ × ℕ) → ℝ × ℝ × ℝ :=
    fun p => ((p.2.1 : ℝ) / (p.1 : ℝ), (p.2.2.1 : ℝ) / (p.1 : ℝ), (p.2.2.2 : ℝ) / (p.1 : ℝ))
  have hpt_inj : Set.InjOn pt (idxSet : Set (Σ _ : ℕ, ℕ × ℕ × ℕ)) := by
    intro p1 hp1 p2 hp2 heq
    have hm1 := Finset.mem_sigma.mp (Finset.mem_coe.mp hp1)
    have hm2 := Finset.mem_sigma.mp (Finset.mem_coe.mp hp2)
    have hq1 : 1 ≤ p1.1 := by have := (Finset.mem_Ioc.mp hm1.1).1; omega
    have hq2 : 1 ≤ p2.1 := by have := (Finset.mem_Ioc.mp hm2.1).1; omega
    have h1 := mem_primModTriples.mp hm1.2
    have h2 := mem_primModTriples.mp hm2.2
    simp only [pt, Prod.mk.injEq] at heq
    have hq1_ne : (p1.1 : ℝ) ≠ 0 := by exact_mod_cast (show p1.1 ≠ 0 by omega)
    have hq2_ne : (p2.1 : ℝ) ≠ 0 := by exact_mod_cast (show p2.1 ≠ 0 by omega)
    have hc1 : p1.2.1 * p2.1 = p2.2.1 * p1.1 := by
      have : (p1.2.1 : ℝ) * (p2.1 : ℝ) = (p2.2.1 : ℝ) * (p1.1 : ℝ) := by
        have := heq.1; field_simp [hq1_ne, hq2_ne] at this; linarith
      exact_mod_cast this
    have hc2 : p1.2.2.1 * p2.1 = p2.2.2.1 * p1.1 := by
      have : (p1.2.2.1 : ℝ) * (p2.1 : ℝ) = (p2.2.2.1 : ℝ) * (p1.1 : ℝ) := by
        have := heq.2.1; field_simp [hq1_ne, hq2_ne] at this; linarith
      exact_mod_cast this
    have hc3 : p1.2.2.2 * p2.1 = p2.2.2.2 * p1.1 := by
      have : (p1.2.2.2 : ℝ) * (p2.1 : ℝ) = (p2.2.2.2 : ℝ) * (p1.1 : ℝ) := by
        have := heq.2.2; field_simp [hq1_ne, hq2_ne] at this; linarith
      exact_mod_cast this
    -- `p1.1 | p2.1` and `p2.1 | p1.1` from `gcd(a1, a2, a3, q) = 1`.
    have hdvd12 : p1.1 ∣ p2.1 := by
      have hda1 : p1.1 ∣ p1.2.1 * p2.1 := ⟨p2.2.1, by linarith⟩
      have hda2 : p1.1 ∣ p1.2.2.1 * p2.1 := ⟨p2.2.2.1, by linarith⟩
      have hda3 : p1.1 ∣ p1.2.2.2 * p2.1 := ⟨p2.2.2.2, by linarith⟩
      have hda4 : p1.1 ∣ p1.1 * p2.1 := ⟨p2.1, rfl⟩
      have hdg := Nat.dvd_gcd hda1 (Nat.dvd_gcd hda2 (Nat.dvd_gcd hda3 hda4))
      rw [Nat.gcd_mul_right, Nat.gcd_mul_right, Nat.gcd_mul_right, h1.2.2.2, one_mul] at hdg
      exact hdg
    have hdvd21 : p2.1 ∣ p1.1 := by
      have hda1 : p2.1 ∣ p2.2.1 * p1.1 := ⟨p1.2.1, by linarith⟩
      have hda2 : p2.1 ∣ p2.2.2.1 * p1.1 := ⟨p1.2.2.1, by linarith⟩
      have hda3 : p2.1 ∣ p2.2.2.2 * p1.1 := ⟨p1.2.2.2, by linarith⟩
      have hda4 : p2.1 ∣ p2.1 * p1.1 := ⟨p1.1, rfl⟩
      have hdg := Nat.dvd_gcd hda1 (Nat.dvd_gcd hda2 (Nat.dvd_gcd hda3 hda4))
      rw [Nat.gcd_mul_right, Nat.gcd_mul_right, Nat.gcd_mul_right, h2.2.2.2, one_mul] at hdg
      exact hdg
    have hq_eq : p1.1 = p2.1 := Nat.dvd_antisymm hdvd12 hdvd21
    have hp1_pos : 0 < p1.1 := by omega
    rw [hq_eq] at hc1 hc2 hc3
    have ha1 : p1.2.1 = p2.2.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p2.1) hc1
    have ha2 : p1.2.2.1 = p2.2.2.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p2.1) hc2
    have ha3 : p1.2.2.2 = p2.2.2.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p2.1) hc3
    rcases p1 with ⟨q1', x1, y1, z1⟩
    rcases p2 with ⟨q2', x2, y2, z2⟩
    simp only at hq_eq ha1 ha2 ha3
    subst hq_eq ha1 ha2 ha3; rfl
  let A : Finset (ℝ × ℝ × ℝ) := idxSet.image pt
  set M : ℝ := 25000 * ((h : ℝ) ^ 3 +
      (h : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log (D : ℝ) + 1) +
      (h : ℝ) * (D : ℝ) ^ 3 * (Real.log (D : ℝ) + 1) ^ 2 +
      (D : ℝ) ^ 4 * (Real.log (D : ℝ) + 1) ^ 3)
  have hM_nn : 0 ≤ M := by
    have hlog_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
    dsimp only [M]; positivity
  have hrow : ∀ u ∈ A, (∑ v ∈ A, fejer3 (2 * h) (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)) ≤ M := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    have hpm := Finset.mem_sigma.mp hp
    rcases Finset.mem_Ioc.mp hpm.1 with ⟨hq_lo, hq_hi⟩
    dsimp only [A]
    rw [Finset.sum_image (fun p1 hp1 p2 hp2 heq => hpt_inj hp1 hp2 heq)]
    rw [Finset.sum_sigma]
    have hbound := sum_fejer3_dyadic_prim_le (H := 2 * h) (D := D) (q := p.1)
      (by omega) hD hq_lo hq_hi hpm.2
    have hlog_nn : 0 ≤ Real.log (D : ℝ) + 1 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD)]
    have hcast2h : ((2 * h : ℕ) : ℝ) = 2 * (h : ℝ) := by push_cast; ring
    rw [hcast2h] at hbound
    dsimp only [M]
    nlinarith [show 0 ≤ (h : ℝ) ^ 3 by positivity,
               show 0 ≤ (h : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log (D : ℝ) + 1) by positivity,
               show 0 ≤ (h : ℝ) * (D : ℝ) ^ 3 * (Real.log (D : ℝ) + 1) ^ 2 by positivity,
               show 0 ≤ (D : ℝ) ^ 4 * (Real.log (D : ℝ) + 1) ^ 3 by positivity]
  have hls := fejer3_dual_large_sieve hh C0 c0 hC0 A hM_nn hrow
  have hlhs_eq : (∑ q ∈ Finset.Ioc (D / 2) D,
      ∑ a ∈ primModTriples q,
        ‖trigPoly3 C c ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2) =
      ∑ u ∈ A, ‖trigPoly3 C0 c0 u‖ ^ 2 := by
    dsimp only [A]
    rw [Finset.sum_image (fun p1 hp1 p2 hp2 heq => hpt_inj hp1 hp2 heq), Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hnorm_trig]
  rw [hlhs_eq, ← hL2_eq]
  have h8M : 8 * M = 200000 * ((h : ℝ) ^ 3 +
      (h : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log (D : ℝ) + 1) +
      (h : ℝ) * (D : ℝ) ^ 3 * (Real.log (D : ℝ) + 1) ^ 2 +
      (D : ℝ) ^ 4 * (Real.log (D : ℝ) + 1) ^ 3) := by dsimp only [M]; ring
  rw [← h8M]
  exact hls

end

end HeathBrown2001
