import Mathlib
import Main
import Conjectures.Goldbach.KcTargetThm111WeightedSup.BoxAssembly

/-!
# Karalis-Cleveland Theorem 1.11 (Weighted Sup-over-Intervals L¹ Bound)

Proves `Conjectures.Goldbach.KcTargetThm111WeightedSup` by combining:
1. An elementary sum-swap bound for intervals near the ends (`min(y_a, N - x_a) ≤ H_cut := N L^(-D)`),
   using `#{a ∈ Fam | a ∣ m} ≤ (2 L)^k` and `∑_{n ≤ M} 1 / √n ≤ 2 √M`,
2. Boundary trimming of interior intervals (`H_a > H_cut`) to `[⌈max(x_a, H_cut)⌉, ⌊min(y_a, N - H_cut)⌋]`,
3. `O(log L)` dyadic shells `N / 2^(r+1) < H_a ≤ N / 2^r`, each bounded by
   `KcThm111.cor106_ii_subset_abs_sum_box` with `M_L = ⌈N / 2^r⌉, M_R = N` (left end) or
   `M_L = N, M_R = ⌈N / 2^r⌉` (right end), canceling `√(N · H_a)` cleanly up to `√4 = 2`.
-/

noncomputable section

namespace KcThm111

open Finset Filter Topology KcThm16 KcThm16.MinRed KcThm16.TypeI KcThm18
open scoped BigOperators Classical

/-! ### Section 1: Elementary helpers (`Sval`, `1 / √n`, divisor count, dyadic shells) -/

/-- Telescoping bound: if every element of `S` is `≥ m + 2` (`m ≥ 1`), then
`∏ p ∈ S, (p - 1) / (p - 2) ≤ (S.card + m) / m`. -/
private lemma prod_ratio_finset_le : ∀ (n : ℕ) (S : Finset ℕ) (m : ℕ),
    1 ≤ m → S.card = n → (∀ p ∈ S, m + 2 ≤ p) →
    (∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ ((n : ℝ) + (m : ℝ)) / (m : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro S m hm hcard _
    rw [Finset.card_eq_zero.mp hcard, Finset.prod_empty]
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [Nat.cast_zero, zero_add, div_self hm0.ne']
  | succ k ih =>
    intro S m hm hcard hmin
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set p₀ := S.min' hne
    have hp₀_mem : p₀ ∈ S := S.min'_mem hne
    have hp₀_ge : m + 2 ≤ p₀ := hmin p₀ hp₀_mem
    have hrest_card : (S.erase p₀).card = k := by rw [Finset.card_erase_of_mem hp₀_mem]; omega
    have hrest_min : ∀ p ∈ S.erase p₀, (m + 1) + 2 ≤ p := by
      intro p hp
      have hne_p : p ≠ p₀ := (Finset.mem_erase.mp hp).1
      have hle_p : p₀ ≤ p := S.min'_le p (Finset.mem_erase.mp hp).2
      omega
    have hih := ih (S.erase p₀) (m + 1) (by omega) hrest_card hrest_min
    have hfirst : ((p₀ : ℝ) - 1) / ((p₀ : ℝ) - 2) ≤ ((m : ℝ) + 1) / (m : ℝ) := by
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hp0 : (0 : ℝ) < (p₀ : ℝ) - 2 := by
        have : ((m + 2 : ℕ) : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀_ge
        push_cast at this; linarith
      rw [div_le_div_iff₀ hp0 hm0]
      have : ((m + 2 : ℕ) : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀_ge
      push_cast at this; nlinarith
    have hrest_nn : 0 ≤ ∏ p ∈ S.erase p₀, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have := hrest_min p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      exact div_nonneg (by linarith) (by linarith)
    have hmul_eq : (((m : ℝ) + 1) / (m : ℝ)) * (((k : ℝ) + ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)) =
        (((k + 1 : ℕ) : ℝ) + (m : ℝ)) / (m : ℝ) := by
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hm0, hm1]; ring
    rw [← Finset.mul_prod_erase S _ hp₀_mem]
    calc (((p₀ : ℝ) - 1) / ((p₀ : ℝ) - 2)) * ∏ p ∈ S.erase p₀, ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ (((m : ℝ) + 1) / (m : ℝ)) * (((k : ℝ) + ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul hfirst hih hrest_nn (by positivity)
      _ = (((k + 1 : ℕ) : ℝ) + (m : ℝ)) / (m : ℝ) := hmul_eq

/-- Polynomial-in-`log N` upper bound on the singular series `Sval N ≤ 2 * (2 * log N + 1)`. -/
private lemma Sval_le_poly_log {N : ℕ} (hN : 3 ≤ N) :
    KcThm16.Sval N ≤ 2 * (2 * Real.log (N : ℝ) + 1) := by
  unfold KcThm16.Sval
  have hC2_le : (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 1 := by
    have hprod_le : ∀ s : Finset ℕ,
        (∏ p ∈ s, if Nat.Prime p ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 1 := fun s =>
      Finset.prod_le_one₀ (fun p _ => by
        split_ifs with h
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
          have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
          linarith
        · exact zero_le_one)
        (fun p _ => by
        split_ifs with h
        · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
          linarith
        · exact le_rfl)
    by_cases hm : Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1)
    · exact le_of_tendsto hm.hasProd (Filter.Eventually.of_forall hprod_le)
    · rw [tprod_eq_one_of_not_multipliable hm]
  set S_odd := N.primeFactors.filter (fun p => 2 < p)
  have hprod_eq : (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
      ∏ p ∈ S_odd, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [Finset.prod_filter]
  have hSodd_le : (∏ p ∈ S_odd, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (S_odd.card : ℝ) + 1 := by
    have h := prod_ratio_finset_le S_odd.card S_odd 1 le_rfl rfl (fun p hp => by
      have := (Finset.mem_filter.mp hp).2; omega)
    simpa only [Nat.cast_one, div_one] using h
  have hcard_le : (S_odd.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hsub : S_odd.card ≤ N.primeFactors.card := Finset.card_filter_le _ _
    exact (by exact_mod_cast hsub : (S_odd.card : ℝ) ≤ (N.primeFactors.card : ℝ)).trans
      (KcThm16.primeFactors_card_le_two_log hN)
  have hprod_nn : 0 ≤ ∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    refine Finset.prod_nonneg fun p _ => ?_
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      exact div_nonneg (by linarith) (by linarith)
    · exact zero_le_one
  have hprod_bd : (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤
      2 * Real.log (N : ℝ) + 1 := by rw [hprod_eq]; linarith
  calc 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
      ≤ 2 * 1 * (2 * Real.log (N : ℝ) + 1) := by
        refine mul_le_mul (by linarith) hprod_bd hprod_nn (by norm_num)
    _ = 2 * (2 * Real.log (N : ℝ) + 1) := by ring

/-- Upper bound `Sa N a ≤ 2 ^ (k + 1) * (2 * log N + 1)` for `a` coprime to even `N` with `k` prime factors. -/
private lemma Sa_le_poly_log {N a k : ℕ} (hN : 3 ≤ N) (hEven : Even N)
    (hcop : Nat.Coprime a N) (hcard : a.primeFactors.card = k) :
    KcThm16.Sa N a ≤ (2 : ℝ) ^ (k + 1) * (2 * Real.log (N : ℝ) + 1) := by
  unfold KcThm16.Sa
  have hS_le : KcThm16.Sval N ≤ 2 * (2 * Real.log (N : ℝ) + 1) := Sval_le_poly_log hN
  have hS_nn : 0 ≤ KcThm16.Sval N := by linarith [KcThm16.Sval_ge_half N]
  have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
  have hprod_le : (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (2 : ℝ) ^ k := by
    calc ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ ∏ _p ∈ a.primeFactors, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
          · have hpr := Nat.prime_of_mem_primeFactors hp
            have hne2 : p ≠ 2 := fun h2 => by
              subst h2; have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h2N
              rw [hcop.gcd_eq_one] at this; omega
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
            exact div_nonneg (by linarith) (by linarith)
          · have hpr := Nat.prime_of_mem_primeFactors hp
            have hne2 : p ≠ 2 := fun h2 => by
              subst h2; have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h2N
              rw [hcop.gcd_eq_one] at this; omega
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
            rw [div_le_iff₀ (by linarith)]; linarith
      _ = (2 : ℝ) ^ a.primeFactors.card := by simp
      _ = (2 : ℝ) ^ k := by rw [hcard]
  have hprod_nn : 0 ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := fun h2 => by
      subst h2; have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h2N
      rw [hcop.gcd_eq_one] at this; omega
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
    exact div_nonneg (by linarith) (by linarith)
  calc KcThm16.Sval N * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ (2 * (2 * Real.log (N : ℝ) + 1)) * (2 : ℝ) ^ k :=
        mul_le_mul hS_le hprod_le hprod_nn (by positivity)
    _ = (2 : ℝ) ^ (k + 1) * (2 * Real.log (N : ℝ) + 1) := by rw [pow_succ']; ring

/-- Elementary telescoping bound `∑_{n=1}^M 1 / √n ≤ 2 √M`. -/
private lemma sum_inv_sqrt_le (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, 1 / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsq : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1
      rw [div_le_iff₀ hsq]
      have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt hm1.le
      have hprod : 2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 1 := by
        have hnn : 0 ≤ 2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
        have hsq_le : (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
            (2 * (m : ℝ) + 1) ^ 2 := by
          have hL : (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 =
              4 * (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hm1.le]; ring
          rw [hL]; push_cast; nlinarith
        nlinarith [sq_nonneg (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) - (2 * (m : ℝ) + 1))]
      push_cast at hsq1 hprod ⊢
      linarith
    linarith

/-- For `1 ≤ m ≤ N` and `3 ≤ N`, the number of prime factors of `m` is at most `2 * log N`. -/
private lemma primeFactors_card_le_two_log_of_le {m N : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (hN : 3 ≤ N) :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  by_cases hm3 : 3 ≤ m
  · exact (KcThm16.primeFactors_card_le_two_log hm3).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmN))
        (by norm_num))
  · have hcard1 : m.primeFactors.card ≤ 1 := by
      have hm2 : m = 1 ∨ m = 2 := by omega
      rcases hm2 with rfl | rfl
      · simp
      · rw [Nat.prime_two.primeFactors]; simp
    have hL1 : 1 < Real.log (N : ℝ) := MinRed.one_lt_log_of_three_le hN
    have : (m.primeFactors.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
    linarith

/-- At most `(2 * log N)^k` elements of `Fam` divide any `m ∈ [1, N]`. -/
private lemma card_fam_dvd_le {N k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : KcThm16.Family N k lam B θ₂) (hB : 0 < B) (hN : 3 ≤ N)
    {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ((((Finset.Icc 1 N).filter (KcThm16.InA N k lam)).filter (fun a => a ∣ m)).card : ℝ) ≤
      (2 * Real.log (N : ℝ)) ^ k := by
  set Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcThm16.markSet N k lam i) (KcThm16.markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hF hB hN hij
  set Boxes := Fintype.piFinset (fun _ : Fin k => m.primeFactors)
  have hsub : Fam.filter (fun a => a ∣ m) ⊆ Boxes.image (fun f : Fin k → ℕ => ∏ i : Fin k, f i) := by
    intro a ha
    have haFam := (Finset.mem_filter.mp ha).1
    have haDvd := (Finset.mem_filter.mp ha).2
    have hInA := (Finset.mem_filter.mp haFam).2
    obtain ⟨f, hf, hprod⟩ := (MinRed.inA_iff_prod hdisj a).mp hInA
    refine Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr fun i => ?_, hprod.symm⟩
    have hfi_pr : (f i).Prime := (MinRed.mem_markSet.mp (hf i)).2.1
    have hfi_dvd : f i ∣ m := dvd_trans (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) (hprod ▸ haDvd)
    exact Nat.mem_primeFactors.mpr ⟨hfi_pr, hfi_dvd, by omega⟩
  have hcard_nat : (Fam.filter (fun a => a ∣ m)).card ≤ m.primeFactors.card ^ k := by
    calc (Fam.filter (fun a => a ∣ m)).card
        ≤ (Boxes.image (fun f : Fin k → ℕ => ∏ i : Fin k, f i)).card := Finset.card_le_card hsub
      _ ≤ Boxes.card := Finset.card_image_le
      _ = ∏ _i : Fin k, m.primeFactors.card := Fintype.card_piFinset _
      _ = m.primeFactors.card ^ k := by simp
  calc ((Fam.filter (fun a => a ∣ m)).card : ℝ)
      ≤ ((m.primeFactors.card ^ k : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = (m.primeFactors.card : ℝ) ^ k := by push_cast; rfl
    _ ≤ (2 * Real.log (N : ℝ)) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (primeFactors_card_le_two_log_of_le hm1 hmN hN) k

/-- Elementary dyadic shell existence: if `N / 2^R < H ≤ N`, there is `r < R` with
`N / 2^(r+1) < H ≤ N / 2^r`. -/
private lemma exists_dyadic_shell {N H : ℝ} (hN : 0 < N) :
    ∀ R : ℕ, N / (2 : ℝ) ^ R < H → H ≤ N →
      ∃ r < R, N / (2 : ℝ) ^ (r + 1) < H ∧ H ≤ N / (2 : ℝ) ^ r := by
  intro R
  induction R with
  | zero =>
    intro hlt hle; simp at hlt; linarith
  | succ m ih =>
    intro hlt hle
    by_cases hmid : H ≤ N / (2 : ℝ) ^ m
    · exact ⟨m, Nat.lt_succ_self m, hlt, hmid⟩
    · obtain ⟨r, hr, h1, h2⟩ := ih (lt_of_not_ge hmid) hle
      exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩

/-! ### Section 2: Elementary near-endpoint weighted `R_a` sum bounds -/

/-- Left-end elementary weighted bound: if every `a ∈ S ⊆ Fam` has `0 < y a ≤ H_cut < N`, then
`∑ a ∈ S, R_a(x a, y a) / √(N * y a) ≤ 2 * (2 * L)^k * L^2 * √(H_cut / N)`. -/
private lemma small_left_R_sum_le {N k : ℕ} {lam : ℕ → ℝ} {B θ₂ H_cut : ℝ}
    (hF : KcThm16.Family N k lam B θ₂) (hB : 0 < B) (hN : 3 ≤ N)
    (hH_pos : 0 < H_cut) (hH_lt : H_cut < (N : ℝ))
    {S : Finset ℕ} (hS : S ⊆ (Finset.Icc 1 N).filter (KcThm16.InA N k lam))
    (x y : ℕ → ℝ) (hy : ∀ a ∈ S, 0 < y a ∧ y a ≤ H_cut) :
    let L := Real.log (N : ℝ)
    let R := fun (a : ℕ) (x₀ y₀ : ℝ) =>
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ y₀ ∧
        a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
        Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
    ∑ a ∈ S, R a (x a) (y a) / Real.sqrt ((N : ℝ) * y a) ≤
      2 * (2 * L) ^ k * L ^ 2 * Real.sqrt (H_cut / (N : ℝ)) := by
  dsimp only
  set L := Real.log (N : ℝ)
  set M := ⌊H_cut⌋₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hM_le : (M : ℝ) ≤ H_cut := Nat.floor_le hH_pos.le
  have hM_ltN : M < N := by exact_mod_cast lt_of_le_of_lt hM_le hH_lt
  have hper_a : ∀ a ∈ S,
      (∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x a ≤ (p : ℝ) ∧ (p : ℝ) ≤ y a ∧
          a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
          Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) / Real.sqrt ((N : ℝ) * y a) ≤
        (L ^ 2 / Real.sqrt (N : ℝ)) *
          ∑ p ∈ Finset.Icc 1 M, if a ∣ (N - p) then 1 / Real.sqrt (p : ℝ) else 0 := by
    intro a ha
    have ⟨hya0, hyaH⟩ := hy a ha
    rw [Finset.sum_div, Finset.mul_sum]
    set Sp := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x a ≤ (p : ℝ) ∧ (p : ℝ) ≤ y a ∧
      a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
    have hsub : Sp ⊆ Finset.Icc 1 M := fun p hp => by
      have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hpy := (Finset.mem_filter.mp hp).2.2.2.1
      exact Finset.mem_Icc.mpr ⟨hp1, Nat.le_floor (hpy.trans hyaH)⟩
    calc ∑ p ∈ Sp, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) / Real.sqrt ((N : ℝ) * y a)
        ≤ ∑ p ∈ Sp, (L ^ 2 / Real.sqrt (N : ℝ)) *
            (if a ∣ (N - p) then 1 / Real.sqrt (p : ℝ) else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          have hpf := (Finset.mem_filter.mp hp).2
          rw [if_pos hpf.2.2.2.1]
          have hlogp : Real.log (p : ℝ) ≤ L :=
            Real.log_le_log (by exact_mod_cast hpI.1) (by exact_mod_cast hpI.2)
          have hlogp0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpI.1)
          have hq_pr : Nat.Prime ((N - p) / a) := hpf.2.2.2.2
          have hlogq : Real.log (((N - p) / a : ℕ) : ℝ) ≤ L :=
            Real.log_le_log (by exact_mod_cast hq_pr.pos)
              (by exact_mod_cast ((Nat.div_le_self (N - p) a).trans (Nat.sub_le N p)))
          have hlogq0 : 0 ≤ Real.log (((N - p) / a : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hq_pr.one_le)
          have hnum : Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤ L ^ 2 := by
            rw [sq]; exact mul_le_mul hlogp hlogq hlogq0 hLpos.le
          have hden : Real.sqrt ((N : ℝ) * (p : ℝ)) ≤ Real.sqrt ((N : ℝ) * y a) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpf.2.2.1 hNpos.le)
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpI.1
          calc Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) / Real.sqrt ((N : ℝ) * y a)
              ≤ L ^ 2 / Real.sqrt ((N : ℝ) * (p : ℝ)) :=
                div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr (by positivity)) hden
            _ = (L ^ 2 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (p : ℝ)) := by
                rw [Real.sqrt_mul hNpos.le]; ring
      _ ≤ ∑ p ∈ Finset.Icc 1 M, (L ^ 2 / Real.sqrt (N : ℝ)) *
            (if a ∣ (N - p) then 1 / Real.sqrt (p : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by split_ifs <;> positivity
  calc ∑ a ∈ S, _
      ≤ ∑ a ∈ S, (L ^ 2 / Real.sqrt (N : ℝ)) *
          ∑ p ∈ Finset.Icc 1 M, if a ∣ (N - p) then 1 / Real.sqrt (p : ℝ) else 0 :=
        Finset.sum_le_sum hper_a
    _ = (L ^ 2 / Real.sqrt (N : ℝ)) *
          ∑ p ∈ Finset.Icc 1 M, ∑ a ∈ S, if a ∣ (N - p) then 1 / Real.sqrt (p : ℝ) else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (L ^ 2 / Real.sqrt (N : ℝ)) *
          ∑ p ∈ Finset.Icc 1 M, ((S.filter (fun a => a ∣ (N - p))).card : ℝ) *
            (1 / Real.sqrt (p : ℝ)) := by
        congr 1; refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L ^ 2 / Real.sqrt (N : ℝ)) *
          ∑ p ∈ Finset.Icc 1 M, (2 * L) ^ k * (1 / Real.sqrt (p : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
        have hpI := Finset.mem_Icc.mp hp
        have hsub_f : S.filter (fun a => a ∣ (N - p)) ⊆
            ((Finset.Icc 1 N).filter (KcThm16.InA N k lam)).filter (fun a => a ∣ (N - p)) :=
          Finset.filter_subset_filter _ hS
        have hcard := (by exact_mod_cast Finset.card_le_card hsub_f :
            ((S.filter (fun a => a ∣ (N - p))).card : ℝ) ≤ _).trans
          (card_fam_dvd_le hF hB hN (by omega : 1 ≤ N - p) (Nat.sub_le N p))
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (L ^ 2 / Real.sqrt (N : ℝ)) * ((2 * L) ^ k * ∑ p ∈ Finset.Icc 1 M, 1 / Real.sqrt (p : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (L ^ 2 / Real.sqrt (N : ℝ)) * ((2 * L) ^ k * (2 * Real.sqrt (M : ℝ))) := by
        gcongr; exact sum_inv_sqrt_le M
    _ ≤ (L ^ 2 / Real.sqrt (N : ℝ)) * ((2 * L) ^ k * (2 * Real.sqrt H_cut)) := by gcongr
    _ = 2 * (2 * L) ^ k * L ^ 2 * Real.sqrt (H_cut / (N : ℝ)) := by
        rw [Real.sqrt_div hH_pos.le]; ring

/-- Right-end elementary weighted bound: if every `a ∈ S ⊆ Fam` has `0 < N - x a ≤ H_cut < N`,
then `∑ a ∈ S, R_a(x a, y a) / √(N * (N - x a)) ≤ 2 * (2 * L)^k * L^2 * √(H_cut / N)`. -/
private lemma small_right_R_sum_le {N k : ℕ} {lam : ℕ → ℝ} {B θ₂ H_cut : ℝ}
    (hF : KcThm16.Family N k lam B θ₂) (hB : 0 < B) (hN : 3 ≤ N)
    (hH_pos : 0 < H_cut) (hH_lt : H_cut < (N : ℝ))
    {S : Finset ℕ} (hS : S ⊆ (Finset.Icc 1 N).filter (KcThm16.InA N k lam))
    (x y : ℕ → ℝ) (hx : ∀ a ∈ S, 0 < (N : ℝ) - x a ∧ (N : ℝ) - x a ≤ H_cut) :
    let L := Real.log (N : ℝ)
    let R := fun (a : ℕ) (x₀ y₀ : ℝ) =>
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ y₀ ∧
        a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
        Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
    ∑ a ∈ S, R a (x a) (y a) / Real.sqrt ((N : ℝ) * ((N : ℝ) - x a)) ≤
      2 * (2 * L) ^ k * L ^ 2 * Real.sqrt (H_cut / (N : ℝ)) := by
  dsimp only
  set L := Real.log (N : ℝ)
  set M := ⌊H_cut⌋₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hM_le : (M : ℝ) ≤ H_cut := Nat.floor_le hH_pos.le
  have hM_ltN : M < N := by exact_mod_cast lt_of_le_of_lt hM_le hH_lt
  have hper_a : ∀ a ∈ S,
      (∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x a ≤ (p : ℝ) ∧ (p : ℝ) ≤ y a ∧
          a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
          Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) / Real.sqrt ((N : ℝ) * ((N : ℝ) - x a)) ≤
        (L ^ 2 / Real.sqrt (N : ℝ)) *
          ∑ n ∈ Finset.Icc 1 M, if a ∣ n then 1 / Real.sqrt (n : ℝ) else 0 := by
    intro a ha
    have ⟨hxa0, hxaH⟩ := hx a ha
    rw [Finset.sum_div, Finset.mul_sum]
    set Sp := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x a ≤ (p : ℝ) ∧ (p : ℝ) ≤ y a ∧
      a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
    have hstep1 : ∑ p ∈ Sp, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) /
          Real.sqrt ((N : ℝ) * ((N : ℝ) - x a)) ≤
        ∑ p ∈ Sp, (L ^ 2 / Real.sqrt (N : ℝ)) *
          (if a ∣ (N - p) then 1 / Real.sqrt ((N - p : ℕ) : ℝ) else 0) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hpf := (Finset.mem_filter.mp hp).2
      rw [if_pos hpf.2.2.2.1]
      have hq_pr : Nat.Prime ((N - p) / a) := hpf.2.2.2.2
      have hNp_pos : 1 ≤ N - p := by
        by_contra h0
        have hzero : N - p = 0 := by omega
        rw [hzero, Nat.zero_div] at hq_pr
        exact hq_pr.ne_zero rfl
      have hlogp : Real.log (p : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast hpI.1) (by exact_mod_cast hpI.2)
      have hlogp0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpI.1)
      have hlogq : Real.log (((N - p) / a : ℕ) : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast hq_pr.pos)
          (by exact_mod_cast ((Nat.div_le_self (N - p) a).trans (Nat.sub_le N p)))
      have hlogq0 : 0 ≤ Real.log (((N - p) / a : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hq_pr.one_le)
      have hnum : Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤ L ^ 2 := by
        rw [sq]; exact mul_le_mul hlogp hlogq hlogq0 hLpos.le
      have hNp_le : ((N - p : ℕ) : ℝ) ≤ (N : ℝ) - x a := by
        rw [Nat.cast_sub hpI.2]; linarith [hpf.2.1]
      have hden : Real.sqrt ((N : ℝ) * ((N - p : ℕ) : ℝ)) ≤ Real.sqrt ((N : ℝ) * ((N : ℝ) - x a)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hNp_le hNpos.le)
      have hNp_rpos : (0 : ℝ) < ((N - p : ℕ) : ℝ) := by exact_mod_cast hNp_pos
      calc Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) / Real.sqrt ((N : ℝ) * ((N : ℝ) - x a))
          ≤ L ^ 2 / Real.sqrt ((N : ℝ) * ((N - p : ℕ) : ℝ)) :=
            div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr (by positivity)) hden
        _ = (L ^ 2 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt ((N - p : ℕ) : ℝ)) := by
            rw [Real.sqrt_mul hNpos.le]; ring
    refine hstep1.trans ?_
    have hinj : Set.InjOn (fun p => N - p) (Sp : Set ℕ) := fun p₁ hp₁ p₂ hp₂ heq => by
      dsimp only at heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1).2
      omega
    have hsub : Sp.image (fun p => N - p) ⊆ Finset.Icc 1 M := fun n hn => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
      have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hpf := (Finset.mem_filter.mp hp).2
      have hq_pr : Nat.Prime ((N - p) / a) := hpf.2.2.2.2
      have hNp_pos : 1 ≤ N - p := by
        by_contra h0
        have hzero : N - p = 0 := by omega
        rw [hzero, Nat.zero_div] at hq_pr; exact hq_pr.ne_zero rfl
      have hNp_le : ((N - p : ℕ) : ℝ) ≤ H_cut := by
        rw [Nat.cast_sub hpI.2]; linarith [hpf.2.1, hxaH]
      exact Finset.mem_Icc.mpr ⟨hNp_pos, Nat.le_floor hNp_le⟩
    rw [← Finset.sum_image (f := fun n => (L ^ 2 / Real.sqrt (N : ℝ)) *
      (if a ∣ n then 1 / Real.sqrt (n : ℝ) else 0)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity
  calc ∑ a ∈ S, _
      ≤ ∑ a ∈ S, (L ^ 2 / Real.sqrt (N : ℝ)) *
          ∑ n ∈ Finset.Icc 1 M, if a ∣ n then 1 / Real.sqrt (n : ℝ) else 0 :=
        Finset.sum_le_sum hper_a
    _ = (L ^ 2 / Real.sqrt (N : ℝ)) *
          ∑ n ∈ Finset.Icc 1 M, ∑ a ∈ S, if a ∣ n then 1 / Real.sqrt (n : ℝ) else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (L ^ 2 / Real.sqrt (N : ℝ)) *
          ∑ n ∈ Finset.Icc 1 M, ((S.filter (fun a => a ∣ n)).card : ℝ) *
            (1 / Real.sqrt (n : ℝ)) := by
        congr 1; refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L ^ 2 / Real.sqrt (N : ℝ)) *
          ∑ n ∈ Finset.Icc 1 M, (2 * L) ^ k * (1 / Real.sqrt (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (by positivity)
        have hnI := Finset.mem_Icc.mp hn
        have hsub_f : S.filter (fun a => a ∣ n) ⊆
            ((Finset.Icc 1 N).filter (KcThm16.InA N k lam)).filter (fun a => a ∣ n) :=
          Finset.filter_subset_filter _ hS
        have hcard := (by exact_mod_cast Finset.card_le_card hsub_f :
            ((S.filter (fun a => a ∣ n)).card : ℝ) ≤ _).trans
          (card_fam_dvd_le hF hB hN hnI.1 (hnI.2.trans hM_ltN.le))
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (L ^ 2 / Real.sqrt (N : ℝ)) * ((2 * L) ^ k * ∑ n ∈ Finset.Icc 1 M, 1 / Real.sqrt (n : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (L ^ 2 / Real.sqrt (N : ℝ)) * ((2 * L) ^ k * (2 * Real.sqrt (M : ℝ))) := by
        gcongr; exact sum_inv_sqrt_le M
    _ ≤ (L ^ 2 / Real.sqrt (N : ℝ)) * ((2 * L) ^ k * (2 * Real.sqrt H_cut)) := by gcongr
    _ = 2 * (2 * L) ^ k * L ^ 2 * Real.sqrt (H_cut / (N : ℝ)) := by
        rw [Real.sqrt_div hH_pos.le]; ring

/-! ### Section 3: Main Theorem 1.11 assembly -/

set_option maxHeartbeats 2400000 in
theorem thm111_weighted_sup_of_grh (hGRH : KcThm16.GRHHyp) :
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ (γ : ℝ), 0 < γ → ∀ k : ℕ, 6 + 4 * γ < (k : ℝ) →
      ∃ B : ℝ, 2 ≤ B ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ);
      let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
        L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
      let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
      let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
      let R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
        x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
        Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
      let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
      ∀ J : ℕ → ℝ × ℝ, (∀ a ∈ (Finset.Icc 1 N).filter inA,
          0 ≤ (J a).1 ∧ (J a).1 ≤ (J a).2 ∧ (J a).2 ≤ (N : ℝ) ∧
          0 < min ((J a).2) ((N : ℝ) - (J a).1)) →
        ∑ a ∈ (Finset.Icc 1 N).filter inA, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| /
          Real.sqrt ((N : ℝ) * min ((J a).2) ((N : ℝ) - (J a).1)) ≤ C₀ * L ^ (-γ) := by
  intro _hZF γ hγ0 k hk_gt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by linarith)
  set g : ℝ := ((k : ℝ) - (6 + 4 * γ)) / 4
  have hg0 : 0 < g := by dsimp only [g]; linarith
  set C : ℝ := min (1 / 100 : ℝ) (g / 32)
  have hC0 : 0 < C := lt_min (by norm_num) (by positivity)
  have hC100 : C ≤ 1 / 100 := min_le_left _ _
  have hCg : C ≤ g / 32 := min_le_right _ _
  set ζ : ℝ := 1 - C
  have hζ1 : ζ < 1 := by dsimp only [ζ]; linarith
  set E_exp : ℝ := 5 + 2 * γ + g / 2
  have hE0 : 0 < E_exp := by dsimp only [E_exp]; linarith
  set s_p : ℝ := min (1 / 4 : ℝ) (g / (2 * (k : ℝ)))
  have hs0 : 0 < s_p := lt_min (by norm_num) (by positivity)
  have hs14 : s_p ≤ 1 / 4 := min_le_left _ _
  have hsk : s_p * (k : ℝ) ≤ g / 2 := by
    have h1 : s_p ≤ g / (2 * (k : ℝ)) := min_le_right _ _
    calc s_p * (k : ℝ) ≤ g / (2 * (k : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_right h1 hk_pos.le
      _ = g / 2 := by field_simp [hk_pos.ne']
  set ι : ℝ := 1 - s_p
  set θ₂ : ℝ := s_p / 4
  set ϱ : ℝ := 1 - s_p / 2
  set D_cut : ℝ := 2 * γ + 2 * (k : ℝ) + 10
  have hD_pos : 0 < D_cut := by dsimp only [D_cut]; positivity
  set γ₀ : ℝ := D_cut + 2
  have hθ₂0 : 0 < θ₂ := by dsimp only [θ₂]; linarith
  have hθ₂half : θ₂ < 1 / 2 := by dsimp only [θ₂]; linarith
  have hθζ : θ₂ < ζ := by dsimp only [θ₂, ζ]; linarith
  have hι0 : 0 < ι := by dsimp only [ι]; linarith
  have hθιϱ : θ₂ + ι < ϱ := by dsimp only [θ₂, ι, ϱ]; linarith
  have hϱ1 : ϱ < 1 - θ₂ := by dsimp only [θ₂, ϱ]; linarith
  have hECζ : 0 < E_exp + 4 * C - 2 * ζ := by dsimp only [E_exp, ζ]; linarith
  have hγ₀1 : 1 ≤ γ₀ := by dsimp only [γ₀, D_cut]; linarith
  have hk_cond1 : 2 * (E_exp + 4 * C - 2 * ζ) < ι * (k : ℝ) := by
    have h1 : 2 * (E_exp + 4 * C - 2 * ζ) = 6 + 4 * γ + g + 12 * C := by dsimp only [E_exp, ζ]; ring
    have h2 : (k : ℝ) = 6 + 4 * γ + 4 * g := by dsimp only [g]; ring
    have h3 : ι * (k : ℝ) = (k : ℝ) - s_p * (k : ℝ) := by dsimp only [ι]; ring
    linarith
  have hk_cond2 : (E_exp + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ) := by
    have h1 : ϱ < E_exp + 4 * C - 2 * ζ := by dsimp only [ϱ, E_exp, ζ]; linarith
    linarith
  obtain ⟨B, K_abs, hB2, hK_abs, N₁, hcor_box⟩ :=
    cor106_ii_subset_abs_sum_box hGRH hθ₂0 hθ₂half hθζ hζ1 hι0 hθιϱ hϱ1 hC0 hE0 hECζ hγ₀1
      hk1 hk_cond1 hk_cond2
  set ε_save : ℝ := C + g / 4
  have hε_pos : 0 < ε_save := by positivity
  set K_Λ : ℝ := 2 * (k : ℝ) * (7 : ℝ) ^ k * B + 3
  have hK_Λ_pos : 0 < K_Λ := by positivity
  set K_small : ℝ := 8 * (2 : ℝ) ^ k + 6 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k
  have hK_small_pos : 0 < K_small := by positivity
  set K_shell : ℝ := 4 * (4 * D_cut + 3) * K_abs * K_Λ
  have hK_shell_pos : 0 < K_shell := by positivity
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hev1 : ∀ᶠ N : ℕ in atTop,
      max N₁ 16 ≤ N ∧
      max (Real.exp 20) (max K_small 16) ≤ Real.log (N : ℝ) ∧
      (7 : ℝ) ^ (k - 1) * B * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ θ₂ ∧
      K_shell * (Real.log (Real.log (N : ℝ))) ^ 4 * Real.log (N : ℝ) ^ (-ε_save) ≤ 1 := by
    have hlam_ev : ∀ᶠ N : ℕ in atTop,
        (7 : ℝ) ^ (k - 1) * B * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ θ₂ := by
      have ho := (isLittleO_log_rpow_atTop hθ₂0).bound
        (show (0 : ℝ) < 1 / ((7 : ℝ) ^ (k - 1) * B) by positivity)
      filter_upwards [hL_tend.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))] with N ⟨h1, hL1⟩
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
        abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at h1
      have hpos : (0 : ℝ) < (7 : ℝ) ^ (k - 1) * B := by positivity
      calc (7 : ℝ) ^ (k - 1) * B * Real.log (Real.log (N : ℝ))
          ≤ (7 : ℝ) ^ (k - 1) * B * (1 / ((7 : ℝ) ^ (k - 1) * B) * Real.log (N : ℝ) ^ θ₂) :=
            mul_le_mul_of_nonneg_left h1 hpos.le
        _ = Real.log (N : ℝ) ^ θ₂ := by field_simp [hpos.ne']
    have hsh_ev : ∀ᶠ N : ℕ in atTop,
        K_shell * (Real.log (Real.log (N : ℝ))) ^ 4 * Real.log (N : ℝ) ^ (-ε_save) ≤ 1 := by
      have ho := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) hε_pos).bound
        (show (0 : ℝ) < 1 / K_shell by positivity)
      filter_upwards [hL_tend.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))] with N ⟨h1, hL1⟩
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_ofNat,
        abs_of_nonneg (pow_nonneg (Real.log_nonneg hL1) 4),
        abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at h1
      have hLe_pos : 0 < Real.log (N : ℝ) ^ ε_save := Real.rpow_pos_of_pos hLpos _
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_iff₀ hLe_pos, one_mul]
      calc K_shell * Real.log (Real.log (N : ℝ)) ^ 4
          ≤ K_shell * (1 / K_shell * Real.log (N : ℝ) ^ ε_save) :=
            mul_le_mul_of_nonneg_left h1 hK_shell_pos.le
        _ = Real.log (N : ℝ) ^ ε_save := by field_simp [hK_shell_pos.ne']
    filter_upwards [eventually_ge_atTop _, hL_tend.eventually_ge_atTop _, hlam_ev, hsh_ev] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hev2 : ∀ᶠ N : ℕ in atTop,
      (4 : ℝ) ≤ Real.log (N : ℝ) ^ (-D_cut) * (N : ℝ) ∧
      3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (2 * Real.log (N : ℝ) + 1) *
        Real.log (N : ℝ) ^ (D_cut / 2 + γ) ≤ (N : ℝ) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop D_cut one_pos).bound (by norm_num : (0 : ℝ) < 1 / 4)
    set K_rnd : ℝ := 9 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k
    have hKrnd : 0 < K_rnd := by positivity
    have h2 := (isLittleO_log_rpow_rpow_atTop (D_cut / 2 + γ + 1) one_pos).bound
      (show (0 : ℝ) < 1 / K_rnd by positivity)
    filter_upwards [eventually_ge_atTop 4, hL_tend.eventually_ge_atTop 4,
      tendsto_natCast_atTop_atTop.eventually h1, tendsto_natCast_atTop_atTop.eventually h2] with N hN hL4 h1' h2'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one,
      abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos hNpos] at h1'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one,
      abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos hNpos] at h2'
    constructor
    · rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      linarith
    · have h2L1 : 2 * Real.log (N : ℝ) + 1 ≤ 3 * Real.log (N : ℝ) := by linarith
      have hLpow : Real.log (N : ℝ) * Real.log (N : ℝ) ^ (D_cut / 2 + γ) =
          Real.log (N : ℝ) ^ (D_cut / 2 + γ + 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (N : ℝ))]
        rw [← Real.rpow_add hLpos]; congr 1; ring
      calc 3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (2 * Real.log (N : ℝ) + 1) *
              Real.log (N : ℝ) ^ (D_cut / 2 + γ)
          ≤ 3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (3 * Real.log (N : ℝ)) *
              Real.log (N : ℝ) ^ (D_cut / 2 + γ) := by gcongr
        _ = K_rnd * (Real.log (N : ℝ) * Real.log (N : ℝ) ^ (D_cut / 2 + γ)) := by dsimp only [K_rnd]; ring
        _ = K_rnd * Real.log (N : ℝ) ^ (D_cut / 2 + γ + 1) := by rw [hLpow]
        _ ≤ K_rnd * (1 / K_rnd * (N : ℝ)) := mul_le_mul_of_nonneg_left h2' hKrnd.le
        _ = (N : ℝ) := by field_simp [hKrnd.ne']
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨B, hB2, 4, by norm_num, N₀, ?_⟩
  intro N hN hEven
  obtain ⟨⟨hNmax, hLge, hlam_hi, hsh_small⟩, ⟨hHcut_ge4, hrnd_small⟩⟩ := hN₀ N hN
  dsimp only
  set L := Real.log (N : ℝ)
  set P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B))
  set inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)
  set S_val := KcThm16.Sval N
  set R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
    x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
    Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  set Sa := fun a : ℕ => KcThm16.Sa N a
  intro J hJ
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hNmax
  have hN16 : 16 ≤ N := (le_max_right _ _).trans hNmax
  have hL20 : Real.exp 20 ≤ L := (le_max_left _ _).trans hLge
  have hLKsmall : K_small ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hLge)
  have hL16 : 16 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hLge)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 20) hL20
    rw [Real.log_exp] at this; linarith
  let lam : ℕ → ℝ := fun i => (7 : ℝ) ^ (i - 1) * B * Real.log L
  have hmark_eq : ∀ i : Fin k, KcThm16.markSet N k lam i = P i := by
    intro i
    have h1 : Real.exp (lam ((i : ℕ) + 1)) = L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) := by
      dsimp only [lam]; rw [Nat.add_sub_cancel, Real.rpow_def_of_pos hLpos, Real.rpow_natCast]; congr 1; ring
    have h2 : Real.exp (2 * lam ((i : ℕ) + 1)) = L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B) := by
      dsimp only [lam]; rw [Nat.add_sub_cancel, Real.rpow_def_of_pos hLpos, Real.rpow_natCast]; congr 1; ring
    ext ℓ; simp only [KcThm16.markSet, P, Finset.mem_filter, h1, h2]
  have hinA_eq : KcThm16.InA N k lam = inA := by funext a; simp only [KcThm16.InA, inA, hmark_eq]
  set Fam := (Finset.Icc 1 N).filter inA
  have hFam_eq : (Finset.Icc 1 N).filter (KcThm16.InA N k lam) = Fam := by
    ext a; simp only [Fam, Finset.mem_filter, hinA_eq]
  have hFam : KcThm16.Family N k lam B θ₂ := by
    refine ⟨?_, hlam_hi, ?_⟩
    · dsimp only [lam]; simp only [Nat.sub_self, pow_zero, one_mul]; exact le_rfl
    · intro i hi1 hik; dsimp only [lam]
      have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [hsub, pow_succ']; linarith
  obtain ⟨ha_props, _, hsum_inv, _, hV_hi⟩ :=
    family_basic_bounds hk1 hB2 hθ₂0 hθ₂half (by omega) hL20 hFam
  rw [hFam_eq] at ha_props hsum_inv
  have hSa_bd : ∀ a ∈ Fam, 0 ≤ Sa a ∧ Sa a ≤ (2 : ℝ) ^ (k + 1) * (2 * L + 1) := by
    intro a ha
    have ha_p := ha_props a ha
    have ha_card : a.primeFactors.card = k := (Finset.mem_filter.mp ha).2.2.1
    refine ⟨?_, Sa_le_poly_log (by omega) hEven ha_p.2.2.1 ha_card⟩
    unfold Sa KcThm16.Sa
    have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
    refine mul_nonneg (by linarith [KcThm16.Sval_ge_half N]) (Finset.prod_nonneg fun p hp => ?_)
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := fun h2 => by
      subst h2; have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h2N
      rw [ha_p.2.2.1.gcd_eq_one] at this; omega
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
    exact div_nonneg (by linarith) (by linarith)
  have hsum_Sa_div : ∑ a ∈ Fam, Sa a / (a : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (2 * L + 1) := by
    calc ∑ a ∈ Fam, Sa a / (a : ℝ)
        ≤ ∑ a ∈ Fam, ((2 : ℝ) ^ (k + 1) * (2 * L + 1)) * ((1 : ℝ) / (a : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hSa_bd a ha).2 (Nat.cast_nonneg _)
      _ = ((2 : ℝ) ^ (k + 1) * (2 * L + 1)) * ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = ((2 : ℝ) ^ (k + 1) * (2 * L + 1)) * KcThm16.Vmass N k lam := by rw [hsum_inv]
      _ ≤ ((2 : ℝ) ^ (k + 1) * (2 * L + 1)) * (6 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hV_hi (by positivity)
      _ = _ := by ring
  set H_cut : ℝ := L ^ (-D_cut) * (N : ℝ)
  have hH_pos : 0 < H_cut := by dsimp only [H_cut]; positivity
  have hL_D_le : L ^ (-D_cut) ≤ 1 / 16 := by
    have h1 : (16 : ℝ) ≤ L ^ D_cut := calc
      (16 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hL16
      _ ≤ L ^ D_cut := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by dsimp only [D_cut]; linarith)
    rw [Real.rpow_neg hLpos.le, one_div]; exact inv_anti₀ (by norm_num) h1
  have hH_le_N16 : H_cut ≤ (N : ℝ) / 16 := by
    dsimp only [H_cut]; linarith [mul_le_mul_of_nonneg_right hL_D_le hNpos.le]
  have hH_ltN : H_cut < (N : ℝ) := by linarith
  have hsqrt_HN : Real.sqrt (H_cut / (N : ℝ)) = L ^ (-(D_cut / 2)) := by
    rw [show H_cut / (N : ℝ) = L ^ (-D_cut) by dsimp only [H_cut]; field_simp [hNpos.ne'],
      Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]
    congr 1; ring
  have hη_le_H : L ^ (-γ₀) * (N : ℝ) ≤ H_cut := by
    refine mul_le_mul_of_nonneg_right ?_ hNpos.le
    exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by dsimp only [γ₀]; linarith)
  have hH_ceil_le : (⌈H_cut⌉₊ : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ) := by
    have h1 : (⌈H_cut⌉₊ : ℝ) < H_cut + 1 := Nat.ceil_lt_add_one hH_pos.le
    have h2 : L ^ (-γ₀) * (N : ℝ) ≤ (N : ℝ) / 16 := hη_le_H.trans hH_le_N16
    have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  have hsmall_L_eq : (2 : ℝ) * (2 * L) ^ k * L ^ 2 * Real.sqrt (H_cut / (N : ℝ)) =
      2 * (2 : ℝ) ^ k * L ^ (-γ - 3) := by
    rw [hsqrt_HN, mul_pow]
    calc 2 * ((2 : ℝ) ^ k * L ^ k) * L ^ 2 * L ^ (-(D_cut / 2))
        = 2 * (2 : ℝ) ^ k * ((L ^ k * L ^ 2) * L ^ (-(D_cut / 2))) := by ring
      _ = 2 * (2 : ℝ) ^ k * (L ^ ((k : ℝ) + 2) * L ^ (-(D_cut / 2))) := by
          rw [← Real.rpow_natCast L k, ← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; push_cast; rfl
      _ = 2 * (2 : ℝ) ^ k * L ^ (-γ - 3) := by
          rw [← Real.rpow_add hLpos]; congr 2; dsimp only [D_cut]; ring
  have hmain_small_le : (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (2 * L + 1) * Real.sqrt (H_cut / (N : ℝ)) ≤
      3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * L ^ (-γ - 3) := by
    rw [hsqrt_HN]
    have h2L1 : 2 * L + 1 ≤ 3 * L := by linarith
    have hpow : L * L ^ (-(D_cut / 2)) ≤ L ^ (-γ - 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by dsimp only [D_cut]; linarith)
    calc (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (2 * L + 1) * L ^ (-(D_cut / 2))
        ≤ (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (3 * L) * L ^ (-(D_cut / 2)) := by gcongr
      _ = 3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (L * L ^ (-(D_cut / 2))) := by ring
      _ ≤ 3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * L ^ (-γ - 3) := by gcongr
  have hKsmall_L : K_small * L ^ (-γ - 3) ≤ L ^ (-γ) := by
    have hsplit : L ^ (-γ - 3) = L ^ (-γ) * L ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hLpos, sub_eq_add_neg]
    have hL3 : L ^ (-3 : ℝ) ≤ L⁻¹ := by
      rw [← Real.rpow_neg_one L]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
    rw [hsplit]
    calc K_small * (L ^ (-γ) * L ^ (-3 : ℝ))
        ≤ K_small * (L ^ (-γ) * L⁻¹) := by gcongr
      _ = (K_small / L) * L ^ (-γ) := by ring
      _ ≤ 1 * L ^ (-γ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one hLpos]; exact hLKsmall
      _ = L ^ (-γ) := one_mul _
  -- Split Fam into Fam_small (H_a ≤ H_cut) and Fam_big (H_cut < H_a)
  set H_of : ℕ → ℝ := fun a => min ((J a).2) ((N : ℝ) - (J a).1)
  set Fam_small := Fam.filter (fun a => H_of a ≤ H_cut)
  set Fam_big := Fam.filter (fun a => ¬ (H_of a ≤ H_cut))
  have hFam_split : ∑ a ∈ Fam, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| /
        Real.sqrt ((N : ℝ) * H_of a) =
      (∑ a ∈ Fam_small, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| /
        Real.sqrt ((N : ℝ) * H_of a)) +
      (∑ a ∈ Fam_big, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| /
        Real.sqrt ((N : ℝ) * H_of a)) :=
    (Finset.sum_filter_add_sum_filter_not Fam (fun a => H_of a ≤ H_cut) _).symm
  -- PART 1: Regime 1 (H_a ≤ H_cut)
  have hReg1 : ∑ a ∈ Fam_small, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| /
        Real.sqrt ((N : ℝ) * H_of a) ≤
      (4 * (2 : ℝ) ^ k + 3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k) * L ^ (-γ - 3) := by
    have htri : ∑ a ∈ Fam_small, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| /
          Real.sqrt ((N : ℝ) * H_of a) ≤
        (∑ a ∈ Fam_small, R a (J a).1 (J a).2 / Real.sqrt ((N : ℝ) * H_of a)) +
        (∑ a ∈ Fam_small, Sa a * ((J a).2 - (J a).1) / (a : ℝ) / Real.sqrt ((N : ℝ) * H_of a)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => ?_
      have haFam : a ∈ Fam := (Finset.mem_filter.mp ha).1
      have hJa := hJ a haFam
      have hRnn : 0 ≤ R a (J a).1 (J a).2 := Finset.sum_nonneg fun p hp => by
        have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        have hq_pr := (Finset.mem_filter.mp hp).2.2.2.2.2
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hpI.1))
          (Real.log_nonneg (by exact_mod_cast hq_pr.one_le))
      have hMnn : 0 ≤ Sa a * ((J a).2 - (J a).1) / (a : ℝ) :=
        div_nonneg (mul_nonneg (hSa_bd a haFam).1 (by linarith [hJa.2.1])) (Nat.cast_nonneg _)
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      calc |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)|
          ≤ |R a (J a).1 (J a).2| + |Sa a * ((J a).2 - (J a).1) / (a : ℝ)| := abs_sub _ _
        _ = R a (J a).1 (J a).2 + Sa a * ((J a).2 - (J a).1) / (a : ℝ) := by
            rw [abs_of_nonneg hRnn, abs_of_nonneg hMnn]
    set S_sL := Fam_small.filter (fun a => (J a).2 ≤ (N : ℝ) - (J a).1)
    set S_sR := Fam_small.filter (fun a => ¬ ((J a).2 ≤ (N : ℝ) - (J a).1))
    have hR1 : ∑ a ∈ Fam_small, R a (J a).1 (J a).2 / Real.sqrt ((N : ℝ) * H_of a) ≤
        4 * (2 : ℝ) ^ k * L ^ (-γ - 3) := by
      rw [← Finset.sum_filter_add_sum_filter_not Fam_small (fun a => (J a).2 ≤ (N : ℝ) - (J a).1)]
      have hL_bd : ∑ a ∈ S_sL, R a (J a).1 (J a).2 / Real.sqrt ((N : ℝ) * H_of a) ≤
          2 * (2 : ℝ) ^ k * L ^ (-γ - 3) := by
        have heq : ∑ a ∈ S_sL, R a (J a).1 (J a).2 / Real.sqrt ((N : ℝ) * H_of a) =
            ∑ a ∈ S_sL, R a (J a).1 (J a).2 / Real.sqrt ((N : ℝ) * (J a).2) :=
          Finset.sum_congr rfl fun a ha => by
            dsimp only [H_of]; rw [min_eq_left (Finset.mem_filter.mp ha).2]
        rw [heq, ← hsmall_L_eq]
        exact small_left_R_sum_le hFam (by linarith) (by omega) hH_pos hH_ltN
          (hFam_eq.symm ▸ (Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          (fun a => (J a).1) (fun a => (J a).2) fun a ha => by
            have haS := (Finset.mem_filter.mp ha).1
            have hle := (Finset.mem_filter.mp ha).2
            have haFam := (Finset.mem_filter.mp haS).1
            have hH := (Finset.mem_filter.mp haS).2
            have hJa := hJ a haFam
            dsimp only [H_of] at hH
            rw [min_eq_left hle] at hH
            exact ⟨lt_of_lt_of_le hJa.2.2.2 (min_le_left _ _), hH⟩
      have hR_bd : ∑ a ∈ S_sR, R a (J a).1 (J a).2 / Real.sqrt ((N : ℝ) * H_of a) ≤
          2 * (2 : ℝ) ^ k * L ^ (-γ - 3) := by
        have heq : ∑ a ∈ S_sR, R a (J a).1 (J a).2 / Real.sqrt ((N : ℝ) * H_of a) =
            ∑ a ∈ S_sR, R a (J a).1 (J a).2 / Real.sqrt ((N : ℝ) * ((N : ℝ) - (J a).1)) :=
          Finset.sum_congr rfl fun a ha => by
            dsimp only [H_of]; rw [min_eq_right (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ha).2))]
        rw [heq, ← hsmall_L_eq]
        exact small_right_R_sum_le hFam (by linarith) (by omega) hH_pos hH_ltN
          (hFam_eq.symm ▸ (Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          (fun a => (J a).1) (fun a => (J a).2) fun a ha => by
            have haS := (Finset.mem_filter.mp ha).1
            have hlt := lt_of_not_ge (Finset.mem_filter.mp ha).2
            have haFam := (Finset.mem_filter.mp haS).1
            have hH := (Finset.mem_filter.mp haS).2
            have hJa := hJ a haFam
            dsimp only [H_of] at hH
            rw [min_eq_right hlt.le] at hH
            exact ⟨lt_of_lt_of_le hJa.2.2.2 (min_le_right _ _), hH⟩
      linarith
    have hM1 : ∑ a ∈ Fam_small, Sa a * ((J a).2 - (J a).1) / (a : ℝ) / Real.sqrt ((N : ℝ) * H_of a) ≤
        3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * L ^ (-γ - 3) := by
      have hpt : ∀ a ∈ Fam_small,
          Sa a * ((J a).2 - (J a).1) / (a : ℝ) / Real.sqrt ((N : ℝ) * H_of a) ≤
            (Sa a / (a : ℝ)) * Real.sqrt (H_cut / (N : ℝ)) := by
        intro a ha
        have haFam := (Finset.mem_filter.mp ha).1
        have hHle := (Finset.mem_filter.mp ha).2
        have hJa := hJ a haFam
        have hHa_pos : 0 < H_of a := hJa.2.2.2
        have hlen_le : (J a).2 - (J a).1 ≤ H_of a := le_min (by linarith [hJa.1]) (by linarith [hJa.2.2.1])
        have hratio : ((J a).2 - (J a).1) / Real.sqrt ((N : ℝ) * H_of a) ≤ Real.sqrt (H_cut / (N : ℝ)) := by
          calc ((J a).2 - (J a).1) / Real.sqrt ((N : ℝ) * H_of a)
              ≤ H_of a / Real.sqrt ((N : ℝ) * H_of a) := div_le_div_of_nonneg_right hlen_le (Real.sqrt_nonneg _)
            _ = Real.sqrt (H_of a / (N : ℝ)) := by
                rw [Real.sqrt_mul hNpos.le, Real.sqrt_div hHa_pos.le]
                have hsq : Real.sqrt (H_of a) ≠ 0 := (Real.sqrt_pos.mpr hHa_pos).ne'
                have hsq2 : Real.sqrt (H_of a) * Real.sqrt (H_of a) = H_of a := Real.mul_self_sqrt hHa_pos.le
                field_simp [hsq]; linarith
            _ ≤ Real.sqrt (H_cut / (N : ℝ)) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hHle hNpos.le)
        calc Sa a * ((J a).2 - (J a).1) / (a : ℝ) / Real.sqrt ((N : ℝ) * H_of a)
            = (Sa a / (a : ℝ)) * (((J a).2 - (J a).1) / Real.sqrt ((N : ℝ) * H_of a)) := by ring
          _ ≤ (Sa a / (a : ℝ)) * Real.sqrt (H_cut / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hratio (div_nonneg (hSa_bd a haFam).1 (Nat.cast_nonneg _))
      calc ∑ a ∈ Fam_small, _
          ≤ ∑ a ∈ Fam_small, (Sa a / (a : ℝ)) * Real.sqrt (H_cut / (N : ℝ)) := Finset.sum_le_sum hpt
        _ ≤ ∑ a ∈ Fam, (Sa a / (a : ℝ)) * Real.sqrt (H_cut / (N : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a ha _ =>
              mul_nonneg (div_nonneg (hSa_bd a ha).1 (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
        _ = (∑ a ∈ Fam, Sa a / (a : ℝ)) * Real.sqrt (H_cut / (N : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ ((2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (2 * L + 1)) * Real.sqrt (H_cut / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum_Sa_div (Real.sqrt_nonneg _)
        _ ≤ 3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * L ^ (-γ - 3) := hmain_small_le
    linarith
  -- PART 2: Regime 2 (H_cut < H_a): trim to [x', y'] ⊆ [H_cut, N - H_cut], round to [u₁, u₂], dyadic shells
  set x' : ℕ → ℝ := fun a => max (J a).1 H_cut
  set y' : ℕ → ℝ := fun a => min (J a).2 ((N : ℝ) - H_cut)
  set u₁ : ℕ → ℕ := fun a => ⌈x' a⌉₊
  set u₂ : ℕ → ℕ := fun a => ⌊y' a⌋₊
  have hxy'_bounds : ∀ a ∈ Fam_big,
      H_cut ≤ x' a ∧ x' a ≤ y' a ∧ y' a ≤ (N : ℝ) - H_cut ∧ H_cut < H_of a := by
    intro a ha
    have haFam := (Finset.mem_filter.mp ha).1
    have hHgt : H_cut < H_of a := lt_of_not_ge (Finset.mem_filter.mp ha).2
    have hJa := hJ a haFam
    have hy_gt : H_cut < (J a).2 := lt_of_lt_of_le hHgt (min_le_left _ _)
    have hx_lt : (J a).1 < (N : ℝ) - H_cut := by
      have := lt_of_lt_of_le hHgt (min_le_right _ _); linarith
    refine ⟨le_max_right _ _, ?_, min_le_right _ _, hHgt⟩
    exact max_le (le_min hJa.2.1 hx_lt.le) (le_min hy_gt.le (by linarith))
  -- Trimming error from [x, y] to [x', y']
  have hTrim_err : ∑ a ∈ Fam_big,
      |(R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)) -
        (R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ))| /
        Real.sqrt ((N : ℝ) * H_of a) ≤
      (4 * (2 : ℝ) ^ k + 6 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k) * L ^ (-γ - 3) := by
    have hpt : ∀ a ∈ Fam_big,
        |(R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)) -
          (R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ))| / Real.sqrt ((N : ℝ) * H_of a) ≤
        R a 0 H_cut / Real.sqrt ((N : ℝ) * H_cut) +
        R a ((N : ℝ) - H_cut) (N : ℝ) / Real.sqrt ((N : ℝ) * ((N : ℝ) - ((N : ℝ) - H_cut))) +
        2 * (Sa a / (a : ℝ)) * Real.sqrt (H_cut / (N : ℝ)) := by
      intro a ha
      have haFam := (Finset.mem_filter.mp ha).1
      have hJa := hJ a haFam
      obtain ⟨hx'lo, hxy', hy'hi, hHgt⟩ := hxy'_bounds a ha
      have hden_le : Real.sqrt ((N : ℝ) * H_cut) ≤ Real.sqrt ((N : ℝ) * H_of a) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hHgt.le hNpos.le)
      -- R diff
      set Sfull := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ (J a).1 ≤ (p : ℝ) ∧ (p : ℝ) ≤ (J a).2 ∧
        a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
      set Strim := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x' a ≤ (p : ℝ) ∧ (p : ℝ) ≤ y' a ∧
        a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
      set SL := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ (0 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ H_cut ∧
        a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
      set SR := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ (N : ℝ) - H_cut ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ∧
        a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
      have hsub_tr : Strim ⊆ Sfull := fun p hp => by
        obtain ⟨hI, hp1, hx1, hy1, hd, hq⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hI, hp1, (le_max_left _ _).trans hx1, hy1.trans (min_le_left _ _), hd, hq⟩
      have hsdiff_sub : Sfull \ Strim ⊆ SL ∪ SR := fun p hp => by
        obtain ⟨hfull, hnot⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hI, hp1, hx1, hy1, hd, hq⟩ := Finset.mem_filter.mp hfull
        have hnot_xy : ¬ (x' a ≤ (p : ℝ) ∧ (p : ℝ) ≤ y' a) := fun h =>
          hnot (Finset.mem_filter.mpr ⟨hI, hp1, h.1, h.2, hd, hq⟩)
        rcases not_and_or.mp hnot_xy with hlt | hgt
        · have hp_le : (p : ℝ) ≤ H_cut := by
            have : (p : ℝ) < max (J a).1 H_cut := lt_of_not_ge hlt
            rcases lt_max_iff.mp this with h1 | h2
            · linarith
            · exact h2.le
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hp1, Nat.cast_nonneg _, hp_le, hd, hq⟩)
        · have hp_ge : (N : ℝ) - H_cut ≤ (p : ℝ) := by
            have : min (J a).2 ((N : ℝ) - H_cut) < (p : ℝ) := lt_of_not_ge hgt
            rcases min_lt_iff.mp this with h1 | h2
            · linarith
            · exact h2.le
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, hp1, hp_ge, by exact_mod_cast (Finset.mem_Icc.mp hI).2, hd, hq⟩)
      have hR_nn : ∀ p ∈ Sfull ∪ (SL ∪ SR), 0 ≤ Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) := fun p hp => by
        have hmem : p ∈ Sfull ∨ p ∈ SL ∨ p ∈ SR := by
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Finset.mem_union.mp h2)
        have ⟨hI, hq⟩ : p ∈ Finset.Icc 1 N ∧ Nat.Prime ((N - p) / a) := by
          rcases hmem with h | h | h
          · exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.2.2.2.2⟩
          · exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.2.2.2.2⟩
          · exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.2.2.2.2⟩
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hI).1))
          (Real.log_nonneg (by exact_mod_cast hq.one_le))
      have hR_diff : |R a (J a).1 (J a).2 - R a (x' a) (y' a)| ≤ R a 0 H_cut + R a ((N : ℝ) - H_cut) (N : ℝ) := by
        have heq : R a (J a).1 (J a).2 - R a (x' a) (y' a) =
            ∑ p ∈ Sfull \ Strim, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) := by
          dsimp only [R]; rw [← Finset.sum_sdiff hsub_tr]; ring
        rw [heq, abs_of_nonneg (Finset.sum_nonneg fun p hp =>
          hR_nn p (Finset.mem_union_left _ (Finset.mem_sdiff.mp hp).1))]
        calc ∑ p ∈ Sfull \ Strim, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
            ≤ ∑ p ∈ SL ∪ SR, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun p hp _ =>
                hR_nn p (Finset.mem_union_right _ hp)
          _ ≤ (∑ p ∈ SL, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) +
              (∑ p ∈ SR, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) := by
              have hu := Finset.sum_union_inter (s₁ := SL) (s₂ := SR)
                (f := fun p => Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ))
              have hi : 0 ≤ ∑ p ∈ SL ∩ SR, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) :=
                Finset.sum_nonneg fun p hp => hR_nn p (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1))
              linarith
      -- Main term diff
      have hM_diff : |Sa a * ((J a).2 - (J a).1) / (a : ℝ) - Sa a * (y' a - x' a) / (a : ℝ)| ≤
          2 * (Sa a / (a : ℝ)) * H_cut := by
        have hlen_d : 0 ≤ ((J a).2 - (J a).1) - (y' a - x' a) ∧
            ((J a).2 - (J a).1) - (y' a - x' a) ≤ 2 * H_cut := by
          have h1 : 0 ≤ x' a - (J a).1 ∧ x' a - (J a).1 ≤ H_cut := by
            dsimp only [x']; rcases le_total (J a).1 H_cut with h | h
            · rw [max_eq_right h]; constructor <;> linarith [hJa.1]
            · rw [max_eq_left h]; constructor <;> linarith
          have h2 : 0 ≤ (J a).2 - y' a ∧ (J a).2 - y' a ≤ H_cut := by
            dsimp only [y']; rcases le_total (J a).2 ((N : ℝ) - H_cut) with h | h
            · rw [min_eq_left h]; constructor <;> linarith
            · rw [min_eq_right h]; constructor <;> linarith [hJa.2.2.1]
          constructor <;> linarith
        have hrew : Sa a * ((J a).2 - (J a).1) / (a : ℝ) - Sa a * (y' a - x' a) / (a : ℝ) =
            (Sa a / (a : ℝ)) * (((J a).2 - (J a).1) - (y' a - x' a)) := by ring
        rw [hrew, abs_of_nonneg (mul_nonneg (div_nonneg (hSa_bd a haFam).1 (Nat.cast_nonneg _)) hlen_d.1)]
        calc (Sa a / (a : ℝ)) * (((J a).2 - (J a).1) - (y' a - x' a))
            ≤ (Sa a / (a : ℝ)) * (2 * H_cut) :=
              mul_le_mul_of_nonneg_left hlen_d.2 (div_nonneg (hSa_bd a haFam).1 (Nat.cast_nonneg _))
          _ = 2 * (Sa a / (a : ℝ)) * H_cut := by ring
      have hnum : |(R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)) -
            (R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ))| ≤
          R a 0 H_cut + R a ((N : ℝ) - H_cut) (N : ℝ) + 2 * (Sa a / (a : ℝ)) * H_cut := by
        have heq : (R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)) -
            (R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)) =
            (R a (J a).1 (J a).2 - R a (x' a) (y' a)) -
            (Sa a * ((J a).2 - (J a).1) / (a : ℝ) - Sa a * (y' a - x' a) / (a : ℝ)) := by ring
        rw [heq]; exact (abs_sub _ _).trans (add_le_add hR_diff hM_diff)
      have hH_rew : (N : ℝ) - ((N : ℝ) - H_cut) = H_cut := by ring
      have hH_div : H_cut / Real.sqrt ((N : ℝ) * H_cut) = Real.sqrt (H_cut / (N : ℝ)) := by
        rw [Real.sqrt_mul hNpos.le, Real.sqrt_div hH_pos.le]
        have hsq : Real.sqrt H_cut ≠ 0 := (Real.sqrt_pos.mpr hH_pos).ne'
        have hsq2 : Real.sqrt H_cut * Real.sqrt H_cut = H_cut := Real.mul_self_sqrt hH_pos.le
        field_simp [hsq]; linarith
      have hR_nonneg_all : ∀ x₀ y₀ : ℝ, 0 ≤ R a x₀ y₀ := fun x₀ y₀ =>
        Finset.sum_nonneg fun p hp =>
          mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le))
            (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.2.2.2.2.one_le))
      have hnum_nn : 0 ≤ R a 0 H_cut + R a ((N : ℝ) - H_cut) (N : ℝ) + 2 * (Sa a / (a : ℝ)) * H_cut := by
        exact add_nonneg (add_nonneg (hR_nonneg_all 0 H_cut) (hR_nonneg_all ((N : ℝ) - H_cut) (N : ℝ)))
          (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (hSa_bd a haFam).1 (Nat.cast_nonneg _))) hH_pos.le)
      calc _ ≤ (R a 0 H_cut + R a ((N : ℝ) - H_cut) (N : ℝ) + 2 * (Sa a / (a : ℝ)) * H_cut) /
              Real.sqrt ((N : ℝ) * H_cut) :=
            div_le_div₀ hnum_nn hnum (Real.sqrt_pos.mpr (by positivity)) hden_le
        _ = R a 0 H_cut / Real.sqrt ((N : ℝ) * H_cut) +
            R a ((N : ℝ) - H_cut) (N : ℝ) / Real.sqrt ((N : ℝ) * ((N : ℝ) - ((N : ℝ) - H_cut))) +
            2 * (Sa a / (a : ℝ)) * (H_cut / Real.sqrt ((N : ℝ) * H_cut)) := by rw [hH_rew]; ring
        _ = _ := by rw [hH_div]
    calc ∑ a ∈ Fam_big, _
        ≤ (∑ a ∈ Fam_big, R a 0 H_cut / Real.sqrt ((N : ℝ) * H_cut)) +
          (∑ a ∈ Fam_big, R a ((N : ℝ) - H_cut) (N : ℝ) / Real.sqrt ((N : ℝ) * ((N : ℝ) - ((N : ℝ) - H_cut)))) +
          2 * (∑ a ∈ Fam_big, Sa a / (a : ℝ)) * Real.sqrt (H_cut / (N : ℝ)) := by
          have h1 := Finset.sum_le_sum hpt
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
          have h2 : ∑ a ∈ Fam_big, 2 * (Sa a / (a : ℝ)) * Real.sqrt (H_cut / (N : ℝ)) =
              2 * (∑ a ∈ Fam_big, Sa a / (a : ℝ)) * Real.sqrt (H_cut / (N : ℝ)) := by
            rw [← Finset.sum_mul, Finset.mul_sum]
          linarith
      _ ≤ 2 * (2 : ℝ) ^ k * L ^ (-γ - 3) + 2 * (2 : ℝ) ^ k * L ^ (-γ - 3) +
          2 * (3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * L ^ (-γ - 3)) := by
          have hL1 : ∑ a ∈ Fam_big, R a 0 H_cut / Real.sqrt ((N : ℝ) * H_cut) ≤ 2 * (2 : ℝ) ^ k * L ^ (-γ - 3) := by
            rw [← hsmall_L_eq]
            exact small_left_R_sum_le hFam (by linarith) (by omega) hH_pos hH_ltN
              (hFam_eq.symm ▸ Finset.filter_subset _ _) (fun _ => 0) (fun _ => H_cut)
              fun _ _ => ⟨hH_pos, le_rfl⟩
          have hR1 : ∑ a ∈ Fam_big, R a ((N : ℝ) - H_cut) (N : ℝ) /
                Real.sqrt ((N : ℝ) * ((N : ℝ) - ((N : ℝ) - H_cut))) ≤ 2 * (2 : ℝ) ^ k * L ^ (-γ - 3) := by
            rw [← hsmall_L_eq]
            exact small_right_R_sum_le hFam (by linarith) (by omega) hH_pos hH_ltN
              (hFam_eq.symm ▸ Finset.filter_subset _ _) (fun _ => (N : ℝ) - H_cut) (fun _ => (N : ℝ))
              fun _ _ => ⟨by linarith, by linarith⟩
          have hM1 : (∑ a ∈ Fam_big, Sa a / (a : ℝ)) * Real.sqrt (H_cut / (N : ℝ)) ≤
              3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * L ^ (-γ - 3) := by
            have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun a => ¬ (H_of a ≤ H_cut)) Fam)
              (f := fun a => Sa a / (a : ℝ)) fun a ha _ => div_nonneg (hSa_bd a ha).1 (Nat.cast_nonneg _)
            exact (mul_le_mul_of_nonneg_right (hsub.trans hsum_Sa_div) (Real.sqrt_nonneg _)).trans hmain_small_le
          linarith
      _ = (4 * (2 : ℝ) ^ k + 6 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k) * L ^ (-γ - 3) := by ring
  -- Split Fam_big into Fam_good (u₁ a ≤ u₂ a) and Fam_short (u₂ a < u₁ a)
  set Fam_good := Fam_big.filter (fun a => u₁ a ≤ u₂ a)
  set Fam_short := Fam_big.filter (fun a => ¬ (u₁ a ≤ u₂ a))
  have hInv_sqrt_NH : 1 / Real.sqrt ((N : ℝ) * H_cut) = L ^ (D_cut / 2) / (N : ℝ) := by
    have h1 : (N : ℝ) * H_cut = (N : ℝ) ^ 2 * L ^ (-D_cut) := by dsimp only [H_cut]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNpos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hLpos.le, show (-D_cut) * ((1 : ℝ) / 2) = -(D_cut / 2) by ring,
      Real.rpow_neg hLpos.le]
    field_simp [hNpos.ne', (Real.rpow_pos_of_pos hLpos (D_cut / 2)).ne']
  -- Rounding & short-interval bound (total ≤ L^(-γ))
  have hRnd_and_short :
      (∑ a ∈ Fam_short, |R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)| / Real.sqrt ((N : ℝ) * H_of a)) +
      (∑ a ∈ Fam_good, |(R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)) -
        ((∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
          Sa a * ((u₂ a - u₁ a : ℕ) : ℝ) / (a : ℝ))| / Real.sqrt ((N : ℝ) * H_of a)) ≤
      L ^ (-γ) := by
    have hshort_pt : ∀ a ∈ Fam_short,
        |R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)| / Real.sqrt ((N : ℝ) * H_of a) ≤
          3 * (Sa a / (a : ℝ)) / Real.sqrt ((N : ℝ) * H_cut) := by
      intro a ha
      have haBig := (Finset.mem_filter.mp ha).1
      have hlt : u₂ a < u₁ a := lt_of_not_ge (Finset.mem_filter.mp ha).2
      have haFam := (Finset.mem_filter.mp haBig).1
      obtain ⟨hx'lo, hxy', hy'hi, hHgt⟩ := hxy'_bounds a haBig
      have hR0 : R a (x' a) (y' a) = 0 := by
        dsimp only [R]
        refine Finset.sum_eq_zero fun p hp => ?_
        exfalso
        have hpf := (Finset.mem_filter.mp hp).2
        have hp_ge : u₁ a ≤ p := Nat.ceil_le.mpr hpf.2.1
        have hp_le : p ≤ u₂ a := Nat.le_floor hpf.2.2.1
        omega
      have hlen_le : y' a - x' a ≤ 2 := by
        have h1 : (u₁ a : ℝ) < x' a + 1 := Nat.ceil_lt_add_one (by linarith)
        have h2 : y' a < (u₂ a : ℝ) + 1 := Nat.lt_floor_add_one (y' a)
        have h3 : (u₂ a : ℝ) + 1 ≤ (u₁ a : ℝ) := by exact_mod_cast hlt
        linarith
      rw [hR0, zero_sub, abs_neg,
        abs_of_nonneg (div_nonneg (mul_nonneg (hSa_bd a haFam).1 (by linarith)) (Nat.cast_nonneg _))]
      have hden_le : Real.sqrt ((N : ℝ) * H_cut) ≤ Real.sqrt ((N : ℝ) * H_of a) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hHgt.le hNpos.le)
      have h3Sa_nn : 0 ≤ 3 * (Sa a / (a : ℝ)) :=
        mul_nonneg (by norm_num) (div_nonneg (hSa_bd a haFam).1 (Nat.cast_nonneg _))
      refine div_le_div₀ h3Sa_nn ?_ (Real.sqrt_pos.mpr (by positivity)) hden_le
      calc Sa a * (y' a - x' a) / (a : ℝ) = (Sa a / (a : ℝ)) * (y' a - x' a) := by ring
        _ ≤ (Sa a / (a : ℝ)) * 3 :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hSa_bd a haFam).1 (Nat.cast_nonneg _))
        _ = 3 * (Sa a / (a : ℝ)) := by ring
    have hgood_pt : ∀ a ∈ Fam_good,
        |(R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)) -
          ((∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
              Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
            Sa a * ((u₂ a - u₁ a : ℕ) : ℝ) / (a : ℝ))| / Real.sqrt ((N : ℝ) * H_of a) ≤
          3 * (Sa a / (a : ℝ)) / Real.sqrt ((N : ℝ) * H_cut) := by
      intro a ha
      have haBig := (Finset.mem_filter.mp ha).1
      have hu12 : u₁ a ≤ u₂ a := (Finset.mem_filter.mp ha).2
      have haFam := (Finset.mem_filter.mp haBig).1
      obtain ⟨hx'lo, hxy', hy'hi, hHgt⟩ := hxy'_bounds a haBig
      have hR_eq : R a (x' a) (y' a) =
          ∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) := by
        dsimp only [R]; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨_, hpr, hx1, hy1, hd, hq⟩
          exact ⟨⟨Nat.ceil_le.mpr hx1, Nat.le_floor hy1⟩, hpr, hd, hq⟩
        · rintro ⟨⟨h1, h2⟩, hpr, hd, hq⟩
          have hp_ge : x' a ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
          have hp_le : (p : ℝ) ≤ y' a := (by exact_mod_cast h2 : (p : ℝ) ≤ (u₂ a : ℝ)).trans (Nat.floor_le (by linarith))
          have hp1 : 1 ≤ p := by exact_mod_cast (show (1 : ℝ) ≤ p by linarith)
          have hpN : p ≤ N := by exact_mod_cast (show (p : ℝ) ≤ N by linarith)
          exact ⟨⟨hp1, hpN⟩, hpr, hp_ge, hp_le, hd, hq⟩
      have hlen_abs : |(y' a - x' a) - ((u₂ a - u₁ a : ℕ) : ℝ)| ≤ 3 := by
        rw [Nat.cast_sub hu12]
        have h1 : x' a ≤ (u₁ a : ℝ) := Nat.le_ceil _
        have h2 : (u₁ a : ℝ) < x' a + 1 := Nat.ceil_lt_add_one (by linarith)
        have h3 : (u₂ a : ℝ) ≤ y' a := Nat.floor_le (by linarith)
        have h4 : y' a < (u₂ a : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [abs_le]; constructor <;> linarith
      rw [hR_eq]
      have hrew : (∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) - Sa a * (y' a - x' a) / (a : ℝ) -
          ((∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) - Sa a * ((u₂ a - u₁ a : ℕ) : ℝ) / (a : ℝ)) =
          -(Sa a / (a : ℝ)) * ((y' a - x' a) - ((u₂ a - u₁ a : ℕ) : ℝ)) := by ring
      rw [hrew, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (hSa_bd a haFam).1 (Nat.cast_nonneg _))]
      have hden_le : Real.sqrt ((N : ℝ) * H_cut) ≤ Real.sqrt ((N : ℝ) * H_of a) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hHgt.le hNpos.le)
      have h3Sa_nn : 0 ≤ 3 * (Sa a / (a : ℝ)) :=
        mul_nonneg (by norm_num) (div_nonneg (hSa_bd a haFam).1 (Nat.cast_nonneg _))
      refine div_le_div₀ h3Sa_nn ?_ (Real.sqrt_pos.mpr (by positivity)) hden_le
      calc (Sa a / (a : ℝ)) * |(y' a - x' a) - ((u₂ a - u₁ a : ℕ) : ℝ)|
          ≤ (Sa a / (a : ℝ)) * 3 := mul_le_mul_of_nonneg_left hlen_abs (div_nonneg (hSa_bd a haFam).1 (Nat.cast_nonneg _))
        _ = 3 * (Sa a / (a : ℝ)) := by ring
    have hdisj_gs : Disjoint Fam_short Fam_good := by
      rw [Finset.disjoint_left]; intro a h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hsub_u : Fam_short ∪ Fam_good ⊆ Fam :=
      Finset.union_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    calc _ ≤ (∑ a ∈ Fam_short, 3 * (Sa a / (a : ℝ)) / Real.sqrt ((N : ℝ) * H_cut)) +
            (∑ a ∈ Fam_good, 3 * (Sa a / (a : ℝ)) / Real.sqrt ((N : ℝ) * H_cut)) := by
          exact add_le_add (Finset.sum_le_sum hshort_pt) (Finset.sum_le_sum hgood_pt)
      _ = ∑ a ∈ Fam_short ∪ Fam_good, 3 * (Sa a / (a : ℝ)) / Real.sqrt ((N : ℝ) * H_cut) :=
          (Finset.sum_union hdisj_gs).symm
      _ ≤ ∑ a ∈ Fam, 3 * (Sa a / (a : ℝ)) / Real.sqrt ((N : ℝ) * H_cut) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun a ha _ =>
            div_nonneg (mul_nonneg (by norm_num) (div_nonneg (hSa_bd a ha).1 (Nat.cast_nonneg _))) (Real.sqrt_nonneg _)
      _ = 3 * (∑ a ∈ Fam, Sa a / (a : ℝ)) * (1 / Real.sqrt ((N : ℝ) * H_cut)) := by
          rw [← Finset.sum_div, ← Finset.mul_sum, div_eq_mul_one_div]
      _ ≤ 3 * ((2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (2 * L + 1)) * (L ^ (D_cut / 2) / (N : ℝ)) := by
          rw [hInv_sqrt_NH]; gcongr
      _ ≤ L ^ (-γ) := by
          rw [Real.rpow_neg hLpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos γ)]
          have hLmul : L ^ (D_cut / 2) * L ^ γ = L ^ (D_cut / 2 + γ) := (Real.rpow_add hLpos _ _).symm
          calc 3 * ((2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (2 * L + 1)) * (L ^ (D_cut / 2) / (N : ℝ)) * L ^ γ
              = (3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (2 * L + 1) * (L ^ (D_cut / 2) * L ^ γ)) / (N : ℝ) := by ring
            _ = (3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k * (2 * L + 1) * L ^ (D_cut / 2 + γ)) / (N : ℝ) := by rw [hLmul]
            _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hrnd_small hNpos.le
            _ = 1 := div_self hNpos.ne'
  -- PART 3: Dyadic shell bound on Fam_good via cor106_ii_subset_abs_sum_box
  set R_max : ℕ := ⌈D_cut * Real.log L / Real.log 2⌉₊ + 2
  have h2R_ge : L ^ D_cut ≤ (2 : ℝ) ^ R_max := by
    have h1 : D_cut * Real.log L / Real.log 2 ≤ (R_max : ℝ) := by
      have := Nat.le_ceil (D_cut * Real.log L / Real.log 2)
      push_cast [R_max]; linarith
    have h2 : D_cut * Real.log L ≤ (R_max : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp h1
    rw [Real.rpow_def_of_pos hLpos, ← Real.rpow_natCast (2 : ℝ) R_max,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hNR_le_H : (N : ℝ) / (2 : ℝ) ^ R_max ≤ H_cut := by
    dsimp only [H_cut]; rw [Real.rpow_neg hLpos.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hNpos.le (Real.rpow_pos_of_pos hLpos D_cut) h2R_ge
  set S_L : ℕ → Finset ℕ := fun r => Fam_good.filter (fun a =>
    (J a).2 ≤ (N : ℝ) - (J a).1 ∧ (N : ℝ) / (2 : ℝ) ^ (r + 1) < (J a).2 ∧ (J a).2 ≤ (N : ℝ) / (2 : ℝ) ^ r)
  set S_R : ℕ → Finset ℕ := fun r => Fam_good.filter (fun a =>
    (N : ℝ) - (J a).1 < (J a).2 ∧ (N : ℝ) / (2 : ℝ) ^ (r + 1) < (N : ℝ) - (J a).1 ∧
    (N : ℝ) - (J a).1 ≤ (N : ℝ) / (2 : ℝ) ^ r)
  have hcover : Fam_good ⊆ (Finset.range R_max).biUnion (fun r => S_L r ∪ S_R r) := by
    intro a ha
    have haBig := (Finset.mem_filter.mp ha).1
    have haFam := (Finset.mem_filter.mp haBig).1
    have hJa := hJ a haFam
    have hHgt := (hxy'_bounds a haBig).2.2.2
    have hHleN : H_of a ≤ (N : ℝ) := (min_le_left _ _).trans hJa.2.2.1
    obtain ⟨r, hr, h1, h2⟩ := exists_dyadic_shell hNpos R_max (lt_of_le_of_lt hNR_le_H hHgt) hHleN
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, ?_⟩
    by_cases hside : (J a).2 ≤ (N : ℝ) - (J a).1
    · rw [show H_of a = (J a).2 from min_eq_left hside] at h1 h2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hside, h1, h2⟩)
    · have hgt : (N : ℝ) - (J a).1 < (J a).2 := lt_of_not_ge hside
      rw [show H_of a = (N : ℝ) - (J a).1 from min_eq_right hgt.le] at h1 h2
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hgt, h1, h2⟩)
  set diff_int : ℕ → ℝ := fun a =>
    (∑ p ∈ (Finset.Icc (u₁ a) (u₂ a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
    Sa a * ((u₂ a - u₁ a : ℕ) : ℝ) / (a : ℝ)
  have hΛ_bound : (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 ≤ K_Λ * Real.log L := by
    have hsum_lam : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by
      calc ∑ i : Fin k, lam ((i : ℕ) + 1)
          ≤ ∑ _i : Fin k, (7 : ℝ) ^ k * B * Real.log L := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp only [lam]; rw [Nat.add_sub_cancel]
            have hpow : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ k :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt i.isLt)
            gcongr
        _ = (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by simp [nsmul_eq_mul]; ring
    have hdiv : (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 ≤ 2 * (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by
      rw [div_le_iff₀ hlog2_pos]
      have : (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L = (2 * (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L) * (1 / 2) := by ring
      calc ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ (2 * (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L) * (1 / 2) := by linarith
        _ ≤ (2 * (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2_gt_half (by positivity)
    dsimp only [K_Λ]; nlinarith
  have hRmax_le : (R_max : ℝ) ≤ (4 * D_cut + 3) * Real.log L := by
    have h1 : (⌈D_cut * Real.log L / Real.log 2⌉₊ : ℝ) < D_cut * Real.log L / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : D_cut * Real.log L / Real.log 2 ≤ 2 * D_cut * Real.log L := by
      rw [div_le_iff₀ hlog2_pos]
      have hDL_nn : 0 ≤ 2 * D_cut * Real.log L := by positivity
      calc D_cut * Real.log L = (2 * D_cut * Real.log L) * (1 / 2) := by ring
        _ ≤ (2 * D_cut * Real.log L) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2_gt_half hDL_nn
    push_cast [R_max]; nlinarith
  have hshell_L : ∀ r ∈ Finset.range R_max,
      ∑ a ∈ S_L r, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a) ≤
        2 * K_abs * K_Λ * (Real.log L) ^ 3 * L ^ (5 / 2 - C - E_exp / 2) := by
    intro r _
    by_cases hne : (S_L r).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have ha₀_g := (Finset.mem_filter.mp ha₀).1
      have ha₀_p := (Finset.mem_filter.mp ha₀).2
      have hHgt₀ := (hxy'_bounds a₀ (Finset.mem_filter.mp ha₀_g).1).2.2.2
      rw [show H_of a₀ = (J a₀).2 from min_eq_left ha₀_p.1] at hHgt₀
      have hH_le_Nr : H_cut < (N : ℝ) / (2 : ℝ) ^ r := lt_of_lt_of_le hHgt₀ ha₀_p.2.2
      set M_r : ℕ := ⌈(N : ℝ) / (2 : ℝ) ^ r⌉₊
      have hMr_ge : (N : ℝ) / (2 : ℝ) ^ r ≤ (M_r : ℝ) := Nat.le_ceil _
      have hMr_lo : L ^ (-γ₀) * (N : ℝ) ≤ (M_r : ℝ) := hη_le_H.trans (hH_le_Nr.le.trans hMr_ge)
      have hMr_hi : M_r ≤ N := Nat.ceil_le.mpr (div_le_self hNpos.le (one_le_pow₀ (by norm_num)))
      have hMr_ub : (M_r : ℝ) ≤ 4 * ((N : ℝ) / (2 : ℝ) ^ (r + 1)) := by
        have h1 : (M_r : ℝ) < (N : ℝ) / (2 : ℝ) ^ r + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (4 : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ r := hHcut_ge4.trans hH_le_Nr.le
        have h3 : 4 * ((N : ℝ) / (2 : ℝ) ^ (r + 1)) = 2 * ((N : ℝ) / (2 : ℝ) ^ r) := by rw [pow_succ]; ring
        linarith
      set u₁_L : ℕ → ℕ := fun a => if a ∈ S_L r then u₁ a else ⌈H_cut⌉₊
      set u₂_L : ℕ → ℕ := fun a => if a ∈ S_L r then u₂ a else ⌈H_cut⌉₊
      have huL : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
          L ^ (-γ₀) * (N : ℝ) ≤ (u₁_L a : ℝ) ∧ u₁_L a ≤ u₂_L a ∧
          (u₂_L a : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ) ∧ N - N ≤ u₁_L a ∧ u₂_L a ≤ M_r := by
        intro a ha
        dsimp only [u₁_L, u₂_L]
        split_ifs with haS
        · have ha_g := (Finset.mem_filter.mp haS).1
          have ha_p := (Finset.mem_filter.mp haS).2
          have ha_big := (Finset.mem_filter.mp ha_g).1
          have hu12 := (Finset.mem_filter.mp ha_g).2
          obtain ⟨hx'lo, hxy', hy'hi, _⟩ := hxy'_bounds a ha_big
          refine ⟨hη_le_H.trans (hx'lo.trans (Nat.le_ceil _)), hu12, ?_, by omega, ?_⟩
          · exact (Nat.floor_le (by linarith)).trans (hy'hi.trans (by linarith [hη_le_H]))
          · have hu2_le : (u₂ a : ℝ) ≤ (M_r : ℝ) :=
              (Nat.floor_le (by linarith)).trans ((min_le_left _ _).trans (ha_p.2.2.trans hMr_ge))
            exact_mod_cast hu2_le
        · refine ⟨hη_le_H.trans (Nat.le_ceil _), le_rfl, hH_ceil_le, by omega,
            Nat.ceil_mono hH_le_Nr.le⟩
      have hbox := hcor_box N hN1 hEven lam hFam M_r N hMr_lo hMr_hi
        (mul_le_of_le_one_left hNpos.le (Real.rpow_le_one_of_one_le_of_nonpos hL_ge1 (by linarith)))
        le_rfl (S_L r) (hFam_eq.symm ▸ (Finset.filter_subset _ _).trans
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) u₁_L u₂_L huL
      dsimp only at hbox
      have hbox_eq : ∑ a ∈ S_L r, |diff_int a| ≤
          K_abs * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
            Real.sqrt ((M_r : ℝ) * (N : ℝ)) * L ^ (5 / 2 - C - E_exp / 2) * (Real.log L) ^ 2 := by
        refine le_trans (le_of_eq ?_) hbox
        refine Finset.sum_congr rfl fun a ha => ?_
        dsimp only [diff_int, u₁_L, u₂_L, Sa]
        simp only [if_pos ha]
      have hden_lb : ∀ a ∈ S_L r, Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) ≤
          Real.sqrt ((N : ℝ) * H_of a) := fun a ha => by
        have hp := (Finset.mem_filter.mp ha).2
        dsimp only [H_of]; rw [min_eq_left hp.1]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp.2.1.le hNpos.le)
      have hden_pos : 0 < Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) :=
        Real.sqrt_pos.mpr (by positivity)
      have hratio2 : Real.sqrt ((M_r : ℝ) * (N : ℝ)) / Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) ≤ 2 := by
        rw [div_le_iff₀ hden_pos]
        have h2sq : (2 : ℝ) * Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) =
            Real.sqrt (4 * ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1)))) := by
          symm
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [h2sq]
        refine Real.sqrt_le_sqrt ?_
        calc (M_r : ℝ) * (N : ℝ) ≤ (4 * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) * (N : ℝ) :=
              mul_le_mul_of_nonneg_right hMr_ub hNpos.le
          _ = 4 * ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) := by ring
      calc ∑ a ∈ S_L r, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a)
          ≤ ∑ a ∈ S_L r, |diff_int a| / Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) :=
            Finset.sum_le_sum fun a ha => div_le_div_of_nonneg_left (abs_nonneg _) hden_pos (hden_lb a ha)
        _ = (∑ a ∈ S_L r, |diff_int a|) / Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) :=
            (Finset.sum_div _ _ _).symm
        _ ≤ (K_abs * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
              Real.sqrt ((M_r : ℝ) * (N : ℝ)) * L ^ (5 / 2 - C - E_exp / 2) * (Real.log L) ^ 2) /
              Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) :=
            div_le_div_of_nonneg_right hbox_eq hden_pos.le
        _ = K_abs * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
              (Real.sqrt ((M_r : ℝ) * (N : ℝ)) / Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1)))) *
              L ^ (5 / 2 - C - E_exp / 2) * (Real.log L) ^ 2 := by ring
        _ ≤ K_abs * (K_Λ * Real.log L) * 2 * L ^ (5 / 2 - C - E_exp / 2) * (Real.log L) ^ 2 := by gcongr
        _ = 2 * K_abs * K_Λ * (Real.log L) ^ 3 * L ^ (5 / 2 - C - E_exp / 2) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  have hshell_R : ∀ r ∈ Finset.range R_max,
      ∑ a ∈ S_R r, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a) ≤
        2 * K_abs * K_Λ * (Real.log L) ^ 3 * L ^ (5 / 2 - C - E_exp / 2) := by
    intro r _
    by_cases hne : (S_R r).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have ha₀_g := (Finset.mem_filter.mp ha₀).1
      have ha₀_p := (Finset.mem_filter.mp ha₀).2
      have hHgt₀ := (hxy'_bounds a₀ (Finset.mem_filter.mp ha₀_g).1).2.2.2
      rw [show H_of a₀ = (N : ℝ) - (J a₀).1 from min_eq_right ha₀_p.1.le] at hHgt₀
      have hH_le_Nr : H_cut < (N : ℝ) / (2 : ℝ) ^ r := lt_of_lt_of_le hHgt₀ ha₀_p.2.2
      set M_r : ℕ := ⌈(N : ℝ) / (2 : ℝ) ^ r⌉₊
      have hMr_ge : (N : ℝ) / (2 : ℝ) ^ r ≤ (M_r : ℝ) := Nat.le_ceil _
      have hMr_lo : L ^ (-γ₀) * (N : ℝ) ≤ (M_r : ℝ) := hη_le_H.trans (hH_le_Nr.le.trans hMr_ge)
      have hMr_hi : M_r ≤ N := Nat.ceil_le.mpr (div_le_self hNpos.le (one_le_pow₀ (by norm_num)))
      have hMr_ub : (M_r : ℝ) ≤ 4 * ((N : ℝ) / (2 : ℝ) ^ (r + 1)) := by
        have h1 : (M_r : ℝ) < (N : ℝ) / (2 : ℝ) ^ r + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (4 : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ r := hHcut_ge4.trans hH_le_Nr.le
        have h3 : 4 * ((N : ℝ) / (2 : ℝ) ^ (r + 1)) = 2 * ((N : ℝ) / (2 : ℝ) ^ r) := by rw [pow_succ]; ring
        linarith
      set u_dR : ℕ := N - ⌈H_cut⌉₊
      have hu_dR_lo : L ^ (-γ₀) * (N : ℝ) ≤ (u_dR : ℝ) := by
        have h1 : ⌈H_cut⌉₊ ≤ N := Nat.ceil_le.mpr hH_ltN.le
        rw [Nat.cast_sub h1]
        have h2 : (⌈H_cut⌉₊ : ℝ) < H_cut + 1 := Nat.ceil_lt_add_one hH_pos.le
        have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
        linarith [hη_le_H, hH_le_N16]
      have hu_dR_hi : (u_dR : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ) := by
        have h1 : ⌈H_cut⌉₊ ≤ N := Nat.ceil_le.mpr hH_ltN.le
        rw [Nat.cast_sub h1]; linarith [hη_le_H, Nat.le_ceil H_cut]
      have hu_dR_mr : N - M_r ≤ u_dR := by
        have : ⌈H_cut⌉₊ ≤ M_r := Nat.ceil_mono hH_le_Nr.le
        dsimp only [u_dR]; omega
      set u₁_R : ℕ → ℕ := fun a => if a ∈ S_R r then u₁ a else u_dR
      set u₂_R : ℕ → ℕ := fun a => if a ∈ S_R r then u₂ a else u_dR
      have huR : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
          L ^ (-γ₀) * (N : ℝ) ≤ (u₁_R a : ℝ) ∧ u₁_R a ≤ u₂_R a ∧
          (u₂_R a : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ) ∧ N - M_r ≤ u₁_R a ∧ u₂_R a ≤ N := by
        intro a ha
        dsimp only [u₁_R, u₂_R]
        split_ifs with haS
        · have ha_g := (Finset.mem_filter.mp haS).1
          have ha_p := (Finset.mem_filter.mp haS).2
          have ha_big := (Finset.mem_filter.mp ha_g).1
          have hu12 := (Finset.mem_filter.mp ha_g).2
          obtain ⟨hx'lo, hxy', hy'hi, _⟩ := hxy'_bounds a ha_big
          refine ⟨hη_le_H.trans (hx'lo.trans (Nat.le_ceil _)), hu12,
            (Nat.floor_le (by linarith)).trans (hy'hi.trans (by linarith [hη_le_H])), ?_, ?_⟩
          · have h1 : ((N - M_r : ℕ) : ℝ) ≤ (u₁ a : ℝ) := by
              rw [Nat.cast_sub hMr_hi]
              calc (N : ℝ) - (M_r : ℝ) ≤ (J a).1 := by linarith [ha_p.2.2, hMr_ge]
                _ ≤ x' a := le_max_left _ _
                _ ≤ (u₁ a : ℝ) := Nat.le_ceil _
            exact_mod_cast h1
          · have hu2_le : (u₂ a : ℝ) ≤ (N : ℝ) :=
              (Nat.floor_le (by linarith)).trans (by linarith [hy'hi, hH_pos])
            exact_mod_cast hu2_le
        · exact ⟨hu_dR_lo, le_rfl, hu_dR_hi, hu_dR_mr, Nat.sub_le N _⟩
      have hbox := hcor_box N hN1 hEven lam hFam N M_r
        (mul_le_of_le_one_left hNpos.le (Real.rpow_le_one_of_one_le_of_nonpos hL_ge1 (by linarith)))
        le_rfl hMr_lo hMr_hi (S_R r) (hFam_eq.symm ▸ (Finset.filter_subset _ _).trans
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) u₁_R u₂_R huR
      dsimp only at hbox
      have hbox_eq : ∑ a ∈ S_R r, |diff_int a| ≤
          K_abs * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
            Real.sqrt ((N : ℝ) * (M_r : ℝ)) * L ^ (5 / 2 - C - E_exp / 2) * (Real.log L) ^ 2 := by
        refine le_trans (le_of_eq ?_) hbox
        refine Finset.sum_congr rfl fun a ha => ?_
        dsimp only [diff_int, u₁_R, u₂_R, Sa]
        simp only [if_pos ha]
      have hden_lb : ∀ a ∈ S_R r, Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) ≤
          Real.sqrt ((N : ℝ) * H_of a) := fun a ha => by
        have hp := (Finset.mem_filter.mp ha).2
        dsimp only [H_of]; rw [min_eq_right hp.1.le]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp.2.1.le hNpos.le)
      have hden_pos : 0 < Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) :=
        Real.sqrt_pos.mpr (by positivity)
      have hratio2 : Real.sqrt ((N : ℝ) * (M_r : ℝ)) / Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) ≤ 2 := by
        rw [div_le_iff₀ hden_pos]
        have h2sq : (2 : ℝ) * Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) =
            Real.sqrt (4 * ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1)))) := by
          symm
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [h2sq]
        refine Real.sqrt_le_sqrt ?_
        calc (N : ℝ) * (M_r : ℝ) ≤ (N : ℝ) * (4 * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) :=
              mul_le_mul_of_nonneg_left hMr_ub hNpos.le
          _ = 4 * ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) := by ring
      calc ∑ a ∈ S_R r, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a)
          ≤ ∑ a ∈ S_R r, |diff_int a| / Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) :=
            Finset.sum_le_sum fun a ha => div_le_div_of_nonneg_left (abs_nonneg _) hden_pos (hden_lb a ha)
        _ = (∑ a ∈ S_R r, |diff_int a|) / Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) :=
            (Finset.sum_div _ _ _).symm
        _ ≤ (K_abs * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
              Real.sqrt ((N : ℝ) * (M_r : ℝ)) * L ^ (5 / 2 - C - E_exp / 2) * (Real.log L) ^ 2) /
              Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1))) :=
            div_le_div_of_nonneg_right hbox_eq hden_pos.le
        _ = K_abs * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
              (Real.sqrt ((N : ℝ) * (M_r : ℝ)) / Real.sqrt ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (r + 1)))) *
              L ^ (5 / 2 - C - E_exp / 2) * (Real.log L) ^ 2 := by ring
        _ ≤ K_abs * (K_Λ * Real.log L) * 2 * L ^ (5 / 2 - C - E_exp / 2) * (Real.log L) ^ 2 := by gcongr
        _ = 2 * K_abs * K_Λ * (Real.log L) ^ 3 * L ^ (5 / 2 - C - E_exp / 2) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  have hGood_int : ∑ a ∈ Fam_good, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a) ≤ L ^ (-γ) := by
    have hpow_eq : L ^ (5 / 2 - C - E_exp / 2) = L ^ (-ε_save) * L ^ (-γ) := by
      rw [← Real.rpow_add hLpos]; congr 1; dsimp only [E_exp, ε_save]; ring
    have hsum_u : ∑ a ∈ Fam_good, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a) ≤
        ∑ r ∈ Finset.range R_max,
          ((∑ a ∈ S_L r, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a)) +
           (∑ a ∈ S_R r, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a))) := by
      have h1 : ∑ a ∈ Fam_good, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a) ≤
          ∑ a ∈ (Finset.range R_max).biUnion (fun r => S_L r ∪ S_R r),
            |diff_int a| / Real.sqrt ((N : ℝ) * H_of a) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      have h2_all : ∀ I : Finset ℕ,
          ∑ a ∈ I.biUnion (fun r => S_L r ∪ S_R r),
            |diff_int a| / Real.sqrt ((N : ℝ) * H_of a) ≤
          ∑ r ∈ I, ∑ a ∈ S_L r ∪ S_R r,
            |diff_int a| / Real.sqrt ((N : ℝ) * H_of a) := by
        intro I
        induction I using Finset.induction_on with
        | empty => simp
        | @insert r I hr ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hr]
          have hu := Finset.sum_union_inter (s₁ := S_L r ∪ S_R r)
            (s₂ := I.biUnion (fun r => S_L r ∪ S_R r))
            (f := fun a => |diff_int a| / Real.sqrt ((N : ℝ) * H_of a))
          have hi : 0 ≤ ∑ a ∈ (S_L r ∪ S_R r) ∩ I.biUnion (fun r => S_L r ∪ S_R r),
              |diff_int a| / Real.sqrt ((N : ℝ) * H_of a) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
      have h2 := h2_all (Finset.range R_max)
      refine (h1.trans h2).trans (Finset.sum_le_sum fun r _ => ?_)
      have hu := Finset.sum_union_inter (s₁ := S_L r) (s₂ := S_R r)
        (f := fun a => |diff_int a| / Real.sqrt ((N : ℝ) * H_of a))
      have hi : 0 ≤ ∑ a ∈ S_L r ∩ S_R r, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    calc ∑ a ∈ Fam_good, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a)
        ≤ ∑ _r ∈ Finset.range R_max,
            (4 * K_abs * K_Λ * (Real.log L) ^ 3 * L ^ (5 / 2 - C - E_exp / 2)) :=
          hsum_u.trans (Finset.sum_le_sum fun r hr => by linarith [hshell_L r hr, hshell_R r hr])
      _ = (R_max : ℝ) * (4 * K_abs * K_Λ * (Real.log L) ^ 3 * L ^ (5 / 2 - C - E_exp / 2)) := by
          simp [nsmul_eq_mul]
      _ ≤ ((4 * D_cut + 3) * Real.log L) *
            (4 * K_abs * K_Λ * (Real.log L) ^ 3 * L ^ (5 / 2 - C - E_exp / 2)) := by gcongr
      _ = (K_shell * (Real.log L) ^ 4 * L ^ (-ε_save)) * L ^ (-γ) := by
          rw [hpow_eq]; dsimp only [K_shell]; ring
      _ ≤ 1 * L ^ (-γ) := mul_le_mul_of_nonneg_right hsh_small (by positivity)
      _ = L ^ (-γ) := one_mul _
  -- Combine Parts 1, 2, and 3
  have hReg2 : ∑ a ∈ Fam_big, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| /
        Real.sqrt ((N : ℝ) * H_of a) ≤
      (4 * (2 : ℝ) ^ k + 6 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k) * L ^ (-γ - 3) + 2 * L ^ (-γ) := by
    have htri1 : ∑ a ∈ Fam_big, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| /
          Real.sqrt ((N : ℝ) * H_of a) ≤
        (∑ a ∈ Fam_big, |(R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)) -
          (R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ))| / Real.sqrt ((N : ℝ) * H_of a)) +
        (∑ a ∈ Fam_big, |R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)| /
          Real.sqrt ((N : ℝ) * H_of a)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have hsub := abs_add_le
        ((R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)) -
          (R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)))
        (R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ))
      simpa using hsub
    have hsplit_sg : ∑ a ∈ Fam_big, |R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)| /
          Real.sqrt ((N : ℝ) * H_of a) =
        (∑ a ∈ Fam_good, |R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)| /
          Real.sqrt ((N : ℝ) * H_of a)) +
        (∑ a ∈ Fam_short, |R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)| /
          Real.sqrt ((N : ℝ) * H_of a)) :=
      (Finset.sum_filter_add_sum_filter_not Fam_big (fun a => u₁ a ≤ u₂ a) _).symm
    have htri2 : ∑ a ∈ Fam_good, |R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)| /
          Real.sqrt ((N : ℝ) * H_of a) ≤
        (∑ a ∈ Fam_good, |(R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)) - diff_int a| /
          Real.sqrt ((N : ℝ) * H_of a)) +
        (∑ a ∈ Fam_good, |diff_int a| / Real.sqrt ((N : ℝ) * H_of a)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      simpa using abs_add_le ((R a (x' a) (y' a) - Sa a * (y' a - x' a) / (a : ℝ)) - diff_int a) (diff_int a)
    linarith [htri1, hTrim_err, hsplit_sg, htri2, hRnd_and_short, hGood_int]
  change ∑ a ∈ Fam, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| /
    Real.sqrt ((N : ℝ) * H_of a) ≤ 4 * L ^ (-γ)
  rw [hFam_split]
  have hsmall_comb : (4 * (2 : ℝ) ^ k + 3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k) * L ^ (-γ - 3) +
      (4 * (2 : ℝ) ^ k + 6 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k) * L ^ (-γ - 3) ≤ 2 * L ^ (-γ) := by
    have h1 : (4 * (2 : ℝ) ^ k + 3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k) +
        (4 * (2 : ℝ) ^ k + 6 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k) ≤ 2 * K_small := by
      dsimp only [K_small]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k,
        pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1), pow_pos (by norm_num : (0 : ℝ) < 6) k]
    calc _ = ((4 * (2 : ℝ) ^ k + 3 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k) +
              (4 * (2 : ℝ) ^ k + 6 * (2 : ℝ) ^ (k + 1) * (6 : ℝ) ^ k)) * L ^ (-γ - 3) := by ring
      _ ≤ (2 * K_small) * L ^ (-γ - 3) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * (K_small * L ^ (-γ - 3)) := by ring
      _ ≤ 2 * L ^ (-γ) := by linarith [hKsmall_L]
  linarith [hReg1, hReg2, hsmall_comb]

end KcThm111

theorem Conjectures.Goldbach.KcTargetThm111WeightedSup : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (γ : ℝ), 0 < γ → ∀ k : ℕ, 6 + 4 * γ < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  let L := Real.log (N : ℝ);
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
  let R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
  let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
  ∀ J : ℕ → ℝ × ℝ, (∀ a ∈ (Finset.Icc 1 N).filter inA, 0 ≤ (J a).1 ∧ (J a).1 ≤ (J a).2 ∧ (J a).2 ≤ (N : ℝ) ∧
      0 < min ((J a).2) ((N : ℝ) - (J a).1)) →
    ∑ a ∈ (Finset.Icc 1 N).filter inA, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| /
      Real.sqrt ((N : ℝ) * min ((J a).2) ((N : ℝ) - (J a).1)) ≤ C₀ * L ^ (-γ)) := by
  exact KcThm111.thm111_weighted_sup_of_grh (fun Q _ χ s hs0 hs1 hz => LFunction_eq_zero_re Q χ s hs0 hs1 hz)
