import Mathlib
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/-
Adapted from Conjectures.Goldbach.BinaryChowlaMoebius, Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
(commit 3f6f61a2, author xilin3), Conjectures.Goldbach.ChowlaReflectedExceptionalPairs (commit b5245cfb,
author l1ssandra), and the odd-target doubling reduction of Conjectures.Goldbach.KcRadicalChowlaMoebius
(commit cad59ee5, author furdust02), all Apache-2.0.
-/

namespace ChowlaTop

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical

noncomputable section

/-! ### Part 1: Elementary arithmetic & pool invariance helpers -/

/-- Upper bound on the squarefree divisor reciprocal sum `∑_{g ∣ H, sqfree} 1/g ≤ 16 * log H`,
uniform over all integers `H ≥ 4` (including primorials). -/
lemma sum_squarefree_divisors_inv_le (H : ℕ) (hH : 4 ≤ H)
    (hcard : (H.primeFactors.card : ℝ) ≤ 2 * Real.log (H : ℝ))
    (hsq_eq : H.divisors.filter Squarefree =
      H.primeFactors.powerset.image (fun S => ∏ p ∈ S, p))
    (hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (H.primeFactors.powerset : Set (Finset ℕ))) :
    ∑ g ∈ H.divisors.filter Squarefree, (1 : ℝ) / (g : ℝ) ≤ 16 * Real.log (H : ℝ) := by
  set L : ℝ := Real.log (H : ℝ)
  have hL1 : 1 ≤ L := by
    have h4 : Real.exp 1 ≤ (H : ℝ) := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (H : ℝ) := Real.log_le_log (Real.exp_pos 1) h4
  have hLpos : 0 < L := by linarith
  have hprod_eq : ∑ g ∈ H.divisors.filter Squarefree, (1 : ℝ) / (g : ℝ) =
      ∏ p ∈ H.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) := by
    rw [hsq_eq, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    have h1 := Finset.prod_one_add (s := H.primeFactors) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    rw [h1]
    refine sum_congr rfl fun S _ => ?_
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    exact prod_congr rfl fun p _ => (one_div (p : ℝ)).symm
  rw [hprod_eq]
  set K : ℕ := ⌊L⌋₊
  have hsplit : ∏ p ∈ H.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) =
      (∏ p ∈ H.primeFactors.filter (fun p => p ≤ K), (1 + (1 : ℝ) / (p : ℝ))) *
      (∏ p ∈ H.primeFactors.filter (fun p => ¬ p ≤ K), (1 + (1 : ℝ) / (p : ℝ))) :=
    (Finset.prod_filter_mul_prod_filter_not H.primeFactors (fun p => p ≤ K) _).symm
  rw [hsplit]
  have hsmall : ∏ p ∈ H.primeFactors.filter (fun p => p ≤ K), (1 + (1 : ℝ) / (p : ℝ)) ≤ L + 1 := by
    have hsub : H.primeFactors.filter (fun p => p ≤ K) ⊆ Icc 1 K := fun p hp => by
      rcases mem_filter.mp hp with ⟨hpf, hle⟩
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).one_le, hle⟩
    have hle1 : ∏ p ∈ H.primeFactors.filter (fun p => p ≤ K), (1 + (1 : ℝ) / (p : ℝ)) ≤
        ∏ n ∈ Icc 1 K, (1 + (1 : ℝ) / (n : ℝ)) := by
      rw [← Finset.prod_sdiff hsub]
      have hge1 : ∀ s : Finset ℕ, (1 : ℝ) ≤ ∏ n ∈ s, (1 + (1 : ℝ) / (n : ℝ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h1 : (1 : ℝ) ≤ 1 + (1 : ℝ) / (a : ℝ) := by
            have : (0 : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by positivity
            linarith
          nlinarith
      have hnn : (0 : ℝ) ≤ ∏ p ∈ H.primeFactors.filter (fun p => p ≤ K), (1 + (1 : ℝ) / (p : ℝ)) :=
        Finset.prod_nonneg fun p _ => by
          have : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by positivity
          linarith
      calc ∏ p ∈ H.primeFactors.filter (fun p => p ≤ K), (1 + (1 : ℝ) / (p : ℝ))
          = 1 * ∏ p ∈ H.primeFactors.filter (fun p => p ≤ K), (1 + (1 : ℝ) / (p : ℝ)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hge1 _) hnn
    have htele : ∀ m : ℕ, ∏ n ∈ Icc 1 m, (1 + (1 : ℝ) / (n : ℝ)) = (m : ℝ) + 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnm : m + 1 ∉ Icc 1 m := by simp
        rw [hIcc, Finset.prod_insert hnm, ih]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hm1]
    rw [htele K] at hle1
    exact hle1.trans (by linarith [Nat.floor_le hLpos.le])
  have hlarge : ∏ p ∈ H.primeFactors.filter (fun p => ¬ p ≤ K), (1 + (1 : ℝ) / (p : ℝ)) ≤ 8 := by
    have hle_exp : ∏ p ∈ H.primeFactors.filter (fun p => ¬ p ≤ K), (1 + (1 : ℝ) / (p : ℝ)) ≤
        ∏ _p ∈ H.primeFactors.filter (fun p => ¬ p ≤ K), Real.exp (1 / L) := by
      gcongr with p hp
      have hgt : K < p := Nat.lt_of_not_le (mem_filter.mp hp).2
      have hLp : L < (p : ℝ) := by
        have h1 : L < (K : ℝ) + 1 := Nat.lt_floor_add_one L
        have h2 : (K : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
        linarith
      have h1 : 1 + (1 : ℝ) / (p : ℝ) ≤ Real.exp (1 / (p : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (p : ℝ))]
      have h2 : Real.exp (1 / (p : ℝ)) ≤ Real.exp (1 / L) :=
        Real.exp_le_exp.mpr (one_div_le_one_div_of_le hLpos hLp.le)
      exact h1.trans h2
    have hcard_sub : ((H.primeFactors.filter (fun p => ¬ p ≤ K)).card : ℝ) ≤ 2 * L :=
      (by exact_mod_cast card_filter_le _ _ : ((H.primeFactors.filter (fun p => ¬ p ≤ K)).card : ℝ) ≤
        (H.primeFactors.card : ℝ)).trans hcard
    have hexp2 : Real.exp 2 ≤ 8 := by
      have h1 : Real.exp 1 ≤ 2.8 := by linarith [Real.exp_one_lt_d9]
      have h2 : (Real.exp 1) ^ 2 ≤ (2.8 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg 1) h1 2
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    calc ∏ p ∈ H.primeFactors.filter (fun p => ¬ p ≤ K), (1 + (1 : ℝ) / (p : ℝ))
        ≤ ∏ _p ∈ H.primeFactors.filter (fun p => ¬ p ≤ K), Real.exp (1 / L) := hle_exp
      _ = (Real.exp (1 / L)) ^ (H.primeFactors.filter (fun p => ¬ p ≤ K)).card := by simp
      _ = Real.exp (((H.primeFactors.filter (fun p => ¬ p ≤ K)).card : ℝ) * (1 / L)) :=
          (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by
          rw [mul_one_div, div_le_iff₀ hLpos]; exact hcard_sub)
      _ ≤ 8 := hexp2
  calc (∏ p ∈ H.primeFactors.filter (fun p => p ≤ K), (1 + (1 : ℝ) / (p : ℝ))) *
        (∏ p ∈ H.primeFactors.filter (fun p => ¬ p ≤ K), (1 + (1 : ℝ) / (p : ℝ)))
      ≤ (L + 1) * 8 := mul_le_mul hsmall hlarge (prod_nonneg fun _ _ => by positivity) (by linarith)
    _ ≤ 16 * L := by linarith

/-- Elementary dyadic halving decomposition of `Ioc W U` into exact dyadic blocks `Ioc M (2 * M)`
(with `W ≤ M`), at most `T` singletons, and a bottom remainder `Ioc W (U / 2 ^ T)` with `U / 2 ^ T < 2 * W`. -/
lemma dyadic_halving_decomp (W U : ℕ) (hW : 1 ≤ W) (f : ℕ → ℂ) :
    let u : ℕ → ℕ := fun t => U / 2 ^ t
    let T : ℕ := if W ≤ U then Nat.log 2 (U / W) else 0
    (∀ t < T, W ≤ u (t + 1) ∧ 2 * u (t + 1) ≤ U) ∧
    (W ≤ U → W ≤ u T ∧ u T < 2 * W) ∧
    ∑ m ∈ Ioc W U, f m =
      (∑ t ∈ range T, ∑ m ∈ Ioc (u (t + 1)) (2 * u (t + 1)), f m) +
      (∑ t ∈ range T, if Odd (u t) then f (u t) else 0) +
      ∑ m ∈ Ioc W (u T), f m := by
  intro u T
  have hu_step : ∀ t, u (t + 1) = u t / 2 := fun t => by
    dsimp [u]; rw [pow_succ, Nat.div_div_eq_div_mul]
  have hu_le : ∀ t, u t ≤ U := fun t => Nat.div_le_self U _
  have hstep_sum : ∀ t,
      ∑ m ∈ Ioc (u (t + 1)) (u t), f m =
        (∑ m ∈ Ioc (u (t + 1)) (2 * u (t + 1)), f m) +
        (if Odd (u t) then f (u t) else 0) := by
    intro t
    rw [hu_step t]
    rcases Nat.even_or_odd (u t) with hev | hodd
    · have h2 : 2 * (u t / 2) = u t := by rcases hev with ⟨c, hc⟩; omega
      rw [h2, if_neg (Nat.not_odd_iff_even.mpr hev), add_zero]
    · have h2 : 2 * (u t / 2) + 1 = u t := by rcases hodd with ⟨c, hc⟩; omega
      have hIoc : Ioc (u t / 2) (u t) = insert (u t) (Ioc (u t / 2) (2 * (u t / 2))) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hnm : u t ∉ Ioc (u t / 2) (2 * (u t / 2)) := by simp only [mem_Ioc]; omega
      rw [hIoc, Finset.sum_insert hnm, if_pos hodd, add_comm]
  have htele : ∀ K : ℕ, W ≤ u K →
      ∑ m ∈ Ioc W U, f m =
        (∑ t ∈ range K, ∑ m ∈ Ioc (u (t + 1)) (2 * u (t + 1)), f m) +
        (∑ t ∈ range K, if Odd (u t) then f (u t) else 0) +
        ∑ m ∈ Ioc W (u K), f m := by
    intro K
    induction K with
    | zero => intro _; simp [u]
    | succ K ih =>
      intro hWK1
      have hWK : W ≤ u K := le_trans hWK1 (by rw [hu_step K]; exact Nat.div_le_self _ 2)
      have hsplit : ∑ m ∈ Ioc W (u K), f m =
          (∑ m ∈ Ioc W (u (K + 1)), f m) + ∑ m ∈ Ioc (u (K + 1)) (u K), f m := by
        have h1 : u (K + 1) ≤ u K := by rw [hu_step K]; exact Nat.div_le_self _ 2
        have hdisj : Disjoint (Ioc W (u (K + 1))) (Ioc (u (K + 1)) (u K)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_Ioc] at hx1 hx2; omega
        have hunion : Ioc W (u K) = Ioc W (u (K + 1)) ∪ Ioc (u (K + 1)) (u K) := by
          ext x; simp only [mem_Ioc, mem_union]; omega
        rw [hunion, Finset.sum_union hdisj]
      rw [ih hWK, hsplit, hstep_sum K, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  by_cases hWU : W ≤ U
  · have hT_eq : T = Nat.log 2 (U / W) := if_pos hWU
    have hUW_pos : 1 ≤ U / W := Nat.div_pos hWU hW
    have hpow_le : 2 ^ T ≤ U / W := by rw [hT_eq]; exact Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : U / W < 2 ^ (T + 1) := by rw [hT_eq]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have huT_ge : W ≤ u T := by
      dsimp [u]
      rw [Nat.le_div_iff_mul_le (by positivity)]
      calc W * 2 ^ T = 2 ^ T * W := mul_comm _ _
        _ ≤ (U / W) * W := Nat.mul_le_mul_right W hpow_le
        _ ≤ U := Nat.div_mul_le_self U W
    have huT_lt : u T < 2 * W := by
      dsimp [u]
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have h1 : U < (U / W + 1) * W := by
        have := Nat.lt_mul_div_succ U hW; linarith
      have h2 : U / W + 1 ≤ 2 ^ (T + 1) := hlt_pow
      have h3 : (U / W + 1) * W ≤ 2 ^ (T + 1) * W := Nat.mul_le_mul_right W h2
      have h4 : 2 ^ (T + 1) * W = 2 * W * 2 ^ T := by rw [pow_succ]; ring
      omega
    refine ⟨fun t ht => ⟨?_, ?_⟩, fun _ => ⟨huT_ge, huT_lt⟩, htele T huT_ge⟩
    · have hle_T : t + 1 ≤ T := ht
      have hpow : 2 ^ (t + 1) ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hle_T
      exact huT_ge.trans (Nat.div_le_div_left hpow (by positivity))
    · rw [hu_step t]
      exact (Nat.mul_div_le (u t) 2).trans (hu_le t)
  · have hT0 : T = 0 := if_neg hWU
    have hIoc_empty : Ioc W U = ∅ := by ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
    refine ⟨fun t ht => by omega, fun h => absurd h hWU, ?_⟩
    simp [hT0, u, hIoc_empty]

/-- For prime `p` coprime to `h` with `p^2 ≤ M`, the number of pairs `(m, n) ∈ Ioc M (2*M) × Ioc N (2*N)`
with `p^2 ∣ h - m * n` (and `m * n < h`) is at most `2 * M * N / p^2`. -/
lemma card_psq_dvd_diff_le {h M N p : ℕ} (hp : p.Prime) (hph : p.Coprime h)
    (hp2M : p ^ 2 ≤ M) :
    (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
      (fun mn => mn.1 * mn.2 < h ∧ p ^ 2 ∣ h - mn.1 * mn.2)).card : ℝ) ≤
      2 * ((M * N : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hper_n : ∀ n ∈ Ioc N (2 * N),
      ((Ioc M (2 * M)).filter (fun m => m * n < h ∧ p ^ 2 ∣ h - m * n)).card ≤
        M / p ^ 2 + 1 := by
    intro n _
    set S := (Ioc M (2 * M)).filter (fun m => m * n < h ∧ p ^ 2 ∣ h - m * n)
    by_cases hne : S.Nonempty
    · let m₀ := S.min' hne
      have hm₀ : m₀ ∈ S := Finset.min'_mem S hne
      have hm₀_I := mem_Ioc.mp (mem_filter.mp hm₀).1
      have hm₀_lt := (mem_filter.mp hm₀).2.1
      have hm₀_dvd := (mem_filter.mp hm₀).2.2
      have hnp : ¬ p ∣ n := by
        intro hpn
        have hp_diff : p ∣ h - m₀ * n := dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hm₀_dvd
        have hp_mn : p ∣ m₀ * n := dvd_mul_of_dvd_right hpn m₀
        have hp_h : p ∣ h := by
          have : h = (h - m₀ * n) + m₀ * n := (Nat.sub_add_cancel hm₀_lt.le).symm
          rw [this]; exact dvd_add hp_diff hp_mn
        exact hp.not_dvd_one (hph.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_h)
      have hcop_p2 : (p ^ 2).Coprime n := (hp.coprime_iff_not_dvd.mpr hnp).pow_left 2
      have hmaps : ∀ m ∈ S, (m - m₀) / p ^ 2 ∈ range (M / p ^ 2 + 1) := fun m hm => by
        have hm_I := mem_Ioc.mp (mem_filter.mp hm).1
        have hle : m₀ ≤ m := Finset.min'_le S m hm
        have hdiff_le : m - m₀ ≤ M := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdiff_le))
      have hinj : Set.InjOn (fun m => (m - m₀) / p ^ 2) (S : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ hq
        have h1_ge : m₀ ≤ m₁ := Finset.min'_le S m₁ hm₁
        have h2_ge : m₀ ≤ m₂ := Finset.min'_le S m₂ hm₂
        have hdvd_diff : ∀ m ∈ S, p ^ 2 ∣ (m - m₀) := fun m hm => by
          have hge : m₀ ≤ m := Finset.min'_le S m hm
          have hlt := (mem_filter.mp hm).2.1
          have hd := (mem_filter.mp hm).2.2
          have hsub : (m - m₀) * n = (h - m₀ * n) - (h - m * n) := by
            have hmn_le : m₀ * n ≤ m * n := Nat.mul_le_mul_right n hge
            zify [hge, hm₀_lt.le, hlt.le, hmn_le, (show h - m * n ≤ h - m₀ * n by omega)]
            ring
          have hdvd_mul : p ^ 2 ∣ (m - m₀) * n := by
            rw [hsub]; exact Nat.dvd_sub hm₀_dvd hd
          exact hcop_p2.dvd_of_dvd_mul_right hdvd_mul
        have h1_mul := Nat.div_mul_cancel (hdvd_diff m₁ hm₁)
        have h2_mul := Nat.div_mul_cancel (hdvd_diff m₂ hm₂)
        dsimp only at hq
        have heq_sub : m₁ - m₀ = m₂ - m₀ := by rw [← h1_mul, ← h2_mul, hq]
        omega
      calc S.card ≤ (range (M / p ^ 2 + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = M / p ^ 2 + 1 := Finset.card_range _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  have hfib : ((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
        (fun mn => mn.1 * mn.2 < h ∧ p ^ 2 ∣ h - mn.1 * mn.2)).card =
      ∑ n ∈ Ioc N (2 * N),
        ((Ioc M (2 * M)).filter (fun m => m * n < h ∧ p ^ 2 ∣ h - m * n)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine sum_congr rfl fun n _ => ?_
    rw [Finset.card_filter]
  have hcard_le : ((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
        (fun mn => mn.1 * mn.2 < h ∧ p ^ 2 ∣ h - mn.1 * mn.2)).card ≤
      N * (M / p ^ 2 + 1) := by
    rw [hfib]
    calc ∑ n ∈ Ioc N (2 * N),
            ((Ioc M (2 * M)).filter (fun m => m * n < h ∧ p ^ 2 ∣ h - m * n)).card
        ≤ ∑ _n ∈ Ioc N (2 * N), (M / p ^ 2 + 1) := sum_le_sum hper_n
      _ = (Ioc N (2 * N)).card * (M / p ^ 2 + 1) := by simp
      _ = N * (M / p ^ 2 + 1) := by rw [Nat.card_Ioc]; congr 1; omega
  have h2div : ((M / p ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) / ((p : ℝ) ^ 2) := by
    have h1 : 1 ≤ M / p ^ 2 := Nat.div_pos hp2M hp2_pos
    have h2 : M / p ^ 2 + 1 ≤ 2 * (M / p ^ 2) := by omega
    have h3 : ((M / p ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / ((p : ℝ) ^ 2) := by
      have hp2R : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hp2_pos
      rw [le_div_iff₀ hp2R]
      exact_mod_cast Nat.div_mul_le_self M (p ^ 2)
    have h2R : ((M / p ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * ((M / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
    calc ((M / p ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * ((M / p ^ 2 : ℕ) : ℝ) := h2R
      _ ≤ 2 * ((M : ℝ) / ((p : ℝ) ^ 2)) := by linarith
      _ = 2 * (M : ℝ) / ((p : ℝ) ^ 2) := by ring
  calc (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
          (fun mn => mn.1 * mn.2 < h ∧ p ^ 2 ∣ h - mn.1 * mn.2)).card : ℝ)
      ≤ ((N * (M / p ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = (N : ℝ) * ((M / p ^ 2 + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N : ℝ) * (2 * (M : ℝ) / ((p : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2div (Nat.cast_nonneg N)
    _ = 2 * ((M * N : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by push_cast; ring

/-- Telescoping bound `∑_{p ∈ P} 1/p^2 ≤ 2 / pMin` for any finite set of naturals `P`
with every element `≥ pMin ≥ 4`. -/
lemma sum_inv_sq_tail_le (P : Finset ℕ) {pMin : ℝ} (hpMin : 4 ≤ pMin)
    (hP : ∀ p ∈ P, pMin ≤ (p : ℝ)) :
    ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / pMin := by
  by_cases hne : P.Nonempty
  · let K := P.max' hne
    let A := ⌊pMin⌋₊
    have hA4 : 4 ≤ A := Nat.le_floor hpMin
    have hsub : P ⊆ Icc A K := fun p hp =>
      mem_Icc.mpr ⟨Nat.floor_le_of_le (hP p hp), Finset.le_max' P p hp⟩
    have hle1 : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ ∑ n ∈ Icc A K, (1 : ℝ) / ((n : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hle2 : ∑ n ∈ Icc A K, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
        ∑ n ∈ Icc A K, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      have hnA : A ≤ n := (mem_Icc.mp hn).1
      have hn2 : 2 ≤ n := by omega
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsub_eq : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) =
          1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hcast]; field_simp [hn_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]
        ring
      rw [hsub_eq, sq]
      exact one_div_le_one_div_of_le (mul_pos hn1_pos hn_pos)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hn_pos.le)
    have htele : ∀ m : ℕ, A ≤ m →
        ∑ n ∈ Icc A m, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
          (1 : ℝ) / ((A - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIcc : Icc A (m + 1) = insert (m + 1) (Icc A m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnm : m + 1 ∉ Icc A m := by simp only [mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnm, ih]
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]; ring
    have hAK : A ≤ K := (mem_Icc.mp (hsub (Finset.max'_mem P hne))).1
    rw [htele K hAK] at hle2
    have hA_sub : pMin / 2 ≤ ((A - 1 : ℕ) : ℝ) := by
      have hfl : pMin - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one pMin]
      have hcast : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ A)]; simp
      linarith
    have hdiv : (1 : ℝ) / ((A - 1 : ℕ) : ℝ) ≤ 2 / pMin := by
      have h1 : (1 : ℝ) / ((A - 1 : ℕ) : ℝ) ≤ 1 / (pMin / 2) :=
        one_div_le_one_div_of_le (by linarith) hA_sub
      rwa [one_div_div] at h1
    have hKnn : (0 : ℝ) ≤ (1 : ℝ) / (K : ℝ) := by positivity
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; positivity

end
end ChowlaTop

-- ==================== chowla_top_part2.lean ====================
-- Part 2 of ChowlaTop: Ramare Cauchy-Schwarz bridge, Vaughan smooth-rough split,
-- Type I & Type II aggregation, and main theorem assembly.
-- Assumes ChowlaCore, ChowlaBoxRamare, ChowlaPoolTypeI, ChowlaMajor, ChowlaMinor,
-- and ChowlaTop (Part 1) are already in scope.

namespace ChowlaTop

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical

noncomputable section

/-! ### Part 2: Ramare Cauchy-Schwarz bridge to `ramareEnergy = majSum + minorSum` -/

lemma nat_prime_dvd_finset_prod_top {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℕ} {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, mem_insert_of_mem hi, hpi⟩

/-- For every `v ≥ 1` and every `a ∈ ChowlaMinor.prodSet P` dividing `v`,
`∑_{a ∈ prodSet P, a ∣ v} 1 / ∏ i, (1 + ω i (v / a)) ≤ 1`, EVEN IF `v` is not squarefree! -/
lemma ramare_weight_sum_le_one {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {v : ℕ} (hv : 1 ≤ v) :
    let ω : Fin k → ℕ → ℕ := fun i n => ((P.pool i).filter (fun p => p ∣ n)).card
    ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
      (1 : ℝ) / ((∏ i : Fin k, (1 + ω i (v / a)) : ℕ) : ℝ) ≤ 1 := by
  intro ω
  have hinj : Set.InjOn (fun tup : Fin k → ℕ => ∏ i : Fin k, tup i)
      (Fintype.piFinset P.pool : Set (Fin k → ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := Fintype.mem_piFinset.mp (Finset.mem_coe.mp ht₁)
    have h2 := Fintype.mem_piFinset.mp (Finset.mem_coe.mp ht₂)
    funext i
    have hpr := P.prime_mem i (t₁ i) (h1 i)
    have hdvd : t₁ i ∣ ∏ j : Fin k, t₂ j := by
      have hdv1 : t₁ i ∣ ∏ j : Fin k, t₁ j := Finset.dvd_prod_of_mem t₁ (mem_univ i)
      dsimp only at heq; rwa [heq] at hdv1
    have hex : ∃ j ∈ (univ : Finset (Fin k)), t₁ i ∣ t₂ j :=
      nat_prime_dvd_finset_prod_top hpr hdvd
    obtain ⟨j, _, hj⟩ := hex
    have heq_p : t₁ i = t₂ j := (((P.prime_mem j (t₂ j) (h2 j)).dvd_iff_eq hpr.ne_one).mp hj).symm
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint_pools i j hne) (h1 i) (heq_p ▸ h2 j)
    subst hij; exact heq_p
  have hcard_le : ((ChowlaMinor.prodSet P).filter (fun a => a ∣ v)).card ≤ ∏ i : Fin k, ω i v := by
    have hsub : (ChowlaMinor.prodSet P).filter (fun a => a ∣ v) ⊆
        (Fintype.piFinset (fun i : Fin k => (P.pool i).filter (fun p => p ∣ v))).image
          (fun tup => ∏ i : Fin k, tup i) := by
      intro a ha
      rcases mem_filter.mp ha with ⟨haP, hav⟩
      rcases mem_image.mp haP with ⟨tup, htup, rfl⟩
      refine mem_image.mpr ⟨tup, Fintype.mem_piFinset.mpr fun i => ?_, rfl⟩
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp htup i,
        dvd_trans (Finset.dvd_prod_of_mem tup (mem_univ i)) hav⟩
    calc ((ChowlaMinor.prodSet P).filter (fun a => a ∣ v)).card
        ≤ ((Fintype.piFinset (fun i : Fin k => (P.pool i).filter (fun p => p ∣ v))).image
            (fun tup => ∏ i : Fin k, tup i)).card := card_le_card hsub
      _ ≤ (Fintype.piFinset (fun i : Fin k => (P.pool i).filter (fun p => p ∣ v))).card :=
          card_image_le
      _ = ∏ i : Fin k, ω i v := Fintype.card_piFinset _
  by_cases hempty : ((ChowlaMinor.prodSet P).filter (fun a => a ∣ v)).card = 0
  · rw [Finset.card_eq_zero.mp hempty, sum_empty]; norm_num
  · have hprod_pos : 0 < ∏ i : Fin k, ω i v := by omega
    have hω_le : ∀ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
        ∏ i : Fin k, ω i v ≤ ∏ i : Fin k, (1 + ω i (v / a)) := by
      intro a ha
      rcases mem_filter.mp ha with ⟨haP, hav⟩
      rcases mem_image.mp haP with ⟨tup, htup, rfl⟩
      have hmem := Fintype.mem_piFinset.mp htup
      gcongr with i _
      have herase : ((P.pool i).filter (fun p => p ∣ v)).erase (tup i) ⊆
          (P.pool i).filter (fun p => p ∣ v / ∏ j : Fin k, tup j) := by
        intro p hp
        rcases mem_erase.mp hp with ⟨hne, hpv⟩
        rcases mem_filter.mp hpv with ⟨hp_pool, hp_dvd⟩
        refine mem_filter.mpr ⟨hp_pool, ?_⟩
        have hpr := P.prime_mem i p hp_pool
        have hcop_a : p.Coprime (∏ j : Fin k, tup j) := by
          refine Nat.Coprime.prod_right fun j _ => ?_
          have hj_pr := P.prime_mem j (tup j) (hmem j)
          refine (Nat.coprime_primes hpr hj_pr).mpr ?_
          intro heq
          by_cases hij : i = j
          · subst hij; exact hne heq
          · exact Finset.disjoint_left.mp (P.disjoint_pools i j hij) hp_pool (heq ▸ hmem j)
        have hmul : (∏ j : Fin k, tup j) * (v / ∏ j : Fin k, tup j) = v := Nat.mul_div_cancel' hav
        rw [← hmul] at hp_dvd
        exact hcop_a.dvd_of_dvd_mul_left hp_dvd
      have h1 : ω i v - 1 ≤ ω i (v / ∏ j : Fin k, tup j) := by
        calc ω i v - 1 ≤ (((P.pool i).filter (fun p => p ∣ v)).erase (tup i)).card :=
              Finset.pred_card_le_card_erase
          _ ≤ ω i (v / ∏ j : Fin k, tup j) := card_le_card herase
      omega
    have hprod_posR : (0 : ℝ) < ((∏ i : Fin k, ω i v : ℕ) : ℝ) := by exact_mod_cast hprod_pos
    calc ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
            (1 : ℝ) / ((∏ i : Fin k, (1 + ω i (v / a)) : ℕ) : ℝ)
        ≤ ∑ _a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
            (1 : ℝ) / ((∏ i : Fin k, ω i v : ℕ) : ℝ) :=
          sum_le_sum fun a ha =>
            one_div_le_one_div_of_le hprod_posR (by exact_mod_cast hω_le a ha)
      _ = (((ChowlaMinor.prodSet P).filter (fun a => a ∣ v)).card : ℝ) /
            ((∏ i : Fin k, ω i v : ℕ) : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := (div_le_one hprod_posR).mpr (by exact_mod_cast hcard_le)

set_option maxHeartbeats 800000 in
/-- Bridge from a bilinear dyadic box `Ioc M (2 * M) × Ioc N (2 * N)` with a factorizable
Ramare-active target weight `F` to `ramareEnergy` + `p^2`-excision error. -/
lemma ramare_cs_energy_bound {k h M N K_j : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N ≤ h)
    {Cβ pMin E_bd : ℝ} (hCβ : 0 ≤ Cβ) (hpMin : 4 ≤ pMin) (hEbd : 0 ≤ E_bd)
    (hV_pos : ∀ i : Fin k, 0 < P.V i)
    (hpool : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime h ∧ pMin ≤ (p : ℝ) ∧ p ^ 2 ≤ M)
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ K_j)
    (α β F F_q : ℕ → ℂ)
    (hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ 1)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ Cβ)
    (hmn_lt : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → m * n < h)
    (hF_bd : ∀ v, ‖F v‖ ≤ 1) (hFq_bd : ∀ q, ‖F_q q‖ ≤ 1)
    (hF_supp : ∀ v, F v ≠ 0 →
      (∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card) ∧
      (∀ i : Fin k, ∀ p ∈ P.pool i, ¬ p ^ 2 ∣ v))
    (hF_fac : ∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F (a * q) = F_q q)
    (henergy : ∀ j ∈ Icc (-1 : ℤ) (K_j : ℤ),
      ‖ChowlaMinor.ramareEnergy P h M N α β j‖ ≤ E_bd * (2 : ℝ) ^ j) :
    let V : ℝ := ∏ i : Fin k, P.V i
    ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (h - m * n)‖ ≤
      3 * ((K_j + 2 : ℕ) : ℝ) * V * Real.sqrt ((h : ℝ) * E_bd) +
      4 * (k : ℝ) * Cβ * ((M * N : ℕ) : ℝ) / pMin := by
  intro V
  have hVpos : 0 < V := Finset.prod_pos fun i _ => hV_pos i
  let ω : Fin k → ℕ → ℕ := fun i n => ((P.pool i).filter (fun p => p ∣ n)).card
  let w : ℕ → ℝ := fun q => ((∏ i : Fin k, (1 + ω i q) : ℕ) : ℝ)
  have hw_ge1 : ∀ q, 1 ≤ w q := fun q => by
    dsimp [w]; exact_mod_cast Finset.one_le_prod' fun i _ => Nat.le_add_right 1 _
  -- Step 1: Replace F(h - m*n) by Ramare sum ∑_{a ∣ h - m*n} (1/w((h-m*n)/a)) * F_q((h-m*n)/a)
  let mainSum : ℂ :=
    ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
      ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ h - m * n),
        if m * n < h then α m * β n * (((1 / w ((h - m * n) / a) : ℝ) : ℂ) * F_q ((h - m * n) / a)) else 0
  have hexcise :
      ‖(∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (h - m * n)) - mainSum‖ ≤
        4 * (k : ℝ) * Cβ * ((M * N : ℕ) : ℝ) / pMin := by
    have hdiff_eq :
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (h - m * n)) - mainSum =
        ∑ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
          α mn.1 * β mn.2 *
            (F (h - mn.1 * mn.2) -
              ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ h - mn.1 * mn.2),
                if mn.1 * mn.2 < h then
                  (((1 / w ((h - mn.1 * mn.2) / a) : ℝ) : ℂ) * F_q ((h - mn.1 * mn.2) / a))
                else 0) := by
      dsimp only [mainSum]
      rw [← Finset.sum_sub_distrib, Finset.sum_product]
      refine sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [hdiff_eq]
    -- Each nonzero term has mn.1 * mn.2 < h and ∃ i, ∃ p ∈ P.pool i, p^2 ∣ h - mn.1 * mn.2
    have hpt : ∀ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
        ‖α mn.1 * β mn.2 *
          (F (h - mn.1 * mn.2) -
            ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ h - mn.1 * mn.2),
              if mn.1 * mn.2 < h then
                (((1 / w ((h - mn.1 * mn.2) / a) : ℝ) : ℂ) * F_q ((h - mn.1 * mn.2) / a))
              else 0)‖ ≤
          if mn.1 * mn.2 < h ∧ ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ h - mn.1 * mn.2 then
            Cβ
          else 0 := by
      intro mn hmn
      rcases mem_product.mp hmn with ⟨hm, hn⟩
      by_cases hβ0 : β mn.2 = 0
      · rw [hβ0, mul_zero, zero_mul, norm_zero]; split_ifs <;> linarith
      · have hlt : mn.1 * mn.2 < h := hmn_lt mn.1 hm mn.2 hn hβ0
        set v := h - mn.1 * mn.2
        have hv1 : 1 ≤ v := by omega
        by_cases hsq : ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ v
        · rw [if_pos ⟨hlt, hsq⟩]
          have hF0 : F v = 0 := by
            by_contra hne
            rcases hsq with ⟨i, p, hp, hd⟩
            exact (hF_supp v hne).2 i p hp hd
          rw [hF0, zero_sub, norm_mul, norm_mul, norm_neg]
          have hsum_le1 :
              ‖∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
                if mn.1 * mn.2 < h then (((1 / w (v / a) : ℝ) : ℂ) * F_q (v / a)) else 0‖ ≤ 1 := by
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), (1 : ℝ) / w (v / a) := by
                  refine sum_le_sum fun a _ => ?_
                  have hw_nn : 0 ≤ (1 : ℝ) / w (v / a) := one_div_nonneg.mpr (by linarith [hw_ge1 (v / a)])
                  rw [if_pos hlt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
                  exact (mul_le_mul_of_nonneg_left (hFq_bd _) hw_nn).trans_eq (mul_one _)
              _ ≤ 1 := ramare_weight_sum_le_one P hv1
          have hα1 := hα_bd mn.1 hm
          have hβ1 := hβ_bd mn.2 hn
          calc ‖α mn.1‖ * ‖β mn.2‖ * ‖_‖ ≤ (1 * Cβ) * 1 :=
                mul_le_mul (mul_le_mul hα1 hβ1 (norm_nonneg _) zero_le_one) hsum_le1 (norm_nonneg _) (mul_nonneg zero_le_one hCβ)
            _ = Cβ := by ring
        · rw [if_neg (fun hc => hsq hc.2)]
          push Not at hsq
          have hzero : F v -
              ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
                (if mn.1 * mn.2 < h then (((1 / w (v / a) : ℝ) : ℂ) * F_q (v / a)) else 0) = 0 := by
            have ha_cop : ∀ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), a.Coprime (v / a) := by
              intro a ha
              rcases mem_filter.mp ha with ⟨haP, hav⟩
              rcases mem_image.mp haP with ⟨tup, htup, rfl⟩
              have hmem := Fintype.mem_piFinset.mp htup
              refine Nat.Coprime.prod_left fun i _ => ?_
              have hpr := P.prime_mem i (tup i) (hmem i)
              refine hpr.coprime_iff_not_dvd.mpr fun hdv_q => ?_
              have hmul : (∏ j : Fin k, tup j) * (v / ∏ j : Fin k, tup j) = v := Nat.mul_div_cancel' hav
              have hp2 : (tup i) ^ 2 ∣ v := by
                rw [← hmul, sq]
                exact mul_dvd_mul (Finset.dvd_prod_of_mem tup (mem_univ i)) hdv_q
              exact hsq i (tup i) (hmem i) hp2
            have hFq_eq : ∀ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), F_q (v / a) = F v := by
              intro a ha
              rcases mem_filter.mp ha with ⟨haP, hav⟩
              have hq1 : 1 ≤ v / a := Nat.div_pos (Nat.le_of_dvd hv1 hav)
                (by rcases mem_image.mp haP with ⟨tup, htup, rfl⟩; exact Finset.one_le_prod fun i _ => (P.prime_mem i _ (Fintype.mem_piFinset.mp htup i)).one_le)
              have h := hF_fac a haP (v / a) hq1 (ha_cop a ha)
              rw [Nat.mul_div_cancel' hav] at h
              exact h.symm
            have hram := ChowlaBoxRamare.ramare_active_indicator P.pool P.prime_mem P.disjoint_pools v hv1 hsq
            dsimp only at hram
            have hramC : (if ∀ i : Fin k, 1 ≤ ω i v then (1 : ℂ) else 0) =
                ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), ((1 / w (v / a) : ℝ) : ℂ) := by
              have h1 := congrArg (fun x : ℝ => (x : ℂ)) hram
              simpa [ChowlaMinor.prodSet, ω, w, apply_ite Complex.ofReal] using h1
            have hrhs_eq :
                (∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
                  if mn.1 * mn.2 < h then (((1 / w (v / a) : ℝ) : ℂ) * F_q (v / a)) else 0) =
                (if ∀ i : Fin k, 1 ≤ ω i v then (1 : ℂ) else 0) * F v := by
              rw [hramC, Finset.sum_mul]
              refine sum_congr rfl fun a ha => ?_
              rw [if_pos hlt, hFq_eq a ha]
            rw [hrhs_eq]
            by_cases hFv : F v = 0
            · simp [hFv]
            · rw [if_pos (hF_supp v hFv).1, one_mul, sub_self]
          rw [hzero, mul_zero, norm_zero]
    refine (norm_sum_le _ _).trans ((sum_le_sum hpt).trans ?_)
    have hunion_le :
        (∑ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
          if mn.1 * mn.2 < h ∧ ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ h - mn.1 * mn.2 then Cβ else 0) ≤
        Cβ * ∑ i : Fin k, ∑ p ∈ P.pool i,
          (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter (fun mn => mn.1 * mn.2 < h ∧ p ^ 2 ∣ h - mn.1 * mn.2)).card : ℝ) := by
      have h1 : ∀ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
          (if mn.1 * mn.2 < h ∧ ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ h - mn.1 * mn.2 then Cβ else 0) ≤
          Cβ * ∑ i : Fin k, ∑ p ∈ P.pool i,
            if mn.1 * mn.2 < h ∧ p ^ 2 ∣ h - mn.1 * mn.2 then (1 : ℝ) else 0 := by
        intro mn _
        split_ifs with hc
        · rcases hc with ⟨hlt, i0, p0, hp0, hd0⟩
          have hge1 : (1 : ℝ) ≤ ∑ i : Fin k, ∑ p ∈ P.pool i,
              if mn.1 * mn.2 < h ∧ p ^ 2 ∣ h - mn.1 * mn.2 then (1 : ℝ) else 0 := by
            have hinner : (1 : ℝ) ≤ ∑ p ∈ P.pool i0,
                if mn.1 * mn.2 < h ∧ p ^ 2 ∣ h - mn.1 * mn.2 then (1 : ℝ) else 0 := by
              have hs := Finset.single_le_sum
                (f := fun p => if mn.1 * mn.2 < h ∧ p ^ 2 ∣ h - mn.1 * mn.2 then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hp0
              rwa [if_pos ⟨hlt, hd0⟩] at hs
            have houter := Finset.single_le_sum
              (f := fun i => ∑ p ∈ P.pool i, if mn.1 * mn.2 < h ∧ p ^ 2 ∣ h - mn.1 * mn.2 then (1 : ℝ) else 0)
              (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) (mem_univ i0)
            linarith
          nlinarith
        · exact mul_nonneg hCβ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      refine (sum_le_sum h1).trans_eq ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [Finset.sum_boole, Finset.card_filter]
    refine hunion_le.trans ?_
    have hper_i : ∀ i : Fin k,
        ∑ p ∈ P.pool i,
          (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter (fun mn => mn.1 * mn.2 < h ∧ p ^ 2 ∣ h - mn.1 * mn.2)).card : ℝ) ≤
        4 * ((M * N : ℕ) : ℝ) / pMin := fun i => by
      calc ∑ p ∈ P.pool i, _
          ≤ ∑ p ∈ P.pool i, (2 * ((M * N : ℕ) : ℝ) / ((p : ℝ) ^ 2)) :=
            sum_le_sum fun p hp => card_psq_dvd_diff_le (P.prime_mem i p hp) (hpool i p hp).1 (hpool i p hp).2.2
        _ = (2 * ((M * N : ℕ) : ℝ)) * ∑ p ∈ P.pool i, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun p _ => by ring
        _ ≤ (2 * ((M * N : ℕ) : ℝ)) * (2 / pMin) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le (P.pool i) hpMin fun p hp => (hpool i p hp).2.1) (by positivity)
        _ = 4 * ((M * N : ℕ) : ℝ) / pMin := by ring
    calc Cβ * ∑ i : Fin k, ∑ p ∈ P.pool i, _
        ≤ Cβ * ∑ _i : Fin k, (4 * ((M * N : ℕ) : ℝ) / pMin) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hper_i i) hCβ
      _ = 4 * (k : ℝ) * Cβ * ((M * N : ℕ) : ℝ) / pMin := by simp; ring
  -- Step 2: Dyadic j-split of mainSum via GoldbachVaughan.qnj + Cauchy-Schwarz in q
  let Sj : ℤ → ℂ := fun j =>
    ∑ a ∈ ChowlaMinor.prodSet P, (GoldbachVaughan.jv j a : ℂ) *
      ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        if m * n < h ∧ a ∣ h - m * n then
          α m * β n * (((1 / w ((h - m * n) / a) : ℝ) : ℂ) * F_q ((h - m * n) / a))
        else 0
  have hmain_eq : mainSum = ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), Sj j := by
    dsimp only [mainSum, Sj]
    have h1 : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N),
        (∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ h - m * n),
          if m * n < h then α m * β n * (((1 / w ((h - m * n) / a) : ℝ) : ℂ) * F_q ((h - m * n) / a)) else 0) =
        ∑ a ∈ ChowlaMinor.prodSet P,
          (∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), (GoldbachVaughan.jv j a : ℂ)) *
            (if m * n < h ∧ a ∣ h - m * n then
              α m * β n * (((1 / w ((h - m * n) / a) : ℝ) : ℂ) * F_q ((h - m * n) / a))
            else 0) := fun m _ n _ => by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := by
        rcases mem_image.mp ha with ⟨tup, htup, rfl⟩
        exact Finset.one_le_prod fun i _ => (P.prime_mem i _ (Fintype.mem_piFinset.mp htup i)).one_le
      have hqnj : ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), (GoldbachVaughan.jv j a : ℂ) = 1 := by
        exact_mod_cast GoldbachVaughan.qnj ha1 (ha_lt a ha)
      rw [hqnj, one_mul]
      by_cases h1 : a ∣ h - m * n <;> by_cases h2 : m * n < h <;> simp [h1, h2]
    rw [sum_congr rfl fun m hm => sum_congr rfl fun n hn => h1 m hm n hn]
    have hsw : ∀ (G : ℕ → ℕ → ℕ → ℤ → ℂ),
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ a ∈ ChowlaMinor.prodSet P, ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), G m n a j) =
        ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), ∑ a ∈ ChowlaMinor.prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), G m n a j := by
      intro G
      have w1 : ∀ m n, (∑ a ∈ ChowlaMinor.prodSet P, ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), G m n a j) =
          ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), ∑ a ∈ ChowlaMinor.prodSet P, G m n a j := fun _ _ => Finset.sum_comm
      simp_rw [w1]
      rw [sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    rw [hsw]
    refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
    simp_rw [Finset.mul_sum]
  -- Bound each ‖Sj j‖ ≤ 3 * V * sqrt(h * E_bd)
  have hSj_le : ∀ j ∈ Icc (-1 : ℤ) (K_j : ℤ), ‖Sj j‖ ≤ 3 * V * Real.sqrt ((h : ℝ) * E_bd) := by
    intro j hj
    set Y : ℝ := (2 : ℝ) ^ j
    have hY : 0 < Y := by dsimp [Y]; positivity
    by_cases hYh : (h : ℝ) < Y
    · have h0 : Sj j = 0 := by
        dsimp only [Sj]
        refine sum_eq_zero fun a _ => ?_
        by_cases hjv : GoldbachVaughan.jv j a = 0
        · simp [hjv]
        · have hav := GoldbachVaughan.q0v hjv
          have hha : h < a := by exact_mod_cast hYh.trans hav.2.1
          have hinner : (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
              if m * n < h ∧ a ∣ h - m * n then
                α m * β n * (((1 / w ((h - m * n) / a) : ℝ) : ℂ) * F_q ((h - m * n) / a))
              else 0) = 0 := by
            refine sum_eq_zero fun m _ => sum_eq_zero fun n _ => if_neg ?_
            rintro ⟨hlt, hdvd⟩
            have hle := Nat.le_of_dvd (by omega : 0 < h - m * n) hdvd
            omega
          rw [hinner, mul_zero]
      rw [h0, norm_zero]; positivity
    · push Not at hYh
      set Qtop : ℕ := ⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1
      let Zq : ℤ → ℂ := fun q =>
        ∑ a ∈ ChowlaMinor.prodSet P, (GoldbachVaughan.jv j a : ℂ) *
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            if (h : ℤ) - (m * n : ℤ) = (a : ℤ) * q then α m * β n else 0
      have hSj_fib : Sj j =
          ∑ q ∈ Icc 1 Qtop, (((1 / w q : ℝ) : ℂ) * F_q q) * Zq (q : ℤ) := by
        dsimp only [Sj, Zq]
        symm
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun n _ => ?_
        by_cases hjv : GoldbachVaughan.jv j a = 0
        · simp [hjv]
        · have hav := GoldbachVaughan.q0v hjv
          by_cases hc : m * n < h ∧ a ∣ h - m * n
          · rcases hc with ⟨hlt, hdvd⟩
            set q0 : ℕ := (h - m * n) / a
            have hq0_eq : (h : ℤ) - (m * n : ℤ) = (a : ℤ) * (q0 : ℤ) := by
              have hmul : a * q0 = h - m * n := Nat.mul_div_cancel' hdvd
              zify [hlt.le] at hmul ⊢; linarith
            have hq0_mem : q0 ∈ Icc 1 Qtop := by
              refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hav.1, ?_⟩
              have hq0_le : (q0 : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) / Y := by
                rw [le_div_iff₀ hY]
                have h1 : (q0 : ℝ) * Y ≤ (q0 : ℝ) * (a : ℝ) :=
                  mul_le_mul_of_nonneg_left hav.2.1.le (Nat.cast_nonneg _)
                have h2 : (q0 : ℝ) * (a : ℝ) ≤ (h : ℝ) := by
                  have : a * q0 ≤ h := (Nat.mul_div_cancel' hdvd).le.trans (Nat.sub_le h (m * n))
                  have : (a : ℝ) * (q0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast this
                  linarith
                have h3 : (h : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left h (4 * M * N)
                linarith
              have htop : ((4 * M * N + h : ℕ) : ℝ) / Y < (Qtop : ℝ) := by
                dsimp [Qtop]; push_cast; exact Nat.lt_floor_add_one _
              exact_mod_cast (hq0_le.trans_lt htop).le
            rw [if_pos ⟨hlt, hdvd⟩]
            rw [Finset.sum_eq_single q0]
            · rw [if_pos hq0_eq]; ring
            · intro q _ hne
              have hne_eq : ¬ ((h : ℤ) - (m * n : ℤ) = (a : ℤ) * (q : ℤ)) := fun heq => by
                have : (q : ℤ) = (q0 : ℤ) := mul_left_cancel₀ (by have := hav.1; omega : (a : ℤ) ≠ 0) (heq.symm.trans hq0_eq)
                exact hne (by exact_mod_cast this)
              rw [if_neg hne_eq]; ring
            · intro hnm; exact absurd hq0_mem hnm
          · rw [if_neg hc, mul_zero]
            refine sum_eq_zero fun q hq => ?_
            have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
            have hne_eq : ¬ ((h : ℤ) - (m * n : ℤ) = (a : ℤ) * (q : ℤ)) := fun heq => by
              apply hc
              have hpos_aq : (0 : ℤ) < (a : ℤ) * (q : ℤ) :=
                mul_pos (by exact_mod_cast hav.1) (by exact_mod_cast hq1)
              have hlt : m * n < h := by omega
              have hdvd : a ∣ h - m * n := ⟨q, by omega⟩
              exact ⟨hlt, hdvd⟩
            rw [if_neg hne_eq]; ring
      have hCS : ‖Sj j‖ ^ 2 ≤ (Qtop : ℝ) * ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 := by
        have htri : ‖Sj j‖ ≤ ∑ q ∈ Icc 1 Qtop, (1 : ℝ) * ‖Zq (q : ℤ)‖ := by
          rw [hSj_fib]
          refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (one_div_nonneg.mpr (by linarith [hw_ge1 q]))]
          have h1 : 1 / w q ≤ 1 := div_le_one_of_le₀ (hw_ge1 q) (by linarith [hw_ge1 q])
          have h2 : (1 / w q) * ‖F_q q‖ ≤ 1 := (mul_le_mul h1 (hFq_bd q) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          nlinarith [norm_nonneg (Zq (q : ℤ))]
        have hsq1 : ‖Sj j‖ ^ 2 ≤ (∑ q ∈ Icc 1 Qtop, (1 : ℝ) * ‖Zq (q : ℤ)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 Qtop) (fun _ => (1 : ℝ)) (fun q => ‖Zq (q : ℤ)‖)
        have hcard : ∑ _q ∈ Icc 1 Qtop, (1 : ℝ) ^ 2 = (Qtop : ℝ) := by simp [Nat.card_Icc]
        rw [hcard] at hcs
        have hsub : ∑ q ∈ Icc 1 Qtop, ‖Zq (q : ℤ)‖ ^ 2 ≤ ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 := by
          have hinj : Set.InjOn (fun q : ℕ => (q : ℤ)) (Icc 1 Qtop : Set ℕ) := fun x _ y _ h => by dsimp only at h; exact_mod_cast h
          have hmaps : (Icc 1 Qtop).image (fun q : ℕ => (q : ℤ)) ⊆ Icc (-(Qtop : ℤ)) (Qtop : ℤ) := by
            intro z hz
            rcases mem_image.mp hz with ⟨q, hq, rfl⟩
            rcases mem_Icc.mp hq with ⟨h1, h2⟩
            exact mem_Icc.mpr ⟨by omega, by exact_mod_cast h2⟩
          rw [← Finset.sum_image (f := fun z : ℤ => ‖Zq z‖ ^ 2) (fun x hx y hy h => hinj hx hy h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => sq_nonneg _
        exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg Qtop)))
      have henergy_eq : ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), (‖Zq q‖ ^ 2 : ℂ) =
          ((V ^ 2 : ℝ) : ℂ) * ChowlaMinor.ramareEnergy P h M N α β j := by
        unfold ChowlaMinor.ramareEnergy
        have hV2 : ((V ^ 2 : ℝ) : ℂ) * (((V ^ (-2 : ℝ) : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.rpow_natCast V 2, ← Real.rpow_add hVpos]
          norm_num
        rw [← mul_assoc, hV2, one_mul]
        have hnorm_sq : ∀ q : ℤ, (‖Zq q‖ ^ 2 : ℂ) = Zq q * star (Zq q) := fun q => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        simp_rw [hnorm_sq]
        dsimp only [Zq]
        simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        -- Swap q inside a, b
        have hsw : ∀ (G : ℤ → ℕ → ℕ → ℂ),
            (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ∑ a ∈ ChowlaMinor.prodSet P, ∑ b ∈ ChowlaMinor.prodSet P, G q a b) =
            ∑ a ∈ ChowlaMinor.prodSet P, ∑ b ∈ ChowlaMinor.prodSet P, ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), G q a b := by
          intro G; rw [Finset.sum_comm]; refine sum_congr rfl fun a _ => Finset.sum_comm
        rw [hsw]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        refine sum_congr rfl fun q _ => ?_
        simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
        have hja : star (GoldbachVaughan.jv j b : ℂ) = (GoldbachVaughan.jv j b : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        by_cases h1 : (h : ℤ) - (m * n : ℤ) = (a : ℤ) * q <;>
          by_cases h2 : (h : ℤ) - (r * s : ℤ) = (b : ℤ) * q <;>
          simp [h1, h2, hja] <;> ring
      have hZq_le : ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 ≤ V ^ 2 * (E_bd * Y) := by
        have hre : (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), (‖Zq q‖ ^ 2 : ℂ)).re =
            ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 := by
          rw [Complex.re_sum]
          exact sum_congr rfl fun q _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [← hre, henergy_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (henergy j hj)) (sq_nonneg V)
      have hQtop_le : (Qtop : ℝ) ≤ 6 * (h : ℝ) / Y := by
        have hfl : (⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) / Y :=
          Nat.floor_le (by positivity)
        have h5h : ((4 * M * N + h : ℕ) : ℝ) ≤ 5 * (h : ℝ) := by
          have : 4 * M * N + h ≤ 5 * h := by nlinarith
          exact_mod_cast this
        have h1 : (1 : ℝ) ≤ (h : ℝ) / Y := (one_le_div hY).mpr hYh
        dsimp only [Qtop]; rw [Nat.cast_add, Nat.cast_one]
        have hdiv : ((4 * M * N + h : ℕ) : ℝ) / Y ≤ 5 * (h : ℝ) / Y :=
          div_le_div_of_nonneg_right h5h hY.le
        have : 5 * (h : ℝ) / Y + (h : ℝ) / Y = 6 * (h : ℝ) / Y := by ring
        linarith
      have hsq_fin : ‖Sj j‖ ^ 2 ≤ (3 * V * Real.sqrt ((h : ℝ) * E_bd)) ^ 2 := by
        calc ‖Sj j‖ ^ 2 ≤ (Qtop : ℝ) * (V ^ 2 * (E_bd * Y)) :=
              hCS.trans (mul_le_mul_of_nonneg_left hZq_le (Nat.cast_nonneg Qtop))
          _ ≤ (6 * (h : ℝ) / Y) * (V ^ 2 * (E_bd * Y)) :=
              mul_le_mul_of_nonneg_right hQtop_le (by positivity)
          _ = 6 * V ^ 2 * ((h : ℝ) * E_bd) := by field_simp [hY.ne']
          _ ≤ 9 * V ^ 2 * ((h : ℝ) * E_bd) := by
              have : 0 ≤ V ^ 2 * ((h : ℝ) * E_bd) := by positivity
              nlinarith
          _ = (3 * V * Real.sqrt ((h : ℝ) * E_bd)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_fin
  have hmain_le : ‖mainSum‖ ≤ 3 * ((K_j + 2 : ℕ) : ℝ) * V * Real.sqrt ((h : ℝ) * E_bd) := by
    rw [hmain_eq]
    calc ‖∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), Sj j‖
        ≤ ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), ‖Sj j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Icc (-1 : ℤ) (K_j : ℤ), (3 * V * Real.sqrt ((h : ℝ) * E_bd)) := sum_le_sum hSj_le
      _ = ((Icc (-1 : ℤ) (K_j : ℤ)).card : ℝ) * (3 * V * Real.sqrt ((h : ℝ) * E_bd)) := by simp
      _ = 3 * ((K_j + 2 : ℕ) : ℝ) * V * Real.sqrt ((h : ℝ) * E_bd) := by
          rw [Int.card_Icc]; have : ((K_j : ℤ) + 1 - (-1 : ℤ)).toNat = K_j + 2 := by omega
          rw [this]; ring
  have htri : ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (h - m * n)‖ ≤
      ‖(∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (h - m * n)) - mainSum‖ + ‖mainSum‖ := by
    have := norm_add_le ((∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (h - m * n)) - mainSum) mainSum
    rwa [sub_add_cancel] at this
  linarith

end
end ChowlaTop

-- ==================== chowla_top_part3.lean ====================
-- Part 3 of ChowlaTop: pool invariance, g_lg excision, Vaughan smooth-rough split,
-- Type I total bound, Type II total bound, and final theorem
-- Conjectures.Goldbach.ChowlaTypicalMoebiusCancellation.

namespace ChowlaTop

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical

noncomputable section

/-! ### Part 3: Pool invariance, `g_lg` excision, and Vaughan smooth-rough split -/

lemma hitH_mul_of_dvd_H {ε : ℝ} {H g : ℕ} (hg : g ∣ H) (j v : ℕ) :
    ChowlaPoolTypeI.hitH ε H j (g * v) ↔ ChowlaPoolTypeI.hitH ε H j v := by
  unfold ChowlaPoolTypeI.hitH
  constructor
  · rintro ⟨p, hp, hnd, hlo, hhi, hdvd⟩
    refine ⟨p, hp, hnd, hlo, hhi, ?_⟩
    rcases hp.dvd_mul.mp hdvd with hpg | hpv
    · exact absurd (dvd_trans hpg hg) hnd
    · exact hpv
  · rintro ⟨p, hp, hnd, hlo, hhi, hdvd⟩
    exact ⟨p, hp, hnd, hlo, hhi, dvd_mul_of_dvd_right hdvd g⟩

lemma hitH_smooth_rough_iff {ε : ℝ} {H z j s r : ℕ}
    (hpool_z : ∀ p ∈ ChowlaPoolTypeI.poolH ε H j, p ≤ z)
    (hr : ChowlaCore.isRough z r) :
    ChowlaPoolTypeI.hitH ε H j (s * r) ↔ ChowlaPoolTypeI.hitH ε H j s := by
  simp_rw [ChowlaPoolTypeI.hitH_iff_exists_poolH]
  constructor
  · rintro ⟨p, hp, hdvd⟩
    have hpr : p.Prime := (mem_filter.mp hp).2.1
    refine ⟨p, hp, ?_⟩
    rcases hpr.dvd_mul.mp hdvd with hps | hpr'
    · exact hps
    · have hpf : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpr', by have := hr.1; omega⟩
      have hgt := hr.2 p hpf
      have hle := hpool_z p hp
      omega
  · rintro ⟨p, hp, hdvd⟩
    exact ⟨p, hp, dvd_mul_of_dvd_left hdvd r⟩

lemma typ_mul_of_dvd_H {ε : ℝ} {H k g : ℕ} (hg : g ∣ H) (v : ℕ) :
    (3 * k ≤ ((range (ChowlaPoolTypeI.poolB ε H)).filter (fun j => ChowlaPoolTypeI.hitH ε H j (g * v))).card) ↔
    (3 * k ≤ ((range (ChowlaPoolTypeI.poolB ε H)).filter (fun j => ChowlaPoolTypeI.hitH ε H j v)).card) := by
  have heq : (range (ChowlaPoolTypeI.poolB ε H)).filter (fun j => ChowlaPoolTypeI.hitH ε H j (g * v)) =
      (range (ChowlaPoolTypeI.poolB ε H)).filter (fun j => ChowlaPoolTypeI.hitH ε H j v) := by
    ext j; simp only [mem_filter]; exact and_congr_right fun _ => hitH_mul_of_dvd_H hg j v
  rw [heq]

lemma typ_smooth_rough_iff {ε : ℝ} {H k z s r : ℕ}
    (hpool_z : ∀ j < ChowlaPoolTypeI.poolB ε H, ∀ p ∈ ChowlaPoolTypeI.poolH ε H j, p ≤ z)
    (hr : ChowlaCore.isRough z r) :
    (3 * k ≤ ((range (ChowlaPoolTypeI.poolB ε H)).filter (fun j => ChowlaPoolTypeI.hitH ε H j (s * r))).card) ↔
    (3 * k ≤ ((range (ChowlaPoolTypeI.poolB ε H)).filter (fun j => ChowlaPoolTypeI.hitH ε H j s)).card) := by
  have heq : (range (ChowlaPoolTypeI.poolB ε H)).filter (fun j => ChowlaPoolTypeI.hitH ε H j (s * r)) =
      (range (ChowlaPoolTypeI.poolB ε H)).filter (fun j => ChowlaPoolTypeI.hitH ε H j s) := by
    ext j; simp only [mem_filter]
    exact and_congr_right fun hj => hitH_smooth_rough_iff (hpool_z j (mem_range.mp hj)) hr
  rw [heq]

/-- Count of `n' ∈ Ioo 0 h` divisible (either `n'` or `h - n'`) by some prime `p ∣ g` with `p > z`. -/
lemma excise_large_g_coprime_bound {H g z : ℕ} (hH : 4 ≤ H) (hgH : g ∣ H) (hz : 1 ≤ z)
    (Q : ℕ → Prop) [DecidablePred Q] (P : ℕ → Prop) [DecidablePred P] :
    let h := H / g
    let g_sm : Finset ℕ := g.primeFactors.filter (fun p => p.Coprime h ∧ p ≤ z)
    |(∑ n' ∈ (Ioo 0 h).filter (fun n' => n'.Coprime H ∧ (h - n').Coprime g ∧ P (h - n') ∧ Q n'),
        (moebius n' : ℝ) * (moebius (h - n') : ℝ)) -
     (∑ n' ∈ (Ioo 0 h).filter (fun n' =>
        n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ (∀ p ∈ g_sm, ¬ p ∣ h - n') ∧ P (h - n') ∧ Q n'),
        (moebius n' : ℝ) * (moebius (h - n') : ℝ))| ≤
      4 * Real.log (H : ℝ) * ((h : ℝ) / (z : ℝ)) := by
  intro h g_sm
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgH (by omega)
  have hHg : g * h = H := Nat.mul_div_cancel' hgH
  let g_lg : Finset ℕ := g.primeFactors.filter (fun p => z < p)
  let S1 := (Ioo 0 h).filter (fun n' => n'.Coprime H ∧ (h - n').Coprime g ∧ P (h - n') ∧ Q n')
  let S2 := (Ioo 0 h).filter (fun n' =>
    n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ (∀ p ∈ g_sm, ¬ p ∣ h - n') ∧ P (h - n') ∧ Q n')
  have hsub : S1 ⊆ S2 := by
    intro n' hn'
    rcases mem_filter.mp hn' with ⟨hI, hcopH, hcopG, hP, hQ⟩
    refine mem_filter.mpr ⟨hI, ?_, ?_, ?_, hP, hQ⟩
    · rw [← hHg] at hcopH; exact hcopH.coprime_mul_left_right
    · intro p hp hpn
      have hp_pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      have hp_g := Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
      have hp_H : p ∣ H := dvd_trans hp_g hgH
      exact hp_pr.not_dvd_one (hcopH.gcd_eq_one ▸ Nat.dvd_gcd hpn hp_H)
    · intro p hp hpd
      have hp_pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      have hp_g := Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
      exact hp_pr.not_dvd_one (hcopG.gcd_eq_one ▸ Nat.dvd_gcd hpd hp_g)
  have hsdiff_sub : S2 \ S1 ⊆ (Ioo 0 h).filter (fun n' => ∃ p ∈ g_lg, p ∣ n' ∨ p ∣ h - n') := by
    intro n' hn'
    rcases mem_sdiff.mp hn' with ⟨h2, hnot1⟩
    rcases mem_filter.mp h2 with ⟨hI, hcop_h, hnd_n, hnd_sub, hP, hQ⟩
    refine mem_filter.mpr ⟨hI, ?_⟩
    by_contra hnone; push Not at hnone
    apply hnot1
    refine mem_filter.mpr ⟨hI, ?_, ?_, hP, hQ⟩
    · rw [← hHg]; refine Nat.Coprime.mul_right ?_ hcop_h
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpg : p ∣ g := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpn : p ∣ n' := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpf : p ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg, by omega⟩
      by_cases hpz : p ≤ z
      · have hph : p.Coprime h := by
          refine hp.coprime_iff_not_dvd.mpr fun hph' => ?_
          exact hp.not_dvd_one (hcop_h.gcd_eq_one ▸ Nat.dvd_gcd hpn hph')
        exact hnd_n p (mem_filter.mpr ⟨hpf, hph, hpz⟩) hpn
      · exact (hnone p (mem_filter.mpr ⟨hpf, by omega⟩)).1 hpn
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hp_sub : p ∣ h - n' := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpg : p ∣ g := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpf : p ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg, by omega⟩
      by_cases hpz : p ≤ z
      · have hph : p.Coprime h := by
          refine hp.coprime_iff_not_dvd.mpr fun hph' => ?_
          have hlt := (mem_Ioo.mp hI).2
          have hpn : p ∣ n' := by
            have : n' = h - (h - n') := (Nat.sub_sub_self hlt.le).symm
            rw [this]; exact Nat.dvd_sub hph' hp_sub
          exact hp.not_dvd_one (hcop_h.gcd_eq_one ▸ Nat.dvd_gcd hpn hph')
        exact hnd_sub p (mem_filter.mpr ⟨hpf, hph, hpz⟩) hp_sub
      · exact (hnone p (mem_filter.mpr ⟨hpf, by omega⟩)).2 hp_sub
  have hdiff_eq :
      (∑ n' ∈ S1, (moebius n' : ℝ) * (moebius (h - n') : ℝ)) -
      (∑ n' ∈ S2, (moebius n' : ℝ) * (moebius (h - n') : ℝ)) =
      -(∑ n' ∈ S2 \ S1, (moebius n' : ℝ) * (moebius (h - n') : ℝ)) := by
    have := Finset.sum_sdiff hsub (f := fun n' => (moebius n' : ℝ) * (moebius (h - n') : ℝ))
    linarith
  rw [hdiff_eq, abs_neg]
  have hterm_le : ∀ n' : ℕ, |(moebius n' : ℝ) * (moebius (h - n') : ℝ)| ≤ 1 := fun n' => by
    rw [abs_mul]
    have h1 : |(moebius n' : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n')
    have h2 : |(moebius (h - n') : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := h - n')
    nlinarith [abs_nonneg (moebius n' : ℝ), abs_nonneg (moebius (h - n') : ℝ)]
  have hsum_card :
      |∑ n' ∈ S2 \ S1, (moebius n' : ℝ) * (moebius (h - n') : ℝ)| ≤
        (((Ioo 0 h).filter (fun n' => ∃ p ∈ g_lg, p ∣ n' ∨ p ∣ h - n')).card : ℝ) :=
    calc _ ≤ ∑ n' ∈ S2 \ S1, |(moebius n' : ℝ) * (moebius (h - n') : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n' ∈ S2 \ S1, (1 : ℝ) := sum_le_sum fun n' _ => hterm_le n'
      _ = ((S2 \ S1).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_le_card hsdiff_sub
  refine hsum_card.trans ?_
  have hper_p : ∀ p ∈ g_lg,
      (((Ioo 0 h).filter (fun n' => p ∣ n' ∨ p ∣ h - n')).card : ℝ) ≤ 2 * ((h : ℝ) / (z : ℝ)) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hpz : z < p := (mem_filter.mp hp).2
    have hdiv_cnt : ((Ioo 0 h).filter (fun n' => p ∣ n')).card ≤ h / p := by
      have hmaps : ∀ n' ∈ (Ioo 0 h).filter (fun n' => p ∣ n'), n' / p ∈ Icc 1 (h / p) := fun n' hn' => by
        rcases mem_filter.mp hn' with ⟨hI, hdv⟩
        rcases mem_Ioo.mp hI with ⟨h0, hlt⟩
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h0 hdv) hpr.pos, Nat.div_le_div_right hlt.le⟩
      have hinj : Set.InjOn (fun n' => n' / p) (((Ioo 0 h).filter (fun n' => p ∣ n')) : Set ℕ) := by
        intro a ha b hb heq
        dsimp only at heq
        rw [← Nat.mul_div_cancel' (mem_filter.mp ha).2, ← Nat.mul_div_cancel' (mem_filter.mp hb).2, heq]
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by simp [Nat.card_Icc])
    have hrefl_cnt : ((Ioo 0 h).filter (fun n' => p ∣ h - n')).card = ((Ioo 0 h).filter (fun n' => p ∣ n')).card := by
      refine Finset.card_bij (fun n' _ => h - n') ?_ ?_ ?_
      · intro n' hn'
        rcases mem_filter.mp hn' with ⟨hI, hdv⟩
        rcases mem_Ioo.mp hI with ⟨h0, hlt⟩
        exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, hdv⟩
      · intro a ha b hb heq
        have ha' := mem_Ioo.mp (mem_filter.mp ha).1
        have hb' := mem_Ioo.mp (mem_filter.mp hb).1
        omega
      · intro m hm
        rcases mem_filter.mp hm with ⟨hI, hdv⟩
        rcases mem_Ioo.mp hI with ⟨h0, hlt⟩
        refine ⟨h - m, mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩, Nat.sub_sub_self hlt.le⟩
        rwa [Nat.sub_sub_self hlt.le]
    have hunion : (Ioo 0 h).filter (fun n' => p ∣ n' ∨ p ∣ h - n') ⊆
        (Ioo 0 h).filter (fun n' => p ∣ n') ∪ (Ioo 0 h).filter (fun n' => p ∣ h - n') := by
      intro x hx; simp only [mem_filter, mem_union] at hx ⊢; tauto
    have hcard_le : ((Ioo 0 h).filter (fun n' => p ∣ n' ∨ p ∣ h - n')).card ≤ 2 * (h / p) := by
      calc _ ≤ ((Ioo 0 h).filter (fun n' => p ∣ n') ∪ (Ioo 0 h).filter (fun n' => p ∣ h - n')).card := card_le_card hunion
        _ ≤ ((Ioo 0 h).filter (fun n' => p ∣ n')).card + ((Ioo 0 h).filter (fun n' => p ∣ h - n')).card := card_union_le _ _
        _ = 2 * ((Ioo 0 h).filter (fun n' => p ∣ n')).card := by rw [hrefl_cnt]; ring
        _ ≤ 2 * (h / p) := Nat.mul_le_mul_left 2 hdiv_cnt
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
    have hdivR : ((h / p : ℕ) : ℝ) ≤ (h : ℝ) / (z : ℝ) :=
      calc ((h / p : ℕ) : ℝ) ≤ (h : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (by exact_mod_cast Nat.div_mul_le_self h p)
        _ ≤ (h : ℝ) / (z : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg h) hz_pos (by exact_mod_cast hpz.le)
    have hleR : (((Ioo 0 h).filter (fun n' => p ∣ n' ∨ p ∣ h - n')).card : ℝ) ≤ 2 * ((h / p : ℕ) : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hbi : (Ioo 0 h).filter (fun n' => ∃ p ∈ g_lg, p ∣ n' ∨ p ∣ h - n') ⊆
      g_lg.biUnion (fun p => (Ioo 0 h).filter (fun n' => p ∣ n' ∨ p ∣ h - n')) := by
    intro n' hn'
    rcases mem_filter.mp hn' with ⟨hI, p, hp, hd⟩
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hI, hd⟩⟩
  have hglg_card : (g_lg.card : ℝ) ≤ 2 * Real.log (H : ℝ) := by
    have hsub_pf : g_lg ⊆ H.primeFactors := fun p hp => by
      have hpf := (mem_filter.mp hp).1
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpf,
        dvd_trans (Nat.dvd_of_mem_primeFactors hpf) hgH, by omega⟩
    exact (by exact_mod_cast card_le_card hsub_pf : (g_lg.card : ℝ) ≤ (H.primeFactors.card : ℝ)).trans
      (ChowlaCore.card_primeFactors_le_two_log H hH)
  calc (((Ioo 0 h).filter (fun n' => ∃ p ∈ g_lg, p ∣ n' ∨ p ∣ h - n')).card : ℝ)
      ≤ ((g_lg.biUnion (fun p => (Ioo 0 h).filter (fun n' => p ∣ n' ∨ p ∣ h - n'))).card : ℝ) := by
        exact_mod_cast card_le_card hbi
    _ ≤ ∑ p ∈ g_lg, (((Ioo 0 h).filter (fun n' => p ∣ n' ∨ p ∣ h - n')).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ g_lg, (2 * ((h : ℝ) / (z : ℝ))) := sum_le_sum hper_p
    _ = (g_lg.card : ℝ) * (2 * ((h : ℝ) / (z : ℝ))) := by simp
    _ ≤ (2 * Real.log (H : ℝ)) * (2 * ((h : ℝ) / (z : ℝ))) :=
        mul_le_mul_of_nonneg_right hglg_card (by positivity)
    _ = 4 * Real.log (H : ℝ) * ((h : ℝ) / (z : ℝ)) := by ring

/-- Exact Vaughan split on `n' ∈ Ioo 0 h` with `smoothPart z n' ≤ S₀` and `W < roughPart z n'`,
combining smooth part `s` and rough part `r = m * k` into Type I (`q = s * d₁ * d₂`) and
Type II (`m > W, n = s * k > W`). -/
lemma vaughan_smooth_rough_split {h z S₀ W : ℕ} (hh : 1 ≤ h) (hW : 1 ≤ W)
    (g_sm : Finset ℕ) (hg_sm : ∀ p ∈ g_sm, p.Prime ∧ p ≤ z)
    (Qs : ℕ → Prop) [DecidablePred Qs]
    (F : ℕ → ℝ) :
    let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
    let isGoodS : ℕ → Prop := fun s =>
      ChowlaCore.isSmooth z s ∧ s ≤ S₀ ∧ s.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ s) ∧ Qs s
    let α₀ : ℕ → ℝ := fun m => if m.Coprime h ∧ ChowlaCore.isRough z m then (moebius m : ℝ) else 0
    let β_raw : ℕ → ℝ := fun n =>
      if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
        (moebius (ChowlaCore.smoothPart z n) : ℝ) *
          (-(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0))
      else 0
    (∑ n' ∈ (Ioo 0 h).filter (fun n' =>
        n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Qs (ChowlaCore.smoothPart z n') ∧
        ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
      (moebius n' : ℝ) * F (h - n')) =
    -(∑ s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
        ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          (moebius s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
            ∑ m ∈ Ioc 0 ((h - 1) / (s * d₁ * d₂)),
              if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then
                F (h - (s * d₁ * d₂) * m)
              else 0) +
    (∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h,
      if m * n < h then α₀ m * β_raw n * F (h - m * n) else 0) := by
  intro P₁ isGoodS α₀ β_raw
  -- Helper: r is z-rough and r.Coprime h ↔ r ≥ 1 ∧ r.Coprime h ∧ ∀ p ∈ P₁, ¬ p ∣ r
  have hrough_iff : ∀ r : ℕ, 1 ≤ r → r.Coprime h →
      (ChowlaCore.isRough z r ↔ ∀ p ∈ P₁, ¬ p ∣ r) := by
    intro r hr1 hrcop
    constructor
    · intro hr p hp hpr
      rcases mem_filter.mp hp with ⟨hI, hprime, _⟩
      have hpf : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hpr, by omega⟩
      have hgt := hr.2 p hpf
      have hle := (mem_Icc.mp hI).2
      omega
    · intro hall
      refine ⟨hr1, fun p hp => ?_⟩
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpr := Nat.dvd_of_mem_primeFactors hp
      by_contra hle; push Not at hle
      have hph : p.Coprime h := hrcop.coprime_dvd_left hpr
      exact hall p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le, hle⟩, hprime, hph⟩) hpr
  -- First rewrite LHS using smoothPart/roughPart decomposition and vaughan_exact_on_gt
  have hstep1 :
      (∑ n' ∈ (Ioo 0 h).filter (fun n' =>
          n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Qs (ChowlaCore.smoothPart z n') ∧
          ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
        (moebius n' : ℝ) * F (h - n')) =
      -(∑ n' ∈ (Ioo 0 h).filter (fun n' =>
          n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Qs (ChowlaCore.smoothPart z n') ∧
          ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
        (moebius (ChowlaCore.smoothPart z n') : ℝ) *
          (∑ d₁ ∈ (ChowlaCore.roughPart z n').divisors, ∑ d₂ ∈ ((ChowlaCore.roughPart z n') / d₁).divisors,
            if d₁ ≤ W ∧ d₂ ≤ W then (moebius d₁ : ℝ) * (moebius d₂ : ℝ) else 0) * F (h - n')) +
      (∑ n' ∈ (Ioo 0 h).filter (fun n' =>
          n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Qs (ChowlaCore.smoothPart z n') ∧
          ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
        (moebius (ChowlaCore.smoothPart z n') : ℝ) *
          (∑ c ∈ (ChowlaCore.roughPart z n').divisors,
            if W < c ∧ W < ChowlaCore.roughPart z n' / c then
              (-(∑ d ∈ c.divisors, if d ≤ W then (moebius d : ℝ) else 0)) *
                (moebius (ChowlaCore.roughPart z n' / c) : ℝ)
            else 0) * F (h - n')) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun n' hn' => ?_
    rcases mem_filter.mp hn' with ⟨hI, _, _, _, _, hr_gt⟩
    have hn1 : 1 ≤ n' := (mem_Ioo.mp hI).1
    have hmul := ChowlaCore.smoothPart_mul_roughPart z n' hn1
    have hcop := ChowlaCore.coprime_of_isSmooth_isRough
      (ChowlaCore.smoothPart_isSmooth z n') (ChowlaCore.roughPart_isRough z n')
    have hμmul : (moebius n' : ℝ) =
        (moebius (ChowlaCore.smoothPart z n') : ℝ) * (moebius (ChowlaCore.roughPart z n') : ℝ) := by
      have hZ : moebius n' = moebius (ChowlaCore.smoothPart z n') * moebius (ChowlaCore.roughPart z n') := by
        conv_lhs => rw [← hmul]
        exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      exact_mod_cast hZ
    rw [hμmul, ChowlaCore.vaughan_exact_on_gt W (ChowlaCore.roughPart z n') hr_gt]
    have hc_ne1 :
        (∑ c ∈ (ChowlaCore.roughPart z n').divisors,
          if W < c ∧ W < ChowlaCore.roughPart z n' / c then
            ((if c = 1 then (1 : ℝ) else 0) - ∑ d ∈ c.divisors, if d ≤ W then (moebius d : ℝ) else 0) *
              (moebius (ChowlaCore.roughPart z n' / c) : ℝ)
          else 0) =
        ∑ c ∈ (ChowlaCore.roughPart z n').divisors,
          if W < c ∧ W < ChowlaCore.roughPart z n' / c then
            (-(∑ d ∈ c.divisors, if d ≤ W then (moebius d : ℝ) else 0)) *
              (moebius (ChowlaCore.roughPart z n' / c) : ℝ)
          else 0 := by
      refine sum_congr rfl fun c _ => ?_
      by_cases hc : W < c ∧ W < ChowlaCore.roughPart z n' / c
      · have hne1 : c ≠ 1 := by omega
        rw [if_pos hc, if_pos hc, if_neg hne1, zero_sub]
      · rw [if_neg hc, if_neg hc]
    rw [hc_ne1]; ring
  rw [hstep1]
  congr 1
  · -- Part A: Type I bijection (n', d₁, d₂) ↔ (s, d₁, d₂, m)
    congr 1
    set DomN := (Ioo 0 h).filter (fun n' =>
      n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Qs (ChowlaCore.smoothPart z n') ∧
      ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n')
    -- Rewrite LHS as sum over 4-tuples (s, d₁, d₂, m) via Finset.sum_nbij'
    let Lset : Finset (ℕ × ℕ × ℕ) :=
      (DomN.biUnion fun n' =>
        ((ChowlaCore.roughPart z n').divisors.filter (fun d₁ => d₁ ≤ W)).biUnion fun d₁ =>
          (((ChowlaCore.roughPart z n') / d₁).divisors.filter (fun d₂ => d₂ ≤ W)).image fun d₂ =>
            (n', d₁, d₂))
    let Rset : Finset (ℕ × ℕ × ℕ × ℕ) :=
      (((Icc 1 S₀).filter isGoodS).biUnion fun s =>
        ((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).biUnion fun d₁ =>
          ((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).biUnion fun d₂ =>
            ((Ioc 0 ((h - 1) / (s * d₁ * d₂))).filter
              (fun m => m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m)).image fun m =>
                (s, d₁, d₂, m))
    have hL_eq :
        (∑ n' ∈ DomN,
          (moebius (ChowlaCore.smoothPart z n') : ℝ) *
            (∑ d₁ ∈ (ChowlaCore.roughPart z n').divisors, ∑ d₂ ∈ ((ChowlaCore.roughPart z n') / d₁).divisors,
              if d₁ ≤ W ∧ d₂ ≤ W then (moebius d₁ : ℝ) * (moebius d₂ : ℝ) else 0) * F (h - n')) =
        ∑ x ∈ Lset,
          (moebius (ChowlaCore.smoothPart z x.1) : ℝ) * (moebius x.2.1 : ℝ) * (moebius x.2.2 : ℝ) * F (h - x.1) := by
      dsimp only [Lset]
      rw [Finset.sum_biUnion]
      · refine sum_congr rfl fun n' _ => ?_
        rw [Finset.sum_biUnion]
        · have h1 :
              (moebius (ChowlaCore.smoothPart z n') : ℝ) *
                (∑ d₁ ∈ (ChowlaCore.roughPart z n').divisors, ∑ d₂ ∈ ((ChowlaCore.roughPart z n') / d₁).divisors,
                  if d₁ ≤ W ∧ d₂ ≤ W then (moebius d₁ : ℝ) * (moebius d₂ : ℝ) else 0) * F (h - n') =
              ∑ d₁ ∈ (ChowlaCore.roughPart z n').divisors.filter (fun d₁ => d₁ ≤ W),
                ∑ d₂ ∈ ((ChowlaCore.roughPart z n') / d₁).divisors.filter (fun d₂ => d₂ ≤ W),
                  (moebius (ChowlaCore.smoothPart z n') : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) * F (h - n') := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
            refine sum_congr rfl fun d₁ _ => ?_
            by_cases hd₁ : d₁ ≤ W
            · rw [if_pos hd₁, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
              refine sum_congr rfl fun d₂ _ => ?_
              by_cases hd₂ : d₂ ≤ W
              · rw [if_pos ⟨hd₁, hd₂⟩, if_pos hd₂]; ring
              · rw [if_neg (fun hc => hd₂ hc.2), if_neg hd₂]; ring
            · rw [if_neg hd₁]
              have h0 : (∑ d₂ ∈ ((ChowlaCore.roughPart z n') / d₁).divisors,
                  if d₁ ≤ W ∧ d₂ ≤ W then (moebius d₁ : ℝ) * (moebius d₂ : ℝ) else 0) = 0 :=
                sum_eq_zero fun _ _ => if_neg fun hc => hd₁ hc.1
              rw [h0]; ring
          rw [h1]
          refine sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_image (fun a _ b _ h => by injection h with _ h'; injection h')]
        · intro d₁ _ d₁' _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases mem_image.mp hx1 with ⟨_, _, rfl⟩
          rcases mem_image.mp hx2 with ⟨_, _, h⟩
          injection h with _ h'; injection h' with h1 _; exact hne h1.symm
      · intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_biUnion.mp hx1 with ⟨_, _, hx1'⟩; rcases mem_image.mp hx1' with ⟨_, _, rfl⟩
        rcases mem_biUnion.mp hx2 with ⟨_, _, hx2'⟩; rcases mem_image.mp hx2' with ⟨_, _, h⟩
        injection h with h1 _; exact hne h1.symm
    have hR_eq :
        (∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            (moebius s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
              ∑ m ∈ Ioc 0 ((h - 1) / (s * d₁ * d₂)),
                if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then
                  F (h - (s * d₁ * d₂) * m)
                else 0) =
        ∑ y ∈ Rset,
          (moebius y.1 : ℝ) * (moebius y.2.1 : ℝ) * (moebius y.2.2.1 : ℝ) * F (h - (y.1 * y.2.1 * y.2.2.1) * y.2.2.2) := by
      dsimp only [Rset]
      rw [Finset.sum_biUnion]
      · refine sum_congr rfl fun s _ => ?_
        rw [Finset.sum_biUnion]
        · refine sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_biUnion]
          · refine sum_congr rfl fun d₂ _ => ?_
            rw [Finset.sum_image (fun a _ b _ h => by injection h with _ h1; injection h1 with _ h2; injection h2)]
            rw [Finset.sum_filter, Finset.mul_sum]
            refine sum_congr rfl fun m _ => by split_ifs <;> ring
          · intro d₂ _ d₂' _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
            rcases mem_image.mp hy1 with ⟨_, _, rfl⟩; rcases mem_image.mp hy2 with ⟨_, _, h⟩
            injection h with _ h1; injection h1 with _ h2; injection h2 with h3 _; exact hne h3.symm
        · intro d₁ _ d₁' _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
          rcases mem_biUnion.mp hy1 with ⟨_, _, hy1'⟩; rcases mem_image.mp hy1' with ⟨_, _, rfl⟩
          rcases mem_biUnion.mp hy2 with ⟨_, _, hy2'⟩; rcases mem_image.mp hy2' with ⟨_, _, h⟩
          injection h with _ h1; injection h1 with h2 _; exact hne h2.symm
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
        rcases mem_biUnion.mp hy1 with ⟨_, _, hy1'⟩; rcases mem_biUnion.mp hy1' with ⟨_, _, hy1''⟩
        rcases mem_image.mp hy1'' with ⟨_, _, rfl⟩
        rcases mem_biUnion.mp hy2 with ⟨_, _, hy2'⟩; rcases mem_biUnion.mp hy2' with ⟨_, _, hy2''⟩
        rcases mem_image.mp hy2'' with ⟨_, _, h⟩
        injection h with h1 _; exact hne h1.symm
    rw [hL_eq, hR_eq]
    refine Finset.sum_nbij'
      (fun x => (ChowlaCore.smoothPart z x.1, x.2.1, x.2.2, (ChowlaCore.roughPart z x.1 / x.2.1) / x.2.2))
      (fun y => (y.1 * y.2.1 * y.2.2.1 * y.2.2.2, y.2.1, y.2.2.1))
      ?_ ?_ ?_ ?_ ?_
    · -- Forward map lands in Rset
      intro x hx
      dsimp only [Lset] at hx
      rcases mem_biUnion.mp hx with ⟨n', hn', hx1⟩
      rcases mem_biUnion.mp hx1 with ⟨d₁, hd₁, hx2⟩
      rcases mem_image.mp hx2 with ⟨d₂, hd₂, rfl⟩
      rcases mem_filter.mp hn' with ⟨hI, hcop_n', hnd_n', hQs, hs_le, hr_gt⟩
      have hn1 : 1 ≤ n' := (mem_Ioo.mp hI).1
      have hnlt : n' < h := (mem_Ioo.mp hI).2
      set s := ChowlaCore.smoothPart z n'
      set r := ChowlaCore.roughPart z n'
      have hsr : s * r = n' := ChowlaCore.smoothPart_mul_roughPart z n' hn1
      have hs_sm : ChowlaCore.isSmooth z s := ChowlaCore.smoothPart_isSmooth z n'
      have hr_rg : ChowlaCore.isRough z r := ChowlaCore.roughPart_isRough z n'
      have hs_cop : s.Coprime h := hcop_n'.coprime_dvd_left ⟨r, hsr.symm⟩
      have hr_cop : r.Coprime h := hcop_n'.coprime_dvd_left ⟨s, by rw [mul_comm, hsr]⟩
      rcases mem_filter.mp hd₁ with ⟨hd₁_div, hd₁_W⟩
      rcases mem_filter.mp hd₂ with ⟨hd₂_div, hd₂_W⟩
      have hd₁_r : d₁ ∣ r := (Nat.mem_divisors.mp hd₁_div).1
      have hd₂_rd : d₂ ∣ r / d₁ := (Nat.mem_divisors.mp hd₂_div).1
      have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos hd₁_r hr_rg.1
      have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_dvd_of_pos hd₂_rd (Nat.div_pos (Nat.le_of_dvd hr_rg.1 hd₁_r) hd₁_pos)
      set m := (r / d₁) / d₂
      have hm_eq : d₁ * d₂ * m = r := by
        calc d₁ * d₂ * m = d₁ * (d₂ * ((r / d₁) / d₂)) := by ring
          _ = d₁ * (r / d₁) := by rw [Nat.mul_div_cancel' hd₂_rd]
          _ = r := Nat.mul_div_cancel' hd₁_r
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
        rw [hm0, mul_zero] at hm_eq
        have hr1 : 1 ≤ r := hr_rg.1
        omega
      have hd_rough : ∀ d, d ∣ r → ChowlaCore.isRough z d := fun d hd =>
        ⟨Nat.pos_of_dvd_of_pos hd hr_rg.1, fun p hp =>
          hr_rg.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd, by have := hr_rg.1; omega⟩)⟩
      have hd₁_rg := hd_rough d₁ hd₁_r
      have hd₂_rg := hd_rough d₂ (dvd_trans hd₂_rd (Nat.div_dvd_of_dvd hd₁_r))
      have hm_rg := hd_rough m ⟨d₁ * d₂, by rw [mul_comm, hm_eq]⟩
      have hs_good : isGoodS s := ⟨hs_sm, hs_le, hs_cop,
        fun p hp hps => hnd_n' p hp (dvd_trans hps ⟨r, hsr.symm⟩), hQs⟩
      have hm_le : m ≤ (h - 1) / (s * d₁ * d₂) := by
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos hs_sm.1 hd₁_pos) hd₂_pos)]
        have hprod : m * (s * d₁ * d₂) = n' := by calc m * (s * d₁ * d₂) = s * (d₁ * d₂ * m) := by ring
          _ = s * r := by rw [hm_eq]
          _ = n' := hsr
        have hlt : m * (s * d₁ * d₂) < h := by rw [hprod]; exact hnlt
        omega
      dsimp only [Rset]
      refine mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_Icc.mpr ⟨hs_sm.1, hs_le⟩, hs_good⟩,
        mem_biUnion.mpr ⟨d₁, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₁_pos, hd₁_W⟩, hr_cop.coprime_dvd_left hd₁_r, hd₁_rg⟩,
        mem_biUnion.mpr ⟨d₂, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₂_pos, hd₂_W⟩,
            hr_cop.coprime_dvd_left (dvd_trans hd₂_rd (Nat.div_dvd_of_dvd hd₁_r)), hd₂_rg⟩,
        mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm_pos, hm_le⟩,
            hr_cop.coprime_dvd_left ⟨d₁ * d₂, by rw [mul_comm, hm_eq]⟩,
            (hrough_iff m hm_pos (hr_cop.coprime_dvd_left ⟨d₁ * d₂, by rw [mul_comm, hm_eq]⟩)).mp hm_rg,
            hm_eq.symm ▸ hr_gt⟩, rfl⟩⟩⟩⟩
    · -- Backward map lands in Lset
      intro y hy
      dsimp only [Rset] at hy
      rcases mem_biUnion.mp hy with ⟨s, hs, hy1⟩
      rcases mem_biUnion.mp hy1 with ⟨d₁, hd₁, hy2⟩
      rcases mem_biUnion.mp hy2 with ⟨d₂, hd₂, hy3⟩
      rcases mem_image.mp hy3 with ⟨m, hm, rfl⟩
      rcases mem_filter.mp hs with ⟨_, hs_sm, hs_le, hs_cop, hs_nd, hs_Qs⟩
      rcases mem_filter.mp hd₁ with ⟨hd₁I, hd₁_cop, hd₁_rg⟩
      rcases mem_filter.mp hd₂ with ⟨hd₂I, hd₂_cop, hd₂_rg⟩
      rcases mem_filter.mp hm with ⟨hmI, hm_cop, hm_P1, hr_gt⟩
      have hm1 : 1 ≤ m := (mem_Ioc.mp hmI).1
      have hm_rg : ChowlaCore.isRough z m := (hrough_iff m hm1 hm_cop).mpr hm_P1
      set r := d₁ * d₂ * m
      have hr_rg : ChowlaCore.isRough z r := by
        refine ⟨Nat.mul_pos (Nat.mul_pos hd₁_rg.1 hd₂_rg.1) hm1, fun p hp => ?_⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp hpd with h12 | hm'
        · rcases hpr.dvd_mul.mp h12 with h1 | h2
          · exact hd₁_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h1, by have := hd₁_rg.1; omega⟩)
          · exact hd₂_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h2, by have := hd₂_rg.1; omega⟩)
        · exact hm_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hm', by omega⟩)
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_sm hr_rg
      have hprod_eq : s * d₁ * d₂ * m = s * r := by dsimp [r]; ring
      have hnlt : s * d₁ * d₂ * m < h := by
        have hle := (mem_Ioc.mp hmI).2
        have hmul : m * (s * d₁ * d₂) ≤ h - 1 :=
          (Nat.le_div_iff_mul_le (by have := hs_sm.1; have := hd₁_rg.1; have := hd₂_rg.1; positivity)).mp hle
        have : s * d₁ * d₂ * m = m * (s * d₁ * d₂) := by ring
        omega
      have hn_cop : (s * d₁ * d₂ * m).Coprime h := ((hs_cop.mul_left hd₁_cop).mul_left hd₂_cop).mul_left hm_cop
      have hn_nd : ∀ p ∈ g_sm, ¬ p ∣ s * d₁ * d₂ * m := fun p hp hdv => by
        rw [hprod_eq] at hdv
        rcases (hg_sm p hp).1.dvd_mul.mp hdv with hps | hpr
        · exact hs_nd p hp hps
        · have hgt := hr_rg.2 p (Nat.mem_primeFactors.mpr ⟨(hg_sm p hp).1, hpr, by have := hr_rg.1; omega⟩)
          have hle := (hg_sm p hp).2
          omega
      have hn_mem : s * d₁ * d₂ * m ∈ DomN := by
        refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨by have := hs_sm.1; have := hd₁_rg.1; have := hd₂_rg.1; positivity, hnlt⟩,
          hn_cop, hn_nd, ?_, ?_, ?_⟩
        · rw [hprod_eq, huniq.1]; exact hs_Qs
        · rw [hprod_eq, huniq.1]; exact hs_le
        · rw [hprod_eq, huniq.2]; exact hr_gt
      have hd₁_r : d₁ ∣ r := ⟨d₂ * m, by dsimp [r]; ring⟩
      have hrd1 : r / d₁ = d₂ * m := by
        have : r = d₁ * (d₂ * m) := by dsimp [r]; ring
        rw [this, Nat.mul_div_cancel_left _ hd₁_rg.1]
      dsimp only [Lset]
      refine mem_biUnion.mpr ⟨s * d₁ * d₂ * m, hn_mem, ?_⟩
      rw [hprod_eq, huniq.2]
      refine mem_biUnion.mpr ⟨d₁, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁_r, by have := hr_rg.1; omega⟩, (mem_Icc.mp hd₁I).2⟩,
        mem_image.mpr ⟨d₂, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by rw [hrd1]; exact dvd_mul_right d₂ m,
          by rw [hrd1]; have := hd₂_rg.1; positivity⟩, (mem_Icc.mp hd₂I).2⟩, rfl⟩⟩
    · -- Left inverse
      intro x hx
      dsimp only [Lset] at hx
      rcases mem_biUnion.mp hx with ⟨n', hn', hx1⟩
      rcases mem_biUnion.mp hx1 with ⟨d₁, hd₁, hx2⟩
      rcases mem_image.mp hx2 with ⟨d₂, hd₂, rfl⟩
      have hn1 : 1 ≤ n' := (mem_Ioo.mp (mem_filter.mp hn').1).1
      have hd₁_r : d₁ ∣ ChowlaCore.roughPart z n' := (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1
      have hd₂_rd : d₂ ∣ ChowlaCore.roughPart z n' / d₁ := (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1
      have hmul : ChowlaCore.smoothPart z n' * d₁ * d₂ * (ChowlaCore.roughPart z n' / d₁ / d₂) = n' := by
        calc ChowlaCore.smoothPart z n' * d₁ * d₂ * (ChowlaCore.roughPart z n' / d₁ / d₂)
            = ChowlaCore.smoothPart z n' * (d₁ * (d₂ * (ChowlaCore.roughPart z n' / d₁ / d₂))) := by ring
          _ = ChowlaCore.smoothPart z n' * (d₁ * (ChowlaCore.roughPart z n' / d₁)) := by rw [Nat.mul_div_cancel' hd₂_rd]
          _ = ChowlaCore.smoothPart z n' * ChowlaCore.roughPart z n' := by rw [Nat.mul_div_cancel' hd₁_r]
          _ = n' := ChowlaCore.smoothPart_mul_roughPart z n' hn1
      simp only [hmul]
    · -- Right inverse
      intro y hy
      dsimp only [Rset] at hy
      rcases mem_biUnion.mp hy with ⟨s, hs, hy1⟩
      rcases mem_biUnion.mp hy1 with ⟨d₁, hd₁, hy2⟩
      rcases mem_biUnion.mp hy2 with ⟨d₂, hd₂, hy3⟩
      rcases mem_image.mp hy3 with ⟨m, hm, rfl⟩
      rcases mem_filter.mp hs with ⟨_, hs_sm, _, _, _, _⟩
      rcases mem_filter.mp hd₁ with ⟨_, _, hd₁_rg⟩
      rcases mem_filter.mp hd₂ with ⟨_, _, hd₂_rg⟩
      rcases mem_filter.mp hm with ⟨hmI, hm_cop, hm_P1, _⟩
      have hm_rg := (hrough_iff m (mem_Ioc.mp hmI).1 hm_cop).mpr hm_P1
      have hr_rg : ChowlaCore.isRough z (d₁ * d₂ * m) := by
        refine ⟨Nat.mul_pos (Nat.mul_pos hd₁_rg.1 hd₂_rg.1) hm_rg.1, fun p hp => ?_⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp hpd with h12 | hm'
        · rcases hpr.dvd_mul.mp h12 with h1 | h2
          · exact hd₁_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h1, by have := hd₁_rg.1; omega⟩)
          · exact hd₂_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h2, by have := hd₂_rg.1; omega⟩)
        · exact hm_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hm', by have := hm_rg.1; omega⟩)
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_sm hr_rg
      have hprod_eq : s * d₁ * d₂ * m = s * (d₁ * d₂ * m) := by ring
      have hdiv : d₁ * d₂ * m / d₁ / d₂ = m := by
        rw [show d₁ * d₂ * m = d₁ * (d₂ * m) by ring,
          Nat.mul_div_cancel_left _ hd₁_rg.1, Nat.mul_div_cancel_left _ hd₂_rg.1]
      simp only [hprod_eq, huniq.1, huniq.2, hdiv]
    · -- Term equality
      intro x hx
      dsimp only [Lset] at hx
      rcases mem_biUnion.mp hx with ⟨n', hn', hx1⟩
      rcases mem_biUnion.mp hx1 with ⟨d₁, hd₁, hx2⟩
      rcases mem_image.mp hx2 with ⟨d₂, hd₂, rfl⟩
      have hn1 : 1 ≤ n' := (mem_Ioo.mp (mem_filter.mp hn').1).1
      have hd₁_r : d₁ ∣ ChowlaCore.roughPart z n' := (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1
      have hd₂_rd : d₂ ∣ ChowlaCore.roughPart z n' / d₁ := (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1
      have hmul : ChowlaCore.smoothPart z n' * d₁ * d₂ * (ChowlaCore.roughPart z n' / d₁ / d₂) = n' := by
        calc ChowlaCore.smoothPart z n' * d₁ * d₂ * (ChowlaCore.roughPart z n' / d₁ / d₂)
            = ChowlaCore.smoothPart z n' * (d₁ * (d₂ * (ChowlaCore.roughPart z n' / d₁ / d₂))) := by ring
          _ = ChowlaCore.smoothPart z n' * (d₁ * (ChowlaCore.roughPart z n' / d₁)) := by rw [Nat.mul_div_cancel' hd₂_rd]
          _ = ChowlaCore.smoothPart z n' * ChowlaCore.roughPart z n' := by rw [Nat.mul_div_cancel' hd₁_r]
          _ = n' := ChowlaCore.smoothPart_mul_roughPart z n' hn1
      simp only [hmul]
  · -- Part B: Type II bijection (n', c) ↔ (m = roughPart z n' / c, n = smoothPart z n' * c)
    set DomN := (Ioo 0 h).filter (fun n' =>
      n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Qs (ChowlaCore.smoothPart z n') ∧
      ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n')
    let Lset2 : Finset (ℕ × ℕ) :=
      DomN.biUnion fun n' =>
        ((ChowlaCore.roughPart z n').divisors.filter (fun c => W < c ∧ W < ChowlaCore.roughPart z n' / c)).image
          fun c => (n', c)
    let Rset2 : Finset (ℕ × ℕ) :=
      (Ioc W h ×ˢ Ioc W h).filter (fun mn =>
        mn.1 * mn.2 < h ∧ mn.1.Coprime h ∧ ChowlaCore.isRough z mn.1 ∧
        mn.2.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z mn.2) ∧ W < ChowlaCore.roughPart z mn.2)
    have hL2 :
        (∑ n' ∈ DomN,
          (moebius (ChowlaCore.smoothPart z n') : ℝ) *
            (∑ c ∈ (ChowlaCore.roughPart z n').divisors,
              if W < c ∧ W < ChowlaCore.roughPart z n' / c then
                (-(∑ d ∈ c.divisors, if d ≤ W then (moebius d : ℝ) else 0)) *
                  (moebius (ChowlaCore.roughPart z n' / c) : ℝ)
              else 0) * F (h - n')) =
        ∑ x ∈ Lset2,
          (moebius (ChowlaCore.roughPart z x.1 / x.2) : ℝ) *
            ((moebius (ChowlaCore.smoothPart z x.1) : ℝ) *
              (-(∑ d ∈ x.2.divisors, if d ≤ W then (moebius d : ℝ) else 0))) * F (h - x.1) := by
      dsimp only [Lset2]
      rw [Finset.sum_biUnion]
      · refine sum_congr rfl fun n' _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => by injection h)]
        rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun c _ => by split_ifs <;> ring
      · intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨_, _, rfl⟩; rcases mem_image.mp hx2 with ⟨_, _, h⟩
        injection h with h1 _; exact hne h1.symm
    have hR2 :
        (∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h,
          if m * n < h then α₀ m * β_raw n * F (h - m * n) else 0) =
        ∑ y ∈ Rset2,
          (moebius y.1 : ℝ) *
            ((moebius (ChowlaCore.smoothPart z y.2) : ℝ) *
              (-(∑ d ∈ (ChowlaCore.roughPart z y.2).divisors, if d ≤ W then (moebius d : ℝ) else 0))) *
            F (h - y.1 * y.2) := by
      dsimp only [Rset2]
      rw [← Finset.sum_product', Finset.sum_filter]
      refine sum_congr rfl fun mn _ => ?_
      dsimp only [α₀, β_raw]
      split_ifs with h1 h2 h3 h4 <;> try (ring)
      all_goals tauto
    rw [hL2, hR2]
    refine Finset.sum_nbij'
      (fun x => (ChowlaCore.roughPart z x.1 / x.2, ChowlaCore.smoothPart z x.1 * x.2))
      (fun y => (y.1 * y.2, ChowlaCore.roughPart z y.2))
      ?_ ?_ ?_ ?_ ?_
    · -- Forward map lands in Rset2
      intro x hx
      dsimp only [Lset2] at hx
      rcases mem_biUnion.mp hx with ⟨n', hn', hx1⟩
      rcases mem_image.mp hx1 with ⟨c, hc, rfl⟩
      rcases mem_filter.mp hn' with ⟨hI, hcop_n', hnd_n', hQs, hs_le, _⟩
      rcases mem_filter.mp hc with ⟨hc_div, hc_W, hm_W⟩
      have hn1 : 1 ≤ n' := (mem_Ioo.mp hI).1
      have hnlt : n' < h := (mem_Ioo.mp hI).2
      set s := ChowlaCore.smoothPart z n'
      set r := ChowlaCore.roughPart z n'
      have hsr : s * r = n' := ChowlaCore.smoothPart_mul_roughPart z n' hn1
      have hs_sm := ChowlaCore.smoothPart_isSmooth z n'
      have hr_rg := ChowlaCore.roughPart_isRough z n'
      have hc_r : c ∣ r := (Nat.mem_divisors.mp hc_div).1
      set m := r / c
      have hcm : m * c = r := by rw [mul_comm]; exact Nat.mul_div_cancel' hc_r
      have hmn_eq : m * (s * c) = n' := by calc m * (s * c) = s * (m * c) := by ring
        _ = s * r := by rw [hcm]
        _ = n' := hsr
      have hm_rg : ChowlaCore.isRough z m := ⟨by omega, fun p hp =>
        hr_rg.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp) ⟨c, hcm.symm⟩, by have := hr_rg.1; omega⟩)⟩
      have hc_rg : ChowlaCore.isRough z c := ⟨by omega, fun p hp =>
        hr_rg.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp) hc_r, by have := hr_rg.1; omega⟩)⟩
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_sm hc_rg
      have hm_le_h : m ≤ h := by
        have : m ≤ m * (s * c) := Nat.le_mul_of_pos_right m (Nat.mul_pos hs_sm.1 (by omega))
        omega
      have hsc_gt : W < s * c := by
        have : c ≤ s * c := Nat.le_mul_of_pos_left c hs_sm.1; omega
      have hsc_le_h : s * c ≤ h := by
        have : s * c ≤ m * (s * c) := Nat.le_mul_of_pos_left (s * c) (by omega)
        omega
      have hs_good : isGoodS s := ⟨hs_sm, hs_le, hcop_n'.coprime_dvd_left ⟨r, hsr.symm⟩,
        fun p hp hps => hnd_n' p hp (dvd_trans hps ⟨r, hsr.symm⟩), hQs⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hm_W, hm_le_h⟩, mem_Ioc.mpr ⟨hsc_gt, hsc_le_h⟩⟩,
        hmn_eq.symm ▸ hnlt, hcop_n'.coprime_dvd_left ⟨s * c, hmn_eq.symm⟩, hm_rg,
        hcop_n'.coprime_dvd_left ⟨m, by rw [mul_comm, hmn_eq]⟩,
        huniq.1.symm ▸ hs_good, huniq.2.symm ▸ hc_W⟩
    · -- Backward map lands in Lset2
      intro y hy
      rcases mem_filter.mp hy with ⟨hprod, hlt, hm_cop, hm_rg, hn_cop, ⟨hs_sm, hs_le, _, hs_nd, hs_Qs⟩, hk_W⟩
      rcases mem_product.mp hprod with ⟨hmI, hnI⟩
      set m := y.1; set n := y.2
      set s := ChowlaCore.smoothPart z n; set k := ChowlaCore.roughPart z n
      have hsk : s * k = n := ChowlaCore.smoothPart_mul_roughPart z n (by have := (mem_Ioc.mp hnI).1; omega)
      have hk_rg := ChowlaCore.roughPart_isRough z n
      have hmk_rg : ChowlaCore.isRough z (m * k) := by
        refine ⟨Nat.mul_pos hm_rg.1 hk_rg.1, fun p hp => ?_⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h1 | h2
        · exact hm_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h1, by have := hm_rg.1; omega⟩)
        · exact hk_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h2, by have := hk_rg.1; omega⟩)
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_sm hmk_rg
      have hmn_eq : m * n = s * (m * k) := by rw [← hsk]; ring
      have hmn_nd : ∀ p ∈ g_sm, ¬ p ∣ m * n := fun p hp hdv => by
        rw [hmn_eq] at hdv
        rcases (hg_sm p hp).1.dvd_mul.mp hdv with hps | hpr
        · exact hs_nd p hp hps
        · have hgt := hmk_rg.2 p (Nat.mem_primeFactors.mpr ⟨(hg_sm p hp).1, hpr, by have := hmk_rg.1; omega⟩)
          have hle := (hg_sm p hp).2; omega
      have hmk_gt : W < m * k := by
        have : k ≤ m * k := Nat.le_mul_of_pos_left k hm_rg.1; omega
      have hmn_mem : m * n ∈ DomN :=
        mem_filter.mpr ⟨mem_Ioo.mpr ⟨Nat.mul_pos hm_rg.1 (by have := (mem_Ioc.mp hnI).1; omega), hlt⟩,
          hm_cop.mul_left hn_cop, hmn_nd, by rw [hmn_eq, huniq.1]; exact hs_Qs,
          by rw [hmn_eq, huniq.1]; exact hs_le, by rw [hmn_eq, huniq.2]; exact hmk_gt⟩
      dsimp only [Lset2]
      refine mem_biUnion.mpr ⟨m * n, hmn_mem, ?_⟩
      rw [hmn_eq, huniq.2]
      refine mem_image.mpr ⟨k, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left k m, by have := hmk_rg.1; omega⟩,
        hk_W, ?_⟩, rfl⟩
      rw [Nat.mul_div_cancel m hk_rg.1]
      exact (mem_Ioc.mp hmI).1
    · -- Left inverse
      intro x hx
      dsimp only [Lset2] at hx
      rcases mem_biUnion.mp hx with ⟨n', hn', hx1⟩
      rcases mem_image.mp hx1 with ⟨c, hc, rfl⟩
      have hn1 : 1 ≤ n' := (mem_Ioo.mp (mem_filter.mp hn').1).1
      have hc_r : c ∣ ChowlaCore.roughPart z n' := (Nat.mem_divisors.mp (mem_filter.mp hc).1).1
      have hr_rg := ChowlaCore.roughPart_isRough z n'
      have hc_rg : ChowlaCore.isRough z c := ⟨Nat.pos_of_dvd_of_pos hc_r hr_rg.1, fun p hp =>
        hr_rg.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp) hc_r, by have := hr_rg.1; omega⟩)⟩
      have huniq := ChowlaCore.smoothPart_roughPart_unique (ChowlaCore.smoothPart_isSmooth z n') hc_rg
      have hmul : ChowlaCore.roughPart z n' / c * (ChowlaCore.smoothPart z n' * c) = n' := by
        calc ChowlaCore.roughPart z n' / c * (ChowlaCore.smoothPart z n' * c)
            = ChowlaCore.smoothPart z n' * (c * (ChowlaCore.roughPart z n' / c)) := by ring
          _ = ChowlaCore.smoothPart z n' * ChowlaCore.roughPart z n' := by rw [Nat.mul_div_cancel' hc_r]
          _ = n' := ChowlaCore.smoothPart_mul_roughPart z n' hn1
      simp only [hmul, huniq.2]
    · -- Right inverse
      intro y hy
      rcases mem_filter.mp hy with ⟨hprod, _, _, hm_rg, _, ⟨hs_sm, _, _, _, _⟩, _⟩
      have hn1 : 1 ≤ y.2 := by have := (mem_Ioc.mp (mem_product.mp hprod).2).1; omega
      have hsk := ChowlaCore.smoothPart_mul_roughPart z y.2 hn1
      have hk_rg := ChowlaCore.roughPart_isRough z y.2
      have hmk_rg : ChowlaCore.isRough z (y.1 * ChowlaCore.roughPart z y.2) := by
        refine ⟨Nat.mul_pos hm_rg.1 hk_rg.1, fun p hp => ?_⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h1 | h2
        · exact hm_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h1, by have := hm_rg.1; omega⟩)
        · exact hk_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h2, by have := hk_rg.1; omega⟩)
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_sm hmk_rg
      have hmn_eq : y.1 * y.2 = ChowlaCore.smoothPart z y.2 * (y.1 * ChowlaCore.roughPart z y.2) := by
        conv_lhs => rw [← hsk]
        ring
      simp only [hmn_eq, huniq.1, huniq.2, Nat.mul_div_cancel y.1 hk_rg.1, hsk]
    · -- Term equality
      intro x hx
      dsimp only [Lset2] at hx
      rcases mem_biUnion.mp hx with ⟨n', hn', hx1⟩
      rcases mem_image.mp hx1 with ⟨c, hc, rfl⟩
      have hn1 : 1 ≤ n' := (mem_Ioo.mp (mem_filter.mp hn').1).1
      have hc_r : c ∣ ChowlaCore.roughPart z n' := (Nat.mem_divisors.mp (mem_filter.mp hc).1).1
      have hr_rg := ChowlaCore.roughPart_isRough z n'
      have hc_rg : ChowlaCore.isRough z c := ⟨Nat.pos_of_dvd_of_pos hc_r hr_rg.1, fun p hp =>
        hr_rg.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp) hc_r, by have := hr_rg.1; omega⟩)⟩
      have huniq := ChowlaCore.smoothPart_roughPart_unique (ChowlaCore.smoothPart_isSmooth z n') hc_rg
      have hmul : ChowlaCore.roughPart z n' / c * (ChowlaCore.smoothPart z n' * c) = n' := by
        calc ChowlaCore.roughPart z n' / c * (ChowlaCore.smoothPart z n' * c)
            = ChowlaCore.smoothPart z n' * (c * (ChowlaCore.roughPart z n' / c)) := by ring
          _ = ChowlaCore.smoothPart z n' * ChowlaCore.roughPart z n' := by rw [Nat.mul_div_cancel' hc_r]
          _ = n' := ChowlaCore.smoothPart_mul_roughPart z n' hn1
      simp only [huniq.1, huniq.2, hmul]

end
end ChowlaTop
