import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth1
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Totient

namespace SphMS
/-!
# Combinatorial Rosser–Iwaniec Pointwise Inequalities and Finite Termination (`β = 2`)

Proves:
1. The fundamental combinatorial Rosser–Iwaniec inequalities `rosser_iwaniec_pointwise_lower`,
   `rosser_iwaniec_pointwise_upper`, and `rosser_iwaniec_pointwise_upper_int`.
2. The finite-terminating vanishing lemma `T_sum_eq_zero_of_prod_ge` and its range variant
   `T_sum_eq_zero_of_mem_range_prod_ge` (matching `NOTES_K3_DERIVATION.md` §4 and
   `linear_sieve.py:compute_n_term`).
-/

namespace BuchstabSwitching

noncomputable section

/-! ### 3. Fundamental Combinatorial Rosser–Iwaniec Sieve Inequalities -/

private lemma sieveV_ones (P : Finset ℕ) :
    sieveV (fun _ => (1 : ℝ)) P = if P = ∅ then 1 else 0 := by
  by_cases hP : P = ∅
  · subst hP; simp [sieveV]
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hP
    have hzero : sieveV (fun _ => (1 : ℝ)) P = 0 :=
      Finset.prod_eq_zero hp (by norm_num)
    simp [hP, hzero]

private lemma T_sum_ones_nonneg (n : ℕ) (D : ℝ) (P : Finset ℕ) :
    0 ≤ T_sum (fun _ => (1 : ℝ)) n D P := by
  rw [T_sum]
  refine Finset.sum_nonneg fun S _ => ?_
  split_ifs with hS
  · rw [Finset.prod_const_one, one_mul, sieveV_ones]
    split_ifs <;> norm_num
  · exact le_rfl

/-- Fundamental combinatorial Rosser–Iwaniec lower-bound sieve inequality (`β = 2`). -/
theorem rosser_iwaniec_pointwise_lower (P : Finset ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) (_hD : 1 ≤ D) :
    ∑ S ∈ P.powerset.filter (DMinus D), (-1 : ℤ) ^ S.card ≤ if P = ∅ then 1 else 0 := by
  have hreal : (∑ S ∈ P.powerset.filter (DMinus D), (-1 : ℝ) ^ S.card) ≤
      if P = ∅ then (1 : ℝ) else 0 := by
    have heq := ri_main_term_lower_eq (fun _ => (1 : ℝ)) D P hP
    simp only [Finset.prod_const_one, mul_one] at heq
    rw [heq, sieveV_ones]
    have hT : 0 ≤ ∑ k ∈ Finset.Icc 1 P.card, T_sum (fun _ => (1 : ℝ)) (2 * k) D P :=
      Finset.sum_nonneg fun k _ => T_sum_ones_nonneg (2 * k) D P
    linarith
  have hcast : ((∑ S ∈ P.powerset.filter (DMinus D), (-1 : ℤ) ^ S.card : ℤ) : ℝ) ≤
      ((if P = ∅ then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    push_cast
    simpa [apply_ite (Int.cast : ℤ → ℝ)] using hreal
  exact Int.cast_le.mp hcast

/-- Fundamental combinatorial Rosser–Iwaniec upper-bound sieve inequality (`β = 2`). -/
theorem rosser_iwaniec_pointwise_upper (P : Finset ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) (_hD : 1 ≤ D) :
    (if P = ∅ then (1 : ℝ) else 0) ≤
      ∑ S ∈ P.powerset.filter (DPlus D), (-1 : ℝ) ^ S.card := by
  have heq := ri_main_term_upper_eq (fun _ => (1 : ℝ)) D P hP
  simp only [Finset.prod_const_one, mul_one] at heq
  rw [heq, sieveV_ones]
  have hT : 0 ≤ ∑ k ∈ Finset.Icc 1 P.card, T_sum (fun _ => (1 : ℝ)) (2 * k - 1) D P :=
    Finset.sum_nonneg fun k _ => T_sum_ones_nonneg (2 * k - 1) D P
  linarith

/-- Integer-valued version of `rosser_iwaniec_pointwise_upper`. -/
theorem rosser_iwaniec_pointwise_upper_int (P : Finset ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hD : 1 ≤ D) :
    (if P = ∅ then (1 : ℤ) else 0) ≤
      ∑ S ∈ P.powerset.filter (DPlus D), (-1 : ℤ) ^ S.card := by
  have hreal := rosser_iwaniec_pointwise_upper P D hP hD
  have hcast : ((if P = ∅ then (1 : ℤ) else 0 : ℤ) : ℝ) ≤
      ((∑ S ∈ P.powerset.filter (DPlus D), (-1 : ℤ) ^ S.card : ℤ) : ℝ) := by
    push_cast
    simpa [apply_ite (Int.cast : ℤ → ℝ)] using hreal
  exact Int.cast_le.mp hcast

/-! ### 4. Finite-Terminating Vanishing Lemma (`T_sum_eq_zero_of_prod_ge`) -/

private lemma sort_sublist_of_subset {S P : Finset ℕ} (hSP : S ⊆ P) :
    (S.sort (· ≤ ·)).Sublist (P.sort (· ≤ ·)) := by
  have hfilt : (P.sort (· ≤ ·)).filter (fun x => decide (x ∈ S)) = S.sort (· ≤ ·) := by
    have hnodup : ((P.sort (· ≤ ·)).filter (fun x => decide (x ∈ S))).Nodup :=
      (P.sort_nodup (· ≤ ·)).filter _
    have hsort : ((P.sort (· ≤ ·)).filter (fun x => decide (x ∈ S))).Pairwise (· ≤ ·) :=
      (P.pairwise_sort (· ≤ ·)).filter _
    have htoFin : ((P.sort (· ≤ ·)).filter (fun x => decide (x ∈ S))).toFinset = S := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hSP h, h⟩⟩
    have hres := (List.toFinset_sort (· ≤ ·) hnodup).mpr hsort
    rw [htoFin] at hres
    exact hres.symm
  rw [← hfilt]
  exact List.filter_sublist

private lemma sublist_getElem_le {L₁ L₂ : List ℕ} (hsub : L₁.Sublist L₂) :
    L₂.Pairwise (· ≤ ·) →
      ∀ (j : ℕ) (hj : j < L₁.length),
        ∃ (k : ℕ) (hk : k < L₂.length), j ≤ k ∧ L₁[j] = L₂[k] := by
  induction hsub with
  | slnil =>
      intro _ j hj; simp at hj
  | cons a _ ih =>
      intro hsorted j hj
      have hsorted' := (List.pairwise_cons.mp hsorted).2
      rcases ih hsorted' j hj with ⟨k, hk, hjk, heq⟩
      exact ⟨k + 1, Nat.succ_lt_succ hk, by omega, heq⟩
  | cons_cons a _ ih =>
      intro hsorted j hj
      have hsorted' := (List.pairwise_cons.mp hsorted).2
      cases j with
      | zero =>
          exact ⟨0, by simp, le_rfl, rfl⟩
      | succ j' =>
          rcases ih hsorted' j' (Nat.lt_of_succ_lt_succ hj) with ⟨k, hk, hjk, heq⟩
          exact ⟨k + 1, Nat.succ_lt_succ hk, Nat.succ_le_succ hjk, heq⟩

private lemma getElem_le_of_sublist {L₁ L₂ : List ℕ} (hsub : L₁.Sublist L₂)
    (hsorted : L₂.Pairwise (· ≤ ·)) (j : ℕ) (hj₁ : j < L₁.length) (hj₂ : j < L₂.length) :
    L₂[j] ≤ L₁[j] := by
  rcases sublist_getElem_le hsub hsorted j hj₁ with ⟨k, hk, hjk, heq⟩
  rw [heq]
  exact hsorted.rel_get_of_le hjk

private lemma sort_asc_eq_reverse_desc (S : Finset ℕ) :
    S.sort (· ≤ ·) = (descPrimes S).reverse := by
  have hnodup : (descPrimes S).reverse.Nodup :=
    List.nodup_reverse.mpr (S.sort_nodup (· ≥ ·))
  have hpair : (descPrimes S).reverse.Pairwise (· ≤ ·) :=
    List.pairwise_reverse.mpr (S.pairwise_sort (· ≥ ·))
  have htoFin : (descPrimes S).reverse.toFinset = S := by
    ext x
    simp [descPrimes]
  conv_lhs => rw [← htoFin]
  exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair

/-- **Finite-terminating Rosser–Iwaniec vanishing lemma** (`NOTES_K3_DERIVATION.md` §4 &
`linear_sieve.py:compute_n_term`):
For `n ≥ 3`, if `q 0, q 1, ..., q (n - 1)` lower-bound the `n` smallest elements of `P`
(in 0-based indexing, `q_3` is `q 2` and `∏_{j=4}^n q_j` is `∏ j ∈ Finset.Ico 3 n, q j`)
and `(q 2 : ℝ) ^ 3 * ∏ j ∈ Finset.Ico 3 n, (q j : ℝ) ≥ D`, then `T_sum g n D P = 0`. -/
theorem T_sum_eq_zero_of_prod_ge (g : ℕ → ℝ) (n : ℕ) (hn : 3 ≤ n) (D : ℝ) (P : Finset ℕ)
    (q : ℕ → ℕ)
    (hq_le : ∀ (j : ℕ) (hj : j < P.card), j < n → q j ≤ (P.sort (· ≤ ·))[j]'(by simpa using hj))
    (hprod_ge : D ≤ (q 2 : ℝ) ^ 3 * ∏ j ∈ Finset.Ico 3 n, (q j : ℝ)) :
    T_sum g n D P = 0 := by
  by_cases hcard : P.card < n
  · exact T_sum_eq_zero_of_card_lt hcard
  · have hn_le : n ≤ P.card := not_lt.mp hcard
    rw [T_sum]
    refine Finset.sum_eq_zero fun S hS => ?_
    exfalso
    have hmem := Finset.mem_filter.mp hS
    rcases Finset.mem_powersetCard.mp hmem.1 with ⟨hSP, hScard⟩
    have hlen : (descPrimes S).length = n := by
      rw [descPrimes, Finset.length_sort, hScard]
    have hfor := (riTermCond_iff_forall D 1 (descPrimes S) (by omega)).mp hmem.2
    have hi_lt : n - 3 < (descPrimes S).length - 1 := by omega
    have hi_par : (n - 3) % 2 = ((descPrimes S).length - 1) % 2 := by rw [hlen]; omega
    have hlt := hfor.1 (n - 3) hi_lt hi_par
    rw [one_mul] at hlt
    have hrev : S.sort (· ≤ ·) = (descPrimes S).reverse := sort_asc_eq_reverse_desc S
    have hsub : (S.sort (· ≤ ·)).Sublist (P.sort (· ≤ ·)) := sort_sublist_of_subset hSP
    have hq_S : ∀ (j : ℕ) (hj : j < n),
        q j ≤ (descPrimes S).getD (n - 1 - j) 0 := by
      intro j hj
      have hjP : j < P.card := lt_of_lt_of_le hj hn_le
      have hjS : j < (S.sort (· ≤ ·)).length := by rw [Finset.length_sort, hScard]; exact hj
      have h1 : q j ≤ (P.sort (· ≤ ·))[j]'(by simpa using hjP) := hq_le j hjP hj
      have h2 : (P.sort (· ≤ ·))[j]'(by simpa using hjP) ≤ (S.sort (· ≤ ·))[j]'hjS :=
        getElem_le_of_sublist hsub (P.pairwise_sort (· ≤ ·)) j hjS (by simpa using hjP)
      have hjrev : j < (descPrimes S).reverse.length := by rw [List.length_reverse, hlen]; exact hj
      have h3 : (S.sort (· ≤ ·))[j]'hjS = (descPrimes S).getD (n - 1 - j) 0 := by
        simp only [hrev]
        rw [List.getElem_reverse hjrev, getD_eq_getElem (by rw [hlen]; omega)]
        congr 1
        rw [hlen]
      omega
    have hq2 : (q 2 : ℝ) ≤ ((descPrimes S).getD (n - 3) 0 : ℝ) := by
      have := hq_S 2 (by omega)
      simpa [show n - 1 - 2 = n - 3 by omega] using (Nat.cast_le (α := ℝ)).mpr this
    have hpow : (q 2 : ℝ) ^ 3 ≤ ((descPrimes S).getD (n - 3) 0 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hq2 3
    have hprod_nat :
        ∏ j ∈ Finset.Ico 3 n, q j ≤
          ∏ k ∈ Finset.range (n - 3), (descPrimes S).getD k 0 := by
      have hrew :
          ∏ k ∈ Finset.range (n - 3), (descPrimes S).getD k 0 =
            ∏ j ∈ Finset.Ico 3 n, (descPrimes S).getD (n - 1 - j) 0 := by
        refine Finset.prod_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Ico]; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_range] at hk₁ hk₂; omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          refine ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_range] at hk
          congr 1; omega
      rw [hrew]
      refine Finset.prod_le_prod fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      exact hq_S j hj.2
    have hprod_bij :
        ∏ j ∈ Finset.Ico 3 n, (q j : ℝ) ≤
          ∏ k ∈ Finset.range (n - 3), ((descPrimes S).getD k 0 : ℝ) := by
      have hle_cast : ((∏ j ∈ Finset.Ico 3 n, q j : ℕ) : ℝ) ≤
          ((∏ k ∈ Finset.range (n - 3), (descPrimes S).getD k 0 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hprod_nat
      simpa [Nat.cast_prod] using hle_cast
    have hsplit_prod :
        (∏ j ∈ Finset.range (n - 3 + 1), ((descPrimes S).getD j 0 : ℝ)) *
            ((descPrimes S).getD (n - 3) 0 : ℝ) ^ 2 =
          ((descPrimes S).getD (n - 3) 0 : ℝ) ^ 3 *
            ∏ k ∈ Finset.range (n - 3), ((descPrimes S).getD k 0 : ℝ) := by
      rw [Finset.prod_range_succ]
      ring
    rw [hsplit_prod] at hlt
    have hle_all :
        (q 2 : ℝ) ^ 3 * ∏ j ∈ Finset.Ico 3 n, (q j : ℝ) ≤
          ((descPrimes S).getD (n - 3) 0 : ℝ) ^ 3 *
            ∏ k ∈ Finset.range (n - 3), ((descPrimes S).getD k 0 : ℝ) :=
      mul_le_mul hpow hprod_bij (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    linarith

private lemma le_sort_of_strictMono_range {P : Finset ℕ} {q : ℕ → ℕ}
    (hq_mono : StrictMono q) (hPq : ∀ p ∈ P, ∃ k, q k = p) :
    ∀ (j : ℕ) (hj : j < P.card), q j ≤ (P.sort (· ≤ ·))[j]'(by simpa using hj) := by
  set L := P.sort (· ≤ ·)
  have hlen : L.length = P.card := P.length_sort (· ≤ ·)
  have hsort : L.SortedLT := P.sortedLT_sort
  have hidx : ∀ j (hj : j < L.length), ∃ k, j ≤ k ∧ L[j] = q k := by
    intro j
    induction j with
    | zero =>
        intro hj
        have hmem : L[0] ∈ P := (P.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
        rcases hPq L[0] hmem with ⟨k, hk⟩
        exact ⟨k, Nat.zero_le k, hk.symm⟩
    | succ j ih =>
        intro hj
        have hj' : j < L.length := Nat.lt_of_succ_lt hj
        rcases ih hj' with ⟨k₀, hk₀_ge, hk₀_eq⟩
        have hmem : L[j + 1] ∈ P := (P.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
        rcases hPq L[j + 1] hmem with ⟨k₁, hk₁_eq⟩
        have hlt_val : q k₀ < q k₁ := by
          rw [← hk₀_eq, hk₁_eq]
          exact hsort.getElem_lt_getElem_iff.mpr (Nat.lt_succ_self j)
        have hlt_idx : k₀ < k₁ := hq_mono.lt_iff_lt.mp hlt_val
        exact ⟨k₁, by omega, hk₁_eq.symm⟩
  intro j hj
  have hjL : j < L.length := by simpa [L] using hj
  rcases hidx j hjL with ⟨k, hjk, heq⟩
  rw [show (P.sort (· ≤ ·))[j]'(by simpa using hj) = L[j] from rfl, heq]
  exact hq_mono.monotone hjk

/-- Variant of `T_sum_eq_zero_of_prod_ge` when `P` is a finite subset of the range of a strictly
increasing sequence `q : ℕ → ℕ` (such as primes `≥ p_*` in `compute_n_term`). -/
theorem T_sum_eq_zero_of_mem_range_prod_ge (g : ℕ → ℝ) (n : ℕ) (hn : 3 ≤ n) (D : ℝ) (P : Finset ℕ)
    (q : ℕ → ℕ) (hq_mono : StrictMono q) (hPq : ∀ p ∈ P, ∃ k, q k = p)
    (hprod_ge : D ≤ (q 2 : ℝ) ^ 3 * ∏ j ∈ Finset.Ico 3 n, (q j : ℝ)) :
    T_sum g n D P = 0 :=
  T_sum_eq_zero_of_prod_ge g n hn D P q
    (fun j hj _ => le_sort_of_strictMono_range hq_mono hPq j hj) hprod_ge

end

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Elementary Sieve Inequalities, Shifted-Prime Product Splitting, and Two-Variable Mertens

Formalizes:
1. Elementary analytic inequalities used in the explicit linear-sieve regime (`all-even-1p4-under-grh.md` §0.4):
   - `neg_log_one_sub_le`: `-log (1 - x) ≤ x + x^2 / (2 * (1 - x))` for `0 ≤ x < 1`
   - `neg_log_one_sub_ratio_mono`: monotonicity of `(-log (1 - x) - x) / x^2` on `(0, 1)`
   - `log_sub_one_div_strictMonoOn`: strict monotonicity of `log (t - 1) / t` on `[2, 4]`
   - `offsetLogIntegral_lt_div_log_sub_two`: `∫ t in 2..x, 1 / log t < x / (log x - 2)` for `x ≥ exp 5`
2. Shifted-prime Euler-product splitting (`1 - 1/(p-1)` vs twin-prime factor and `1 - 1/p`) and
   monotonicity under omitting divisors `p ∣ N`.
3. Causal running-minimum two-variable Mertens condition (`two_var_mertens_cond_of_excursion`)
   and the large-`u` analytic bound (`eps_large_u_two_var_sound`).
-/

namespace BuchstabSwitching

/-! ## 1. Elementary Analytic Inequalities -/

/-- For `0 ≤ x < 1`, `-Real.log (1 - x) ≤ x + x^2 / (2 * (1 - x))`. -/
theorem neg_log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1 - x) ≤ x + x ^ 2 / (2 * (1 - x)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  let f : ℝ → ℝ := fun t => t + t ^ 2 / (2 * (1 - t)) + Real.log (1 - t)
  have hf_hasDeriv : ∀ t ∈ Set.Icc 0 x,
      HasDerivAt f (t ^ 2 / (2 * (1 - t) ^ 2)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h2t1 : 2 * (1 - t) ≠ 0 := mul_ne_zero two_ne_zero ht1
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h1mt : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    have hden : HasDerivAt (fun s : ℝ => 2 * (1 - s)) (-2) t := by
      simpa using h1mt.const_mul 2
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * (1 - s)))
        ((2 * t ^ (2 - 1) * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2) t :=
      (hasDerivAt_pow 2 t).div hden h2t1
    have h3 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log ht1).comp t h1mt
    convert (h1.add h2).add h3 using 1
    field_simp
    ring
  have hf_cont : ContinuousOn f (Set.Icc 0 x) := fun t ht =>
    (hf_hasDeriv t ht).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) := fun t ht =>
    (hf_hasDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hf_nonneg : ∀ t ∈ interior (Set.Icc 0 x), 0 ≤ deriv f t := by
    intro t ht
    rw [(hf_hasDeriv t (interior_subset ht)).deriv]
    positivity
  have hmono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hf_cont hf_diff hf_nonneg
  have hle : f 0 ≤ f x :=
    hmono ⟨le_rfl, hx_pos.le⟩ ⟨hx_pos.le, le_rfl⟩ hx_pos.le
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

/-- On `(0, 1)`, `x ↦ (-Real.log (1 - x) - x) / x^2` is monotone increasing. -/
theorem neg_log_one_sub_ratio_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    (-Real.log (1 - x) - x) / x ^ 2 ≤ (-Real.log (1 - y) - y) / y ^ 2 := by
  let g : ℝ → ℝ := fun t => (-Real.log (1 - t) - t) / t ^ 2
  have hg_hasDeriv : ∀ t ∈ Set.Ioo 0 1,
      HasDerivAt g (2 * (t + t ^ 2 / (2 * (1 - t)) + Real.log (1 - t)) / t ^ 3) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    have h1mt : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log ht1).comp t h1mt
    have hnum : HasDerivAt (fun s : ℝ => -Real.log (1 - s) - s) (-((1 - t)⁻¹ * (-1)) - 1) t :=
      hlog.neg.sub (hasDerivAt_id t)
    have hden : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    convert hnum.div hden ht2 using 1
    field_simp
    ring
  have hg_cont : ContinuousOn g (Set.Ioo 0 1) := fun t ht =>
    (hg_hasDeriv t ht).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ioo 0 1)) := fun t ht =>
    (hg_hasDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hg_nonneg : ∀ t ∈ interior (Set.Ioo 0 1), 0 ≤ deriv g t := by
    intro t ht
    have ht' : t ∈ Set.Ioo 0 1 := interior_subset ht
    rw [(hg_hasDeriv t ht').deriv]
    have hle := neg_log_one_sub_le ht'.1.le ht'.2
    have hnum_nonneg : 0 ≤ t + t ^ 2 / (2 * (1 - t)) + Real.log (1 - t) := by linarith
    exact div_nonneg (mul_nonneg (by norm_num) hnum_nonneg) (pow_nonneg ht'.1.le 3)
  have hmono : MonotoneOn g (Set.Ioo 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) hg_cont hg_diff hg_nonneg
  exact hmono ⟨hx, lt_of_le_of_lt hxy hy⟩ ⟨lt_of_lt_of_le hx hxy, hy⟩ hxy

/-- `t ↦ Real.log (t - 1) / t` is strictly increasing on `[2, 4]`. -/
theorem log_sub_one_div_strictMonoOn :
    StrictMonoOn (fun t : ℝ => Real.log (t - 1) / t) (Set.Icc 2 4) := by
  let f : ℝ → ℝ := fun t => Real.log (t - 1) / t
  have hexp_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact hsum
  have hlog3_lt : Real.log 3 < 4 / 3 := by
    have hexp4 : (27 : ℝ) < Real.exp 4 := by
      have h1 : (27 : ℝ) < (5 / 2 : ℝ) ^ 4 := by norm_num
      have h2 : (5 / 2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp_ge 4
      have h3 : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hexp43 : (3 : ℝ) < Real.exp (4 / 3) := by
      by_contra hle
      push Not at hle
      have hpow : (Real.exp (4 / 3)) ^ 3 ≤ (3 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle 3
      have h4 : (Real.exp (4 / 3)) ^ 3 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h4] at hpow
      norm_num at hpow
      linarith
    calc Real.log 3 < Real.log (Real.exp (4 / 3)) := Real.log_lt_log (by norm_num) hexp43
      _ = 4 / 3 := Real.log_exp (4 / 3)
  have hf_hasDeriv : ∀ t ∈ Set.Icc (2 : ℝ) 4,
      HasDerivAt f ((t / (t - 1) - Real.log (t - 1)) / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    have hsub : HasDerivAt (fun s : ℝ => s - 1) 1 t := by
      simpa using (hasDerivAt_id' t).sub_const (1 : ℝ)
    have hnum : HasDerivAt (fun s : ℝ => Real.log (s - 1)) ((t - 1)⁻¹ * 1) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log ht1).comp t hsub
    convert hnum.div (hasDerivAt_id' t) ht0 using 1
    field_simp
  have hf_cont : ContinuousOn f (Set.Icc (2 : ℝ) 4) := fun t ht =>
    (hf_hasDeriv t ht).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc 2 4) hf_cont ?_
  intro t ht
  rw [interior_Icc] at ht
  have ht_icc : t ∈ Set.Icc (2 : ℝ) 4 := ⟨ht.1.le, ht.2.le⟩
  rw [(hf_hasDeriv t ht_icc).deriv]
  have ht1_pos : 0 < t - 1 := by linarith [ht.1]
  have ht1_lt3 : t - 1 < 3 := by linarith [ht.2]
  have hfrac : (4 / 3 : ℝ) < t / (t - 1) := by
    have h1 : t / (t - 1) = 1 + 1 / (t - 1) := by
      field_simp [ht1_pos.ne']
      ring
    have h2 : (1 / 3 : ℝ) < 1 / (t - 1) :=
      one_div_lt_one_div_of_lt ht1_pos ht1_lt3
    linarith
  have hlog_lt : Real.log (t - 1) < Real.log 3 := Real.log_lt_log ht1_pos ht1_lt3
  have hnum_pos : 0 < t / (t - 1) - Real.log (t - 1) := by linarith
  exact div_pos hnum_pos (sq_pos_of_pos (by linarith [ht.1]))

private lemma exp_one_gt_27_div_10 : (27 / 10 : ℝ) < Real.exp 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hbd := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by omega : 0 < 4)
  have hsum : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / ↑m.factorial) = 8 / 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_pos (by norm_num : (0 : ℝ) < 1)] at hbd
  norm_num [Nat.factorial] at hbd
  linarith [le_of_abs_le hbd]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_half_lt : Real.exp (1 / 2) < 2 := by
    by_contra hle
    push Not at hle
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hle 2
    have h1 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1] at hsq
    linarith [exp_one_lt_three]
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp (1 / 2)).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hexp_half_lt

private lemma inv_log_continuousOn_Ioi :
    ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.Ioi 1) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
  have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (Set.mem_Ioi.mp ht))
  exact (continuousAt_const.div (Real.continuousAt_log ht0) hlog0).continuousWithinAt

private lemma integral_inv_log_le_const {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hc_pos : 0 < c) (hc : c ≤ Real.log a) :
    ∫ t in a..b, 1 / Real.log t ≤ (b - a) / c := by
  have hsub : Set.uIcc a b ⊆ Set.Ioi 1 := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact Set.mem_Ioi.mpr (by linarith [ht.1])
  have hint1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume a b :=
    (inv_log_continuousOn_Ioi.mono hsub).intervalIntegrable
  have hint2 : IntervalIntegrable (fun _ : ℝ => 1 / c) MeasureTheory.volume a b :=
    intervalIntegrable_const
  calc ∫ t in a..b, 1 / Real.log t
      ≤ ∫ _ in a..b, (1 / c : ℝ) := by
        refine intervalIntegral.integral_mono_on hab hint1 hint2 ?_
        intro t ht
        have hlog_le : c ≤ Real.log t :=
          hc.trans (Real.log_le_log (by linarith) ht.1)
        exact one_div_le_one_div_of_le hc_pos hlog_le
    _ = (b - a) / c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

private lemma integral_inv_log_exp_five_lt :
    ∫ t in (2 : ℝ)..(Real.exp 5), 1 / Real.log t < Real.exp 5 / 3 := by
  set e : ℝ := Real.exp 1
  have he_gt : (27 / 10 : ℝ) < e := exp_one_gt_27_div_10
  have he_lt : e < 3 := exp_one_lt_three
  have he_pow : ∀ k : ℕ, Real.exp (k : ℝ) = e ^ k := fun k => by
    have hk : (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
    conv_lhs => rw [hk, Real.exp_nat_mul]
  have hp1 : (2 : ℝ) ≤ e := by linarith
  have hp2 : e ≤ e ^ 2 := by nlinarith
  have hp3 : e ^ 2 ≤ e ^ 3 := by nlinarith
  have hp4 : e ^ 3 ≤ e ^ 4 := by nlinarith
  have hp5 : e ^ 4 ≤ e ^ 5 := by nlinarith
  have hi : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume a b := by
    intro a b ha hab
    refine (inv_log_continuousOn_Ioi.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact Set.mem_Ioi.mpr (by linarith [ht.1])
  have hsplit : ∫ t in (2 : ℝ)..(e ^ 5), 1 / Real.log t =
      (∫ t in (2 : ℝ)..e, 1 / Real.log t) +
      (∫ t in e..(e ^ 2), 1 / Real.log t) +
      (∫ t in (e ^ 2)..(e ^ 3), 1 / Real.log t) +
      (∫ t in (e ^ 3)..(e ^ 4), 1 / Real.log t) +
      (∫ t in (e ^ 4)..(e ^ 5), 1 / Real.log t) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hi 2 e (le_refl 2) hp1) (hi e (e ^ 2) hp1 hp2)
    have h13 := intervalIntegral.integral_add_adjacent_intervals
      (hi 2 (e ^ 2) (le_refl 2) (hp1.trans hp2)) (hi (e ^ 2) (e ^ 3) (hp1.trans hp2) hp3)
    have h14 := intervalIntegral.integral_add_adjacent_intervals
      (hi 2 (e ^ 3) (le_refl 2) (hp1.trans (hp2.trans hp3)))
      (hi (e ^ 3) (e ^ 4) (hp1.trans (hp2.trans hp3)) hp4)
    have h15 := intervalIntegral.integral_add_adjacent_intervals
      (hi 2 (e ^ 4) (le_refl 2) (hp1.trans (hp2.trans (hp3.trans hp4))))
      (hi (e ^ 4) (e ^ 5) (hp1.trans (hp2.trans (hp3.trans hp4))) hp5)
    linarith
  have hb1 : ∫ t in (2 : ℝ)..e, 1 / Real.log t ≤ (e - 2) / (1 / 2) :=
    integral_inv_log_le_const (le_refl 2) hp1 (by norm_num) half_lt_log_two.le
  have hb2 : ∫ t in e..(e ^ 2), 1 / Real.log t ≤ (e ^ 2 - e) / 1 :=
    integral_inv_log_le_const hp1 hp2 (by norm_num) (by simp [e])
  have hb3 : ∫ t in (e ^ 2)..(e ^ 3), 1 / Real.log t ≤ (e ^ 3 - e ^ 2) / 2 :=
    integral_inv_log_le_const (hp1.trans hp2) hp3 (by norm_num)
      (by rw [← he_pow 2, Real.log_exp]; norm_num)
  have hb4 : ∫ t in (e ^ 3)..(e ^ 4), 1 / Real.log t ≤ (e ^ 4 - e ^ 3) / 3 :=
    integral_inv_log_le_const (hp1.trans (hp2.trans hp3)) hp4 (by norm_num)
      (by rw [← he_pow 3, Real.log_exp]; norm_num)
  have hb5 : ∫ t in (e ^ 4)..(e ^ 5), 1 / Real.log t ≤ (e ^ 5 - e ^ 4) / 4 :=
    integral_inv_log_le_const (hp1.trans (hp2.trans (hp3.trans hp4))) hp5 (by norm_num)
      (by rw [← he_pow 4, Real.log_exp]; norm_num)
  have hsum_le : ∫ t in (2 : ℝ)..(e ^ 5), 1 / Real.log t ≤
      (e - 2) / (1 / 2) + (e ^ 2 - e) / 1 + (e ^ 3 - e ^ 2) / 2 +
      (e ^ 4 - e ^ 3) / 3 + (e ^ 5 - e ^ 4) / 4 := by
    linarith
  have hpoly : 0 < (4 - e) + e ^ 2 * (e ^ 3 - e ^ 2 - 2 * e - 6) / 12 := by
    have h4e : 0 < 4 - e := by linarith
    have hfac : e ^ 3 - e ^ 2 - 2 * e - 6 =
        (e - 27 / 10) * (e ^ 2 + (17 / 10) * e + 259 / 100) + 993 / 1000 := by ring
    have hpos1 : 0 < (e - 27 / 10) * (e ^ 2 + (17 / 10) * e + 259 / 100) := by
      refine mul_pos (by linarith) (by positivity)
    have hpos2 : 0 < e ^ 3 - e ^ 2 - 2 * e - 6 := by linarith
    have hpos3 : 0 < e ^ 2 * (e ^ 3 - e ^ 2 - 2 * e - 6) / 12 := by positivity
    linarith
  have hid : e ^ 5 / 3 -
      ((e - 2) / (1 / 2) + (e ^ 2 - e) / 1 + (e ^ 3 - e ^ 2) / 2 +
        (e ^ 4 - e ^ 3) / 3 + (e ^ 5 - e ^ 4) / 4) =
      (4 - e) + e ^ 2 * (e ^ 3 - e ^ 2 - 2 * e - 6) / 12 := by ring
  have h5 : Real.exp 5 = e ^ 5 := by simpa using he_pow 5
  rw [h5]
  linarith

/-- For all `x ≥ Real.exp 5`, `∫ t in 2..x, 1 / Real.log t < x / (Real.log x - 2)`. -/
theorem offsetLogIntegral_lt_div_log_sub_two {x : ℝ} (hx : Real.exp 5 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / Real.log t < x / (Real.log x - 2) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [Real.log_exp]
    norm_num
    simpa [one_div] using integral_inv_log_exp_five_lt
  let G : ℝ → ℝ := fun t => t / (Real.log t - 2) - ∫ s in (2 : ℝ)..t, 1 / Real.log s
  have hexp5_gt2 : (2 : ℝ) < Real.exp 5 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_27_div_10]
    have h5 : Real.exp 1 ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hG_hasDeriv : ∀ t ∈ Set.Icc (Real.exp 5) x,
      HasDerivAt G ((Real.log t - 4) / (Real.log t * (Real.log t - 2) ^ 2)) t := by
    intro t ht
    have hlog_ge5 : 5 ≤ Real.log t := by
      calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
        _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 5) ht.1
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 5) ht.1
    have ht_gt2 : 2 < t := lt_of_lt_of_le hexp5_gt2 ht.1
    have hlog_pos : 0 < Real.log t := by linarith
    have hlog2_ne : Real.log t - 2 ≠ 0 := by linarith
    have hden : HasDerivAt (fun s : ℝ => Real.log s - 2) (t⁻¹ - 0) t :=
      (Real.hasDerivAt_log ht_pos.ne').sub (hasDerivAt_const t (2 : ℝ))
    have hfrac : HasDerivAt (fun s : ℝ => s / (Real.log s - 2))
        (((1 : ℝ) * (Real.log t - 2) - t * (t⁻¹ - 0)) / (Real.log t - 2) ^ 2) t :=
      (hasDerivAt_id t).div hden hlog2_ne
    have hint_sub : Set.uIcc 2 t ⊆ Set.Ioi 1 := by
      rw [Set.uIcc_of_le ht_gt2.le]
      intro s hs
      exact Set.mem_Ioi.mpr (by linarith [hs.1])
    have hint : IntervalIntegrable (fun s : ℝ => 1 / Real.log s) MeasureTheory.volume 2 t :=
      (inv_log_continuousOn_Ioi.mono hint_sub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun s : ℝ => 1 / Real.log s)
        (nhds t) MeasureTheory.volume :=
      inv_log_continuousOn_Ioi.stronglyMeasurableAtFilter isOpen_Ioi t (Set.mem_Ioi.mpr (by linarith))
    have hcont : ContinuousAt (fun s : ℝ => 1 / Real.log s) t :=
      inv_log_continuousOn_Ioi.continuousAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith)))
    have hintDeriv : HasDerivAt (fun u : ℝ => ∫ s in (2 : ℝ)..u, 1 / Real.log s)
        (1 / Real.log t) t :=
      intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
    convert hfrac.sub hintDeriv using 1
    field_simp [ht_pos.ne', hlog_pos.ne', hlog2_ne]
    ring
  have hG_cont : ContinuousOn G (Set.Icc (Real.exp 5) x) := fun t ht =>
    (hG_hasDeriv t ht).continuousAt.continuousWithinAt
  have hG_diff : DifferentiableOn ℝ G (interior (Set.Icc (Real.exp 5) x)) := fun t ht =>
    (hG_hasDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hG_nonneg : ∀ t ∈ interior (Set.Icc (Real.exp 5) x), 0 ≤ deriv G t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (Real.exp 5) x := interior_subset ht
    rw [(hG_hasDeriv t ht_icc).deriv]
    have hlog_ge5 : 5 ≤ Real.log t := by
      calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
        _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 5) ht_icc.1
    have hnum : 0 ≤ Real.log t - 4 := by linarith
    have hden : 0 ≤ Real.log t * (Real.log t - 2) ^ 2 := by positivity
    exact div_nonneg hnum hden
  have hmono : MonotoneOn G (Set.Icc (Real.exp 5) x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hG_cont hG_diff hG_nonneg
  have hle : G (Real.exp 5) ≤ G x := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  have hG0 : 0 < G (Real.exp 5) := by
    dsimp only [G]
    rw [Real.log_exp]
    have := integral_inv_log_exp_five_lt
    linarith
  have hGx : 0 < G x := lt_of_lt_of_le hG0 hle
  dsimp only [G] at hGx
  linarith

/-! ## 2. Shifted-Prime Density Product Splitting -/

/-- Exact factor identity `(1 - 1/(p - 1))⁻¹ = ((p - 1)^2 / (p * (p - 2))) * (1 - 1/p)⁻¹`
for `p > 2`. -/
theorem inv_one_sub_inv_pred_eq {p : ℝ} (hp : 2 < p) :
    (1 - 1 / (p - 1))⁻¹ = ((p - 1) ^ 2 / (p * (p - 2))) * (1 - 1 / p)⁻¹ := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  have h1 : 1 - 1 / (p - 1) = (p - 2) / (p - 1) := by field_simp; ring
  have h2 : 1 - 1 / p = (p - 1) / p := by field_simp
  rw [h1, h2, inv_div, inv_div]
  field_simp

/-- The shifted-prime quadratic tail constant
`c_p(u) = (-Real.log (1 - 1 / u) - 1 / u) / (1 / u) ^ 2`. -/
noncomputable def c_p (u : ℝ) : ℝ :=
  (-Real.log (1 - 1 / u) - 1 / u) / (1 / u) ^ 2

theorem c_p_pos {u : ℝ} (hu : 1 < u) : 0 < c_p u := by
  have hx_pos : 0 < 1 / u := one_div_pos.mpr (by linarith)
  have hx_lt : 1 / u < 1 := by
    rw [one_div_lt (by linarith) zero_lt_one]
    linarith
  have h1mx_pos : 0 < 1 - 1 / u := by linarith
  have hlog : Real.log (1 - 1 / u) < (1 - 1 / u) - 1 :=
    Real.log_lt_sub_one_of_pos h1mx_pos (by linarith)
  have hnum : 0 < -Real.log (1 - 1 / u) - 1 / u := by linarith
  exact div_pos hnum (sq_pos_of_pos hx_pos)

theorem c_p_le {u : ℝ} (hu : 1 < u) : c_p u ≤ u / (2 * (u - 1)) := by
  have hx_pos : 0 < 1 / u := one_div_pos.mpr (by linarith)
  have hx_lt : 1 / u < 1 := by
    rw [one_div_lt (by linarith) zero_lt_one]
    linarith
  have hle := neg_log_one_sub_le hx_pos.le hx_lt
  have hsub : -Real.log (1 - 1 / u) - 1 / u ≤ (1 / u) ^ 2 / (2 * (1 - 1 / u)) := by linarith
  have hdiv : (-Real.log (1 - 1 / u) - 1 / u) / (1 / u) ^ 2 ≤
      ((1 / u) ^ 2 / (2 * (1 - 1 / u))) / (1 / u) ^ 2 :=
    div_le_div_of_nonneg_right hsub (sq_nonneg _)
  have hsimp : ((1 / u) ^ 2 / (2 * (1 - 1 / u))) / (1 / u) ^ 2 = u / (2 * (u - 1)) := by
    have hu0 : u ≠ 0 := by linarith
    have hu1 : u - 1 ≠ 0 := by linarith
    field_simp
  exact hdiv.trans_eq hsimp

/-- Real-threshold version of `prod_inv_one_sub_le_twin_mul_exp`:
for any `S : Finset ℕ` with `∀ p ∈ S, u ≤ (p : ℝ)` (`2 < u`), the product of
`(1 - 1 / (p - 1))⁻¹` over `S` is bounded by the twin-prime product times
`Real.exp (∑ p ∈ S, 1/p + c_p u * ∑ p ∈ S, 1/p^2)`. -/
theorem prod_inv_one_sub_le_twin_mul_exp_real {u : ℝ} (hu : 2 < u) (S : Finset ℕ)
    (hS : ∀ p ∈ S, u ≤ (p : ℝ)) :
    ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      (∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) *
        Real.exp (∑ p ∈ S, (1 / (p : ℝ)) + c_p u * ∑ p ∈ S, (1 / (p : ℝ) ^ 2)) := by
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) *
        (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    exact inv_one_sub_inv_pred_eq (lt_of_lt_of_le hu (hS p hp))
  rw [hsplit]
  have htwin_nonneg : 0 ≤ ∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) < p := lt_of_lt_of_le hu (hS p hp)
    positivity
  refine mul_le_mul_of_nonneg_left ?_ htwin_nonneg
  have hsum_eq : ∑ p ∈ S, (1 / (p : ℝ)) + c_p u * ∑ p ∈ S, (1 / (p : ℝ) ^ 2) =
      ∑ p ∈ S, (1 / (p : ℝ) + c_p u * (1 / (p : ℝ) ^ 2)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum_eq, Real.exp_sum]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro p hp
    have hp2 : (2 : ℝ) < p := lt_of_lt_of_le hu (hS p hp)
    have h1mp : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) < 1 := by
        rw [one_div_lt (by linarith) zero_lt_one]
        linarith
      linarith
    exact (inv_pos.mpr h1mp).le
  · intro p hp
    have hpu : u ≤ (p : ℝ) := hS p hp
    have hp2 : (2 : ℝ) < p := lt_of_lt_of_le hu hpu
    have h1p_pos : 0 < 1 / (p : ℝ) := one_div_pos.mpr (by linarith)
    have h1u_lt : 1 / u < 1 := by
      rw [one_div_lt (by linarith) zero_lt_one]
      linarith
    have h1p_le_1u : 1 / (p : ℝ) ≤ 1 / u :=
      one_div_le_one_div_of_le (by linarith) hpu
    have hmono := neg_log_one_sub_ratio_mono h1p_pos h1p_le_1u h1u_lt
    change (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) / (1 / (p : ℝ)) ^ 2 ≤ c_p u at hmono
    have h1p2_pos : 0 < (1 / (p : ℝ)) ^ 2 := sq_pos_of_pos h1p_pos
    have hlog_le : -Real.log (1 - 1 / (p : ℝ)) ≤ 1 / (p : ℝ) + c_p u * (1 / (p : ℝ)) ^ 2 := by
      have hmul := (div_le_iff₀ h1p2_pos).mp hmono
      linarith
    have h1mp_pos : 0 < 1 - 1 / (p : ℝ) := by linarith [h1p_le_1u, h1u_lt]
    have hinv_eq : (1 - 1 / (p : ℝ))⁻¹ = Real.exp (-Real.log (1 - 1 / (p : ℝ))) := by
      rw [Real.exp_neg, Real.exp_log h1mp_pos]
    rw [hinv_eq]
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    simpa [one_div, inv_pow] using hexp_le

/-- Shifted-prime product splitting for any `S : Finset ℕ` with `∀ p ∈ S, p_* ≤ p` (`3 ≤ p_*`). -/
theorem prod_inv_one_sub_le_twin_mul_exp {p_star : ℕ} (hp_star : 3 ≤ p_star) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p_star ≤ p) :
    ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      (∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) *
        Real.exp (∑ p ∈ S, (1 / (p : ℝ)) + c_p (p_star : ℝ) * ∑ p ∈ S, (1 / (p : ℝ) ^ 2)) :=
  prod_inv_one_sub_le_twin_mul_exp_real (by exact_mod_cast (by omega : 2 < p_star)) S
    fun p hp => by exact_mod_cast hS p hp

/-- Dropping primes dividing `N` only decreases the product of `(1 - 1/(p-1))⁻¹` over `p ≥ 3`. -/
theorem prod_inv_one_sub_omission_le (S : Finset ℕ) (hS : ∀ p ∈ S, 3 ≤ p) (N : ℕ) :
    ∏ p ∈ S.filter (fun p => ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
  refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ S) ?_ ?_
  · intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hS p (Finset.filter_subset _ S hp)
    have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
    have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by
      have : 1 / ((p : ℝ) - 1) < 1 := by
        rw [one_div_lt hp1_pos zero_lt_one]
        linarith
      linarith
    exact (inv_pos.mpr hpos).le
  · intro p hp _
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hS p hp
    have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
    have hlt1 : 1 - 1 / ((p : ℝ) - 1) ≤ 1 := by
      have : 0 ≤ 1 / ((p : ℝ) - 1) := one_div_nonneg.mpr hp1_pos.le
      linarith
    have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by
      have : 1 / ((p : ℝ) - 1) < 1 := by
        rw [one_div_lt hp1_pos zero_lt_one]
        linarith
      linarith
    exact (one_le_inv₀ hpos).mpr hlt1

/-! ## 3. Causal Running-Minimum Two-Variable Mertens Condition -/

/-- Two-sided Mertens sum bounds for `∑_{p < x} 1/p` valid for all `x ≥ 2`. -/
def MertensSumBounds (M0 : ℝ) (E_lo E_hi : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x →
    Real.log (Real.log x) + M0 - E_lo x ≤
        (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / p) ∧
      (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / p) ≤
        Real.log (Real.log x) + M0 + E_hi x

/-- Pre-prime Mertens excursion `∑_{r < q} 1/r - log(log q) - M0`. -/
noncomputable def mertensBefore (M0 : ℝ) (q : ℕ) : ℝ :=
  (∑ r ∈ (Finset.range q).filter Nat.Prime, (1 : ℝ) / r) - Real.log (Real.log q) - M0

/-- Post-prime Mertens excursion `∑_{r ≤ p} 1/r - log(log p) - M0`. -/
noncomputable def mertensAfter (M0 : ℝ) (p : ℕ) : ℝ :=
  (∑ r ∈ (Finset.range (p + 1)).filter Nat.Prime, (1 : ℝ) / r) - Real.log (Real.log p) - M0

private lemma mertens_Ico_sum_eq_sub (w z_1 : ℝ) (hwz : w ≤ z_1) :
    (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter Nat.Prime, (1 : ℝ) / p) =
      (∑ p ∈ (Finset.range (Nat.ceil z_1)).filter Nat.Prime, (1 : ℝ) / p) -
        (∑ p ∈ (Finset.range (Nat.ceil w)).filter Nat.Prime, (1 : ℝ) / p) := by
  have hceil : Nat.ceil w ≤ Nat.ceil z_1 := Nat.ceil_mono hwz
  simp only [Finset.sum_filter]
  exact Finset.sum_Ico_eq_sub (fun p => if p.Prime then (1 : ℝ) / p else 0) hceil

/-- Difference of `MertensSumBounds` over `[w, z_1)`. -/
theorem mertens_sum_Ico_le {M0 : ℝ} {E_lo E_hi : ℝ → ℝ}
    (hM : MertensSumBounds M0 E_lo E_hi) {w z_1 : ℝ} (hw : 2 ≤ w) (hwz : w < z_1) :
    ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log z_1 / Real.log w) + E_hi z_1 + E_lo w := by
  have hz : 2 ≤ z_1 := le_trans hw hwz.le
  have hlo := (hM w hw).1
  have hhi := (hM z_1 hz).2
  rw [mertens_Ico_sum_eq_sub w z_1 hwz.le]
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogz_pos : 0 < Real.log z_1 := Real.log_pos (by linarith)
  rw [Real.log_div hlogz_pos.ne' hlogw_pos.ne']
  linarith

/-- Causal running-minimum two-variable Mertens sieve condition (`NOTES_K3_DERIVATION.md` §3,
`primes_and_mertens.py:eps_sup_two_var`). -/
theorem two_var_mertens_cond_of_excursion
    {p_star X_0 : ℕ} (hp_star : 3 ≤ p_star)
    (hP_ne : ((Finset.Icc p_star X_0).filter Nat.Prime).Nonempty)
    {M0 : ℝ} {E_lo E_hi : ℝ → ℝ}
    (hM : MertensSumBounds M0 E_lo E_hi)
    (hE_lo_anti : AntitoneOn E_lo (Set.Ici (p_star : ℝ)))
    {D_max twin_tail s2_tail : ℝ}
    (h_excur : ∀ q ∈ (Finset.Icc p_star X_0).filter Nat.Prime,
      ∀ p ∈ (Finset.Icc p_star X_0).filter Nat.Prime, q ≤ p →
        mertensAfter M0 p - mertensBefore M0 q ≤ D_max)
    (h_tail : ∀ x : ℝ, (X_0 : ℝ) ≤ x →
      E_hi x - min (((Finset.Icc p_star X_0).filter Nat.Prime).inf' hP_ne (mertensBefore M0))
        (-E_lo (p_star : ℝ)) ≤ D_max)
    (h_twin : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p_star ≤ p) →
      ∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ twin_tail)
    (h_s2 : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p_star ≤ p) →
      ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ s2_tail)
    {w z_1 : ℝ} (hw : (p_star : ℝ) ≤ w) (hwz : w < z_1) (N : ℕ) :
    ∏ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter (fun p => p.Prime ∧ ¬ p ∣ N),
      (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      (twin_tail * Real.exp (D_max + c_p (p_star : ℝ) * s2_tail)) * (Real.log z_1 / Real.log w) := by
  let S : Finset ℕ := (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter Nat.Prime
  have hS_ge : ∀ p ∈ S, p_star ≤ p := by
    intro p hp
    have hp_ico := (Finset.mem_filter.mp hp).1
    have hceil_w : p_star ≤ Nat.ceil w := by
      exact_mod_cast hw.trans (Nat.le_ceil w)
    exact hceil_w.trans (Finset.mem_Ico.mp hp_ico).1
  have hS_ge3 : ∀ p ∈ S, 3 ≤ p := fun p hp => hp_star.trans (hS_ge p hp)
  have h_omit :
      ∏ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter (fun p => p.Prime ∧ ¬ p ∣ N),
        (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    have hfilt : (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter (fun p => p.Prime ∧ ¬ p ∣ N) =
        S.filter (fun p => ¬ p ∣ N) := by
      ext p
      simp only [S, Finset.mem_filter]
      tauto
    rw [hfilt]
    exact prod_inv_one_sub_omission_le S hS_ge3 N
  have h_split := prod_inv_one_sub_le_twin_mul_exp hp_star S hS_ge
  have h_sum1 : ∑ p ∈ S, (1 : ℝ) / p ≤ Real.log (Real.log z_1 / Real.log w) + D_max := by
    rcases le_or_gt z_1 (X_0 : ℝ) with hzX | hXz
    · by_cases hS_ne : S.Nonempty
      · let q := S.min' hS_ne
        let p := S.max' hS_ne
        have hqS : q ∈ S := Finset.min'_mem S hS_ne
        have hpS : p ∈ S := Finset.max'_mem S hS_ne
        have hqp : q ≤ p := Finset.min'_le S p hpS
        have hq_prime : q.Prime := (Finset.mem_filter.mp hqS).2
        have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
        have hp_lt_z : (p : ℝ) < z_1 :=
          Nat.lt_ceil.mp (Finset.mem_Ico.mp (Finset.mem_filter.mp hpS).1).2
        have hp_le_X : p ≤ X_0 := by
          have : (p : ℝ) < (X_0 : ℝ) := lt_of_lt_of_le hp_lt_z hzX
          exact_mod_cast this.le
        have hq_in_excur : q ∈ (Finset.Icc p_star X_0).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hS_ge q hqS, hqp.trans hp_le_X⟩, hq_prime⟩
        have hp_in_excur : p ∈ (Finset.Icc p_star X_0).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hS_ge p hpS, hp_le_X⟩, hp_prime⟩
        have hex := h_excur q hq_in_excur p hp_in_excur hqp
        have hS_eq : S = (Finset.Ico q (p + 1)).filter Nat.Prime := by
          ext r
          simp only [S, Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨_, _⟩, hr_prime⟩
            have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨‹_›, ‹_›⟩, hr_prime⟩
            exact ⟨⟨Finset.min'_le S r hrS, Nat.lt_succ_of_le (Finset.le_max' S r hrS)⟩, hr_prime⟩
          · rintro ⟨⟨hqr, hrp⟩, hr_prime⟩
            have hq_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hqS).1
            have hp_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hpS).1
            exact ⟨⟨hq_ico.1.trans hqr, lt_of_le_of_lt (Nat.lt_succ_iff.mp hrp) hp_ico.2⟩, hr_prime⟩
        have hsum_eq : ∑ r ∈ S, (1 : ℝ) / r =
            (∑ r ∈ (Finset.range (p + 1)).filter Nat.Prime, (1 : ℝ) / r) -
              (∑ r ∈ (Finset.range q).filter Nat.Prime, (1 : ℝ) / r) := by
          rw [hS_eq]
          simp only [Finset.sum_filter]
          exact Finset.sum_Ico_eq_sub (fun r => if r.Prime then (1 : ℝ) / r else 0) (Nat.le_succ_of_le hqp)
        have hw_le_q : w ≤ (q : ℝ) :=
          Nat.ceil_le.mp (Finset.mem_Ico.mp (Finset.mem_filter.mp hqS).1).1
        have hq_gt2 : (2 : ℝ) < q := by
          have : (3 : ℝ) ≤ q := by exact_mod_cast hS_ge3 q hqS
          linarith
        have hp_gt2 : (2 : ℝ) < p := by
          have : (3 : ℝ) ≤ p := by exact_mod_cast hS_ge3 p hpS
          linarith
        have hw_gt2 : (2 : ℝ) < w := by
          have : (3 : ℝ) ≤ w := le_trans (by exact_mod_cast hp_star) hw
          linarith
        have hz_gt2 : (2 : ℝ) < z_1 := lt_trans hw_gt2 hwz
        have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
        have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
        have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
        have hlogz_pos : 0 < Real.log z_1 := Real.log_pos (by linarith)
        have hlog_w_q : Real.log (Real.log w) ≤ Real.log (Real.log q) :=
          Real.log_le_log hlogw_pos (Real.log_le_log (by linarith) hw_le_q)
        have hlog_p_z : Real.log (Real.log p) ≤ Real.log (Real.log z_1) :=
          Real.log_le_log hlogp_pos (Real.log_le_log (by linarith) hp_lt_z.le)
        rw [hsum_eq, Real.log_div hlogz_pos.ne' hlogw_pos.ne']
        dsimp only [mertensAfter, mertensBefore] at hex
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.sum_empty]
        obtain ⟨r0, hr0⟩ := hP_ne
        have hr0_prime : r0.Prime := (Finset.mem_filter.mp hr0).2
        have hr0_pos : (0 : ℝ) < r0 := by exact_mod_cast hr0_prime.pos
        have hex0 := h_excur r0 hr0 r0 hr0 le_rfl
        have hD_nonneg : 0 ≤ D_max := by
          dsimp only [mertensAfter, mertensBefore] at hex0
          have hsub : (∑ r ∈ (Finset.range (r0 + 1)).filter Nat.Prime, (1 : ℝ) / r) -
              (∑ r ∈ (Finset.range r0).filter Nat.Prime, (1 : ℝ) / r) = (1 : ℝ) / r0 := by
            have hmem : r0 ∉ (Finset.range r0).filter Nat.Prime := by simp
            rw [Finset.range_add_one, Finset.filter_insert]
            simp only [hr0_prime, ↓reduceIte]
            rw [Finset.sum_insert hmem]
            ring
          have hr0_inv : (0 : ℝ) ≤ (1 : ℝ) / r0 := one_div_nonneg.mpr hr0_pos.le
          linarith
        have hw_gt1 : 1 < w := by
          have : (3 : ℝ) ≤ w := le_trans (by exact_mod_cast hp_star) hw
          linarith
        have hlogw_pos : 0 < Real.log w := Real.log_pos hw_gt1
        have hlogw_lt : Real.log w < Real.log z_1 := Real.log_lt_log (by linarith) hwz
        have hlog_ratio_pos : 0 < Real.log (Real.log z_1 / Real.log w) := by
          apply Real.log_pos
          rw [one_lt_div hlogw_pos]
          exact hlogw_lt
        linarith
    · have hw2 : 2 ≤ w := le_trans (by exact_mod_cast (by omega : 2 ≤ p_star)) hw
      have hIco := mertens_sum_Ico_le hM hw2 hwz
      have hElo : E_lo w ≤ E_lo (p_star : ℝ) :=
        hE_lo_anti (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr hw) hw
      have htail := h_tail z_1 hXz.le
      have hmin : min (((Finset.Icc p_star X_0).filter Nat.Prime).inf' hP_ne (mertensBefore M0))
          (-E_lo (p_star : ℝ)) ≤ -E_lo (p_star : ℝ) := min_le_right _ _
      dsimp only [S]
      linarith
  have hS_prime_ge : ∀ p ∈ S, p.Prime ∧ p_star ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, hS_ge p hp⟩
  have htwin_le : ∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ twin_tail :=
    h_twin S hS_prime_ge
  have hs2_le : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ s2_tail :=
    h_s2 S hS_prime_ge
  have hc_pos : 0 < c_p (p_star : ℝ) := c_p_pos (by exact_mod_cast (by omega : 1 < p_star))
  have hexp_arg : ∑ p ∈ S, (1 / (p : ℝ)) + c_p (p_star : ℝ) * ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤
      Real.log (Real.log z_1 / Real.log w) + (D_max + c_p (p_star : ℝ) * s2_tail) := by
    have hmul : c_p (p_star : ℝ) * ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ c_p (p_star : ℝ) * s2_tail :=
      mul_le_mul_of_nonneg_left hs2_le hc_pos.le
    linarith
  have hw_gt1 : 1 < w := by
    have : (3 : ℝ) ≤ w := le_trans (by exact_mod_cast hp_star) hw
    linarith
  have hlogw_pos : 0 < Real.log w := Real.log_pos hw_gt1
  have hlogz_pos : 0 < Real.log z_1 := lt_trans hlogw_pos (Real.log_lt_log (by linarith) hwz)
  have hratio_pos : 0 < Real.log z_1 / Real.log w := div_pos hlogz_pos hlogw_pos
  have hexp_le : Real.exp (∑ p ∈ S, (1 / (p : ℝ)) + c_p (p_star : ℝ) * ∑ p ∈ S, (1 / (p : ℝ) ^ 2)) ≤
      Real.exp (D_max + c_p (p_star : ℝ) * s2_tail) * (Real.log z_1 / Real.log w) := by
    calc Real.exp (∑ p ∈ S, (1 / (p : ℝ)) + c_p (p_star : ℝ) * ∑ p ∈ S, (1 / (p : ℝ) ^ 2))
        ≤ Real.exp (Real.log (Real.log z_1 / Real.log w) + (D_max + c_p (p_star : ℝ) * s2_tail)) :=
          Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (D_max + c_p (p_star : ℝ) * s2_tail) *
            Real.exp (Real.log (Real.log z_1 / Real.log w)) := by
          rw [add_comm, Real.exp_add]
      _ = Real.exp (D_max + c_p (p_star : ℝ) * s2_tail) * (Real.log z_1 / Real.log w) := by
          rw [Real.exp_log hratio_pos]
  have htwin_nonneg : 0 ≤ ∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (by omega : 2 < p_star).trans_le (hS_ge p hp)
    positivity
  calc ∏ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter (fun p => p.Prime ∧ ¬ p ∣ N),
        (1 - 1 / ((p : ℝ) - 1))⁻¹
      ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := h_omit
    _ ≤ (∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) *
          Real.exp (∑ p ∈ S, (1 / (p : ℝ)) + c_p (p_star : ℝ) * ∑ p ∈ S, (1 / (p : ℝ) ^ 2)) :=
        h_split
    _ ≤ twin_tail * (Real.exp (D_max + c_p (p_star : ℝ) * s2_tail) * (Real.log z_1 / Real.log w)) :=
        mul_le_mul htwin_le hexp_le (Real.exp_pos _).le (le_trans htwin_nonneg htwin_le)
    _ = (twin_tail * Real.exp (D_max + c_p (p_star : ℝ) * s2_tail)) * (Real.log z_1 / Real.log w) := by
        ring

/-! ## 4. Large-`u` Two-Variable Soundness (`eps_large_u_two_var`) -/

private lemma sum_Ico_recip_sub_tele (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
      1 / ((a : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
  have htele : ∑ n ∈ Finset.Ico a b, (1 / ((n : ℝ) - 1) - 1 / (((n + 1 : ℕ) : ℝ) - 1)) =
      1 / ((a : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      push_cast
      ring
  rw [← htele]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  ring_nf

private lemma sum_Ico_recip_sub_le (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) := by
  have hterm : ∑ n ∈ Finset.Ico a b, (1 : ℝ) / (n : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Ico a b, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_ge : a ≤ n := (Finset.mem_Ico.mp hn).1
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast ha.trans hn_ge
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      field_simp
      ring
    rw [hdiff]
    have hpos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    exact one_div_le_one_div_of_le hpos (by nlinarith)
  have htele := sum_Ico_recip_sub_tele a b hab
  have hb_nonneg : 0 ≤ 1 / ((b : ℝ) - 1) := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast ha.trans hab
    exact one_div_nonneg.mpr (by linarith)
  linarith

private lemma sum_Ico_recip_sub_two_tele (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) =
      1 / ((a : ℝ) - 2) - 1 / ((b : ℝ) - 2) := by
  have htele : ∑ n ∈ Finset.Ico a b, (1 / ((n : ℝ) - 2) - 1 / (((n + 1 : ℕ) : ℝ) - 2)) =
      1 / ((a : ℝ) - 2) - 1 / ((b : ℝ) - 2) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      push_cast
      ring
  rw [← htele]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  ring_nf

private lemma sum_Ico_recip_sub_two_le (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 2)) ≤ 1 / ((a : ℝ) - 2) := by
  have hterm : ∑ n ∈ Finset.Ico a b, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 2)) ≤
      ∑ n ∈ Finset.Ico a b, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_ge : a ≤ n := (Finset.mem_Ico.mp hn).1
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast ha.trans hn_ge
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hdiff : 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) =
        1 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      field_simp
      ring
    rw [hdiff]
    have hpos : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) := mul_pos (by linarith) (by linarith)
    exact one_div_le_one_div_of_le hpos (by nlinarith)
  have htele := sum_Ico_recip_sub_two_tele a b hab
  have hb_nonneg : 0 ≤ 1 / ((b : ℝ) - 2) := by
    have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast ha.trans hab
    exact one_div_nonneg.mpr (by linarith)
  linarith

/-- Uniform large-`u` bound on the twin-prime tail and `s2_tail` contribution:
for `u ≥ Real.exp 10.1` and any finite `S` of primes `p ≥ u`,
`twin_tail(S) * exp(c_p(u) * s2_tail(S)) ≤ exp(2.0002 / u)`. -/
theorem twin_tail_mul_exp_s2_tail_le {u : ℝ} (hu : Real.exp 10.1 ≤ u) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ u ≤ (p : ℝ)) :
    (∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) *
        Real.exp (c_p u * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      Real.exp (2.0002 / u) := by
  have hu_ge_1024 : (1024 : ℝ) ≤ u := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_27_div_10]
    have h10 : (1024 : ℝ) ≤ Real.exp 10 := by
      calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have h101 : Real.exp 10 ≤ Real.exp 10.1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hu3 : 3 ≤ u := by linarith
  let a : ℕ := Nat.ceil u
  let b : ℕ := max a (S.sup id + 1)
  have hua : u ≤ (a : ℝ) := Nat.le_ceil u
  have ha3 : 3 ≤ a := by exact_mod_cast hu3.trans hua
  have hab : a ≤ b := le_max_left _ _
  have hS_sub : S ⊆ Finset.Ico a b := by
    intro p hp
    refine Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr (hS p hp).2, ?_⟩
    have hsup : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact lt_of_le_of_lt hsup (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right a _))
  have hs2_le : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (u - 1) := by
    have hsub_sum : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.Ico a b, (1 : ℝ) / (n : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity
    have hIco_le := sum_Ico_recip_sub_le a b (by omega) hab
    have h1 : 1 / ((a : ℝ) - 1) ≤ 1 / (u - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have htwin_le : ∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) ≤
      Real.exp (1 / (u - 2)) := by
    have hprod_exp : ∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) ≤
        ∏ p ∈ S, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro p hp
        have hp3 : (3 : ℝ) ≤ p := le_trans hu3 (hS p hp).2
        have hp2 : 0 < (p : ℝ) - 2 := by linarith
        positivity
      · intro p hp
        have hp3 : (3 : ℝ) ≤ p := le_trans hu3 (hS p hp).2
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
        have heq : ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) =
            1 / ((p : ℝ) * ((p : ℝ) - 2)) + 1 := by
          field_simp
          ring
        rw [heq]
        exact Real.add_one_le_exp _
    rw [← Real.exp_sum] at hprod_exp
    refine hprod_exp.trans (Real.exp_le_exp.mpr ?_)
    have hsub_sum : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) ≤
        ∑ n ∈ Finset.Ico a b, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun n hn _ => by
        have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast ha3.trans (Finset.mem_Ico.mp hn).1
        have hn2 : 0 < (n : ℝ) - 2 := by linarith
        positivity
    have hIco_le := sum_Ico_recip_sub_two_le a b ha3 hab
    have h1 : 1 / ((a : ℝ) - 2) ≤ 1 / (u - 2) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hcp_nonneg : 0 ≤ c_p u := (c_p_pos (by linarith)).le
  have hcp_le : c_p u ≤ u / (2 * (u - 1)) := c_p_le (by linarith)
  have hcp_s2 : c_p u * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ u / (2 * (u - 1) ^ 2) := by
    have hu1_pos : 0 < u - 1 := by linarith
    have h1 : c_p u * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (u / (2 * (u - 1))) * (1 / (u - 1)) :=
      mul_le_mul hcp_le hs2_le (Finset.sum_nonneg fun _ _ => by positivity)
        (div_nonneg (by linarith) (by linarith))
    have h2 : u / (2 * (u - 1)) * (1 / (u - 1)) = u / (2 * (u - 1) ^ 2) := by
      field_simp [hu1_pos.ne']
    linarith
  have hexp_bound : 1 / (u - 2) + u / (2 * (u - 1) ^ 2) ≤ 2.0002 / u := by
    have hu0 : 0 < u := by linarith
    have hu1 : 0 < u - 1 := by linarith
    have hu2 : 0 < u - 2 := by linarith
    rw [div_add_div _ _ hu2.ne' (by positivity), div_le_div_iff₀ (by positivity) hu0]
    nlinarith
  calc (∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) *
          Real.exp (c_p u * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2)
      ≤ Real.exp (1 / (u - 2)) * Real.exp (u / (2 * (u - 1) ^ 2)) :=
        mul_le_mul htwin_le (Real.exp_le_exp.mpr hcp_s2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (1 / (u - 2) + u / (2 * (u - 1) ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2.0002 / u) := Real.exp_le_exp.mpr hexp_bound

/-- Soundness of `eps_large_u_two_var` (`primes_and_mertens.py`):
when `Real.exp 10.1 ≤ u ≤ w < z_1`, we have both the interval Mertens sum bound
`∑_{w ≤ p < z_1} 1/p ≤ log (log z_1 / log w) + E_hi z_1 + E_lo w` and the shifted-prime
product bound with prefactor `Real.exp (2.0002 / u + E_hi z_1 + E_lo w)` for all `N`. -/
theorem eps_large_u_two_var_sound
    {M0 : ℝ} {E_lo E_hi : ℝ → ℝ} (hM : MertensSumBounds M0 E_lo E_hi)
    {u w z_1 : ℝ} (hu : Real.exp 10.1 ≤ u) (huw : u ≤ w) (hwz : w < z_1) (N : ℕ) :
    (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter Nat.Prime, (1 : ℝ) / p ≤
        Real.log (Real.log z_1 / Real.log w) + E_hi z_1 + E_lo w) ∧
      (∏ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter (fun p => p.Prime ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        Real.exp (2.0002 / u + E_hi z_1 + E_lo w) * (Real.log z_1 / Real.log w)) := by
  have hu_ge_1024 : (1024 : ℝ) ≤ u := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_27_div_10]
    have h10 : (1024 : ℝ) ≤ Real.exp 10 := by
      calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have h101 : Real.exp 10 ≤ Real.exp 10.1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hw2 : 2 ≤ w := by linarith
  have hsum := mertens_sum_Ico_le hM hw2 hwz
  refine ⟨hsum, ?_⟩
  let S : Finset ℕ := (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter Nat.Prime
  have hS_ge_u : ∀ p ∈ S, p.Prime ∧ u ≤ (p : ℝ) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hw_le_p : w ≤ (p : ℝ) := Nat.ceil_le.mp (Finset.mem_Ico.mp hp'.1).1
    exact ⟨hp'.2, huw.trans hw_le_p⟩
  have hS_ge3 : ∀ p ∈ S, 3 ≤ p := by
    intro p hp
    have hp_ge : (1024 : ℝ) ≤ p := le_trans hu_ge_1024 (hS_ge_u p hp).2
    exact_mod_cast (by linarith : (3 : ℝ) ≤ p)
  have h_omit :
      ∏ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter (fun p => p.Prime ∧ ¬ p ∣ N),
        (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    have hfilt : (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter (fun p => p.Prime ∧ ¬ p ∣ N) =
        S.filter (fun p => ¬ p ∣ N) := by
      ext p
      simp only [S, Finset.mem_filter]
      tauto
    rw [hfilt]
    exact prod_inv_one_sub_omission_le S hS_ge3 N
  have h_split := prod_inv_one_sub_le_twin_mul_exp_real (by linarith : 2 < u) S
    fun p hp => (hS_ge_u p hp).2
  have htail := twin_tail_mul_exp_s2_tail_le hu S hS_ge_u
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogz_pos : 0 < Real.log z_1 := lt_trans hlogw_pos (Real.log_lt_log (by linarith) hwz)
  have hratio_pos : 0 < Real.log z_1 / Real.log w := div_pos hlogz_pos hlogw_pos
  have hexp_sum : Real.exp (∑ p ∈ S, (1 : ℝ) / p) ≤
      Real.exp (E_hi z_1 + E_lo w) * (Real.log z_1 / Real.log w) := by
    calc Real.exp (∑ p ∈ S, (1 : ℝ) / p)
        ≤ Real.exp (Real.log (Real.log z_1 / Real.log w) + (E_hi z_1 + E_lo w)) := by
          refine Real.exp_le_exp.mpr ?_
          dsimp only [S] at *
          linarith
      _ = Real.exp (E_hi z_1 + E_lo w) * Real.exp (Real.log (Real.log z_1 / Real.log w)) := by
          rw [add_comm, Real.exp_add]
      _ = Real.exp (E_hi z_1 + E_lo w) * (Real.log z_1 / Real.log w) := by
          rw [Real.exp_log hratio_pos]
  calc ∏ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z_1)).filter (fun p => p.Prime ∧ ¬ p ∣ N),
        (1 - 1 / ((p : ℝ) - 1))⁻¹
      ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := h_omit
    _ ≤ (∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) *
          Real.exp (∑ p ∈ S, (1 / (p : ℝ)) + c_p u * ∑ p ∈ S, (1 / (p : ℝ) ^ 2)) := h_split
    _ = ((∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) *
            Real.exp (c_p u * ∑ p ∈ S, (1 / (p : ℝ) ^ 2))) *
          Real.exp (∑ p ∈ S, (1 : ℝ) / p) := by
        rw [Real.exp_add]
        ring
    _ ≤ Real.exp (2.0002 / u) * (Real.exp (E_hi z_1 + E_lo w) * (Real.log z_1 / Real.log w)) :=
        mul_le_mul htail hexp_sum (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (2.0002 / u + E_hi z_1 + E_lo w) * (Real.log z_1 / Real.log w) := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# All-Levels Two-Variable Mertens Product Condition

Defines `AllLevelsMertensCondFrom` and `AllLevelsMertensCond`, proves monotonicity and
filtering inheritance (`filter_lt`, `filter_nat_lt`), and bridges from
`MertensTwoVar.two_var_mertens_cond_of_excursion` and `MertensTwoVar.eps_large_u_two_var_sound`.
-/

namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter

noncomputable section

/-! ### 1. All-Levels Two-Variable Mertens Product Condition -/

/-- All-levels two-variable Mertens product condition from lower threshold `u`:
for all `1 < w` with `u ≤ w ≤ z₁`, `V(w) ≤ K * (log z₁ / log w) * V(z₁)`. -/
def AllLevelsMertensCondFrom (g : ℕ → ℝ) (P : Finset ℕ) (u K : ℝ) : Prop :=
  ∀ ⦃w z₁ : ℝ⦄, 1 < w → u ≤ w → w ≤ z₁ →
    sieveV g (P.filter (fun p : ℕ => (p : ℝ) < w)) ≤
      K * (Real.log z₁ / Real.log w) * sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z₁))

/-- Unconditional all-levels two-variable Mertens product condition (`u = 1`). -/
def AllLevelsMertensCond (g : ℕ → ℝ) (P : Finset ℕ) (K : ℝ) : Prop :=
  ∀ ⦃w z₁ : ℝ⦄, 1 < w → w ≤ z₁ →
    sieveV g (P.filter (fun p : ℕ => (p : ℝ) < w)) ≤
      K * (Real.log z₁ / Real.log w) * sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z₁))

theorem AllLevelsMertensCond.to_from {g : ℕ → ℝ} {P : Finset ℕ} {K : ℝ}
    (h : AllLevelsMertensCond g P K) (u : ℝ) : AllLevelsMertensCondFrom g P u K :=
  fun _ _ hw _ hwz => h hw hwz

theorem allLevelsMertensCond_iff_from_one (g : ℕ → ℝ) (P : Finset ℕ) (K : ℝ) :
    AllLevelsMertensCond g P K ↔ AllLevelsMertensCondFrom g P 1 K :=
  ⟨fun h => h.to_from 1, fun h _ _ hw hwz => h hw hw.le hwz⟩

theorem AllLevelsMertensCondFrom.mono_u {g : ℕ → ℝ} {P : Finset ℕ} {u₁ u₂ K : ℝ}
    (hu : u₁ ≤ u₂) (h : AllLevelsMertensCondFrom g P u₁ K) :
    AllLevelsMertensCondFrom g P u₂ K :=
  fun _ _ hw huw hwz => h hw (hu.trans huw) hwz

theorem sieveV_nonneg {g : ℕ → ℝ} {P : Finset ℕ} (hg : ∀ p ∈ P, g p ≤ 1) :
    0 ≤ sieveV g P := by
  refine Finset.prod_nonneg fun p hp => ?_
  linarith [hg p hp]

theorem sieveV_pos {g : ℕ → ℝ} {P : Finset ℕ} (hg : ∀ p ∈ P, g p < 1) :
    0 < sieveV g P := by
  refine Finset.prod_pos fun p hp => ?_
  linarith [hg p hp]

theorem AllLevelsMertensCondFrom.mono_K {g : ℕ → ℝ} {P : Finset ℕ} {u K₁ K₂ : ℝ}
    (hg : ∀ p ∈ P, g p ≤ 1) (hK : K₁ ≤ K₂) (h : AllLevelsMertensCondFrom g P u K₁) :
    AllLevelsMertensCondFrom g P u K₂ := by
  intro w z₁ hw huw hwz
  have h1 := h hw huw hwz
  have hlogw : 0 < Real.log w := Real.log_pos hw
  have hlogz : 0 < Real.log z₁ := Real.log_pos (lt_of_lt_of_le hw hwz)
  have hV : 0 ≤ sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z₁)) :=
    sieveV_nonneg fun p hp => hg p (Finset.filter_subset _ P hp)
  have hmul : 0 ≤ (Real.log z₁ / Real.log w) * sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z₁)) :=
    mul_nonneg (div_nonneg hlogz.le hlogw.le) hV
  have hKmul : K₁ * ((Real.log z₁ / Real.log w) * sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z₁))) ≤
      K₂ * ((Real.log z₁ / Real.log w) * sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z₁))) :=
    mul_le_mul_of_nonneg_right hK hmul
  linarith

/-- Filtering `P` below any real cutoff `z'` preserves `AllLevelsMertensCondFrom`. -/
theorem AllLevelsMertensCondFrom.filter_lt {g : ℕ → ℝ} {P : Finset ℕ} {u K : ℝ}
    (hK : 1 ≤ K) (hg : ∀ p ∈ P, g p ≤ 1) (h : AllLevelsMertensCondFrom g P u K) (z' : ℝ) :
    AllLevelsMertensCondFrom g (P.filter (fun p : ℕ => (p : ℝ) < z')) u K := by
  intro w z₁ hw huw hwz
  set P' : Finset ℕ := P.filter (fun p : ℕ => (p : ℝ) < z')
  have hfilt_le : ∀ x : ℝ, x ≤ z' →
      P'.filter (fun p : ℕ => (p : ℝ) < x) = P.filter (fun p : ℕ => (p : ℝ) < x) := by
    intro x hx
    ext p
    simp only [P', Finset.mem_filter]
    exact ⟨fun ⟨⟨hp, _⟩, hpx⟩ => ⟨hp, hpx⟩, fun ⟨hp, hpx⟩ => ⟨⟨hp, lt_of_lt_of_le hpx hx⟩, hpx⟩⟩
  have hfilt_ge : ∀ x : ℝ, z' ≤ x → P'.filter (fun p : ℕ => (p : ℝ) < x) = P' := by
    intro x hx
    ext p
    simp only [P', Finset.mem_filter]
    exact ⟨fun ⟨hmem, _⟩ => hmem, fun ⟨hp, hpz'⟩ => ⟨⟨hp, hpz'⟩, lt_of_lt_of_le hpz' hx⟩⟩
  rcases le_or_gt z₁ z' with hz₁ | hz₁
  · rw [hfilt_le w (hwz.trans hz₁), hfilt_le z₁ hz₁]
    exact h hw huw hwz
  · rcases lt_or_ge w z' with hw' | hw'
    · rw [hfilt_le w hw'.le, hfilt_ge z₁ hz₁.le]
      have hP'eq : P' = P.filter (fun p : ℕ => (p : ℝ) < z') := rfl
      have hsub := h hw huw hw'.le
      have hlogw : 0 < Real.log w := Real.log_pos hw
      have hlogz' : Real.log z' ≤ Real.log z₁ :=
        Real.log_le_log (lt_trans (by linarith) hw') hz₁.le
      have hV' : 0 ≤ sieveV g P' := sieveV_nonneg fun p hp => hg p (Finset.filter_subset _ P hp)
      have hK0 : 0 ≤ K := by linarith
      have hdiv : Real.log z' / Real.log w ≤ Real.log z₁ / Real.log w :=
        div_le_div_of_nonneg_right hlogz' hlogw.le
      calc sieveV g (P.filter (fun p : ℕ => (p : ℝ) < w))
          ≤ K * (Real.log z' / Real.log w) * sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z')) := hsub
        _ ≤ K * (Real.log z₁ / Real.log w) * sieveV g P' := by
            rw [← hP'eq]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hK0) hV'
    · rw [hfilt_ge w hw', hfilt_ge z₁ (hw'.trans hwz)]
      have hlogw : 0 < Real.log w := Real.log_pos hw
      have hlog_le : Real.log w ≤ Real.log z₁ := Real.log_le_log (by linarith) hwz
      have hone_le_ratio : 1 ≤ Real.log z₁ / Real.log w := (one_le_div hlogw).mpr hlog_le
      have hone_le_mul : 1 ≤ K * (Real.log z₁ / Real.log w) := by nlinarith
      have hV' : 0 ≤ sieveV g P' := sieveV_nonneg fun p hp => hg p (Finset.filter_subset _ P hp)
      exact le_mul_of_one_le_left hV' hone_le_mul

theorem AllLevelsMertensCondFrom.filter_nat_lt {g : ℕ → ℝ} {P : Finset ℕ} {u K : ℝ}
    (hK : 1 ≤ K) (hg : ∀ p ∈ P, g p ≤ 1) (h : AllLevelsMertensCondFrom g P u K) (p₁ : ℕ) :
    AllLevelsMertensCondFrom g (P.filter (· < p₁)) u K := by
  have hfilt : P.filter (· < p₁) = P.filter (fun p : ℕ => (p : ℝ) < (p₁ : ℝ)) := by
    ext p; simp [Nat.cast_lt]
  rw [hfilt]
  exact h.filter_lt hK hg (p₁ : ℝ)

theorem sieveV_filter_lt_eq_prod_mul {g : ℕ → ℝ} {P : Finset ℕ}
    (hg : ∀ p ∈ P, g p < 1) {w z₁ : ℝ} (hwz : w ≤ z₁) :
    sieveV g (P.filter (fun p : ℕ => (p : ℝ) < w)) =
      (∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - g p)⁻¹) *
        sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z₁)) := by
  let A : Finset ℕ := P.filter (fun p : ℕ => (p : ℝ) < w)
  let B : Finset ℕ := P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have h1 : (p : ℝ) < w := (Finset.mem_filter.mp hpA).2
    have h2 : w ≤ (p : ℝ) := (Finset.mem_filter.mp hpB).2.1
    linarith
  have hunion : P.filter (fun p : ℕ => (p : ℝ) < z₁) = A ∪ B := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hpz⟩
      rcases lt_or_ge (p : ℝ) w with hpw | hpw
      · exact Or.inl ⟨hp, hpw⟩
      · exact Or.inr ⟨hp, hpw, hpz⟩
    · rintro (⟨hp, hpw⟩ | ⟨hp, _, hpz⟩)
      · exact ⟨hp, lt_of_lt_of_le hpw hwz⟩
      · exact ⟨hp, hpz⟩
  have hprod_mul : (∏ p ∈ B, (1 - g p)⁻¹) * (∏ p ∈ B, (1 - g p)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hne : 1 - g p ≠ 0 := by linarith [hg p (Finset.filter_subset _ P hp)]
    exact inv_mul_cancel₀ hne
  change sieveV g A = (∏ p ∈ B, (1 - g p)⁻¹) * sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z₁))
  rw [hunion, sieveV, sieveV, Finset.prod_union hdisj]
  calc ∏ p ∈ A, (1 - g p)
      = 1 * ∏ p ∈ A, (1 - g p) := (one_mul _).symm
    _ = ((∏ p ∈ B, (1 - g p)⁻¹) * (∏ p ∈ B, (1 - g p))) * (∏ p ∈ A, (1 - g p)) := by rw [hprod_mul]
    _ = (∏ p ∈ B, (1 - g p)⁻¹) * ((∏ p ∈ A, (1 - g p)) * (∏ p ∈ B, (1 - g p))) := by ring

/-- Lifting a two-variable inverse-product bound on `P.filter (w ≤ p < z₁)` (for `max u₀ u ≤ w < z₁`)
to `AllLevelsMertensCondFrom g P u K`, automatically handling `w < u₀` when `∀ p ∈ P, u₀ ≤ p`. -/
theorem allLevelsMertensCondFrom_of_prod_bound {g : ℕ → ℝ} {P : Finset ℕ} {u₀ u K : ℝ}
    (hu₀ : 1 < u₀) (hK : 1 ≤ K) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hP_ge : ∀ p ∈ P, u₀ ≤ (p : ℝ))
    (hprod : ∀ ⦃w z₁ : ℝ⦄, max u₀ u ≤ w → w < z₁ →
      ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - g p)⁻¹ ≤
        K * (Real.log z₁ / Real.log w)) :
    AllLevelsMertensCondFrom g P u K := by
  intro w z₁ hw huw hwz
  rw [sieveV_filter_lt_eq_prod_mul (fun p hp => (hg p hp).2) hwz]
  have hVz_nonneg : 0 ≤ sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z₁)) :=
    sieveV_nonneg fun p hp => (hg p (Finset.filter_subset _ P hp)).2.le
  refine mul_le_mul_of_nonneg_right ?_ hVz_nonneg
  rcases eq_or_lt_of_le hwz with rfl | hlt
  · have hemp : P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; intro _ h1 h2; linarith
    have hlogw : Real.log w ≠ 0 := (Real.log_pos hw).ne'
    rw [hemp, Finset.prod_empty, div_self hlogw, mul_one]
    exact hK
  · rcases le_or_gt u₀ w with hu₀w | hwu₀
    · exact hprod (max_le hu₀w huw) hlt
    · rcases le_or_gt z₁ u₀ with hz₁u₀ | hu₀z₁
      · have hemp : P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁) = ∅ := by
          ext p
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hp _ hpz
          have := hP_ge p hp
          linarith
        have hlogw : 0 < Real.log w := Real.log_pos hw
        have hlogz : Real.log w ≤ Real.log z₁ := Real.log_le_log (by linarith) hwz
        have hratio : 1 ≤ Real.log z₁ / Real.log w := (one_le_div hlogw).mpr hlogz
        rw [hemp, Finset.prod_empty]
        nlinarith
      · have hfilt_eq : P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁) =
            P.filter (fun p : ℕ => u₀ ≤ (p : ℝ) ∧ (p : ℝ) < z₁) := by
          ext p
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hp, _, hpz⟩ => ⟨hp, hP_ge p hp, hpz⟩,
            fun ⟨hp, hpu, hpz⟩ => ⟨hp, hwu₀.le.trans hpu, hpz⟩⟩
        rw [hfilt_eq]
        have hmax : max u₀ u ≤ u₀ := max_le le_rfl (huw.trans hwu₀.le)
        have hbd := hprod hmax hu₀z₁
        have hlogw : 0 < Real.log w := Real.log_pos hw
        have hlogz : 0 < Real.log z₁ := Real.log_pos (lt_trans hu₀ hu₀z₁)
        have hlog_wu : Real.log w ≤ Real.log u₀ := Real.log_le_log (by linarith) hwu₀.le
        have hdiv : Real.log z₁ / Real.log u₀ ≤ Real.log z₁ / Real.log w :=
          div_le_div_of_nonneg_left hlogz.le hlogw hlog_wu
        have hK0 : 0 ≤ K := by linarith
        exact hbd.trans (mul_le_mul_of_nonneg_left hdiv hK0)

/-- Bridge from `MertensTwoVar.two_var_mertens_cond_of_excursion` to `AllLevelsMertensCond`
for `g p = 1 / (p - 1)` on any `P` of primes `≥ p_star` not dividing `N`. -/
theorem allLevelsMertensCond_of_excursion
    {p_star X_0 : ℕ} (hp_star : 3 ≤ p_star)
    (hP_ne : ((Finset.Icc p_star X_0).filter Nat.Prime).Nonempty)
    {M0 : ℝ} {E_lo E_hi : ℝ → ℝ}
    (hM : MertensSumBounds M0 E_lo E_hi)
    (hE_lo_anti : AntitoneOn E_lo (Set.Ici (p_star : ℝ)))
    {D_max twin_tail s2_tail : ℝ}
    (h_excur : ∀ q ∈ (Finset.Icc p_star X_0).filter Nat.Prime,
      ∀ p ∈ (Finset.Icc p_star X_0).filter Nat.Prime, q ≤ p →
        mertensAfter M0 p - mertensBefore M0 q ≤ D_max)
    (h_tail : ∀ x : ℝ, (X_0 : ℝ) ≤ x →
      E_hi x - min (((Finset.Icc p_star X_0).filter Nat.Prime).inf' hP_ne (mertensBefore M0))
        (-E_lo (p_star : ℝ)) ≤ D_max)
    (h_twin : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p_star ≤ p) →
      ∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ twin_tail)
    (h_s2 : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p_star ≤ p) →
      ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ s2_tail)
    {N : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p_star ≤ p ∧ ¬ p ∣ N)
    (hK : 1 ≤ twin_tail * Real.exp (D_max + c_p (p_star : ℝ) * s2_tail)) :
    AllLevelsMertensCond (fun p : ℕ => 1 / ((p : ℝ) - 1)) P
      (twin_tail * Real.exp (D_max + c_p (p_star : ℝ) * s2_tail)) := by
  rw [allLevelsMertensCond_iff_from_one]
  refine allLevelsMertensCondFrom_of_prod_bound (u₀ := (p_star : ℝ))
    (by exact_mod_cast (by omega : 1 < p_star)) hK ?_ ?_ ?_
  · intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p_star).trans (hP p hp).2.1
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have h1 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one hp1.le
    have h2 : 1 / ((p : ℝ) - 1) < 1 := by rw [one_div_lt hp1 zero_lt_one]; linarith
    exact ⟨h1, h2⟩
  · intro p hp; exact_mod_cast (hP p hp).2.1
  · intro w z₁ hw hwz
    have hw_pstar : (p_star : ℝ) ≤ w := le_trans (le_max_left _ _) hw
    have hsub : P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁) ⊆
        (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter (fun p => p.Prime ∧ ¬ p ∣ N) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpw, hpz⟩
      have hpp := hP p hpP
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hpw, Nat.lt_ceil.mpr hpz⟩,
        hpp.1, hpp.2.2⟩
    have hprod_le :
        ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        ∏ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter (fun p => p.Prime ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_
      · intro p hp
        have hpw : w ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.1
        have hp3 : (3 : ℝ) ≤ p := le_trans (by exact_mod_cast hp_star) (hw_pstar.trans hpw)
        have hp1 : 0 < (p : ℝ) - 1 := by linarith
        have hlt1 : 1 / ((p : ℝ) - 1) < 1 := by rw [one_div_lt hp1 zero_lt_one]; linarith
        exact (inv_pos.mpr (by linarith)).le
      · intro p hp _
        have hp_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        have hpw : w ≤ (p : ℝ) := Nat.ceil_le.mp hp_ico.1
        have hp3 : (3 : ℝ) ≤ p := le_trans (by exact_mod_cast hp_star) (hw_pstar.trans hpw)
        have hp1 : 0 < (p : ℝ) - 1 := by linarith
        have hlt1 : 1 / ((p : ℝ) - 1) < 1 := by rw [one_div_lt hp1 zero_lt_one]; linarith
        have hnn : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one hp1.le
        exact (one_le_inv₀ (by linarith)).mpr (by linarith)
    exact hprod_le.trans (two_var_mertens_cond_of_excursion hp_star hP_ne hM hE_lo_anti
      h_excur h_tail h_twin h_s2 hw_pstar hwz N)

/-- Bridge from `MertensTwoVar.eps_large_u_two_var_sound` to `AllLevelsMertensCondFrom`
for `u ≥ Real.exp 10.1` and `g p = 1 / (p - 1)`. -/
theorem allLevelsMertensCondFrom_of_large_u
    {M0 : ℝ} {E_lo E_hi : ℝ → ℝ} (hM : MertensSumBounds M0 E_lo E_hi)
    {u E_lo_bd E_hi_bd : ℝ} (hu : Real.exp 10.1 ≤ u)
    (hE_lo : ∀ x, u ≤ x → E_lo x ≤ E_lo_bd)
    (hE_hi : ∀ x, u ≤ x → E_hi x ≤ E_hi_bd)
    (hK : 1 ≤ Real.exp (2.0002 / u + E_hi_bd + E_lo_bd))
    {N : ℕ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ u ≤ (p : ℝ) ∧ ¬ p ∣ N) :
    AllLevelsMertensCondFrom (fun p : ℕ => 1 / ((p : ℝ) - 1)) P u
      (Real.exp (2.0002 / u + E_hi_bd + E_lo_bd)) := by
  have hu_ge_1024 : (1024 : ℝ) ≤ u := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h10 : (1024 : ℝ) ≤ Real.exp 10 := by
      calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have h101 : Real.exp 10 ≤ Real.exp 10.1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  refine allLevelsMertensCondFrom_of_prod_bound (u₀ := u) (by linarith) hK ?_ ?_ ?_
  · intro p hp
    have hp3 : (3 : ℝ) ≤ p := le_trans (by linarith) (hP p hp).2.1
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    exact ⟨div_nonneg zero_le_one hp1.le, by rw [one_div_lt hp1 zero_lt_one]; linarith⟩
  · intro p hp; exact (hP p hp).2.1
  · intro w z₁ hw hwz
    have huw : u ≤ w := (le_max_left _ _).trans hw
    have hsub : P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁) ⊆
        (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter (fun p => p.Prime ∧ ¬ p ∣ N) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpw, hpz⟩
      have hpp := hP p hpP
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hpw, Nat.lt_ceil.mpr hpz⟩,
        hpp.1, hpp.2.2⟩
    have hprod_le :
        ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        ∏ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter (fun p => p.Prime ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_
      · intro p hp
        have hpw : w ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.1
        have hp3 : (3 : ℝ) ≤ p := le_trans (by linarith) (huw.trans hpw)
        have hp1 : 0 < (p : ℝ) - 1 := by linarith
        have hlt1 : 1 / ((p : ℝ) - 1) < 1 := by rw [one_div_lt hp1 zero_lt_one]; linarith
        exact (inv_pos.mpr (by linarith)).le
      · intro p hp _
        have hpw : w ≤ (p : ℝ) := Nat.ceil_le.mp (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        have hp3 : (3 : ℝ) ≤ p := le_trans (by linarith) (huw.trans hpw)
        have hp1 : 0 < (p : ℝ) - 1 := by linarith
        have hlt1 : 1 / ((p : ℝ) - 1) < 1 := by rw [one_div_lt hp1 zero_lt_one]; linarith
        have hnn : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one hp1.le
        exact (one_le_inv₀ (by linarith)).mpr (by linarith)
    have hsound := (eps_large_u_two_var_sound hM hu huw hwz N).2
    have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
    have hlogz : 0 < Real.log z₁ := Real.log_pos (by linarith)
    have hratio : 0 ≤ Real.log z₁ / Real.log w := div_nonneg hlogz.le hlogw.le
    have hexp_le : Real.exp (2.0002 / u + E_hi z₁ + E_lo w) ≤
        Real.exp (2.0002 / u + E_hi_bd + E_lo_bd) :=
      Real.exp_le_exp.mpr (by linarith [hE_hi z₁ (huw.trans hwz.le), hE_lo w huw])
    exact hprod_le.trans (hsound.trans (mul_le_mul_of_nonneg_right hexp_le hratio))

end

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Prime Multiplicity `Ω(m)`

Defines `BuchstabSwitching.omegaMult`, the prime divisor count with multiplicity
(`m.primeFactorsList.length`), and proves multiplicativity and lower-bound
product inequalities for rough integers.
-/

namespace BuchstabSwitching

/-- Number of prime factors of `m` counted with multiplicity (`Ω(m)`). -/
def omegaMult (m : ℕ) : ℕ :=
  m.primeFactorsList.length

@[simp]
theorem omegaMult_zero : omegaMult 0 = 0 := by
  simp [omegaMult]

@[simp]
theorem omegaMult_one : omegaMult 1 = 0 := by
  simp [omegaMult]

theorem omegaMult_prime {p : ℕ} (hp : p.Prime) : omegaMult p = 1 := by
  simp [omegaMult, Nat.primeFactorsList_prime hp]

theorem omegaMult_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaMult (a * b) = omegaMult a + omegaMult b := by
  simp only [omegaMult]
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  simpa using hperm.length_eq

/-- If every prime factor of positive `m` is at least `y`, then `y ^ omegaMult m ≤ m`. -/
theorem pow_omegaMult_le_of_prime_ge {m y : ℕ} (hm : 0 < m)
    (hy : ∀ p : ℕ, p.Prime → p ∣ m → y ≤ p) :
    y ^ omegaMult m ≤ m := by
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm.ne'
  have hlen : m.primeFactorsList.length = omegaMult m := rfl
  have hle : ∀ p ∈ m.primeFactorsList, y ≤ p := fun p hp =>
    hy p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
  have hlist : ∀ L : List ℕ, (∀ p ∈ L, y ≤ p) →
      (List.replicate L.length y).prod ≤ L.prod := by
    intro L
    induction L with
    | nil =>
      intro _
      simp
    | cons a l ih =>
      intro hL
      simp only [List.length_cons, List.replicate_succ, List.prod_cons]
      have ha : y ≤ a := hL a List.mem_cons_self
      have hl : ∀ p ∈ l, y ≤ p := fun p hp => hL p (List.mem_cons_of_mem a hp)
      exact Nat.mul_le_mul ha (ih hl)
  have hpow := hlist m.primeFactorsList hle
  rw [List.prod_replicate, hlen, hprod] at hpow
  exact hpow

/-- If positive `m < y ^ k` and every prime factor of `m` is `≥ y`, then `omegaMult m < k`. -/
theorem omegaMult_lt_of_lt_pow {m y k : ℕ} (hm : 0 < m) (hy : 1 ≤ y) (hmy : m < y ^ k)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ m → y ≤ p) :
    omegaMult m < k := by
  have hpow := pow_omegaMult_le_of_prime_ge hm hdiv
  have hlt : y ^ omegaMult m < y ^ k := lt_of_le_of_lt hpow hmy
  rcases eq_or_lt_of_le hy with rfl | hy1
  · simp at hlt
  · exact (Nat.pow_lt_pow_iff_right hy1).mp hlt

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Shifted Coprime Primes & Sieve-Pinch Criterion for `Ω(m) ≤ 3`

Connects the combinatorial sieve conditions (`z`-roughness, at most one prime divisor
in `[z, y)`, no prime square `q^2` in `[z, y)` dividing `N - p`) to `Ω(N - p) ≤ 3`.
-/

namespace BuchstabSwitching

/-- Odd/coprime primes `p < N` strictly below `N` not dividing `N`. -/
def shiftedCoprimePrimes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)

/-- Candidate prime divisors in `[z, y)` coprime to `N`. -/
def midPrimes (N z y : ℕ) : Finset ℕ :=
  (Finset.Ico z y).filter (fun q => q.Prime ∧ ¬ q ∣ N)

/-- If `p < N` is prime with `¬ p ∣ N`, then every prime factor `r ∣ N - p` satisfies `¬ r ∣ N`. -/
theorem not_dvd_of_dvd_sub {N p r : ℕ} (hpN : p < N) (hp_prime : p.Prime)
    (hp_ndvd : ¬ p ∣ N) (hr_prime : r.Prime) (hr_sub : r ∣ N - p) :
    ¬ r ∣ N := by
  intro hrN
  have hr_le : p ≤ N := le_of_lt hpN
  have hrp : r ∣ p := by
    have h1 : N - (N - p) = p := Nat.sub_sub_self hr_le
    rw [← h1]
    exact Nat.dvd_sub hrN hr_sub
  have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp_prime).mp hrp
  subst heq
  exact hp_ndvd hrN

/--
Core combinatorial sieve-pinch lemma for `Ω(N - p) ≤ 3`:
Suppose `2 ≤ z ≤ y`, `N ≤ y^4`, `N ≤ z * y^3`, `p < N` is prime with `¬ p ∣ N`, and `N - p` has:
1. No prime divisor `r < z` coprime to `N` (hence no prime divisor `< z` at all);
2. Either no prime `q ∈ [z, y)` with `q ^ 2 ∣ N - p`;
3. And at most one prime `q ∈ [z, y)` dividing `N - p`.
Then `omegaMult (N - p) ≤ 3`.
-/
theorem omegaMult_le_three_of_sieve_pinch {N z y p : ℕ}
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hy4 : N ≤ y ^ 4) (hzy3 : N ≤ z * y ^ 3)
    (hpN : p < N) (hp_prime : p.Prime) (hp_ndvd : ¬ p ∣ N)
    (hrough : ∀ r : ℕ, r.Prime → r < z → ¬ r ∣ N - p)
    (hsq : ∀ q ∈ midPrimes N z y, ¬ q ^ 2 ∣ N - p)
    (hmid : ((midPrimes N z y).filter (fun q => q ∣ N - p)).card ≤ 1) :
    omegaMult (N - p) ≤ 3 := by
  set m := N - p
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hpN
  have hm_lt : m < N := Nat.sub_lt (lt_trans hp_prime.pos hpN) hp_prime.pos
  have hy1 : 1 ≤ y := le_trans (by omega) (le_trans hz2 hzy)
  set S := (midPrimes N z y).filter (fun q => q ∣ m)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmid with h0 | h1
  · -- Zero prime divisors of `m` in `[z, y)`: all prime factors of `m` are `≥ y`.
    have hall : ∀ r : ℕ, r.Prime → r ∣ m → y ≤ r := by
      intro r hr hrm
      by_contra hlt
      push_neg at hlt
      have hrz : z ≤ r := by
        by_contra hltz
        push_neg at hltz
        exact hrough r hr hltz hrm
      have hrN : ¬ r ∣ N := not_dvd_of_dvd_sub hpN hp_prime hp_ndvd hr hrm
      have hr_mem : r ∈ S := by
        simp only [S, midPrimes, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨⟨hrz, hlt⟩, hr, hrN⟩, hrm⟩
      rw [Finset.card_eq_zero] at h0
      simp [h0] at hr_mem
    have hm_lt_y4 : m < y ^ 4 := lt_of_lt_of_le hm_lt hy4
    have hlt4 := omegaMult_lt_of_lt_pow hm_pos hy1 hm_lt_y4 hall
    omega
  · -- Exactly one prime divisor `q ∈ [z, y)` of `m`, with `¬ q^2 ∣ m`.
    rcases Finset.card_eq_one.mp h1 with ⟨q, hSq⟩
    have hq_mem : q ∈ S := by
      rw [hSq]
      exact Finset.mem_singleton_self q
    have hq_mid : q ∈ midPrimes N z y := (Finset.mem_filter.mp hq_mem).1
    have hqm : q ∣ m := (Finset.mem_filter.mp hq_mem).2
    have hq_bounds : z ≤ q ∧ q < y := Finset.mem_Ico.mp (Finset.mem_filter.mp hq_mid).1
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq_mid).2.1
    have hq_sq : ¬ q ^ 2 ∣ m := hsq q hq_mid
    rcases hqm with ⟨m', hm_eq⟩
    have hm'_pos : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with rfl | hpos
      · simp at hm_eq
        omega
      · exact hpos
    have hq_ndvd_m' : ¬ q ∣ m' := by
      intro hqm'
      apply hq_sq
      rcases hqm' with ⟨k, rfl⟩
      exact ⟨k, by rw [hm_eq]; ring⟩
    have hm'_ge_y : ∀ r : ℕ, r.Prime → r ∣ m' → y ≤ r := by
      intro r hr hrm'
      have hrm : r ∣ m := hm_eq ▸ dvd_mul_of_dvd_right hrm' q
      by_contra hlt
      push_neg at hlt
      have hrz : z ≤ r := by
        by_contra hltz
        push_neg at hltz
        exact hrough r hr hltz hrm
      have hrN : ¬ r ∣ N := not_dvd_of_dvd_sub hpN hp_prime hp_ndvd hr hrm
      have hrS : r ∈ S := by
        simp only [S, midPrimes, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨⟨hrz, hlt⟩, hr, hrN⟩, hrm⟩
      rw [hSq, Finset.mem_singleton] at hrS
      subst hrS
      exact hq_ndvd_m' hrm'
    have hm_lt_zy3 : q * m' < q * y ^ 3 := by
      have h1 : q * m' < N := hm_eq ▸ hm_lt
      have h2 : z * y ^ 3 ≤ q * y ^ 3 := Nat.mul_le_mul_right (y ^ 3) hq_bounds.1
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 hzy3) h2
    have hm'_lt_y3 : m' < y ^ 3 := (Nat.mul_lt_mul_left hq_prime.pos).mp hm_lt_zy3
    have hlt3 := omegaMult_lt_of_lt_pow hm'_pos hy1 hm'_lt_y3 hm'_ge_y
    rw [hm_eq, omegaMult_mul hq_prime.ne_zero hm'_pos.ne', omegaMult_prime hq_prime]
    omega

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# One-Step Buchstab–Richert Weighted Sieve Switching

Proves the deterministic combinatorial weighted-sieve inequality for `Ω(N - p) ≤ 3`
over `ℚ` (using `Finset` indicator/sum identities) and derives the existence of a shifted
representation `p + m = N` with `Nat.Prime p` and `omegaMult m ≤ 3` whenever the net
switching balance is strictly positive.
-/

namespace BuchstabSwitching

/-- Shifted primes `p < N` coprime to `N` whose shift `N - p` has no prime divisor `< z`. -/
def sievedShifted (N z : ℕ) : Finset ℕ :=
  (shiftedCoprimePrimes N).filter (fun p => ∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N - p)

/-- Subset of `sievedShifted N z` with a prescribed divisor `q ∣ N - p`. -/
def divisibleSievedShifted (N z q : ℕ) : Finset ℕ :=
  (sievedShifted N z).filter (fun p => q ∣ N - p)

/-- Primes `p ∈ shiftedCoprimePrimes N` with `q ^ 2 ∣ N - p`. -/
def squareDivisibleShifted (N q : ℕ) : Finset ℕ :=
  (shiftedCoprimePrimes N).filter (fun p => q ^ 2 ∣ N - p)

/-- Target good prime shifts `p < N` such that `omegaMult (N - p) ≤ 3`. -/
def goodRepresentations (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p.Prime ∧ omegaMult (N - p) ≤ 3)

/-- Exact rational switching balance for the one-step Richert/Buchstab inequality. -/
def switchingBalance (N z y : ℕ) : ℚ :=
  ((sievedShifted N z).card : ℚ) -
    (1 / 2 : ℚ) * ∑ q ∈ midPrimes N z y,
      (((divisibleSievedShifted N z q).card : ℚ) + ((squareDivisibleShifted N q).card : ℚ))

/-- Pointwise weighted inequality: every bad `p ∈ sievedShifted N z \ goodRepresentations N`
is counted with multiplicity at least `2` inside the `[z, y)` divisor + square sum. -/
theorem card_sieved_sub_good_le (N z y : ℕ)
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hy4 : N ≤ y ^ 4) (hzy3 : N ≤ z * y ^ 3) :
    2 * ((sievedShifted N z).filter (fun p => ¬ omegaMult (N - p) ≤ 3)).card ≤
      ∑ q ∈ midPrimes N z y,
        ((divisibleSievedShifted N z q).card + (squareDivisibleShifted N q).card) := by
  set A := sievedShifted N z
  set Abad := A.filter (fun p => ¬ omegaMult (N - p) ≤ 3)
  set M := midPrimes N z y
  have hbad_weight : ∀ p ∈ Abad,
      2 ≤ (M.filter (fun q => q ∣ N - p)).card + (M.filter (fun q => q ^ 2 ∣ N - p)).card := by
    intro p hp
    have hpA : p ∈ A := (Finset.mem_filter.mp hp).1
    have hp_not_le : ¬ omegaMult (N - p) ≤ 3 := (Finset.mem_filter.mp hp).2
    have hpA' := Finset.mem_filter.mp hpA
    have hp_cop : p ∈ shiftedCoprimePrimes N := hpA'.1
    have hp_rough : ∀ r : ℕ, r.Prime → r < z → ¬ r ∣ N - p :=
      fun r hr hrz => hpA'.2 r (Finset.mem_range.mpr hrz) hr
    have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp_cop).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp_cop).2.1
    have hp_ndvd : ¬ p ∣ N := (Finset.mem_filter.mp hp_cop).2.2
    by_cases hsq : ∀ q ∈ M, ¬ q ^ 2 ∣ N - p
    · -- No `q^2 ∣ N - p` in `M`, so at least `2` distinct primes `q ∈ M` must divide `N - p`.
      have hge2 : 2 ≤ (M.filter (fun q => q ∣ N - p)).card := by
        by_contra hlt
        push_neg at hlt
        have hle1 : (M.filter (fun q => q ∣ N - p)).card ≤ 1 := Nat.lt_succ_iff.mp hlt
        exact hp_not_le (omegaMult_le_three_of_sieve_pinch hz2 hzy hy4 hzy3
          hpN hp_prime hp_ndvd hp_rough hsq hle1)
      omega
    · -- Some `q ∈ M` satisfies `q^2 ∣ N - p`, hence `q ∣ N - p` as well, contributing `≥ 1 + 1 = 2`.
      push_neg at hsq
      rcases hsq with ⟨q, hqM, hq2⟩
      have hq1 : q ∣ N - p := dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq2
      have hc1 : 1 ≤ (M.filter (fun r => r ∣ N - p)).card :=
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqM, hq1⟩⟩
      have hc2 : 1 ≤ (M.filter (fun r => r ^ 2 ∣ N - p)).card :=
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqM, hq2⟩⟩
      omega
  have hcomm1 : ∑ q ∈ M, (divisibleSievedShifted N z q).card =
      ∑ p ∈ A, (M.filter (fun q => q ∣ N - p)).card := by
    simp only [divisibleSievedShifted, Finset.card_filter]
    exact Finset.sum_comm
  have hcomm2 : ∑ p ∈ A, (M.filter (fun q => q ^ 2 ∣ N - p)).card ≤
      ∑ q ∈ M, (squareDivisibleShifted N q).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ => ?_
    simp only [squareDivisibleShifted, Finset.card_filter]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsub : Abad ⊆ A := Finset.filter_subset _ _
  calc 2 * Abad.card
    _ = ∑ _p ∈ Abad, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ Abad,
          ((M.filter (fun q => q ∣ N - p)).card + (M.filter (fun q => q ^ 2 ∣ N - p)).card) :=
        Finset.sum_le_sum hbad_weight
    _ ≤ ∑ p ∈ A,
          ((M.filter (fun q => q ∣ N - p)).card + (M.filter (fun q => q ^ 2 ∣ N - p)).card) :=
        Finset.sum_le_sum_of_subset hsub
    _ = (∑ p ∈ A, (M.filter (fun q => q ∣ N - p)).card) +
          (∑ p ∈ A, (M.filter (fun q => q ^ 2 ∣ N - p)).card) :=
        Finset.sum_add_distrib
    _ ≤ (∑ q ∈ M, (divisibleSievedShifted N z q).card) +
          (∑ q ∈ M, (squareDivisibleShifted N q).card) := by
        rw [← hcomm1]
        exact Nat.add_le_add_left hcomm2 _
    _ = ∑ q ∈ M, ((divisibleSievedShifted N z q).card + (squareDivisibleShifted N q).card) := by
        rw [Finset.sum_add_distrib]

/-- Deterministic one-step switching lower bound over `ℚ`. -/
theorem switchingBalance_le_card_good (N z y : ℕ)
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hy4 : N ≤ y ^ 4) (hzy3 : N ≤ z * y ^ 3) :
    switchingBalance N z y ≤ (goodRepresentations N).card := by
  set A := sievedShifted N z
  set Agood := A.filter (fun p => omegaMult (N - p) ≤ 3)
  set Abad := A.filter (fun p => ¬ omegaMult (N - p) ≤ 3)
  have hsplit : Agood.card + Abad.card = A.card := by
    simp only [Agood, Abad, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _p ∈ A, 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : omegaMult (N - p) ≤ 3 <;> simp [hp]
    · simp
  have hAgood_sub : Agood ⊆ goodRepresentations N := by
    intro p hp
    have hpA : p ∈ A := (Finset.mem_filter.mp hp).1
    have hp_le : omegaMult (N - p) ≤ 3 := (Finset.mem_filter.mp hp).2
    have hp_cop : p ∈ shiftedCoprimePrimes N := (Finset.mem_filter.mp hpA).1
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp_cop).1, (Finset.mem_filter.mp hp_cop).2.1, hp_le⟩
  have hAgood_le : Agood.card ≤ (goodRepresentations N).card :=
    Finset.card_le_card hAgood_sub
  have hbad := card_sieved_sub_good_le N z y hz2 hzy hy4 hzy3
  have hnat : 2 * A.card ≤ 2 * (goodRepresentations N).card +
      ∑ q ∈ midPrimes N z y,
        ((divisibleSievedShifted N z q).card + (squareDivisibleShifted N q).card) := by
    calc 2 * A.card
      _ = 2 * (Agood.card + Abad.card) := by rw [hsplit]
      _ = 2 * Agood.card + 2 * Abad.card := by ring
      _ ≤ 2 * (goodRepresentations N).card +
            ∑ q ∈ midPrimes N z y,
              ((divisibleSievedShifted N z q).card + (squareDivisibleShifted N q).card) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hAgood_le) hbad
  have hq : (2 : ℚ) * (A.card : ℚ) ≤ (2 : ℚ) * ((goodRepresentations N).card : ℚ) +
      ∑ q ∈ midPrimes N z y,
        (((divisibleSievedShifted N z q).card : ℚ) + ((squareDivisibleShifted N q).card : ℚ)) := by
    exact_mod_cast hnat
  unfold switchingBalance
  linarith

/-- Strictly positive switching balance yields a representation `p + m = N` with `p` prime
and `omegaMult m ≤ 3`. -/
theorem exists_prime_add_omegaMult_le_three_of_switching_pos (N z y : ℕ)
    (hz2 : 2 ≤ z) (hzy : z ≤ y) (hy4 : N ≤ y ^ 4) (hzy3 : N ≤ z * y ^ 3)
    (hpos : 0 < switchingBalance N z y) :
    ∃ p m : ℕ, p.Prime ∧ omegaMult m ≤ 3 ∧ p + m = N := by
  have hle := switchingBalance_le_card_good N z y hz2 hzy hy4 hzy3
  have hcard_q : (0 : ℚ) < ((goodRepresentations N).card : ℚ) := lt_of_lt_of_le hpos hle
  have hcard : 0 < (goodRepresentations N).card := by exact_mod_cast hcard_q
  rcases Finset.card_pos.mp hcard with ⟨p, hp⟩
  have hp' := Finset.mem_filter.mp hp
  refine ⟨p, N - p, hp'.2.1, hp'.2.2, ?_⟩
  have hpN : p < N := Finset.mem_range.mp hp'.1
  exact Nat.add_sub_cancel' (le_of_lt hpN)

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Abstract Weighted Sieve Setup, Buchstab Identity, and Shifted-Prime Instantiation

Defines the abstract real-valued weighted sieve (`sieveMass`, `sieveDivMass`, `sieveCount`,
`eulerProd`, `sieveRem`), proves the combinatorial Buchstab identity (`buchstab_identity`),
truncated inclusion-exclusion (`presieve_inclusion_exclusion`) and disjoint Euler-product
factorization (`eulerProd_union_disjoint`), and instantiates the setup on the shifted
coprime primes `N - p` for `p ∈ shiftedCoprimePrimes N`.
-/

namespace BuchstabSwitching

section AbstractSieve

/-- Total sieve mass of a finite set `I` with weight `a : ℕ → ℝ`. -/
def sieveMass (I : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, a n

/-- Divisibility mass `∑_{n ∈ I, d ∣ n} a n`. -/
def sieveDivMass (I : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ I.filter (fun n => d ∣ n), a n

/-- Sifted count `S(I, a, P) = ∑_{n ∈ I, ∀ p ∈ P, ¬ p ∣ n} a n`. -/
def sieveCount (I : Finset ℕ) (a : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ n ∈ I.filter (fun n => ∀ p ∈ P, ¬ p ∣ n), a n

/-- Truncated Euler product `∏_{p ∈ P} (1 - g p)`. -/
def eulerProd (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - g p)

/-- Sieve remainder term `R_d = ∑_{n ∈ I, d ∣ n} a n - g d * ∑_{n ∈ I} a n`. -/
def sieveRem (I : Finset ℕ) (a g : ℕ → ℝ) (d : ℕ) : ℝ :=
  sieveDivMass I a d - g d * sieveMass I a

@[simp]
theorem sieveCount_empty (I : Finset ℕ) (a : ℕ → ℝ) :
    sieveCount I a ∅ = sieveMass I a := by
  simp [sieveCount, sieveMass]

theorem sieveMass_const_one (I : Finset ℕ) :
    sieveMass I (fun _ => (1 : ℝ)) = (I.card : ℝ) := by
  simp [sieveMass]

theorem sieveDivMass_const_one (I : Finset ℕ) (d : ℕ) :
    sieveDivMass I (fun _ => (1 : ℝ)) d = ((I.filter (fun n => d ∣ n)).card : ℝ) := by
  simp [sieveDivMass]

theorem sieveCount_const_one (I P : Finset ℕ) :
    sieveCount I (fun _ => (1 : ℝ)) P = ((I.filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) := by
  simp [sieveCount]

theorem sieveDivMass_eq_main_add_rem (I : Finset ℕ) (a g : ℕ → ℝ) (d : ℕ) :
    sieveDivMass I a d = g d * sieveMass I a + sieveRem I a g d := by
  unfold sieveRem
  ring

/-- Abstract combinatorial Buchstab identity: for `Q ⊆ P` where every `p ∈ P \ Q` exceeds all
elements of `Q`, sifting by `P` equals sifting by `Q` minus the sum over `p ∈ P \ Q` of
elements divisible by `p` and sifted by `{q ∈ P | q < p}`. -/
theorem buchstab_identity (I : Finset ℕ) (a : ℕ → ℝ) (Q P : Finset ℕ)
    (hQP : Q ⊆ P) (hord : ∀ p ∈ P \ Q, ∀ q ∈ Q, q < p) :
    sieveCount I a P =
      sieveCount I a Q -
        ∑ p ∈ P \ Q, sieveCount (I.filter (fun n => p ∣ n)) a (P.filter (fun q => q < p)) := by
  let A : Finset ℕ := I.filter (fun n => ∀ q ∈ Q, ¬ q ∣ n)
  let B : Finset ℕ := I.filter (fun n => ∀ p ∈ P, ¬ p ∣ n)
  let C : ℕ → Finset ℕ := fun p =>
    (I.filter (fun n => p ∣ n)).filter (fun n => ∀ q ∈ P.filter (fun q => q < p), ¬ q ∣ n)
  have hBA : B ⊆ A := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun q hq => hn.2 q (hQP hq)⟩
  have hsdiff : A \ B = (P \ Q).biUnion C := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, A, B, C]
    constructor
    · rintro ⟨⟨hnI, hnQ⟩, hnB⟩
      have hex : ∃ p ∈ P, p ∣ n := by
        by_contra hnone
        push Not at hnone
        exact hnB ⟨hnI, hnone⟩
      rcases hex with ⟨p₀, hp₀P, hp₀n⟩
      have hp₀Q : p₀ ∉ Q := fun hq => hnQ p₀ hq hp₀n
      let D : Finset ℕ := (P \ Q).filter (fun p => p ∣ n)
      have hDne : D.Nonempty :=
        ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp₀P, hp₀Q⟩, hp₀n⟩⟩
      let p : ℕ := D.min' hDne
      have hpD : p ∈ D := D.min'_mem hDne
      have hpPQ_sdiff : p ∈ P \ Q := (Finset.mem_filter.mp hpD).1
      have hpPQ : p ∈ P ∧ p ∉ Q := Finset.mem_sdiff.mp hpPQ_sdiff
      have hpn : p ∣ n := (Finset.mem_filter.mp hpD).2
      refine ⟨p, hpPQ, ⟨hnI, hpn⟩, ?_⟩
      intro q ⟨hqP, hqp⟩
      by_cases hqQ : q ∈ Q
      · exact hnQ q hqQ
      · intro hqn
        have hqD : q ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqP, hqQ⟩, hqn⟩
        have hpleq : p ≤ q := D.min'_le q hqD
        omega
    · rintro ⟨p, hpPQ, ⟨hnI, hpn⟩, hlt⟩
      have hpPQ_sdiff : p ∈ P \ Q := Finset.mem_sdiff.mpr hpPQ
      refine ⟨⟨hnI, fun q hqQ => ?_⟩, fun ⟨_, hnP⟩ => hnP p hpPQ.1 hpn⟩
      exact hlt q ⟨hQP hqQ, hord p hpPQ_sdiff q hqQ⟩
  have hdisj : ((P \ Q : Finset ℕ) : Set ℕ).PairwiseDisjoint C := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_filter, C] at hn₁ hn₂
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hp₁P : p₁ ∈ P := (Finset.mem_sdiff.mp hp₁).1
      exact hn₂.2 p₁ ⟨hp₁P, h12⟩ hn₁.1.2
    · have hp₂P : p₂ ∈ P := (Finset.mem_sdiff.mp hp₂).1
      exact hn₁.2 p₂ ⟨hp₂P, h21⟩ hn₂.1.2
  have hsum_A : sieveCount I a Q = ∑ n ∈ B, a n + ∑ n ∈ A \ B, a n := by
    change ∑ n ∈ A, a n = ∑ n ∈ B, a n + ∑ n ∈ A \ B, a n
    rw [add_comm, Finset.sum_sdiff hBA]
  have hsum_sdiff : ∑ n ∈ A \ B, a n = ∑ p ∈ P \ Q, ∑ n ∈ C p, a n := by
    rw [hsdiff, Finset.sum_biUnion hdisj]
  have hsum_B : ∑ n ∈ B, a n = sieveCount I a P := rfl
  have hsum_C : ∀ p, ∑ n ∈ C p, a n =
      sieveCount (I.filter (fun n => p ∣ n)) a (P.filter (fun q => q < p)) := fun _ => rfl
  rw [hsum_sdiff] at hsum_A
  simp only [hsum_B, hsum_C] at hsum_A
  linarith

private lemma sum_powerset_neg_one_pow (T : Finset ℕ) :
    ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : ∑ x ∈ s.powerset.image (insert a), (-1 : ℝ) ^ x.card =
          - ∑ x ∈ s.powerset, (-1 : ℝ) ^ x.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ, mul_neg_one]
        · intro x hx y hy hxy
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
          have h1 := congrArg (fun t => Finset.erase t a) hxy
          simpa [Finset.erase_insert hax, Finset.erase_insert hay] using h1
      have hne : insert a s ≠ ∅ := (Finset.insert_nonempty a s).ne_empty
      simp [hcard, hne]
    · rw [Finset.disjoint_left]
      intro x hx hxim
      rw [Finset.mem_image] at hxim
      rcases hxim with ⟨y, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hx (Finset.mem_insert_self a y))

/-- Partial inclusion-exclusion over a pre-sieved block `Q` relative to `P'`. -/
theorem presieve_inclusion_exclusion (I : Finset ℕ) (a : ℕ → ℝ) (Q P' : Finset ℕ)
    (_hdisj : Disjoint Q P') :
    sieveCount I a (Q ∪ P') =
      ∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card *
        sieveCount (I.filter (fun n => ∀ p ∈ S, p ∣ n)) a P' := by
  let IP' : Finset ℕ := I.filter (fun n => ∀ r ∈ P', ¬ r ∣ n)
  have hL : sieveCount I a (Q ∪ P') =
      ∑ n ∈ IP', if ∀ p ∈ Q, ¬ p ∣ n then a n else 0 := by
    unfold sieveCount
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [IP', Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hnI, hQP'⟩
      exact ⟨⟨hnI, fun r hr => hQP' r (Or.inr hr)⟩, fun q hq => hQP' q (Or.inl hq)⟩
    · rintro ⟨⟨hnI, hP'⟩, hQ⟩
      refine ⟨hnI, fun p hp => ?_⟩
      rcases hp with hq | hr
      · exact hQ p hq
      · exact hP' p hr
  have hR_term : ∀ S ∈ Q.powerset,
      (-1 : ℝ) ^ S.card * sieveCount (I.filter (fun n => ∀ p ∈ S, p ∣ n)) a P' =
        ∑ n ∈ IP', if ∀ p ∈ S, p ∣ n then (-1 : ℝ) ^ S.card * a n else 0 := by
    intro S _
    unfold sieveCount
    have hfilt : (I.filter (fun n => ∀ p ∈ S, p ∣ n)).filter (fun n => ∀ r ∈ P', ¬ r ∣ n) =
        IP'.filter (fun n => ∀ p ∈ S, p ∣ n) := by
      ext n
      simp only [IP', Finset.mem_filter]
      tauto
    rw [hfilt, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [hL, Finset.sum_congr rfl hR_term, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  let T : Finset ℕ := Q.filter (fun p => p ∣ n)
  have hsub : T.powerset ⊆ Q.powerset := Finset.powerset_mono.mpr (Finset.filter_subset _ _)
  have hTmem : ∀ S ∈ Q.powerset, (∀ p ∈ S, p ∣ n) ↔ S ∈ T.powerset := by
    intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    simp only [T, Finset.subset_iff, Finset.mem_filter]
    exact ⟨fun h p hp => ⟨hS hp, h p hp⟩, fun h p hp => (h hp).2⟩
  have hsplit : ∑ S ∈ Q.powerset, (if ∀ p ∈ S, p ∣ n then (-1 : ℝ) ^ S.card * a n else 0) =
      ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card * a n := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun S hS => ?_
      split_ifs with h
      · rfl
      · exact absurd ((hTmem S (hsub hS)).mpr hS) h
    · intro S hS hnT
      split_ifs with h
      · exact absurd ((hTmem S hS).mp h) hnT
      · rfl
  rw [hsplit, ← Finset.sum_mul, sum_powerset_neg_one_pow]
  have hTeq : T = ∅ ↔ ∀ p ∈ Q, ¬ p ∣ n := by
    simp [T, Finset.eq_empty_iff_forall_notMem]
  by_cases hQ : ∀ p ∈ Q, ¬ p ∣ n
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

/-- Multiplicativity of the truncated Euler product over disjoint prime sets. -/
theorem eulerProd_union_disjoint (g : ℕ → ℝ) (Q P' : Finset ℕ) (hdisj : Disjoint Q P') :
    eulerProd g (Q ∪ P') = eulerProd g Q * eulerProd g P' := by
  unfold eulerProd
  exact Finset.prod_union hdisj

end AbstractSieve

section ShiftedPrimeSieve

/-- Index set of primes `p < N` coprime to `N`. -/
def shiftedIndexSet (N : ℕ) : Finset ℕ :=
  shiftedCoprimePrimes N

/-- Candidate sifting primes `< z` coprime to `N`. -/
def shiftedPrimesBelow (N z : ℕ) : Finset ℕ :=
  (Finset.range z).filter (fun p => p.Prime ∧ ¬ p ∣ N)

/-- The shifted-prime set `{N - p | p ∈ shiftedCoprimePrimes N}` on which divisibility sieving
is performed. -/
def shiftedSet (N : ℕ) : Finset ℕ :=
  (shiftedCoprimePrimes N).image (fun p => N - p)

/-- Count of `p ∈ shiftedCoprimePrimes N` with `d ∣ N - p`. -/
def shiftedDivMass (N d : ℕ) : ℕ :=
  ((shiftedCoprimePrimes N).filter (fun p => d ∣ N - p)).card

theorem two_not_mem_shiftedPrimesBelow_of_even {N z : ℕ} (hN : Even N) :
    2 ∉ shiftedPrimesBelow N z := by
  intro hmem
  have hndvd : ¬ 2 ∣ N := (Finset.mem_filter.mp hmem).2.2
  exact hndvd (even_iff_two_dvd.mp hN)

theorem sub_injOn_range (N : ℕ) :
    Set.InjOn (fun p => N - p) (Finset.range N : Set ℕ) := by
  intro p₁ hp₁ p₂ hp₂ hEq
  dsimp only at hEq
  have h₁ : p₁ < N := Finset.mem_range.mp hp₁
  have h₂ : p₂ < N := Finset.mem_range.mp hp₂
  omega

theorem sub_injOn_shiftedCoprimePrimes (N : ℕ) :
    Set.InjOn (fun p => N - p) (shiftedCoprimePrimes N : Set ℕ) := by
  intro p₁ hp₁ p₂ hp₂ hEq
  exact sub_injOn_range N (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 hEq

theorem shiftedSet_card (N : ℕ) :
    (shiftedSet N).card = (shiftedCoprimePrimes N).card := by
  unfold shiftedSet
  exact Finset.card_image_of_injOn (sub_injOn_shiftedCoprimePrimes N)

theorem sieveMass_shiftedSet (N : ℕ) :
    sieveMass (shiftedSet N) (fun _ => (1 : ℝ)) = ((shiftedCoprimePrimes N).card : ℝ) := by
  rw [sieveMass_const_one, shiftedSet_card]

theorem sieveDivMass_shiftedSet (N d : ℕ) :
    sieveDivMass (shiftedSet N) (fun _ => (1 : ℝ)) d = (shiftedDivMass N d : ℝ) := by
  rw [sieveDivMass_const_one]
  congr 1
  have himg : (shiftedSet N).filter (fun m => d ∣ m) =
      ((shiftedCoprimePrimes N).filter (fun p => d ∣ N - p)).image (fun p => N - p) := by
    ext m
    simp only [shiftedSet, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hdm⟩
      exact ⟨p, ⟨hp, hdm⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hdp⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, hdp⟩
  rw [himg]
  refine Finset.card_image_of_injOn ?_
  intro p₁ hp₁ p₂ hp₂ hEq
  exact sub_injOn_shiftedCoprimePrimes N (Finset.mem_filter.mp hp₁).1
    (Finset.mem_filter.mp hp₂).1 hEq

theorem shifted_rough_iff_shiftedPrimesBelow {N z p : ℕ}
    (hp : p ∈ shiftedCoprimePrimes N) :
    (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N - p) ↔
      (∀ r ∈ shiftedPrimesBelow N z, ¬ r ∣ N - p) := by
  have hp' := Finset.mem_filter.mp hp
  have hpN : p < N := Finset.mem_range.mp hp'.1
  have hp_prime : p.Prime := hp'.2.1
  have hp_ndvd : ¬ p ∣ N := hp'.2.2
  constructor
  · intro h r hr
    have hr' := Finset.mem_filter.mp hr
    exact h r hr'.1 hr'.2.1
  · intro h r hrz hr_prime hr_sub
    have hrN : ¬ r ∣ N := not_dvd_of_dvd_sub hpN hp_prime hp_ndvd hr_prime hr_sub
    exact h r (Finset.mem_filter.mpr ⟨hrz, hr_prime, hrN⟩) hr_sub

theorem sieveCount_shiftedSet (N z : ℕ) :
    sieveCount (shiftedSet N) (fun _ => (1 : ℝ)) (shiftedPrimesBelow N z) =
      ((sievedShifted N z).card : ℝ) := by
  rw [sieveCount_const_one]
  congr 1
  have himg : (shiftedSet N).filter (fun m => ∀ r ∈ shiftedPrimesBelow N z, ¬ r ∣ m) =
      (sievedShifted N z).image (fun p => N - p) := by
    ext m
    simp only [shiftedSet, sievedShifted, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hrough⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      exact (shifted_rough_iff_shiftedPrimesBelow hp).mpr hrough
    · rintro ⟨p, ⟨hp, hrough⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      exact (shifted_rough_iff_shiftedPrimesBelow hp).mp hrough
  rw [himg]
  refine Finset.card_image_of_injOn ?_
  intro p₁ hp₁ p₂ hp₂ hEq
  exact sub_injOn_shiftedCoprimePrimes N (Finset.mem_filter.mp hp₁).1
    (Finset.mem_filter.mp hp₂).1 hEq

theorem sieveCount_shiftedSet_filter_dvd (N z q : ℕ) :
    sieveCount ((shiftedSet N).filter (fun m => q ∣ m)) (fun _ => (1 : ℝ))
        (shiftedPrimesBelow N z) =
      ((divisibleSievedShifted N z q).card : ℝ) := by
  rw [sieveCount_const_one]
  congr 1
  have himg : ((shiftedSet N).filter (fun m => q ∣ m)).filter
        (fun m => ∀ r ∈ shiftedPrimesBelow N z, ¬ r ∣ m) =
      (divisibleSievedShifted N z q).image (fun p => N - p) := by
    ext m
    simp only [shiftedSet, divisibleSievedShifted, sievedShifted, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨p, hp, rfl⟩, hqm⟩, hrough⟩
      refine ⟨p, ⟨⟨hp, ?_⟩, hqm⟩, rfl⟩
      exact (shifted_rough_iff_shiftedPrimesBelow hp).mpr hrough
    · rintro ⟨p, ⟨⟨hp, hrough⟩, hqm⟩, rfl⟩
      refine ⟨⟨⟨p, hp, rfl⟩, hqm⟩, ?_⟩
      exact (shifted_rough_iff_shiftedPrimesBelow hp).mp hrough
  rw [himg]
  refine Finset.card_image_of_injOn ?_
  intro p₁ hp₁ p₂ hp₂ hEq
  have hp₁' := Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1
  have hp₂' := Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1
  exact sub_injOn_shiftedCoprimePrimes N hp₁'.1 hp₂'.1 hEq

/-- Buchstab identity instantiated on `sievedShifted`: for `z ≤ y`, sifting `N - p` below `y`
equals sifting below `z` minus the sum over `q ∈ [z, y)` coprime to `N` of shifts divisible by `q`
and rough below `q`. -/
theorem sievedShifted_buchstab_identity (N z y : ℕ) (hzy : z ≤ y) :
    ((sievedShifted N y).card : ℝ) =
      ((sievedShifted N z).card : ℝ) -
        ∑ q ∈ midPrimes N z y, ((divisibleSievedShifted N q q).card : ℝ) := by
  have hQP : shiftedPrimesBelow N z ⊆ shiftedPrimesBelow N y := by
    intro r hr
    rw [shiftedPrimesBelow, Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨lt_of_lt_of_le hr.1 hzy, hr.2⟩
  have hdiff : shiftedPrimesBelow N y \ shiftedPrimesBelow N z = midPrimes N z y := by
    ext q
    simp only [shiftedPrimesBelow, midPrimes, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hqy, hq⟩, hnq⟩
      refine ⟨⟨?_, hqy⟩, hq⟩
      by_contra hlt
      push Not at hlt
      exact hnq ⟨hlt, hq⟩
    · rintro ⟨⟨hzq, hqy⟩, hq⟩
      exact ⟨⟨hqy, hq⟩, fun ⟨hqz, _⟩ => by omega⟩
  have hord : ∀ q ∈ shiftedPrimesBelow N y \ shiftedPrimesBelow N z,
      ∀ r ∈ shiftedPrimesBelow N z, r < q := by
    intro q hq r hr
    rw [hdiff] at hq
    have hqz : z ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
    have hrz : r < z := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    exact lt_of_lt_of_le hrz hqz
  have hbuch := buchstab_identity (shiftedSet N) (fun _ => (1 : ℝ))
    (shiftedPrimesBelow N z) (shiftedPrimesBelow N y) hQP hord
  rw [sieveCount_shiftedSet, sieveCount_shiftedSet, hdiff] at hbuch
  rw [hbuch]
  congr 1
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqy : q < y := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
  have hfilt : (shiftedPrimesBelow N y).filter (fun r => r < q) = shiftedPrimesBelow N q := by
    ext r
    simp only [shiftedPrimesBelow, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hr⟩, hrq⟩
      exact ⟨hrq, hr⟩
    · rintro ⟨hrq, hr⟩
      exact ⟨⟨lt_trans hrq hqy, hr⟩, hrq⟩
  rw [hfilt, sieveCount_shiftedSet_filter_dvd]

end ShiftedPrimeSieve

end BuchstabSwitching
end SphMS
