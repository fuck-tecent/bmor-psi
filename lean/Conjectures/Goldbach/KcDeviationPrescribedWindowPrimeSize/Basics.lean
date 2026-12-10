import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.CombL2
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.FareyArcsComb

open Complex Real MeasureTheory Set Filter Finset
open SingleN2sMain SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace KcPWPS

-- =========================================================================
-- Section 1: Elementary arithmetic, analytic, and 4th-moment helpers
-- =========================================================================

lemma sin_pi_ge_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) :
    2 * |x| ≤ |Real.sin (Real.pi * x)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnonneg : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → 2 * u ≤ Real.sin (Real.pi * u) := by
    intro u hu0 hu1
    have hmul : Real.pi * u ≤ Real.pi / 2 := by nlinarith
    have hsin := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * u) hmul
    have hcancel : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [hpi.ne']
    linarith
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx ⊢
    have h1 := hnonneg x h0 hx
    exact h1.trans (le_abs_self _)
  · have hn : 0 ≤ -x := by linarith
    have hn1 : -x ≤ 1 / 2 := by rw [abs_of_neg h0] at hx; exact hx
    have h1 := hnonneg (-x) hn hn1
    rw [abs_of_neg h0]
    have hsin_neg : Real.sin (Real.pi * -x) = -Real.sin (Real.pi * x) := by
      rw [mul_neg, Real.sin_neg]
    rw [hsin_neg] at h1
    exact h1.trans (by rw [← abs_neg]; exact le_abs_self _)

lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hstep : ∀ m : ℕ, 1 ≤ m →
          ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp; norm_num
        | succ j hj ihj =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
          have hj1pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j + 1 by omega)
          have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          have hineq : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
            rw [hcast, div_sub_div _ _ hjpos.ne' (by linarith), one_mul, mul_one,
              show (j : ℝ) + 1 - (j : ℝ) = 1 by ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          linarith
      have h1 := hstep (n + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith

lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 1 by omega)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hexp := Real.add_one_le_exp (-(1 / ((m + 1 : ℕ) : ℝ)))
      have hsub : 1 - 1 / ((m + 1 : ℕ) : ℝ) = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rw [hcast]; field_simp [show (m : ℝ) + 1 ≠ 0 by linarith]; ring
      have hle : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((m + 1 : ℕ) : ℝ))) := by linarith
      have hlog := Real.log_le_log (div_pos hmpos hm1pos) hle
      rw [Real.log_exp, Real.log_div hmpos.ne' hm1pos.ne'] at hlog
      linarith
    linarith

lemma totient_ge_div_log {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) / (2 * Real.log (r : ℝ) + 1) ≤ (Nat.totient r : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  have hden_pos : 0 < 2 * Real.log (r : ℝ) + 1 := by linarith
  have htot_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  rw [div_le_iff₀ hden_pos]
  -- Show (r : ℝ) / φ(r) ≤ r.primeFactors.card + 1 ≤ 2 * log r + 1
  have hratio : (r : ℝ) / (Nat.totient r : ℝ) =
      ∏ p ∈ r.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have htot := Nat.totient_eq_mul_prod_factors r
    have h1 : (Nat.totient r : ℝ) = (r : ℝ) * ∏ p ∈ r.primeFactors, (1 - ((p : ℝ))⁻¹) := by
      have hq : (Nat.totient r : ℚ) = (r : ℚ) * ∏ p ∈ r.primeFactors, (1 - ((p : ℚ))⁻¹) := htot
      have hr' := congrArg ((↑) : ℚ → ℝ) hq
      simpa [Rat.cast_prod] using hr'
    have hprod_ne : (∏ p ∈ r.primeFactors, ((p : ℝ) - 1) / (p : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      exact div_ne_zero (by linarith) (by linarith)
    have hprod_eq : (∏ p ∈ r.primeFactors, (1 - ((p : ℝ))⁻¹)) =
        ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) / (p : ℝ) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith]
    rw [h1, hprod_eq, div_mul_eq_div_div, div_self hrpos.ne', one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => inv_div _ _
  -- Sort prime factors as p_0 < p_1 < ... < p_{k-1}; telescope ∏ p/(p-1) ≤ card + 1
  set L : List ℕ := r.primeFactors.sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have hs := r.primeFactors.pairwise_sort (· ≤ ·)
    have hnd := r.primeFactors.sort_nodup (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hs ⊢
    intro i j hi hj hij
    have hle := hs i j hi hj hij
    have hne : L[i] ≠ L[j] := fun heq => by
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      exact Nat.ne_of_lt hij (congrArg Fin.val this)
    exact lt_of_le_of_ne hle hne
  have hlist_tele : ∀ (xs : List ℕ) (m : ℕ), 2 ≤ m → xs.Pairwise (· < ·) → (∀ p ∈ xs, m ≤ p) →
      (xs.map fun p : ℕ => ((p : ℝ) / ((p : ℝ) - 1))).prod ≤
        ((m + xs.length - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
    intro xs
    induction xs with
    | nil =>
      intro m hm _ _
      simp only [List.map_nil, List.prod_nil, List.length_nil, add_zero]
      have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - 1 ≠ 0 by omega)
      rw [div_self hm1]
    | cons a as ih =>
      intro m hm hpw hall
      rw [List.pairwise_cons] at hpw
      have hma : m ≤ a := hall a List.mem_cons_self
      have has_ge : ∀ p ∈ as, m + 1 ≤ p := fun p hp => by have := hpw.1 p hp; omega
      have hih := ih (m + 1) (by omega) hpw.2 has_ge
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have ha_le : ((a : ℝ) / ((a : ℝ) - 1)) ≤ (m : ℝ) / ((m - 1 : ℕ) : ℝ) := by
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
        have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
          linarith
        rw [div_le_div_iff₀ ha1_pos hm1_pos]
        have hmaR : (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast hma
        have hm1R : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
        rw [hm1R]; nlinarith
      have hprod_nn : 0 ≤ (as.map fun p : ℕ => ((p : ℝ) / ((p : ℝ) - 1))).prod :=
        List.prod_nonneg fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by have := hall p (List.mem_cons_of_mem a hp); omega)
          exact div_nonneg (by linarith) (by linarith)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      calc _ ≤ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) * (((m + 1 + as.length - 1 : ℕ) : ℝ) / ((m + 1 - 1 : ℕ) : ℝ)) :=
            mul_le_mul ha_le hih hprod_nn (by positivity)
        _ = ((m + (as.length + 1) - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
            have h1 : m + 1 - 1 = m := by omega
            have h2 : m + 1 + as.length - 1 = m + (as.length + 1) - 1 := by omega
            rw [h1, h2]; field_simp [hm_pos.ne', hm1_pos.ne']
  have hprod_le_card : ∏ p ∈ r.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (r.primeFactors.card : ℝ) + 1 := by
    have hprod_list : ∏ p ∈ r.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
        (L.map fun p : ℕ => ((p : ℝ) / ((p : ℝ) - 1))).prod := by
      rw [← List.prod_toFinset _ (r.primeFactors.sort_nodup (· ≤ ·))]
      congr 1; ext x; simp
    rw [hprod_list]
    have hL2 : ∀ p ∈ L, 2 ≤ p := fun p hp =>
      (Nat.mem_primeFactors.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).1.two_le
    have h1 := hlist_tele L 2 le_rfl hL_sorted hL2
    have hlen : L.length = r.primeFactors.card := Finset.length_sort (· ≤ ·)
    rw [hlen] at h1
    have h2 : ((2 + r.primeFactors.card - 1 : ℕ) : ℝ) / ((2 - 1 : ℕ) : ℝ) = (r.primeFactors.card : ℝ) + 1 := by
      have : 2 + r.primeFactors.card - 1 = r.primeFactors.card + 1 := by omega
      rw [this]; simp
    linarith
  have hcard_le_log : (r.primeFactors.card : ℝ) ≤ 2 * Real.log (r : ℝ) := by
    have h2pow : 2 ^ r.primeFactors.card ≤ r := by
      calc 2 ^ r.primeFactors.card = ∏ _p ∈ r.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ r.primeFactors, p := by
            gcongr with p hp
            exact (Nat.mem_primeFactors.mp hp).1.two_le
        _ ≤ r := Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)
    have h2R : ((2 : ℝ) ^ r.primeFactors.card) ≤ (r : ℝ) := by exact_mod_cast h2pow
    have hlog := Real.log_le_log (by positivity) h2R
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hc_nn : (0 : ℝ) ≤ (r.primeFactors.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hfinal : (r : ℝ) / (Nat.totient r : ℝ) ≤ 2 * Real.log (r : ℝ) + 1 := by
    rw [hratio]; linarith
  have hmul := (div_le_iff₀ htot_pos).mp hfinal
  linarith

lemma ramanujanSum_neg_eq {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∑ c ∈ (Finset.range r).filter (fun c => Nat.Coprime c r),
      e (-((n : ℝ) * ((c : ℝ) / (r : ℝ)))) = ramanujanSum r n := by
  unfold ramanujanSum
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  refine Finset.sum_bij (fun c _ => r - c) (fun c hc => ?_) (fun a ha b hb hab => ?_)
    (fun b hb => ⟨r - b, ?_, ?_⟩) (fun c hc => ?_)
  · have hcf := Finset.mem_filter.mp hc
    have hcr : c < r := Finset.mem_range.mp hcf.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact (Nat.coprime_self_sub_left hcr.le).mpr hcf.2
  · have ha' : a < r := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b < r := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  · have hbf := Finset.mem_filter.mp hb
    have hbI := Finset.mem_Icc.mp hbf.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact (Nat.coprime_self_sub_left hbI.2).mpr hbf.2
  · have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    omega
  · have hcr : c < r := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have harg : -((n : ℝ) * ((c : ℝ) / (r : ℝ))) + ((n : ℤ) : ℝ) =
        ((((r - c) * n : ℕ) : ℝ) / (r : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hcr.le, Int.cast_natCast]
      field_simp [hrpos.ne']; ring
    rw [← e_periodic (-((n : ℝ) * ((c : ℝ) / (r : ℝ)))) (n : ℤ), harg]

lemma truncated_singular_ge_one {n Q0 : ℕ} (hn : Even n) (hQ0 : 2 ≤ Q0) :
    (1 : ℝ) ≤
      (∑ r ∈ Finset.Icc 1 Q0,
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
          ramanujanSum r n).re := by
  have hodd_set : (Finset.Icc 1 Q0).filter (fun r => Nat.Coprime r 2) =
      (Finset.Icc 1 Q0).filter (fun r => r % 2 = 1) := by
    ext r; simp only [Finset.mem_filter, Nat.coprime_two_right, Nat.odd_iff]
  have hodd : (1 / 2 : ℝ) ≤
      (∑ r ∈ (Finset.Icc 1 Q0).filter (fun r => r % 2 = 1),
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
          ramanujanSum r n).re := by
    rw [← hodd_set]
    exact coprime_singular_series_ge_half even_two hn (by omega)
  have heven_half : (1 / 2 : ℝ) ≤
      (∑ r ∈ (Finset.Icc 1 (Q0 / 2)).filter (fun r => r % 2 = 1),
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
          ramanujanSum r n).re := by
    have hset : (Finset.Icc 1 (Q0 / 2)).filter (fun r => Nat.Coprime r 2) =
        (Finset.Icc 1 (Q0 / 2)).filter (fun r => r % 2 = 1) := by
      ext r; simp only [Finset.mem_filter, Nat.coprime_two_right, Nat.odd_iff]
    rw [← hset]
    exact coprime_singular_series_ge_half even_two hn (by omega)
  -- Split Icc 1 Q0 into odd, 2 * odd, and multiples of 4 (where moebius = 0)
  let S1 := (Finset.Icc 1 Q0).filter (fun r => r % 2 = 1)
  let S2 := (Finset.Icc 1 Q0).filter (fun r => r % 4 = 2)
  have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hsub : S1 ∪ S2 ⊆ Finset.Icc 1 Q0 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_eq :
      ∑ r ∈ Finset.Icc 1 Q0,
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n =
      ∑ r ∈ S1 ∪ S2,
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n := by
    symm; refine Finset.sum_subset hsub fun r hr hnr => ?_
    have h4 : 4 ∣ r := by
      have h1 : ¬ (r % 2 = 1) := fun h => hnr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h⟩))
      have h2 : ¬ (r % 4 = 2) := fun h => hnr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h⟩))
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hnsq : ¬ Squarefree r := fun hsq => Nat.prime_two.not_isUnit (hsq 2 (by simpa using h4))
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  have hS2_eq :
      (∑ r ∈ S2,
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n) =
      ∑ k ∈ (Finset.Icc 1 (Q0 / 2)).filter (fun k => k % 2 = 1),
        (((ArithmeticFunction.moebius k : ℝ) ^ 2 / (Nat.totient k : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum k n := by
    refine Finset.sum_bij (fun r _ => r / 2) (fun r hr => ?_) (fun a ha b hb hab => ?_)
      (fun k hk => ⟨2 * k, ?_, Nat.mul_div_cancel_left k (by norm_num)⟩) (fun r hr => ?_)
    · have hrf := Finset.mem_filter.mp hr
      have hrI := Finset.mem_Icc.mp hrf.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      omega
    · have hkf := Finset.mem_filter.mp hk
      have hkI := Finset.mem_Icc.mp hkf.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · have hrf := Finset.mem_filter.mp hr
      have hrI := Finset.mem_Icc.mp hrf.1
      have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
      set k : ℕ := r / 2
      have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by omega
      have hreq : r = 2 * k := (Nat.mul_div_cancel' h2r).symm
      have htot : Nat.totient r = Nat.totient k := by
        rw [hreq, Nat.totient_mul hcop, show Nat.totient 2 = 1 by decide, one_mul]
      by_cases hsq : Squarefree k
      · have hsq_r : Squarefree r := by rw [hreq]; exact (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_two.squarefree, hsq⟩
        have hμ1 : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_r]; push_cast
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have hμ2 : (ArithmeticFunction.moebius k : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have hgcd : Nat.gcd r n = 2 * Nat.gcd k n := by
          obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
          rw [hreq, Nat.gcd_mul_left]
          congr 1
          refine Nat.dvd_antisymm
            (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2))
            (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
              ((hcop.coprime_dvd_right (Nat.gcd_dvd_left _ _)).symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)))
        have hdiv_eq : r / Nat.gcd r n = k / Nat.gcd k n := by
          rw [hgcd, ← Nat.div_div_eq_div_mul]
        have htot_g : Nat.totient (Nat.gcd r n) = Nat.totient (Nat.gcd k n) := by
          rw [hgcd, Nat.totient_mul (hcop.coprime_dvd_right (Nat.gcd_dvd_left _ _)),
            show Nat.totient 2 = 1 by decide, one_mul]
        rw [hμ1, hμ2, htot, ramanujanSum_squarefree hsq_r n, ramanujanSum_squarefree hsq n, hdiv_eq, htot_g]
      · have hnsq_r : ¬ Squarefree r := fun hr_sq => hsq (hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd h2r))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq_r,
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  rw [hsum_eq, Finset.sum_union hdisj, Complex.add_re, hS2_eq]
  linarith

set_option maxHeartbeats 600000 in
lemma fourth_moment_squares (B : Finset ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hB : B ⊆ Finset.Icc 1 N) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∫ α in (0 : ℝ)..1,
      ‖∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)‖ ^ 4 ≤
      9 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) := by
  classical
  -- Step 1: Orthogonality identifies the 4th moment with the number of quadruples a^2 + b^2 = c^2 + d^2 in B^4
  let Qset : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun q => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2
  have hmom_eq :
      ∫ α in (0 : ℝ)..1, ‖∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)‖ ^ 4 =
      (Qset.card : ℝ) := by
    have hceq :
        (((∫ α in (0 : ℝ)..1, ‖∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)‖ ^ 4 : ℝ) : ℂ)) =
        (Qset.card : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      have hpt : ∀ α : ℝ,
          ((‖∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)‖ ^ 4 : ℝ) : ℂ) =
          ∑ q ∈ (B ×ˢ B) ×ˢ (B ×ˢ B),
            e (((sgn * (2 * ((q.1.1 ^ 2 + q.1.2 ^ 2 : ℕ) : ℤ) - 2 * ((q.2.1 ^ 2 + q.2.2 ^ 2 : ℕ) : ℤ)) : ℤ) : ℝ) * α) := by
        intro α
        let S : ℂ := ∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)
        have h4 : ((‖S‖ ^ 4 : ℝ) : ℂ) = (S * S) * starRingEnd ℂ (S * S) := by
          rw [show (‖S‖ ^ 4 : ℝ) = ‖S * S‖ ^ 2 by rw [norm_mul]; ring,
            Complex.ofReal_pow, ← Complex.mul_conj']
        rw [h4]
        have hSS : S * S = ∑ p ∈ B ×ˢ B, e (((sgn * ((2 * (p.1 ^ 2 + p.2 ^ 2) : ℕ) : ℤ) : ℤ) : ℝ) * α) := by
          dsimp only [S]
          rw [Finset.sum_mul, Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← e_add]; congr 1; push_cast; ring
        rw [hSS, map_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [← e_neg, ← e_add]; congr 1; push_cast; ring
      simp_rw [hpt]
      have hint : ∀ q ∈ (B ×ˢ B) ×ˢ (B ×ˢ B), IntervalIntegrable
          (fun α : ℝ => e (((sgn * (2 * ((q.1.1 ^ 2 + q.1.2 ^ 2 : ℕ) : ℤ) - 2 * ((q.2.1 ^ 2 + q.2.2 ^ 2 : ℕ) : ℤ)) : ℤ) : ℝ) * α))
          volume 0 1 := fun _ _ =>
        (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
      rw [intervalIntegral_sum_finset _ _ 0 1 hint]
      simp_rw [integral_e_int]
      have hiff : ∀ q : (ℕ × ℕ) × (ℕ × ℕ),
          (sgn * (2 * ((q.1.1 ^ 2 + q.1.2 ^ 2 : ℕ) : ℤ) - 2 * ((q.2.1 ^ 2 + q.2.2 ^ 2 : ℕ) : ℤ)) = 0) ↔
          q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2 := by
        intro q
        rcases hsgn with rfl | rfl <;> omega
      have hsum_flt : ∑ q ∈ (B ×ˢ B) ×ˢ (B ×ˢ B),
          (if sgn * (2 * ((q.1.1 ^ 2 + q.1.2 ^ 2 : ℕ) : ℤ) - 2 * ((q.2.1 ^ 2 + q.2.2 ^ 2 : ℕ) : ℤ)) = 0
            then (1 : ℂ) else 0) = (Qset.card : ℂ) := by
        rw [Finset.sum_congr rfl fun q _ => by rw [if_congr (hiff q) rfl rfl]]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hsum_flt
    have hre := congrArg Complex.re hceq
    simpa using hre
  rw [hmom_eq]
  -- Step 2: Partition Qset into diagonal (a = c) and off-diagonal (a > c or a < c)
  let Qdiag := Qset.filter fun q => q.1.1 = q.2.1
  let Qgt := Qset.filter fun q => q.2.1 < q.1.1
  let Qlt := Qset.filter fun q => q.1.1 < q.2.1
  have hcard_split : Qset.card ≤ Qdiag.card + Qgt.card + Qlt.card := by
    have hsub : Qset ⊆ (Qdiag ∪ Qgt) ∪ Qlt := by
      intro q hq
      simp only [Qdiag, Qgt, Qlt, Finset.mem_union, Finset.mem_filter]
      rcases lt_trichotomy q.1.1 q.2.1 with h | h | h
      · exact Or.inr ⟨hq, h⟩
      · exact Or.inl (Or.inl ⟨hq, h⟩)
      · exact Or.inl (Or.inr ⟨hq, h⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hdiag_le : Qdiag.card ≤ N ^ 2 := by
    have hinj : Qdiag.card = (Qdiag.image fun q => (q.1.1, q.1.2)).card := by
      symm; refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
      have h1 := Finset.mem_filter.mp hq₁
      have h2 := Finset.mem_filter.mp hq₂
      have he1 := (Finset.mem_filter.mp h1.1).2
      have he2 := (Finset.mem_filter.mp h2.1).2
      have hp := Prod.mk.inj heq
      have hbd1 : q₁.1.2 = q₁.2.2 := by
        have : q₁.1.2 ^ 2 = q₁.2.2 ^ 2 := by rw [h1.2] at he1; omega
        nlinarith
      have hbd2 : q₂.1.2 = q₂.2.2 := by
        have : q₂.1.2 ^ 2 = q₂.2.2 ^ 2 := by rw [h2.2] at he2; omega
        nlinarith
      exact Prod.ext (Prod.ext hp.1 hp.2) (Prod.ext (by omega) (by omega))
    rw [hinj]
    have hsub : Qdiag.image (fun q => (q.1.1, q.1.2)) ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hqB := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
      exact Finset.mem_product.mpr ⟨hB hqB.1, hB hqB.2⟩
    calc (Qdiag.image fun q => (q.1.1, q.1.2)).card
        ≤ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).card := Finset.card_le_card hsub
      _ = N ^ 2 := by simp [sq]
  have hlt_eq_gt : Qlt.card = Qgt.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) (fun q hq => ?_)
      (fun a _ b _ h => by cases a; cases b; simp at h; simp [h])
      (fun q hq => ⟨(q.2, q.1), ?_, rfl⟩)
    · have hqf := Finset.mem_filter.mp hq
      have hqQ := Finset.mem_filter.mp hqf.1
      have hqp := Finset.mem_product.mp hqQ.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqp.2, hqp.1⟩, hqQ.2.symm⟩, hqf.2⟩
    · have hqf := Finset.mem_filter.mp hq
      have hqQ := Finset.mem_filter.mp hqf.1
      have hqp := Finset.mem_product.mp hqQ.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqp.2, hqp.1⟩, hqQ.2.symm⟩, hqf.2⟩
  -- Step 3: Inject Qgt into (x, y, g, k) with 1 ≤ x, y ≤ N, 1 ≤ g ≤ N/max(x,y), 1 ≤ k ≤ 2N/max(x,y)
  let fiber (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
    Finset.Icc 1 (N / max p.1 p.2) ×ˢ Finset.Icc 1 (2 * N / max p.1 p.2)
  let T : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).sigma fiber
  let φ : ((ℕ × ℕ) × (ℕ × ℕ)) → (Σ _ : ℕ × ℕ, ℕ × ℕ) := fun q =>
    let u := q.1.1 - q.2.1
    let w := q.2.2 - q.1.2
    let g := Nat.gcd u w
    let x := u / g
    let y := w / g
    ⟨(x, y), (g, (q.1.1 + q.2.1) / y)⟩
  have hgt_le_T : Qgt.card ≤ T.card := by
    have hinj : Set.InjOn φ (Qgt : Set _) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := Finset.mem_filter.mp hq₁
      have h2 := Finset.mem_filter.mp hq₂
      have he1 := (Finset.mem_filter.mp h1.1).2
      have he2 := (Finset.mem_filter.mp h2.1).2
      have hd1 : q₁.1.2 < q₁.2.2 := by nlinarith [h1.2]
      have hd2 : q₂.1.2 < q₂.2.2 := by nlinarith [h2.2]
      have hrec : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), q.2.1 < q.1.1 → q.1.2 < q.2.2 →
          q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2 →
          let u := q.1.1 - q.2.1
          let w := q.2.2 - q.1.2
          let g := Nat.gcd u w
          let x := u / g
          let y := w / g
          let k := (q.1.1 + q.2.1) / y
          q.1.1 - q.2.1 = g * x ∧ q.2.2 - q.1.2 = g * y ∧
          q.1.1 + q.2.1 = k * y ∧ q.2.2 + q.1.2 = k * x := by
        intro q ha hb heq'
        dsimp only
        set u := q.1.1 - q.2.1
        set w := q.2.2 - q.1.2
        set g := Nat.gcd u w
        set x := u / g
        set y := w / g
        have hu1 : 1 ≤ u := by omega
        have hw1 : 1 ≤ w := by omega
        have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left w hu1
        have hgu : g ∣ u := Nat.gcd_dvd_left u w
        have hgw : g ∣ w := Nat.gcd_dvd_right u w
        have hgx : g * x = u := Nat.mul_div_cancel' hgu
        have hgy : g * y = w := Nat.mul_div_cancel' hgw
        have hcop : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hg1
        have hdiff_eq : u * (q.1.1 + q.2.1) = w * (q.2.2 + q.1.2) := by
          have h1' : u * (q.1.1 + q.2.1) + q.2.1 ^ 2 = q.1.1 ^ 2 := by
            dsimp only [u]; zify [ha.le]; ring
          have h2' : w * (q.2.2 + q.1.2) + q.1.2 ^ 2 = q.2.2 ^ 2 := by
            dsimp only [w]; zify [hb.le]; ring
          omega
        have hxy_eq : x * (q.1.1 + q.2.1) = y * (q.2.2 + q.1.2) := by
          have : g * (x * (q.1.1 + q.2.1)) = g * (y * (q.2.2 + q.1.2)) := by
            calc g * (x * (q.1.1 + q.2.1)) = (g * x) * (q.1.1 + q.2.1) := by ring
              _ = u * (q.1.1 + q.2.1) := by rw [hgx]
              _ = w * (q.2.2 + q.1.2) := hdiff_eq
              _ = (g * y) * (q.2.2 + q.1.2) := by rw [hgy]
              _ = g * (y * (q.2.2 + q.1.2)) := by ring
          exact Nat.eq_of_mul_eq_mul_left hg1 this
        have hydvd : y ∣ q.1.1 + q.2.1 := hcop.symm.dvd_of_dvd_mul_left ⟨q.2.2 + q.1.2, hxy_eq⟩
        have hy1 : 1 ≤ y := Nat.div_pos (Nat.le_of_dvd hw1 hgw) hg1
        have hky : (q.1.1 + q.2.1) / y * y = q.1.1 + q.2.1 := Nat.div_mul_cancel hydvd
        have hkx : (q.1.1 + q.2.1) / y * x = q.2.2 + q.1.2 := by
          have : y * ((q.1.1 + q.2.1) / y * x) = y * (q.2.2 + q.1.2) := by
            calc y * ((q.1.1 + q.2.1) / y * x) = x * ((q.1.1 + q.2.1) / y * y) := by ring
              _ = x * (q.1.1 + q.2.1) := by rw [hky]
              _ = y * (q.2.2 + q.1.2) := hxy_eq
          exact Nat.eq_of_mul_eq_mul_left hy1 this
        exact ⟨hgx.symm, hgy.symm, hky.symm, hkx.symm⟩
      have hr1 := hrec q₁ h1.2 hd1 he1
      have hr2 := hrec q₂ h2.2 hd2 he2
      have hfst := congrArg Sigma.fst heq
      have hsnd := eq_of_heq (Sigma.mk.inj heq).2
      dsimp only [φ] at hfst hsnd
      have hxy := Prod.mk.inj hfst
      have hgk := Prod.mk.inj hsnd
      have ha_sub : q₁.1.1 - q₁.2.1 = q₂.1.1 - q₂.2.1 := by rw [hr1.1, hr2.1, hxy.1, hgk.1]
      have ha_add : q₁.1.1 + q₁.2.1 = q₂.1.1 + q₂.2.1 := by rw [hr1.2.2.1, hr2.2.2.1, hgk.2, hxy.2]
      have hb_sub : q₁.2.2 - q₁.1.2 = q₂.2.2 - q₂.1.2 := by rw [hr1.2.1, hr2.2.1, hxy.2, hgk.1]
      have hb_add : q₁.2.2 + q₁.1.2 = q₂.2.2 + q₂.1.2 := by rw [hr1.2.2.2, hr2.2.2.2, hgk.2, hxy.1]
      exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))
    have hmaps : Qgt.image φ ⊆ T := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      have hqf := Finset.mem_filter.mp hq
      have hqQ := Finset.mem_filter.mp hqf.1
      have hqp := Finset.mem_product.mp hqQ.1
      have ha1 := Finset.mem_Icc.mp (hB (Finset.mem_product.mp hqp.1).1)
      have hb1 := Finset.mem_Icc.mp (hB (Finset.mem_product.mp hqp.1).2)
      have hc1 := Finset.mem_Icc.mp (hB (Finset.mem_product.mp hqp.2).1)
      have hd1 := Finset.mem_Icc.mp (hB (Finset.mem_product.mp hqp.2).2)
      have hdb : q.1.2 < q.2.2 := by nlinarith [hqf.2, hqQ.2]
      dsimp only [φ, T, fiber]
      set u := q.1.1 - q.2.1
      set w := q.2.2 - q.1.2
      set g := Nat.gcd u w
      set x := u / g
      set y := w / g
      have hu1 : 1 ≤ u := by omega
      have hw1 : 1 ≤ w := by omega
      have huN : u ≤ N := by omega
      have hwN : w ≤ N := by omega
      have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left w hu1
      have hgu : g ∣ u := Nat.gcd_dvd_left u w
      have hgw : g ∣ w := Nat.gcd_dvd_right u w
      have hgx : g * x = u := Nat.mul_div_cancel' hgu
      have hgy : g * y = w := Nat.mul_div_cancel' hgw
      have hx1 : 1 ≤ x := Nat.div_pos (Nat.le_of_dvd hu1 hgu) hg1
      have hy1 : 1 ≤ y := Nat.div_pos (Nat.le_of_dvd hw1 hgw) hg1
      have hxN : x ≤ N := (Nat.div_le_self u g).trans huN
      have hyN : y ≤ N := (Nat.div_le_self w g).trans hwN
      have hcop : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hg1
      have hdiff_eq : u * (q.1.1 + q.2.1) = w * (q.2.2 + q.1.2) := by
        have h1' : u * (q.1.1 + q.2.1) + q.2.1 ^ 2 = q.1.1 ^ 2 := by dsimp only [u]; zify [hqf.2.le]; ring
        have h2' : w * (q.2.2 + q.1.2) + q.1.2 ^ 2 = q.2.2 ^ 2 := by dsimp only [w]; zify [hdb.le]; ring
        omega
      have hxy_eq : x * (q.1.1 + q.2.1) = y * (q.2.2 + q.1.2) := by
        have : g * (x * (q.1.1 + q.2.1)) = g * (y * (q.2.2 + q.1.2)) := by
          calc g * (x * (q.1.1 + q.2.1)) = (g * x) * (q.1.1 + q.2.1) := by ring
            _ = u * (q.1.1 + q.2.1) := by rw [hgx]
            _ = w * (q.2.2 + q.1.2) := hdiff_eq
            _ = (g * y) * (q.2.2 + q.1.2) := by rw [hgy]
            _ = g * (y * (q.2.2 + q.1.2)) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg1 this
      have hydvd : y ∣ q.1.1 + q.2.1 := hcop.symm.dvd_of_dvd_mul_left ⟨q.2.2 + q.1.2, hxy_eq⟩
      have hky : (q.1.1 + q.2.1) / y * y = q.1.1 + q.2.1 := Nat.div_mul_cancel hydvd
      have hkx : (q.1.1 + q.2.1) / y * x = q.2.2 + q.1.2 := by
        have : y * ((q.1.1 + q.2.1) / y * x) = y * (q.2.2 + q.1.2) := by
          calc y * ((q.1.1 + q.2.1) / y * x) = x * ((q.1.1 + q.2.1) / y * y) := by ring
            _ = x * (q.1.1 + q.2.1) := by rw [hky]
            _ = y * (q.2.2 + q.1.2) := hxy_eq
        exact Nat.eq_of_mul_eq_mul_left hy1 this
      have hk1 : 1 ≤ (q.1.1 + q.2.1) / y := Nat.div_pos (Nat.le_of_dvd (by omega) hydvd) hy1
      have hg_max : g ≤ N / max x y := by
        refine Nat.le_div_iff_mul_le (by omega) |>.mpr ?_
        rcases le_total x y with hle | hle
        · rw [max_eq_right hle, hgy]; exact hwN
        · rw [max_eq_left hle, hgx]; exact huN
      have hk_max : (q.1.1 + q.2.1) / y ≤ 2 * N / max x y := by
        refine Nat.le_div_iff_mul_le (by omega) |>.mpr ?_
        rcases le_total x y with hle | hle
        · rw [max_eq_right hle, hky]; omega
        · rw [max_eq_left hle, hkx]; omega
      exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxN⟩, Finset.mem_Icc.mpr ⟨hy1, hyN⟩⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hg_max⟩, Finset.mem_Icc.mpr ⟨hk1, hk_max⟩⟩⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hmaps
  -- Step 4: Bound T.card ≤ 4 * N^2 * (1 + log N) by grouping (x, y) by m = max(x, y)
  have hT_le : (T.card : ℝ) ≤ 4 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) := by
    have hT_eq : (T.card : ℝ) =
        ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (((N / max p.1 p.2) : ℕ) : ℝ) * (((2 * N / max p.1 p.2) : ℕ) : ℝ) := by
      dsimp only [T, fiber]
      rw [Finset.card_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => by simp
    rw [hT_eq]
    have hpt : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        (((N / max p.1 p.2) : ℕ) : ℝ) * (((2 * N / max p.1 p.2) : ℕ) : ℝ) ≤
        2 * (N : ℝ) ^ 2 / ((max p.1 p.2 : ℕ) : ℝ) ^ 2 := by
      intro p hp
      have hm1 : 1 ≤ max p.1 p.2 := le_trans (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1 (le_max_left _ _)
      have hmpos : (0 : ℝ) < ((max p.1 p.2 : ℕ) : ℝ) := by exact_mod_cast hm1
      have h1 : (((N / max p.1 p.2) : ℕ) : ℝ) ≤ (N : ℝ) / ((max p.1 p.2 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hmpos]; exact_mod_cast Nat.div_mul_le_self N (max p.1 p.2)
      have h2 : (((2 * N / max p.1 p.2) : ℕ) : ℝ) ≤ (2 * (N : ℝ)) / ((max p.1 p.2 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hmpos]
        have hmul := Nat.div_mul_le_self (2 * N) (max p.1 p.2)
        have hR : ((2 * N / max p.1 p.2 * max p.1 p.2 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hmul
        simpa [Nat.cast_mul] using hR
      calc _ ≤ ((N : ℝ) / ((max p.1 p.2 : ℕ) : ℝ)) * ((2 * (N : ℝ)) / ((max p.1 p.2 : ℕ) : ℝ)) :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (N : ℝ) ^ 2 / ((max p.1 p.2 : ℕ) : ℝ) ^ 2 := by ring
    have hsum1 := Finset.sum_le_sum hpt
    have hfib :
        ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (2 * (N : ℝ) ^ 2 / ((max p.1 p.2 : ℕ) : ℝ) ^ 2) =
        ∑ m ∈ Finset.Icc 1 N,
          (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => max p.1 p.2 = m)).card : ℝ) *
            (2 * (N : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => max p.1 p.2) (t := Finset.Icc 1 N)]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
          Finset.sum_const, nsmul_eq_mul]
      · intro p hp
        have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
        exact Finset.mem_Icc.mpr ⟨le_trans h1.1 (le_max_left _ _), max_le h1.2 h2.2⟩
    have hcard_m : ∀ m ∈ Finset.Icc 1 N,
        (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => max p.1 p.2 = m)).card : ℝ) ≤ 2 * (m : ℝ) := by
      intro m _
      have hsub : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => max p.1 p.2 = m) ⊆
          ({m} ×ˢ Finset.Icc 1 m) ∪ (Finset.Icc 1 m ×ˢ {m}) := by
        intro p hp
        have hmax := (Finset.mem_filter.mp hp).2
        have hp1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
        have hp2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_singleton, Finset.mem_singleton,
          Finset.mem_Icc, Finset.mem_Icc]
        rcases le_total p.1 p.2 with hle | hle
        · rw [max_eq_right hle] at hmax; exact Or.inr ⟨⟨hp1, by omega⟩, hmax⟩
        · rw [max_eq_left hle] at hmax; exact Or.inl ⟨hmax, ⟨hp2, by omega⟩⟩
      have hle : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => max p.1 p.2 = m)).card ≤ 2 * m := by
        calc _ ≤ (({m} ×ˢ Finset.Icc 1 m) ∪ (Finset.Icc 1 m ×ˢ {m})).card := Finset.card_le_card hsub
          _ ≤ ({m} ×ˢ Finset.Icc 1 m).card + (Finset.Icc 1 m ×ˢ {m}).card := Finset.card_union_le _ _
          _ = 2 * m := by simp; omega
      exact_mod_cast hle
    calc _ ≤ ∑ m ∈ Finset.Icc 1 N, (2 * (m : ℝ)) * (2 * (N : ℝ) ^ 2 / (m : ℝ) ^ 2) :=
            (hsum1.trans_eq hfib).trans (Finset.sum_le_sum fun m hm =>
              mul_le_mul_of_nonneg_right (hcard_m m hm) (by positivity))
      _ = 4 * (N : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmpos : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (Finset.mem_Icc.mp hm).1; omega)
            field_simp [hmpos]; ring
      _ ≤ 4 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hN) (by positivity)
  have hcast : (Qset.card : ℝ) ≤ (Qdiag.card : ℝ) + (Qgt.card : ℝ) + (Qlt.card : ℝ) := by exact_mod_cast hcard_split
  have hdiagR : (Qdiag.card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hdiag_le
  have hgtR : (Qgt.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hgt_le_T
  have hltR : (Qlt.card : ℝ) = (Qgt.card : ℝ) := by exact_mod_cast hlt_eq_gt
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  nlinarith only [hcast, hdiagR, hgtR, hltR, hT_le, hlog_nn, sq_nonneg (N : ℝ)]

lemma integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : IntervalIntegrable (fun x => (f x) ^ 2) volume 0 1)
    (hg2 : IntervalIntegrable (fun x => (g x) ^ 2) volume 0 1)
    (hfg : IntervalIntegrable (fun x => f x * g x) volume 0 1) :
    ∫ x in (0 : ℝ)..1, f x * g x ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2) * Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
  set A := ∫ x in (0 : ℝ)..1, (f x) ^ 2
  set B := ∫ x in (0 : ℝ)..1, (g x) ^ 2
  set C := ∫ x in (0 : ℝ)..1, f x * g x
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg zero_le_one fun x _ => mul_nonneg (hf0 x) (hg0 x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2 := fun x _ => by
      have : t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2 = (t * f x - g x) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hge : 0 ≤ ∫ x in (0 : ℝ)..1, (t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2) :=
      intervalIntegral.integral_nonneg zero_le_one hpt
    rw [intervalIntegral.integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2,
      intervalIntegral.integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hge
    exact hge
  have hsq : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hne
        have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
        have h1 := hquad ((B + 1) / (2 * C))
        rw [hA0, mul_zero, zero_sub] at h1
        have h2 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hCpos.ne']
        linarith
      rw [hC0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h1 := hquad (C / A)
      have h2 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [h2] at h1
      have h3 : C ^ 2 / A ≤ B := by linarith
      exact (div_le_iff₀ hApos).mp h3 |>.trans_eq (mul_comm B A)
  rw [← Real.sqrt_mul hA]
  exact (Real.le_sqrt hC (mul_nonneg hA hB)).mpr hsq


end KcPWPS

end
