import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorFSum
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorCorrelation
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.SmoothPoisson





















namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor

open Finset MeasureTheory
open scoped BigOperators Classical

noncomputable section



private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hfn : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact sum_insert hat
    rw [hfn]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (a b : ℝ) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hkt ih =>
    have hfn : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; exact sum_insert hkt
    rw [hfn, sum_insert hkt]
    have htk : IntervalIntegrable (f k) volume a b := hf k (mem_insert_self _ _)
    have htt : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      clear ih hfn hkt htk
      induction t using Finset.induction_on with
      | empty => simp
      | insert j u hju ihu =>
        have hfn' : (fun x => ∑ i ∈ insert j u, f i x) = fun x => f j x + ∑ i ∈ u, f i x := by
          ext x; exact sum_insert hju
        rw [hfn']
        exact (hf j (mem_insert_of_mem (mem_insert_self _ _))).add
          (ihu fun i hi => hf i (by
            rcases mem_insert.mp hi with rfl | h'
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem h')))
    rw [intervalIntegral.integral_add htk htt, ih fun i hi => hf i (mem_insert_of_mem hi)]

private lemma norm_moebius_le_one (d : ℕ) : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

private lemma sum_divisors_moebius_eq_ite {m : ℕ} (hm : 1 ≤ m) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ)) = if m = 1 then 1 else 0 := by
  have h1 := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y =>
    ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h1
  have hl : (∑ d ∈ m.divisors,
      ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (m / d)) =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
    refine sum_congr rfl fun d hd => ?_
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hq0 : m / d ≠ 0 := by
      intro hz; have hmul := Nat.mul_div_cancel' hdvd; rw [hz, mul_zero] at hmul; omega
    simp [ArithmeticFunction.zeta_apply, hq0]
  rw [hl, ArithmeticFunction.one_apply] at h1
  have hC : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ)) =
      ((if m = 1 then (1 : ℤ) else 0) : ℂ) := by exact_mod_cast h1
  rw [hC]
  split_ifs <;> simp

private lemma moebius_coprime_indicator (n q : ℕ) (hq : 1 ≤ q) :
    (if Nat.Coprime n q then (1 : ℂ) else 0) =
    ∑ d ∈ q.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  have hgcd_pos : 0 < Nat.gcd n q := Nat.gcd_pos_of_pos_right n (by omega)
  have hfilt : q.divisors.filter (fun d => d ∣ n) = (Nat.gcd n q).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdq, _⟩, hdn⟩; exact ⟨Nat.dvd_gcd hdn hdq, hgcd_pos.ne'⟩
    · rintro ⟨hdg, _⟩
      exact ⟨⟨hdg.trans (Nat.gcd_dvd_right n q), by omega⟩, hdg.trans (Nat.gcd_dvd_left n q)⟩
  rw [← sum_filter, hfilt, sum_divisors_moebius_eq_ite hgcd_pos]





lemma tsum_inv_pow_tail (K M : ℕ) (hK : 1 ≤ K) (hM : 1 ≤ M) :
    (∑' k : ℕ, if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) ≤ 1 / (M : ℝ) ^ K := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKgt : 1 < K + 1 := by omega
  have hsum_all : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ (K + 1)) :=
    Real.summable_one_div_nat_pow.mpr hKgt
  have hsum_tail : Summable (fun k : ℕ => if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; positivity]) hsum_all
  refine hsum_tail.tsum_le_of_sum_range_le fun N => ?_
  have hterm (k : ℕ) (hk : M < k) :
      (1 : ℝ) / (k : ℝ) ^ (K + 1) ≤
        (1 / (M : ℝ) ^ (K - 1)) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hdiff : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) = 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
      have hinc : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k = (k - 1) + 1 by omega)
      field_simp [hk1_pos.ne', hk_pos.ne']
      linarith
    rw [hdiff]
    have hle1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k - 1 ≤ k by omega)
    have hMle : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show M ≤ k by omega)
    have hpowM : (M : ℝ) ^ (K - 1) ≤ (k : ℝ) ^ (K - 1) :=
      pow_le_pow_left₀ hMpos.le hMle (K - 1)
    have hden : (M : ℝ) ^ (K - 1) * (((k - 1 : ℕ) : ℝ) * (k : ℝ)) ≤ (k : ℝ) ^ (K + 1) := by
      have hkk : ((k - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hle1 hk_pos.le
      calc
        (M : ℝ) ^ (K - 1) * (((k - 1 : ℕ) : ℝ) * (k : ℝ))
          ≤ (k : ℝ) ^ (K - 1) * (k : ℝ) ^ 2 := mul_le_mul hpowM hkk (by positivity) (by positivity)
        _ = (k : ℝ) ^ (K - 1 + 2) := (pow_add _ _ _).symm
        _ = (k : ℝ) ^ (K + 1) := by congr 1; omega
    calc
      (1 : ℝ) / (k : ℝ) ^ (K + 1)
        ≤ 1 / ((M : ℝ) ^ (K - 1) * (((k - 1 : ℕ) : ℝ) * (k : ℝ))) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ = (1 / (M : ℝ) ^ (K - 1)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
          field_simp [hMpos.ne', hk1_pos.ne', hk_pos.ne']
  by_cases hNM : N ≤ M + 1
  · have hzero : (∑ k ∈ range N, if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hklt : k < N := mem_range.mp hk
      split_ifs with hgt
      · omega
      · rfl
    rw [hzero]; positivity
  · have hsplit : (∑ k ∈ range N, if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) =
        ∑ k ∈ Finset.Icc (M + 1) (N - 1), (1 : ℝ) / (k : ℝ) ^ (K + 1) := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext k; simp only [mem_filter, mem_range, mem_Icc]; omega
    rw [hsplit]
    have htele : ∀ n : ℕ, M ≤ n →
        (∑ k ∈ Finset.Icc (M + 1) n, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ))) =
          1 / (M : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have hempty : Finset.Icc (M + 1) M = ∅ := by
          ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [hempty, sum_empty, sub_self]
      | succ m hm ih =>
        have hIcc : Finset.Icc (M + 1) (m + 1) = insert (m + 1) (Finset.Icc (M + 1) m) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih]
        simp only [Nat.add_sub_cancel]; ring
    calc
      (∑ k ∈ Finset.Icc (M + 1) (N - 1), (1 : ℝ) / (k : ℝ) ^ (K + 1))
        ≤ ∑ k ∈ Finset.Icc (M + 1) (N - 1),
            (1 / (M : ℝ) ^ (K - 1)) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
          sum_le_sum fun k hk => hterm k (by have := (mem_Icc.mp hk).1; omega)
      _ = (1 / (M : ℝ) ^ (K - 1)) *
            ∑ k ∈ Finset.Icc (M + 1) (N - 1), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by rw [mul_sum]
      _ = (1 / (M : ℝ) ^ (K - 1)) * (1 / (M : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)) := by
          rw [htele (N - 1) (by omega)]
      _ ≤ (1 / (M : ℝ) ^ (K - 1)) * (1 / (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [show (0 : ℝ) ≤ 1 / ((N - 1 : ℕ) : ℝ) by positivity]
      _ = 1 / (M : ℝ) ^ K := by
          rw [one_div_mul_one_div, ← pow_succ]; congr 2; omega



theorem poisson_ap_bump_trunc_deg (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L → ∀ (M : ℕ), 1 ≤ M →
      ‖(∑' m : ℤ, SwitchSqrt.bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤
        C * ((d : ℝ) / ((M : ℝ) * L)) ^ K := by
  obtain ⟨CK, hCK, hdec⟩ := SwitchSqrt.bumpHat_decay (K + 1)
  refine ⟨2 * CK, by positivity, ?_⟩
  intro d hd a R₀ L hL M hM
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [SwitchSqrt.poisson_ap_bump d hd a R₀ L hL]
  let f (h : ℤ) : ℂ :=
    SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
      SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))
  have hf_bd : ∀ h : ℤ, h ≠ 0 →
      ‖f h‖ ≤ CK * ((d : ℝ) / L) ^ (K + 1) * (1 / (h.natAbs : ℝ) ^ (K + 1)) := by
    intro h hh
    dsimp only [f]
    rw [norm_mul, SwitchSqrt.norm_eC, mul_one]
    have h1 := hdec ((h : ℝ) * L / (d : ℝ))
    have habs : |(h : ℝ) * L / (d : ℝ)| = (h.natAbs : ℝ) * (L / (d : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hdpos, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]
      ring
    have hpos_h : (0 : ℝ) < (h.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hh
    have hden_le : ((h.natAbs : ℝ) * (L / (d : ℝ))) ^ (K + 1) ≤
        (1 + |(h : ℝ) * L / (d : ℝ)|) ^ (K + 1) := by
      rw [habs]
      exact pow_le_pow_left₀ (by positivity) (by linarith) (K + 1)
    calc
      ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖
        ≤ CK / (1 + |(h : ℝ) * L / (d : ℝ)|) ^ (K + 1) := h1
      _ ≤ CK / ((h.natAbs : ℝ) * (L / (d : ℝ))) ^ (K + 1) :=
          div_le_div_of_nonneg_left hCK.le (by positivity) hden_le
      _ = CK * ((d : ℝ) / L) ^ (K + 1) * (1 / (h.natAbs : ℝ) ^ (K + 1)) := by
          rw [mul_pow, div_pow, div_pow]
          field_simp [hpos_h.ne', hL.ne', hdpos.ne']
  have hKgt : 1 < K + 1 := by omega
  have hnat_sum : Summable (fun n : ℕ => CK * ((d : ℝ) / L) ^ (K + 1) * (1 / (n : ℝ) ^ (K + 1))) :=
    (Real.summable_one_div_nat_pow.mpr hKgt).mul_left _
  have hf_sum : Summable (fun h : ℤ => ‖f h‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_norm_bounded_eventually_nat hnat_sum ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using hf_bd (n : ℤ) (by omega)
    · refine Summable.of_norm_bounded_eventually_nat hnat_sum ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using hf_bd (-(n : ℤ)) (by omega)
  have hf_summable : Summable f := hf_sum.of_norm
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsplit := hf_summable.sum_add_tsum_compl (s := S)
  have hsub : (∑' h : ℤ, f h) - ∑ h ∈ S, f h = ∑' h : {x : ℤ // x ∉ S}, f h := by
    linear_combination -hsplit
  rw [← mul_sub, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  let A_c : ℝ := CK * ((d : ℝ) / L) ^ (K + 1)
  have hA_nonneg : 0 ≤ A_c := by positivity
  have htail_norm : ‖∑' h : {x : ℤ // x ∉ S}, f h‖ ≤ 2 * A_c * (1 / (M : ℝ) ^ K) := by
    have h1 : ‖∑' h : {x : ℤ // x ∉ S}, f h‖ ≤ ∑' h : {x : ℤ // x ∉ S}, ‖f h‖ :=
      norm_tsum_le_tsum_norm (hf_sum.subtype (· ∉ S))
    have h2 : (∑' h : {x : ℤ // x ∉ S}, ‖f h‖) = ∑' h : ℤ, if h ∉ S then ‖f h‖ else 0 := by
      have ht : (∑' h : {x : ℤ // x ∉ S}, ‖f h‖) = ∑' h : ℤ, Set.indicator {x : ℤ | x ∉ S} (fun h : ℤ => ‖f h‖) h :=
        tsum_subtype {x : ℤ | x ∉ S} (fun h : ℤ => ‖f h‖)
      rw [ht]
      refine tsum_congr fun h => ?_
      by_cases hh : h ∈ S <;> simp [Set.indicator, hh]
    have hsum_ind : Summable (fun h : ℤ => if h ∉ S then ‖f h‖ else 0) :=
      Summable.of_nonneg_of_le
        (fun h => by by_cases hh : h ∈ S <;> simp [hh, norm_nonneg])
        (fun h => by by_cases hh : h ∈ S <;> simp [hh, norm_nonneg]) hf_sum
    have hpos_sum : Summable (fun n : ℕ => if (n : ℤ) ∉ S then ‖f (n : ℤ)‖ else 0) :=
      hsum_ind.comp_injective Nat.cast_injective
    have hneg_sum : Summable (fun n : ℕ => if (-((n : ℤ) + 1)) ∉ S then ‖f (-((n : ℤ) + 1))‖ else 0) :=
      hsum_ind.comp_injective (fun a b hab => by omega)
    have hsplit_z := tsum_of_nat_of_neg_add_one
      (f := fun h : ℤ => if h ∉ S then ‖f h‖ else 0) hpos_sum hneg_sum
    have hsum_ref : Summable (fun k : ℕ => A_c * (if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0)) :=
      (Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact le_rfl; positivity])
        (Real.summable_one_div_nat_pow.mpr hKgt)).mul_left A_c
    have hpos_le : (∑' n : ℕ, if (n : ℤ) ∉ S then ‖f (n : ℤ)‖ else 0) ≤ A_c * (1 / (M : ℝ) ^ K) := by
      have hpw : ∀ n : ℕ, (if (n : ℤ) ∉ S then ‖f (n : ℤ)‖ else 0) ≤
          A_c * (if M < n then (1 : ℝ) / (n : ℝ) ^ (K + 1) else 0) := by
        intro n
        by_cases hgt : M < n
        · have hnot : (n : ℤ) ∉ S := by simp [S]; omega
          simp only [hgt, hnot, ↓reduceIte]
          simpa [A_c] using hf_bd (n : ℤ) (by omega)
        · have hmem : (n : ℤ) ∈ S := by simp [S]; omega
          simp [hgt, hmem]
      calc
        (∑' n : ℕ, if (n : ℤ) ∉ S then ‖f (n : ℤ)‖ else 0)
          ≤ ∑' n : ℕ, A_c * (if M < n then (1 : ℝ) / (n : ℝ) ^ (K + 1) else 0) :=
            hpos_sum.tsum_le_tsum hpw hsum_ref
        _ = A_c * ∑' n : ℕ, (if M < n then (1 : ℝ) / (n : ℝ) ^ (K + 1) else 0) := tsum_mul_left
        _ ≤ A_c * (1 / (M : ℝ) ^ K) := mul_le_mul_of_nonneg_left (tsum_inv_pow_tail K M hK hM) hA_nonneg
    have hneg_le : (∑' n : ℕ, if (-((n : ℤ) + 1)) ∉ S then ‖f (-((n : ℤ) + 1))‖ else 0) ≤
        A_c * (1 / (M : ℝ) ^ K) := by
      have hshift : Summable (fun n : ℕ => A_c * (if M < n + 1 then (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (K + 1) else 0)) :=
        (summable_nat_add_iff 1).mpr hsum_ref
      have hpw : ∀ n : ℕ, (if (-((n : ℤ) + 1)) ∉ S then ‖f (-((n : ℤ) + 1))‖ else 0) ≤
          A_c * (if M < n + 1 then (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (K + 1) else 0) := by
        intro n
        by_cases hgt : M < n + 1
        · have hnot : (-((n : ℤ) + 1)) ∉ S := by simp [S]; omega
          simp only [hgt, hnot, ↓reduceIte]
          have habs : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
          have h := hf_bd (-((n : ℤ) + 1)) (by omega)
          rw [habs] at h
          exact h
        · have hmem : (-((n : ℤ) + 1)) ∈ S := by simp [S]; omega
          have hnot_f : ¬ ((-((n : ℤ) + 1)) ∉ S) := not_not.mpr hmem
          simp only [hgt, hnot_f, ↓reduceIte, mul_zero, le_rfl]
      have htsum_shift : (∑' n : ℕ, A_c * (if M < n + 1 then (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (K + 1) else 0)) =
          ∑' k : ℕ, A_c * (if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) := by
        rw [hsum_ref.tsum_eq_zero_add]
        simp
      calc
        (∑' n : ℕ, if (-((n : ℤ) + 1)) ∉ S then ‖f (-((n : ℤ) + 1))‖ else 0)
          ≤ ∑' n : ℕ, A_c * (if M < n + 1 then (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (K + 1) else 0) :=
            hneg_sum.tsum_le_tsum hpw hshift
        _ = ∑' k : ℕ, A_c * (if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) := htsum_shift
        _ = A_c * ∑' k : ℕ, (if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) := tsum_mul_left
        _ ≤ A_c * (1 / (M : ℝ) ^ K) := mul_le_mul_of_nonneg_left (tsum_inv_pow_tail K M hK hM) hA_nonneg
    linarith [h1, h2, hsplit_z, hpos_le, hneg_le]
  calc
    (L / (d : ℝ)) * ‖∑' h : {x : ℤ // x ∉ S}, f h‖
      ≤ (L / (d : ℝ)) * (2 * A_c * (1 / (M : ℝ) ^ K)) :=
        mul_le_mul_of_nonneg_left htail_norm (by positivity)
    _ = 2 * CK * ((d : ℝ) / ((M : ℝ) * L)) ^ K := by
        dsimp only [A_c]
        rw [pow_succ, div_pow, div_pow, mul_pow]
        field_simp [hdpos.ne', hL.ne', hMpos.ne']



lemma poisson_ap_bump_zero_err :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L →
      ‖(∑' m : ℤ, SwitchSqrt.bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖ ≤ C := by
  obtain ⟨C_tr, hC_tr, htrunc⟩ := poisson_ap_bump_trunc_deg 1 le_rfl
  obtain ⟨C₁, hC₁, hdec1⟩ := SwitchSqrt.bumpHat_decay 1
  obtain ⟨C_l1, hC_l1, hl1⟩ := exists_bumpHat_poisson_l1_const
  obtain ⟨c₀, hc₀1, hc₀2, hbh0⟩ := SwitchSqrt.bumpHat_zero_real
  refine ⟨max (C_tr + 2 * C₁) (2 * C_l1 + 2), by positivity, ?_⟩
  intro d hd a R₀ L hL
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hLd : L ≤ (d : ℝ)
  · rw [SwitchSqrt.poisson_ap_bump d hd a R₀ L hL]
    obtain ⟨hsum_hat, hbound_l1⟩ := hl1 hL hdpos
    have hsum_term : Summable (fun h : ℤ =>
        ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖) :=
      hsum_hat.congr fun h => by rw [norm_mul, SwitchSqrt.norm_eC, mul_one]
    have hnorm_sum : ‖((L / (d : ℝ) : ℝ) : ℂ) *
        ∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤ 2 * C_l1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        (L / (d : ℝ)) * ‖∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖
          ≤ (L / (d : ℝ)) * ∑' h : ℤ, ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_term) (by positivity)
        _ = (L / (d : ℝ)) * ∑' h : ℤ, ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖ :=
            congrArg ((L / (d : ℝ)) * ·) (tsum_congr fun h => by rw [norm_mul, SwitchSqrt.norm_eC, mul_one])
        _ ≤ C_l1 * (L / (d : ℝ) + 1) := hbound_l1
        _ ≤ 2 * C_l1 := by
            have hle1 : L / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr hLd
            nlinarith
    have hnorm_0 : ‖((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hbh0,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hle1 : L / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr hLd
      nlinarith
    calc
      ‖((L / (d : ℝ) : ℝ) : ℂ) *
          (∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))) -
          ((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖
        ≤ ‖((L / (d : ℝ) : ℝ) : ℂ) *
            ∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ +
          ‖((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖ := norm_sub_le _ _
      _ ≤ 2 * C_l1 + 2 := by linarith
      _ ≤ max (C_tr + 2 * C₁) (2 * C_l1 + 2) := le_max_right _ _
  · have hdltL : (d : ℝ) < L := lt_of_not_ge hLd
    have ht1 := htrunc d hd a R₀ L hL 1 le_rfl
    have hset : Finset.Icc (-(1 : ℤ)) (1 : ℤ) = {-1, 0, 1} := by decide
    have hsum1 :
        (∑ h ∈ Finset.Icc (-(1 : ℤ)) (1 : ℤ),
          SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))) =
        SwitchSqrt.bumpHat 0 +
          (SwitchSqrt.bumpHat ((-(1 : ℤ) : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC (((-(1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ)) +
          SwitchSqrt.bumpHat (((1 : ℤ) : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC ((((1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))) := by
      rw [hset]
      simp only [mem_insert, mem_singleton, sum_insert, sum_singleton,
        show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide,
        or_self, not_false_eq_true, Int.cast_zero, zero_mul, zero_div, SwitchSqrt.eC_zero, mul_one]
      ring
    have hpm (s : ℝ) (hs : |s| = 1) :
        (L / (d : ℝ)) * ‖SwitchSqrt.bumpHat (s * L / (d : ℝ)) *
          SwitchSqrt.eC ((s * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤ C₁ := by
      rw [norm_mul, SwitchSqrt.norm_eC, mul_one]
      have h1 := hdec1 (s * L / (d : ℝ))
      have habs : |s * L / (d : ℝ)| = L / (d : ℝ) := by
        rw [abs_div, abs_mul, hs, one_mul, abs_of_pos hL, abs_of_pos hdpos]
      rw [habs, pow_one] at h1
      calc
        (L / (d : ℝ)) * ‖SwitchSqrt.bumpHat (s * L / (d : ℝ))‖
          ≤ (L / (d : ℝ)) * (C₁ / (1 + L / (d : ℝ))) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C₁ * ((L / (d : ℝ)) / (1 + L / (d : ℝ))) := by ring
        _ ≤ C₁ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hC₁.le
            rw [div_le_one (by positivity)]; linarith
        _ = C₁ := mul_one C₁
    have htail_le : C_tr * ((d : ℝ) / ((1 : ℕ) * L)) ^ 1 ≤ C_tr := by
      simp only [Nat.cast_one, one_mul, pow_one]
      have hle1 : (d : ℝ) / L ≤ 1 := (div_le_one hL).mpr hdltL.le
      nlinarith
    let S := ∑' m : ℤ, SwitchSqrt.bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)
    let T1 := ((L / (d : ℝ) : ℝ) : ℂ) *
      (SwitchSqrt.bumpHat ((-(1 : ℤ) : ℝ) * L / (d : ℝ)) *
        SwitchSqrt.eC (((-(1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ)) +
      SwitchSqrt.bumpHat (((1 : ℤ) : ℝ) * L / (d : ℝ)) *
        SwitchSqrt.eC ((((1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ)))
    have hdecomp : S - ((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0 =
        (S - ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(1 : ℤ)) (1 : ℤ),
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))) + T1 := by
      rw [hsum1]; dsimp only [S, T1]; ring
    have hT1 : ‖T1‖ ≤ 2 * C₁ := by
      dsimp only [T1]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        (L / (d : ℝ)) * ‖SwitchSqrt.bumpHat ((-(1 : ℤ) : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC (((-(1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ)) +
          SwitchSqrt.bumpHat (((1 : ℤ) : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC ((((1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖
          ≤ (L / (d : ℝ)) * (‖SwitchSqrt.bumpHat ((-(1 : ℤ) : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((-(1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ +
            ‖SwitchSqrt.bumpHat (((1 : ℤ) : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC ((((1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = (L / (d : ℝ)) * ‖SwitchSqrt.bumpHat ((-(1 : ℤ) : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((-(1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ +
            (L / (d : ℝ)) * ‖SwitchSqrt.bumpHat (((1 : ℤ) : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC ((((1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ := mul_add _ _ _
        _ ≤ C₁ + C₁ := add_le_add (hpm (-1) (by norm_num)) (hpm 1 (by norm_num))
        _ = 2 * C₁ := by ring
    calc
      ‖S - ((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖
        ≤ ‖S - ((L / (d : ℝ) : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc (-(1 : ℤ)) (1 : ℤ),
              SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
                SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ + ‖T1‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ ≤ C_tr + 2 * C₁ := add_le_add (ht1.trans htail_le) hT1
      _ ≤ max (C_tr + 2 * C₁) (2 * C_l1 + 2) := le_max_left _ _




def bumpMass : ℝ := ∫ u : ℝ, SwitchSqrt.bumpFun u

lemma bumpHat_zero_eq_bumpMass : SwitchSqrt.bumpHat 0 = (bumpMass : ℂ) := by
  have hint : Integrable SwitchSqrt.bumpFun :=
    SwitchSqrt.bumpFun_contDiff.continuous.integrable_of_hasCompactSupport
      SwitchSqrt.bumpFun_hasCompactSupport
  unfold SwitchSqrt.bumpHat bumpMass
  rw [SwitchSqrt.fourier_real_eq_eC]
  have h1 : (∫ u : ℝ, SwitchSqrt.eC (-(u * 0)) * SwitchSqrt.bumpC u) =
      ∫ u : ℝ, Complex.ofRealCLM (SwitchSqrt.bumpFun u) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp [SwitchSqrt.eC_zero, SwitchSqrt.bumpC]
  rw [h1, Complex.ofRealCLM.integral_comp_comm hint]
  rfl

lemma bumpMass_bounds : 1 ≤ bumpMass ∧ bumpMass ≤ 2 := by
  obtain ⟨c₀, h1, h2, heq⟩ := SwitchSqrt.bumpHat_zero_real
  have hcm : bumpMass = c₀ :=
    Complex.ofReal_injective (bumpHat_zero_eq_bumpMass.symm.trans heq)
  rw [hcm]
  exact ⟨h1, h2⟩

lemma bumpMass_pos : 0 < bumpMass := by linarith [bumpMass_bounds.1]



def trapBump (A B Δ t : ℝ) : ℝ :=
  (1 / (Δ * bumpMass)) * ∫ s in (A - 2 * Δ)..(B + 2 * Δ),
    SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ)


def trapBumpC (A B Δ t : ℝ) : ℂ := (trapBump A B Δ t : ℂ)


def shiftBumpHat (r Δ ξ : ℝ) : ℂ :=
  SwitchSqrt.eC (-(r * ξ)) * SwitchSqrt.bumpHat (Δ * ξ)



def trapHat (A B Δ ξ : ℝ) : ℂ :=
  ((1 / bumpMass : ℝ) : ℂ) *
    ∫ s in (A - 2 * Δ)..(B + 2 * Δ), shiftBumpHat (s - 3 * Δ / 2) Δ ξ

lemma trapBumpC_eq_integral (A B Δ t : ℝ) :
    trapBumpC A B Δ t =
      ((1 / (Δ * bumpMass) : ℝ) : ℂ) *
        ∫ s in (A - 2 * Δ)..(B + 2 * Δ),
          SwitchSqrt.bumpC ((t - (s - 3 * Δ / 2)) / Δ) := by
  unfold trapBumpC trapBump SwitchSqrt.bumpC
  rw [Complex.ofReal_mul]
  refine congrArg (((1 / (Δ * bumpMass) : ℝ) : ℂ) * ·) ?_
  symm
  exact intervalIntegral.integral_ofReal

lemma trapHat_zero (A B Δ : ℝ) :
    trapHat A B Δ 0 = (((B - A + 4 * Δ : ℝ) : ℂ)) := by
  unfold trapHat shiftBumpHat
  simp only [mul_zero, neg_zero, SwitchSqrt.eC_zero, one_mul, intervalIntegral.integral_const,
    Complex.real_smul, bumpHat_zero_eq_bumpMass]
  have hbm : (bumpMass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr bumpMass_pos.ne'
  push_cast
  field_simp [hbm]
  ring

private lemma trapBump_integral_subst (A B Δ t : ℝ) (hΔ : 0 < Δ) :
    (∫ s in (A - 2 * Δ)..(B + 2 * Δ), SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ)) =
    Δ * ∫ u in ((t - B - Δ / 2) / Δ)..((t - A + 7 * Δ / 2) / Δ), SwitchSqrt.bumpFun u := by
  have hc : -(1 / Δ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := SwitchSqrt.bumpFun) (a := A - 2 * Δ) (b := B + 2 * Δ)
    (c := -(1 / Δ)) (d := (t + 3 * Δ / 2) / Δ) hc
  have heq : (fun s : ℝ => SwitchSqrt.bumpFun (-(1 / Δ) * s + (t + 3 * Δ / 2) / Δ)) =
      (fun s : ℝ => SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ)) := by
    ext s; congr 1; field_simp [hΔ.ne']; ring
  rw [heq] at hsub
  rw [hsub, intervalIntegral.integral_symm]
  have ha : -(1 / Δ) * (B + 2 * Δ) + (t + 3 * Δ / 2) / Δ = (t - B - Δ / 2) / Δ := by
    field_simp [hΔ.ne']; ring
  have hb : -(1 / Δ) * (A - 2 * Δ) + (t + 3 * Δ / 2) / Δ = (t - A + 7 * Δ / 2) / Δ := by
    field_simp [hΔ.ne']; ring
  rw [ha, hb]
  simp only [smul_eq_mul]
  field_simp [hΔ.ne']

lemma trapBump_nonneg {A B Δ : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (t : ℝ) :
    0 ≤ trapBump A B Δ t := by
  unfold trapBump
  have hbm := bumpMass_pos
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg (by linarith) fun s _ => SwitchSqrt.bumpFun_nonneg _

lemma trapBump_le_one {A B Δ : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (t : ℝ) :
    trapBump A B Δ t ≤ 1 := by
  unfold trapBump
  rw [trapBump_integral_subst A B Δ t hΔ]
  have hint : Integrable SwitchSqrt.bumpFun :=
    SwitchSqrt.bumpFun_contDiff.continuous.integrable_of_hasCompactSupport
      SwitchSqrt.bumpFun_hasCompactSupport
  have hlo : (t - B - Δ / 2) / Δ ≤ (t - A + 7 * Δ / 2) / Δ :=
    div_le_div_of_nonneg_right (by linarith) hΔ.le
  have hle : (∫ u in ((t - B - Δ / 2) / Δ)..((t - A + 7 * Δ / 2) / Δ), SwitchSqrt.bumpFun u) ≤
      bumpMass := by
    rw [intervalIntegral.integral_of_le hlo]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall SwitchSqrt.bumpFun_nonneg)
  have hbm := bumpMass_pos
  calc
    (1 / (Δ * bumpMass)) * (Δ * ∫ u in ((t - B - Δ / 2) / Δ)..((t - A + 7 * Δ / 2) / Δ),
        SwitchSqrt.bumpFun u)
      ≤ (1 / (Δ * bumpMass)) * (Δ * bumpMass) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hΔ.le) (by positivity)
    _ = 1 := by field_simp [hΔ.ne', hbm.ne']

lemma trapBump_eq_one {A B Δ t : ℝ} (hΔ : 0 < Δ) (htA : A ≤ t) (htB : t ≤ B) :
    trapBump A B Δ t = 1 := by
  unfold trapBump
  rw [trapBump_integral_subst A B Δ t hΔ]
  have hlo : (t - B - Δ / 2) / Δ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hΔ (by norm_num : (0 : ℝ) < 2)]; linarith
  have hhi : 5 / 2 ≤ (t - A + 7 * Δ / 2) / Δ := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hΔ]; linarith
  have hle : (t - B - Δ / 2) / Δ ≤ (t - A + 7 * Δ / 2) / Δ := by linarith
  have heq : (∫ u in ((t - B - Δ / 2) / Δ)..((t - A + 7 * Δ / 2) / Δ), SwitchSqrt.bumpFun u) =
      bumpMass := by
    rw [intervalIntegral.integral_of_le hle]
    unfold bumpMass
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with h1 | h2
    · exact SwitchSqrt.bumpFun_eq_zero_of_le (h1.trans hlo)
    · exact SwitchSqrt.bumpFun_eq_zero_of_ge (hhi.trans h2.le)
  rw [heq]
  have hbm := bumpMass_pos
  field_simp [hΔ.ne', hbm.ne']

lemma trapBump_eq_zero_of_le {A B Δ t : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (ht : t ≤ A - 3 * Δ) :
    trapBump A B Δ t = 0 := by
  unfold trapBump
  have hzero : ∀ s ∈ Set.uIcc (A - 2 * Δ) (B + 2 * Δ),
      SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ) = 0 := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    apply SwitchSqrt.bumpFun_eq_zero_of_le
    rw [div_le_div_iff₀ hΔ (by norm_num : (0 : ℝ) < 2)]
    linarith [hs.1]
  have hint0 : (∫ s in (A - 2 * Δ)..(B + 2 * Δ), SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ)) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => hzero s hs).trans
      intervalIntegral.integral_zero
  rw [hint0, mul_zero]

lemma trapBump_eq_zero_of_ge {A B Δ t : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (ht : B + 3 * Δ ≤ t) :
    trapBump A B Δ t = 0 := by
  unfold trapBump
  have hzero : ∀ s ∈ Set.uIcc (A - 2 * Δ) (B + 2 * Δ),
      SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ) = 0 := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    apply SwitchSqrt.bumpFun_eq_zero_of_ge
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hΔ]
    linarith [hs.2]
  have hint0 : (∫ s in (A - 2 * Δ)..(B + 2 * Δ), SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ)) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => hzero s hs).trans
      intervalIntegral.integral_zero
  rw [hint0, mul_zero]



theorem trapBump_poisson_ap_trunc (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q r N : ℕ), 1 ≤ q → r < q →
        ∀ (A B Δ : ℝ), 0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) →
          ∀ (M : ℕ), 1 ≤ M →
            ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), trapBumpC A B Δ (n : ℝ)) -
              ((1 / (q : ℝ) : ℝ) : ℂ) *
                ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                  trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
                    SwitchSqrt.eC (((h : ℝ) * (r : ℝ)) / (q : ℝ))‖ ≤
              C * ((B - A + 4 * Δ) / Δ) * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K := by
  obtain ⟨CK, hCK, htrunc⟩ := poisson_ap_bump_trunc_deg K hK
  refine ⟨CK, hCK, ?_⟩
  intro q r N hq hr A B Δ hΔ hA4 hAB hBN M hM
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hbm := bumpMass_pos
  have hbm1 : 1 ≤ bumpMass := bumpMass_bounds.1
  have hab_le : A - 2 * Δ ≤ B + 2 * Δ := by linarith
  let F_lhs (s : ℝ) : ℂ :=
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r),
      SwitchSqrt.bumpC (((n : ℝ) - (s - 3 * Δ / 2)) / Δ)
  let F_rhs (s : ℝ) : ℂ :=
    ((Δ / (q : ℝ) : ℝ) : ℂ) *
      ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        SwitchSqrt.bumpHat ((h : ℝ) * Δ / (q : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * ((r : ℝ) - (s - 3 * Δ / 2))) / (q : ℝ))
  have hcont_lhs : Continuous F_lhs :=
    continuous_sum_finset _ _ fun n _ => SwitchSqrt.bumpC_contDiff.continuous.comp (by fun_prop)
  have hcont_rhs : Continuous F_rhs :=
    continuous_const.mul (continuous_sum_finset _ _ fun h _ =>
      continuous_const.mul (by unfold SwitchSqrt.eC; fun_prop))
  have hlhs_eq :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), trapBumpC A B Δ (n : ℝ)) =
      ((1 / (Δ * bumpMass) : ℝ) : ℂ) * ∫ s in (A - 2 * Δ)..(B + 2 * Δ), F_lhs s := by
    simp_rw [trapBumpC_eq_integral]
    rw [← mul_sum]
    refine congrArg (((1 / (Δ * bumpMass) : ℝ) : ℂ) * ·) ?_
    exact (integral_sum_finset _ _ _ _ fun n _ =>
      (SwitchSqrt.bumpC_contDiff.continuous.comp (by fun_prop)).intervalIntegrable _ _).symm
  have hrhs_eq :
      ((1 / (q : ℝ) : ℝ) : ℂ) *
        (∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * (r : ℝ)) / (q : ℝ))) =
      ((1 / (Δ * bumpMass) : ℝ) : ℂ) * ∫ s in (A - 2 * Δ)..(B + 2 * Δ), F_rhs s := by
    have hF_pull : (∫ s in (A - 2 * Δ)..(B + 2 * Δ), F_rhs s) =
        ((Δ / (q : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∫ s in (A - 2 * Δ)..(B + 2 * Δ),
              SwitchSqrt.bumpHat ((h : ℝ) * Δ / (q : ℝ)) *
                SwitchSqrt.eC (((h : ℝ) * ((r : ℝ) - (s - 3 * Δ / 2))) / (q : ℝ)) := by
      dsimp only [F_rhs]
      rw [intervalIntegral.integral_const_mul]
      refine congrArg (((Δ / (q : ℝ) : ℝ) : ℂ) * ·) ?_
      refine integral_sum_finset _ _ _ _ fun h _ => ?_
      have hc : Continuous (fun s : ℝ => SwitchSqrt.bumpHat ((h : ℝ) * Δ / (q : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * ((r : ℝ) - (s - 3 * Δ / 2))) / (q : ℝ))) :=
        continuous_const.mul (by unfold SwitchSqrt.eC; fun_prop)
      exact hc.intervalIntegrable _ _
    rw [hF_pull, ← mul_assoc]
    have hcoeff : ((1 / (Δ * bumpMass) : ℝ) : ℂ) * ((Δ / (q : ℝ) : ℝ) : ℂ) =
        ((1 / (q : ℝ) : ℝ) : ℂ) * ((1 / bumpMass : ℝ) : ℂ) := by
      push_cast
      have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
      have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqpos.ne'
      have hbmc : (bumpMass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbm.ne'
      field_simp [hΔc, hqc, hbmc]
    rw [hcoeff, mul_assoc]
    refine congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·) ?_
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    unfold trapHat shiftBumpHat
    rw [mul_assoc]
    refine congrArg (((1 / bumpMass : ℝ) : ℂ) * ·) ?_
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hec : SwitchSqrt.eC (((h : ℝ) * ((r : ℝ) - (s - 3 * Δ / 2))) / (q : ℝ)) =
        SwitchSqrt.eC (-((s - 3 * Δ / 2) * ((h : ℝ) / (q : ℝ)))) *
          SwitchSqrt.eC (((h : ℝ) * (r : ℝ)) / (q : ℝ)) := by
      rw [← SwitchSqrt.eC_add]; congr 1; ring
    have harg : Δ * ((h : ℝ) / (q : ℝ)) = (h : ℝ) * Δ / (q : ℝ) := by ring
    rw [hec, harg]; ring
  rw [hlhs_eq, hrhs_eq, ← mul_sub, ← intervalIntegral.integral_sub
    (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpw : ∀ s ∈ Set.Icc (A - 2 * Δ) (B + 2 * Δ),
      ‖F_lhs s - F_rhs s‖ ≤ CK * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K := by
    intro s hs
    have hR0_nn : 0 ≤ s - 3 * Δ / 2 := by linarith [hs.1]
    have hR0_N : (s - 3 * Δ / 2) + 3 * Δ ≤ (N : ℝ) := by linarith [hs.2]
    have heq_tsum := SwitchSqrt.finset_ap_bump_eq_tsum q r N hq hr (s - 3 * Δ / 2) Δ hR0_nn hΔ hR0_N
    have hcast_r : ((r : ℕ) : ℝ) = ((r : ℤ) : ℝ) := by norm_cast
    dsimp only [F_lhs, F_rhs]
    rw [heq_tsum]
    simp_rw [hcast_r]
    exact htrunc q hq (r : ℤ) (s - 3 * Δ / 2) Δ hΔ M hM
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := A - 2 * Δ) (b := B + 2 * Δ) (C := CK * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K)
    (fun s hs => hpw s (by rw [Set.uIoc_of_le hab_le] at hs; exact ⟨hs.1.le, hs.2⟩))
  have hlen : |(B + 2 * Δ) - (A - 2 * Δ)| = B - A + 4 * Δ := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [hlen] at hint_bd
  calc
    (1 / (Δ * bumpMass)) * ‖∫ s in (A - 2 * Δ)..(B + 2 * Δ), (F_lhs s - F_rhs s)‖
      ≤ (1 / (Δ * bumpMass)) * (CK * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K * (B - A + 4 * Δ)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ ≤ (1 / Δ) * (CK * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K * (B - A + 4 * Δ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact one_div_le_one_div_of_le hΔ (by nlinarith)
    _ = CK * ((B - A + 4 * Δ) / Δ) * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K := by ring


lemma trapBump_ap_zero_err :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q r N : ℕ), 1 ≤ q → r < q →
        ∀ (A B Δ : ℝ), 0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) →
          ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), trapBumpC A B Δ (n : ℝ)) -
            (((B - A + 4 * Δ) / (q : ℝ) : ℝ) : ℂ)‖ ≤
            C * ((B - A + 4 * Δ) / Δ) := by
  obtain ⟨C₀, hC₀, herr⟩ := poisson_ap_bump_zero_err
  refine ⟨C₀, hC₀, ?_⟩
  intro q r N hq hr A B Δ hΔ hA4 hAB hBN
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hbm := bumpMass_pos
  have hbm1 : 1 ≤ bumpMass := bumpMass_bounds.1
  have hab_le : A - 2 * Δ ≤ B + 2 * Δ := by linarith
  let F_lhs (s : ℝ) : ℂ :=
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r),
      SwitchSqrt.bumpC (((n : ℝ) - (s - 3 * Δ / 2)) / Δ)
  let c_rhs : ℂ := ((Δ / (q : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0
  have hcont_lhs : Continuous F_lhs :=
    continuous_sum_finset _ _ fun n _ => SwitchSqrt.bumpC_contDiff.continuous.comp (by fun_prop)
  have hlhs_eq :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), trapBumpC A B Δ (n : ℝ)) =
      ((1 / (Δ * bumpMass) : ℝ) : ℂ) * ∫ s in (A - 2 * Δ)..(B + 2 * Δ), F_lhs s := by
    simp_rw [trapBumpC_eq_integral]
    rw [← mul_sum]
    refine congrArg (((1 / (Δ * bumpMass) : ℝ) : ℂ) * ·) ?_
    exact (integral_sum_finset _ _ _ _ fun n _ =>
      (SwitchSqrt.bumpC_contDiff.continuous.comp (by fun_prop)).intervalIntegrable _ _).symm
  have hrhs_eq :
      (((B - A + 4 * Δ) / (q : ℝ) : ℝ) : ℂ) =
      ((1 / (Δ * bumpMass) : ℝ) : ℂ) * ∫ _s in (A - 2 * Δ)..(B + 2 * Δ), c_rhs := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
    dsimp only [c_rhs]
    rw [bumpHat_zero_eq_bumpMass]
    have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqpos.ne'
    have hbmc : (bumpMass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbm.ne'
    push_cast
    field_simp [hΔc, hqc, hbmc]
    ring
  rw [hlhs_eq, hrhs_eq, ← mul_sub, ← intervalIntegral.integral_sub
    (hcont_lhs.intervalIntegrable _ _) (intervalIntegrable_const)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpw : ∀ s ∈ Set.Icc (A - 2 * Δ) (B + 2 * Δ), ‖F_lhs s - c_rhs‖ ≤ C₀ := by
    intro s hs
    have hR0_nn : 0 ≤ s - 3 * Δ / 2 := by linarith [hs.1]
    have hR0_N : (s - 3 * Δ / 2) + 3 * Δ ≤ (N : ℝ) := by linarith [hs.2]
    have heq_tsum := SwitchSqrt.finset_ap_bump_eq_tsum q r N hq hr (s - 3 * Δ / 2) Δ hR0_nn hΔ hR0_N
    have hcast_r : ((r : ℕ) : ℝ) = ((r : ℤ) : ℝ) := by norm_cast
    dsimp only [F_lhs, c_rhs]
    rw [heq_tsum]
    simp_rw [hcast_r]
    exact herr q hq (r : ℤ) (s - 3 * Δ / 2) Δ hΔ
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := A - 2 * Δ) (b := B + 2 * Δ) (C := C₀)
    (fun s hs => hpw s (by rw [Set.uIoc_of_le hab_le] at hs; exact ⟨hs.1.le, hs.2⟩))
  have hlen : |(B + 2 * Δ) - (A - 2 * Δ)| = B - A + 4 * Δ := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [hlen] at hint_bd
  calc
    (1 / (Δ * bumpMass)) * ‖∫ s in (A - 2 * Δ)..(B + 2 * Δ), (F_lhs s - c_rhs)‖
      ≤ (1 / (Δ * bumpMass)) * (C₀ * (B - A + 4 * Δ)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ ≤ (1 / Δ) * (C₀ * (B - A + 4 * Δ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact one_div_le_one_div_of_le hΔ (by nlinarith)
    _ = C₀ * ((B - A + 4 * Δ) / Δ) := by ring


lemma sum_divisors_moebius_div_eq_totient_div {q : ℕ} (hq : 1 ≤ q) :
    (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
      (Nat.totient q : ℝ) / (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  let phi : ArithmeticFunction ℤ := ⟨fun n => (Nat.totient n : ℤ), by simp⟩
  have hzeta_phi : (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * phi =
      (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [phi]
    · rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun x y =>
        (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x * phi y)]
      have hsum : (∑ d ∈ n.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d) * phi d) =
          ∑ d ∈ n.divisors, (Nat.totient d : ℤ) := by
        refine sum_congr rfl fun d hd => ?_
        have hdvd := (Nat.mem_divisors.mp hd).1
        have hnd0 : n / d ≠ 0 := by
          intro hz; have hm := Nat.mul_div_cancel' hdvd; rw [hz, mul_zero] at hm; exact hn0 hm.symm
        simp [phi, ArithmeticFunction.zeta_apply, hnd0]
      rw [hsum]
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply]
      exact_mod_cast Nat.sum_totient n
  have hphi : phi = ArithmeticFunction.moebius * (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
    calc
      phi = 1 * phi := (one_mul _).symm
      _ = (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) * phi := by
          rw [ArithmeticFunction.moebius_mul_coe_zeta]
      _ = ArithmeticFunction.moebius * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * phi) :=
          mul_assoc _ _ _
      _ = ArithmeticFunction.moebius * (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
          rw [hzeta_phi]
  have hid : (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℤ) * ((q / d : ℕ) : ℤ)) =
      (Nat.totient q : ℤ) := by
    have hval := congrArg (fun f : ArithmeticFunction ℤ => f q) hphi
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y =>
      ArithmeticFunction.moebius x * (ArithmeticFunction.id : ArithmeticFunction ℤ) y)] at hval
    simpa [phi] using hval.symm
  have hidR : (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((q / d : ℕ) : ℝ)) =
      (Nat.totient q : ℝ) := by
    have hcast := congrArg (Int.cast : ℤ → ℝ) hid
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast
  rw [eq_div_iff hqr, sum_mul, ← hidR]
  refine sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hdvd (by omega))
  have hmul_eq : (d : ℝ) * ((q / d : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
  field_simp [hdpos.ne']
  linarith [congrArg ((ArithmeticFunction.moebius d : ℝ) * ·) hmul_eq]


theorem trapBump_coprime_sum :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q N : ℕ), 1 ≤ q →
        ∀ (A B Δ : ℝ), 0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) →
          ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q), trapBumpC A B Δ (n : ℝ)) -
            (((Nat.totient q : ℝ) / (q : ℝ) * (B - A + 4 * Δ) : ℝ) : ℂ)‖ ≤
            C * (q.divisors.card : ℝ) * ((B - A + 4 * Δ) / Δ) := by
  obtain ⟨C₀, hC₀, herr⟩ := trapBump_ap_zero_err
  refine ⟨C₀, hC₀, ?_⟩
  intro q N hq A B Δ hΔ hA4 hAB hBN
  have hrewrite :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q), trapBumpC A B Δ (n : ℝ)) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % d = 0), trapBumpC A B Δ (n : ℝ) := by
    rw [sum_filter]
    have h1 : (∑ n ∈ Finset.Icc 1 N, if Nat.Coprime n q then trapBumpC A B Δ (n : ℝ) else 0) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors,
          if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * trapBumpC A B Δ (n : ℝ) else 0 := by
      refine sum_congr rfl fun n _ => ?_
      have hite : (if Nat.Coprime n q then trapBumpC A B Δ (n : ℝ) else 0) =
          (if Nat.Coprime n q then (1 : ℂ) else 0) * trapBumpC A B Δ (n : ℝ) := by
        split_ifs <;> ring
      rw [hite, moebius_coprime_indicator n q hq, sum_mul]
      refine sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [h1, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_filter, mul_sum]
    refine sum_congr ?_ fun _ _ => rfl
    ext n; simp only [mem_filter, Nat.dvd_iff_mod_eq_zero]
  have hmain :
      (((Nat.totient q : ℝ) / (q : ℝ) * (B - A + 4 * Δ) : ℝ) : ℂ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (((B - A + 4 * Δ) / (d : ℝ) : ℝ) : ℂ) := by
    have hR : (Nat.totient q : ℝ) / (q : ℝ) * (B - A + 4 * Δ) =
        ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((B - A + 4 * Δ) / (d : ℝ)) := by
      rw [← sum_divisors_moebius_div_eq_totient_div hq, sum_mul]
      refine sum_congr rfl fun d _ => by ring
    exact_mod_cast hR
  rw [hrewrite, hmain, ← sum_sub_distrib]
  calc
    ‖∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℂ) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % d = 0), trapBumpC A B Δ (n : ℝ)) -
      (ArithmeticFunction.moebius d : ℂ) * (((B - A + 4 * Δ) / (d : ℝ) : ℝ) : ℂ))‖
      ≤ ∑ d ∈ q.divisors, ‖(ArithmeticFunction.moebius d : ℂ) *
          ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % d = 0), trapBumpC A B Δ (n : ℝ)) -
            (((B - A + 4 * Δ) / (d : ℝ) : ℝ) : ℂ))‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine sum_congr rfl fun d _ => by rw [← mul_sub]
    _ ≤ ∑ _d ∈ q.divisors, C₀ * ((B - A + 4 * Δ) / Δ) := by
        refine sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
        rw [norm_mul]
        calc
          ‖(ArithmeticFunction.moebius d : ℂ)‖ *
              ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % d = 0), trapBumpC A B Δ (n : ℝ)) -
                (((B - A + 4 * Δ) / (d : ℝ) : ℝ) : ℂ)‖
            ≤ 1 * (C₀ * ((B - A + 4 * Δ) / Δ)) :=
              mul_le_mul (norm_moebius_le_one d) (herr d 0 N hd1 hd1 A B Δ hΔ hA4 hAB hBN)
                (norm_nonneg _) zero_le_one
          _ = C₀ * ((B - A + 4 * Δ) / Δ) := one_mul _
    _ = C₀ * (q.divisors.card : ℝ) * ((B - A + 4 * Δ) / Δ) := by
        rw [sum_const, nsmul_eq_mul]; ring


lemma norm_ramanujanSum_le_gcd {q : ℕ} [NeZero q] (b : ZMod q) :
    ‖ramanujanSum b‖ ≤ (Nat.gcd b.val q : ℝ) := by
  have hq : 1 ≤ q := NeZero.pos q
  have hmob : ramanujanSum b =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ k ∈ range (q / d), eZMod (b * ((d * k : ℕ) : ZMod q)) := by
    unfold ramanujanSum
    have hunit_eq : (∑ u : (ZMod q)ˣ, eZMod (b * (u : ZMod q))) =
        ∑ n ∈ (range q).filter (fun n => Nat.Coprime n q), eZMod (b * (n : ZMod q)) := by
      refine Finset.sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
      · intro u _
        refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩
        exact (ZMod.isUnit_iff_coprime _ q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      · intro u₁ _ u₂ _ h
        apply Units.ext
        rw [← ZMod.natCast_zmod_val (u₁ : ZMod q), ← ZMod.natCast_zmod_val (u₂ : ZMod q), h]
      · intro n hn
        obtain ⟨hlt, hc⟩ := mem_filter.mp hn
        refine ⟨ZMod.unitOfCoprime n hc, mem_univ _, ?_⟩
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hlt)]
      · intro u _
        rw [ZMod.natCast_zmod_val]
    rw [hunit_eq, sum_filter]
    have hmob_n (n : ℕ) :
        (if Nat.Coprime n q then eZMod (b * (n : ZMod q)) else 0) =
        ∑ d ∈ q.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * eZMod (b * (n : ZMod q)) else 0 := by
      have hite : (if Nat.Coprime n q then eZMod (b * (n : ZMod q)) else 0) =
          (if Nat.Coprime n q then (1 : ℂ) else 0) * eZMod (b * (n : ZMod q)) := by
        split_ifs <;> ring
      rw [hite, moebius_coprime_indicator n q hq, sum_mul]
      refine sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [sum_congr rfl fun n _ => hmob_n n, sum_comm]
    refine sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    rw [← sum_filter, mul_sum]
    refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hlt, hdn⟩ := mem_filter.mp hn
      rw [mem_range] at hlt ⊢
      exact (Nat.div_lt_iff_lt_mul hdpos).mpr (by rwa [Nat.div_mul_cancel hdvd])
    · intro n₁ h₁ n₂ h₂ heq
      rw [← Nat.mul_div_cancel' (mem_filter.mp h₁).2, ← Nat.mul_div_cancel' (mem_filter.mp h₂).2, heq]
    · intro k hk
      rw [mem_range] at hk
      refine ⟨d * k, mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right d k⟩, Nat.mul_div_cancel_left k hdpos⟩
      calc d * k < d * (q / d) := Nat.mul_lt_mul_of_pos_left hk hdpos
        _ = q := Nat.mul_div_cancel' hdvd
    · intro n hn
      rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
  have hinner (d : ℕ) (hd : d ∈ q.divisors) :
      (∑ k ∈ range (q / d), eZMod (b * ((d * k : ℕ) : ZMod q))) =
      if (q / d) ∣ b.val then ((q / d : ℕ) : ℂ) else 0 := by
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hmul_eq : d * (q / d) = q := Nat.mul_div_cancel' hdvd
    have hstep (k : ℕ) : eZMod (b * ((d * k : ℕ) : ZMod q)) = (eZMod (b * (d : ZMod q))) ^ k := by
      induction k with
      | zero => simp
      | succ m ih =>
        have harg : b * ((d * (m + 1) : ℕ) : ZMod q) = b * ((d * m : ℕ) : ZMod q) + b * (d : ZMod q) := by
          push_cast; ring
        rw [harg, eZMod_add, ih, pow_succ]
    simp_rw [hstep]
    have hez_eq : eZMod (b * (d : ZMod q)) = SwitchSqrt.eC (((b.val * d : ℕ) : ℝ) / (q : ℝ)) := by
      have hbd : b * (d : ZMod q) = (((b.val * d : ℕ) : ℤ) : ZMod q) := by
        rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [hbd, ← eC_div_eq_eZMod, Int.cast_natCast]
    by_cases hdiv : (q / d) ∣ b.val
    · simp only [hdiv, ↓reduceIte]
      have h1 : eZMod (b * (d : ZMod q)) = 1 := by
        rw [hez_eq]
        obtain ⟨t, ht⟩ := hdiv
        have hmul_t : ((b.val * d : ℕ) : ℝ) / (q : ℝ) = (t : ℝ) := by
          have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hnat : b.val * d = q * t := by
            calc b.val * d = ((q / d) * t) * d := by rw [ht]
              _ = (d * (q / d)) * t := by ring
              _ = q * t := by rw [hmul_eq]
          rw [div_eq_iff hqR]
          exact_mod_cast (hnat.trans (mul_comm q t))
        rw [hmul_t]
        unfold SwitchSqrt.eC
        have harg : (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) =
            (t : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
      simp [h1]
    · simp only [hdiv, ↓reduceIte]
      set ζ : ℂ := eZMod (b * (d : ZMod q))
      have hζ_ne1 : ζ ≠ 1 := by
        intro heq
        rw [show ζ = SwitchSqrt.eC (((b.val * d : ℕ) : ℝ) / (q : ℝ)) from hez_eq] at heq
        unfold SwitchSqrt.eC at heq
        rw [Complex.exp_eq_one_iff] at heq
        obtain ⟨n, hn⟩ := heq
        have hreal : ((b.val * d : ℕ) : ℝ) / (q : ℝ) = (n : ℝ) := by
          have h1 : ((2 * Real.pi * (((b.val * d : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I =
              ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast at hn ⊢; linear_combination hn
          have h2 : ((2 * Real.pi * (((b.val * d : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) =
              ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) := mul_right_cancel₀ Complex.I_ne_zero h1
          have h3 : 2 * Real.pi * (((b.val * d : ℕ) : ℝ) / (q : ℝ)) = 2 * Real.pi * (n : ℝ) :=
            Complex.ofReal_injective h2
          exact mul_left_cancel₀ (by positivity [Real.pi_pos]) h3
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmul_z : ((b.val * d : ℕ) : ℤ) = (q : ℤ) * n := by
          have hmul_r : ((b.val * d : ℕ) : ℝ) = (q : ℝ) * (n : ℝ) := by
            have := (div_eq_iff hqR).mp hreal; linarith
          exact_mod_cast hmul_r
        have hnn : 0 ≤ n := by
          by_contra hlt; push Not at hlt
          have : (q : ℤ) * n < 0 := mul_neg_of_pos_of_neg (by omega) hlt
          omega
        lift n to ℕ using hnn
        have hnat : b.val * d = q * n := by exact_mod_cast hmul_z
        have hnat2 : b.val * d = ((q / d) * n) * d := by
          calc b.val * d = q * n := hnat
            _ = (d * (q / d)) * n := by rw [hmul_eq]
            _ = ((q / d) * n) * d := by ring
        exact hdiv ⟨n, Nat.eq_of_mul_eq_mul_right hdpos hnat2⟩
      have hζ_pow : ζ ^ (q / d) = 1 := by
        rw [← hstep (q / d), hmul_eq, ZMod.natCast_self, mul_zero, eZMod_zero]
      rw [geom_sum_eq hζ_ne1 (q / d), hζ_pow, sub_self, zero_div]
  rw [hmob, sum_congr rfl fun d hd => by rw [hinner d hd]]
  let g : ℕ := Nat.gcd b.val q
  let q' : ℕ := q / g
  have hg_dvd : g ∣ q := Nat.gcd_dvd_right b.val q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b.val (by omega)
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg_pos
  have hgq' : g * q' = q := Nat.mul_div_cancel' hg_dvd
  let P : ℕ := ∏ p ∈ g.primeFactors.filter (fun p => ¬ p ∣ q'), p
  have hP_dvd_g : P ∣ g :=
    (Finset.prod_dvd_prod_of_subset _ g.primeFactors id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd g)
  have hP_pos : 0 < P := Nat.pos_of_dvd_of_pos hP_dvd_g hg_pos
  have hP_sqfree : Squarefree P := by
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert p s hps ih =>
        intro hT
        rw [prod_insert hps]
        have hp := hT p (mem_insert_self _ _)
        have hs : ∀ r ∈ s, r.Prime := fun r hr => hT r (mem_insert_of_mem hr)
        have hcop : Nat.Coprime p (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
          (Nat.coprime_primes hp (hs r hr)).mpr fun h => hps (h ▸ hr)
        exact (Nat.squarefree_mul hcop).mpr ⟨(Nat.prime_iff.mp hp).irreducible.squarefree, ih hs⟩
    exact haux _ fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hP_cop : Nat.Coprime P q' := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    obtain ⟨hpf, hndvd⟩ := mem_filter.mp hp
    exact (Nat.prime_of_mem_primeFactors hpf).coprime_iff_not_dvd.mpr hndvd
  have hsum_eq :
      (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (if q / d ∣ b.val then ((q / d : ℕ) : ℂ) else 0)) =
      (ArithmeticFunction.moebius q' : ℂ) *
        ∑ h ∈ P.divisors, (ArithmeticFunction.moebius h : ℂ) * ((g / h : ℕ) : ℂ) := by
    have hfilt_eq :
        (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (if q / d ∣ b.val then ((q / d : ℕ) : ℂ) else 0)) =
        ∑ d ∈ q.divisors.filter (fun d => q' ∣ d ∧ Nat.Coprime (d / q') q' ∧ Squarefree (d / q')),
          (ArithmeticFunction.moebius q' : ℂ) *
            ((ArithmeticFunction.moebius (d / q') : ℂ) * ((q / d : ℕ) : ℂ)) := by
      rw [← sum_filter_add_sum_filter_not q.divisors
        (fun d => q' ∣ d ∧ Nat.Coprime (d / q') q' ∧ Squarefree (d / q'))]
      have hzero_rest :
          (∑ d ∈ q.divisors.filter (fun d => ¬ (q' ∣ d ∧ Nat.Coprime (d / q') q' ∧ Squarefree (d / q'))),
            (ArithmeticFunction.moebius d : ℂ) *
              (if q / d ∣ b.val then ((q / d : ℕ) : ℂ) else 0)) = 0 := by
        refine sum_eq_zero fun d hd => ?_
        obtain ⟨hdq, hnot⟩ := mem_filter.mp hd
        have hdvd := (Nat.mem_divisors.mp hdq).1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        by_cases hdiv : q / d ∣ b.val
        · simp only [hdiv, ↓reduceIte]
          have hqd_g : q / d ∣ g := Nat.dvd_gcd hdiv (Nat.div_dvd_of_dvd hdvd)
          have hq'_d : q' ∣ d := by
            obtain ⟨t, ht⟩ := hqd_g
            refine ⟨t, ?_⟩
            have h1 : (q / d) * d = (q / d) * (q' * t) := by
              calc (q / d) * d = q := Nat.div_mul_cancel hdvd
                _ = g * q' := hgq'.symm
                _ = ((q / d) * t) * q' := by rw [ht]
                _ = (q / d) * (q' * t) := by ring
            exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos) h1
          have hnsq : ¬ Squarefree d := by
            intro hsq
            apply hnot
            refine ⟨hq'_d, ?_, hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hq'_d)⟩
            have hd_eq : q' * (d / q') = d := Nat.mul_div_cancel' hq'_d
            rw [← hd_eq] at hsq
            exact (Nat.squarefree_mul_iff.mp hsq).1.symm
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
        · simp only [hdiv, ↓reduceIte, mul_zero]
      rw [hzero_rest, add_zero]
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hdq, hq'_d, hcop, _⟩ := mem_filter.mp hd
      have hdvd := (Nat.mem_divisors.mp hdq).1
      have hqd_g : q / d ∣ g := by
        obtain ⟨h, hh⟩ := hq'_d
        refine ⟨h, ?_⟩
        have h1 : q' * (q / d * h) = q' * g := by
          calc q' * (q / d * h) = (q' * h) * (q / d) := by ring
            _ = d * (q / d) := by rw [← hh]
            _ = q := Nat.mul_div_cancel' hdvd
            _ = q' * g := by rw [mul_comm, hgq']
        exact (Nat.eq_of_mul_eq_mul_left hq'_pos h1).symm
      have hqd_b : q / d ∣ b.val := hqd_g.trans (Nat.gcd_dvd_left b.val q)
      simp only [hqd_b, ↓reduceIte]
      have hmu_mul : ArithmeticFunction.moebius d =
          ArithmeticFunction.moebius q' * ArithmeticFunction.moebius (d / q') := by
        conv_lhs => rw [← Nat.mul_div_cancel' hq'_d]
        exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.symm
      rw [hmu_mul, Int.cast_mul, mul_assoc]
    rw [hfilt_eq, mul_sum]
    refine Finset.sum_bij (fun d _ => d / q') ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdq, hq'_d, hcop, hsq⟩ := mem_filter.mp hd
      have hdvd := (Nat.mem_divisors.mp hdq).1
      have hh_dvd_g : d / q' ∣ g := by
        obtain ⟨k, hk⟩ := hdvd
        have h1 : q' * ((d / q') * k) = q' * g := by
          calc q' * ((d / q') * k) = (q' * (d / q')) * k := by ring
            _ = d * k := by rw [Nat.mul_div_cancel' hq'_d]
            _ = q := hk.symm
            _ = q' * g := by rw [mul_comm, hgq']
        exact ⟨k, (Nat.eq_of_mul_eq_mul_left hq'_pos h1).symm⟩
      refine Nat.mem_divisors.mpr ⟨?_, hP_pos.ne'⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpd.trans hh_dvd_g, hg_pos.ne'⟩, ?_⟩
      intro hpq'
      have h1 : p ∣ Nat.gcd (d / q') q' := Nat.dvd_gcd hpd hpq'
      rw [hcop.gcd_eq_one] at h1
      exact hpr.ne_one (Nat.dvd_one.mp h1)
    · intro d₁ h₁ d₂ h₂ heq
      rw [← Nat.mul_div_cancel' (mem_filter.mp h₁).2.1, ← Nat.mul_div_cancel' (mem_filter.mp h₂).2.1, heq]
    · intro h hh
      have hhP := (Nat.mem_divisors.mp hh).1
      have hhg : h ∣ g := hhP.trans hP_dvd_g
      have hcop : Nat.Coprime h q' := hP_cop.coprime_dvd_left hhP
      have hsq : Squarefree h := hP_sqfree.squarefree_of_dvd hhP
      refine ⟨q' * h, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩,
        dvd_mul_right q' h, by rwa [Nat.mul_div_cancel_left h hq'_pos],
        by rwa [Nat.mul_div_cancel_left h hq'_pos]⟩, Nat.mul_div_cancel_left h hq'_pos⟩
      rw [← hgq', mul_comm g q']
      exact mul_dvd_mul_left q' hhg
    · intro d hd
      obtain ⟨_, hq'_d, _, _⟩ := mem_filter.mp hd
      have hqdiv : q / d = g / (d / q') := by
        have h1 : d = q' * (d / q') := (Nat.mul_div_cancel' hq'_d).symm
        conv_lhs => rw [h1, ← hgq', mul_comm g q']
        exact Nat.mul_div_mul_left g (d / q') hq'_pos
      rw [hqdiv]
  rw [hsum_eq, norm_mul]
  have hcount :
      (∑ h ∈ P.divisors, (ArithmeticFunction.moebius h : ℂ) * ((g / h : ℕ) : ℂ)) =
      (((range g).filter (fun k => Nat.Coprime k P)).card : ℂ) := by
    symm
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    simp only [Nat.cast_one]
    rw [sum_congr rfl fun k _ => moebius_coprime_indicator k P hP_pos, sum_comm]
    refine sum_congr rfl fun h hh => ?_
    have hhP := (Nat.mem_divisors.mp hh).1
    have hhg : h ∣ g := hhP.trans hP_dvd_g
    have hhpos : 0 < h := Nat.pos_of_dvd_of_pos hhP hP_pos
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have hcard : ((range g).filter (fun k => h ∣ k)).card = g / h := by
      have hbij : (range g).filter (fun k => h ∣ k) = (range (g / h)).image (fun t => h * t) := by
        ext k
        simp only [mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨hlt, ⟨t, rfl⟩⟩
          refine ⟨t, ?_, rfl⟩
          exact (Nat.mul_lt_mul_left hhpos).mp (by rwa [Nat.mul_div_cancel' hhg])
        · rintro ⟨t, ht, rfl⟩
          exact ⟨(Nat.mul_lt_mul_of_pos_left ht hhpos).trans_le (Nat.mul_div_le g h), dvd_mul_right h t⟩
      rw [hbij, card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hhpos hab), card_range]
    rw [hcard]
  rw [hcount, Complex.norm_natCast]
  have hcard_le : (((range g).filter (fun k => Nat.Coprime k P)).card : ℝ) ≤ (g : ℝ) := by
    exact_mod_cast (card_filter_le (range g) _).trans_eq (card_range g)
  calc
    ‖(ArithmeticFunction.moebius q' : ℂ)‖ * (((range g).filter (fun k => Nat.Coprime k P)).card : ℝ)
      ≤ 1 * (g : ℝ) := mul_le_mul (norm_moebius_le_one q') hcard_le (Nat.cast_nonneg _) zero_le_one
    _ = (g : ℝ) := one_mul _



theorem trapBump_inv_completion (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (b : ZMod q) (N : ℕ),
        ∀ (A B Δ : ℝ), 0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) →
          ∀ (M : ℕ), 1 ≤ M →
            ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q),
                trapBumpC A B Δ (n : ℝ) * eZMod (b * (n : ZMod q)⁻¹)) -
              (((1 / (q : ℝ) : ℝ) : ℂ) * (((B - A + 4 * Δ : ℝ) : ℂ) * ramanujanSum b +
                ∑ h ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun h => h ≠ 0),
                  trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
                    ∑ u : (ZMod q)ˣ, eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) + (h : ZMod q) * (u : ZMod q))))‖ ≤
              C * (q : ℝ) * ((B - A + 4 * Δ) / Δ) * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K := by
  obtain ⟨CK, hCK, hpoiss⟩ := trapBump_poisson_ap_trunc K hK
  refine ⟨CK, hCK, ?_⟩
  intro q _ b N A B Δ hΔ hA4 hAB hBN M hM
  have hq : 1 ≤ q := NeZero.pos q
  have hpart :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q),
          trapBumpC A B Δ (n : ℝ) * eZMod (b * (n : ZMod q)⁻¹)) =
      ∑ u : (ZMod q)ˣ, eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = (u : ZMod q).val),
          trapBumpC A B Δ (n : ℝ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q))
      (t := (Finset.univ : Finset (ZMod q)ˣ))
      (g := fun n => if hc : Nat.Coprime n q then ZMod.unitOfCoprime n hc else 1)
      (fun _ _ => mem_univ _)
      (fun n => trapBumpC A B Δ (n : ℝ) * eZMod (b * (n : ZMod q)⁻¹))
    rw [← hfib]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    have hset : ((Finset.Icc 1 N).filter (fun n => Nat.Coprime n q)).filter
        (fun n => (if hc : Nat.Coprime n q then ZMod.unitOfCoprime n hc else 1) = u) =
        (Finset.Icc 1 N).filter (fun n => n % q = (u : ZMod q).val) := by
      ext n
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hI, hc⟩, heq⟩
        split_ifs at heq
        refine ⟨hI, ?_⟩
        have hval : (n : ZMod q) = (u : ZMod q) := by rw [← heq, ZMod.coe_unitOfCoprime]
        rw [← ZMod.val_natCast (n := q) n, hval]
      · rintro ⟨hI, hmod⟩
        have hcast : (n : ZMod q) = (u : ZMod q) := by
          rw [← ZMod.natCast_zmod_val (u : ZMod q), ← hmod, ZMod.natCast_mod]
        have hc : Nat.Coprime n q := (ZMod.isUnit_iff_coprime n q).mp (hcast ▸ u.isUnit)
        refine ⟨⟨hI, hc⟩, ?_⟩
        split_ifs
        apply Units.ext
        rw [ZMod.coe_unitOfCoprime, hcast]
    rw [hset]
    refine sum_congr rfl fun n hn => ?_
    have hmod : n % q = (u : ZMod q).val := (mem_filter.mp hn).2
    have hcast : (n : ZMod q) = (u : ZMod q) := by
      rw [← ZMod.natCast_zmod_val (u : ZMod q), ← hmod, ZMod.natCast_mod]
    have hinv : (n : ZMod q)⁻¹ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [hcast, ZMod.inv_coe_unit]
    rw [hinv, mul_comm]
  have hmain_eq :
      (((1 / (q : ℝ) : ℝ) : ℂ) * (((B - A + 4 * Δ : ℝ) : ℂ) * ramanujanSum b +
        ∑ h ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun h => h ≠ 0),
          trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
            ∑ u : (ZMod q)ˣ, eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) + (h : ZMod q) * (u : ZMod q)))) =
      ∑ u : (ZMod q)ˣ, eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) *
        (((1 / (q : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((u : ZMod q).val : ℝ)) / (q : ℝ))) := by
    have hsplit_h : ∀ u : (ZMod q)ˣ,
        (∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * ((u : ZMod q).val : ℝ)) / (q : ℝ))) =
        ((B - A + 4 * Δ : ℝ) : ℂ) +
        ∑ h ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun h => h ≠ 0),
          trapHat A B Δ ((h : ℝ) / (q : ℝ)) * eZMod ((h : ZMod q) * (u : ZMod q)) := by
      intro u
      have hdecomp : Finset.Icc (-(M : ℤ)) (M : ℤ) =
          insert 0 ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun h => h ≠ 0)) := by
        ext h; simp only [mem_insert, mem_filter, mem_Icc]; omega
      conv_lhs => rw [hdecomp]
      rw [sum_insert (by simp)]
      simp only [Int.cast_zero, zero_div, zero_mul, SwitchSqrt.eC_zero, mul_one, trapHat_zero]
      refine congrArg (((B - A + 4 * Δ : ℝ) : ℂ) + ·) (sum_congr rfl fun h _ => ?_)
      refine congrArg (trapHat A B Δ ((h : ℝ) / (q : ℝ)) * ·) ?_
      have harg : ((h : ℝ) * ((u : ZMod q).val : ℝ)) / (q : ℝ) =
          (((h * ((u : ZMod q).val : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by push_cast; ring
      rw [harg, eC_div_eq_eZMod]
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp_rw [hsplit_h]
    have hram_inv : ramanujanSum b = ∑ u : (ZMod q)ˣ, eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
      unfold ramanujanSum
      exact (Equiv.sum_comp (Equiv.inv (ZMod q)ˣ) (fun u : (ZMod q)ˣ => eZMod (b * (u : ZMod q)))).symm
    rw [hram_inv]
    have hpull_q :
        (∑ u : (ZMod q)ˣ, eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) *
          (((1 / (q : ℝ) : ℝ) : ℂ) *
            (((B - A + 4 * Δ : ℝ) : ℂ) +
              ∑ h ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun h => h ≠ 0),
                trapHat A B Δ ((h : ℝ) / (q : ℝ)) * eZMod ((h : ZMod q) * (u : ZMod q))))) =
        ((1 / (q : ℝ) : ℝ) : ℂ) *
          ((∑ u : (ZMod q)ˣ, eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) * ((B - A + 4 * Δ : ℝ) : ℂ)) +
            ∑ u : (ZMod q)ˣ, eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) *
              ∑ h ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun h => h ≠ 0),
                trapHat A B Δ ((h : ℝ) / (q : ℝ)) * eZMod ((h : ZMod q) * (u : ZMod q))) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun u _ => by ring
    rw [hpull_q]
    refine congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·) ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [mul_sum]
      refine sum_congr rfl fun u _ => mul_comm _ _
    · simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun h _ => ?_
      rw [eZMod_add]; ring
  rw [hpart, hmain_eq, ← sum_sub_distrib]
  calc
    ‖∑ u : (ZMod q)ˣ, (eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = (u : ZMod q).val), trapBumpC A B Δ (n : ℝ)) -
      eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) *
        (((1 / (q : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((u : ZMod q).val : ℝ)) / (q : ℝ))))‖
      ≤ ∑ u : (ZMod q)ˣ, ‖eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) *
          ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = (u : ZMod q).val), trapBumpC A B Δ (n : ℝ)) -
            (((1 / (q : ℝ) : ℝ) : ℂ) *
              ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
                  SwitchSqrt.eC (((h : ℝ) * ((u : ZMod q).val : ℝ)) / (q : ℝ))))‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine sum_congr rfl fun u _ => by rw [← mul_sub]
    _ ≤ ∑ _u : (ZMod q)ˣ, CK * ((B - A + 4 * Δ) / Δ) * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K := by
        refine sum_le_sum fun u _ => ?_
        rw [norm_mul, norm_eZMod, one_mul]
        exact hpoiss q (u : ZMod q).val N hq (ZMod.val_lt _) A B Δ hΔ hA4 hAB hBN M hM
    _ = ((Fintype.card (ZMod q)ˣ : ℕ) : ℝ) * (CK * ((B - A + 4 * Δ) / Δ) * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (q : ℝ) * (CK * ((B - A + 4 * Δ) / Δ) * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [ZMod.card_units_eq_totient]
        exact_mod_cast Nat.totient_le q
    _ = CK * (q : ℝ) * ((B - A + 4 * Δ) / Δ) * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K := by ring




private lemma shift_mul_C2_bounds {f : ℝ → ℂ} {Mb : ℝ} (hMb : 0 < Mb)
    (hcd_b : ContDiff ℝ 2 f) (hb0 : ∀ ξ, ‖f ξ‖ ≤ Mb) (hb1 : ∀ ξ, ‖deriv f ξ‖ ≤ Mb)
    (hb2 : ∀ ξ, ‖deriv (deriv f) ξ‖ ≤ Mb) (r Δ : ℝ) (hΔ : 0 < Δ) :
    let M : ℝ := (1 + 2 * Real.pi) ^ 2 * Mb
    let g (ξ : ℝ) : ℂ := SwitchSqrt.eC (-(r * ξ)) * f (Δ * ξ)
    ContDiff ℝ 2 g ∧
    (∀ ξ : ℝ, ‖g ξ‖ ≤ M) ∧
    (∀ ξ : ℝ, ‖deriv g ξ‖ ≤ M * (|r| + Δ)) ∧
    (∀ ξ : ℝ, ‖deriv (deriv g) ξ‖ ≤ M * (|r| + Δ) ^ 2) := by
  intro M g
  let α : ℂ := (-(2 * Real.pi * r : ℝ) : ℂ) * Complex.I
  let efun (ξ : ℝ) : ℂ := SwitchSqrt.eC (-(r * ξ))
  let bfun (ξ : ℝ) : ℂ := f (Δ * ξ)
  have he_eq (ξ : ℝ) : efun ξ = Complex.exp (α * Complex.ofRealCLM ξ) := by
    dsimp only [efun, α]; unfold SwitchSqrt.eC; congr 1; simp [Complex.ofRealCLM_apply]; ring
  have hcd_e : ContDiff ℝ 2 efun := by
    have hfn : efun = fun ξ : ℝ => Complex.exp (α * Complex.ofRealCLM ξ) := funext he_eq
    rw [hfn]
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hcd_bf : ContDiff ℝ 2 bfun := hcd_b.comp (contDiff_const.mul contDiff_id)
  have hcd_g : ContDiff ℝ 2 g := hcd_e.mul hcd_bf
  have hd_e (ξ : ℝ) : HasDerivAt efun (α * efun ξ) ξ := by
    have hlin : HasDerivAt (fun x : ℝ => α * Complex.ofRealCLM x) α ξ := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul α
      simpa [Complex.ofRealCLM_apply] using h1
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (α * Complex.ofRealCLM x))
        (Complex.exp (α * Complex.ofRealCLM ξ) * α) ξ := hlin.cexp
    rw [mul_comm (Complex.exp _) α, ← he_eq ξ] at h2
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall he_eq)
  have hcd_b1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hcd_b).2.2
  have hd_b (ξ : ℝ) : HasDerivAt bfun ((Δ : ℂ) * deriv f (Δ * ξ)) ξ := by
    have hdiff : HasDerivAt f (deriv f (Δ * ξ)) (Δ * ξ) :=
      ((hcd_b.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have haff : HasDerivAt (fun x : ℝ => Δ * x) Δ ξ := by
      simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul Δ
    simpa [bfun, Function.comp_def, Complex.real_smul] using hdiff.scomp ξ haff
  have hd_b1 (ξ : ℝ) : HasDerivAt (fun x : ℝ => deriv f (Δ * x))
      ((Δ : ℂ) * deriv (deriv f) (Δ * ξ)) ξ := by
    have hdiff : HasDerivAt (deriv f) (deriv (deriv f) (Δ * ξ)) (Δ * ξ) :=
      ((hcd_b1.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have haff : HasDerivAt (fun x : ℝ => Δ * x) Δ ξ := by
      simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul Δ
    simpa [Function.comp_def, Complex.real_smul] using hdiff.scomp ξ haff
  have hα_norm : ‖α‖ = 2 * Real.pi * |r| := by
    dsimp only [α]
    rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
  have hd1 (ξ : ℝ) : deriv g ξ =
      α * efun ξ * bfun ξ + efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ)) :=
    ((hd_e ξ).mul (hd_b ξ)).deriv
  have hd2 (ξ : ℝ) : deriv (deriv g) ξ =
      α ^ 2 * efun ξ * bfun ξ +
      2 * α * efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ)) +
      efun ξ * ((Δ : ℂ) ^ 2 * deriv (deriv f) (Δ * ξ)) := by
    have hfn : deriv g =
        (fun x => α * (efun x * bfun x)) + (fun x => (Δ : ℂ) * (efun x * deriv f (Δ * x))) := by
      ext x; simp only [Pi.add_apply]; rw [hd1 x]; ring
    rw [hfn]
    have hterm1 : HasDerivAt (fun x => α * (efun x * bfun x))
        (α * (α * efun ξ * bfun ξ + efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ)))) ξ :=
      ((hd_e ξ).mul (hd_b ξ)).const_mul α
    have hterm2 : HasDerivAt (fun x => (Δ : ℂ) * (efun x * deriv f (Δ * x)))
        ((Δ : ℂ) * (α * efun ξ * deriv f (Δ * ξ) +
          efun ξ * ((Δ : ℂ) * deriv (deriv f) (Δ * ξ)))) ξ :=
      ((hd_e ξ).mul (hd_b1 ξ)).const_mul (Δ : ℂ)
    rw [(hterm1.add hterm2).deriv]; ring
  have htri3 : ∀ x y z : ℂ, ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := fun x y z =>
    (norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)
  refine ⟨hcd_g, ?_, ?_, ?_⟩
  · intro ξ
    dsimp only [g]
    rw [norm_mul, SwitchSqrt.norm_eC, one_mul]
    calc ‖f (Δ * ξ)‖ ≤ Mb := hb0 _
      _ ≤ M := by
        dsimp only [M]
        have : (1 : ℝ) ≤ (1 + 2 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]
        nlinarith
  · intro ξ
    rw [hd1 ξ]
    have he1 : ‖efun ξ‖ = 1 := SwitchSqrt.norm_eC _
    calc
      ‖α * efun ξ * bfun ξ + efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ))‖
        ≤ ‖α * efun ξ * bfun ξ‖ + ‖efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ))‖ := norm_add_le _ _
      _ = ‖α‖ * 1 * ‖bfun ξ‖ + 1 * (Δ * ‖deriv f (Δ * ξ)‖) := by
          simp only [norm_mul, he1, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
      _ ≤ (2 * Real.pi * |r|) * Mb + Δ * Mb := by
          rw [hα_norm, mul_one, one_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hb0 _) (by positivity [Real.pi_pos]))
            (mul_le_mul_of_nonneg_left (hb1 _) hΔ.le)
      _ = Mb * (2 * Real.pi * |r| + Δ) := by ring
      _ ≤ M * (|r| + Δ) := by
          dsimp only [M]
          have h1 : (2 * Real.pi : ℝ) ≤ (1 + 2 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]
          have h2 : (1 : ℝ) ≤ (1 + 2 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]
          have hlin : 2 * Real.pi * |r| + Δ ≤ (1 + 2 * Real.pi) ^ 2 * (|r| + Δ) := by
            nlinarith [abs_nonneg r, hΔ.le]
          have := mul_le_mul_of_nonneg_left hlin hMb.le
          linarith
  · intro ξ
    rw [hd2 ξ]
    have he1 : ‖efun ξ‖ = 1 := SwitchSqrt.norm_eC _
    calc
      ‖α ^ 2 * efun ξ * bfun ξ +
          2 * α * efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ)) +
          efun ξ * ((Δ : ℂ) ^ 2 * deriv (deriv f) (Δ * ξ))‖
        ≤ ‖α ^ 2 * efun ξ * bfun ξ‖ +
          ‖2 * α * efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ))‖ +
          ‖efun ξ * ((Δ : ℂ) ^ 2 * deriv (deriv f) (Δ * ξ))‖ := htri3 _ _ _
      _ = ‖α‖ ^ 2 * ‖bfun ξ‖ + 2 * ‖α‖ * Δ * ‖deriv f (Δ * ξ)‖ +
          Δ ^ 2 * ‖deriv (deriv f) (Δ * ξ)‖ := by
          simp only [norm_mul, norm_pow, he1, Complex.norm_real, Real.norm_of_nonneg hΔ.le,
            Complex.norm_ofNat]
          ring
      _ ≤ (2 * Real.pi * |r|) ^ 2 * Mb + 2 * (2 * Real.pi * |r|) * Δ * Mb + Δ ^ 2 * Mb := by
          rw [hα_norm]
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (hb0 _) (by positivity)
          · exact mul_le_mul_of_nonneg_left (hb1 _) (by positivity [Real.pi_pos])
          · exact mul_le_mul_of_nonneg_left (hb2 _) (by positivity)
      _ = Mb * (2 * Real.pi * |r| + Δ) ^ 2 := by ring
      _ ≤ M * (|r| + Δ) ^ 2 := by
          dsimp only [M]
          have hlin : 2 * Real.pi * |r| + Δ ≤ (1 + 2 * Real.pi) * (|r| + Δ) := by
            nlinarith [Real.pi_pos, abs_nonneg r]
          have hsq : (2 * Real.pi * |r| + Δ) ^ 2 ≤ ((1 + 2 * Real.pi) * (|r| + Δ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity [Real.pi_pos]) hlin 2
          calc
            Mb * (2 * Real.pi * |r| + Δ) ^ 2
              ≤ Mb * ((1 + 2 * Real.pi) * (|r| + Δ)) ^ 2 := mul_le_mul_of_nonneg_left hsq hMb.le
            _ = (1 + 2 * Real.pi) ^ 2 * Mb * (|r| + Δ) ^ 2 := by ring


lemma shiftBumpHat_C2_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ (r Δ : ℝ), 0 < Δ →
      ContDiff ℝ 2 (shiftBumpHat r Δ) ∧
      (∀ ξ : ℝ, ‖shiftBumpHat r Δ ξ‖ ≤ M) ∧
      (∀ ξ : ℝ, ‖deriv (shiftBumpHat r Δ) ξ‖ ≤ M * (|r| + Δ)) ∧
      (∀ ξ : ℝ, ‖deriv (deriv (shiftBumpHat r Δ)) ξ‖ ≤ M * (|r| + Δ) ^ 2) := by
  obtain ⟨Mb, hMb, hcd_b, hb0, hb1, hb2⟩ := SwitchSqrt.bumpHat_deriv_bounds
  exact ⟨(1 + 2 * Real.pi) ^ 2 * Mb, by positivity [Real.pi_pos],
    fun r Δ hΔ => shift_mul_C2_bounds hMb hcd_b hb0 hb1 hb2 r Δ hΔ⟩


lemma norm_sub_le_of_norm_deriv_le {w : ℝ → ℂ} {B₁ : ℝ}
    (hcd : ContDiff ℝ 1 w) (hB₁ : ∀ ξ, ‖deriv w ξ‖ ≤ B₁) (x y : ℝ) :
    ‖w x - w y‖ ≤ B₁ * |x - y| := by
  have hftc : w x - w y = ∫ t in y..x, deriv w t := by
    symm
    exact intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (hcd.differentiable (by norm_num)).differentiableAt)
      ((hcd.continuous_deriv (by norm_num)).intervalIntegrable y x)
  rw [hftc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := B₁)
    (fun t _ => hB₁ t)


lemma c2_ratio_mixed_diff_le {w : ℝ → ℂ} {B₁ B₂ c : ℝ}
    (hcd : ContDiff ℝ 2 w) (hB₁ : ∀ ξ, ‖deriv w ξ‖ ≤ B₁) (hB₂ : ∀ ξ, ‖deriv (deriv w) ξ‖ ≤ B₂)
    (hc : 0 ≤ c) {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    ‖(w (c * (h : ℝ) / (q : ℝ)) - w (c * ((h + 1 : ℕ) : ℝ) / (q : ℝ))) -
      (w (c * (h : ℝ) / ((q + 1 : ℕ) : ℝ)) - w (c * ((h + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)))‖ ≤
      B₁ * c / (q : ℝ) ^ 2 + B₂ * c ^ 2 * ((h + 1 : ℕ) : ℝ) / (q : ℝ) ^ 3 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hcd1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hB1_nn : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hB2_nn : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
  have hftc_m : ∀ m : ℕ, 1 ≤ m →
      w (c * ((h + 1 : ℕ) : ℝ) / (m : ℝ)) - w (c * (h : ℝ) / (m : ℝ)) =
      ∫ t in (0 : ℝ)..1, ((c / (m : ℝ) : ℝ) : ℂ) * deriv w (c * ((h : ℝ) + t) / (m : ℝ)) := by
    intro m hm
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => w (c * ((h : ℝ) + s) / (m : ℝ)))
          (((c / (m : ℝ) : ℝ) : ℂ) * deriv w (c * ((h : ℝ) + t) / (m : ℝ))) t := by
      intro t _
      have hdw : HasDerivAt w (deriv w (c * ((h : ℝ) + t) / (m : ℝ))) (c * ((h : ℝ) + t) / (m : ℝ)) :=
        ((hcd.differentiable (by norm_num)).differentiableAt).hasDerivAt
      have haff : HasDerivAt (fun s : ℝ => c * ((h : ℝ) + s) / (m : ℝ)) (c / (m : ℝ)) t := by
        have h1 : HasDerivAt (fun s : ℝ => (h : ℝ) + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add (h : ℝ)
        simpa only [mul_one] using (h1.const_mul c).div_const (m : ℝ)
      simpa [Function.comp_def, Complex.real_smul] using hdw.scomp t haff
    have hint : IntervalIntegrable
        (fun t : ℝ => ((c / (m : ℝ) : ℝ) : ℂ) * deriv w (c * ((h : ℝ) + t) / (m : ℝ))) volume 0 1 :=
      (continuous_const.mul ((hcd.continuous_deriv (by norm_num)).comp (by fun_prop))).intervalIntegrable 0 1
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [hsub]; push_cast; simp only [add_zero]
  have hneg_eq :
      (w (c * (h : ℝ) / (q : ℝ)) - w (c * ((h + 1 : ℕ) : ℝ) / (q : ℝ))) -
      (w (c * (h : ℝ) / ((q + 1 : ℕ) : ℝ)) - w (c * ((h + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ))) =
      -((w (c * ((h + 1 : ℕ) : ℝ) / (q : ℝ)) - w (c * (h : ℝ) / (q : ℝ))) -
        (w (c * ((h + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) - w (c * (h : ℝ) / ((q + 1 : ℕ) : ℝ)))) := by
    ring
  rw [hneg_eq, norm_neg, hftc_m q hq, hftc_m (q + 1) (by omega)]
  have hint_q : IntervalIntegrable
      (fun t : ℝ => ((c / (q : ℝ) : ℝ) : ℂ) * deriv w (c * ((h : ℝ) + t) / (q : ℝ))) volume 0 1 :=
    (continuous_const.mul ((hcd.continuous_deriv (by norm_num)).comp (by fun_prop))).intervalIntegrable 0 1
  have hint_q1 : IntervalIntegrable
      (fun t : ℝ => ((c / ((q + 1 : ℕ) : ℝ) : ℝ) : ℂ) * deriv w (c * ((h : ℝ) + t) / ((q + 1 : ℕ) : ℝ)))
      volume 0 1 :=
    (continuous_const.mul ((hcd.continuous_deriv (by norm_num)).comp (by fun_prop))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hint_q hint_q1]
  have hpw : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖((c / (q : ℝ) : ℝ) : ℂ) * deriv w (c * ((h : ℝ) + t) / (q : ℝ)) -
        ((c / ((q + 1 : ℕ) : ℝ) : ℝ) : ℂ) * deriv w (c * ((h : ℝ) + t) / ((q + 1 : ℕ) : ℝ))‖ ≤
        B₁ * c / (q : ℝ) ^ 2 + B₂ * c ^ 2 * ((h + 1 : ℕ) : ℝ) / (q : ℝ) ^ 3 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hdecomp :
        ((c / (q : ℝ) : ℝ) : ℂ) * deriv w (c * ((h : ℝ) + t) / (q : ℝ)) -
        ((c / ((q + 1 : ℕ) : ℝ) : ℝ) : ℂ) * deriv w (c * ((h : ℝ) + t) / ((q + 1 : ℕ) : ℝ)) =
        (((c / (q : ℝ) - c / ((q + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * deriv w (c * ((h : ℝ) + t) / (q : ℝ)) +
        ((c / ((q + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          (deriv w (c * ((h : ℝ) + t) / (q : ℝ)) - deriv w (c * ((h : ℝ) + t) / ((q + 1 : ℕ) : ℝ))) := by
      push_cast; ring
    rw [hdecomp]
    have hdiff_q : c / (q : ℝ) - c / ((q + 1 : ℕ) : ℝ) = c / ((q : ℝ) * ((q + 1 : ℕ) : ℝ)) := by
      have hinc : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
      field_simp [hqpos.ne', hq1pos.ne']; nlinarith
    have hdiff_le : |c / (q : ℝ) - c / ((q + 1 : ℕ) : ℝ)| ≤ c / (q : ℝ) ^ 2 := by
      rw [hdiff_q, abs_of_nonneg (by positivity)]
      have hden : (q : ℝ) ^ 2 ≤ (q : ℝ) * ((q + 1 : ℕ) : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (by push_cast; linarith) hqpos.le
      exact div_le_div_of_nonneg_left hc (by positivity) hden
    have harg_diff : |c * ((h : ℝ) + t) / (q : ℝ) - c * ((h : ℝ) + t) / ((q + 1 : ℕ) : ℝ)| ≤
        c * ((h + 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 := by
      have hht : 0 ≤ (h : ℝ) + t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) h]
      have hht_le : (h : ℝ) + t ≤ ((h + 1 : ℕ) : ℝ) := by push_cast; linarith [ht.2]
      have hfac : c * ((h : ℝ) + t) / (q : ℝ) - c * ((h : ℝ) + t) / ((q + 1 : ℕ) : ℝ) =
          (c / (q : ℝ) - c / ((q + 1 : ℕ) : ℝ)) * ((h : ℝ) + t) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hht]
      calc
        |c / (q : ℝ) - c / ((q + 1 : ℕ) : ℝ)| * ((h : ℝ) + t)
          ≤ (c / (q : ℝ) ^ 2) * ((h + 1 : ℕ) : ℝ) :=
            mul_le_mul hdiff_le hht_le hht (by positivity)
        _ = c * ((h + 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 := by ring
    have hderiv_sub := norm_sub_le_of_norm_deriv_le hcd1 hB₂
      (c * ((h : ℝ) + t) / (q : ℝ)) (c * ((h : ℝ) + t) / ((q + 1 : ℕ) : ℝ))
    have h1 : ‖(((c / (q : ℝ) - c / ((q + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        deriv w (c * ((h : ℝ) + t) / (q : ℝ))‖ ≤ B₁ * c / (q : ℝ) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |c / (q : ℝ) - c / ((q + 1 : ℕ) : ℝ)| * ‖deriv w (c * ((h : ℝ) + t) / (q : ℝ))‖
          ≤ (c / (q : ℝ) ^ 2) * B₁ := mul_le_mul hdiff_le (hB₁ _) (norm_nonneg _) (by positivity)
        _ = B₁ * c / (q : ℝ) ^ 2 := by ring
    have h2 : ‖((c / ((q + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        (deriv w (c * ((h : ℝ) + t) / (q : ℝ)) - deriv w (c * ((h : ℝ) + t) / ((q + 1 : ℕ) : ℝ)))‖ ≤
        B₂ * c ^ 2 * ((h + 1 : ℕ) : ℝ) / (q : ℝ) ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcq : c / ((q + 1 : ℕ) : ℝ) ≤ c / (q : ℝ) :=
        div_le_div_of_nonneg_left hc hqpos (by push_cast; linarith)
      calc
        (c / ((q + 1 : ℕ) : ℝ)) *
            ‖deriv w (c * ((h : ℝ) + t) / (q : ℝ)) - deriv w (c * ((h : ℝ) + t) / ((q + 1 : ℕ) : ℝ))‖
          ≤ (c / (q : ℝ)) * (B₂ * (c * ((h + 1 : ℕ) : ℝ) / (q : ℝ) ^ 2)) :=
            mul_le_mul hcq (hderiv_sub.trans (mul_le_mul_of_nonneg_left harg_diff hB2_nn))
              (norm_nonneg _) (by positivity)
        _ = B₂ * c ^ 2 * ((h + 1 : ℕ) : ℝ) / (q : ℝ) ^ 3 := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hres := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := B₁ * c / (q : ℝ) ^ 2 + B₂ * c ^ 2 * ((h + 1 : ℕ) : ℝ) / (q : ℝ) ^ 3) hpw
  simpa only [sub_zero, abs_one, mul_one] using hres



def δF (b : ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = b then g b else g n - g (n + 1)


lemma abel_sum_1d_eq {a b : ℕ} (hab : a ≤ b) (g f : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc a b, g n * f n) =
      ∑ m ∈ Finset.Icc a b, δF b g m * (∑ n ∈ Finset.Icc a m, f n) := by
  induction b, hab using Nat.le_induction with
  | base => simp [δF]
  | succ k hk ih =>
    have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext n; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih]
    rw [sum_insert (by simp only [mem_Icc]; omega)]
    have hk_mem : k ∈ Finset.Icc a k := mem_Icc.mpr ⟨hk, le_rfl⟩
    rw [← add_sum_erase _ _ hk_mem]
    symm
    rw [← add_sum_erase _ _ hk_mem]
    have hrest :
        (∑ m ∈ (Finset.Icc a k).erase k, δF (k + 1) g m * ∑ n ∈ Finset.Icc a m, f n) =
        ∑ m ∈ (Finset.Icc a k).erase k, δF k g m * ∑ n ∈ Finset.Icc a m, f n := by
      refine sum_congr rfl fun m hm => ?_
      have hne1 : m ≠ k := (mem_erase.mp hm).1
      have hle : m ≤ k := (mem_Icc.mp (mem_erase.mp hm).2).2
      have hne2 : m ≠ k + 1 := by omega
      simp only [δF, hne1, hne2, ↓reduceIte]
    rw [hrest]
    have hS_succ : (∑ n ∈ Finset.Icc a (k + 1), f n) =
        f (k + 1) + ∑ n ∈ Finset.Icc a k, f n := by
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
    rw [hS_succ]
    simp only [δF, ↓reduceIte, show k ≠ k + 1 by omega]
    ring


private lemma abel_sum_4d_eq {Q₀ Q₁ H₁ H₂ H₃ : ℕ} (hQ : Q₀ ≤ Q₁)
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃)
    (W₁ W₂ W₃ : ℕ → ℕ → ℂ) (A : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ q ∈ Finset.Icc Q₀ Q₁, ∑ h₁ ∈ Finset.Icc 1 H₁, ∑ h₂ ∈ Finset.Icc 1 H₂, ∑ h₃ ∈ Finset.Icc 1 H₃,
        W₁ q h₁ * W₂ q h₂ * W₃ q h₃ * A q h₁ h₂ h₃) =
    ∑ q' ∈ Finset.Icc Q₀ Q₁, ∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
      δF Q₁ (fun q => δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') q' *
        (∑ q ∈ Finset.Icc Q₀ q', ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃',
          A q h₁ h₂ h₃) := by
  have hinner (q : ℕ) :
      (∑ h₁ ∈ Finset.Icc 1 H₁, ∑ h₂ ∈ Finset.Icc 1 H₂, ∑ h₃ ∈ Finset.Icc 1 H₃,
          W₁ q h₁ * W₂ q h₂ * W₃ q h₃ * A q h₁ h₂ h₃) =
      ∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
        (δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') *
          (∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃) := by

    have hs3 (h₁ h₂ : ℕ) :
        (∑ h₃ ∈ Finset.Icc 1 H₃, W₁ q h₁ * W₂ q h₂ * W₃ q h₃ * A q h₁ h₂ h₃) =
        ∑ h₃' ∈ Finset.Icc 1 H₃, W₁ q h₁ * W₂ q h₂ * δF H₃ (W₃ q) h₃' *
          ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃ := by
      have h1 : (∑ h₃ ∈ Finset.Icc 1 H₃, W₁ q h₁ * W₂ q h₂ * W₃ q h₃ * A q h₁ h₂ h₃) =
          (W₁ q h₁ * W₂ q h₂) * ∑ h₃ ∈ Finset.Icc 1 H₃, W₃ q h₃ * A q h₁ h₂ h₃ := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      rw [h1, abel_sum_1d_eq hH₃ (W₃ q), mul_sum]
      refine sum_congr rfl fun _ _ => by ring
    simp_rw [hs3]

    have hs2 (h₁ : ℕ) :
        (∑ h₂ ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
          W₁ q h₁ * W₂ q h₂ * δF H₃ (W₃ q) h₃' * ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃) =
        ∑ h₃' ∈ Finset.Icc 1 H₃, ∑ h₂' ∈ Finset.Icc 1 H₂,
          W₁ q h₁ * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃' *
            ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃ := by
      rw [sum_comm]
      refine sum_congr rfl fun h₃' _ => ?_
      have h1 : (∑ h₂ ∈ Finset.Icc 1 H₂,
            W₁ q h₁ * W₂ q h₂ * δF H₃ (W₃ q) h₃' * ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃) =
          (W₁ q h₁ * δF H₃ (W₃ q) h₃') *
            ∑ h₂ ∈ Finset.Icc 1 H₂, W₂ q h₂ * ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃ := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      rw [h1, abel_sum_1d_eq hH₂ (W₂ q), mul_sum]
      refine sum_congr rfl fun _ _ => by ring
    simp_rw [hs2]

    rw [sum_comm]
    have hs1 :
        (∑ h₃' ∈ Finset.Icc 1 H₃, ∑ h₁ ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂,
          W₁ q h₁ * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃' *
            ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃) =
        ∑ h₃' ∈ Finset.Icc 1 H₃, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₁' ∈ Finset.Icc 1 H₁,
          (δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') *
            ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃ := by
      refine sum_congr rfl fun h₃' _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun h₂' _ => ?_
      have h1 : (∑ h₁ ∈ Finset.Icc 1 H₁,
            W₁ q h₁ * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃' *
              ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃) =
          (δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') *
            ∑ h₁ ∈ Finset.Icc 1 H₁, W₁ q h₁ *
              ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃ := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      rw [h1, abel_sum_1d_eq hH₁ (W₁ q), mul_sum]
      refine sum_congr rfl fun _ _ => by ring
    rw [hs1]

    have hp1 : ∀ h₃',
        (∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₁' ∈ Finset.Icc 1 H₁,
          (δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') *
            ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃) =
        ∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂,
          (δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') *
            ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃ :=
      fun _ => sum_comm
    simp_rw [hp1]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_comm
  simp_rw [hinner]
  rw [sum_comm]
  have hq_step :
      (∑ h₁' ∈ Finset.Icc 1 H₁, ∑ q ∈ Finset.Icc Q₀ Q₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
        (δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') *
          ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃', A q h₁ h₂ h₃) =
      ∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃, ∑ q' ∈ Finset.Icc Q₀ Q₁,
        δF Q₁ (fun q => δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') q' *
          ∑ q ∈ Finset.Icc Q₀ q', ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃',
            A q h₁ h₂ h₃ := by
    refine sum_congr rfl fun h₁' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h₂' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h₃' _ => abel_sum_1d_eq hQ _ _
  rw [hq_step]
  have hm1 : ∀ h₁' h₂',
      (∑ h₃' ∈ Finset.Icc 1 H₃, ∑ q' ∈ Finset.Icc Q₀ Q₁,
        δF Q₁ (fun q => δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') q' *
          ∑ q ∈ Finset.Icc Q₀ q', ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃',
            A q h₁ h₂ h₃) =
      ∑ q' ∈ Finset.Icc Q₀ Q₁, ∑ h₃' ∈ Finset.Icc 1 H₃,
        δF Q₁ (fun q => δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') q' *
          ∑ q ∈ Finset.Icc Q₀ q', ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃',
            A q h₁ h₂ h₃ := fun _ _ => sum_comm
  simp_rw [hm1]
  have hm2 : ∀ h₁',
      (∑ h₂' ∈ Finset.Icc 1 H₂, ∑ q' ∈ Finset.Icc Q₀ Q₁, ∑ h₃' ∈ Finset.Icc 1 H₃,
        δF Q₁ (fun q => δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') q' *
          ∑ q ∈ Finset.Icc Q₀ q', ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃',
            A q h₁ h₂ h₃) =
      ∑ q' ∈ Finset.Icc Q₀ Q₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
        δF Q₁ (fun q => δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') q' *
          ∑ q ∈ Finset.Icc Q₀ q', ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃',
            A q h₁ h₂ h₃ := fun _ => sum_comm
  simp_rw [hm2]
  exact sum_comm


private lemma abel_1d_var_bounds {Q₀ H : ℕ} (hQ₀ : 1 ≤ Q₀) (hH : 1 ≤ H)
    {w : ℝ → ℂ} {c B₀ B₁ B₂ : ℝ} (hc : 0 ≤ c) (hB₀_nn : 0 ≤ B₀) (hB₁_nn : 0 ≤ B₁) (hB₂_nn : 0 ≤ B₂)
    (hcd : ContDiff ℝ 2 w)
    (hw0 : ∀ ξ, ‖w ξ‖ ≤ B₀) (hw1 : ∀ ξ, ‖deriv w ξ‖ ≤ B₁) (hw2 : ∀ ξ, ‖deriv (deriv w) ξ‖ ≤ B₂) :
    let K : ℝ := B₀ + B₁ * c * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) + B₂ * c ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2
    (∀ q : ℕ, Q₀ ≤ q →
      (∑ h' ∈ Finset.Icc 1 H, ‖δF H (fun h => w (c * (h : ℝ) / (q : ℝ))) h'‖) ≤ K) ∧
    (∀ q : ℕ, Q₀ ≤ q →
      (∑ h' ∈ Finset.Icc 1 H,
        ‖δF H (fun h => w (c * (h : ℝ) / (q : ℝ))) h' -
          δF H (fun h => w (c * (h : ℝ) / ((q + 1 : ℕ) : ℝ))) h'‖) ≤
        2 * (Q₀ : ℝ) / (q : ℝ) ^ 2 * K) := by
  intro K
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hcd1 : ContDiff ℝ 1 w := hcd.of_le (by norm_num)
  have hcard_le : (((Finset.Icc 1 H).erase H).card : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by
    have hc_le : ((Finset.Icc 1 H).erase H).card ≤ H + 1 := by
      have := card_erase_le (s := Finset.Icc 1 H) (a := H)
      simp only [Nat.card_Icc] at this; omega
    exact_mod_cast hc_le
  constructor
  · intro q hqQ
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hqge : (Q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqQ
    have hH_mem : H ∈ Finset.Icc 1 H := mem_Icc.mpr ⟨hH, le_rfl⟩
    rw [← add_sum_erase _ _ hH_mem]
    have hbd_H : ‖δF H (fun h => w (c * (h : ℝ) / (q : ℝ))) H‖ ≤ B₀ := by
      simp only [δF, ↓reduceIte]; exact hw0 _
    have hbd_rest :
        (∑ h' ∈ (Finset.Icc 1 H).erase H, ‖δF H (fun h => w (c * (h : ℝ) / (q : ℝ))) h'‖) ≤
        B₁ * c * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) := by
      calc
        (∑ h' ∈ (Finset.Icc 1 H).erase H, ‖δF H (fun h => w (c * (h : ℝ) / (q : ℝ))) h'‖)
          ≤ ∑ _h' ∈ (Finset.Icc 1 H).erase H, (B₁ * c / (Q₀ : ℝ)) := by
            refine sum_le_sum fun h' hh' => ?_
            have hne : h' ≠ H := (mem_erase.mp hh').1
            simp only [δF, hne, ↓reduceIte]
            have hsub := norm_sub_le_of_norm_deriv_le hcd1 hw1
              (c * (h' : ℝ) / (q : ℝ)) (c * ((h' + 1 : ℕ) : ℝ) / (q : ℝ))
            have habs : |c * (h' : ℝ) / (q : ℝ) - c * ((h' + 1 : ℕ) : ℝ) / (q : ℝ)| = c / (q : ℝ) := by
              have heq : c * (h' : ℝ) / (q : ℝ) - c * ((h' + 1 : ℕ) : ℝ) / (q : ℝ) = -(c / (q : ℝ)) := by
                push_cast; ring
              rw [heq, abs_neg, abs_of_nonneg (by positivity)]
            rw [habs] at hsub
            calc
              ‖w (c * (h' : ℝ) / (q : ℝ)) - w (c * ((h' + 1 : ℕ) : ℝ) / (q : ℝ))‖
                ≤ B₁ * (c / (q : ℝ)) := hsub
              _ = B₁ * c / (q : ℝ) := by ring
              _ ≤ B₁ * c / (Q₀ : ℝ) := div_le_div_of_nonneg_left (by positivity) hQ₀_pos hqge
        _ = (((Finset.Icc 1 H).erase H).card : ℝ) * (B₁ * c / (Q₀ : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((H + 1 : ℕ) : ℝ) * (B₁ * c / (Q₀ : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = B₁ * c * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) := by ring
    have hterm2_nn : 0 ≤ B₂ * c ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2 := by positivity
    dsimp only [K]; linarith
  · intro q hqQ
    have hq1 : 1 ≤ q := by omega
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hq1pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have hqge : (Q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqQ
    have hH_mem : H ∈ Finset.Icc 1 H := mem_Icc.mpr ⟨hH, le_rfl⟩
    rw [← add_sum_erase _ _ hH_mem]
    have hbd_H :
        ‖δF H (fun h => w (c * (h : ℝ) / (q : ℝ))) H -
          δF H (fun h => w (c * (h : ℝ) / ((q + 1 : ℕ) : ℝ))) H‖ ≤
        B₁ * c * ((H + 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 := by
      simp only [δF, ↓reduceIte]
      have hsub := norm_sub_le_of_norm_deriv_le hcd1 hw1
        (c * (H : ℝ) / (q : ℝ)) (c * (H : ℝ) / ((q + 1 : ℕ) : ℝ))
      have hdiff : c * (H : ℝ) / (q : ℝ) - c * (H : ℝ) / ((q + 1 : ℕ) : ℝ) =
          c * (H : ℝ) / ((q : ℝ) * ((q + 1 : ℕ) : ℝ)) := by
        have hinc : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
        field_simp [hqpos.ne', hq1pos.ne']; nlinarith
      rw [hdiff, abs_of_nonneg (by positivity)] at hsub
      have hden : (q : ℝ) ^ 2 ≤ (q : ℝ) * ((q + 1 : ℕ) : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (by push_cast; linarith) hqpos.le
      calc
        ‖w (c * (H : ℝ) / (q : ℝ)) - w (c * (H : ℝ) / ((q + 1 : ℕ) : ℝ))‖
          ≤ B₁ * (c * (H : ℝ) / ((q : ℝ) * ((q + 1 : ℕ) : ℝ))) := hsub
        _ ≤ B₁ * (c * ((H + 1 : ℕ) : ℝ) / (q : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hB₁_nn
            refine div_le_div₀ (by positivity) ?_ (by positivity) hden
            exact mul_le_mul_of_nonneg_left (by push_cast; linarith) hc
        _ = B₁ * c * ((H + 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 := by ring
    have hbd_rest :
        (∑ h' ∈ (Finset.Icc 1 H).erase H,
          ‖δF H (fun h => w (c * (h : ℝ) / (q : ℝ))) h' -
            δF H (fun h => w (c * (h : ℝ) / ((q + 1 : ℕ) : ℝ))) h'‖) ≤
        B₁ * c * ((H + 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 +
          B₂ * c ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (q : ℝ) ^ 3 := by
      calc
        (∑ h' ∈ (Finset.Icc 1 H).erase H,
            ‖δF H (fun h => w (c * (h : ℝ) / (q : ℝ))) h' -
              δF H (fun h => w (c * (h : ℝ) / ((q + 1 : ℕ) : ℝ))) h'‖)
          ≤ ∑ _h' ∈ (Finset.Icc 1 H).erase H,
              (B₁ * c / (q : ℝ) ^ 2 + B₂ * c ^ 2 * ((H + 1 : ℕ) : ℝ) / (q : ℝ) ^ 3) := by
            refine sum_le_sum fun h' hh' => ?_
            have hne : h' ≠ H := (mem_erase.mp hh').1
            have hle : h' ≤ H := (mem_Icc.mp (mem_erase.mp hh').2).2
            simp only [δF, hne, ↓reduceIte]
            refine (c2_ratio_mixed_diff_le hcd hw1 hw2 hc hq1 h').trans ?_
            refine add_le_add le_rfl ?_
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show h' + 1 ≤ H + 1 by omega)) (by positivity)
        _ = (((Finset.Icc 1 H).erase H).card : ℝ) *
              (B₁ * c / (q : ℝ) ^ 2 + B₂ * c ^ 2 * ((H + 1 : ℕ) : ℝ) / (q : ℝ) ^ 3) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((H + 1 : ℕ) : ℝ) *
              (B₁ * c / (q : ℝ) ^ 2 + B₂ * c ^ 2 * ((H + 1 : ℕ) : ℝ) / (q : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = B₁ * c * ((H + 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 +
              B₂ * c ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (q : ℝ) ^ 3 := by ring
    have hT1 : B₁ * c * ((H + 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 =
        ((Q₀ : ℝ) / (q : ℝ) ^ 2) * (B₁ * c * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ)) := by
      field_simp [hQ₀_pos.ne', hqpos.ne']
    have hT2 : B₂ * c ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (q : ℝ) ^ 3 ≤
        ((Q₀ : ℝ) / (q : ℝ) ^ 2) * (B₂ * c ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) := by
      have hrhs : ((Q₀ : ℝ) / (q : ℝ) ^ 2) * (B₂ * c ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) =
          B₂ * c ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / ((q : ℝ) ^ 2 * (Q₀ : ℝ)) := by
        field_simp [hQ₀_pos.ne', hqpos.ne']
      rw [hrhs]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have : (q : ℝ) ^ 2 * (Q₀ : ℝ) ≤ (q : ℝ) ^ 2 * (q : ℝ) :=
        mul_le_mul_of_nonneg_left hqge (by positivity)
      linarith [show (q : ℝ) ^ 3 = (q : ℝ) ^ 2 * (q : ℝ) by ring]
    have hExpand : 2 * (Q₀ : ℝ) / (q : ℝ) ^ 2 * K =
        2 * (Q₀ : ℝ) / (q : ℝ) ^ 2 * B₀ +
        2 * (((Q₀ : ℝ) / (q : ℝ) ^ 2) * (B₁ * c * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ))) +
        2 * (((Q₀ : ℝ) / (q : ℝ) ^ 2) * (B₂ * c ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2)) := by
      dsimp only [K]; ring
    have hB0_nn' : 0 ≤ 2 * (Q₀ : ℝ) / (q : ℝ) ^ 2 * B₀ := by positivity
    have hT2_nn : 0 ≤ ((Q₀ : ℝ) / (q : ℝ) ^ 2) * (B₂ * c ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) := by
      positivity
    linarith [hbd_H, hbd_rest, hT1, hT2, hExpand, hB0_nn', hT2_nn]


lemma sum_Icc_inv_sq_le {Q₀ Q₁ : ℕ} (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q₁) :
    (∑ q' ∈ Finset.Icc Q₀ Q₁, (1 : ℝ) / (q' : ℝ) ^ 2) ≤ 2 / (Q₀ : ℝ) := by
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hQ0_mem : Q₀ ∈ Finset.Icc Q₀ Q₁ := mem_Icc.mpr ⟨le_rfl, hQ⟩
  rw [← add_sum_erase _ _ hQ0_mem]
  have hfirst : (1 : ℝ) / (Q₀ : ℝ) ^ 2 ≤ 1 / (Q₀ : ℝ) := by
    have h1 : (Q₀ : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right hQ₀_pos.le (by exact_mod_cast hQ₀)
    exact one_div_le_one_div_of_le hQ₀_pos h1
  have hrest_le : (∑ q' ∈ (Finset.Icc Q₀ Q₁).erase Q₀, (1 : ℝ) / (q' : ℝ) ^ 2) ≤ 1 / (Q₀ : ℝ) := by
    have hEq_Icc : (Finset.Icc Q₀ Q₁).erase Q₀ = Finset.Icc (Q₀ + 1) Q₁ := by
      ext k; simp only [mem_erase, mem_Icc]; omega
    rw [hEq_Icc]
    have htele : ∀ n : ℕ, Q₀ ≤ n →
        (∑ k ∈ Finset.Icc (Q₀ + 1) n, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ))) =
          1 / (Q₀ : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have he : Finset.Icc (Q₀ + 1) Q₀ = ∅ := by ext k; simp
        rw [he, sum_empty, sub_self]
      | succ m hm ih =>
        have hi : Finset.Icc (Q₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (Q₀ + 1) m) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hi, sum_insert (by simp only [mem_Icc]; omega), ih]
        simp only [Nat.add_sub_cancel]; ring
    calc
      (∑ k ∈ Finset.Icc (Q₀ + 1) Q₁, (1 : ℝ) / (k : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.Icc (Q₀ + 1) Q₁, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
          refine sum_le_sum fun k hk => ?_
          have hk1 : Q₀ + 1 ≤ k := (mem_Icc.mp hk).1
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
          have hdiff : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
              1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
            have hinc : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k = (k - 1) + 1 by omega)
            field_simp [hkm1.ne', hkpos.ne']; linarith
          rw [hdiff]
          refine one_div_le_one_div_of_le (by positivity) ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k - 1 ≤ k by omega)) hkpos.le
      _ = 1 / (Q₀ : ℝ) - 1 / (Q₁ : ℝ) := htele Q₁ hQ
      _ ≤ 1 / (Q₀ : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (Q₁ : ℝ) by positivity]
  linarith [show (2 : ℝ) / (Q₀ : ℝ) = 1 / (Q₀ : ℝ) + 1 / (Q₀ : ℝ) by ring]


private lemma abel_4d_weight_sum_le {Q₀ Q₁ H₁ H₂ H₃ : ℕ} (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q₁)
    (U₁ U₂ U₃ : ℕ → ℕ → ℂ) {K₁ K₂ K₃ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hv1 : ∀ q, Q₀ ≤ q → (∑ h₁' ∈ Finset.Icc 1 H₁, ‖U₁ q h₁'‖) ≤ K₁)
    (hv2 : ∀ q, Q₀ ≤ q → (∑ h₂' ∈ Finset.Icc 1 H₂, ‖U₂ q h₂'‖) ≤ K₂)
    (hv3 : ∀ q, Q₀ ≤ q → (∑ h₃' ∈ Finset.Icc 1 H₃, ‖U₃ q h₃'‖) ≤ K₃)
    (hd1 : ∀ q, Q₀ ≤ q → (∑ h₁' ∈ Finset.Icc 1 H₁, ‖U₁ q h₁' - U₁ (q + 1) h₁'‖) ≤ 2 * (Q₀ : ℝ) / (q : ℝ) ^ 2 * K₁)
    (hd2 : ∀ q, Q₀ ≤ q → (∑ h₂' ∈ Finset.Icc 1 H₂, ‖U₂ q h₂' - U₂ (q + 1) h₂'‖) ≤ 2 * (Q₀ : ℝ) / (q : ℝ) ^ 2 * K₂)
    (hd3 : ∀ q, Q₀ ≤ q → (∑ h₃' ∈ Finset.Icc 1 H₃, ‖U₃ q h₃' - U₃ (q + 1) h₃'‖) ≤ 2 * (Q₀ : ℝ) / (q : ℝ) ^ 2 * K₃) :
    (∑ q' ∈ Finset.Icc Q₀ Q₁, ∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
      ‖δF Q₁ (fun q => U₁ q h₁' * U₂ q h₂' * U₃ q h₃') q'‖) ≤
    16 * K₁ * K₂ * K₃ := by
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hQ1_mem : Q₁ ∈ Finset.Icc Q₀ Q₁ := mem_Icc.mpr ⟨hQ, le_rfl⟩
  rw [← add_sum_erase _ _ hQ1_mem]
  have hfac3 : ∀ (f₁ f₂ f₃ : ℕ → ℝ),
      (∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
        f₁ h₁' * f₂ h₂' * f₃ h₃') =
      (∑ h₁' ∈ Finset.Icc 1 H₁, f₁ h₁') * (∑ h₂' ∈ Finset.Icc 1 H₂, f₂ h₂') *
        (∑ h₃' ∈ Finset.Icc 1 H₃, f₃ h₃') := by
    intro f₁ f₂ f₃
    calc
      (∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃, f₁ h₁' * f₂ h₂' * f₃ h₃')
        = ∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, (f₁ h₁' * f₂ h₂') * ∑ h₃' ∈ Finset.Icc 1 H₃, f₃ h₃' := by
          refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
      _ = (∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, f₁ h₁' * f₂ h₂') * ∑ h₃' ∈ Finset.Icc 1 H₃, f₃ h₃' := by
          simp_rw [← sum_mul]
      _ = ((∑ h₁' ∈ Finset.Icc 1 H₁, f₁ h₁') * ∑ h₂' ∈ Finset.Icc 1 H₂, f₂ h₂') * ∑ h₃' ∈ Finset.Icc 1 H₃, f₃ h₃' := by
          refine congrArg (· * _) ?_
          simp_rw [← mul_sum, ← sum_mul]
  have htri3 : ∀ x y z : ℂ, ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := fun x y z =>
    (norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)
  have hbd_Q1 :
      (∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
        ‖δF Q₁ (fun q => U₁ q h₁' * U₂ q h₂' * U₃ q h₃') Q₁‖) ≤ K₁ * K₂ * K₃ := by
    simp only [δF, ↓reduceIte, norm_mul]
    rw [hfac3 (fun h₁' => ‖U₁ Q₁ h₁'‖) (fun h₂' => ‖U₂ Q₁ h₂'‖) (fun h₃' => ‖U₃ Q₁ h₃'‖)]
    exact mul_le_mul (mul_le_mul (hv1 Q₁ hQ) (hv2 Q₁ hQ)
        (sum_nonneg fun _ _ => norm_nonneg _) hK₁)
      (hv3 Q₁ hQ) (sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hK₁ hK₂)
  have hq_each : ∀ q' ∈ (Finset.Icc Q₀ Q₁).erase Q₁,
      (∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
        ‖δF Q₁ (fun q => U₁ q h₁' * U₂ q h₂' * U₃ q h₃') q'‖) ≤
      6 * ((Q₀ : ℝ) / (q' : ℝ) ^ 2) * (K₁ * K₂ * K₃) := by
    intro q' hq'
    have hne : q' ≠ Q₁ := (mem_erase.mp hq').1
    have hqQ : Q₀ ≤ q' := (mem_Icc.mp (mem_erase.mp hq').2).1
    have hq1Q : Q₀ ≤ q' + 1 := by omega
    have hpw (h₁' h₂' h₃' : ℕ) :
        ‖δF Q₁ (fun q => U₁ q h₁' * U₂ q h₂' * U₃ q h₃') q'‖ ≤
        ‖U₁ q' h₁' - U₁ (q' + 1) h₁'‖ * ‖U₂ q' h₂'‖ * ‖U₃ q' h₃'‖ +
        ‖U₁ (q' + 1) h₁'‖ * ‖U₂ q' h₂' - U₂ (q' + 1) h₂'‖ * ‖U₃ q' h₃'‖ +
        ‖U₁ (q' + 1) h₁'‖ * ‖U₂ (q' + 1) h₂'‖ * ‖U₃ q' h₃' - U₃ (q' + 1) h₃'‖ := by
      simp only [δF, hne, ↓reduceIte]
      have hdiff : U₁ q' h₁' * U₂ q' h₂' * U₃ q' h₃' - U₁ (q' + 1) h₁' * U₂ (q' + 1) h₂' * U₃ (q' + 1) h₃' =
          (U₁ q' h₁' - U₁ (q' + 1) h₁') * U₂ q' h₂' * U₃ q' h₃' +
          U₁ (q' + 1) h₁' * (U₂ q' h₂' - U₂ (q' + 1) h₂') * U₃ q' h₃' +
          U₁ (q' + 1) h₁' * U₂ (q' + 1) h₂' * (U₃ q' h₃' - U₃ (q' + 1) h₃') := by ring
      rw [hdiff]
      calc
        ‖(U₁ q' h₁' - U₁ (q' + 1) h₁') * U₂ q' h₂' * U₃ q' h₃' +
            U₁ (q' + 1) h₁' * (U₂ q' h₂' - U₂ (q' + 1) h₂') * U₃ q' h₃' +
            U₁ (q' + 1) h₁' * U₂ (q' + 1) h₂' * (U₃ q' h₃' - U₃ (q' + 1) h₃')‖
          ≤ ‖(U₁ q' h₁' - U₁ (q' + 1) h₁') * U₂ q' h₂' * U₃ q' h₃'‖ +
            ‖U₁ (q' + 1) h₁' * (U₂ q' h₂' - U₂ (q' + 1) h₂') * U₃ q' h₃'‖ +
            ‖U₁ (q' + 1) h₁' * U₂ (q' + 1) h₂' * (U₃ q' h₃' - U₃ (q' + 1) h₃')‖ :=
            htri3 _ _ _
        _ = _ := by simp only [norm_mul]
    calc
      (∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
          ‖δF Q₁ (fun q => U₁ q h₁' * U₂ q h₂' * U₃ q h₃') q'‖)
        ≤ ∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
            (‖U₁ q' h₁' - U₁ (q' + 1) h₁'‖ * ‖U₂ q' h₂'‖ * ‖U₃ q' h₃'‖ +
             ‖U₁ (q' + 1) h₁'‖ * ‖U₂ q' h₂' - U₂ (q' + 1) h₂'‖ * ‖U₃ q' h₃'‖ +
             ‖U₁ (q' + 1) h₁'‖ * ‖U₂ (q' + 1) h₂'‖ * ‖U₃ q' h₃' - U₃ (q' + 1) h₃'‖) :=
          sum_le_sum fun h₁' _ => sum_le_sum fun h₂' _ => sum_le_sum fun h₃' _ => hpw h₁' h₂' h₃'
      _ = (∑ h₁' ∈ Finset.Icc 1 H₁, ‖U₁ q' h₁' - U₁ (q' + 1) h₁'‖) *
            (∑ h₂' ∈ Finset.Icc 1 H₂, ‖U₂ q' h₂'‖) * (∑ h₃' ∈ Finset.Icc 1 H₃, ‖U₃ q' h₃'‖) +
          (∑ h₁' ∈ Finset.Icc 1 H₁, ‖U₁ (q' + 1) h₁'‖) *
            (∑ h₂' ∈ Finset.Icc 1 H₂, ‖U₂ q' h₂' - U₂ (q' + 1) h₂'‖) * (∑ h₃' ∈ Finset.Icc 1 H₃, ‖U₃ q' h₃'‖) +
          (∑ h₁' ∈ Finset.Icc 1 H₁, ‖U₁ (q' + 1) h₁'‖) *
            (∑ h₂' ∈ Finset.Icc 1 H₂, ‖U₂ (q' + 1) h₂'‖) * (∑ h₃' ∈ Finset.Icc 1 H₃, ‖U₃ q' h₃' - U₃ (q' + 1) h₃'‖) := by
          simp only [sum_add_distrib, hfac3]
      _ ≤ (2 * (Q₀ : ℝ) / (q' : ℝ) ^ 2 * K₁) * K₂ * K₃ +
          K₁ * (2 * (Q₀ : ℝ) / (q' : ℝ) ^ 2 * K₂) * K₃ +
          K₁ * K₂ * (2 * (Q₀ : ℝ) / (q' : ℝ) ^ 2 * K₃) := by
          have hnn : ∀ s : Finset ℕ, ∀ f : ℕ → ℂ, 0 ≤ ∑ x ∈ s, ‖f x‖ :=
            fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul (mul_le_mul (hd1 q' hqQ) (hv2 q' hqQ) (hnn _ _) (by positivity))
              (hv3 q' hqQ) (hnn _ _) (by positivity)
          · exact mul_le_mul (mul_le_mul (hv1 (q' + 1) hq1Q) (hd2 q' hqQ) (hnn _ _) hK₁)
              (hv3 q' hqQ) (hnn _ _) (by positivity)
          · exact mul_le_mul (mul_le_mul (hv1 (q' + 1) hq1Q) (hv2 (q' + 1) hq1Q) (hnn _ _) hK₁)
              (hd3 q' hqQ) (hnn _ _) (mul_nonneg hK₁ hK₂)
      _ = 6 * ((Q₀ : ℝ) / (q' : ℝ) ^ 2) * (K₁ * K₂ * K₃) := by ring
  have hsum_inv : (∑ q' ∈ (Finset.Icc Q₀ Q₁).erase Q₁, (1 : ℝ) / (q' : ℝ) ^ 2) ≤ 2 / (Q₀ : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity).trans
      (sum_Icc_inv_sq_le hQ₀ hQ)
  have hbd_int :
      (∑ q' ∈ (Finset.Icc Q₀ Q₁).erase Q₁,
        ∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
          ‖δF Q₁ (fun q => U₁ q h₁' * U₂ q h₂' * U₃ q h₃') q'‖) ≤ 12 * K₁ * K₂ * K₃ := by
    calc
      _ ≤ ∑ q' ∈ (Finset.Icc Q₀ Q₁).erase Q₁,
            6 * ((Q₀ : ℝ) / (q' : ℝ) ^ 2) * (K₁ * K₂ * K₃) := sum_le_sum hq_each
      _ = 6 * (Q₀ : ℝ) * (K₁ * K₂ * K₃) *
            ∑ q' ∈ (Finset.Icc Q₀ Q₁).erase Q₁, (1 : ℝ) / (q' : ℝ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      _ ≤ 6 * (Q₀ : ℝ) * (K₁ * K₂ * K₃) * (2 / (Q₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = 12 * K₁ * K₂ * K₃ := by field_simp [hQ₀_pos.ne']; ring
  have hKprod : 0 ≤ K₁ * K₂ * K₃ := by positivity
  linarith




theorem abel_sum_4d_prod_bound
    {Q₀ Q₁ H₁ H₂ H₃ : ℕ} (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q₁)
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃)
    {w₁ w₂ w₃ : ℝ → ℂ} {c₁ c₂ c₃ B₀ B₁ B₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hB₀_nn : 0 ≤ B₀) (hB₁_nn : 0 ≤ B₁) (hB₂_nn : 0 ≤ B₂)
    (hcd₁ : ContDiff ℝ 2 w₁) (hcd₂ : ContDiff ℝ 2 w₂) (hcd₃ : ContDiff ℝ 2 w₃)
    (hw₁0 : ∀ ξ, ‖w₁ ξ‖ ≤ B₀) (hw₁1 : ∀ ξ, ‖deriv w₁ ξ‖ ≤ B₁) (hw₁2 : ∀ ξ, ‖deriv (deriv w₁) ξ‖ ≤ B₂)
    (hw₂0 : ∀ ξ, ‖w₂ ξ‖ ≤ B₀) (hw₂1 : ∀ ξ, ‖deriv w₂ ξ‖ ≤ B₁) (hw₂2 : ∀ ξ, ‖deriv (deriv w₂) ξ‖ ≤ B₂)
    (hw₃0 : ∀ ξ, ‖w₃ ξ‖ ≤ B₀) (hw₃1 : ∀ ξ, ‖deriv w₃ ξ‖ ≤ B₁) (hw₃2 : ∀ ξ, ‖deriv (deriv w₃) ξ‖ ≤ B₂)
    (A : ℕ → ℕ → ℕ → ℕ → ℂ) {M_sup : ℝ} (hM_nn : 0 ≤ M_sup)
    (hSup : ∀ q' ∈ Finset.Icc Q₀ Q₁, ∀ h₁' ∈ Finset.Icc 1 H₁, ∀ h₂' ∈ Finset.Icc 1 H₂, ∀ h₃' ∈ Finset.Icc 1 H₃,
      ‖∑ q ∈ Finset.Icc Q₀ q', ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃',
          A q h₁ h₂ h₃‖ ≤ M_sup) :
    let K (c : ℝ) (H : ℕ) : ℝ :=
      B₀ + B₁ * c * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) + B₂ * c ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2
    ‖∑ q ∈ Finset.Icc Q₀ Q₁, ∑ h₁ ∈ Finset.Icc 1 H₁, ∑ h₂ ∈ Finset.Icc 1 H₂, ∑ h₃ ∈ Finset.Icc 1 H₃,
        w₁ (c₁ * (h₁ : ℝ) / (q : ℝ)) * w₂ (c₂ * (h₂ : ℝ) / (q : ℝ)) * w₃ (c₃ * (h₃ : ℝ) / (q : ℝ)) *
          A q h₁ h₂ h₃‖ ≤
      16 * K c₁ H₁ * K c₂ H₂ * K c₃ H₃ * M_sup := by
  intro K
  let W₁ (q h : ℕ) : ℂ := w₁ (c₁ * (h : ℝ) / (q : ℝ))
  let W₂ (q h : ℕ) : ℂ := w₂ (c₂ * (h : ℝ) / (q : ℝ))
  let W₃ (q h : ℕ) : ℂ := w₃ (c₃ * (h : ℝ) / (q : ℝ))
  obtain ⟨hv1, hd1⟩ := abel_1d_var_bounds hQ₀ hH₁ hc₁ hB₀_nn hB₁_nn hB₂_nn hcd₁ hw₁0 hw₁1 hw₁2
  obtain ⟨hv2, hd2⟩ := abel_1d_var_bounds hQ₀ hH₂ hc₂ hB₀_nn hB₁_nn hB₂_nn hcd₂ hw₂0 hw₂1 hw₂2
  obtain ⟨hv3, hd3⟩ := abel_1d_var_bounds hQ₀ hH₃ hc₃ hB₀_nn hB₁_nn hB₂_nn hcd₃ hw₃0 hw₃1 hw₃2
  have hK1_nn : 0 ≤ K c₁ H₁ := by dsimp only [K]; positivity
  have hK2_nn : 0 ≤ K c₂ H₂ := by dsimp only [K]; positivity
  have hK3_nn : 0 ≤ K c₃ H₃ := by dsimp only [K]; positivity
  have hweight := abel_4d_weight_sum_le hQ₀ hQ
    (fun q h' => δF H₁ (W₁ q) h') (fun q h' => δF H₂ (W₂ q) h') (fun q h' => δF H₃ (W₃ q) h')
    hK1_nn hK2_nn hK3_nn hv1 hv2 hv3 hd1 hd2 hd3
  rw [abel_sum_4d_eq hQ hH₁ hH₂ hH₃ W₁ W₂ W₃ A]
  calc
    ‖∑ q' ∈ Finset.Icc Q₀ Q₁, ∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
        δF Q₁ (fun q => δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') q' *
          (∑ q ∈ Finset.Icc Q₀ q', ∑ h₁ ∈ Finset.Icc 1 h₁', ∑ h₂ ∈ Finset.Icc 1 h₂', ∑ h₃ ∈ Finset.Icc 1 h₃',
            A q h₁ h₂ h₃)‖
      ≤ ∑ q' ∈ Finset.Icc Q₀ Q₁, ∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
          ‖δF Q₁ (fun q => δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') q'‖ * M_sup := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun q' hq' => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun h₁' hh₁' => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun h₂' hh₂' => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun h₃' hh₃' => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hSup q' hq' h₁' hh₁' h₂' hh₂' h₃' hh₃') (norm_nonneg _)
    _ = (∑ q' ∈ Finset.Icc Q₀ Q₁, ∑ h₁' ∈ Finset.Icc 1 H₁, ∑ h₂' ∈ Finset.Icc 1 H₂, ∑ h₃' ∈ Finset.Icc 1 H₃,
          ‖δF Q₁ (fun q => δF H₁ (W₁ q) h₁' * δF H₂ (W₂ q) h₂' * δF H₃ (W₃ q) h₃') q'‖) * M_sup := by
        simp_rw [← sum_mul]
    _ ≤ (16 * K c₁ H₁ * K c₂ H₂ * K c₃ H₃) * M_sup :=
        mul_le_mul_of_nonneg_right hweight hM_nn
    _ = 16 * K c₁ H₁ * K c₂ H₂ * K c₃ H₃ * M_sup := by ring

end

end Conjectures.Goldbach.Maynard11over21.TripleDivisor
