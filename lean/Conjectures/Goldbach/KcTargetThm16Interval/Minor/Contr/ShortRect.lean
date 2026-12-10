import Mathlib

open scoped Polynomial BigOperators
open Polynomial Matrix Finset

namespace KcThm16.ShortRect

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  simp

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-! ## Section 1: Elementary divisor bound -/

private lemma nat_add_one_le_two_pow (e : ℕ) (he : 1 ≤ e) :
    (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
  induction e with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have h1 := ih hk1
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith

private lemma divisors_card_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := δ * Real.log 2 with hc_def
  have hc : 0 < c := mul_pos hδ hlog2
  set K : ℝ := max 1 (1 / c) with hK_def
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKc : 1 ≤ K * c := by
    have h1 : 1 / c ≤ K := le_max_right _ _
    have := mul_le_mul_of_nonneg_right h1 hc.le
    rwa [one_div_mul_cancel hc.ne'] at this
  set B : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  refine ⟨K ^ (B + 1), by positivity, fun m hm => ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hcard : (m.divisors.card : ℝ) =
      ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hm0]
    push_cast
    rfl
  have hm_prod : (m : ℝ) ^ δ =
      ∏ p ∈ m.primeFactors, (p : ℝ) ^ (δ * (m.factorization p : ℝ)) := by
    have hfac : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p) := by
      have h1 : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        Nat.prod_primeFactors_pow_factorization hm0
      conv_lhs => rw [h1]
      push_cast
      rfl
    rw [hfac, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
    rw [← Real.rpow_natCast (p : ℝ) (m.factorization p), ← Real.rpow_mul hp0, mul_comm]
  have hfactor_le : ∀ p ∈ m.primeFactors,
      ((m.factorization p : ℝ) + 1) ≤
        (if p ≤ B then K else 1) * (p : ℝ) ^ (δ * (m.factorization p : ℝ)) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have he1 : 1 ≤ m.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
        ((Nat.support_factorization m).symm ▸ hp))
    set e : ℕ := m.factorization p
    split_ifs with hle
    · have hexp : 1 + c * (e : ℝ) ≤ Real.exp (c * (e : ℝ)) := by
        linarith [Real.add_one_le_exp (c * (e : ℝ))]
      have h2pow : Real.exp (c * (e : ℝ)) = (2 : ℝ) ^ (δ * (e : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hc_def]
        ring_nf
      have hrpow_mono : (2 : ℝ) ^ (δ * (e : ℝ)) ≤ (p : ℝ) ^ (δ * (e : ℝ)) :=
        Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      have hlin : (e : ℝ) + 1 ≤ K * (1 + c * (e : ℝ)) := by
        have he0 : (0 : ℝ) ≤ (e : ℝ) := by positivity
        nlinarith
      calc (e : ℝ) + 1 ≤ K * (1 + c * (e : ℝ)) := hlin
        _ ≤ K * Real.exp (c * (e : ℝ)) := mul_le_mul_of_nonneg_left hexp (by linarith)
        _ = K * (2 : ℝ) ^ (δ * (e : ℝ)) := by rw [h2pow]
        _ ≤ K * (p : ℝ) ^ (δ * (e : ℝ)) := mul_le_mul_of_nonneg_left hrpow_mono (by linarith)
    · rw [one_mul]
      have hpB : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have h1 : B < p := Nat.lt_of_not_ge hle
        have h2 : (2 : ℝ) ^ (1 / δ) ≤ (Nat.ceil ((2 : ℝ) ^ (1 / δ)) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil ((2 : ℝ) ^ (1 / δ)) : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ (1 / δ)) ≤ p)
        linarith
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have h1 := Real.rpow_le_rpow (by positivity) hpB hδ.le
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne',
          Real.rpow_one] at h1
        exact h1
      have hpow : (2 : ℝ) ^ e ≤ (p : ℝ) ^ (δ * (e : ℝ)) := by
        calc (2 : ℝ) ^ e ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by norm_num) h2le e
          _ = ((p : ℝ) ^ δ) ^ (e : ℝ) := (Real.rpow_natCast _ _).symm
          _ = (p : ℝ) ^ (δ * (e : ℝ)) := by rw [← Real.rpow_mul (by positivity)]
      exact (nat_add_one_le_two_pow e he1).trans hpow
  rw [hcard, hm_prod]
  calc ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ m.primeFactors,
          ((if p ≤ B then K else 1) * (p : ℝ) ^ (δ * (m.factorization p : ℝ))) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) hfactor_le
    _ = (∏ p ∈ m.primeFactors, (if p ≤ B then K else 1)) *
          ∏ p ∈ m.primeFactors, (p : ℝ) ^ (δ * (m.factorization p : ℝ)) :=
        Finset.prod_mul_distrib
    _ ≤ K ^ (B + 1) *
          ∏ p ∈ m.primeFactors, (p : ℝ) ^ (δ * (m.factorization p : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
        have hsub : m.primeFactors.filter (fun p => p ≤ B) ⊆ Finset.range (B + 1) := by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2)
        have hprod_eq : ∏ p ∈ m.primeFactors, (if p ≤ B then K else 1) =
            ∏ p ∈ m.primeFactors.filter (fun p => p ≤ B), K := by
          rw [Finset.prod_filter]
        rw [hprod_eq, Finset.prod_const]
        calc K ^ (m.primeFactors.filter (fun p => p ≤ B)).card
            ≤ K ^ (Finset.range (B + 1)).card :=
              pow_le_pow_right₀ hK1 (Finset.card_le_card hsub)
          _ = K ^ (B + 1) := by rw [Finset.card_range]

/-! ## Section 2: Cauchy root bound and integer polynomial divisor coefficient bound -/

private lemma cauchy_root_bound (P : ℤ[X]) (hP : P ≠ 0) (M : ℝ) (hM : 1 ≤ M)
    (hcoeff : ∀ k, |(P.coeff k : ℝ)| ≤ M)
    (r : ℂ) (hr : (P.map (Int.castRingHom ℂ)).IsRoot r) :
    ‖r‖ ≤ 1 + M := by
  by_cases hle : ‖r‖ ≤ 1
  · linarith
  · push Not at hle
    set d : ℕ := P.natDegree
    have hdegC : (P.map (Int.castRingHom ℂ)).natDegree = d :=
      Polynomial.natDegree_map_eq_of_injective
        (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective) P
    have heval : (P.map (Int.castRingHom ℂ)).eval r = 0 := hr
    rw [Polynomial.eval_eq_sum_range, hdegC, Finset.sum_range_succ] at heval
    have hlc_eq : (P.map (Int.castRingHom ℂ)).coeff d = (P.leadingCoeff : ℂ) := by
      rw [Polynomial.coeff_map, eq_intCast]
      rfl
    have hlead : (P.leadingCoeff : ℂ) * r ^ d =
        -(∑ k ∈ Finset.range d, (P.map (Int.castRingHom ℂ)).coeff k * r ^ k) := by
      rw [hlc_eq] at heval
      linear_combination heval
    have hlc_ge1 : (1 : ℝ) ≤ ‖(P.leadingCoeff : ℂ)‖ := by
      have hne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
      have h1 : (1 : ℤ) ≤ |P.leadingCoeff| := Int.one_le_abs hne
      rw [Complex.norm_intCast]
      exact_mod_cast h1
    have hnorm_eq : ‖(P.leadingCoeff : ℂ)‖ * ‖r‖ ^ d =
        ‖∑ k ∈ Finset.range d, (P.map (Int.castRingHom ℂ)).coeff k * r ^ k‖ := by
      have := congrArg norm hlead
      simpa [norm_mul, norm_pow, norm_neg] using this
    have hrpow_pos : (0 : ℝ) < ‖r‖ ^ d := pow_pos (by linarith) d
    have hsum_bound : ‖r‖ ^ d ≤ M * ∑ k ∈ Finset.range d, ‖r‖ ^ k := by
      calc ‖r‖ ^ d = 1 * ‖r‖ ^ d := (one_mul _).symm
        _ ≤ ‖(P.leadingCoeff : ℂ)‖ * ‖r‖ ^ d :=
            mul_le_mul_of_nonneg_right hlc_ge1 hrpow_pos.le
        _ = ‖∑ k ∈ Finset.range d, (P.map (Int.castRingHom ℂ)).coeff k * r ^ k‖ := hnorm_eq
        _ ≤ ∑ k ∈ Finset.range d, ‖(P.map (Int.castRingHom ℂ)).coeff k * r ^ k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range d, M * ‖r‖ ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_pow, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
            exact mul_le_mul_of_nonneg_right (hcoeff k) (pow_nonneg (norm_nonneg r) k)
        _ = M * ∑ k ∈ Finset.range d, ‖r‖ ^ k := (Finset.mul_sum ..).symm
    have hgeom : (‖r‖ - 1) * ∑ k ∈ Finset.range d, ‖r‖ ^ k = ‖r‖ ^ d - 1 := by
      rw [mul_comm]
      exact geom_sum_mul ‖r‖ d
    have hmul : (‖r‖ - 1) * ‖r‖ ^ d ≤ M * ‖r‖ ^ d := by
      calc (‖r‖ - 1) * ‖r‖ ^ d
          ≤ (‖r‖ - 1) * (M * ∑ k ∈ Finset.range d, ‖r‖ ^ k) :=
            mul_le_mul_of_nonneg_left hsum_bound (by linarith)
        _ = M * ((‖r‖ - 1) * ∑ k ∈ Finset.range d, ‖r‖ ^ k) := by ring
        _ = M * (‖r‖ ^ d - 1) := by rw [hgeom]
        _ ≤ M * ‖r‖ ^ d := by nlinarith
    have hsub : ‖r‖ - 1 ≤ M := le_of_mul_le_mul_right hmul hrpow_pos
    linarith

private lemma norm_coeff_multiset_prod_X_sub_C_le (s : Multiset ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ r ∈ s, ‖r‖ ≤ R) :
    ∀ k : ℕ, ‖((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff k‖ ≤
      (R + 1) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | cons a t ih =>
    intro k
    have ha : ‖a‖ ≤ R := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ r ∈ t, ‖r‖ ≤ R := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have ih' := ih ht
    set G : ℂ[X] := (t.map (fun r => Polynomial.X - Polynomial.C r)).prod
    have hprod : ((a ::ₘ t).map (fun r => Polynomial.X - Polynomial.C r)).prod =
        (Polynomial.X - Polynomial.C a) * G := by
      simp [G]
    rw [hprod, Multiset.card_cons, pow_succ']
    have hG_nonneg : (0 : ℝ) ≤ (R + 1) ^ t.card := by positivity
    cases k with
    | zero =>
      rw [Polynomial.mul_coeff_zero]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
        neg_mul, norm_neg, norm_mul]
      calc ‖a‖ * ‖G.coeff 0‖ ≤ R * (R + 1) ^ t.card :=
            mul_le_mul ha (ih' 0) (norm_nonneg _) hR
        _ ≤ (R + 1) * (R + 1) ^ t.card := by nlinarith
    | succ k' =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      calc ‖G.coeff k' - a * G.coeff (k' + 1)‖
          ≤ ‖G.coeff k'‖ + ‖a * G.coeff (k' + 1)‖ := norm_sub_le _ _
        _ = ‖G.coeff k'‖ + ‖a‖ * ‖G.coeff (k' + 1)‖ := by rw [norm_mul]
        _ ≤ (R + 1) ^ t.card + R * (R + 1) ^ t.card := by
            gcongr
            · exact ih' k'
            · exact ih' (k' + 1)
        _ = (R + 1) * (R + 1) ^ t.card := by ring

private lemma coeff_bound_of_dvd (A P : ℤ[X]) (M : ℝ) (hM : 1 ≤ M) (hP : P ≠ 0)
    (hdvd : A ∣ P) (hdeg : P.natDegree ≤ 14) (hcoeff : ∀ k, |(P.coeff k : ℝ)| ≤ M) (k : ℕ) :
    |(A.coeff k : ℝ)| ≤ 3 ^ 14 * M ^ 15 := by
  by_cases hA : A = 0
  · subst hA
    simp only [Polynomial.coeff_zero, Int.cast_zero, abs_zero]
    positivity
  · obtain ⟨B, hAB⟩ := hdvd
    have hlc_dvd : A.leadingCoeff ∣ P.leadingCoeff :=
      ⟨B.leadingCoeff, by rw [hAB, Polynomial.leadingCoeff_mul]⟩
    have hPlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hAlc_le : |(A.leadingCoeff : ℝ)| ≤ M := by
      have h1 : A.leadingCoeff.natAbs ≤ P.leadingCoeff.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hPlc_ne) (Int.natAbs_dvd_natAbs.mpr hlc_dvd)
      have h2 : |(A.leadingCoeff : ℝ)| ≤ |(P.leadingCoeff : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
        exact_mod_cast h1
      exact h2.trans (hcoeff P.natDegree)
    set f : ℤ →+* ℂ := Int.castRingHom ℂ
    set AC : ℂ[X] := A.map f
    set PC : ℂ[X] := P.map f
    have hAC_ne : AC ≠ 0 := by
      intro h0
      exact hA (Polynomial.map_injective f Int.cast_injective (by simpa [AC] using h0))
    have hsplits : AC.Splits := IsAlgClosed.splits AC
    have hprod_eq : AC = Polynomial.C AC.leadingCoeff *
        (AC.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
      hsplits.eq_prod_roots
    have hroots_card : AC.roots.card ≤ 14 := by
      have h1 : AC.roots.card = AC.natDegree := hsplits.natDegree_eq_card_roots.symm
      have h2 : AC.natDegree = A.natDegree :=
        Polynomial.natDegree_map_eq_of_injective
          (show Function.Injective f from Int.cast_injective) A
      have h3 : A.natDegree ≤ P.natDegree := Polynomial.natDegree_le_of_dvd ⟨B, hAB⟩ hP
      omega
    have hroots_bound : ∀ r ∈ AC.roots, ‖r‖ ≤ 1 + M := by
      intro r hr
      have hrootA : AC.IsRoot r := (Polynomial.mem_roots hAC_ne).mp hr
      have hrootP : PC.IsRoot r := by
        rw [Polynomial.IsRoot.def] at hrootA ⊢
        have hPC : PC = AC * B.map f := by simp [PC, AC, hAB]
        rw [hPC, Polynomial.eval_mul, hrootA, zero_mul]
      exact cauchy_root_bound P hP M hM hcoeff r hrootP
    have hnorm_prod := norm_coeff_multiset_prod_X_sub_C_le AC.roots (1 + M) (by linarith)
      hroots_bound k
    have hAC_lc : ‖AC.leadingCoeff‖ = |(A.leadingCoeff : ℝ)| := by
      rw [Polynomial.leadingCoeff_map_of_injective
        (show Function.Injective f from Int.cast_injective) A, eq_intCast,
        Complex.norm_intCast]
    have hcoeff_eq : |(A.coeff k : ℝ)| = ‖AC.coeff k‖ := by
      rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
    have hbase : 1 + M + 1 ≤ 3 * M := by linarith
    have h3M : 1 ≤ 3 * M := by linarith
    rw [hcoeff_eq, hprod_eq, Polynomial.coeff_C_mul, norm_mul, hAC_lc]
    calc |(A.leadingCoeff : ℝ)| *
            ‖((AC.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff k‖
        ≤ M * (1 + M + 1) ^ AC.roots.card :=
          mul_le_mul hAlc_le hnorm_prod (norm_nonneg _) (by linarith)
      _ ≤ M * (3 * M) ^ AC.roots.card := by
          gcongr
      _ ≤ M * (3 * M) ^ 14 := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3M hroots_card) (by linarith)
      _ = 3 ^ 14 * M ^ 15 := by ring

/-! ## Section 3: Matrix column entries, Leibniz bounds, and modular divisibility -/

private abbrev ColIdx := Fin 15 ⊕ Fin 15

private def colVal (z : ℤ × ℤ) : ColIdx → ℤ
  | Sum.inl h => z.1 ^ (h : ℕ)
  | Sum.inr h => z.1 ^ (h : ℕ) * z.2

private noncomputable def colBound (Q : ℕ) : ColIdx → ℝ
  | Sum.inl h => (Q : ℝ) ^ (((h : ℕ) : ℝ) / 250)
  | Sum.inr h => (Q : ℝ) ^ (((h : ℕ) : ℝ) / 250 + (87 : ℝ) / 100)

private lemma one_le_colBound (Q : ℕ) (hQ : 2 ≤ Q) (j : ColIdx) :
    (1 : ℝ) ≤ colBound Q j := by
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  cases j with
  | inl h =>
    exact Real.one_le_rpow hQ1 (by positivity)
  | inr h =>
    exact Real.one_le_rpow hQ1 (by positivity)

private lemma abs_colVal_le_colBound (Q : ℕ) (hQ : 2 ≤ Q) (z : ℤ × ℤ)
    (hz1_lo : 0 ≤ (z.1 : ℝ)) (hz1_hi : (z.1 : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 250))
    (hz2_lo : 0 ≤ (z.2 : ℝ)) (hz2_hi : (z.2 : ℝ) ≤ (Q : ℝ) ^ ((87 : ℝ) / 100))
    (j : ColIdx) :
    |(colVal z j : ℝ)| ≤ colBound Q j := by
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := by positivity
  cases j with
  | inl h =>
    simp only [colVal, colBound, Int.cast_pow, abs_pow, abs_of_nonneg hz1_lo]
    calc (z.1 : ℝ) ^ (h : ℕ)
        ≤ ((Q : ℝ) ^ ((1 : ℝ) / 250)) ^ (h : ℕ) := pow_le_pow_left₀ hz1_lo hz1_hi _
      _ = ((Q : ℝ) ^ ((1 : ℝ) / 250)) ^ ((h : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (Q : ℝ) ^ (((h : ℕ) : ℝ) / 250) := by
          rw [← Real.rpow_mul hQ0]
          ring_nf
  | inr h =>
    simp only [colVal, colBound, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow,
      abs_of_nonneg hz1_lo, abs_of_nonneg hz2_lo]
    have hpow : (z.1 : ℝ) ^ (h : ℕ) ≤ (Q : ℝ) ^ (((h : ℕ) : ℝ) / 250) := by
      calc (z.1 : ℝ) ^ (h : ℕ)
          ≤ ((Q : ℝ) ^ ((1 : ℝ) / 250)) ^ (h : ℕ) := pow_le_pow_left₀ hz1_lo hz1_hi _
        _ = ((Q : ℝ) ^ ((1 : ℝ) / 250)) ^ ((h : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ = (Q : ℝ) ^ (((h : ℕ) : ℝ) / 250) := by
            rw [← Real.rpow_mul hQ0]
            ring_nf
    calc (z.1 : ℝ) ^ (h : ℕ) * (z.2 : ℝ)
        ≤ (Q : ℝ) ^ (((h : ℕ) : ℝ) / 250) * (Q : ℝ) ^ ((87 : ℝ) / 100) :=
          mul_le_mul hpow hz2_hi hz2_lo (by positivity)
      _ = (Q : ℝ) ^ (((h : ℕ) : ℝ) / 250 + (87 : ℝ) / 100) := by
          rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < Q))]

private lemma prod_colBound (Q : ℕ) (hQ : 2 ≤ Q) :
    ∏ j : ColIdx, colBound Q j = (Q : ℝ) ^ ((1389 : ℝ) / 100) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hsum15_nat : ∑ h : Fin 15, (h : ℕ) = 105 := by decide
  have hsum15 : ∑ h : Fin 15, ((h : ℕ) : ℝ) = 105 := by exact_mod_cast hsum15_nat
  rw [Fintype.prod_sum_type]
  simp only [colBound]
  rw [← Real.rpow_sum_of_pos hQpos, ← Real.rpow_sum_of_pos hQpos, ← Real.rpow_add hQpos]
  congr 1
  have hs1 : ∑ h : Fin 15, ((h : ℕ) : ℝ) / 250 = 105 / 250 := by
    rw [← Finset.sum_div, hsum15]
  have hs2 : ∑ h : Fin 15, (((h : ℕ) : ℝ) / 250 + (87 : ℝ) / 100) =
      105 / 250 + 15 * (87 / 100) := by
    rw [Finset.sum_add_distrib, hs1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  rw [hs1, hs2]
  norm_num

private lemma abs_det_submatrix_le (Q : ℕ) (hQ : 2 ≤ Q)
    {α : Type*} [Fintype α] [DecidableEq α]
    (pts : α → ℤ × ℤ) (cols : α → ColIdx) (hcols : Function.Injective cols)
    (hpts : ∀ i, 0 ≤ ((pts i).1 : ℝ) ∧ ((pts i).1 : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) ∧
      0 ≤ ((pts i).2 : ℝ) ∧ ((pts i).2 : ℝ) ≤ (Q : ℝ) ^ ((87 : ℝ) / 100)) :
    |(((Matrix.of (fun i j => colVal (pts i) (cols j))).det : ℤ) : ℝ)| ≤
      ((Fintype.card α).factorial : ℝ) * (Q : ℝ) ^ ((1389 : ℝ) / 100) := by
  set A : Matrix α α ℤ := Matrix.of (fun i j => colVal (pts i) (cols j))
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  push_cast
  have hterm : ∀ σ : Equiv.Perm α,
      |(((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : α, (A (σ i) i : ℝ))| ≤
        ∏ i : α, colBound Q (cols i) := by
    intro σ
    rw [abs_mul, abs_prod]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    have h := hpts (σ i)
    exact abs_colVal_le_colBound Q hQ (pts (σ i)) h.1 h.2.1 h.2.2.1 h.2.2.2 (cols i)
  have hprod_le : ∏ i : α, colBound Q (cols i) ≤ (Q : ℝ) ^ ((1389 : ℝ) / 100) := by
    rw [← prod_colBound Q hQ]
    rw [← Finset.prod_image (f := colBound Q) (fun a _ b _ hab => hcols hab)]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun j _ => zero_le_one.trans (one_le_colBound Q hQ j))
      (fun j _ _ => one_le_colBound Q hQ j)
  calc |∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : α, (A (σ i) i : ℝ)|
      ≤ ∑ σ : Equiv.Perm α, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : α, (A (σ i) i : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm α, ∏ i : α, colBound Q (cols i) :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card (Equiv.Perm α) : ℝ) * ∏ i : α, colBound Q (cols i) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ((Fintype.card α).factorial : ℝ) * ∏ i : α, colBound Q (cols i) := by
        rw [Fintype.card_perm]
    _ ≤ ((Fintype.card α).factorial : ℝ) * (Q : ℝ) ^ ((1389 : ℝ) / 100) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)

private lemma prime_pow_dvd_det_full (ℓ : ℕ) [Fact ℓ.Prime]
    (pts : ColIdx → ℤ × ℤ) (a₁ a₀ b₁ b₀ : ℤ)
    (hnz : ¬ ((ℓ : ℤ) ∣ a₁ ∧ (ℓ : ℤ) ∣ a₀ ∧ (ℓ : ℤ) ∣ b₁ ∧ (ℓ : ℤ) ∣ b₀))
    (hcong : ∀ i, (ℓ : ℤ) ∣ ((a₁ * (pts i).1 + a₀) * (pts i).2 - (b₁ * (pts i).1 + b₀))) :
    ((ℓ : ℤ) ^ 14) ∣ (Matrix.of (fun i j => colVal (pts i) j)).det := by
  let φ : ℤ →+* ZMod ℓ := Int.castRingHom (ZMod ℓ)
  let M₀ : Matrix ColIdx ColIdx ℤ := Matrix.of (fun i j => colVal (pts i) j)
  let M₀F : Matrix ColIdx ColIdx (ZMod ℓ) := M₀.map φ
  let A₁ : ZMod ℓ := φ a₁
  let A₀ : ZMod ℓ := φ a₀
  let B₁ : ZMod ℓ := φ b₁
  let B₀ : ZMod ℓ := φ b₀
  let w : Fin 14 → (ColIdx → ZMod ℓ) := fun k j =>
    match j with
    | Sum.inl h => (if h.val = k.val then -B₀ else 0) + (if h.val = k.val + 1 then -B₁ else 0)
    | Sum.inr h => (if h.val = k.val then A₀ else 0) + (if h.val = k.val + 1 then A₁ else 0)
  have hw_ker : ∀ k : Fin 14, M₀F *ᵥ w k = 0 := by
    intro k
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_sum_type, M₀F, M₀,
      Matrix.map_apply, Matrix.of_apply, colVal, w, map_mul, map_pow]
    set nF : ZMod ℓ := φ (pts i).1
    set yF : ZMod ℓ := φ (pts i).2
    have hsum1 : ∑ h : Fin 15, nF ^ (h : ℕ) *
        ((if h.val = k.val then -B₀ else 0) + (if h.val = k.val + 1 then -B₁ else 0)) =
        nF ^ (k : ℕ) * (-B₀) + nF ^ (k.val + 1) * (-B₁) := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      have hk0 : (⟨k.val, by omega⟩ : Fin 15) ∈ (Finset.univ : Finset (Fin 15)) := Finset.mem_univ _
      have hk1 : (⟨k.val + 1, by omega⟩ : Fin 15) ∈ (Finset.univ : Finset (Fin 15)) :=
        Finset.mem_univ _
      have s1 : ∑ h : Fin 15, (if h.val = k.val then nF ^ (h : ℕ) * -B₀ else 0) =
          nF ^ (k : ℕ) * -B₀ := by
        rw [Finset.sum_eq_single ⟨k.val, by omega⟩]
        · simp
        · intro h _ hne; rw [ite_eq_right]; intro heq; exact absurd (Fin.ext heq) hne
        · intro h; exact absurd hk0 h
      have s2 : ∑ h : Fin 15, (if h.val = k.val + 1 then nF ^ (h : ℕ) * -B₁ else 0) =
          nF ^ (k.val + 1) * -B₁ := by
        rw [Finset.sum_eq_single ⟨k.val + 1, by omega⟩]
        · simp
        · intro h _ hne; rw [ite_eq_right]; intro heq; exact absurd (Fin.ext heq) hne
        · intro h; exact absurd hk1 h
      rw [s1, s2]
    have hsum2 : ∑ h : Fin 15, nF ^ (h : ℕ) * yF *
        ((if h.val = k.val then A₀ else 0) + (if h.val = k.val + 1 then A₁ else 0)) =
        nF ^ (k : ℕ) * yF * A₀ + nF ^ (k.val + 1) * yF * A₁ := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      have hk0 : (⟨k.val, by omega⟩ : Fin 15) ∈ (Finset.univ : Finset (Fin 15)) := Finset.mem_univ _
      have hk1 : (⟨k.val + 1, by omega⟩ : Fin 15) ∈ (Finset.univ : Finset (Fin 15)) :=
        Finset.mem_univ _
      have s1 : ∑ h : Fin 15, (if h.val = k.val then nF ^ (h : ℕ) * yF * A₀ else 0) =
          nF ^ (k : ℕ) * yF * A₀ := by
        rw [Finset.sum_eq_single ⟨k.val, by omega⟩]
        · simp
        · intro h _ hne; rw [ite_eq_right]; intro heq; exact absurd (Fin.ext heq) hne
        · intro h; exact absurd hk0 h
      have s2 : ∑ h : Fin 15, (if h.val = k.val + 1 then nF ^ (h : ℕ) * yF * A₁ else 0) =
          nF ^ (k.val + 1) * yF * A₁ := by
        rw [Finset.sum_eq_single ⟨k.val + 1, by omega⟩]
        · simp
        · intro h _ hne; rw [ite_eq_right]; intro heq; exact absurd (Fin.ext heq) hne
        · intro h; exact absurd hk1 h
      rw [s1, s2]
    rw [hsum1, hsum2]
    have hrel : (A₁ * nF + A₀) * yF - (B₁ * nF + B₀) = 0 := by
      have h0 : φ ((a₁ * (pts i).1 + a₀) * (pts i).2 - (b₁ * (pts i).1 + b₀)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (hcong i)
      simpa [A₁, A₀, B₁, B₀, nF, yF] using h0
    calc nF ^ (k : ℕ) * -B₀ + nF ^ (k.val + 1) * -B₁ +
            (nF ^ (k : ℕ) * yF * A₀ + nF ^ (k.val + 1) * yF * A₁)
        = nF ^ (k : ℕ) * ((A₁ * nF + A₀) * yF - (B₁ * nF + B₀)) := by
          rw [pow_succ]; ring
      _ = 0 := by rw [hrel, mul_zero]
  have hw_lin : LinearIndependent (ZMod ℓ) w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let Cp : (ZMod ℓ)[X] := ∑ k : Fin 14, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
    let Lp : (ZMod ℓ)[X] := Polynomial.C A₁ * Polynomial.X + Polynomial.C A₀
    let Up : (ZMod ℓ)[X] := Polynomial.C B₁ * Polynomial.X + Polynomial.C B₀
    have hCL : Cp * Lp = 0 := by
      ext m
      rw [Polynomial.coeff_zero]
      have hexp : Cp * Lp = ∑ k : Fin 14,
          (Polynomial.C (c k * A₀) * Polynomial.X ^ (k : ℕ) +
           Polynomial.C (c k * A₁) * Polynomial.X ^ (k.val + 1)) := by
        simp only [Cp, Lp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.C_mul, Polynomial.C_mul, pow_succ]
        ring
      rw [hexp, coeff_finset_sum]
      have hterm_coeff : ∀ k : Fin 14,
          (Polynomial.C (c k * A₀) * Polynomial.X ^ (k : ℕ) +
           Polynomial.C (c k * A₁) * Polynomial.X ^ (k.val + 1)).coeff m =
          c k * ((if m = k.val then A₀ else 0) + (if m = k.val + 1 then A₁ else 0)) := by
        intro k
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        split_ifs <;> ring
      simp_rw [hterm_coeff]
      by_cases hm : m < 15
      · have hpt := congrFun hc (Sum.inr ⟨m, hm⟩)
        simpa [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpt
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), add_zero, mul_zero]
    have hCU : Cp * Up = 0 := by
      ext m
      rw [Polynomial.coeff_zero]
      have hexp : Cp * Up = ∑ k : Fin 14,
          (Polynomial.C (c k * B₀) * Polynomial.X ^ (k : ℕ) +
           Polynomial.C (c k * B₁) * Polynomial.X ^ (k.val + 1)) := by
        simp only [Cp, Up, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.C_mul, Polynomial.C_mul, pow_succ]
        ring
      rw [hexp, coeff_finset_sum]
      have hterm_coeff : ∀ k : Fin 14,
          (Polynomial.C (c k * B₀) * Polynomial.X ^ (k : ℕ) +
           Polynomial.C (c k * B₁) * Polynomial.X ^ (k.val + 1)).coeff m =
          -(c k * ((if m = k.val then -B₀ else 0) + (if m = k.val + 1 then -B₁ else 0))) := by
        intro k
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        split_ifs <;> ring
      simp_rw [hterm_coeff, Finset.sum_neg_distrib]
      by_cases hm : m < 15
      · have hpt := congrFun hc (Sum.inl ⟨m, hm⟩)
        have hzero : ∑ k : Fin 14, c k * ((if m = k.val then -B₀ else 0) +
            (if m = k.val + 1 then -B₁ else 0)) = 0 := by
          simpa [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpt
        rw [hzero, neg_zero]
      · rw [neg_eq_zero]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), add_zero, mul_zero]
    have hLU : Lp ≠ 0 ∨ Up ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hA₁ : A₁ = 0 := by
        have := congrArg (fun p : (ZMod ℓ)[X] => p.coeff 1) hboth.1
        simpa [Lp] using this
      have hA₀ : A₀ = 0 := by
        have := congrArg (fun p : (ZMod ℓ)[X] => p.coeff 0) hboth.1
        simpa [Lp] using this
      have hB₁ : B₁ = 0 := by
        have := congrArg (fun p : (ZMod ℓ)[X] => p.coeff 1) hboth.2
        simpa [Up] using this
      have hB₀ : B₀ = 0 := by
        have := congrArg (fun p : (ZMod ℓ)[X] => p.coeff 0) hboth.2
        simpa [Up] using this
      exact hnz ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a₁ ℓ).mp hA₁,
                 (ZMod.intCast_zmod_eq_zero_iff_dvd a₀ ℓ).mp hA₀,
                 (ZMod.intCast_zmod_eq_zero_iff_dvd b₁ ℓ).mp hB₁,
                 (ZMod.intCast_zmod_eq_zero_iff_dvd b₀ ℓ).mp hB₀⟩
    have hCp0 : Cp = 0 := by
      rcases hLU with hL | hU
      · exact (mul_eq_zero.mp hCL).resolve_right hL
      · exact (mul_eq_zero.mp hCU).resolve_right hU
    intro k
    have hck := congrArg (fun p : (ZMod ℓ)[X] => p.coeff k.val) hCp0
    rw [Polynomial.coeff_zero, coeff_finset_sum] at hck
    simp_rw [Polynomial.coeff_C_mul_X_pow] at hck
    rw [Finset.sum_eq_single k] at hck
    · simpa using hck
    · intro j _ hjk; rw [ite_eq_right]; intro heq; exact absurd (Fin.ext heq.symm) hjk
    · intro hk; exact absurd (Finset.mem_univ k) hk
  classical
  have hs_indep : LinearIndepOn (ZMod ℓ) id (Set.range w) := by
    rw [linearIndepOn_iff']
    intro t g hts hsum i hi
    have hinj := hw_lin.injective
    let c : Fin 14 → ZMod ℓ := fun k => if w k ∈ t then g (w k) else 0
    have hsum_eq : ∑ k : Fin 14, c k • w k = 0 := by
      have h1 : ∑ k : Fin 14, c k • w k = ∑ k ∈ Finset.univ.filter (fun k => w k ∈ t),
          g (w k) • w k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [c]
        split_ifs <;> simp
      rw [h1]
      have h2 : (Finset.univ.filter (fun k : Fin 14 => w k ∈ t)).image w = t := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hkt, rfl⟩; exact hkt
        · intro hxt
          obtain ⟨k, rfl⟩ := hts hxt
          exact ⟨k, hxt, rfl⟩
      rw [← h2, Finset.sum_image (fun a _ b _ hab => hinj hab)] at hsum
      simpa using hsum
    have hc0 := (Fintype.linearIndependent_iff.mp hw_lin) c hsum_eq
    obtain ⟨k, rfl⟩ := hts hi
    have := hc0 k
    simpa [c, hi] using this
  let b0 := Module.Basis.extend hs_indep
  have hcard_eq : Fintype.card ColIdx = Fintype.card (hs_indep.extend (Set.subset_univ _)) := by
    have h1 := Module.finrank_eq_card_basis b0
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1
  let e : ColIdx ≃ hs_indep.extend (Set.subset_univ _) := Fintype.equivOfCardEq hcard_eq
  let b : Module.Basis ColIdx (ZMod ℓ) (ColIdx → ZMod ℓ) := b0.reindex e.symm
  let KF : Matrix ColIdx ColIdx (ZMod ℓ) := LinearMap.toMatrix' b.equivFun.symm.toLinearMap
  let LF : Matrix ColIdx ColIdx (ZMod ℓ) := LinearMap.toMatrix' b.equivFun.toLinearMap
  have hKF_det : KF.det ≠ 0 := by
    have hmul : LF * KF = 1 := by
      rw [← LinearMap.toMatrix'_mul]
      have hcomp : b.equivFun.toLinearMap * b.equivFun.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun v => b.equivFun.apply_symm_apply v
      rw [hcomp, LinearMap.toMatrix'_id]
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hKF_col : ∀ j : ColIdx, (fun i => KF i j) = b j := by
    intro j
    have hsym : b.equivFun.symm (Pi.single j 1) = b j := by
      apply b.equivFun.injective
      ext k
      simp [Pi.single_apply, eq_comm]
    ext i
    change b.equivFun.symm (Pi.single j 1) i = b j i
    rw [hsym]
  let K : Matrix ColIdx ColIdx ℤ := Matrix.of fun i j => ((KF i j).val : ℤ)
  have hK_map : K.map φ = KF := by
    ext i j
    simp [K, φ]
  let idxOf : Fin 14 → ColIdx := fun k =>
    e.symm ⟨w k, Module.Basis.subset_extend hs_indep ⟨k, rfl⟩⟩
  have hidxOf_inj : Function.Injective idxOf := by
    intro k₁ k₂ h
    have h1 := e.symm.injective h
    have h2 : w k₁ = w k₂ := congrArg Subtype.val h1
    exact hw_lin.injective h2
  let J : Finset ColIdx := Finset.univ.image idxOf
  have hJ_card : J.card = 14 := by
    rw [Finset.card_image_of_injective _ hidxOf_inj, Finset.card_univ, Fintype.card_fin]
  have hMK_dvd : ∀ i : ColIdx, ∀ j ∈ J, (ℓ : ℤ) ∣ (M₀ * K) i j := by
    intro i j hj
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    have hb_eq : b (idxOf k) = w k := by
      simp [b, idxOf, b0]
    have hentry : φ ((M₀ * K) i (idxOf k)) = (M₀F * KF) i (idxOf k) := by
      have hmap : (M₀ * K).map φ = M₀F * KF := by
        rw [← hK_map]
        exact Matrix.map_mul
      exact congrFun (congrFun hmap i) (idxOf k)
    change φ ((M₀ * K) i (idxOf k)) = 0
    rw [hentry]
    have hmv : (M₀F * KF) i (idxOf k) = (M₀F *ᵥ b (idxOf k)) i := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hKF_col (idxOf k)]
    rw [hmv, hb_eq, hw_ker k, Pi.zero_apply]
  have hdvd_prod : ((ℓ : ℤ) ^ 14) ∣ (M₀ * K).det := by
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ => ?_
    rw [Units.smul_def]
    refine dvd_mul_of_dvd_right ?_ _
    have hsplit : ∏ j : ColIdx, (M₀ * K) (σ j) j =
        (∏ j ∈ J, (M₀ * K) (σ j) j) * ∏ j ∈ Jᶜ, (M₀ * K) (σ j) j :=
      (Finset.prod_mul_prod_compl J _).symm
    rw [hsplit]
    refine dvd_mul_of_dvd_left ?_ _
    have hpow : (ℓ : ℤ) ^ 14 = ∏ _j ∈ J, (ℓ : ℤ) := by
      rw [Finset.prod_const, hJ_card]
    rw [hpow]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun j hj => hMK_dvd (σ j) j hj)
  rw [Matrix.det_mul] at hdvd_prod
  have hK_ndvd : ¬ ((ℓ : ℤ) ∣ K.det) := by
    intro hd
    have h0 : φ K.det = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hd
    rw [RingHom.map_det φ K] at h0
    change (K.map φ).det = 0 at h0
    rw [hK_map] at h0
    exact hKF_det h0
  have hprime_int : Prime (ℓ : ℤ) :=
    Nat.prime_iff_prime_int.mp (Fact.out : ℓ.Prime)
  have hcop : IsCoprime ((ℓ : ℤ) ^ 14) K.det :=
    (hprime_int.coprime_iff_not_dvd.mpr hK_ndvd).pow_left
  exact hcop.dvd_of_dvd_mul_right hdvd_prod

private lemma det_full_eq_zero (Q : ℕ) (hQ : (Nat.factorial 30 + 1) ^ 10 ≤ Q)
    (hsq : Squarefree Q) (S : Finset (ℤ × ℤ))
    (hbounds : ∀ z ∈ S, 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) ∧
      0 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ (Q : ℝ) ^ ((87 : ℝ) / 100))
    (hcongs : ∀ ℓ ∈ Q.primeFactors,
      ∃ a₁ a₀ b₁ b₀ : ℤ,
        (¬ ((ℓ : ℤ) ∣ a₁ ∧ (ℓ : ℤ) ∣ a₀ ∧ (ℓ : ℤ) ∣ b₁ ∧ (ℓ : ℤ) ∣ b₀)) ∧
        ∀ z ∈ S, (ℓ : ℤ) ∣ ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀)))
    (pts : ColIdx → ℤ × ℤ) (hpts : ∀ i, pts i ∈ S) :
    (Matrix.of (fun i j => colVal (pts i) j)).det = 0 := by
  have hQ2 : 2 ≤ Q := by
    have h1 : 1 ≤ Nat.factorial 30 := Nat.factorial_pos 30
    have h2 : 2 ≤ Nat.factorial 30 + 1 := by omega
    have h3 : Nat.factorial 30 + 1 ≤ (Nat.factorial 30 + 1) ^ 10 :=
      Nat.le_self_pow (by norm_num) _
    omega
  set D : ℤ := (Matrix.of (fun i j => colVal (pts i) j)).det
  have hdvd_int : ((Q : ℤ) ^ 14) ∣ D := by
    have hprod_eq : ∏ ℓ ∈ Q.primeFactors, ((ℓ : ℤ) ^ 14) = (Q : ℤ) ^ 14 := by
      rw [Finset.prod_pow]
      have hsq' : (∏ ℓ ∈ Q.primeFactors, (ℓ : ℤ)) = (Q : ℤ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      rw [hsq']
    rw [← hprod_eq]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro p hp q hq hpq
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hndvd : ¬ ((p : ℤ) ∣ (q : ℤ)) := fun h =>
        hpq ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp (Int.ofNat_dvd.mp h))
      exact (((Nat.prime_iff_prime_int.mp hpp).coprime_iff_not_dvd.mpr hndvd).pow_left).pow_right
    · intro ℓ hℓ
      have : Fact ℓ.Prime := ⟨Nat.prime_of_mem_primeFactors hℓ⟩
      obtain ⟨a₁, a₀, b₁, b₀, hnz, hcong⟩ := hcongs ℓ hℓ
      exact prime_pow_dvd_det_full ℓ pts a₁ a₀ b₁ b₀ hnz (fun i => hcong (pts i) (hpts i))
  have hdvd_nat : Q ^ 14 ∣ D.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd_int
  have hfact_lt : ((Nat.factorial 30 : ℝ)) < (Q : ℝ) ^ ((11 : ℝ) / 100) := by
    set N : ℕ := Nat.factorial 30 + 1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hNQ : (N : ℝ) ^ (10 : ℕ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have h1 : ((N : ℝ) ^ (10 : ℝ)) ^ ((11 : ℝ) / 100) ≤ (Q : ℝ) ^ ((11 : ℝ) / 100) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hNQ
    have h2 : ((N : ℝ) ^ (10 : ℝ)) ^ ((11 : ℝ) / 100) = (N : ℝ) ^ ((11 : ℝ) / 10) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : (N : ℝ) ≤ (N : ℝ) ^ ((11 : ℝ) / 10) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h4 : (Nat.factorial 30 : ℝ) < (N : ℝ) := by
      dsimp [N]; push_cast; linarith
    linarith
  have hle := abs_det_submatrix_le Q hQ2 pts id Function.injective_id (fun i => hbounds (pts i) (hpts i))
  have hcard30 : Fintype.card ColIdx = 30 := by simp [ColIdx]
  rw [hcard30] at hle
  have hlt : |(D : ℝ)| < (Q : ℝ) ^ (14 : ℕ) := by
    calc |(D : ℝ)| ≤ (Nat.factorial 30 : ℝ) * (Q : ℝ) ^ ((1389 : ℝ) / 100) := hle
      _ < (Q : ℝ) ^ ((11 : ℝ) / 100) * (Q : ℝ) ^ ((1389 : ℝ) / 100) :=
          mul_lt_mul_of_pos_right hfact_lt (Real.rpow_pos_of_pos (by positivity) _)
      _ = (Q : ℝ) ^ ((11 : ℝ) / 100 + (1389 : ℝ) / 100) := by
          rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < Q))]
      _ = (Q : ℝ) ^ (14 : ℕ) := by norm_num
  by_contra hD0
  have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hD0
  have hle_nat : Q ^ 14 ≤ D.natAbs := Nat.le_of_dvd hpos hdvd_nat
  have hle_real : (Q : ℝ) ^ (14 : ℕ) ≤ |(D : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hle_nat
  linarith

/-! ## Section 4: Extracting a nonzero bounded integer polynomial relation -/

private lemma exists_poly_relation (Q : ℕ) (hQ : (Nat.factorial 30 + 1) ^ 10 ≤ Q)
    (hsq : Squarefree Q) (S : Finset (ℤ × ℤ))
    (hbounds : ∀ z ∈ S, 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) ∧
      0 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ (Q : ℝ) ^ ((87 : ℝ) / 100))
    (hcongs : ∀ ℓ ∈ Q.primeFactors,
      ∃ a₁ a₀ b₁ b₀ : ℤ,
        (¬ ((ℓ : ℤ) ∣ a₁ ∧ (ℓ : ℤ) ∣ a₀ ∧ (ℓ : ℤ) ∣ b₁ ∧ (ℓ : ℤ) ∣ b₀)) ∧
        ∀ z ∈ S, (ℓ : ℤ) ∣ ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀))) :
    ∃ P₀ P₁ : ℤ[X],
      (P₀ ≠ 0 ∨ P₁ ≠ 0) ∧
      P₀.natDegree ≤ 14 ∧ P₁.natDegree ≤ 14 ∧
      (∀ k, |(P₀.coeff k : ℝ)| ≤ (Q : ℝ) ^ (14 : ℕ)) ∧
      (∀ k, |(P₁.coeff k : ℝ)| ≤ (Q : ℝ) ^ (14 : ℕ)) ∧
      ∀ z ∈ S, P₁.eval z.1 * z.2 + P₀.eval z.1 = 0 := by
  classical
  have hQ2 : 2 ≤ Q := by
    have h1 : 1 ≤ Nat.factorial 30 := Nat.factorial_pos 30
    have h2 : Nat.factorial 30 + 1 ≤ (Nat.factorial 30 + 1) ^ 10 :=
      Nat.le_self_pow (by norm_num) _
    omega
  have hfull_zero : ∀ (pts : ColIdx → ℤ × ℤ), (∀ i, pts i ∈ S) →
      (Matrix.of (fun i j => colVal (pts i) j)).det = 0 :=
    fun pts hpts => det_full_eq_zero Q hQ hsq S hbounds hcongs pts hpts
  let P : ℕ → Prop := fun k =>
    ∃ (rows : Fin k → ℤ × ℤ) (cols : Fin k → ColIdx),
      (∀ i, rows i ∈ S) ∧
      (Matrix.of (fun i j => colVal (rows i) (cols j))).det ≠ 0
  have hP30 : ¬ P 30 := by
    rintro ⟨rows, cols, hrows, hdet⟩
    have hcols_inj : Function.Injective cols := by
      intro a b hab
      by_contra hne
      apply hdet
      exact Matrix.det_zero_of_column_eq hne (fun i => by simp [hab])
    have hcard : Fintype.card (Fin 30) = Fintype.card ColIdx := by simp [ColIdx]
    have hcols_bij : Function.Bijective cols :=
      (Fintype.bijective_iff_injective_and_card cols).mpr ⟨hcols_inj, hcard⟩
    let e : Fin 30 ≃ ColIdx := Equiv.ofBijective cols hcols_bij
    have hsub : Matrix.of (fun i j => colVal (rows i) (cols j)) =
        (Matrix.of (fun i j => colVal (rows (e.symm i)) j)).submatrix e e := by
      ext i j
      simp [e]
    rw [hsub, Matrix.det_submatrix_equiv_self] at hdet
    exact hdet (hfull_zero (fun i => rows (e.symm i)) (fun i => hrows _))
  let R : Finset ℕ := (Finset.range 30).filter P
  have h0R : 0 ∈ R := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (by norm_num), Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    simp
  set r : ℕ := R.max' ⟨0, h0R⟩
  have hr_mem : r ∈ R := Finset.max'_mem R ⟨0, h0R⟩
  have hr_lt : r < 30 := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  have hr_P : P r := (Finset.mem_filter.mp hr_mem).2
  have hr_succ_not : ¬ P (r + 1) := by
    by_cases h30 : r + 1 = 30
    · rw [h30]; exact hP30
    · intro hP1
      have hmem : r + 1 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP1⟩
      have hle : r + 1 ≤ r := Finset.le_max' R (r + 1) hmem
      omega
  obtain ⟨rows, cols, hrows, hdet_r⟩ := hr_P
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    by_contra hne
    apply hdet_r
    exact Matrix.det_zero_of_column_eq hne (fun i => by simp [hab])
  have hex_j0 : ∃ j₀ : ColIdx, j₀ ∉ Set.range cols := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective cols := fun j => hall j
    have hle : Fintype.card ColIdx ≤ Fintype.card (Fin r) :=
      Fintype.card_le_of_surjective cols hsurj
    have h30 : Fintype.card ColIdx = 30 := by simp [ColIdx]
    rw [h30, Fintype.card_fin] at hle
    omega
  obtain ⟨j₀, hj₀⟩ := hex_j0
  let cols' : Fin (r + 1) → ColIdx := Fin.cons j₀ cols
  have hcols'_inj : Function.Injective cols' := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
    · rfl
    · simp only [cols', Fin.cons_zero, Fin.cons_succ] at hab
      exact absurd ⟨b', hab.symm⟩ hj₀
    · simp only [cols', Fin.cons_zero, Fin.cons_succ] at hab
      exact absurd ⟨a', hab⟩ hj₀
    · simp only [cols', Fin.cons_succ] at hab
      exact congrArg Fin.succ (hcols_inj hab)
  let c : Fin (r + 1) → ℤ := fun k =>
    (-1) ^ (k : ℕ) * (Matrix.of (fun i j => colVal (rows i) (cols' (k.succAbove j)))).det
  have hc0 : c 0 ≠ 0 := by
    have h0 : c 0 = (Matrix.of (fun i j => colVal (rows i) (cols j))).det := by
      simp [c, cols']
    rw [h0]
    exact hdet_r
  have hfact_lt : ((Nat.factorial 30 : ℝ)) < (Q : ℝ) ^ ((11 : ℝ) / 100) := by
    set N : ℕ := Nat.factorial 30 + 1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hNQ : (N : ℝ) ^ (10 : ℕ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have h1 : ((N : ℝ) ^ (10 : ℝ)) ^ ((11 : ℝ) / 100) ≤ (Q : ℝ) ^ ((11 : ℝ) / 100) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hNQ
    have h2 : ((N : ℝ) ^ (10 : ℝ)) ^ ((11 : ℝ) / 100) = (N : ℝ) ^ ((11 : ℝ) / 10) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : (N : ℝ) ≤ (N : ℝ) ^ ((11 : ℝ) / 10) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h4 : (Nat.factorial 30 : ℝ) < (N : ℝ) := by
      dsimp [N]; push_cast; linarith
    linarith
  have hc_bound : ∀ k : Fin (r + 1), |(c k : ℝ)| ≤ (Q : ℝ) ^ (14 : ℕ) := by
    intro k
    have hsub_inj : Function.Injective (fun j : Fin r => cols' (k.succAbove j)) :=
      hcols'_inj.comp (Fin.succAbove_right_injective)
    have hle := abs_det_submatrix_le Q hQ2 rows (fun j => cols' (k.succAbove j)) hsub_inj
      (fun i => hbounds (rows i) (hrows i))
    rw [Fintype.card_fin] at hle
    have hsign : |((-1 : ℝ) ^ (k : ℕ))| = 1 := by simp
    have hck : |(c k : ℝ)| =
        |(((Matrix.of (fun i j => colVal (rows i) (cols' (k.succAbove j)))).det : ℤ) : ℝ)| := by
      dsimp [c]
      push_cast
      rw [abs_mul, hsign, one_mul]
    rw [hck]
    have hr_fact : (Nat.factorial r : ℝ) ≤ (Nat.factorial 30 : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : r ≤ 30)
    calc |(((Matrix.of (fun i j => colVal (rows i) (cols' (k.succAbove j)))).det : ℤ) : ℝ)|
        ≤ (Nat.factorial r : ℝ) * (Q : ℝ) ^ ((1389 : ℝ) / 100) := hle
      _ ≤ (Nat.factorial 30 : ℝ) * (Q : ℝ) ^ ((1389 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_right hr_fact (by positivity)
      _ ≤ (Q : ℝ) ^ ((11 : ℝ) / 100) * (Q : ℝ) ^ ((1389 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_right hfact_lt.le (by positivity)
      _ = (Q : ℝ) ^ ((11 : ℝ) / 100 + (1389 : ℝ) / 100) := by
          rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < Q))]
      _ = (Q : ℝ) ^ (14 : ℕ) := by norm_num
  let v : ColIdx → ℤ := fun j => ∑ k : Fin (r + 1), if cols' k = j then c k else 0
  have hv_apply : ∀ k : Fin (r + 1), v (cols' k) = c k := by
    intro k
    dsimp [v]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hne; rw [ite_eq_right]; intro heq; exact absurd (hcols'_inj heq) hne
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 j₀
    have hj0' : cols' 0 = j₀ := rfl
    rw [← hj0', hv_apply 0] at this
    exact hc0 this
  have hv_bound : ∀ j : ColIdx, |(v j : ℝ)| ≤ (Q : ℝ) ^ (14 : ℕ) := by
    intro j
    by_cases hmem : ∃ k : Fin (r + 1), cols' k = j
    · obtain ⟨k, rfl⟩ := hmem
      rw [hv_apply k]
      exact hc_bound k
    · have hv0 : v j = 0 := by
        dsimp [v]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [ite_eq_right]
        intro hk
        exact absurd ⟨k, hk⟩ hmem
      rw [hv0, Int.cast_zero, abs_zero]
      positivity
  have hv_ortho : ∀ z ∈ S, ∑ j : ColIdx, colVal z j * v j = 0 := by
    intro z hz
    have hsum_eq : ∑ j : ColIdx, colVal z j * v j =
        ∑ k : Fin (r + 1), colVal z (cols' k) * c k := by
      calc ∑ j : ColIdx, colVal z j * v j
          = ∑ j : ColIdx, ∑ k : Fin (r + 1),
              if cols' k = j then colVal z j * c k else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [v, Finset.mul_sum, mul_ite]
        _ = ∑ k : Fin (r + 1), ∑ j : ColIdx,
              if cols' k = j then colVal z j * c k else 0 := Finset.sum_comm
        _ = ∑ k : Fin (r + 1), colVal z (cols' k) * c k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single (cols' k)]
            · simp
            · intro j _ hne; rw [ite_eq_right]; intro heq; exact absurd heq.symm hne
            · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq]
    let rows' : Fin (r + 1) → ℤ × ℤ := Fin.cons z rows
    set A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
      Matrix.of (fun i j => colVal (rows' i) (cols' j))
    have hAdet0 : A.det = 0 := by
      by_contra hne
      apply hr_succ_not
      refine ⟨rows', cols', ?_, hne⟩
      intro i
      refine Fin.cases hz hrows i
    rw [Matrix.det_succ_row_zero] at hAdet0
    have hmatch : ∑ k : Fin (r + 1), (-1) ^ (k : ℕ) * A 0 k *
        (A.submatrix Fin.succ k.succAbove).det =
        ∑ k : Fin (r + 1), colVal z (cols' k) * c k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hA0 : A 0 k = colVal z (cols' k) := by simp [A, rows']
      have hAsub : A.submatrix Fin.succ k.succAbove =
          Matrix.of (fun i j => colVal (rows i) (cols' (k.succAbove j))) := by
        ext i j; simp [A, rows']
      rw [hA0, hAsub]
      dsimp [c]
      ring
    rw [← hmatch]
    exact hAdet0
  let P₀ : ℤ[X] := ∑ h : Fin 15, Polynomial.C (v (Sum.inl h)) * Polynomial.X ^ (h : ℕ)
  let P₁ : ℤ[X] := ∑ h : Fin 15, Polynomial.C (v (Sum.inr h)) * Polynomial.X ^ (h : ℕ)
  have hP₀_coeff : ∀ k : ℕ, P₀.coeff k =
      if hk : k < 15 then v (Sum.inl ⟨k, hk⟩) else 0 := by
    intro k
    dsimp [P₀]
    rw [coeff_finset_sum]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro h _ hne; rw [ite_eq_right]; intro heq; exact absurd (Fin.ext heq.symm) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun h _ => ?_
      rw [ite_eq_right]; intro; omega
  have hP₁_coeff : ∀ k : ℕ, P₁.coeff k =
      if hk : k < 15 then v (Sum.inr ⟨k, hk⟩) else 0 := by
    intro k
    dsimp [P₁]
    rw [coeff_finset_sum]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro h _ hne; rw [ite_eq_right]; intro heq; exact absurd (Fin.ext heq.symm) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun h _ => ?_
      rw [ite_eq_right]; intro; omega
  refine ⟨P₀, P₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hboth
    push Not at hboth
    apply hv_ne
    ext j
    cases j with
    | inl h =>
      have := congrArg (fun p : ℤ[X] => p.coeff h.val) hboth.1
      rw [hP₀_coeff, dite_eq_left h.isLt, Polynomial.coeff_zero] at this
      exact this
    | inr h =>
      have := congrArg (fun p : ℤ[X] => p.coeff h.val) hboth.2
      rw [hP₁_coeff, dite_eq_left h.isLt, Polynomial.coeff_zero] at this
      exact this
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hP₀_coeff, dite_eq_right (fun _ => by omega)]
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hP₁_coeff, dite_eq_right (fun _ => by omega)]
  · intro k
    rw [hP₀_coeff]
    split_ifs with hk
    · exact hv_bound _
    · simp only [Int.cast_zero, abs_zero]; positivity
  · intro k
    rw [hP₁_coeff]
    split_ifs with hk
    · exact hv_bound _
    · simp only [Int.cast_zero, abs_zero]; positivity
  · intro z hz
    have h0 := hv_ortho z hz
    rw [Fintype.sum_sum_type] at h0
    have hev0 : P₀.eval z.1 = ∑ h : Fin 15, colVal z (Sum.inl h) * v (Sum.inl h) := by
      dsimp [P₀, colVal]
      rw [eval_finset_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp [mul_comm]
    have hev1 : P₁.eval z.1 * z.2 = ∑ h : Fin 15, colVal z (Sum.inr h) * v (Sum.inr h) := by
      dsimp [P₁, colVal]
      rw [eval_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    linarith

/-! ## Section 5: Reduction to a coprime primitive pair -/

private lemma reduce_coprime_pair (P₀ P₁ : ℤ[X]) (hP₁ : P₁ ≠ 0) :
    ∃ G P₀' P₁' : ℤ[X],
      G ≠ 0 ∧ P₁' ≠ 0 ∧ G ∣ P₁ ∧ P₀' ∣ P₀ ∧ P₁' ∣ P₁ ∧ (P₀ = 0 → P₀' = 0) ∧
      IsCoprime (P₀'.map (Int.castRingHom ℚ)) (P₁'.map (Int.castRingHom ℚ)) ∧
      (∀ q : ℕ, q.Prime → ¬ ((∀ k, (q : ℤ) ∣ P₀'.coeff k) ∧ (∀ k, (q : ℤ) ∣ P₁'.coeff k))) ∧
      ∀ n y : ℤ, P₁.eval n * y + P₀.eval n = 0 → G.eval n ≠ 0 →
        P₁'.eval n * y + P₀'.eval n = 0 := by
  set φ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hφ_inj : Function.Injective φ := Int.cast_injective
  set q₀ : ℚ[X] := P₀.map φ
  set q₁ : ℚ[X] := P₁.map φ
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0
    exact hP₁ (Polynomial.map_injective φ hφ_inj (by simpa [q₁] using h0))
  set gQ : ℚ[X] := EuclideanDomain.gcd q₀ q₁
  have hgQ_dvd0 : gQ ∣ q₀ := EuclideanDomain.gcd_dvd_left q₀ q₁
  have hgQ_dvd1 : gQ ∣ q₁ := EuclideanDomain.gcd_dvd_right q₀ q₁
  have hgQ_ne : gQ ≠ 0 := ne_zero_of_dvd_ne_zero hq₁_ne hgQ_dvd1
  set gZ : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) gQ
  obtain ⟨b, hb_mem, hb_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) gQ
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hgZ_map : gZ.map φ = Polynomial.C (b : ℚ) * gQ := by
    have h1 : gZ.map (algebraMap ℤ ℚ) = b • gQ := hb_eq
    have h2 : algebraMap ℤ ℚ = φ := rfl
    rw [h2] at h1
    rw [h1, Algebra.smul_def, Polynomial.algebraMap_apply]
    rfl
  have hgZ_ne : gZ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hgZ_map
    have hbQ : Polynomial.C (b : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (by exact_mod_cast hb_ne)
    exact (mul_ne_zero hbQ hgQ_ne) hgZ_map.symm
  set G : ℤ[X] := gZ.primPart
  have hG_prim : G.IsPrimitive := gZ.isPrimitive_primPart
  have hG_ne : G ≠ 0 := gZ.primPart_ne_zero
  have hgZ_cont_ne : gZ.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hgZ_ne
  set u : ℚ := (b : ℚ) / (gZ.content : ℚ)
  have hu_ne : u ≠ 0 := div_ne_zero (by exact_mod_cast hb_ne) (by exact_mod_cast hgZ_cont_ne)
  have hG_map : G.map φ = Polynomial.C u * gQ := by
    have hfac := gZ.eq_C_content_mul_primPart
    have hmap := congrArg (Polynomial.map φ) hfac
    rw [Polynomial.map_mul, Polynomial.map_C, hgZ_map] at hmap
    change Polynomial.C (b : ℚ) * gQ = Polynomial.C (gZ.content : ℚ) * G.map φ at hmap
    have hcQ : (gZ.content : ℚ) ≠ 0 := by exact_mod_cast hgZ_cont_ne
    have hC_inv : Polynomial.C (gZ.content : ℚ)⁻¹ *
        (Polynomial.C (gZ.content : ℚ) * G.map φ) = G.map φ := by
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcQ, Polynomial.C_1, one_mul]
    rw [← hC_inv, ← hmap, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    dsimp [u]
    ring
  have hG_dvd_q0 : G.map φ ∣ q₀ := by
    obtain ⟨t, ht⟩ := hgQ_dvd0
    refine ⟨Polynomial.C u⁻¹ * t, ?_⟩
    rw [hG_map, ht]
    symm
    calc Polynomial.C u * gQ * (Polynomial.C u⁻¹ * t)
        = (Polynomial.C u * Polynomial.C u⁻¹) * (gQ * t) := by ring
      _ = gQ * t := by rw [← Polynomial.C_mul, mul_inv_cancel₀ hu_ne, Polynomial.C_1, one_mul]
  have hG_dvd_q1 : G.map φ ∣ q₁ := by
    obtain ⟨t, ht⟩ := hgQ_dvd1
    refine ⟨Polynomial.C u⁻¹ * t, ?_⟩
    rw [hG_map, ht]
    symm
    calc Polynomial.C u * gQ * (Polynomial.C u⁻¹ * t)
        = (Polynomial.C u * Polynomial.C u⁻¹) * (gQ * t) := by ring
      _ = gQ * t := by rw [← Polynomial.C_mul, mul_inv_cancel₀ hu_ne, Polynomial.C_1, one_mul]
  have hG_dvd_P0 : G ∣ P₀ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast G P₀ hG_prim).mpr hG_dvd_q0
  have hG_dvd_P1 : G ∣ P₁ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast G P₁ hG_prim).mpr hG_dvd_q1
  obtain ⟨Q₀, hQ₀⟩ := hG_dvd_P0
  obtain ⟨Q₁, hQ₁⟩ := hG_dvd_P1
  have hQ₁_ne : Q₁ ≠ 0 := fun h0 => hP₁ (by simp [hQ₁, h0])
  have hQ_coprime : IsCoprime (Q₀.map φ) (Q₁.map φ) := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab q₀ q₁
    set A : ℚ[X] := EuclideanDomain.gcdA q₀ q₁
    set B : ℚ[X] := EuclideanDomain.gcdB q₀ q₁
    change gQ = q₀ * A + q₁ * B at hbez
    have hG_map_ne : G.map φ ≠ 0 := by
      rw [hG_map]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hu_ne) hgQ_ne
    have hmul_eq : G.map φ * 1 =
        G.map φ * (Polynomial.C u * A * Q₀.map φ + Polynomial.C u * B * Q₁.map φ) := by
      have hq0_eq : q₀ = G.map φ * Q₀.map φ := by rw [show q₀ = P₀.map φ from rfl, hQ₀, Polynomial.map_mul]
      have hq1_eq : q₁ = G.map φ * Q₁.map φ := by rw [show q₁ = P₁.map φ from rfl, hQ₁, Polynomial.map_mul]
      calc G.map φ * 1 = Polynomial.C u * gQ := by rw [mul_one, hG_map]
        _ = Polynomial.C u * (q₀ * A + q₁ * B) := by rw [hbez]
        _ = Polynomial.C u * (G.map φ * Q₀.map φ * A + G.map φ * Q₁.map φ * B) := by
            rw [hq0_eq, hq1_eq]
        _ = G.map φ * (Polynomial.C u * A * Q₀.map φ + Polynomial.C u * B * Q₁.map φ) := by ring
    exact ⟨Polynomial.C u * A, Polynomial.C u * B, (mul_left_cancel₀ hG_map_ne hmul_eq).symm⟩
  set d : ℕ := Nat.gcd Q₀.content.natAbs Q₁.content.natAbs
  have hd_pos : 0 < d := by
    have h1 : Q₁.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hQ₁_ne
    exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h1)
  have hd_dvd0 : (d : ℤ) ∣ Q₀.content := by
    exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hd_dvd1 : (d : ℤ) ∣ Q₁.content := by
    exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨P₀', hP₀'⟩ := Polynomial.dvd_content_iff_C_dvd.mp hd_dvd0
  obtain ⟨P₁', hP₁'⟩ := Polynomial.dvd_content_iff_C_dvd.mp hd_dvd1
  have hP₁'_ne : P₁' ≠ 0 := fun h0 => hQ₁_ne (by simp [hP₁', h0])
  refine ⟨G, P₀', P₁', hG_ne, hP₁'_ne, ⟨Q₁, hQ₁⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨G * Polynomial.C (d : ℤ), by rw [hQ₀, hP₀']; ring⟩
  · exact ⟨G * Polynomial.C (d : ℤ), by rw [hQ₁, hP₁']; ring⟩
  · intro hP₀_zero
    have h1 : G * (Polynomial.C (d : ℤ) * P₀') = 0 := by rw [← hP₀', ← hQ₀, hP₀_zero]
    have h2 : Polynomial.C (d : ℤ) * P₀' = 0 := (mul_eq_zero.mp h1).resolve_left hG_ne
    exact (mul_eq_zero.mp h2).resolve_left (Polynomial.C_ne_zero.mpr (by omega))
  · obtain ⟨A, B, hAB⟩ := hQ_coprime
    refine ⟨A * Polynomial.C (d : ℚ), B * Polynomial.C (d : ℚ), ?_⟩
    have h0 : Q₀.map φ = Polynomial.C (d : ℚ) * P₀'.map φ := by
      rw [hP₀', Polynomial.map_mul, Polynomial.map_C]; simp [φ]
    have h1 : Q₁.map φ = Polynomial.C (d : ℚ) * P₁'.map φ := by
      rw [hP₁', Polynomial.map_mul, Polynomial.map_C]; simp [φ]
    rw [h0, h1] at hAB
    linear_combination hAB
  · intro q hq ⟨hd0, hd1⟩
    have hC0 : Polynomial.C (q : ℤ) ∣ P₀' := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      exact hd0
    have hC1 : Polynomial.C (q : ℤ) ∣ P₁' := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      exact hd1
    have hCd0 : Polynomial.C ((d * q : ℕ) : ℤ) ∣ Q₀ := by
      obtain ⟨r0, hr0⟩ := hC0
      refine ⟨r0, ?_⟩
      rw [hP₀', hr0]
      push_cast
      rw [Polynomial.C_mul, mul_assoc]
    have hCd1 : Polynomial.C ((d * q : ℕ) : ℤ) ∣ Q₁ := by
      obtain ⟨r1, hr1⟩ := hC1
      refine ⟨r1, ?_⟩
      rw [hP₁', hr1]
      push_cast
      rw [Polynomial.C_mul, mul_assoc]
    have hnat0 : d * q ∣ Q₀.content.natAbs :=
      Int.ofNat_dvd_left.mp (Polynomial.dvd_content_iff_C_dvd.mpr hCd0)
    have hnat1 : d * q ∣ Q₁.content.natAbs :=
      Int.ofNat_dvd_left.mp (Polynomial.dvd_content_iff_C_dvd.mpr hCd1)
    have hnat_dvd : d * q ∣ d := Nat.dvd_gcd hnat0 hnat1
    have hle : d * q ≤ d := Nat.le_of_dvd hd_pos hnat_dvd
    have hq2 : 2 ≤ q := hq.two_le
    nlinarith
  · intro n y hrel hGn
    have hfac : P₁.eval n * y + P₀.eval n =
        G.eval n * (d : ℤ) * (P₁'.eval n * y + P₀'.eval n) := by
      rw [hQ₀, hQ₁, hP₀', hP₁']
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rw [hfac] at hrel
    have hGd_ne : G.eval n * (d : ℤ) ≠ 0 := mul_ne_zero hGn (by omega)
    exact (mul_eq_zero.mp hrel).resolve_left hGd_ne

/-! ## Section 6: Counting points in the positive-degree and zero-degree cases -/

private lemma card_filter_eval_eq_le (S : Finset (ℤ × ℤ))
    (hinj : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (P : ℤ[X]) (hP : P ≠ 0) :
    (S.filter (fun z => P.eval z.1 = 0)).card ≤ P.natDegree := by
  have hsub : (S.filter (fun z => P.eval z.1 = 0)).image Prod.fst ⊆ P.roots.toFinset := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_filter] at hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hz.2
  have hcard_eq : ((S.filter (fun z => P.eval z.1 = 0)).image Prod.fst).card =
      (S.filter (fun z => P.eval z.1 = 0)).card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    exact hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  calc (S.filter (fun z => P.eval z.1 = 0)).card
      = ((S.filter (fun z => P.eval z.1 = 0)).image Prod.fst).card := hcard_eq.symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P

private lemma abs_det_le_factorial_mul_pow {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (B : ℝ) (_hB : 0 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    |((A.det : ℤ) : ℝ)| ≤ (Nat.factorial k : ℝ) * B ^ k := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  push_cast
  calc |∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, (A (σ i) i : ℝ)|
      ≤ ∑ σ : Equiv.Perm (Fin k), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, (A (σ i) i : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), B ^ k := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul, abs_prod]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        calc ∏ i : Fin k, |(A (σ i) i : ℝ)|
            ≤ ∏ _i : Fin k, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hA _ _)
          _ = B ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (Nat.factorial k : ℝ) * B ^ k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma card_bound_pos_deg (Q : ℕ) (hQ : (Nat.factorial 30 + 1) ^ 10 ≤ Q)
    (S_good : Finset (ℤ × ℤ)) (hinj : ∀ a ∈ S_good, ∀ b ∈ S_good, a.1 = b.1 → a = b)
    (P₀' P₁' : ℤ[X])
    (hdeg0 : P₀'.natDegree ≤ 14) (hdeg1_lo : 1 ≤ P₁'.natDegree) (hdeg1_hi : P₁'.natDegree ≤ 14)
    (hcop : IsCoprime (P₀'.map (Int.castRingHom ℚ)) (P₁'.map (Int.castRingHom ℚ)))
    (hc0 : ∀ k, |(P₀'.coeff k : ℝ)| ≤ (Q : ℝ) ^ (211 : ℕ))
    (hc1 : ∀ k, |(P₁'.coeff k : ℝ)| ≤ (Q : ℝ) ^ (211 : ℕ))
    (hrel : ∀ z ∈ S_good, P₁'.eval z.1 * z.2 + P₀'.eval z.1 = 0)
    (ε C_div : ℝ) (hε : 0 < ε) (hC_div : 0 < C_div)
    (hdiv_bound : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C_div * (m : ℝ) ^ (ε / 6000)) :
    (S_good.card : ℝ) ≤ 28 * C_div * (Q : ℝ) ^ ε := by
  have hQ2 : 2 ≤ Q := by
    have h1 : 1 ≤ Nat.factorial 30 := Nat.factorial_pos 30
    have h2 : Nat.factorial 30 + 1 ≤ (Nat.factorial 30 + 1) ^ 10 :=
      Nat.le_self_pow (by norm_num) _
    omega
  set m : ℕ := P₁'.natDegree
  set n : ℕ := P₀'.natDegree
  set D : ℤ := Polynomial.resultant P₁' P₀' m n
  have hD_ne : D ≠ 0 := by
    intro h0
    set φ : ℤ →+* ℚ := Int.castRingHom ℚ
    have hmap := Polynomial.resultant_map_map P₁' P₀' m n φ
    change (P₁'.map φ).resultant (P₀'.map φ) m n = φ D at hmap
    rw [h0, map_zero] at hmap
    have hm_eq : (P₁'.map φ).natDegree = m :=
      Polynomial.natDegree_map_eq_of_injective
        (show Function.Injective φ from Int.cast_injective) P₁'
    have hn_eq : (P₀'.map φ).natDegree = n :=
      Polynomial.natDegree_map_eq_of_injective
        (show Function.Injective φ from Int.cast_injective) P₀'
    have hres0 : Polynomial.resultant (P₁'.map φ) (P₀'.map φ) = 0 := by
      dsimp [Polynomial.resultant] at hmap ⊢
      rwa [hm_eq, hn_eq]
    have hnotcop := (Polynomial.resultant_eq_zero_iff.mp hres0).2
    exact hnotcop hcop.symm
  have hD_pos : 1 ≤ D.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_ne)
  obtain ⟨A, B, _, _, hAB⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant P₁' P₀' le_rfl le_rfl (Or.inl (by omega))
  have hdvd_D : ∀ z ∈ S_good, (P₁'.eval z.1).natAbs ∈ D.natAbs.divisors := by
    intro z hz
    have hev := congrArg (Polynomial.eval z.1) hAB
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
    change P₁'.eval z.1 * A.eval z.1 + P₀'.eval z.1 * B.eval z.1 = D at hev
    have hP0_eq : P₀'.eval z.1 = -(P₁'.eval z.1 * z.2) := by linarith [hrel z hz]
    have hd : P₁'.eval z.1 ∣ D := by
      refine ⟨A.eval z.1 - z.2 * B.eval z.1, ?_⟩
      rw [← hev, hP0_eq]
      ring
    exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd, by omega⟩
  have hD_bound : (D.natAbs : ℝ) ≤ (Q : ℝ) ^ (6000 : ℕ) := by
    have hentry : ∀ i j : Fin (m + n),
        |((Polynomial.sylvester P₁' P₀' m n i j : ℤ) : ℝ)| ≤ (Q : ℝ) ^ (211 : ℕ) := by
      intro i j
      rw [Polynomial.sylvester, Matrix.of_apply]
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Fin.addCases_left]
        split_ifs
        · exact hc0 _
        · simp only [Int.cast_zero, abs_zero]; positivity
      | right j₁ =>
        simp only [Fin.addCases_right]
        split_ifs
        · exact hc1 _
        · simp only [Int.cast_zero, abs_zero]; positivity
    have hdet_le := abs_det_le_factorial_mul_pow (Polynomial.sylvester P₁' P₀' m n)
      ((Q : ℝ) ^ (211 : ℕ)) (by positivity) hentry
    have hmn_le : m + n ≤ 28 := by omega
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    have h28_le : (Nat.factorial 28 : ℝ) ≤ (Q : ℝ) ^ (92 : ℕ) := by
      have h1 : Nat.factorial 28 ≤ Nat.factorial 30 := Nat.factorial_le (by norm_num)
      have h2 : Nat.factorial 30 + 1 ≤ (Nat.factorial 30 + 1) ^ 10 :=
        Nat.le_self_pow (by norm_num) _
      have h3 : Nat.factorial 28 ≤ Q := by omega
      have h4 : (Nat.factorial 28 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h3
      have h5 : (Q : ℝ) ≤ (Q : ℝ) ^ (92 : ℕ) := by
        simpa using (pow_le_pow_right₀ hQ1 (by norm_num : 1 ≤ 92))
      linarith
    have hnat_abs : (D.natAbs : ℝ) = |(D : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hnat_abs]
    calc |(D : ℝ)|
        ≤ (Nat.factorial (m + n) : ℝ) * ((Q : ℝ) ^ (211 : ℕ)) ^ (m + n) := hdet_le
      _ ≤ (Nat.factorial 28 : ℝ) * ((Q : ℝ) ^ (211 : ℕ)) ^ 28 := by
          have h1 : (Nat.factorial (m + n) : ℝ) ≤ (Nat.factorial 28 : ℝ) := by
            exact_mod_cast Nat.factorial_le hmn_le
          have h2 : ((Q : ℝ) ^ (211 : ℕ)) ^ (m + n) ≤ ((Q : ℝ) ^ (211 : ℕ)) ^ 28 :=
            pow_le_pow_right₀ (one_le_pow₀ hQ1) hmn_le
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (Q : ℝ) ^ (92 : ℕ) * ((Q : ℝ) ^ (211 : ℕ)) ^ 28 :=
          mul_le_mul_of_nonneg_right h28_le (by positivity)
      _ = (Q : ℝ) ^ (6000 : ℕ) := by ring
  have hfiber : ∀ t ∈ D.natAbs.divisors,
      (S_good.filter (fun z => (P₁'.eval z.1).natAbs = t)).card ≤ 28 := by
    intro t _
    have hsub : S_good.filter (fun z => (P₁'.eval z.1).natAbs = t) ⊆
        S_good.filter (fun z => (P₁' - Polynomial.C (t : ℤ)).eval z.1 = 0) ∪
        S_good.filter (fun z => (P₁' - Polynomial.C (-(t : ℤ))).eval z.1 = 0) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases Int.natAbs_eq (P₁'.eval z.1) with hpos | hneg
      · left
        refine ⟨hz.1, ?_⟩
        rw [Polynomial.eval_sub, Polynomial.eval_C, hpos, hz.2, sub_self]
      · right
        refine ⟨hz.1, ?_⟩
        rw [Polynomial.eval_sub, Polynomial.eval_C, hneg, hz.2, sub_self]
    have hdeg_sub : ∀ v : ℤ, (P₁' - Polynomial.C v).natDegree = P₁'.natDegree := by
      intro v
      rw [sub_eq_add_neg, ← Polynomial.C_neg]
      refine Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_
      simp only [Polynomial.natDegree_C]
      exact Nat.pos_of_ne_zero (by omega)
    have hne_sub : ∀ v : ℤ, P₁' - Polynomial.C v ≠ 0 := by
      intro v h0
      have := hdeg_sub v
      rw [h0, Polynomial.natDegree_zero] at this
      omega
    have hcard1 := card_filter_eval_eq_le S_good hinj (P₁' - Polynomial.C (t : ℤ)) (hne_sub _)
    have hcard2 := card_filter_eval_eq_le S_good hinj (P₁' - Polynomial.C (-(t : ℤ))) (hne_sub _)
    rw [hdeg_sub] at hcard1 hcard2
    calc (S_good.filter (fun z => (P₁'.eval z.1).natAbs = t)).card
        ≤ (S_good.filter (fun z => (P₁' - Polynomial.C (t : ℤ)).eval z.1 = 0) ∪
           S_good.filter (fun z => (P₁' - Polynomial.C (-(t : ℤ))).eval z.1 = 0)).card :=
          Finset.card_le_card hsub
      _ ≤ (S_good.filter (fun z => (P₁' - Polynomial.C (t : ℤ)).eval z.1 = 0)).card +
          (S_good.filter (fun z => (P₁' - Polynomial.C (-(t : ℤ))).eval z.1 = 0)).card :=
          Finset.card_union_le _ _
      _ ≤ 28 := by omega
  have hS_le : S_good.card ≤ 28 * D.natAbs.divisors.card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun z : ℤ × ℤ => (P₁'.eval z.1).natAbs)
      (s := S_good) (t := D.natAbs.divisors) hdvd_D
    rw [hpart]
    calc ∑ t ∈ D.natAbs.divisors, (S_good.filter (fun z => (P₁'.eval z.1).natAbs = t)).card
        ≤ ∑ _t ∈ D.natAbs.divisors, 28 := Finset.sum_le_sum hfiber
      _ = 28 * D.natAbs.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdiv := hdiv_bound D.natAbs hD_pos
  have hpow_eq : ((Q : ℝ) ^ (6000 : ℕ)) ^ (ε / 6000) = (Q : ℝ) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  calc (S_good.card : ℝ)
      ≤ 28 * (D.natAbs.divisors.card : ℝ) := by exact_mod_cast hS_le
    _ ≤ 28 * (C_div * (D.natAbs : ℝ) ^ (ε / 6000)) :=
        mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ ≤ 28 * (C_div * ((Q : ℝ) ^ (6000 : ℕ)) ^ (ε / 6000)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hD_bound (by positivity)) hC_div.le) (by norm_num)
    _ = 28 * C_div * (Q : ℝ) ^ ε := by rw [hpow_eq]; ring

private lemma card_bound_zero_deg (Q : ℕ) (S_good : Finset (ℤ × ℤ))
    (hinj : ∀ a ∈ S_good, ∀ b ∈ S_good, a.1 = b.1 → a = b)
    (hbounds : ∀ z ∈ S_good, 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 250))
    (P₀' P₁' : ℤ[X]) (_hP₁'_ne : P₁' ≠ 0) (hdeg0 : P₀'.natDegree ≤ 14) (hdeg1 : P₁'.natDegree = 0)
    (hnocommon : ∀ q : ℕ, q.Prime →
      ¬ ((∀ k, (q : ℤ) ∣ P₀'.coeff k) ∧ (∀ k, (q : ℤ) ∣ P₁'.coeff k)))
    (hrel : ∀ z ∈ S_good, P₁'.eval z.1 * z.2 + P₀'.eval z.1 = 0)
    (p : ℕ) (hp_prime : p.Prime) (hp_gt : 2 * (Q : ℝ) ^ ((1 : ℝ) / 250) < (p : ℝ))
    (a₁ a₀ b₁ b₀ : ℤ) (ha₁ : ¬ ((p : ℤ) ∣ a₁)) (hdet_p : ¬ ((p : ℤ) ∣ (a₁ * b₀ - a₀ * b₁)))
    (hcong_p : ∀ z ∈ S_good, (p : ℤ) ∣ ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀))) :
    S_good.card ≤ 15 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  set c₁ : ℤ := P₁'.coeff 0
  have hP₁'_eq : P₁' = Polynomial.C c₁ := Polynomial.eq_C_of_natDegree_eq_zero hdeg1
  let Lp : (ZMod p)[X] := Polynomial.C (φ a₁) * Polynomial.X + Polynomial.C (φ a₀)
  let Up : (ZMod p)[X] := Polynomial.C (φ b₁) * Polynomial.X + Polynomial.C (φ b₀)
  let P₀p : (ZMod p)[X] := P₀'.map φ
  let H : (ZMod p)[X] := Lp * P₀p + Polynomial.C (φ c₁) * Up
  have hA₁_ne : φ a₁ ≠ 0 := fun h0 => ha₁ ((ZMod.intCast_zmod_eq_zero_iff_dvd a₁ p).mp h0)
  have hH_ne : H ≠ 0 := by
    by_cases hc₁ : φ c₁ = 0
    · have hH_eq : H = Lp * P₀p := by simp [H, hc₁]
      rw [hH_eq]
      have hLp_ne : Lp ≠ 0 := by
        intro h0
        have := congrArg (fun q : (ZMod p)[X] => q.coeff 1) h0
        simp only [Lp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, add_zero, Polynomial.coeff_zero] at this
        exact hA₁_ne this
      have hP₀p_ne : P₀p ≠ 0 := by
        intro h0
        have hc₁_dvd : (p : ℤ) ∣ c₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd c₁ p).mp hc₁
        apply hnocommon p hp_prime
        refine ⟨fun k => ?_, fun k => ?_⟩
        · have hk := congrArg (fun q : (ZMod p)[X] => q.coeff k) h0
          rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hk
        · rw [hP₁'_eq, Polynomial.coeff_C]
          split_ifs
          · exact hc₁_dvd
          · exact dvd_zero _
      exact mul_ne_zero hLp_ne hP₀p_ne
    · let r : ZMod p := -(φ a₀) * (φ a₁)⁻¹
      have hLr : Lp.eval r = 0 := by
        simp only [Lp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, r]
        field_simp [hA₁_ne]
        ring
      have hUr : Up.eval r ≠ 0 := by
        intro h0
        have h1 : φ a₁ * Up.eval r = 0 := by rw [h0, mul_zero]
        have h2 : φ a₁ * Up.eval r = φ (a₁ * b₀ - a₀ * b₁) := by
          simp only [Up, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r, map_sub, map_mul]
          field_simp [hA₁_ne]
          ring
        rw [h2] at h1
        exact hdet_p ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1)
      intro h0
      have hev := congrArg (Polynomial.eval r) h0
      simp only [H, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_zero, hLr, zero_mul, zero_add] at hev
      exact (mul_ne_zero hc₁ hUr) hev
  have hH_deg : H.natDegree ≤ 15 := by
    have hLp_deg : Lp.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hUp_deg : Up.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hP₀p_deg : P₀p.natDegree ≤ 14 := Polynomial.natDegree_map_le.trans hdeg0
    have h1 : (Lp * P₀p).natDegree ≤ 15 :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    have h2 : (Polynomial.C (φ c₁) * Up).natDegree ≤ 15 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  have hroots : ∀ z ∈ S_good, H.eval (φ z.1) = 0 := by
    intro z hz
    have hc1y : c₁ * z.2 = -P₀'.eval z.1 := by
      have hr := hrel z hz
      rw [hP₁'_eq, Polynomial.eval_C] at hr
      linarith
    have hcong' : (p : ℤ) ∣ ((a₁ * z.1 + a₀) * P₀'.eval z.1 + c₁ * (b₁ * z.1 + b₀)) := by
      have hmul : (p : ℤ) ∣ (c₁ * ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀))) :=
        dvd_mul_of_dvd_right (hcong_p z hz) c₁
      have heq : c₁ * ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀)) =
          -((a₁ * z.1 + a₀) * P₀'.eval z.1 + c₁ * (b₁ * z.1 + b₀)) := by
        calc c₁ * ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀))
            = (a₁ * z.1 + a₀) * (c₁ * z.2) - c₁ * (b₁ * z.1 + b₀) := by ring
          _ = (a₁ * z.1 + a₀) * (-P₀'.eval z.1) - c₁ * (b₁ * z.1 + b₀) := by rw [hc1y]
          _ = -((a₁ * z.1 + a₀) * P₀'.eval z.1 + c₁ * (b₁ * z.1 + b₀)) := by ring
      rw [heq, dvd_neg] at hmul
      exact hmul
    have h0 : φ ((a₁ * z.1 + a₀) * P₀'.eval z.1 + c₁ * (b₁ * z.1 + b₀)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hcong'
    have hev_map : P₀p.eval (φ z.1) = φ (P₀'.eval z.1) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    simp only [H, Lp, Up, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, hev_map]
    simpa [map_add, map_mul] using h0
  have hinj_mod : Set.InjOn (fun z : ℤ × ℤ => φ z.1) (S_good : Set (ℤ × ℤ)) := by
    intro a ha b hb hab
    have hdvd : (p : ℤ) ∣ (a.1 - b.1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      simp only [Int.cast_sub]
      exact sub_eq_zero.mpr hab
    have ha_b := hbounds a ha
    have hb_b := hbounds b hb
    have habs_lt : |((a.1 - b.1 : ℤ) : ℝ)| < (p : ℝ) := by
      have h1 : |((a.1 - b.1 : ℤ) : ℝ)| ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) := by
        rw [Int.cast_sub, abs_le]
        constructor <;> linarith
      have hQpow_nonneg : (0 : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) := by positivity
      linarith
    have hdiff0 : a.1 - b.1 = 0 := by
      by_contra hne
      have hle : p ≤ (a.1 - b.1).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.ofNat_dvd_left.mp hdvd)
      have hle_r : (p : ℝ) ≤ |((a.1 - b.1 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hle
      linarith
    exact hinj a ha b hb (sub_eq_zero.mp hdiff0)
  have hsub : S_good.image (fun z => φ z.1) ⊆ H.roots.toFinset := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hH_ne]
    exact hroots z hz
  calc S_good.card
      = (S_good.image (fun z => φ z.1)).card := (Finset.card_image_of_injOn hinj_mod).symm
    _ ≤ H.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ H.roots.card := Multiset.toFinset_card_le _
    _ ≤ H.natDegree := Polynomial.card_roots' H
    _ ≤ 15 := hH_deg

/-! ## Section 7: Coordinate shift and main theorem -/

private lemma short_rect_shifted (ε C_div : ℝ) (hε : 0 < ε) (hC_div : 0 < C_div)
    (hdiv_bound : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C_div * (m : ℝ) ^ (ε / 6000))
    (Q : ℕ) (hQ : (Nat.factorial 30 + 1) ^ 10 ≤ Q) (hsq : Squarefree Q)
    (S : Finset (ℤ × ℤ))
    (hinj : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (hbounds : ∀ z ∈ S, 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) ∧
      0 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ (Q : ℝ) ^ ((87 : ℝ) / 100))
    (hcongs : ∀ ℓ ∈ Q.primeFactors,
      ∃ a₁ a₀ b₁ b₀ : ℤ,
        (¬ ((ℓ : ℤ) ∣ a₁ ∧ (ℓ : ℤ) ∣ a₀ ∧ (ℓ : ℤ) ∣ b₁ ∧ (ℓ : ℤ) ∣ b₀)) ∧
        ∀ z ∈ S, (ℓ : ℤ) ∣ ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀)))
    (hspecial : ∃ p ∈ Q.primeFactors, 2 * (Q : ℝ) ^ ((1 : ℝ) / 250) < (p : ℝ) ∧
      ∃ a₁ a₀ b₁ b₀ : ℤ,
        ¬ ((p : ℤ) ∣ a₁) ∧
        ¬ ((p : ℤ) ∣ (a₁ * b₀ - a₀ * b₁)) ∧
        ∀ z ∈ S, (p : ℤ) ∣ ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀))) :
    (S.card : ℝ) ≤ (29 + 28 * C_div) * (Q : ℝ) ^ ε := by
  have hQ2 : 2 ≤ Q := by
    have h1 : 1 ≤ Nat.factorial 30 := Nat.factorial_pos 30
    have h2 : Nat.factorial 30 + 1 ≤ (Nat.factorial 30 + 1) ^ 10 :=
      Nat.le_self_pow (by norm_num) _
    omega
  have hQeps : (1 : ℝ) ≤ (Q : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Q)) hε.le
  obtain ⟨P₀, P₁, hPne, hdeg0, hdeg1, hc0, hc1, hrel⟩ :=
    exists_poly_relation Q hQ hsq S hbounds hcongs
  by_cases hP₁ : P₁ = 0
  · have hP₀ : P₀ ≠ 0 := hPne.resolve_right (not_not.mpr hP₁)
    have hfilt : S.filter (fun z => P₀.eval z.1 = 0) = S := by
      refine Finset.filter_true_of_mem fun z hz => ?_
      have hr := hrel z hz
      simpa [hP₁] using hr
    have hcard : S.card ≤ 14 := by
      rw [← hfilt]
      exact (card_filter_eval_eq_le S hinj P₀ hP₀).trans hdeg0
    have hcard_r : (S.card : ℝ) ≤ 29 := by exact_mod_cast (by omega : S.card ≤ 29)
    nlinarith
  · obtain ⟨G, P₀', P₁', hG_ne, hP₁'_ne, hG_dvd, hP₀'_dvd, hP₁'_dvd, hP₀_zero,
        hcop, hnocommon, hrel'⟩ :=
      reduce_coprime_pair P₀ P₁ hP₁
    have hG_deg : G.natDegree ≤ 14 := (Polynomial.natDegree_le_of_dvd hG_dvd hP₁).trans hdeg1
    have hP₁'_deg : P₁'.natDegree ≤ 14 := (Polynomial.natDegree_le_of_dvd hP₁'_dvd hP₁).trans hdeg1
    have hP₀'_deg : P₀'.natDegree ≤ 14 := by
      by_cases hP₀ : P₀ = 0
      · have h0' : P₀' = 0 := hP₀_zero hP₀
        simp [h0']
      · exact (Polynomial.natDegree_le_of_dvd hP₀'_dvd hP₀).trans hdeg0
    set S_bad : Finset (ℤ × ℤ) := S.filter (fun z => G.eval z.1 = 0)
    set S_good : Finset (ℤ × ℤ) := S.filter (fun z => G.eval z.1 ≠ 0)
    have hS_split : S.card = S_bad.card + S_good.card := by
      simpa [S_bad, S_good] using
        (Finset.card_filter_add_card_filter_not (s := S) (p := fun z => G.eval z.1 = 0)).symm
    have hbad_le : S_bad.card ≤ 14 := (card_filter_eval_eq_le S hinj G hG_ne).trans hG_deg
    have hgood_inj : ∀ a ∈ S_good, ∀ b ∈ S_good, a.1 = b.1 → a = b :=
      fun a ha b hb => hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    have hgood_rel : ∀ z ∈ S_good, P₁'.eval z.1 * z.2 + P₀'.eval z.1 = 0 := by
      intro z hz
      rw [Finset.mem_filter] at hz
      exact hrel' z.1 z.2 (hrel z hz.1) hz.2
    by_cases hdeg1' : P₁'.natDegree = 0
    · obtain ⟨p, hp_mem, hp_gt, a₁, a₀, b₁, b₀, ha₁, hdet_p, hcong_p⟩ := hspecial
      have hgood_le : S_good.card ≤ 15 :=
        card_bound_zero_deg Q S_good hgood_inj
          (fun z hz => ⟨(hbounds z (Finset.mem_filter.mp hz).1).1,
                        (hbounds z (Finset.mem_filter.mp hz).1).2.1⟩)
          P₀' P₁' hP₁'_ne hP₀'_deg hdeg1' hnocommon hgood_rel
          p (Nat.prime_of_mem_primeFactors hp_mem) hp_gt a₁ a₀ b₁ b₀ ha₁ hdet_p
          (fun z hz => hcong_p z (Finset.mem_filter.mp hz).1)
      have hcard_r : (S.card : ℝ) ≤ 29 := by exact_mod_cast (by omega : S.card ≤ 29)
      nlinarith
    · have hdeg1_pos : 1 ≤ P₁'.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg1'
      have h3_14_le : (3 : ℝ) ^ 14 ≤ (Q : ℝ) := by
        have h1 : 3 ^ 2 ≤ Nat.factorial 4 := by norm_num [Nat.factorial]
        have h2 : Nat.factorial 4 ≤ Nat.factorial 30 := Nat.factorial_le (by norm_num)
        have h3 : (3 ^ 2) ^ 10 ≤ (Nat.factorial 30 + 1) ^ 10 :=
          Nat.pow_le_pow_left (by omega) 10
        have h4 : 3 ^ 14 ≤ (3 ^ 2) ^ 10 := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
        exact_mod_cast (h4.trans (h3.trans hQ))
      have hQ14_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ (14 : ℕ) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Q))
      have hc1' : ∀ k, |(P₁'.coeff k : ℝ)| ≤ (Q : ℝ) ^ (211 : ℕ) := by
        intro k
        have hb := coeff_bound_of_dvd P₁' P₁ ((Q : ℝ) ^ (14 : ℕ)) hQ14_ge1 hP₁ hP₁'_dvd hdeg1 hc1 k
        calc |(P₁'.coeff k : ℝ)| ≤ 3 ^ 14 * ((Q : ℝ) ^ (14 : ℕ)) ^ 15 := hb
          _ ≤ (Q : ℝ) * ((Q : ℝ) ^ (14 : ℕ)) ^ 15 :=
              mul_le_mul_of_nonneg_right h3_14_le (by positivity)
          _ = (Q : ℝ) ^ (211 : ℕ) := by ring
      have hc0' : ∀ k, |(P₀'.coeff k : ℝ)| ≤ (Q : ℝ) ^ (211 : ℕ) := by
        intro k
        by_cases hP₀ : P₀ = 0
        · have h0' : P₀' = 0 := hP₀_zero hP₀
          rw [h0', Polynomial.coeff_zero, Int.cast_zero, abs_zero]
          positivity
        · have hb := coeff_bound_of_dvd P₀' P₀ ((Q : ℝ) ^ (14 : ℕ)) hQ14_ge1 hP₀ hP₀'_dvd hdeg0 hc0 k
          calc |(P₀'.coeff k : ℝ)| ≤ 3 ^ 14 * ((Q : ℝ) ^ (14 : ℕ)) ^ 15 := hb
            _ ≤ (Q : ℝ) * ((Q : ℝ) ^ (14 : ℕ)) ^ 15 :=
                mul_le_mul_of_nonneg_right h3_14_le (by positivity)
            _ = (Q : ℝ) ^ (211 : ℕ) := by ring
      have hgood_le := card_bound_pos_deg Q hQ S_good hgood_inj P₀' P₁'
        hP₀'_deg hdeg1_pos hP₁'_deg hcop hc0' hc1' hgood_rel ε C_div hε hC_div hdiv_bound
      have hbad_r : (S_bad.card : ℝ) ≤ 14 := by exact_mod_cast hbad_le
      have hsplit_r : (S.card : ℝ) = (S_bad.card : ℝ) + (S_good.card : ℝ) := by
        exact_mod_cast hS_split
      nlinarith

theorem short_rect_congruences (ε : ℝ) (hε : 0 < ε) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (Q : ℕ), Q₀ ≤ Q → Squarefree Q →
      ∀ (S : Finset (ℤ × ℤ)),
        (∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b) →
        (∃ n₀ : ℤ, ∀ a ∈ S, (n₀ : ℝ) ≤ (a.1 : ℝ) ∧ (a.1 : ℝ) ≤ (n₀ : ℝ) + (Q : ℝ) ^ ((1 : ℝ) / 250)) →
        (∃ y₀ : ℤ, ∀ a ∈ S, (y₀ : ℝ) ≤ (a.2 : ℝ) ∧ (a.2 : ℝ) ≤ (y₀ : ℝ) + (Q : ℝ) ^ ((87 : ℝ) / 100)) →
        (∀ ℓ ∈ Q.primeFactors,
          ∃ a₁ a₀ b₁ b₀ : ℤ,
            (¬ ((ℓ : ℤ) ∣ a₁ ∧ (ℓ : ℤ) ∣ a₀ ∧ (ℓ : ℤ) ∣ b₁ ∧ (ℓ : ℤ) ∣ b₀)) ∧
            ∀ z ∈ S, (ℓ : ℤ) ∣ ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀))) →
        (∃ p ∈ Q.primeFactors, 2 * (Q : ℝ) ^ ((1 : ℝ) / 250) < (p : ℝ) ∧
          ∃ a₁ a₀ b₁ b₀ : ℤ,
            ¬ ((p : ℤ) ∣ a₁) ∧
            ¬ ((p : ℤ) ∣ (a₁ * b₀ - a₀ * b₁)) ∧
            ∀ z ∈ S, (p : ℤ) ∣ ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀))) →
        (S.card : ℝ) ≤ C * (Q : ℝ) ^ ε := by
  obtain ⟨C_div, hC_div, hdiv_bound⟩ := divisors_card_le_rpow (ε / 6000) (by linarith)
  refine ⟨(Nat.factorial 30 + 1) ^ 10, ?_, 29 + 28 * C_div, by linarith, ?_⟩
  · have h1 : 1 ≤ Nat.factorial 30 := Nat.factorial_pos 30
    have h2 : Nat.factorial 30 + 1 ≤ (Nat.factorial 30 + 1) ^ 10 :=
      Nat.le_self_pow (by norm_num) _
    omega
  · intro Q hQ hsq S hinj ⟨n₀, hn₀⟩ ⟨y₀, hy₀⟩ hcongs hspecial
    let shift : ℤ × ℤ → ℤ × ℤ := fun z => (z.1 - n₀, z.2 - y₀)
    have hshift_inj : Function.Injective shift := by
      intro a b hab
      simp only [shift, Prod.mk.injEq] at hab
      exact Prod.ext (by omega) (by omega)
    set S' : Finset (ℤ × ℤ) := S.image shift
    have hcard_eq : S'.card = S.card := Finset.card_image_of_injective S hshift_inj
    rw [← hcard_eq]
    refine short_rect_shifted ε C_div hε hC_div hdiv_bound Q hQ hsq S' ?_ ?_ ?_ ?_
    · intro a ha b hb hab
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
      have h1 : a₀.1 = b₀.1 := by simp only [shift] at hab; omega
      rw [hinj a₀ ha₀ b₀ hb₀ h1]
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      have h1 := hn₀ w hw
      have h2 := hy₀ w hw
      simp only [shift, Int.cast_sub]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro ℓ hℓ
      obtain ⟨a₁, a₀, b₁, b₀, hnz, hcong⟩ := hcongs ℓ hℓ
      set a₁' : ℤ := a₁
      set a₀' : ℤ := a₁ * n₀ + a₀
      set b₁' : ℤ := b₁ - a₁ * y₀
      set b₀' : ℤ := b₁ * n₀ + b₀ - (a₁ * n₀ + a₀) * y₀
      refine ⟨a₁', a₀', b₁', b₀', ?_, ?_⟩
      · rintro ⟨hd1, hd2, hd3, hd4⟩
        apply hnz
        have ha1 : (ℓ : ℤ) ∣ a₁ := hd1
        have ha0 : (ℓ : ℤ) ∣ a₀ := by
          have : a₀ = a₀' - a₁' * n₀ := by dsimp [a₁', a₀']; ring
          rw [this]; exact dvd_sub hd2 (dvd_mul_of_dvd_left hd1 _)
        have hb1 : (ℓ : ℤ) ∣ b₁ := by
          have : b₁ = b₁' + a₁' * y₀ := by dsimp [a₁', b₁']; ring
          rw [this]; exact dvd_add hd3 (dvd_mul_of_dvd_left hd1 _)
        have hb0 : (ℓ : ℤ) ∣ b₀ := by
          have : b₀ = b₀' - b₁ * n₀ + a₀' * y₀ := by dsimp [a₀', b₀']; ring
          rw [this]
          exact dvd_add (dvd_sub hd4 (dvd_mul_of_dvd_left hb1 _)) (dvd_mul_of_dvd_left hd2 _)
        exact ⟨ha1, ha0, hb1, hb0⟩
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        have heq : (a₁' * (w.1 - n₀) + a₀') * (w.2 - y₀) - (b₁' * (w.1 - n₀) + b₀') =
            (a₁ * w.1 + a₀) * w.2 - (b₁ * w.1 + b₀) := by
          dsimp [a₁', a₀', b₁', b₀']; ring
        simpa [shift, heq] using hcong w hw
    · obtain ⟨p, hp_mem, hp_gt, a₁, a₀, b₁, b₀, ha₁, hdet_p, hcong_p⟩ := hspecial
      set a₁' : ℤ := a₁
      set a₀' : ℤ := a₁ * n₀ + a₀
      set b₁' : ℤ := b₁ - a₁ * y₀
      set b₀' : ℤ := b₁ * n₀ + b₀ - (a₁ * n₀ + a₀) * y₀
      refine ⟨p, hp_mem, hp_gt, a₁', a₀', b₁', b₀', ha₁, ?_, ?_⟩
      · have hinv : a₁' * b₀' - a₀' * b₁' = a₁ * b₀ - a₀ * b₁ := by
          dsimp [a₁', a₀', b₁', b₀']; ring
        rwa [hinv]
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        have heq : (a₁' * (w.1 - n₀) + a₀') * (w.2 - y₀) - (b₁' * (w.1 - n₀) + b₀') =
            (a₁ * w.1 + a₀) * w.2 - (b₁ * w.1 + b₀) := by
          dsimp [a₁', a₀', b₁', b₀']; ring
        simpa [shift, heq] using hcong_p w hw

end KcThm16.ShortRect
