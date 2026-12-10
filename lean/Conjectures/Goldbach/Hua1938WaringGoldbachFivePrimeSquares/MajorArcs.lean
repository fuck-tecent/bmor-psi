import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.SingularSeries
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRHLogDeriv
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRHPrimeAP
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.WeylVaughan

namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## Geometry of Major Arcs -/

lemma mem_majorIndex_iff (Q : ℕ) (x : ℕ × ℕ) :
    x ∈ majorIndex Q ↔ 1 ≤ x.1 ∧ x.1 ≤ Q ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 := by
  unfold majorIndex
  simp only [mem_biUnion, mem_Icc, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, hxa⟩
    rcases x with ⟨x1, x2⟩
    simp only [Prod.mk.injEq] at hxa
    rcases hxa with ⟨rfl, rfl⟩
    exact ⟨hq1, hqQ, haq, hcop⟩
  · rintro ⟨h1, hQ, ha, hcop⟩
    exact ⟨x.1, ⟨h1, hQ⟩, x.2, ⟨ha, hcop⟩, rfl⟩

lemma card_majorIndex_le (Q : ℕ) : (majorIndex Q).card ≤ Q ^ 2 := by
  unfold majorIndex
  calc ((Icc 1 Q).biUnion
          (fun q => ((range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a)))).card
      ≤ ∑ q ∈ Icc 1 Q, (((range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))).card :=
        card_biUnion_le
    _ ≤ ∑ _q ∈ Icc 1 Q, Q := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hqQ : q ≤ Q := (mem_Icc.mp hq).2
        calc (((range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))).card
            ≤ ((range q).filter (fun a => Nat.Coprime a q)).card := card_image_le
          _ ≤ (range q).card := card_filter_le _ _
          _ = q := card_range q
          _ ≤ Q := hqQ
    _ = Q ^ 2 := by simp [Nat.card_Icc, sq]

lemma majorArc_subset_Icc (Q N : ℕ) (hQ : 1 ≤ Q) (hN : 2 * Q ^ 3 < N)
    (x : ℕ × ℕ) (hx : x ∈ majorIndex Q) :
    majorArc Q N x.1 x.2 ⊆ Set.Icc (-(Q : ℝ) / (N : ℝ)) (1 - (Q : ℝ) / (N : ℝ)) := by
  obtain ⟨hq1, hqQ, haq, _⟩ := (mem_majorIndex_iff Q x).mp hx
  have hqpos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast (show 0 < x.1 by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by nlinarith [pow_pos (show 0 < Q by omega) 3]
    exact_mod_cast this
  intro α hα
  obtain ⟨hlo, hhi⟩ := hα
  refine ⟨?_, ?_⟩
  · have ha_nn : 0 ≤ (x.2 : ℝ) / (x.1 : ℝ) := by positivity
    have hneg : -(Q : ℝ) / (N : ℝ) = -((Q : ℝ) / (N : ℝ)) := neg_div _ _
    linarith
  · have h2Q2 : 2 * Q ^ 2 < N := by
      have hQ2_le : Q ^ 2 ≤ Q ^ 3 := by nlinarith
      omega
    have hgap : 2 * (Q : ℝ) / (N : ℝ) ≤ ((x.1 : ℝ) - (x.2 : ℝ)) / (x.1 : ℝ) := by
      rw [div_le_div_iff₀ hNpos hqpos]
      have h1 : (1 : ℝ) ≤ (x.1 : ℝ) - (x.2 : ℝ) := by
        have : x.2 + 1 ≤ x.1 := by omega
        have : (x.2 : ℝ) + 1 ≤ (x.1 : ℝ) := by exact_mod_cast this
        linarith
      have h2Q2R : 2 * (Q : ℝ) * (x.1 : ℝ) ≤ (N : ℝ) := by
        have hnat : 2 * Q * x.1 ≤ N := by
          have : 2 * Q * x.1 ≤ 2 * Q ^ 2 := by nlinarith
          omega
        exact_mod_cast hnat
      nlinarith
    have h1eq : 1 - (x.2 : ℝ) / (x.1 : ℝ) = ((x.1 : ℝ) - (x.2 : ℝ)) / (x.1 : ℝ) := by
      field_simp [hqpos.ne']
    have h2div : 2 * (Q : ℝ) / (N : ℝ) = 2 * ((Q : ℝ) / (N : ℝ)) := mul_div_assoc _ _ _
    linarith

lemma majorUnion_subset_Icc (Q N : ℕ) (hQ : 1 ≤ Q) (hN : 2 * Q ^ 3 < N) :
    majorUnion Q N ⊆ Set.Icc (-(Q : ℝ) / (N : ℝ)) (1 - (Q : ℝ) / (N : ℝ)) := by
  intro α hα
  rcases Set.mem_iUnion₂.mp hα with ⟨x, hx, hmem⟩
  exact majorArc_subset_Icc Q N hQ hN x hx hmem

lemma majorArc_disjoint (Q N : ℕ) (hQ : 1 ≤ Q) (hN : 2 * Q ^ 3 < N) :
    Set.Pairwise (↑(majorIndex Q) : Set (ℕ × ℕ))
      (fun x y => Disjoint (majorArc Q N x.1 x.2) (majorArc Q N y.1 y.2)) := by
  intro x hx y hy hxy
  rw [Set.disjoint_left]
  intro α hαx hαy
  obtain ⟨hq1, hqQ1, ha1, hcop1⟩ := (mem_majorIndex_iff Q x).mp hx
  obtain ⟨hq2, hqQ2, ha2, hcop2⟩ := (mem_majorIndex_iff Q y).mp hy
  have hne_cross : (x.2 : ℤ) * (y.1 : ℤ) ≠ (y.2 : ℤ) * (x.1 : ℤ) := by
    intro heq
    have hnat : x.2 * y.1 = y.2 * x.1 := by exact_mod_cast heq
    have h12 : x.1 ∣ y.1 := by
      have hd : x.1 ∣ x.2 * y.1 := ⟨y.2, by linarith⟩
      exact (hcop1.symm).dvd_of_dvd_mul_left hd
    have h21 : y.1 ∣ x.1 := by
      have hd : y.1 ∣ y.2 * x.1 := ⟨x.2, by linarith⟩
      exact (hcop2.symm).dvd_of_dvd_mul_left hd
    have hqeq : x.1 = y.1 := Nat.dvd_antisymm h12 h21
    have haeq : x.2 = y.2 := by
      have : x.2 * x.1 = y.2 * x.1 := by rw [← hqeq] at hnat; exact hnat
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < x.1) this
    exact hxy (Prod.ext hqeq haeq)
  have hq1_pos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast (show 0 < x.1 by omega)
  have hq2_pos : (0 : ℝ) < (y.1 : ℝ) := by exact_mod_cast (show 0 < y.1 by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by nlinarith [pow_pos (show 0 < Q by omega) 3]
    exact_mod_cast this
  have hdiff_ge : 1 / ((x.1 : ℝ) * (y.1 : ℝ)) ≤ |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hne_cross)
    have h1R : (1 : ℝ) ≤ |(x.2 : ℝ) * (y.1 : ℝ) - (y.2 : ℝ) * (x.1 : ℝ)| := by
      have := (show (1 : ℝ) ≤ ((|(x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ)| : ℤ) : ℝ) by
        exact_mod_cast h1)
      simpa [Int.cast_abs, Int.cast_sub, Int.cast_mul] using this
    have hrew : (x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ) =
        ((x.2 : ℝ) * (y.1 : ℝ) - (y.2 : ℝ) * (x.1 : ℝ)) / ((x.1 : ℝ) * (y.1 : ℝ)) := by
      field_simp [hq1_pos.ne', hq2_pos.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
    exact div_le_div_of_nonneg_right h1R (mul_pos hq1_pos hq2_pos).le
  have hdiff_le : |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| ≤ 2 * (Q : ℝ) / (N : ℝ) := by
    have hx_abs : |α - (x.2 : ℝ) / (x.1 : ℝ)| ≤ (Q : ℝ) / (N : ℝ) := by
      rw [abs_le]; constructor <;> linarith [hαx.1, hαx.2]
    have hy_abs : |α - (y.2 : ℝ) / (y.1 : ℝ)| ≤ (Q : ℝ) / (N : ℝ) := by
      rw [abs_le]; constructor <;> linarith [hαy.1, hαy.2]
    have htri : |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| ≤
        |α - (x.2 : ℝ) / (x.1 : ℝ)| + |α - (y.2 : ℝ) / (y.1 : ℝ)| := by
      calc |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)|
          = |-(α - (x.2 : ℝ) / (x.1 : ℝ)) + (α - (y.2 : ℝ) / (y.1 : ℝ))| := by ring_nf
        _ ≤ |-(α - (x.2 : ℝ) / (x.1 : ℝ))| + |α - (y.2 : ℝ) / (y.1 : ℝ)| := abs_add_le _ _
        _ = |α - (x.2 : ℝ) / (x.1 : ℝ)| + |α - (y.2 : ℝ) / (y.1 : ℝ)| := by rw [abs_neg]
    have h2div : 2 * (Q : ℝ) / (N : ℝ) = 2 * ((Q : ℝ) / (N : ℝ)) := mul_div_assoc _ _ _
    linarith
  have hcontra : (N : ℝ) ≤ 2 * (Q : ℝ) * ((x.1 : ℝ) * (y.1 : ℝ)) := by
    have h1 : 1 / ((x.1 : ℝ) * (y.1 : ℝ)) ≤ 2 * (Q : ℝ) / (N : ℝ) := hdiff_ge.trans hdiff_le
    rw [div_le_div_iff₀ (mul_pos hq1_pos hq2_pos) hN_pos] at h1
    linarith
  have hxyQ2 : (x.1 : ℝ) * (y.1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have hnat : x.1 * y.1 ≤ Q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hqQ1 hqQ2
    exact_mod_cast hnat
  have hNR : (2 * Q ^ 3 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-! ## Elementary Summation by Parts and Coprime Split Helpers -/

private lemma abel_sum_complex (N : ℕ) (hN : 1 ≤ N) (a b : ℕ → ℂ) :
    (∑ m ∈ Icc 1 N, a m * b m) =
      (∑ m ∈ Icc 1 N, a m) * b N +
        ∑ M ∈ Icc 1 (N - 1), (∑ m ∈ Icc 1 M, a m) * (b M - b (M + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit1 : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot1 : k + 1 ∉ Icc 1 k := by simp only [mem_Icc]; omega
    have hsplit2 : Icc 1 (k + 1 - 1) = insert k (Icc 1 (k - 1)) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot2 : k ∉ Icc 1 (k - 1) := by simp only [mem_Icc]; omega
    rw [hsplit1, Finset.sum_insert hnot1, Finset.sum_insert hnot1, ih, hsplit2, Finset.sum_insert hnot2]
    ring

private lemma abel_sum_tail_complex (M N : ℕ) (hMN : M < N) (a b : ℕ → ℂ) :
    (∑ m ∈ Icc (M + 1) N, a m * b m) =
      a N * (∑ j ∈ Icc (M + 1) N, b j) +
        ∑ m ∈ Icc (M + 1) (N - 1), (a m - a (m + 1)) * (∑ j ∈ Icc (M + 1) m, b j) := by
  have h1 : M + 1 ≤ N := by omega
  induction N, h1 using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsplit1 : Icc (M + 1) (k + 1) = insert (k + 1) (Icc (M + 1) k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot1 : k + 1 ∉ Icc (M + 1) k := by simp only [mem_Icc]; omega
    have hsplit2 : Icc (M + 1) (k + 1 - 1) = insert k (Icc (M + 1) (k - 1)) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot2 : k ∉ Icc (M + 1) (k - 1) := by simp only [mem_Icc]; omega
    rw [hsplit1, Finset.sum_insert hnot1, Finset.sum_insert hnot1, ih (by omega),
      hsplit2, Finset.sum_insert hnot2]
    ring

private lemma sum_sqrt_diff_eq (M : ℕ) :
    (∑ m ∈ Icc 1 M, (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ))) = Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp only [mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    simp

private lemma floor_real_sqrt_eq (M : ℕ) : Nat.floor (Real.sqrt (M : ℝ)) = Nat.sqrt M := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  constructor
  · rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le M
  · rw [Real.sqrt_lt' (by positivity)]
    have h := Nat.lt_succ_sqrt M
    have hR : (M : ℝ) < ((Nat.sqrt M : ℝ) + 1) * ((Nat.sqrt M : ℝ) + 1) := by exact_mod_cast h
    linarith [show ((Nat.sqrt M : ℝ) + 1) ^ 2 = ((Nat.sqrt M : ℝ) + 1) * ((Nat.sqrt M : ℝ) + 1) by ring]

private lemma sum_vonMangoldt_not_coprime_Icc (q P : ℕ) (hq : 1 ≤ q) (hP : 1 ≤ P) :
    (∑ n ∈ (Icc 1 P).filter (fun n => ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n) ≤
      2 * (Real.log (q : ℝ) + 1) * (Real.log (P : ℝ) + 1) := by
  let S := ((Icc 1 P).filter (fun n => ¬ Nat.Coprime n q)).filter
    (fun n => ArithmeticFunction.vonMangoldt n ≠ 0)
  have hsum_eq : (∑ n ∈ (Icc 1 P).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases h : ArithmeticFunction.vonMangoldt n = 0 <;> simp [h]
  rw [hsum_eq]
  have hlogP_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast hP)
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  let M : ℕ := Nat.log 2 P
  let pairs := q.primeFactors ×ˢ Icc 1 M
  have hsub : S ⊆ pairs.image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨h1, hne⟩ := mem_filter.mp hn
    obtain ⟨hI, hnc⟩ := mem_filter.mp h1
    have hpp : IsPrimePow n := by
      by_contra hnp
      exact hne (by simp [ArithmeticFunction.vonMangoldt_apply, hnp])
    obtain ⟨p, k, hp_nat, hk_pos, rfl⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp_nat
    have hpdvd : p ∣ q := by
      by_contra hnd
      exact hnc ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k)
    have hpk_le : p ^ k ≤ P := (mem_Icc.mp hI).2
    have hk_le : k ≤ M := by
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      exact (Nat.pow_le_pow_left hp.two_le k).trans hpk_le
    exact mem_image.mpr ⟨(p, k), mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩,
      mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩, rfl⟩
  have hsum_le : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤
      ∑ n ∈ pairs.image (fun pk => pk.1 ^ pk.2), ArithmeticFunction.vonMangoldt n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have himg_le : (∑ n ∈ pairs.image (fun pk => pk.1 ^ pk.2), ArithmeticFunction.vonMangoldt n) ≤
      ∑ pk ∈ pairs, ArithmeticFunction.vonMangoldt (pk.1 ^ pk.2) :=
    Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hpairs_le : (∑ pk ∈ pairs, ArithmeticFunction.vonMangoldt (pk.1 ^ pk.2)) ≤
      (M : ℝ) * Real.log (q : ℝ) := by
    rw [Finset.sum_product]
    have hinner : ∀ p ∈ q.primeFactors,
        (∑ k ∈ Icc 1 M, ArithmeticFunction.vonMangoldt (p ^ k)) ≤ (M : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      have hpr : p.Prime := (Nat.mem_primeFactors.mp hp).1
      calc (∑ k ∈ Icc 1 M, ArithmeticFunction.vonMangoldt (p ^ k))
          ≤ ∑ _k ∈ Icc 1 M, Real.log (p : ℝ) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
            rw [ArithmeticFunction.vonMangoldt_apply_pow hk0, ArithmeticFunction.vonMangoldt_apply_prime hpr]
        _ = (M : ℝ) * Real.log (p : ℝ) := by simp [Nat.card_Icc]
    have hprod_le : (∑ p ∈ q.primeFactors, Real.log (p : ℝ)) ≤ Real.log (q : ℝ) := by
      have hprod_eq : (∑ p ∈ q.primeFactors, Real.log (p : ℝ)) =
          Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
      rw [hprod_eq]
      have hdvd : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
      have hpos : 0 < ∏ p ∈ q.primeFactors, p :=
        Finset.prod_pos (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.le_of_dvd (by omega) hdvd)
    calc (∑ p ∈ q.primeFactors, ∑ k ∈ Icc 1 M, ArithmeticFunction.vonMangoldt (p ^ k))
        ≤ ∑ p ∈ q.primeFactors, (M : ℝ) * Real.log (p : ℝ) := Finset.sum_le_sum hinner
      _ = (M : ℝ) * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (M : ℝ) * Real.log (q : ℝ) := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg M)
  have hM_le : (M : ℝ) ≤ 2 * Real.log (P : ℝ) := by
    have hpow : (2 : ℝ) ^ M ≤ (P : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : P ≠ 0)
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
      linarith
    nlinarith
  have hfinal : (M : ℝ) * Real.log (q : ℝ) ≤ 2 * (Real.log (q : ℝ) + 1) * (Real.log (P : ℝ) + 1) := by
    have h1 : (M : ℝ) * Real.log (q : ℝ) ≤ (2 * Real.log (P : ℝ)) * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_right hM_le hlogq_nn
    nlinarith
  exact (hsum_le.trans himg_le).trans (hpairs_le.trans hfinal)

/-! ## Pointwise Major-Arc Approximation of `T_sum` under GRH -/

theorem T_sum_majorArc_approx (hGRH : GRH) :
    ∃ C_maj : ℝ, 0 < C_maj ∧ ∀ (N Q q a : ℕ), 1 ≤ Q → 1 ≤ N → Q ≤ Nat.sqrt N →
      (q, a) ∈ majorIndex Q →
      let P := Nat.sqrt N
      ∀ β : ℝ, |β| ≤ (Q : ℝ) / (N : ℝ) →
        ‖T_sum P ((a : ℝ) / (q : ℝ) + β) -
          (G_gauss q a / (Nat.totient q : ℂ)) * W_kernel N β‖ ≤
          C_maj * (Q : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32) := by
  obtain ⟨C_ap, hCap_pos, hCap⟩ := psiAP_grh_bound hGRH
  refine ⟨18 * C_ap + 2, by positivity, fun N Q q a hQ hN hQP hqa => ?_⟩
  dsimp only
  set P : ℕ := Nat.sqrt N
  have hP1 : 1 ≤ P := hQ.trans hQP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
  have hP2_le_N : P ^ 2 ≤ N := by simpa [P, sq] using Nat.sqrt_le N
  have hN_lt_succ : N < (P + 1) ^ 2 := by simpa [P, sq] using Nat.lt_succ_sqrt N
  obtain ⟨hq1, hqQ, _, _⟩ := (mem_majorIndex_iff Q (q, a)).mp hqa
  have hqP : q ≤ P := hqQ.trans hQP
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hphi_Rpos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos
  have hlogP_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP_ge1
  have hlogq_le_logP : Real.log (q : ℝ) ≤ Real.log (P : ℝ) :=
    Real.log_le_log hq_pos (by exact_mod_cast hqP)
  intro β hβ
  let α : ℝ := (a : ℝ) / (q : ℝ) + β
  -- Split T_sum into coprime and non-coprime parts
  let T_cop : ℂ := ∑ n ∈ (Icc 1 P).filter (fun n => Nat.Coprime n q),
    (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)
  let T_ncop : ℂ := ∑ n ∈ (Icc 1 P).filter (fun n => ¬ Nat.Coprime n q),
    (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)
  have hT_split : T_sum P α = T_cop + T_ncop := by
    unfold T_sum
    exact (Finset.sum_filter_add_sum_filter_not (Icc 1 P) (fun n => Nat.Coprime n q) _).symm
  -- Bound T_ncop
  have hT_ncop : ‖T_ncop‖ ≤ 2 * (Q : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32) := by
    have h1 : ‖T_ncop‖ ≤ ∑ n ∈ (Icc 1 P).filter (fun n => ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n := by
      calc ‖T_ncop‖
          ≤ ∑ n ∈ (Icc 1 P).filter (fun n => ¬ Nat.Coprime n q),
              ‖(ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ := norm_sum_le _ _
        _ = _ := by
            refine Finset.sum_congr rfl (fun n _ => ?_)
            rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h2 := h1.trans (sum_vonMangoldt_not_coprime_Icc q P hq1 hP1)
    have hlogq_le_Q : Real.log (q : ℝ) + 1 ≤ (Q : ℝ) := by
      have hle : Real.log (q : ℝ) ≤ (q : ℝ) - 1 := Real.log_le_sub_one_of_pos hq_pos
      have hqQR : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
      linarith
    have hQ_le_Q2 : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      nlinarith
    have h1_le_P25 : (1 : ℝ) ≤ (P : ℝ) ^ ((25 : ℝ) / 32) := Real.one_le_rpow hP_ge1 (by norm_num)
    calc ‖T_ncop‖ ≤ 2 * (Real.log (q : ℝ) + 1) * (Real.log (P : ℝ) + 1) := h2
      _ ≤ 2 * (Q : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) := by nlinarith
      _ ≤ 2 * (Q : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32) := by
          have hnn : 0 ≤ 2 * (Q : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) := by positivity
          nlinarith
  -- Group T_cop by residue classes r in redRes q
  have hT_cop_eq : T_cop = ∑ r ∈ redRes q,
      ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ)) *
        ∑ n ∈ (Icc 1 P).filter (fun n => n % q = r),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (β * (n : ℝ) ^ 2) := by
    have hmaps : ∀ n ∈ (Icc 1 P).filter (fun n => Nat.Coprime n q), n % q ∈ redRes q := by
      intro n hn
      have hcop : Nat.Coprime n q := (mem_filter.mp hn).2
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (by omega)), ?_⟩
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop
    dsimp only [T_cop]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hrcop : Nat.Coprime r q := (mem_filter.mp hr).2
    have hfib_eq : ((Icc 1 P).filter (fun n => Nat.Coprime n q)).filter (fun n => n % q = r) =
        (Icc 1 P).filter (fun n => n % q = r) := by
      ext n
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hI, _⟩, hmod⟩; exact ⟨hI, hmod⟩
      · rintro ⟨hI, hmod⟩
        refine ⟨⟨hI, ?_⟩, hmod⟩
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod]
        exact hrcop
    rw [hfib_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hmod : n % q = r := (mem_filter.mp hn).2
    have hph : ePhase (α * (n : ℝ) ^ 2) =
        ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ)) * ePhase (β * (n : ℝ) ^ 2) := by
      have hndec : (n : ℝ) = (r : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
        have hnat : n = r + q * (n / q) := by
          have := Nat.mod_add_div n q
          omega
        exact_mod_cast hnat
      have harg : α * (n : ℝ) ^ 2 =
          ((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ) + β * (n : ℝ) ^ 2) +
            ((a * (2 * r * (n / q) + q * (n / q) ^ 2) : ℕ) : ℝ) := by
        dsimp only [α]
        push_cast
        have hstep : ((a : ℝ) / (q : ℝ)) * (n : ℝ) ^ 2 =
            (a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ) +
              (a : ℝ) * (2 * (r : ℝ) * ((n / q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) ^ 2) := by
          rw [hndec]
          field_simp [hq_pos.ne']
          ring
        linarith [show ((a : ℝ) / (q : ℝ) + β) * (n : ℝ) ^ 2 =
          ((a : ℝ) / (q : ℝ)) * (n : ℝ) ^ 2 + β * (n : ℝ) ^ 2 by ring]
      rw [harg, ePhase_add, ePhase_nat, mul_one, ePhase_add]
    rw [hph]
    ring
  have hmain_eq : (G_gauss q a / (Nat.totient q : ℂ)) * W_kernel N β =
      ∑ r ∈ redRes q, ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ)) *
        (W_kernel N β / (Nat.totient q : ℂ)) := by
    rw [G_gauss_eq_sum_redRes, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  -- Per-residue-class summation by parts error
  have hres_bound : ∀ r ∈ redRes q,
      ‖(∑ n ∈ (Icc 1 P).filter (fun n => n % q = r),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (β * (n : ℝ) ^ 2)) -
        W_kernel N β / (Nat.totient q : ℂ)‖ ≤
      18 * C_ap * (Q : ℝ) * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32) := by
    intro r hr
    have hrq : r < q := mem_range.mp (mem_filter.mp hr).1
    have hrcop : Nat.Coprime r q := (mem_filter.mp hr).2
    let isSq : ℕ → Prop := fun m =>
      (Nat.sqrt m) ^ 2 = m ∧ 1 ≤ Nat.sqrt m ∧ Nat.sqrt m ≤ P ∧ Nat.sqrt m % q = r
    let c : ℕ → ℝ := fun m =>
      if isSq m then ArithmeticFunction.vonMangoldt (Nat.sqrt m) else 0
    let d : ℕ → ℝ := fun m =>
      (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) / (Nat.totient q : ℝ)
    have hc_sum : (∑ n ∈ (Icc 1 P).filter (fun n => n % q = r),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (β * (n : ℝ) ^ 2)) =
        ∑ m ∈ Icc 1 N, (c m : ℂ) * ePhase (β * (m : ℝ)) := by
      have hrhs : (∑ m ∈ Icc 1 N, (c m : ℂ) * ePhase (β * (m : ℝ))) =
          ∑ m ∈ (Icc 1 N).filter isSq,
            (ArithmeticFunction.vonMangoldt (Nat.sqrt m) : ℂ) * ePhase (β * (m : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        dsimp only [c]
        split_ifs <;> simp
      rw [hrhs]
      refine Finset.sum_bij (fun n _ => n ^ 2) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hI, hmod⟩ := mem_filter.mp hn
        obtain ⟨hn1, hnP⟩ := mem_Icc.mp hI
        have hsq : Nat.sqrt (n ^ 2) = n := by simp [sq]
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, (Nat.pow_le_pow_left hnP 2).trans hP2_le_N⟩,
          ?_⟩
        dsimp only [isSq]
        rw [hsq]
        exact ⟨rfl, hn1, hnP, hmod⟩
      · intro n₁ _ n₂ _ heq
        have : Nat.sqrt (n₁ ^ 2) = Nat.sqrt (n₂ ^ 2) := congrArg Nat.sqrt heq
        simpa [sq] using this
      · intro m hm
        obtain ⟨_, hsq_eq, h1, hP_le, hmod⟩ := mem_filter.mp hm
        exact ⟨Nat.sqrt m, mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hP_le⟩, hmod⟩, hsq_eq⟩
      · intro n _
        have hsq : Nat.sqrt (n ^ 2) = n := by simp [sq]
        rw [hsq]
        push_cast
        rfl
    have hd_sum : W_kernel N β / (Nat.totient q : ℂ) =
        ∑ m ∈ Icc 1 N, (d m : ℂ) * ePhase (β * (m : ℝ)) := by
      unfold W_kernel
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      dsimp only [d]
      rw [Complex.ofReal_div, Complex.ofReal_natCast]
      ring
    have hsub_eq :
        (∑ n ∈ (Icc 1 P).filter (fun n => n % q = r),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (β * (n : ℝ) ^ 2)) -
        W_kernel N β / (Nat.totient q : ℂ) =
        ∑ m ∈ Icc 1 N, (((c m - d m : ℝ) : ℂ)) * ePhase (β * (m : ℝ)) := by
      rw [hc_sum, hd_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Complex.ofReal_sub]
      ring
    -- Prefix sum bound via psiAP_grh_bound
    let E : ℝ := 2 * C_ap * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32)
    have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
    have hprefix : ∀ M ∈ Icc 1 N, ‖∑ m ∈ Icc 1 M, (((c m - d m : ℝ) : ℂ))‖ ≤ E := by
      intro M hM
      obtain ⟨hM1, hMN⟩ := mem_Icc.mp hM
      have hc_pre : (∑ m ∈ Icc 1 M, c m) = psiAP q r (Real.sqrt (M : ℝ)) := by
        unfold psiAP
        rw [floor_real_sqrt_eq M, Nat.mod_eq_of_lt hrq]
        have hlhs : (∑ m ∈ Icc 1 M, c m) =
            ∑ m ∈ (Icc 1 M).filter isSq, ArithmeticFunction.vonMangoldt (Nat.sqrt m) := by
          rw [Finset.sum_filter]
        rw [hlhs]
        symm
        refine Finset.sum_bij (fun n _ => n ^ 2) ?_ ?_ ?_ ?_
        · intro n hn
          obtain ⟨hI, hmod⟩ := mem_filter.mp hn
          obtain ⟨hn1, hnM⟩ := mem_Icc.mp hI
          have hnP : n ≤ P := hnM.trans (Nat.sqrt_le_sqrt hMN)
          have hn2M : n ^ 2 ≤ M := (Nat.pow_le_pow_left hnM 2).trans (by simpa [sq] using Nat.sqrt_le M)
          have hsq : Nat.sqrt (n ^ 2) = n := by simp [sq]
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, hn2M⟩, ?_⟩
          dsimp only [isSq]
          rw [hsq]
          exact ⟨rfl, hn1, hnP, hmod⟩
        · intro n₁ _ n₂ _ heq
          have : Nat.sqrt (n₁ ^ 2) = Nat.sqrt (n₂ ^ 2) := congrArg Nat.sqrt heq
          simpa [sq] using this
        · intro m hm
          obtain ⟨hIM, hsq_eq, h1, _, hmod⟩ := mem_filter.mp hm
          have hnM : Nat.sqrt m ≤ Nat.sqrt M := Nat.sqrt_le_sqrt (mem_Icc.mp hIM).2
          exact ⟨Nat.sqrt m, mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hnM⟩, hmod⟩, hsq_eq⟩
        · intro n _
          have hsq : Nat.sqrt (n ^ 2) = n := by simp [sq]
          rw [hsq]
      have hd_pre : (∑ m ∈ Icc 1 M, d m) = Real.sqrt (M : ℝ) / (Nat.totient q : ℝ) := by
        dsimp only [d]
        rw [← Finset.sum_div, sum_sqrt_diff_eq M]
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
        norm_num
        exact_mod_cast hM1
      have hsqrt_le : Real.sqrt (M : ℝ) ≤ 2 * (P : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hM_lt : (M : ℝ) ≤ ((P : ℝ) + 1) ^ 2 := by
          have : M ≤ (P + 1) ^ 2 := hMN.trans hN_lt_succ.le
          exact_mod_cast this
        nlinarith
      have hpow_le : (Real.sqrt (M : ℝ)) ^ ((25 : ℝ) / 32) ≤ 2 * (P : ℝ) ^ ((25 : ℝ) / 32) := by
        calc (Real.sqrt (M : ℝ)) ^ ((25 : ℝ) / 32)
            ≤ (2 * (P : ℝ)) ^ ((25 : ℝ) / 32) :=
              Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le (by norm_num)
          _ = (2 : ℝ) ^ ((25 : ℝ) / 32) * (P : ℝ) ^ ((25 : ℝ) / 32) :=
              Real.mul_rpow (by norm_num) hP_pos.le
          _ ≤ 2 * (P : ℝ) ^ ((25 : ℝ) / 32) := by
              have h2 : (2 : ℝ) ^ ((25 : ℝ) / 32) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              rw [Real.rpow_one] at h2
              exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hP_pos.le _)
      have hreal_eq : (∑ m ∈ Icc 1 M, (((c m - d m : ℝ) : ℂ))) =
          (((psiAP q r (Real.sqrt (M : ℝ)) - Real.sqrt (M : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, hc_pre, hd_pre]
      rw [hreal_eq, Complex.norm_real, Real.norm_eq_abs]
      have hap := hCap q r hq1 hrcop (Real.sqrt (M : ℝ)) hsqrt_ge1
      calc |psiAP q r (Real.sqrt (M : ℝ)) - Real.sqrt (M : ℝ) / (Nat.totient q : ℝ)|
          ≤ C_ap * (Real.log (q : ℝ) + 1) * (Real.sqrt (M : ℝ)) ^ ((25 : ℝ) / 32) := hap
        _ ≤ C_ap * (Real.log (P : ℝ) + 1) * (2 * (P : ℝ) ^ ((25 : ℝ) / 32)) := by
            refine mul_le_mul ?_ hpow_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) hCap_pos.le
        _ = E := by dsimp only [E]; ring
    rw [hsub_eq, abel_sum_complex N hN (fun m => ((c m - d m : ℝ) : ℂ)) (fun m => ePhase (β * (m : ℝ)))]
    have hstep_diff : ∀ M ∈ Icc 1 (N - 1),
        ‖ePhase (β * (M : ℝ)) - ePhase (β * ((M + 1 : ℕ) : ℝ))‖ ≤ 8 * (Q : ℝ) / (N : ℝ) := by
      intro M _
      have h1 := norm_ePhase_sub_le (β * (M : ℝ)) (β * ((M + 1 : ℕ) : ℝ))
      have hsub : β * (M : ℝ) - β * ((M + 1 : ℕ) : ℝ) = -β := by push_cast; ring
      rw [hsub, abs_neg] at h1
      have hpi : Real.pi < 4 := Real.pi_lt_four
      calc ‖ePhase (β * (M : ℝ)) - ePhase (β * ((M + 1 : ℕ) : ℝ))‖
          ≤ 2 * Real.pi * |β| := h1
        _ ≤ 8 * |β| := by nlinarith [abs_nonneg β]
        _ ≤ 8 * ((Q : ℝ) / (N : ℝ)) := by linarith
        _ = 8 * (Q : ℝ) / (N : ℝ) := by ring
    have hbd1 : ‖(∑ m ∈ Icc 1 N, ((c m - d m : ℝ) : ℂ)) * ePhase (β * (N : ℝ))‖ ≤ E := by
      rw [norm_mul, norm_ePhase, mul_one]
      exact hprefix N (mem_Icc.mpr ⟨hN, le_rfl⟩)
    have hbd2 : ‖∑ M ∈ Icc 1 (N - 1), (∑ m ∈ Icc 1 M, ((c m - d m : ℝ) : ℂ)) *
          (ePhase (β * (M : ℝ)) - ePhase (β * ((M + 1 : ℕ) : ℝ)))‖ ≤ 8 * (Q : ℝ) * E := by
      calc _ ≤ ∑ M ∈ Icc 1 (N - 1),
              ‖(∑ m ∈ Icc 1 M, ((c m - d m : ℝ) : ℂ)) *
                (ePhase (β * (M : ℝ)) - ePhase (β * ((M + 1 : ℕ) : ℝ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _M ∈ Icc 1 (N - 1), E * (8 * (Q : ℝ) / (N : ℝ)) := by
            refine Finset.sum_le_sum (fun M hM => ?_)
            rw [norm_mul]
            exact mul_le_mul (hprefix M (Icc_subset_Icc le_rfl (Nat.sub_le N 1) hM))
              (hstep_diff M hM) (norm_nonneg _) hE_nn
        _ = ((N - 1 : ℕ) : ℝ) * (E * (8 * (Q : ℝ) / (N : ℝ))) := by simp [Nat.card_Icc]
        _ ≤ (N : ℝ) * (E * (8 * (Q : ℝ) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (by positivity)
        _ = 8 * (Q : ℝ) * E := by field_simp [hN_pos.ne']
    have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    calc ‖(∑ m ∈ Icc 1 N, ((c m - d m : ℝ) : ℂ)) * ePhase (β * (N : ℝ)) +
            ∑ M ∈ Icc 1 (N - 1), (∑ m ∈ Icc 1 M, ((c m - d m : ℝ) : ℂ)) *
              (ePhase (β * (M : ℝ)) - ePhase (β * ((M + 1 : ℕ) : ℝ)))‖
        ≤ ‖(∑ m ∈ Icc 1 N, ((c m - d m : ℝ) : ℂ)) * ePhase (β * (N : ℝ))‖ +
            ‖∑ M ∈ Icc 1 (N - 1), (∑ m ∈ Icc 1 M, ((c m - d m : ℝ) : ℂ)) *
              (ePhase (β * (M : ℝ)) - ePhase (β * ((M + 1 : ℕ) : ℝ)))‖ := norm_add_le _ _
      _ ≤ E + 8 * (Q : ℝ) * E := by linarith
      _ ≤ 9 * (Q : ℝ) * E := by nlinarith
      _ = 18 * C_ap * (Q : ℝ) * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32) := by
          dsimp only [E]; ring
  have hT_cop_diff : ‖T_cop - (G_gauss q a / (Nat.totient q : ℂ)) * W_kernel N β‖ ≤
      18 * C_ap * (Q : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32) := by
    rw [hT_cop_eq, hmain_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ r ∈ redRes q,
            (ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ)) *
              (∑ n ∈ (Icc 1 P).filter (fun n => n % q = r),
                (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (β * (n : ℝ) ^ 2)) -
             ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ)) * (W_kernel N β / (Nat.totient q : ℂ)))‖
        ≤ ∑ r ∈ redRes q,
            ‖ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ)) *
              ((∑ n ∈ (Icc 1 P).filter (fun n => n % q = r),
                (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (β * (n : ℝ) ^ 2)) -
               W_kernel N β / (Nat.totient q : ℂ))‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl (fun r _ => ?_))
          rw [← mul_sub]
      _ ≤ ∑ _r ∈ redRes q, (18 * C_ap * (Q : ℝ) * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32)) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          rw [norm_mul, norm_ePhase, one_mul]
          exact hres_bound r hr
      _ = ((redRes q).card : ℝ) *
            (18 * C_ap * (Q : ℝ) * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) * (18 * C_ap * (Q : ℝ) * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [card_redRes]
          exact_mod_cast (Nat.totient_le q).trans hqQ
      _ = 18 * C_ap * (Q : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32) := by ring
  have hrearr : T_sum P α - (G_gauss q a / (Nat.totient q : ℂ)) * W_kernel N β =
      (T_cop - (G_gauss q a / (Nat.totient q : ℂ)) * W_kernel N β) + T_ncop := by
    rw [hT_split]; ring
  change ‖T_sum P α - (G_gauss q a / (Nat.totient q : ℂ)) * W_kernel N β‖ ≤ _
  rw [hrearr]
  calc ‖(T_cop - (G_gauss q a / (Nat.totient q : ℂ)) * W_kernel N β) + T_ncop‖
      ≤ ‖T_cop - (G_gauss q a / (Nat.totient q : ℂ)) * W_kernel N β‖ + ‖T_ncop‖ := norm_add_le _ _
    _ ≤ (18 * C_ap + 2) * (Q : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32) := by
        linarith

/-! ## Singular Integral Kernel Bounds and Full Singular Integral Lower Bound -/

lemma W_kernel_trivial_bound (N : ℕ) (β : ℝ) :
    ‖W_kernel N β‖ ≤ Real.sqrt (N : ℝ) := by
  unfold W_kernel
  calc ‖∑ m ∈ Icc 1 N,
          ((Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) : ℝ) : ℂ) * ePhase (β * (m : ℝ))‖
      ≤ ∑ m ∈ Icc 1 N,
          ‖((Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) : ℝ) : ℂ) * ePhase (β * (m : ℝ))‖ :=
        norm_sum_le _ _
    _ = ∑ m ∈ Icc 1 N, (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        linarith [Real.sqrt_le_sqrt hle]
    _ = Real.sqrt (N : ℝ) := sum_sqrt_diff_eq N

private lemma distInt_eq_abs_of_le_half {β : ℝ} (hβ : |β| ≤ 1 / 2) : distInt β = |β| := by
  apply le_antisymm
  · have h := distInt_le_abs_sub β 0
    simpa using h
  · unfold distInt
    by_cases h0 : round β = 0
    · rw [h0]; simp
    · have h1 : (1 : ℤ) ≤ |round β| := Int.one_le_abs h0
      have h1R : (1 : ℝ) ≤ |(round β : ℝ)| := by
        have := (show (1 : ℝ) ≤ ((|round β| : ℤ) : ℝ) by exact_mod_cast h1)
        simpa [Int.cast_abs] using this
      have htri : |(round β : ℝ)| ≤ |β - (round β : ℝ)| + |β| := by
        calc |(round β : ℝ)| = |-(β - (round β : ℝ)) + β| := by ring_nf
          _ ≤ |-(β - (round β : ℝ))| + |β| := abs_add_le _ _
          _ = |β - (round β : ℝ)| + |β| := by rw [abs_neg]
      linarith

lemma W_kernel_decay (N : ℕ) (β : ℝ) (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖W_kernel N β‖ ≤ 3 * |β| ^ (-(1 : ℝ) / 2) := by
  have hβpos : 0 < |β| := abs_pos.mpr hβ0
  have hinv_ge2 : (2 : ℝ) ≤ 1 / |β| := by
    rw [le_div_iff₀ hβpos]
    linarith
  have hinv_sqrt : Real.sqrt (1 / |β|) = |β| ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hβpos.le, ← Real.rpow_neg hβpos.le]
    congr 1; ring
  set M : ℕ := Nat.floor (1 / |β|)
  have hM_le : (M : ℝ) ≤ 1 / |β| := Nat.floor_le (by positivity)
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (1 / |β|)]
    exact_mod_cast this
  by_cases hNM : N ≤ M
  · have hNR : (N : ℝ) ≤ 1 / |β| := (by exact_mod_cast hNM : (N : ℝ) ≤ (M : ℝ)).trans hM_le
    calc ‖W_kernel N β‖ ≤ Real.sqrt (N : ℝ) := W_kernel_trivial_bound N β
      _ ≤ Real.sqrt (1 / |β|) := Real.sqrt_le_sqrt hNR
      _ = |β| ^ (-(1 : ℝ) / 2) := hinv_sqrt
      _ ≤ 3 * |β| ^ (-(1 : ℝ) / 2) := by linarith [Real.rpow_nonneg hβpos.le (-(1 : ℝ) / 2)]
  have hMN : M < N := not_le.mp hNM
  have hM_ge_half : 1 / (2 * |β|) ≤ (M : ℝ) := by
    have hfl : 1 / |β| - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (1 / |β|)]
    have hhalf : 1 / (2 * |β|) = 1 / |β| - 1 / (2 * |β|) := by field_simp [hβpos.ne']; ring
    have h1 : (1 : ℝ) ≤ 1 / (2 * |β|) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  -- Split W_kernel at M
  have hsplit_Icc : Icc 1 N = Icc 1 M ∪ Icc (M + 1) N := by
    ext m; simp only [mem_Icc, mem_union]; omega
  have hdisj_Icc : Disjoint (Icc 1 M) (Icc (M + 1) N) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [mem_Icc] at hm1 hm2
    omega
  have hW_split : W_kernel N β = W_kernel M β +
      ∑ m ∈ Icc (M + 1) N,
        ((Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) : ℝ) : ℂ) * ePhase (β * (m : ℝ)) := by
    unfold W_kernel
    rw [hsplit_Icc, Finset.sum_union hdisj_Icc]
  have hhead : ‖W_kernel M β‖ ≤ |β| ^ (-(1 : ℝ) / 2) := by
    calc ‖W_kernel M β‖ ≤ Real.sqrt (M : ℝ) := W_kernel_trivial_bound M β
      _ ≤ Real.sqrt (1 / |β|) := Real.sqrt_le_sqrt hM_le
      _ = |β| ^ (-(1 : ℝ) / 2) := hinv_sqrt
  -- Rationalize a_m = sqrt m - sqrt (m - 1) = 1 / (sqrt m + sqrt (m - 1))
  let a : ℕ → ℝ := fun m => Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)
  have ha_rat : ∀ m : ℕ, 1 ≤ m → a m = 1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
    intro m hm
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm]; norm_num
    have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by
      have : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
      linarith [Real.sqrt_nonneg ((m - 1 : ℕ) : ℝ)]
    dsimp only [a]
    rw [eq_div_iff hsum_pos.ne']
    have hdiff_sq : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) =
        (Real.sqrt (m : ℝ)) ^ 2 - (Real.sqrt ((m - 1 : ℕ) : ℝ)) ^ 2 := by ring
    rw [hdiff_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hm1]
    ring
  have ha_nn : ∀ m : ℕ, 0 ≤ a m := by
    intro m
    dsimp only [a]
    linarith [Real.sqrt_le_sqrt (show ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast Nat.sub_le m 1)]
  have ha_anti : ∀ m : ℕ, 1 ≤ m → a (m + 1) ≤ a m := by
    intro m hm
    rw [ha_rat (m + 1) (by omega), ha_rat m hm]
    have hpos1 : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by
      have : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
      linarith [Real.sqrt_nonneg ((m - 1 : ℕ) : ℝ)]
    refine one_div_le_one_div_of_le hpos1 ?_
    have h1 : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ m + 1))
    have h2 : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (((m + 1) - 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m - 1 ≤ (m + 1) - 1))
    linarith
  have ha_M1_le : a (M + 1) ≤ 1 / (2 * Real.sqrt (M : ℝ)) := by
    rw [ha_rat (M + 1) (by omega)]
    have hMpos_r : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < M by omega))
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : M ≤ M + 1))
    have h2 : ((M + 1 - 1 : ℕ) : ℝ) = (M : ℝ) := by simp
    rw [h2]
    linarith
  have hgeom : ∀ k : ℕ, ‖∑ j ∈ Icc (M + 1) k, ePhase (β * (j : ℝ))‖ ≤ 1 / (2 * |β|) := by
    intro k
    have h1 := norm_sum_ePhase_linear_le (M + 1) k β ((Icc (M + 1) k).card : ℝ) le_rfl
    have hd_eq : distInt β = |β| := distInt_eq_abs_of_le_half hβ
    have h2 := distBound_le_inv (Y := ((Icc (M + 1) k).card : ℝ)) (x := β) (by rw [hd_eq]; exact hβpos)
    rw [hd_eq] at h2
    exact h1.trans h2
  have htel_a : a N + ∑ m ∈ Icc (M + 1) (N - 1), (a m - a (m + 1)) = a (M + 1) := by
    have hgen : ∀ n : ℕ, M + 1 ≤ n → a n + ∑ m ∈ Icc (M + 1) (n - 1), (a m - a (m + 1)) = a (M + 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsplit : Icc (M + 1) (k + 1 - 1) = insert k (Icc (M + 1) (k - 1)) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        have hnot : k ∉ Icc (M + 1) (k - 1) := by simp only [mem_Icc]; omega
        rw [hsplit, Finset.sum_insert hnot]
        linarith
    exact hgen N (by omega)
  have htail : ‖∑ m ∈ Icc (M + 1) N, ((a m : ℝ) : ℂ) * ePhase (β * (m : ℝ))‖ ≤
      |β| ^ (-(1 : ℝ) / 2) := by
    rw [abel_sum_tail_complex M N hMN (fun m => (a m : ℂ)) (fun m => ePhase (β * (m : ℝ)))]
    have h1 : ‖(a N : ℂ) * ∑ j ∈ Icc (M + 1) N, ePhase (β * (j : ℝ))‖ ≤ a N * (1 / (2 * |β|)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn N)]
      exact mul_le_mul_of_nonneg_left (hgeom N) (ha_nn N)
    have h2 : ‖∑ m ∈ Icc (M + 1) (N - 1), ((a m : ℂ) - (a (m + 1) : ℂ)) *
          ∑ j ∈ Icc (M + 1) m, ePhase (β * (j : ℝ))‖ ≤
        (∑ m ∈ Icc (M + 1) (N - 1), (a m - a (m + 1))) * (1 / (2 * |β|)) := by
      rw [Finset.sum_mul]
      calc _ ≤ ∑ m ∈ Icc (M + 1) (N - 1),
              ‖((a m : ℂ) - (a (m + 1) : ℂ)) * ∑ j ∈ Icc (M + 1) m, ePhase (β * (j : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ _ := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            have hdiff_nn : 0 ≤ a m - a (m + 1) := by
              have hm1 : 1 ≤ m := by have := (mem_Icc.mp hm).1; omega
              linarith [ha_anti m hm1]
            rw [← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left (hgeom m) hdiff_nn
    have hcomb : ‖(a N : ℂ) * ∑ j ∈ Icc (M + 1) N, ePhase (β * (j : ℝ)) +
          ∑ m ∈ Icc (M + 1) (N - 1), ((a m : ℂ) - (a (m + 1) : ℂ)) *
            ∑ j ∈ Icc (M + 1) m, ePhase (β * (j : ℝ))‖ ≤ a (M + 1) * (1 / (2 * |β|)) := by
      calc _ ≤ ‖(a N : ℂ) * ∑ j ∈ Icc (M + 1) N, ePhase (β * (j : ℝ))‖ +
              ‖∑ m ∈ Icc (M + 1) (N - 1), ((a m : ℂ) - (a (m + 1) : ℂ)) *
                ∑ j ∈ Icc (M + 1) m, ePhase (β * (j : ℝ))‖ := norm_add_le _ _
        _ ≤ a N * (1 / (2 * |β|)) + (∑ m ∈ Icc (M + 1) (N - 1), (a m - a (m + 1))) * (1 / (2 * |β|)) := by
            linarith
        _ = (a N + ∑ m ∈ Icc (M + 1) (N - 1), (a m - a (m + 1))) * (1 / (2 * |β|)) := by ring
        _ = a (M + 1) * (1 / (2 * |β|)) := by rw [htel_a]
    refine hcomb.trans ?_
    have hsqrtM_ge : Real.sqrt (1 / (2 * |β|)) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hM_ge_half
    have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < M by omega))
    have hsqrt_half_pos : 0 < Real.sqrt (1 / (2 * |β|)) := Real.sqrt_pos.mpr (by positivity)
    have hnum : (1 / (2 * Real.sqrt (M : ℝ))) * (1 / (2 * |β|)) ≤ |β| ^ (-(1 : ℝ) / 2) := by
      rw [← hinv_sqrt]
      have h1 : (1 / (2 * Real.sqrt (M : ℝ))) * (1 / (2 * |β|)) ≤
          (1 / (2 * Real.sqrt (1 / (2 * |β|)))) * (1 / (2 * |β|)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      refine h1.trans ?_
      have hsq_eq : ((1 / (2 * Real.sqrt (1 / (2 * |β|)))) * (1 / (2 * |β|))) ^ 2 =
          1 / (8 * |β|) := by
        rw [mul_pow, one_div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hβpos.ne']
        ring
      have hrhs_sq : (Real.sqrt (1 / |β|)) ^ 2 = 1 / |β| := Real.sq_sqrt (by positivity)
      have hle_sq : ((1 / (2 * Real.sqrt (1 / (2 * |β|)))) * (1 / (2 * |β|))) ^ 2 ≤
          (Real.sqrt (1 / |β|)) ^ 2 := by
        rw [hsq_eq, hrhs_sq, div_le_div_iff₀ (by positivity) hβpos]
        linarith
      nlinarith [Real.sqrt_nonneg (1 / |β|),
        show 0 ≤ (1 / (2 * Real.sqrt (1 / (2 * |β|)))) * (1 / (2 * |β|)) by positivity]
    exact (mul_le_mul_of_nonneg_right ha_M1_le (by positivity)).trans hnum
  rw [hW_split]
  calc ‖W_kernel M β + ∑ m ∈ Icc (M + 1) N, ((a m : ℝ) : ℂ) * ePhase (β * (m : ℝ))‖
      ≤ ‖W_kernel M β‖ + ‖∑ m ∈ Icc (M + 1) N, ((a m : ℝ) : ℂ) * ePhase (β * (m : ℝ))‖ := norm_add_le _ _
    _ ≤ |β| ^ (-(1 : ℝ) / 2) + |β| ^ (-(1 : ℝ) / 2) := by linarith
    _ ≤ 3 * |β| ^ (-(1 : ℝ) / 2) := by linarith [Real.rpow_nonneg hβpos.le (-(1 : ℝ) / 2)]

private lemma continuous_sum_maj {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 : Continuous (f i) := hf i (mem_insert_self i s)
    have h2 : Continuous (fun x => ∑ j ∈ s, f j x) :=
      ih (fun j hj => hf j (mem_insert_of_mem hj))
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [heq]
    exact h1.add h2

private lemma intervalIntegral_finset_sum_maj {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hcont_s : Continuous (fun x => ∑ j ∈ s, f j x) :=
      continuous_sum_maj s f (fun j hj => hf j (mem_insert_of_mem hj))
    have hfi : IntervalIntegrable (f i) volume a b :=
      (hf i (mem_insert_self i s)).intervalIntegrable a b
    have hfs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      hcont_s.intervalIntegrable a b
    have hcongr : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hcongr, intervalIntegral.integral_add hfi hfs, Finset.sum_insert hi,
      ih (fun j hj => hf j (mem_insert_of_mem hj))]

lemma singular_integral_full_lower (N : ℕ) (hN : 25 ≤ N) :
    let J := ∫ β in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), W_kernel N β ^ 5 * ePhase (-(N : ℝ) * β)
    J.im = 0 ∧ (N : ℝ) ^ ((3 : ℝ) / 2) / 320000 ≤ J.re := by
  intro J
  let w : ℕ → ℝ := fun m => Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)
  let F := Icc 1 N
  have hexpand : ∀ β : ℝ, W_kernel N β ^ 5 * ePhase (-(N : ℝ) * β) =
      ∑ m₁ ∈ F, ∑ m₂ ∈ F, ∑ m₃ ∈ F, ∑ m₄ ∈ F, ∑ m₅ ∈ F,
        ((w m₁ * w m₂ * w m₃ * w m₄ * w m₅ : ℝ) : ℂ) *
          ePhase ((((m₁ + m₂ + m₃ + m₄ + m₅ : ℕ) : ℝ) - (N : ℝ)) * β) := by
    intro β
    let g : ℕ → ℂ := fun m => (w m : ℂ) * ePhase (β * (m : ℝ))
    have hW : W_kernel N β = ∑ m ∈ F, g m := rfl
    have hpow : W_kernel N β ^ 5 * ePhase (-(N : ℝ) * β) =
        ePhase (-(N : ℝ) * β) * (∑ m ∈ F, g m) * (∑ m ∈ F, g m) * (∑ m ∈ F, g m) *
          (∑ m ∈ F, g m) * (∑ m ∈ F, g m) := by
      rw [hW]; ring
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m₁ _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m₂ _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m₃ _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m₄ _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m₅ _ => ?_)
    dsimp only [g]
    have hph : ePhase (-(N : ℝ) * β) * ePhase (β * (m₅ : ℝ)) * ePhase (β * (m₄ : ℝ)) *
        ePhase (β * (m₃ : ℝ)) * ePhase (β * (m₂ : ℝ)) * ePhase (β * (m₁ : ℝ)) =
        ePhase ((((m₁ + m₂ + m₃ + m₄ + m₅ : ℕ) : ℝ) - (N : ℝ)) * β) := by
      rw [← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add]
      congr 1; push_cast; ring
    rw [← hph]
    push_cast
    ring
  have hcont5 : ∀ m₁ m₂ m₃ m₄ m₅ : ℕ, Continuous (fun β : ℝ =>
      ((w m₁ * w m₂ * w m₃ * w m₄ * w m₅ : ℝ) : ℂ) *
        ePhase ((((m₁ + m₂ + m₃ + m₄ + m₅ : ℕ) : ℝ) - (N : ℝ)) * β)) :=
    fun _ _ _ _ _ => continuous_const.mul (continuous_ePhase.comp (by fun_prop))
  have hJ_eq : J =
      (((∑ m₁ ∈ F, ∑ m₂ ∈ F, ∑ m₃ ∈ F, ∑ m₄ ∈ F, ∑ m₅ ∈ F,
          if m₁ + m₂ + m₃ + m₄ + m₅ = N then w m₁ * w m₂ * w m₃ * w m₄ * w m₅ else 0 : ℝ) : ℂ)) := by
    dsimp only [J]
    simp_rw [hexpand]
    rw [intervalIntegral_finset_sum_maj F _ _ _ (fun _ _ =>
      continuous_sum_maj F _ (fun _ _ => continuous_sum_maj F _ (fun _ _ =>
        continuous_sum_maj F _ (fun _ _ => continuous_sum_maj F _ (fun _ _ => hcont5 _ _ _ _ _)))))]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun m₁ _ => ?_)
    rw [intervalIntegral_finset_sum_maj F _ _ _ (fun _ _ =>
      continuous_sum_maj F _ (fun _ _ => continuous_sum_maj F _ (fun _ _ =>
        continuous_sum_maj F _ (fun _ _ => hcont5 _ _ _ _ _))))]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun m₂ _ => ?_)
    rw [intervalIntegral_finset_sum_maj F _ _ _ (fun _ _ =>
      continuous_sum_maj F _ (fun _ _ => continuous_sum_maj F _ (fun _ _ => hcont5 _ _ _ _ _)))]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun m₃ _ => ?_)
    rw [intervalIntegral_finset_sum_maj F _ _ _ (fun _ _ =>
      continuous_sum_maj F _ (fun _ _ => hcont5 _ _ _ _ _))]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun m₄ _ => ?_)
    rw [intervalIntegral_finset_sum_maj F _ _ _ (fun _ _ => hcont5 _ _ _ _ _)]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun m₅ _ => ?_)
    rw [intervalIntegral.integral_const_mul]
    have hint := intervalIntegral_ePhase_sub_nat (-(1 / 2) : ℝ) (m₁ + m₂ + m₃ + m₄ + m₅) N
    have hhalf : (-(1 / 2) : ℝ) + 1 = (1 / 2 : ℝ) := by norm_num
    rw [hhalf] at hint
    rw [hint]
    split_ifs <;> simp
  rw [hJ_eq]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  -- Lower bound w m >= 1 / (2 * sqrt N) for m in Icc 1 N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hw_nn : ∀ m : ℕ, 0 ≤ w m := fun m => by
    dsimp only [w]
    linarith [Real.sqrt_le_sqrt (show ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast Nat.sub_le m 1)]
  have hw_ge : ∀ m ∈ F, 1 / (2 * Real.sqrt (N : ℝ)) ≤ w m := by
    intro m hm
    obtain ⟨hm1, hmN⟩ := mem_Icc.mp hm
    have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by
      have : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
      linarith [Real.sqrt_nonneg ((m - 1 : ℕ) : ℝ)]
    have hrat : w m = 1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
      dsimp only [w]
      rw [eq_div_iff hsum_pos.ne']
      have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1]; norm_num
      have hdiff_sq : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) =
          (Real.sqrt (m : ℝ)) ^ 2 - (Real.sqrt ((m - 1 : ℕ) : ℝ)) ^ 2 := by ring
      rw [hdiff_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), h1]
      ring
    rw [hrat]
    refine one_div_le_one_div_of_le hsum_pos ?_
    have h1 : Real.sqrt (m : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmN)
    have h2 : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le m 1).trans hmN)
    linarith
  let G := Icc 1 (N / 5)
  have hGF : G ⊆ F := Icc_subset_Icc le_rfl (Nat.div_le_self N 5)
  have hstep_sum :
      (∑ m₁ ∈ G, ∑ m₂ ∈ G, ∑ m₃ ∈ G, ∑ m₄ ∈ G, (1 / (2 * Real.sqrt (N : ℝ))) ^ 5) ≤
      (∑ m₁ ∈ F, ∑ m₂ ∈ F, ∑ m₃ ∈ F, ∑ m₄ ∈ F, ∑ m₅ ∈ F,
        if m₁ + m₂ + m₃ + m₄ + m₅ = N then w m₁ * w m₂ * w m₃ * w m₄ * w m₅ else 0) := by
    have hnn_term : ∀ m₁ m₂ m₃ m₄ m₅ : ℕ,
        0 ≤ if m₁ + m₂ + m₃ + m₄ + m₅ = N then w m₁ * w m₂ * w m₃ * w m₄ * w m₅ else 0 := by
      intro m₁ m₂ m₃ m₄ m₅
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw_nn _) (hw_nn _)) (hw_nn _)) (hw_nn _)) (hw_nn _)
      · exact le_rfl
    refine (Finset.sum_le_sum (fun m₁ hm₁ => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hGF (fun _ _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hnn_term _ _ _ _ _))))))
    refine (Finset.sum_le_sum (fun m₂ hm₂ => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hGF (fun _ _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => hnn_term _ _ _ _ _)))))
    refine (Finset.sum_le_sum (fun m₃ hm₃ => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hGF (fun _ _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hnn_term _ _ _ _ _))))
    refine (Finset.sum_le_sum (fun m₄ hm₄ => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hGF (fun _ _ _ =>
        Finset.sum_nonneg (fun _ _ => hnn_term _ _ _ _ _)))
    let m₅ : ℕ := N - (m₁ + m₂ + m₃ + m₄)
    have hm5_mem : m₅ ∈ F := by
      have h1 := (mem_Icc.mp hm₁).2
      have h2 := (mem_Icc.mp hm₂).2
      have h3 := (mem_Icc.mp hm₃).2
      have h4 := (mem_Icc.mp hm₄).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hm5_eq : m₁ + m₂ + m₃ + m₄ + m₅ = N := by
      have h1 := (mem_Icc.mp hm₁).2
      have h2 := (mem_Icc.mp hm₂).2
      have h3 := (mem_Icc.mp hm₃).2
      have h4 := (mem_Icc.mp hm₄).2
      dsimp only [m₅]
      omega
    have hsingle := Finset.single_le_sum (f := fun m₅ =>
        if m₁ + m₂ + m₃ + m₄ + m₅ = N then w m₁ * w m₂ * w m₃ * w m₄ * w m₅ else 0)
      (fun m₅ _ => hnn_term m₁ m₂ m₃ m₄ m₅) hm5_mem
    rw [ite_eq_left hm5_eq] at hsingle
    refine le_trans ?_ hsingle
    have b1 := hw_ge m₁ (hGF hm₁)
    have b2 := hw_ge m₂ (hGF hm₂)
    have b3 := hw_ge m₃ (hGF hm₃)
    have b4 := hw_ge m₄ (hGF hm₄)
    have b5 := hw_ge m₅ hm5_mem
    have hpos_b : 0 ≤ 1 / (2 * Real.sqrt (N : ℝ)) := by positivity
    have h12 : (1 / (2 * Real.sqrt (N : ℝ))) ^ 2 ≤ w m₁ * w m₂ := by
      rw [sq]; exact mul_le_mul b1 b2 hpos_b (hw_nn m₁)
    have h34 : (1 / (2 * Real.sqrt (N : ℝ))) ^ 2 ≤ w m₃ * w m₄ := by
      rw [sq]; exact mul_le_mul b3 b4 hpos_b (hw_nn m₃)
    have h14 : (1 / (2 * Real.sqrt (N : ℝ))) ^ 4 ≤ w m₁ * w m₂ * w m₃ * w m₄ := by
      have h := mul_le_mul h12 h34 (sq_nonneg _) (mul_nonneg (hw_nn m₁) (hw_nn m₂))
      linarith
    have h15 := mul_le_mul h14 b5 hpos_b (mul_nonneg (mul_nonneg (mul_nonneg (hw_nn m₁) (hw_nn m₂)) (hw_nn m₃)) (hw_nn m₄))
    linarith
  have hG_eval : (∑ m₁ ∈ G, ∑ m₂ ∈ G, ∑ m₃ ∈ G, ∑ m₄ ∈ G, (1 / (2 * Real.sqrt (N : ℝ))) ^ 5) =
      ((N / 5 : ℕ) : ℝ) ^ 4 * (1 / (2 * Real.sqrt (N : ℝ))) ^ 5 := by
    simp only [Finset.sum_const, nsmul_eq_mul, G, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  have hN5_ge : (N : ℝ) / 10 ≤ ((N / 5 : ℕ) : ℝ) := by
    have hnat : N ≤ 10 * (N / 5) := by omega
    have hR : (N : ℝ) ≤ 10 * ((N / 5 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow4 : ((N : ℝ) / 10) ^ 4 ≤ ((N / 5 : ℕ) : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hN5_ge 4
  have hrpow_id : ((N : ℝ) / 10) ^ 4 * (1 / (2 * Real.sqrt (N : ℝ))) ^ 5 =
      (N : ℝ) ^ ((3 : ℝ) / 2) / 320000 := by
    have hsqrt5 : (Real.sqrt (N : ℝ)) ^ 5 = (N : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 5, ← Real.rpow_mul hNpos.le]; norm_num
    have hN4 : (N : ℝ) ^ 4 = (N : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [div_pow, one_div_pow, mul_pow, hsqrt5, hN4]
    have hN52_ne : (N : ℝ) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
    field_simp [hN52_ne]
    norm_num
  calc (N : ℝ) ^ ((3 : ℝ) / 2) / 320000
      = ((N : ℝ) / 10) ^ 4 * (1 / (2 * Real.sqrt (N : ℝ))) ^ 5 := hrpow_id.symm
    _ ≤ ((N / 5 : ℕ) : ℝ) ^ 4 * (1 / (2 * Real.sqrt (N : ℝ))) ^ 5 :=
        mul_le_mul_of_nonneg_right hpow4 (by positivity)
    _ = ∑ m₁ ∈ G, ∑ m₂ ∈ G, ∑ m₃ ∈ G, ∑ m₄ ∈ G, (1 / (2 * Real.sqrt (N : ℝ))) ^ 5 := hG_eval.symm
    _ ≤ _ := hstep_sum

lemma singular_integral_tail_bound (Q N : ℕ) (hQ : 1 ≤ Q) (hQN : 2 * Q < N) :
    let δ : ℝ := (Q : ℝ) / (N : ℝ)
    ‖(∫ β in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), W_kernel N β ^ 5 * ePhase (-(N : ℝ) * β)) -
      (∫ β in (-δ)..δ, W_kernel N β ^ 5 * ePhase (-(N : ℝ) * β))‖ ≤
      324 * ((N : ℝ) / (Q : ℝ)) ^ ((3 : ℝ) / 2) := by
  intro δ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hδ_pos : 0 < δ := div_pos hQpos hNpos
  have hδ_lt : δ < 1 / 2 := by
    dsimp only [δ]
    rw [div_lt_div_iff₀ hNpos (by norm_num)]
    have : (2 * Q : ℝ) < (N : ℝ) := by exact_mod_cast hQN
    linarith
  let f : ℝ → ℂ := fun β => W_kernel N β ^ 5 * ePhase (-(N : ℝ) * β)
  have hf_cont : Continuous f :=
    ((continuous_W_kernel N).pow 5).mul (continuous_ePhase.comp (by fun_prop))
  have hsplit1 : (∫ β in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), f β) =
      (∫ β in (-(1 / 2) : ℝ)..(-δ), f β) + (∫ β in (-δ)..δ, f β) +
        (∫ β in δ..(1 / 2 : ℝ), f β) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-(1 / 2)) (-δ))
      (hf_cont.intervalIntegrable (μ := volume) (-δ) δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-(1 / 2)) δ)
      (hf_cont.intervalIntegrable (μ := volume) δ (1 / 2))
    rw [← h2, ← h1]
  have hdiff_eq : (∫ β in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), f β) - (∫ β in (-δ)..δ, f β) =
      (∫ β in (-(1 / 2) : ℝ)..(-δ), f β) + (∫ β in δ..(1 / 2 : ℝ), f β) := by
    rw [hsplit1]; ring
  have hrpow_int : ∫ β in δ..(1 / 2 : ℝ), β ^ (-(5 : ℝ) / 2) ≤ (2 / 3 : ℝ) * δ ^ (-(3 : ℝ) / 2) := by
    have hne : (-(5 : ℝ) / 2) ≠ -1 := by norm_num
    have h0not : (0 : ℝ) ∉ Set.uIcc δ (1 / 2 : ℝ) := by
      rw [Set.uIcc_of_le hδ_lt.le]
      intro h0
      linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨hne, h0not⟩)]
    have hexp : -(5 : ℝ) / 2 + 1 = -(3 : ℝ) / 2 := by norm_num
    rw [hexp]
    have h12_nn : 0 ≤ (1 / 2 : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    have hrew : ((1 / 2 : ℝ) ^ (-(3 : ℝ) / 2) - δ ^ (-(3 : ℝ) / 2)) / (-(3 : ℝ) / 2) =
        (2 / 3 : ℝ) * δ ^ (-(3 : ℝ) / 2) - (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (-(3 : ℝ) / 2) := by ring
    rw [hrew]
    linarith
  have hcont_rpow : ContinuousOn (fun β : ℝ => (243 : ℝ) * β ^ (-(5 : ℝ) / 2)) (Set.uIcc δ (1 / 2 : ℝ)) := by
    rw [Set.uIcc_of_le hδ_lt.le]
    refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl ?_))
    linarith [hx.1]
  have hright : ‖∫ β in δ..(1 / 2 : ℝ), f β‖ ≤ 162 * δ ^ (-(3 : ℝ) / 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hδ_lt.le).trans ?_
    have hmono : (∫ β in δ..(1 / 2 : ℝ), ‖f β‖) ≤
        ∫ β in δ..(1 / 2 : ℝ), (243 : ℝ) * β ^ (-(5 : ℝ) / 2) := by
      refine intervalIntegral.integral_mono_on hδ_lt.le
        (hf_cont.norm.intervalIntegrable _ _) (hcont_rpow.intervalIntegrable) (fun β hβ => ?_)
      have hβpos : 0 < β := lt_of_lt_of_le hδ_pos hβ.1
      have hβabs : |β| = β := abs_of_pos hβpos
      have hdec := W_kernel_decay N β hβpos.ne' (by rw [hβabs]; exact hβ.2)
      rw [hβabs] at hdec
      dsimp only [f]
      rw [norm_mul, norm_pow, norm_ePhase, mul_one]
      calc ‖W_kernel N β‖ ^ 5 ≤ (3 * β ^ (-(1 : ℝ) / 2)) ^ 5 :=
            pow_le_pow_left₀ (norm_nonneg _) hdec 5
        _ = 243 * (β ^ (-(1 : ℝ) / 2)) ^ 5 := by ring
        _ = 243 * β ^ (-(5 : ℝ) / 2) := by
            rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hβpos.le]; norm_num
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    linarith
  have hleft : ‖∫ β in (-(1 / 2) : ℝ)..(-δ), f β‖ ≤ 162 * δ ^ (-(3 : ℝ) / 2) := by
    have hsub_neg : (∫ β in (-(1 / 2) : ℝ)..(-δ), f β) = ∫ u in δ..(1 / 2 : ℝ), f (-u) := by
      simp
    rw [hsub_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm hδ_lt.le).trans ?_
    have hcont_neg : Continuous (fun u : ℝ => ‖f (-u)‖) := (hf_cont.comp continuous_neg).norm
    have hmono : (∫ u in δ..(1 / 2 : ℝ), ‖f (-u)‖) ≤
        ∫ u in δ..(1 / 2 : ℝ), (243 : ℝ) * u ^ (-(5 : ℝ) / 2) := by
      refine intervalIntegral.integral_mono_on hδ_lt.le
        (hcont_neg.intervalIntegrable _ _) (hcont_rpow.intervalIntegrable) (fun u hu => ?_)
      have hupos : 0 < u := lt_of_lt_of_le hδ_pos hu.1
      have huabs : |-u| = u := by rw [abs_neg, abs_of_pos hupos]
      have hdec := W_kernel_decay N (-u) (neg_ne_zero.mpr hupos.ne') (by rw [huabs]; exact hu.2)
      rw [huabs] at hdec
      dsimp only [f]
      rw [norm_mul, norm_pow, norm_ePhase, mul_one]
      calc ‖W_kernel N (-u)‖ ^ 5 ≤ (3 * u ^ (-(1 : ℝ) / 2)) ^ 5 :=
            pow_le_pow_left₀ (norm_nonneg _) hdec 5
        _ = 243 * (u ^ (-(1 : ℝ) / 2)) ^ 5 := by ring
        _ = 243 * u ^ (-(5 : ℝ) / 2) := by
            rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hupos.le]; norm_num
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    linarith
  have hδ_inv : δ ^ (-(3 : ℝ) / 2) = ((N : ℝ) / (Q : ℝ)) ^ ((3 : ℝ) / 2) := by
    dsimp only [δ]
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hδ_pos.le,
      ← Real.inv_rpow hδ_pos.le, inv_div]
  change ‖(∫ β in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), f β) - (∫ β in (-δ)..δ, f β)‖ ≤ _
  rw [hdiff_eq, ← hδ_inv]
  calc ‖(∫ β in (-(1 / 2) : ℝ)..(-δ), f β) + (∫ β in δ..(1 / 2 : ℝ), f β)‖
      ≤ ‖∫ β in (-(1 / 2) : ℝ)..(-δ), f β‖ + ‖∫ β in δ..(1 / 2 : ℝ), f β‖ := norm_add_le _ _
    _ ≤ 324 * δ ^ (-(3 : ℝ) / 2) := by linarith

/-! ## Main Major-Arc Asymptotic Lower Bound -/

theorem majorArc_integral_asymptotic (hGRH : GRH) :
    ∃ c₁ C₁ : ℝ, ∃ P₁ : ℕ, 0 < c₁ ∧ 0 < C₁ ∧ 100 ≤ P₁ ∧
      ∀ (N : ℕ), P₁ ^ 2 ≤ N → N % 24 = 5 →
        let P := Nat.sqrt N
        let Q := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
        c₁ * (P : ℝ) ^ 3 - C₁ * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 ≤
          (∫ α in majorUnion Q N, T_sum P α ^ 5 * ePhase (-(N : ℝ) * α)).re := by
  obtain ⟨c₀, C_s, hc0_pos, hCs_pos, hSsing⟩ := S_sing_bounds
  obtain ⟨C_maj, hCmaj_pos, hTmaj⟩ := T_sum_majorArc_approx hGRH
  let P_sing : ℕ := Nat.ceil ((2 * (2 * C_s / c₀) ^ 4) ^ 32) + 1
  let P₁ : ℕ := max (16 ^ 80) P_sing
  have h16_80_ge : 100 ≤ 16 ^ 80 :=
    le_trans (by norm_num : 100 ≤ 16 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  let c₁ : ℝ := c₀ / 640000
  let C₁ : ℝ := 170 * C_maj + 2592 * C_s + 1
  refine ⟨c₁, C₁, P₁, by dsimp only [c₁]; positivity, by dsimp only [C₁]; positivity,
    le_trans h16_80_ge (le_max_left _ _), fun N hN hN24 => ?_⟩
  dsimp only
  set P : ℕ := Nat.sqrt N
  set Q : ℕ := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
  have hP_ge : P₁ ≤ P := Nat.le_sqrt.mpr (by simpa [sq] using hN)
  have hP100 : 100 ≤ P := (h16_80_ge.trans (le_max_left _ _)).trans hP_ge
  have hP_ge_sing : P_sing ≤ P := (le_max_right _ _).trans hP_ge
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
  have hP_ge4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 4 ≤ P by omega)
  have hP2_le_N : P ^ 2 ≤ N := by simpa [P, sq] using Nat.sqrt_le N
  have hN_le : (N : ℝ) ≤ 2 * (P : ℝ) ^ 2 := by
    have h1 : N < (P + 1) ^ 2 := by simpa [P, sq] using Nat.lt_succ_sqrt N
    have h1R : (N : ℝ) ≤ ((P : ℝ) + 1) ^ 2 := by exact_mod_cast h1.le
    nlinarith only [h1R, hP_ge4]
  have hN25 : 25 ≤ N := le_trans (by norm_num : 25 ≤ 100 ^ 2) ((Nat.pow_le_pow_left hP100 2).trans hP2_le_N)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hP32 : (4 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := by
    have hge : (16 : ℝ) ^ (80 : ℕ) ≤ (P : ℝ) := by
      have : 16 ^ 80 ≤ P := (le_max_left _ _).trans hP_ge
      exact_mod_cast this
    have h1 : (4 : ℝ) = ((16 : ℝ) ^ (80 : ℕ)) ^ ((1 : ℝ) / 160) := by
      rw [← Real.rpow_natCast (16 : ℝ) 80, ← Real.rpow_mul (by norm_num)]
      have hexp : ((80 : ℕ) : ℝ) * ((1 : ℝ) / 160) = (1 : ℝ) / 2 := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow]
      norm_num
    calc (4 : ℝ) = ((16 : ℝ) ^ (80 : ℕ)) ^ ((1 : ℝ) / 160) := h1
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 160) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
  have hQ_ge_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (Q : ℝ) := by
    linarith [Nat.lt_floor_add_one ((P : ℝ) ^ ((1 : ℝ) / 32))]
  have hQ_le : (Q : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) :=
    Nat.floor_le (Real.rpow_nonneg hP_pos.le _)
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by linarith
    exact_mod_cast this
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQP : Q ≤ P := by
    have h1 : (Q : ℝ) ≤ (P : ℝ) :=
      hQ_le.trans ((Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast h1
  have h2Q3_lt_N : 2 * Q ^ 3 < N := by
    have hQ3 : (Q : ℝ) ^ 3 ≤ (P : ℝ) ^ ((3 : ℝ) / 32) := by
      calc (Q : ℝ) ^ 3 ≤ ((P : ℝ) ^ ((1 : ℝ) / 32)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 3
        _ = (P : ℝ) ^ ((3 : ℝ) / 32) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hP_pos.le]; norm_num
    have hP32_le : (P : ℝ) ^ ((3 : ℝ) / 32) ≤ (P : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)).trans_eq (Real.rpow_one _)
    have hP4 : (4 : ℝ) ≤ (P : ℝ) := hP32.trans
      ((Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)).trans_eq (Real.rpow_one _))
    have hlt : (2 * Q ^ 3 : ℝ) < (P ^ 2 : ℝ) := by nlinarith only [hQ3, hP32_le, hP4]
    have hnat : 2 * Q ^ 3 < P ^ 2 := by exact_mod_cast hlt
    exact lt_of_lt_of_le hnat hP2_le_N
  have h2Q_lt_N : 2 * Q < N := by
    have : Q ≤ Q ^ 3 := le_self_pow₀ (by omega) (by omega)
    omega
  -- Step 1: Split integral over majorUnion into sum over majorIndex Q
  let F : ℝ → ℂ := fun α => T_sum P α ^ 5 * ePhase (-(N : ℝ) * α)
  have hF_cont : Continuous F :=
    ((continuous_T_sum P).pow 5).mul (continuous_ePhase.comp (by fun_prop))
  have hint_union : (∫ α in majorUnion Q N, F α) =
      ∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, F α := by
    unfold majorUnion
    exact MeasureTheory.integral_biUnion_finset (majorIndex Q)
      (fun _ _ => measurableSet_Icc) (majorArc_disjoint Q N hQ1 h2Q3_lt_N)
      (fun _ _ => hF_cont.integrableOn_Icc)
  -- Step 2: Shift each arc to [-δ, δ] and compare with main term
  let δ : ℝ := (Q : ℝ) / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos hQ_pos hN_pos
  let J_trunc : ℂ := ∫ β in (-δ)..δ, W_kernel N β ^ 5 * ePhase (-(N : ℝ) * β)
  let J_full : ℂ := ∫ β in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), W_kernel N β ^ 5 * ePhase (-(N : ℝ) * β)
  have harc_shift : ∀ x ∈ majorIndex Q,
      (∫ α in majorArc Q N x.1 x.2, F α) =
        ∫ β in (-δ)..δ, F ((x.2 : ℝ) / (x.1 : ℝ) + β) := by
    intro x _
    unfold majorArc
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by change (x.2 : ℝ) / (x.1 : ℝ) - δ ≤ (x.2 : ℝ) / (x.1 : ℝ) + δ; linarith)]
    have h := intervalIntegral.integral_comp_add_left F ((x.2 : ℝ) / (x.1 : ℝ)) (a := -δ) (b := δ)
    have hlo : (x.2 : ℝ) / (x.1 : ℝ) + (-δ) = (x.2 : ℝ) / (x.1 : ℝ) - (Q : ℝ) / (N : ℝ) := by
      dsimp only [δ]; ring
    have hhi : (x.2 : ℝ) / (x.1 : ℝ) + δ = (x.2 : ℝ) / (x.1 : ℝ) + (Q : ℝ) / (N : ℝ) := rfl
    rw [hlo, hhi] at h
    exact h.symm
  have hlogP_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP_ge1
  have hnorm_T_triv : ∀ α : ℝ, ‖T_sum P α‖ ≤ (P : ℝ) * (Real.log (P : ℝ) + 1) := by
    intro α
    unfold T_sum
    calc ‖∑ n ∈ Icc 1 P, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖
        ≤ ∑ n ∈ Icc 1 P, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Icc 1 P, (Real.log (P : ℝ) + 1) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hlg : Real.log (n : ℝ) ≤ Real.log (P : ℝ) :=
            Real.log_le_log (by exact_mod_cast (show 0 < n by have := (mem_Icc.mp hn).1; omega))
              (by exact_mod_cast (mem_Icc.mp hn).2)
          have h1 := ArithmeticFunction.vonMangoldt_le_log.trans hlg
          linarith
      _ = (P : ℝ) * (Real.log (P : ℝ) + 1) := by simp [Nat.card_Icc]; ring
  have harc_approx : ∀ x ∈ majorIndex Q,
      ‖(∫ α in majorArc Q N x.1 x.2, F α) -
        ((G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) ^ 5 *
          ePhase (-((x.2 : ℝ) * (N : ℝ) / (x.1 : ℝ)))) * J_trunc‖ ≤
      170 * C_maj * (Q : ℝ) ^ 3 * (P : ℝ) ^ ((89 : ℝ) / 32) * (Real.log (P : ℝ) + 1) ^ 5 := by
    intro x hx
    rw [harc_shift x hx]
    let mainFn : ℝ → ℂ := fun β =>
      ((G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) * W_kernel N β) ^ 5 *
        ePhase (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β))
    have hmain_int : (∫ β in (-δ)..δ, mainFn β) =
        ((G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) ^ 5 *
          ePhase (-((x.2 : ℝ) * (N : ℝ) / (x.1 : ℝ)))) * J_trunc := by
      dsimp only [mainFn, J_trunc]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun β _ => ?_)
      have hph : ePhase (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β)) =
          ePhase (-((x.2 : ℝ) * (N : ℝ) / (x.1 : ℝ))) * ePhase (-(N : ℝ) * β) := by
        rw [← ePhase_add]; congr 1; ring
      rw [mul_pow, hph]
      ring
    rw [← hmain_int]
    have hcont1 : Continuous (fun β => F ((x.2 : ℝ) / (x.1 : ℝ) + β)) :=
      hF_cont.comp (continuous_const.add continuous_id)
    have hcont2 : Continuous mainFn :=
      ((continuous_const.mul (continuous_W_kernel N)).pow 5).mul (continuous_ePhase.comp (by fun_prop))
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    have hG_div_le : ‖G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)‖ ≤ 1 := by
      obtain ⟨hq1, _, _, _⟩ := (mem_majorIndex_iff Q x).mp hx
      have hphi_pos : (0 : ℝ) < (Nat.totient x.1 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [norm_div, Complex.norm_natCast, div_le_one hphi_pos, G_gauss_eq_sum_redRes]
      calc ‖∑ r ∈ redRes x.1, ePhase ((x.2 : ℝ) * (r : ℝ) ^ 2 / (x.1 : ℝ))‖
          ≤ ∑ r ∈ redRes x.1, ‖ePhase ((x.2 : ℝ) * (r : ℝ) ^ 2 / (x.1 : ℝ))‖ := norm_sum_le _ _
        _ = (Nat.totient x.1 : ℝ) := by simp [norm_ePhase, card_redRes]
    have hW_le_2P : ∀ β : ℝ, ‖(G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) * W_kernel N β‖ ≤
        2 * (P : ℝ) * (Real.log (P : ℝ) + 1) := by
      intro β
      rw [norm_mul]
      have hsqrtN_le : Real.sqrt (N : ℝ) ≤ 2 * (P : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith only [hN_le, sq_nonneg (P : ℝ)]
      calc ‖G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)‖ * ‖W_kernel N β‖
          ≤ 1 * Real.sqrt (N : ℝ) := mul_le_mul hG_div_le (W_kernel_trivial_bound N β) (norm_nonneg _) zero_le_one
        _ = Real.sqrt (N : ℝ) := one_mul _
        _ ≤ 2 * (P : ℝ) := hsqrtN_le
        _ ≤ 2 * (P : ℝ) * (Real.log (P : ℝ) + 1) := by nlinarith only [hP_pos, hlogP_nn]
    have hpt_diff : ∀ β ∈ Set.Icc (-δ) δ,
        ‖F ((x.2 : ℝ) / (x.1 : ℝ) + β) - mainFn β‖ ≤
        85 * C_maj * (Q : ℝ) ^ 2 * (P : ℝ) ^ ((153 : ℝ) / 32) * (Real.log (P : ℝ) + 1) ^ 5 := by
      intro β hβ
      have hβabs : |β| ≤ (Q : ℝ) / (N : ℝ) := abs_le.mpr hβ
      dsimp only [F, mainFn]
      rw [← sub_mul, norm_mul, norm_ePhase, mul_one]
      have h5 := norm_pow_five_sub_le (T_sum P ((x.2 : ℝ) / (x.1 : ℝ) + β))
        ((G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) * W_kernel N β)
      have hdiff := hTmaj N Q x.1 x.2 hQ1 hN1 hQP hx β hβabs
      have h4sum : ‖T_sum P ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 4 +
          ‖(G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) * W_kernel N β‖ ^ 4 ≤
          17 * (P : ℝ) ^ 4 * (Real.log (P : ℝ) + 1) ^ 4 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_T_triv ((x.2 : ℝ) / (x.1 : ℝ) + β)) 4
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hW_le_2P β) 4
        linarith [show ((P : ℝ) * (Real.log (P : ℝ) + 1)) ^ 4 = (P : ℝ) ^ 4 * (Real.log (P : ℝ) + 1) ^ 4 by ring,
          show (2 * (P : ℝ) * (Real.log (P : ℝ) + 1)) ^ 4 = 16 * (P : ℝ) ^ 4 * (Real.log (P : ℝ) + 1) ^ 4 by ring]
      have hrpow153 : (P : ℝ) ^ ((25 : ℝ) / 32) * (P : ℝ) ^ 4 = (P : ℝ) ^ ((153 : ℝ) / 32) := by
        rw [← Real.rpow_natCast (P : ℝ) 4, ← Real.rpow_add hP_pos]; norm_num
      calc ‖T_sum P ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 5 -
              ((G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) * W_kernel N β) ^ 5‖
          ≤ 5 * ‖T_sum P ((x.2 : ℝ) / (x.1 : ℝ) + β) -
              (G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) * W_kernel N β‖ *
            (‖T_sum P ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 4 +
              ‖(G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) * W_kernel N β‖ ^ 4) := h5
        _ ≤ 5 * (C_maj * (Q : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32)) *
              (17 * (P : ℝ) ^ 4 * (Real.log (P : ℝ) + 1) ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by norm_num)) h4sum (by positivity) (by positivity)
        _ = 85 * C_maj * (Q : ℝ) ^ 2 * ((P : ℝ) ^ ((25 : ℝ) / 32) * (P : ℝ) ^ 4) *
              (Real.log (P : ℝ) + 1) ^ 5 := by ring
        _ = 85 * C_maj * (Q : ℝ) ^ 2 * (P : ℝ) ^ ((153 : ℝ) / 32) * (Real.log (P : ℝ) + 1) ^ 5 := by
            rw [hrpow153]
    have hint_bd : ‖∫ β in (-δ)..δ, (F ((x.2 : ℝ) / (x.1 : ℝ) + β) - mainFn β)‖ ≤
        (2 * δ) * (85 * C_maj * (Q : ℝ) ^ 2 * (P : ℝ) ^ ((153 : ℝ) / 32) * (Real.log (P : ℝ) + 1) ^ 5) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      have hmono := intervalIntegral.integral_mono_on (by linarith : -δ ≤ δ)
        ((hcont1.sub hcont2).norm.intervalIntegrable (μ := volume) _ _)
        (continuous_const.intervalIntegrable (μ := volume) _ _) hpt_diff
      refine hmono.trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : δ - (-δ) = 2 * δ := by ring
      rw [hlen]
    refine hint_bd.trans ?_
    have hδ_le : 2 * δ ≤ 2 * (Q : ℝ) / (P : ℝ) ^ 2 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_le_div_iff₀ hN_pos (sq_pos_of_pos hP_pos)]
      have hP2N : (P : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hP2_le_N
      nlinarith only [hP2N, hQ_pos]
    have hrpow89 : (P : ℝ) ^ ((153 : ℝ) / 32) / (P : ℝ) ^ 2 = (P : ℝ) ^ ((89 : ℝ) / 32) := by
      rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_sub hP_pos]; norm_num
    calc (2 * δ) * (85 * C_maj * (Q : ℝ) ^ 2 * (P : ℝ) ^ ((153 : ℝ) / 32) * (Real.log (P : ℝ) + 1) ^ 5)
        ≤ (2 * (Q : ℝ) / (P : ℝ) ^ 2) *
            (85 * C_maj * (Q : ℝ) ^ 2 * (P : ℝ) ^ ((153 : ℝ) / 32) * (Real.log (P : ℝ) + 1) ^ 5) :=
          mul_le_mul_of_nonneg_right hδ_le (by positivity)
      _ = 170 * C_maj * (Q : ℝ) ^ 3 * ((P : ℝ) ^ ((153 : ℝ) / 32) / (P : ℝ) ^ 2) *
            (Real.log (P : ℝ) + 1) ^ 5 := by ring
      _ = 170 * C_maj * (Q : ℝ) ^ 3 * (P : ℝ) ^ ((89 : ℝ) / 32) * (Real.log (P : ℝ) + 1) ^ 5 := by
          rw [hrpow89]
  -- Step 3: Sum of main terms equals S_sing Q N * J_trunc
  have hsum_main_eq :
      (∑ x ∈ majorIndex Q,
        ((G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) ^ 5 *
          ePhase (-((x.2 : ℝ) * (N : ℝ) / (x.1 : ℝ)))) * J_trunc) =
      S_sing Q N * J_trunc := by
    rw [← Finset.sum_mul]
    congr 1
    unfold majorIndex S_sing A_sing
    have hdisj : Set.PairwiseDisjoint (↑(Icc 1 Q) : Set ℕ)
        (fun q => ((range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))) := by
      intro q₁ _ q₂ _ hne
      change Disjoint (((range q₁).filter (fun a => Nat.Coprime a q₁)).image (fun a => (q₁, a)))
        (((range q₂).filter (fun a => Nat.Coprime a q₂)).image (fun a => (q₂, a)))
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
      obtain ⟨_, _, heq⟩ := mem_image.mp hx2
      exact hne (congrArg Prod.fst heq).symm
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    have hinj : Set.InjOn (fun a : ℕ => (q, a)) ↑((range q).filter (fun a => Nat.Coprime a q)) := by
      intro a₁ _ a₂ _ h; exact congrArg Prod.snd h
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [div_pow, Complex.ofReal_pow, Complex.ofReal_natCast, div_eq_mul_inv]
    ring
  -- Step 4: Total approximation error over majorIndex Q
  have happrox_total : ‖(∫ α in majorUnion Q N, F α) - S_sing Q N * J_trunc‖ ≤
      170 * C_maj * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 := by
    rw [hint_union, ← hsum_main_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ x ∈ majorIndex Q,
            ((∫ α in majorArc Q N x.1 x.2, F α) -
              ((G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) ^ 5 *
                ePhase (-((x.2 : ℝ) * (N : ℝ) / (x.1 : ℝ)))) * J_trunc)‖
        ≤ ∑ x ∈ majorIndex Q,
            ‖(∫ α in majorArc Q N x.1 x.2, F α) -
              ((G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) ^ 5 *
                ePhase (-((x.2 : ℝ) * (N : ℝ) / (x.1 : ℝ)))) * J_trunc‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ majorIndex Q,
            (170 * C_maj * (Q : ℝ) ^ 3 * (P : ℝ) ^ ((89 : ℝ) / 32) * (Real.log (P : ℝ) + 1) ^ 5) :=
          Finset.sum_le_sum harc_approx
      _ = ((majorIndex Q).card : ℝ) *
            (170 * C_maj * (Q : ℝ) ^ 3 * (P : ℝ) ^ ((89 : ℝ) / 32) * (Real.log (P : ℝ) + 1) ^ 5) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) ^ 2 *
            (170 * C_maj * (Q : ℝ) ^ 3 * (P : ℝ) ^ ((89 : ℝ) / 32) * (Real.log (P : ℝ) + 1) ^ 5) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_majorIndex_le Q
      _ = 170 * C_maj * ((Q : ℝ) ^ 5 * (P : ℝ) ^ ((89 : ℝ) / 32)) * (Real.log (P : ℝ) + 1) ^ 5 := by
          ring
      _ ≤ 170 * C_maj * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 := by
          have hQ5 : (Q : ℝ) ^ 5 ≤ (P : ℝ) ^ ((5 : ℝ) / 32) := by
            calc (Q : ℝ) ^ 5 ≤ ((P : ℝ) ^ ((1 : ℝ) / 32)) ^ 5 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 5
              _ = (P : ℝ) ^ ((5 : ℝ) / 32) := by
                  rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hP_pos.le]; norm_num
          have hprod : (Q : ℝ) ^ 5 * (P : ℝ) ^ ((89 : ℝ) / 32) ≤ (P : ℝ) ^ ((190 : ℝ) / 64) := by
            calc (Q : ℝ) ^ 5 * (P : ℝ) ^ ((89 : ℝ) / 32)
                ≤ (P : ℝ) ^ ((5 : ℝ) / 32) * (P : ℝ) ^ ((89 : ℝ) / 32) :=
                  mul_le_mul_of_nonneg_right hQ5 (Real.rpow_nonneg hP_pos.le _)
              _ = (P : ℝ) ^ ((94 : ℝ) / 32) := by rw [← Real.rpow_add hP_pos]; norm_num
              _ ≤ (P : ℝ) ^ ((190 : ℝ) / 64) :=
                  Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hprod (by positivity)
  -- Step 5: Singular series and singular integral tail
  obtain ⟨hSim, hSre, hSnrm⟩ := hSsing Q N hQ1 hN24
  have htail_err : ‖S_sing Q N * J_trunc - S_sing Q N * J_full‖ ≤
      2592 * C_s * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 := by
    rw [← mul_sub, norm_mul, norm_sub_rev]
    have htail := singular_integral_tail_bound Q N hQ1 h2Q_lt_N
    have hNQ_le : (N : ℝ) / (Q : ℝ) ≤ 4 * (P : ℝ) ^ ((63 : ℝ) / 32) := by
      rw [div_le_iff₀ hQ_pos]
      have hmul : (P : ℝ) ^ ((63 : ℝ) / 32) * (P : ℝ) ^ ((1 : ℝ) / 32) = (P : ℝ) ^ 2 := by
        rw [← Real.rpow_add hP_pos]; norm_num
      calc (N : ℝ) ≤ 2 * (P : ℝ) ^ 2 := hN_le
        _ = 4 * (P : ℝ) ^ ((63 : ℝ) / 32) * ((1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32)) := by
            rw [← hmul]; ring
        _ ≤ 4 * (P : ℝ) ^ ((63 : ℝ) / 32) * (Q : ℝ) :=
            mul_le_mul_of_nonneg_left hQ_ge_half (by positivity)
    have hNQ32 : ((N : ℝ) / (Q : ℝ)) ^ ((3 : ℝ) / 2) ≤ 8 * (P : ℝ) ^ ((189 : ℝ) / 64) := by
      calc ((N : ℝ) / (Q : ℝ)) ^ ((3 : ℝ) / 2)
          ≤ (4 * (P : ℝ) ^ ((63 : ℝ) / 32)) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hNQ_le (by norm_num)
        _ = (4 : ℝ) ^ ((3 : ℝ) / 2) * ((P : ℝ) ^ ((63 : ℝ) / 32)) ^ ((3 : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hP_pos.le _)
        _ = 8 * (P : ℝ) ^ ((189 : ℝ) / 64) := by
            have h432 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
                ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
              norm_num
            rw [h432, ← Real.rpow_mul hP_pos.le]; norm_num
    have hexp190 : (P : ℝ) ^ ((189 : ℝ) / 64) ≤ (P : ℝ) ^ ((190 : ℝ) / 64) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    have hlog5_ge1 : (1 : ℝ) ≤ (Real.log (P : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith)
    calc ‖S_sing Q N‖ * ‖J_full - J_trunc‖
        ≤ C_s * (324 * ((N : ℝ) / (Q : ℝ)) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul hSnrm htail (norm_nonneg _) hCs_pos.le
      _ ≤ C_s * (324 * (8 * (P : ℝ) ^ ((189 : ℝ) / 64))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNQ32 (by norm_num)) hCs_pos.le
      _ = 2592 * C_s * (P : ℝ) ^ ((189 : ℝ) / 64) := by ring
      _ ≤ 2592 * C_s * (P : ℝ) ^ ((190 : ℝ) / 64) :=
          mul_le_mul_of_nonneg_left hexp190 (by positivity)
      _ ≤ 2592 * C_s * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 := by
          have hnn : 0 ≤ 2592 * C_s * (P : ℝ) ^ ((190 : ℝ) / 64) := by positivity
          nlinarith only [hlog5_ge1, hnn]
  -- Step 6: Main term lower bound (S_sing Q N * J_full).re >= c₁ * P^3
  have hS_lower : c₀ / 2 ≤ (S_sing Q N).re := by
    have hP_sing_le : (2 * (2 * C_s / c₀) ^ 4) ^ 32 ≤ (P : ℝ) := by
      have h1 : (2 * (2 * C_s / c₀) ^ 4) ^ 32 ≤ (Nat.ceil ((2 * (2 * C_s / c₀) ^ 4) ^ 32) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil ((2 * (2 * C_s / c₀) ^ 4) ^ 32) : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 * (2 * C_s / c₀) ^ 4) ^ 32) ≤ P)
      exact h1.trans h2
    have hP32_ge : 2 * (2 * C_s / c₀) ^ 4 ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := by
      have hbase_nn : 0 ≤ 2 * (2 * C_s / c₀) ^ 4 := by positivity
      calc 2 * (2 * C_s / c₀) ^ 4
          = ((2 * (2 * C_s / c₀) ^ 4) ^ 32) ^ ((1 : ℝ) / 32) := by
            rw [← Real.rpow_natCast _ 32, ← Real.rpow_mul hbase_nn]; norm_num
        _ ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := Real.rpow_le_rpow (by positivity) hP_sing_le (by norm_num)
    have hQ_ge_thresh : (2 * C_s / c₀) ^ 4 ≤ (Q : ℝ) := by linarith
    have hQ_neg : (Q : ℝ) ^ (-(1 : ℝ) / 4) ≤ c₀ / (2 * C_s) := by
      have hbase_pos : 0 < 2 * C_s / c₀ := by positivity
      have h1 : (Q : ℝ) ^ (-(1 : ℝ) / 4) ≤ ((2 * C_s / c₀) ^ 4) ^ (-(1 : ℝ) / 4) := by
        rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg hQ_pos.le,
          Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hQ_ge_thresh (by norm_num))
      refine h1.trans_eq ?_
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hbase_pos.le]
      norm_num
      rw [Real.rpow_neg_one, inv_div]
    have hCs_term : C_s * (Q : ℝ) ^ (-(1 : ℝ) / 4) ≤ c₀ / 2 := by
      calc C_s * (Q : ℝ) ^ (-(1 : ℝ) / 4) ≤ C_s * (c₀ / (2 * C_s)) :=
            mul_le_mul_of_nonneg_left hQ_neg hCs_pos.le
        _ = c₀ / 2 := by field_simp [hCs_pos.ne']
    linarith
  obtain ⟨hJim, hJre⟩ := singular_integral_full_lower N hN25
  have hmain_re : c₁ * (P : ℝ) ^ 3 ≤ (S_sing Q N * J_full).re := by
    rw [Complex.mul_re, hSim, hJim, mul_zero, sub_zero]
    have hP3_le : (P : ℝ) ^ 3 ≤ (N : ℝ) ^ ((3 : ℝ) / 2) := by
      have hP2N : (P : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hP2_le_N
      calc (P : ℝ) ^ 3 = ((P : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_mul hP_pos.le]; norm_num
        _ ≤ (N : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) hP2N (by norm_num)
    have hJ_P3 : (P : ℝ) ^ 3 / 320000 ≤ J_full.re := by linarith
    calc c₁ * (P : ℝ) ^ 3 = (c₀ / 2) * ((P : ℝ) ^ 3 / 320000) := by dsimp only [c₁]; ring
      _ ≤ (S_sing Q N).re * J_full.re :=
          mul_le_mul hS_lower hJ_P3 (by positivity) (by linarith)
  -- Step 7: Combine main term and total error
  have hdiff_all : ‖(∫ α in majorUnion Q N, F α) - S_sing Q N * J_full‖ ≤
      C₁ * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 := by
    have hsplit_sub : (∫ α in majorUnion Q N, F α) - S_sing Q N * J_full =
        ((∫ α in majorUnion Q N, F α) - S_sing Q N * J_trunc) +
          (S_sing Q N * J_trunc - S_sing Q N * J_full) := by ring
    rw [hsplit_sub]
    have h1 := (norm_add_le _ _).trans (add_le_add happrox_total htail_err)
    have hnn : 0 ≤ (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 := by positivity
    dsimp only [C₁]
    have hexpC : (170 * C_maj + 2592 * C_s + 1) * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 =
        170 * C_maj * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 +
        2592 * C_s * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 +
        (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 := by ring
    linarith only [h1, hnn, hexpC]
  have hre_diff : (S_sing Q N * J_full).re - (∫ α in majorUnion Q N, F α).re ≤
      ‖(∫ α in majorUnion Q N, F α) - S_sing Q N * J_full‖ := by
    have h1 : (S_sing Q N * J_full).re - (∫ α in majorUnion Q N, F α).re =
        -((∫ α in majorUnion Q N, F α) - S_sing Q N * J_full).re := by
      rw [Complex.sub_re]; ring
    rw [h1]
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  change c₁ * (P : ℝ) ^ 3 - C₁ * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 ≤
    (∫ α in majorUnion Q N, F α).re
  linarith only [hmain_re, hdiff_all, hre_diff]

end

end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares