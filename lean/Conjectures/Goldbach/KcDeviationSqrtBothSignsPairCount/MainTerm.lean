import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.SupBound

/-!
Lower bound for the truncated singular series at every level, and the resulting lower bound
for the major-arc main term of the smoothed binary problem.
-/

open Complex Real MeasureTheory Set Filter Finset
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase unitMean coefficient)
open scoped BigOperators

noncomputable section

namespace KcSqrtPair

open KcWPM

/-- `∑_{i=1}^{J} 1/i^2 ≤ 2 - 1/J`. -/
lemma sum_inv_sq_le (J : ℕ) (hJ : 1 ≤ J) :
    (∑ i ∈ Finset.Icc 1 J, (1 : ℝ) / (i : ℝ) ^ 2) ≤ 2 - 1 / (J : ℝ) := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h : 1 / ((k : ℝ) + 1) ^ 2 + 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

/-- Sum of `1/(p-1)^2` over odd primes up to `P` is at most `1/2`. -/
lemma sum_odd_prime_inv_sq (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2) :
    (∑ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 1 / 2 := by
  classical
  -- index odd primes by j = (p - 1) / 2 ≥ 1
  set g : ℕ → ℕ := fun p => (p - 1) / 2 with hg
  have hodd : ∀ p ∈ s, p % 2 = 1 ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨hpp, hp2⟩ := hs p hp
    have h1 := hpp.eq_one_or_self_of_dvd 2
    have hodd' : p % 2 = 1 := by
      rcases Nat.even_or_odd p with he | ho
      · exfalso
        have h2 : 2 ∣ p := even_iff_two_dvd.mp he
        rcases h1 h2 with h | h
        · omega
        · exact hp2 h.symm
      · exact Nat.odd_iff.mp ho
    have h3 : 2 ≤ p := hpp.two_le
    exact ⟨hodd', by omega⟩
  have hinj : Set.InjOn g s := by
    intro a ha b hb hab
    have ha' := hodd a ha
    have hb' := hodd b hb
    simp only [hg] at hab
    omega
  have hterm : ∀ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 = (1 / 4) * (1 / ((g p : ℕ) : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨hpo, hp3⟩ := hodd p hp
    have hgp : 2 * g p + 1 = p := by simp only [hg]; omega
    have hpr : (p : ℝ) - 1 = 2 * ((g p : ℕ) : ℝ) := by
      have : (p : ℝ) = 2 * ((g p : ℕ) : ℝ) + 1 := by exact_mod_cast hgp.symm
      linarith
    have hgpos : (0 : ℝ) < ((g p : ℕ) : ℝ) := by
      have : 1 ≤ g p := by simp only [hg]; omega
      exact_mod_cast this
    rw [hpr]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_image (f := fun j : ℕ =>
    (1 : ℝ) / ((j : ℕ) : ℝ) ^ 2) hinj]
  set J : ℕ := (s.image g).sup id + 1
  have hsub : s.image g ⊆ Finset.Icc 1 J := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    have h1 : 1 ≤ g p := by
      have := hodd p hp
      simp only [hg]; omega
    have h2 : g p ≤ (s.image g).sup id := by
      have := Finset.le_sup (f := id) (Finset.mem_image_of_mem g hp)
      simpa using this
    exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  have hle : (∑ j ∈ s.image g, (1 : ℝ) / ((j : ℕ) : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / ((j : ℕ) : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hJ := sum_inv_sq_le J (by omega)
  have hJpos : (0 : ℝ) < 1 / (J : ℝ) := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
    positivity
  nlinarith

/-- `∏ (1 + x_i) ≤ exp (∑ x_i)` for nonnegative `x_i`. -/
lemma prod_one_add_le_exp {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∏ i ∈ s, (1 + x i)) ≤ Real.exp (∑ i ∈ s, x i) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i hi => by linarith [hx i hi]) (fun i _ => ?_)
  have := Real.add_one_le_exp (x i)
  linarith

lemma exp_half_le : Real.exp (1 / 2) ≤ 7 / 4 := by
  have h := Real.exp_one_lt_d9
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- The truncated singular series is at least `1/4` for every even target and every level. -/
theorem truncSing_ge {n P : ℕ} (hn : Even n) (hP : 1 ≤ P) :
    (1 / 4 : ℝ) ≤ GoldbachDensity.truncatedSingular n P := by
  classical
  set Pr := GoldbachDensity.primesThrough P with hPr
  set D := Pr.filter (fun p => p ∣ n) with hD
  set N := Pr.filter (fun p => ¬ p ∣ n) with hN
  have hPrp : ∀ p ∈ Pr, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  -- the terms of the product split
  set lp : Finset ℕ → ℝ := fun s => ∏ p ∈ s, GoldbachDensity.localTerm n p with hlp
  set f : Finset ℕ → ℝ := fun s =>
    if GoldbachDensity.modulusOf s ≤ P then lp s else 0 with hf
  have hT : GoldbachDensity.truncatedSingular n P = ∑ s ∈ Pr.powerset, f s := by
    simp only [GoldbachDensity.truncatedSingular, hf, hlp, GoldbachDensity.localProduct, hPr]
  -- decompose subsets of Pr as unions of a subset of D and a subset of N
  have hdisj : Disjoint D N := by
    rw [hD, hN]
    exact Finset.disjoint_filter_filter_not Pr Pr _
  have hsplit : (∑ s ∈ Pr.powerset, f s) =
      ∑ t ∈ D.powerset, ∑ u ∈ N.powerset, f (t ∪ u) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij' (fun x _ => x.1 ∪ x.2)
      (fun s _ => (s.filter (fun p => p ∣ n), s.filter (fun p => ¬ p ∣ n))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      rw [Finset.mem_powerset] at h1 h2 ⊢
      exact Finset.union_subset (h1.trans (Finset.filter_subset _ _)) (h2.trans (Finset.filter_subset _ _))
    · intro s hs
      rw [Finset.mem_powerset] at hs
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [Finset.mem_powerset, hD]
        exact Finset.filter_subset_filter _ hs
      · rw [Finset.mem_powerset, hN]
        exact Finset.filter_subset_filter _ hs
    · intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      rw [Finset.mem_powerset] at h1 h2
      have hx1 : ∀ p ∈ x.1, p ∣ n := fun p hp => (Finset.mem_filter.mp (h1 hp)).2
      have hx2 : ∀ p ∈ x.2, ¬ p ∣ n := fun p hp => (Finset.mem_filter.mp (h2 hp)).2
      ext1
      · ext p
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hd⟩
          · exact h
          · exact absurd hd (hx2 p h)
        · intro h; exact ⟨Or.inl h, hx1 p h⟩
      · ext p
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hd⟩
          · exact absurd (hx1 p h) hd
          · exact h
        · intro h; exact ⟨Or.inr h, hx2 p h⟩
    · intro s _
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · intro x _
      rfl
  -- the product over a disjoint union
  have hlp_union : ∀ t ∈ D.powerset, ∀ u ∈ N.powerset, lp (t ∪ u) = lp t * lp u := by
    intro t ht u hu
    rw [Finset.mem_powerset] at ht hu
    have : Disjoint t u := Finset.disjoint_of_subset_left ht (Finset.disjoint_of_subset_right hu hdisj)
    simp only [hlp]
    exact Finset.prod_union this
  -- nonnegativity on D, and absolute values on N
  have hlpD : ∀ t ∈ D.powerset, 0 ≤ lp t := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    refine Finset.prod_nonneg fun p hp => ?_
    have hpD := ht hp
    have hpd : p ∣ n := (Finset.mem_filter.mp hpD).2
    have hpp : Nat.Prime p := hPrp p (Finset.mem_filter.mp hpD).1
    have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    simp only [GoldbachDensity.localTerm, hpd, ite_true]
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hN_odd : ∀ p ∈ N, Nat.Prime p ∧ p ≠ 2 := by
    intro p hp
    have hpN := Finset.mem_filter.mp hp
    refine ⟨hPrp p hpN.1, ?_⟩
    rintro rfl
    exact hpN.2 (even_iff_two_dvd.mp hn)
  have habsN : ∀ u ∈ N.powerset, |lp u| = ∏ p ∈ u, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
    intro u hu
    rw [Finset.mem_powerset] at hu
    simp only [hlp]
    rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpN := Finset.mem_filter.mp (hu hp)
    have hpp : Nat.Prime p := hPrp p hpN.1
    have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    simp only [GoldbachDensity.localTerm, hpN.2, ite_false]
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
  have hprodN : (∑ u ∈ N.powerset, |lp u|) ≤ 7 / 4 := by
    rw [Finset.sum_congr rfl habsN, ← Finset.prod_one_add]
    refine (prod_one_add_le_exp N _ (fun p _ => by positivity)).trans ?_
    refine le_trans ?_ exp_half_le
    exact Real.exp_le_exp.mpr (sum_odd_prime_inv_sq N hN_odd)
  -- inner sums
  have hinner : ∀ t ∈ D.powerset,
      (if GoldbachDensity.modulusOf t ≤ P then lp t / 4 else 0) ≤ ∑ u ∈ N.powerset, f (t ∪ u) := by
    intro t ht
    have hmono : ∀ u ∈ N.powerset, GoldbachDensity.modulusOf t ≤ GoldbachDensity.modulusOf (t ∪ u) := by
      intro u hu
      simp only [GoldbachDensity.modulusOf]
      refine Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left ?_
      intro p hp _
      rw [Finset.mem_powerset] at ht hu
      rcases Finset.mem_union.mp hp with h | h
      · exact (hPrp p (Finset.mem_filter.mp (ht h)).1).one_lt.le
      · exact (hPrp p (Finset.mem_filter.mp (hu h)).1).one_lt.le
    split_ifs with hmt
    · -- the empty u contributes lp t; the others are bounded in absolute value
      have hempty : (∅ : Finset ℕ) ∈ N.powerset := Finset.empty_mem_powerset N
      have hf_empty : f (t ∪ ∅) = lp t := by
        simp only [hf, Finset.union_empty, hmt, ite_true]
      have hbound : ∀ u ∈ N.powerset, -(lp t * |lp u|) ≤ f (t ∪ u) := by
        intro u hu
        have h0 := hlpD t ht
        simp only [hf]
        split_ifs
        · rw [hlp_union t ht u hu]
          have := neg_abs_le (lp u)
          nlinarith
        · have : 0 ≤ lp t * |lp u| := mul_nonneg h0 (abs_nonneg _)
          linarith
      rw [← Finset.add_sum_erase _ _ hempty, hf_empty]
      have hrest : -(lp t * ∑ u ∈ N.powerset.erase ∅, |lp u|) ≤
          ∑ u ∈ N.powerset.erase ∅, f (t ∪ u) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun u hu => hbound u (Finset.mem_of_mem_erase hu)
      have hsum_erase : (∑ u ∈ N.powerset.erase ∅, |lp u|) ≤ 3 / 4 := by
        have h := Finset.add_sum_erase N.powerset (fun u => |lp u|) hempty
        have hl0 : |lp ∅| = 1 := by simp [hlp]
        rw [hl0] at h
        linarith
      have h0 := hlpD t ht
      have : lp t * ∑ u ∈ N.powerset.erase ∅, |lp u| ≤ lp t * (3 / 4) :=
        mul_le_mul_of_nonneg_left hsum_erase h0
      linarith
    · -- no admissible u at all; the sum vanishes
      have hzero : ∀ u ∈ N.powerset, f (t ∪ u) = 0 := by
        intro u hu
        simp only [hf]
        rw [if_neg]
        intro hle
        exact hmt ((hmono u hu).trans hle)
      rw [Finset.sum_eq_zero hzero]
  rw [hT, hsplit]
  have hempty_D : (∅ : Finset ℕ) ∈ D.powerset := Finset.empty_mem_powerset D
  calc (1 / 4 : ℝ)
      = if GoldbachDensity.modulusOf (∅ : Finset ℕ) ≤ P then lp ∅ / 4 else 0 := by
        simp [GoldbachDensity.modulusOf, hlp, hP]
    _ ≤ ∑ t ∈ D.powerset, (if GoldbachDensity.modulusOf t ≤ P then lp t / 4 else 0) := by
        refine Finset.single_le_sum (f := fun t =>
          if GoldbachDensity.modulusOf t ≤ P then lp t / 4 else 0) (fun t ht => ?_) hempty_D
        split_ifs
        · exact div_nonneg (hlpD t ht) (by norm_num)
        · exact le_rfl
    _ ≤ ∑ t ∈ D.powerset, ∑ u ∈ N.powerset, f (t ∪ u) := Finset.sum_le_sum hinner

/-- The major-arc main term is at least `W / 4` in the window `|n - M| ≤ W / 16`. -/
theorem main_term_ge {M n Q : ℕ} (hMeven : Even M) (hn : Even n) {W : ℝ} (hW : 16 ≤ W)
    (hWM : W + 2 ≤ (M : ℝ) / 2) (hnM : |(n : ℝ) - (M : ℝ)| ≤ W / 16) (hQ : 1 ≤ Q)
    (hQW : 512 * (Q : ℝ) ^ 2 + 1 ≤ W / 4) :
    W / 4 ≤ (∫ α in (0 : ℝ)..1, QmodΦ M W Q (tauQ Q) α ^ 2 * phase (-((n : ℝ) * α))).re := by
  have hτ := tauQ_pos hQ
  have hsep := tauQ_sep hQ
  have hτ2 : tauQ Q ≤ 1 / 2 := (tauQ_le_quarter hQ).trans (by norm_num)
  rw [coef_QmodΦ_sq M Q n W (tauQ Q) hQ hτ hsep, KcNPS.singtrunc_Tr_eq]
  set I : ℂ := ∫ η in (-tauQ Q)..tauQ Q, VΦ M W η ^ 2 * phase (-((n : ℝ) * η)) with hI
  have hclose := int_VΦ_sq_close (n := n) hMeven (by linarith) hWM hτ hτ2
  rw [← hI] at hclose
  have hconv := convΦ_ge hMeven hW hWM hnM
  have h128 : 128 / tauQ Q = 512 * (Q : ℝ) ^ 2 := by
    unfold tauQ
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    field_simp
    ring
  have hre : (convΦ M W n : ℝ) - 128 / tauQ Q ≤ I.re := by
    have h1 := Complex.abs_re_le_norm (I - ((convΦ M W n : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 := (abs_le.mp (h1.trans hclose)).1
    linarith
  have hIre : W ≤ I.re := by linarith
  have hTS := truncSing_ge (P := Q) hn hQ
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith

end KcSqrtPair
