import Mathlib

namespace LaurentNatTwoIrreduciblesAux

open scoped Classical

private noncomputable def eval1 (p : LaurentPolynomial ℕ) : ℕ :=
  Finsupp.sum p.coeff (fun _ c => c)

private lemma eval1_eq_sum (p : LaurentPolynomial ℕ) :
    eval1 p = ∑ k ∈ p.coeff.support, p.coeff k := rfl

private lemma eval1_zero : eval1 (0 : LaurentPolynomial ℕ) = 0 := by
  unfold eval1
  rw [AddMonoidAlgebra.coeff_zero]
  exact Finsupp.sum_zero_index

private lemma eval1_add (p q : LaurentPolynomial ℕ) :
    eval1 (p + q) = eval1 p + eval1 q := by
  unfold eval1
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma eval1_single (k : ℤ) (c : ℕ) :
    eval1 (AddMonoidAlgebra.single k c : LaurentPolynomial ℕ) = c := by
  unfold eval1
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index rfl

private lemma eval1_one : eval1 (1 : LaurentPolynomial ℕ) = 1 := by
  change eval1 (AddMonoidAlgebra.single (0 : ℤ) (1 : ℕ) : LaurentPolynomial ℕ) = 1
  exact eval1_single 0 1

private lemma coeff_add_eq (p q : LaurentPolynomial ℕ) (k : ℤ) :
    (p + q).coeff k = p.coeff k + q.coeff k := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma coeff_single_eq (a : ℤ) (c : ℕ) (k : ℤ) :
    (AddMonoidAlgebra.single a c : LaurentPolynomial ℕ).coeff k = if a = k then c else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma coeff_mul_eq (u v : LaurentPolynomial ℕ) (k : ℤ) :
    (u * v).coeff k =
      ∑ i ∈ u.coeff.support, ∑ j ∈ v.coeff.support,
        if i + j = k then u.coeff i * v.coeff j else 0 := by
  rw [AddMonoidAlgebra.coeff_mul]
  rfl

private lemma le_coeff_mul_add (u v : LaurentPolynomial ℕ) (i j : ℤ)
    (hi : i ∈ u.coeff.support) (hj : j ∈ v.coeff.support) :
    u.coeff i * v.coeff j ≤ (u * v).coeff (i + j) := by
  rw [coeff_mul_eq]
  have hinner : u.coeff i * v.coeff j ≤
      ∑ j' ∈ v.coeff.support, if i + j' = i + j then u.coeff i * v.coeff j' else 0 := by
    have hmem := Finset.single_le_sum
      (f := fun j' => if i + j' = i + j then u.coeff i * v.coeff j' else 0)
      (fun _ _ => Nat.zero_le _) hj
    simpa using hmem
  exact le_trans hinner
    (Finset.single_le_sum
      (f := fun i' => ∑ j' ∈ v.coeff.support, if i' + j' = i + j then u.coeff i' * v.coeff j' else 0)
      (fun _ _ => Nat.zero_le _) hi)

private lemma add_mem_support_mul (u v : LaurentPolynomial ℕ) (i j : ℤ)
    (hi : i ∈ u.coeff.support) (hj : j ∈ v.coeff.support) :
    i + j ∈ (u * v).coeff.support := by
  rw [Finsupp.mem_support_iff]
  have h1 : 0 < u.coeff i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have h2 : 0 < v.coeff j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have hle := le_coeff_mul_add u v i j hi hj
  have hpos : 0 < u.coeff i * v.coeff j := Nat.mul_pos h1 h2
  omega

private lemma eval1_mul (u v : LaurentPolynomial ℕ) :
    eval1 (u * v) = eval1 u * eval1 v := by
  rw [eval1_eq_sum, eval1_eq_sum, eval1_eq_sum]
  simp_rw [coeff_mul_eq]
  rw [Finset.sum_comm]
  have h1 : ∀ i ∈ u.coeff.support,
      ∑ k ∈ (u * v).coeff.support, ∑ j ∈ v.coeff.support,
        (if i + j = k then u.coeff i * v.coeff j else 0) =
      ∑ j ∈ v.coeff.support, u.coeff i * v.coeff j := by
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hmem : i + j ∈ (u * v).coeff.support := add_mem_support_mul u v i j hi hj
    rw [Finset.sum_ite_eq _ (i + j)]
    simp [hmem]
  rw [Finset.sum_congr rfl h1]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma two_le_coeff_mul_of_two_pairs (u v : LaurentPolynomial ℕ)
    (i₁ i₂ j₁ j₂ k : ℤ) (hi₁ : i₁ ∈ u.coeff.support) (hi₂ : i₂ ∈ u.coeff.support)
    (hj₁ : j₁ ∈ v.coeff.support) (hj₂ : j₂ ∈ v.coeff.support)
    (hne : i₁ ≠ i₂) (h1 : i₁ + j₁ = k) (h2 : i₂ + j₂ = k) :
    2 ≤ (u * v).coeff k := by
  rw [coeff_mul_eq]
  let F : ℤ → ℕ := fun i =>
    ∑ j ∈ v.coeff.support, if i + j = k then u.coeff i * v.coeff j else 0
  have hF1 : 1 ≤ F i₁ := by
    have hpos : 1 ≤ u.coeff i₁ * v.coeff j₁ :=
      Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₁))
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₁))
    have hle := Finset.single_le_sum
      (f := fun j => if i₁ + j = k then u.coeff i₁ * v.coeff j else 0)
      (fun _ _ => Nat.zero_le _) hj₁
    rw [if_pos h1] at hle
    exact le_trans hpos hle
  have hF2 : 1 ≤ F i₂ := by
    have hpos : 1 ≤ u.coeff i₂ * v.coeff j₂ :=
      Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₂))
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₂))
    have hle := Finset.single_le_sum
      (f := fun j => if i₂ + j = k then u.coeff i₂ * v.coeff j else 0)
      (fun _ _ => Nat.zero_le _) hj₂
    rw [if_pos h2] at hle
    exact le_trans hpos hle
  have hsub : ({i₁, i₂} : Finset ℤ) ⊆ u.coeff.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum : ∑ i ∈ ({i₁, i₂} : Finset ℤ), F i ≤ ∑ i ∈ u.coeff.support, F i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne] at hsum
  exact le_trans (by omega : 2 ≤ F i₁ + F i₂) hsum

private lemma exists_add_of_mem_support_mul (u v : LaurentPolynomial ℕ) (k : ℤ)
    (hk : k ∈ (u * v).coeff.support) :
    ∃ i ∈ u.coeff.support, ∃ j ∈ v.coeff.support, i + j = k := by
  have hne : (u * v).coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
  rw [coeff_mul_eq] at hne
  obtain ⟨i, hi, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi_ne
  by_cases heq : i + j = k
  · exact ⟨i, hi, j, hj, heq⟩
  · simp [heq] at hj_ne

private lemma isUnit_single_one (k : ℤ) :
    IsUnit (AddMonoidAlgebra.single k (1 : ℕ) : LaurentPolynomial ℕ) := by
  refine ⟨⟨AddMonoidAlgebra.single k 1, AddMonoidAlgebra.single (-k) 1, ?_, ?_⟩, rfl⟩
  · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    rfl
  · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
    rfl

private lemma isUnit_iff_eval1_eq_one (p : LaurentPolynomial ℕ) :
    IsUnit p ↔ eval1 p = 1 := by
  constructor
  · rintro ⟨⟨a, b, hab, _⟩, rfl⟩
    have h := congrArg eval1 hab
    rw [eval1_mul, eval1_one] at h
    exact (mul_eq_one.mp h).1
  · intro h1
    have hne : p.coeff.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [eval1_eq_sum, hempty, Finset.sum_empty] at h1
      omega
    obtain ⟨k, hk⟩ := hne
    have hpk_pos : 0 < p.coeff k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
    have hle : p.coeff k ≤ eval1 p :=
      Finset.single_le_sum (f := fun i => p.coeff i) (fun _ _ => Nat.zero_le _) hk
    have hpk_one : p.coeff k = 1 := by omega
    have hother : ∀ j ∈ p.coeff.support, j = k := by
      intro j hj
      by_contra hjk
      have hpj_pos : 0 < p.coeff j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hsub : ({k, j} : Finset ℤ) ⊆ p.coeff.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum : ∑ i ∈ ({k, j} : Finset ℤ), p.coeff i ≤ eval1 p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hjk)] at hsum
      omega
    have hpeq : p = (AddMonoidAlgebra.single k (1 : ℕ) : LaurentPolynomial ℕ) := by
      apply AddMonoidAlgebra.ext
      ext j
      rw [coeff_single_eq]
      by_cases hjk : k = j
      · subst hjk; simp [hpk_one]
      · simp only [hjk, ite_false]
        by_contra hnz
        have hjmem : j ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hnz
        exact hjk (hother j hjmem).symm
    rw [hpeq]
    exact isUnit_single_one k

private lemma irreducible_of_eval1_eq_two (p : LaurentPolynomial ℕ) (h2 : eval1 p = 2) :
    Irreducible p := by
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_eval1_eq_one]; omega
  · intro u v huv
    have hm := congrArg eval1 huv
    rw [eval1_mul, h2] at hm
    rw [isUnit_iff_eval1_eq_one, isUnit_iff_eval1_eq_one]
    rcases Nat.eq_zero_or_pos (eval1 u) with hu0 | hupos
    · rw [hu0, zero_mul] at hm; omega
    · rcases Nat.eq_zero_or_pos (eval1 v) with hv0 | hvpos
      · rw [hv0, mul_zero] at hm; omega
      · by_contra hboth
        push Not at hboth
        have hu2 : 2 ≤ eval1 u := by omega
        have hv2 : 2 ≤ eval1 v := by omega
        have h4 : 4 ≤ eval1 u * eval1 v := Nat.mul_le_mul hu2 hv2
        omega

private lemma two_le_support_card_of_mul_coeff_one (p u v : LaurentPolynomial ℕ)
    (hp : p = u * v) (hu : ¬ IsUnit u) (hk1 : ∃ k1, p.coeff k1 = 1) :
    2 ≤ u.coeff.support.card := by
  obtain ⟨k1, hk1⟩ := hk1
  by_contra hlt
  have hle1 : u.coeff.support.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hu0 : u = 0 := by
      apply AddMonoidAlgebra.ext
      ext j
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hnot : j ∉ u.coeff.support := by
        rw [Finset.card_eq_zero.mp h0]
        simp
      exact Finsupp.notMem_support_iff.mp hnot
    rw [hu0, zero_mul] at hp
    rw [hp, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hk1
    omega
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
    have hu_eq : u = (AddMonoidAlgebra.single r (u.coeff r) : LaurentPolynomial ℕ) := by
      apply AddMonoidAlgebra.ext
      ext j
      rw [coeff_single_eq]
      by_cases hrj : r = j
      · subst hrj; simp
      · simp only [hrj, ite_false]
        have hnot : j ∉ u.coeff.support := by
          rw [hr]; simp [Ne.symm hrj]
        exact Finsupp.notMem_support_iff.mp hnot
    have hev : eval1 u = u.coeff r := by
      rw [← eval1_single r (u.coeff r), ← hu_eq]
    have hr_pos : 0 < u.coeff r := by
      have hrmem : r ∈ u.coeff.support := by rw [hr]; simp
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrmem)
    have hr_ne_one : u.coeff r ≠ 1 := by
      intro hEq
      exact hu ((isUnit_iff_eval1_eq_one u).mpr (by omega))
    have hr_ge_two : 2 ≤ u.coeff r := by omega
    have hcoeff : p.coeff k1 = u.coeff r * v.coeff (k1 - r) := by
      rw [hp, coeff_mul_eq, hr, Finset.sum_singleton]
      by_cases hmem : k1 - r ∈ v.coeff.support
      · rw [Finset.sum_eq_single (k1 - r)]
        · simp [add_sub_cancel]
        · intro j _ hne
          have hne' : r + j ≠ k1 := by omega
          simp [hne']
        · intro hnot; exact False.elim (hnot hmem)
      · have hv0 : v.coeff (k1 - r) = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [hv0, mul_zero]
        apply Finset.sum_eq_zero
        intro j hj
        have hne' : r + j ≠ k1 := by
          intro heq
          have hj_eq : j = k1 - r := by omega
          exact hmem (hj_eq ▸ hj)
        simp [hne']
    rw [hk1] at hcoeff
    have hdvd : u.coeff r ∣ 1 := ⟨v.coeff (k1 - r), hcoeff⟩
    have hle_one : u.coeff r ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    omega

private lemma irreducible_of_left_gap_or_mid (p : LaurentPolynomial ℕ)
    (a m : ℤ) (ham : a < m)
    (ha : a ∈ p.coeff.support) (hm : m ∈ p.coeff.support)
    (hno_mid : ∀ k ∈ p.coeff.support, k = a ∨ m ≤ k)
    (hk1 : ∃ k1, p.coeff k1 = 1)
    (hbound : (∀ k ∈ p.coeff.support, k < 2 * m - a) ∨
      ((∀ k ∈ p.coeff.support, k ≤ 2 * m - a) ∧ p.coeff m = 1)) :
    Irreducible p := by
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_eval1_eq_one]
    have ha_pos : 0 < p.coeff a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
    have hm_pos : 0 < p.coeff m := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
    have hsub : ({a, m} : Finset ℤ) ⊆ p.coeff.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum : ∑ i ∈ ({a, m} : Finset ℤ), p.coeff i ≤ eval1 p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (ne_of_lt ham)] at hsum
    omega
  · intro u v huv
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hu, hv⟩
    have hu2 : 2 ≤ u.coeff.support.card :=
      two_le_support_card_of_mul_coeff_one p u v huv hu hk1
    have hv2 : 2 ≤ v.coeff.support.card :=
      two_le_support_card_of_mul_coeff_one p v u (by rw [mul_comm]; exact huv) hv hk1
    have hu_ne : u.coeff.support.Nonempty := Finset.card_pos.mp (by omega)
    have hv_ne : v.coeff.support.Nonempty := Finset.card_pos.mp (by omega)
    let a0 := u.coeff.support.min' hu_ne
    let a1 := u.coeff.support.max' hu_ne
    let b0 := v.coeff.support.min' hv_ne
    let b1 := v.coeff.support.max' hv_ne
    have ha0_mem : a0 ∈ u.coeff.support := Finset.min'_mem _ _
    have ha1_mem : a1 ∈ u.coeff.support := Finset.max'_mem _ _
    have hb0_mem : b0 ∈ v.coeff.support := Finset.min'_mem _ _
    have hb1_mem : b1 ∈ v.coeff.support := Finset.max'_mem _ _
    have ha01 : a0 < a1 := by
      have hle : a0 ≤ a1 := Finset.min'_le _ _ ha1_mem
      have hne : a0 ≠ a1 := by
        intro heq
        have hsub : u.coeff.support ⊆ {a0} := by
          intro x hx
          have h1 : a0 ≤ x := Finset.min'_le _ _ hx
          have h2 : x ≤ a1 := Finset.le_max' _ _ hx
          simp [show x = a0 by omega]
        have hcard := Finset.card_le_card hsub
        simp at hcard
        omega
      omega
    have hb01 : b0 < b1 := by
      have hle : b0 ≤ b1 := Finset.min'_le _ _ hb1_mem
      have hne : b0 ≠ b1 := by
        intro heq
        have hsub : v.coeff.support ⊆ {b0} := by
          intro x hx
          have h1 : b0 ≤ x := Finset.min'_le _ _ hx
          have h2 : x ≤ b1 := Finset.le_max' _ _ hx
          simp [show x = b0 by omega]
        have hcard := Finset.card_le_card hsub
        simp at hcard
        omega
      omega
    have h00_mem : a0 + b0 ∈ p.coeff.support := by
      rw [huv]; exact add_mem_support_mul u v a0 b0 ha0_mem hb0_mem
    have h01_mem : a0 + b1 ∈ p.coeff.support := by
      rw [huv]; exact add_mem_support_mul u v a0 b1 ha0_mem hb1_mem
    have h10_mem : a1 + b0 ∈ p.coeff.support := by
      rw [huv]; exact add_mem_support_mul u v a1 b0 ha1_mem hb0_mem
    have h11_mem : a1 + b1 ∈ p.coeff.support := by
      rw [huv]; exact add_mem_support_mul u v a1 b1 ha1_mem hb1_mem
    have ha_le : a ≤ a0 + b0 := by
      rcases hno_mid (a0 + b0) h00_mem with heq | hge <;> omega
    have h00_le_a : a0 + b0 ≤ a := by
      have ha_mul : a ∈ (u * v).coeff.support := huv ▸ ha
      obtain ⟨i, hi, j, hj, hij⟩ := exists_add_of_mem_support_mul u v a ha_mul
      have hi' : a0 ≤ i := Finset.min'_le _ _ hi
      have hj' : b0 ≤ j := Finset.min'_le _ _ hj
      omega
    have h00_eq : a0 + b0 = a := by omega
    have h01_ge : m ≤ a0 + b1 := by
      rcases hno_mid (a0 + b1) h01_mem with heq | hge <;> omega
    have h10_ge : m ≤ a1 + b0 := by
      rcases hno_mid (a1 + b0) h10_mem with heq | hge <;> omega
    rcases hbound with hstrict | ⟨hnonstrict, hcm1⟩
    · have h11_lt := hstrict (a1 + b1) h11_mem
      omega
    · have h11_le := hnonstrict (a1 + b1) h11_mem
      have h01_eq : a0 + b1 = m := by omega
      have h10_eq : a1 + b0 = m := by omega
      have h2le : 2 ≤ (u * v).coeff m :=
        two_le_coeff_mul_of_two_pairs u v a0 a1 b1 b0 m
          ha0_mem ha1_mem hb1_mem hb0_mem (ne_of_lt ha01) h01_eq h10_eq
      rw [← huv, hcm1] at h2le
      omega

private noncomputable def rev (p : LaurentPolynomial ℕ) : LaurentPolynomial ℕ :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (fun k : ℤ => -k) p.coeff
      (fun _ _ _ _ h => neg_inj.mp h))

private lemma coeff_rev (p : LaurentPolynomial ℕ) (k : ℤ) :
    (rev p).coeff k = p.coeff (-k) := rfl

private lemma rev_involutive (p : LaurentPolynomial ℕ) : rev (rev p) = p := by
  apply AddMonoidAlgebra.ext
  ext k
  rw [coeff_rev, coeff_rev, neg_neg]

private lemma rev_mul (p q : LaurentPolynomial ℕ) : rev (p * q) = rev p * rev q := by
  apply AddMonoidAlgebra.ext
  ext k
  rw [coeff_rev, coeff_mul_eq, coeff_mul_eq]
  have hsupp : ∀ (a : LaurentPolynomial ℕ),
      (rev a).coeff.support = a.coeff.support.image (fun x : ℤ => -x) := by
    intro a
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨-x, hx, neg_neg x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [coeff_rev] using hy
  rw [hsupp p, hsupp q, Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)]
  apply Finset.sum_congr rfl
  intro j _
  have hiff : (-i) + (-j) = k ↔ i + j = -k := by omega
  simp [coeff_rev, hiff]

private lemma rev_one : rev (1 : LaurentPolynomial ℕ) = 1 := by
  apply AddMonoidAlgebra.ext
  ext k
  change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℕ) : LaurentPolynomial ℕ).coeff (-k) =
    (AddMonoidAlgebra.single (0 : ℤ) (1 : ℕ) : LaurentPolynomial ℕ).coeff k
  rw [coeff_single_eq, coeff_single_eq]
  have hiff : (0 : ℤ) = -k ↔ (0 : ℤ) = k := by omega
  simp [hiff]

private lemma isUnit_rev_iff (p : LaurentPolynomial ℕ) : IsUnit (rev p) ↔ IsUnit p := by
  constructor
  · rintro ⟨⟨a, b, hab, hba⟩, hpa⟩
    refine ⟨⟨rev a, rev b, ?_, ?_⟩, ?_⟩
    · rw [← rev_mul, hab, rev_one]
    · rw [← rev_mul, hba, rev_one]
    · change rev a = p
      have hpa' : a = rev p := hpa
      rw [hpa', rev_involutive]
  · rintro ⟨⟨a, b, hab, hba⟩, rfl⟩
    refine ⟨⟨rev a, rev b, ?_, ?_⟩, rfl⟩
    · rw [← rev_mul, hab, rev_one]
    · rw [← rev_mul, hba, rev_one]

private lemma irreducible_rev_iff (p : LaurentPolynomial ℕ) :
    Irreducible (rev p) ↔ Irreducible p := by
  constructor
  · intro hirr
    refine ⟨by rw [← isUnit_rev_iff]; exact hirr.not_isUnit, fun u v huv => ?_⟩
    have hmul : rev p = rev u * rev v := by rw [← rev_mul, huv]
    rcases hirr.isUnit_or_isUnit hmul with hu | hv
    · exact Or.inl ((isUnit_rev_iff u).mp hu)
    · exact Or.inr ((isUnit_rev_iff v).mp hv)
  · intro hirr
    refine ⟨by rw [isUnit_rev_iff]; exact hirr.not_isUnit, fun u v huv => ?_⟩
    have hmul : p = rev u * rev v := by
      have h := congrArg rev huv
      rw [rev_involutive, rev_mul] at h
      exact h
    rcases hirr.isUnit_or_isUnit hmul with hu | hv
    · exact Or.inl ((isUnit_rev_iff u).mp hu)
    · exact Or.inr ((isUnit_rev_iff v).mp hv)

private lemma irreducible_of_right_gap_or_mid (p : LaurentPolynomial ℕ)
    (m b : ℤ) (hmb : m < b)
    (hm : m ∈ p.coeff.support) (hb : b ∈ p.coeff.support)
    (hno_mid : ∀ k ∈ p.coeff.support, k = b ∨ k ≤ m)
    (hk1 : ∃ k1, p.coeff k1 = 1)
    (hbound : (∀ k ∈ p.coeff.support, 2 * m - b < k) ∨
      ((∀ k ∈ p.coeff.support, 2 * m - b ≤ k) ∧ p.coeff m = 1)) :
    Irreducible p := by
  obtain ⟨k1, hk1⟩ := hk1
  rw [← irreducible_rev_iff]
  apply irreducible_of_left_gap_or_mid (rev p) (-b) (-m) (by omega)
  · rw [Finsupp.mem_support_iff, coeff_rev, neg_neg]; exact Finsupp.mem_support_iff.mp hb
  · rw [Finsupp.mem_support_iff, coeff_rev, neg_neg]; exact Finsupp.mem_support_iff.mp hm
  · intro k hk
    have hk' : -k ∈ p.coeff.support := by
      rw [Finsupp.mem_support_iff] at hk ⊢; exact hk
    rcases hno_mid (-k) hk' with heq | hle
    · left; omega
    · right; omega
  · exact ⟨-k1, by rw [coeff_rev, neg_neg]; exact hk1⟩
  · rcases hbound with hstrict | ⟨hnonstrict, hcm1⟩
    · left
      intro k hk
      have hk' : -k ∈ p.coeff.support := by
        rw [Finsupp.mem_support_iff] at hk ⊢; exact hk
      have := hstrict (-k) hk'
      omega
    · right
      refine ⟨fun k hk => ?_, ?_⟩
      · have hk' : -k ∈ p.coeff.support := by
          rw [Finsupp.mem_support_iff] at hk ⊢; exact hk
        have := hnonstrict (-k) hk'
        omega
      · rw [coeff_rev, neg_neg]; exact hcm1

private noncomputable def filterPart (f : LaurentPolynomial ℕ) (P : ℤ → Prop) : LaurentPolynomial ℕ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.filter P f.coeff)

private lemma coeff_filterPart (f : LaurentPolynomial ℕ) (P : ℤ → Prop) (k : ℤ) :
    (filterPart f P).coeff k = if P k then f.coeff k else 0 :=
  Finsupp.filter_apply P f.coeff k

private lemma mem_support_filterPart (f : LaurentPolynomial ℕ) (P : ℤ → Prop) (k : ℤ) :
    k ∈ (filterPart f P).coeff.support ↔ k ∈ f.coeff.support ∧ P k := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, coeff_filterPart]
  by_cases hP : P k <;> simp [hP]

-- Helper: any p = q + single b c with q != 0, supp(q) in [a, (a+b)/2), c > 0, and some coeff = 1 is irreducible
private lemma irred_right_of_strict_left (q : LaurentPolynomial ℕ) (a b : ℤ) (c : ℕ)
    (hc : 0 < c) (hq_ne : q.coeff.support.Nonempty)
    (hq_sub : ∀ k ∈ q.coeff.support, a ≤ k ∧ 2 * k < a + b)
    (hk1 : ∃ k1, (q + AddMonoidAlgebra.single b c).coeff k1 = 1) :
    Irreducible (q + AddMonoidAlgebra.single b c) := by
  let lmax := q.coeff.support.max' hq_ne
  have hlmax_mem : lmax ∈ q.coeff.support := Finset.max'_mem _ _
  have hlmax_prop := hq_sub lmax hlmax_mem
  apply irreducible_of_right_gap_or_mid (q + AddMonoidAlgebra.single b c) lmax b (by omega)
  · rw [Finsupp.mem_support_iff, coeff_add_eq]
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hlmax_mem)
    omega
  · rw [Finsupp.mem_support_iff, coeff_add_eq, coeff_single_eq, if_pos rfl]
    omega
  · intro k hk
    by_cases hkb : k = b
    · left; exact hkb
    · right
      have hk_in : k ∈ q.coeff.support := by
        rw [Finsupp.mem_support_iff] at hk ⊢
        rw [coeff_add_eq, coeff_single_eq, if_neg (Ne.symm hkb), add_zero] at hk
        exact hk
      exact Finset.le_max' _ _ hk_in
  · exact hk1
  · left
    intro k hk
    by_cases hkb : k = b
    · omega
    · have hk_in : k ∈ q.coeff.support := by
        rw [Finsupp.mem_support_iff] at hk ⊢
        rw [coeff_add_eq, coeff_single_eq, if_neg (Ne.symm hkb), add_zero] at hk
        exact hk
      have := (hq_sub k hk_in).1
      omega

-- Helper: any p = single a c + q with q != 0, supp(q) in ((a+b)/2, b], c > 0, and some coeff = 1 is irreducible
private lemma irred_left_of_strict_right (q : LaurentPolynomial ℕ) (a b : ℤ) (c : ℕ)
    (hc : 0 < c) (hq_ne : q.coeff.support.Nonempty)
    (hq_sub : ∀ k ∈ q.coeff.support, a + b < 2 * k ∧ k ≤ b)
    (hk1 : ∃ k1, (AddMonoidAlgebra.single a c + q).coeff k1 = 1) :
    Irreducible (AddMonoidAlgebra.single a c + q) := by
  let rmin := q.coeff.support.min' hq_ne
  have hrmin_mem : rmin ∈ q.coeff.support := Finset.min'_mem _ _
  have hrmin_prop := hq_sub rmin hrmin_mem
  apply irreducible_of_left_gap_or_mid (AddMonoidAlgebra.single a c + q) a rmin (by omega)
  · rw [Finsupp.mem_support_iff, coeff_add_eq, coeff_single_eq, if_pos rfl]
    omega
  · rw [Finsupp.mem_support_iff, coeff_add_eq]
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrmin_mem)
    omega
  · intro k hk
    by_cases hka : k = a
    · left; exact hka
    · right
      have hk_in : k ∈ q.coeff.support := by
        rw [Finsupp.mem_support_iff] at hk ⊢
        rw [coeff_add_eq, coeff_single_eq, if_neg (Ne.symm hka), zero_add] at hk
        exact hk
      exact Finset.min'_le _ _ hk_in
  · exact hk1
  · left
    intro k hk
    by_cases hka : k = a
    · omega
    · have hk_in : k ∈ q.coeff.support := by
        rw [Finsupp.mem_support_iff] at hk ⊢
        rw [coeff_add_eq, coeff_single_eq, if_neg (Ne.symm hka), zero_add] at hk
        exact hk
      have := (hq_sub k hk_in).2
      omega

private lemma support_empty_eq_zero (p : LaurentPolynomial ℕ) (h : ¬ p.coeff.support.Nonempty) :
    p = 0 := by
  apply AddMonoidAlgebra.ext
  ext k
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hnot : k ∉ p.coeff.support := by rw [h]; simp
  exact Finsupp.notMem_support_iff.mp hnot

private lemma split_main (f : LaurentPolynomial ℕ)
    (hsum : 3 < eval1 f) (hcard : 1 < f.coeff.support.card) :
    ∃ g h : LaurentPolynomial ℕ, Irreducible g ∧ Irreducible h ∧ f = g + h := by
  have hne : f.coeff.support.Nonempty := Finset.card_pos.mp (by omega)
  let a := f.coeff.support.min' hne
  let b := f.coeff.support.max' hne
  have ha_mem : a ∈ f.coeff.support := Finset.min'_mem _ _
  have hb_mem : b ∈ f.coeff.support := Finset.max'_mem _ _
  have hab : a < b := by
    have hle : a ≤ b := Finset.min'_le _ _ hb_mem
    have hneq : a ≠ b := by
      intro heq
      have hsub : f.coeff.support ⊆ {a} := by
        intro x hx
        have h1 : a ≤ x := Finset.min'_le _ _ hx
        have h2 : x ≤ b := Finset.le_max' _ _ hx
        simp [show x = a by omega]
      have hc := Finset.card_le_card hsub
      simp at hc
      omega
    omega
  have hmin : ∀ k ∈ f.coeff.support, a ≤ k := fun k hk => Finset.min'_le _ _ hk
  have hmax : ∀ k ∈ f.coeff.support, k ≤ b := fun k hk => Finset.le_max' _ _ hk
  have hca_pos : 0 < f.coeff a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha_mem)
  have hcb_pos : 0 < f.coeff b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb_mem)
  let fL := filterPart f (fun k => a < k ∧ 2 * k < a + b)
  let fR := filterPart f (fun k => k < b ∧ a + b < 2 * k)
  let fM := filterPart f (fun k => 2 * k = a + b)
  have hfL_sub : ∀ k ∈ fL.coeff.support, a < k ∧ 2 * k < a + b := fun k hk =>
    ((mem_support_filterPart f _ k).mp hk).2
  have hfR_sub : ∀ k ∈ fR.coeff.support, k < b ∧ a + b < 2 * k := fun k hk =>
    ((mem_support_filterPart f _ k).mp hk).2
  have hdecomp : f = AddMonoidAlgebra.single a (f.coeff a) + fL + fM + fR +
      AddMonoidAlgebra.single b (f.coeff b) := by
    apply AddMonoidAlgebra.ext
    ext k
    simp only [coeff_add_eq, coeff_single_eq, fL, fR, fM, coeff_filterPart]
    by_cases hk : k ∈ f.coeff.support
    · have h1 := hmin k hk
      have h2 := hmax k hk
      by_cases hka : a = k
      · subst hka
        have hlt : ¬ (a < a ∧ 2 * a < a + b) := by omega
        have heq : ¬ (2 * a = a + b) := by omega
        have hgt : ¬ (a < b ∧ a + b < 2 * a) := by omega
        have hba : b ≠ a := by omega
        simp [hlt, heq, hgt, hba]
      · by_cases hkb : b = k
        · subst hkb
          have hlt : ¬ (a < b ∧ 2 * b < a + b) := by omega
          have heq : ¬ (2 * b = a + b) := by omega
          have hgt : ¬ (b < b ∧ a + b < 2 * b) := by omega
          simp [hka, hlt, heq, hgt]
        · rcases lt_trichotomy (2 * k) (a + b) with hlt | heq | hgt
          · have h1' : a < k ∧ 2 * k < a + b := by omega
            have h2' : ¬ (2 * k = a + b) := by omega
            have h3' : ¬ (k < b ∧ a + b < 2 * k) := by omega
            simp [hka, hkb, h1', h2', h3']
          · have h1' : ¬ (a < k ∧ 2 * k < a + b) := by omega
            have h3' : ¬ (k < b ∧ a + b < 2 * k) := by omega
            simp [hka, hkb, h1', heq, h3']
          · have h1' : ¬ (a < k ∧ 2 * k < a + b) := by omega
            have h2' : ¬ (2 * k = a + b) := by omega
            have h3' : k < b ∧ a + b < 2 * k := by omega
            simp [hka, hkb, h1', h2', h3']
    · have hk0 : f.coeff k = 0 := Finsupp.notMem_support_iff.mp hk
      have hka : a ≠ k := fun h => hk (h ▸ ha_mem)
      have hkb : b ≠ k := fun h => hk (h ▸ hb_mem)
      simp [hk0, hka, hkb]
  by_cases hM : fM.coeff.support.Nonempty
  · -- Case B: midpoint m in support
    obtain ⟨m, hm_mem_fM⟩ := hM
    have hm_and := (mem_support_filterPart f _ m).mp hm_mem_fM
    have hm_mem : m ∈ f.coeff.support := hm_and.1
    have h2m : 2 * m = a + b := hm_and.2
    have hcm_pos : 0 < f.coeff m := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_mem)
    have hfM_eq : fM = AddMonoidAlgebra.single m (f.coeff m) := by
      apply AddMonoidAlgebra.ext
      ext k
      simp only [fM, coeff_filterPart, coeff_single_eq]
      by_cases hmk : m = k
      · subst hmk; simp [h2m]
      · have hne' : ¬ (2 * k = a + b) := by omega
        simp [hmk, hne']
    -- Helper for fL + single m cm' + single b cb' (no a)
    have hRightM : ∀ (cm' cb' : ℕ), 0 < cm' → 0 < cb' → (cm' = 1 ∨ cb' = 1) →
        Irreducible (fL + AddMonoidAlgebra.single m cm' + AddMonoidAlgebra.single b cb') := by
      intro cm' cb' hcm' hcb' h1
      apply irreducible_of_right_gap_or_mid _ m b (by omega)
      · rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega
      · rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega
      · intro k hk
        rw [Finsupp.mem_support_iff] at hk
        simp only [coeff_add_eq, coeff_single_eq] at hk
        by_cases hkb : b = k
        · left; omega
        · right
          by_cases hkm : m = k
          · omega
          · simp only [hkb, hkm, ite_false, add_zero] at hk
            have := (hfL_sub k (Finsupp.mem_support_iff.mpr hk)).2
            omega
      · rcases h1 with rfl | rfl
        · refine ⟨m, ?_⟩
          have hmb : b ≠ m := by omega
          have hLm : ¬ (a < m ∧ 2 * m < a + b) := by omega
          simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hmb, hLm, ite_true, ite_false, add_zero, zero_add]
        · refine ⟨b, ?_⟩
          have hmb : m ≠ b := by omega
          have hLb : ¬ (a < b ∧ 2 * b < a + b) := by omega
          simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hmb, hLb, ite_true, ite_false, add_zero, zero_add]
      · left
        intro k hk
        rw [Finsupp.mem_support_iff] at hk
        simp only [coeff_add_eq, coeff_single_eq] at hk
        by_cases hkb : b = k
        · omega
        · by_cases hkm : m = k
          · omega
          · simp only [hkb, hkm, ite_false, add_zero] at hk
            have := (hfL_sub k (Finsupp.mem_support_iff.mpr hk)).1
            omega
    -- Helper for single a ca' + single m cm' + fR (no b)
    have hLeftM : ∀ (ca' cm' : ℕ), 0 < ca' → 0 < cm' → (ca' = 1 ∨ cm' = 1) →
        Irreducible (AddMonoidAlgebra.single a ca' + AddMonoidAlgebra.single m cm' + fR) := by
      intro ca' cm' hca' hcm' h1
      apply irreducible_of_left_gap_or_mid _ a m (by omega)
      · rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega
      · rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega
      · intro k hk
        rw [Finsupp.mem_support_iff] at hk
        simp only [coeff_add_eq, coeff_single_eq] at hk
        by_cases hka : a = k
        · left; omega
        · right
          by_cases hkm : m = k
          · omega
          · simp only [hka, hkm, ite_false, zero_add] at hk
            have := (hfR_sub k (Finsupp.mem_support_iff.mpr hk)).2
            omega
      · rcases h1 with rfl | rfl
        · refine ⟨a, ?_⟩
          have hma : m ≠ a := by omega
          have hRa : ¬ (a < b ∧ a + b < 2 * a) := by omega
          simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hma, hRa, ite_true, ite_false, add_zero, zero_add]
        · refine ⟨m, ?_⟩
          have ham' : a ≠ m := by omega
          have hRm : ¬ (m < b ∧ a + b < 2 * m) := by omega
          simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, ham', hRm, ite_true, ite_false, add_zero, zero_add]
      · left
        intro k hk
        rw [Finsupp.mem_support_iff] at hk
        simp only [coeff_add_eq, coeff_single_eq] at hk
        by_cases hka : a = k
        · omega
        · by_cases hkm : m = k
          · omega
          · simp only [hka, hkm, ite_false, zero_add] at hk
            have := (hfR_sub k (Finsupp.mem_support_iff.mpr hk)).1
            omega
    by_cases hcm1 : f.coeff m = 1
    · -- B1: c_m = 1
      by_cases hca2 : 2 ≤ f.coeff a
      · by_cases hcb2 : 2 ≤ f.coeff b
        · refine ⟨fL + AddMonoidAlgebra.single m 1 + AddMonoidAlgebra.single b (f.coeff b - 1),
            AddMonoidAlgebra.single a (f.coeff a) + (fR + AddMonoidAlgebra.single b 1),
            hRightM 1 (f.coeff b - 1) (by omega) (by omega) (Or.inl rfl), ?_, ?_⟩
          · apply irred_left_of_strict_right (fR + AddMonoidAlgebra.single b 1) a b (f.coeff a) hca_pos
            · exact ⟨b, by rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega⟩
            · intro k hk
              by_cases hkb : k = b
              · omega
              · rw [Finsupp.mem_support_iff, coeff_add_eq, coeff_single_eq, if_neg (Ne.symm hkb), add_zero] at hk
                have := hfR_sub k (Finsupp.mem_support_iff.mpr hk)
                omega
            · refine ⟨b, ?_⟩
              have hab' : a ≠ b := by omega
              have hRb : ¬ (b < b ∧ a + b < 2 * b) := by omega
              simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hab', hRb, ite_true, ite_false, add_zero, zero_add]
          · conv_lhs => rw [hdecomp]
            rw [hfM_eq, hcm1]
            apply AddMonoidAlgebra.ext; ext k
            simp only [coeff_add_eq, coeff_single_eq]
            by_cases hkb : b = k
            · subst hkb; simp only [ite_true, ite_false, add_zero, zero_add]; omega
            · simp only [hkb, ite_true, ite_false, add_zero, zero_add]; try ring
        · have hcb1 : f.coeff b = 1 := by omega
          by_cases hL : fL.coeff.support.Nonempty
          · refine ⟨AddMonoidAlgebra.single a (f.coeff a) + AddMonoidAlgebra.single m 1 + fR,
              fL + AddMonoidAlgebra.single b 1,
              hLeftM (f.coeff a) 1 hca_pos (by omega) (Or.inr rfl), ?_, ?_⟩
            · apply irred_right_of_strict_left fL a b 1 (by omega) hL
              · intro k hk; have := hfL_sub k hk; omega
              · refine ⟨b, ?_⟩
                have hLb : ¬ (a < b ∧ 2 * b < a + b) := by omega
                simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hLb, ite_true, ite_false, add_zero, zero_add]
            · conv_lhs => rw [hdecomp]
              rw [hfM_eq, hcm1, hcb1]
              apply AddMonoidAlgebra.ext; ext k
              simp only [coeff_add_eq]; ring
          · have hfL0 := support_empty_eq_zero fL hL
            refine ⟨AddMonoidAlgebra.single a (f.coeff a - 1) + AddMonoidAlgebra.single m 1 + fR,
              AddMonoidAlgebra.single a 1 + AddMonoidAlgebra.single b 1,
              hLeftM (f.coeff a - 1) 1 (by omega) (by omega) (Or.inr rfl),
              irreducible_of_eval1_eq_two _ (by simp only [eval1_add, eval1_single]), ?_⟩
            conv_lhs => rw [hdecomp]
            rw [hfL0, hfM_eq, hcm1, hcb1]
            apply AddMonoidAlgebra.ext; ext k
            simp only [coeff_add_eq, coeff_single_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            by_cases hka : a = k
            · subst hka; simp only [ite_true, ite_false, add_zero, zero_add]; omega
            · simp only [hka, ite_true, ite_false, add_zero, zero_add]; try ring
      · have hca1 : f.coeff a = 1 := by omega
        by_cases hR : fR.coeff.support.Nonempty
        · refine ⟨fL + AddMonoidAlgebra.single m 1 + AddMonoidAlgebra.single b (f.coeff b),
            AddMonoidAlgebra.single a 1 + fR,
            hRightM 1 (f.coeff b) (by omega) hcb_pos (Or.inl rfl), ?_, ?_⟩
          · apply irred_left_of_strict_right fR a b 1 (by omega) hR
            · intro k hk; have := hfR_sub k hk; omega
            · refine ⟨a, ?_⟩
              have hRa : ¬ (a < b ∧ a + b < 2 * a) := by omega
              simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hRa, ite_true, ite_false, add_zero, zero_add]
          · conv_lhs => rw [hdecomp]
            rw [hfM_eq, hcm1, hca1]
            apply AddMonoidAlgebra.ext; ext k
            simp only [coeff_add_eq]; ring
        · have hfR0 := support_empty_eq_zero fR hR
          by_cases hcb2 : 2 ≤ f.coeff b
          · refine ⟨fL + AddMonoidAlgebra.single m 1 + AddMonoidAlgebra.single b (f.coeff b - 1),
              AddMonoidAlgebra.single a 1 + AddMonoidAlgebra.single b 1,
              hRightM 1 (f.coeff b - 1) (by omega) (by omega) (Or.inl rfl),
              irreducible_of_eval1_eq_two _ (by simp only [eval1_add, eval1_single]), ?_⟩
            conv_lhs => rw [hdecomp]
            rw [hfR0, hfM_eq, hcm1, hca1]
            apply AddMonoidAlgebra.ext; ext k
            simp only [coeff_add_eq, coeff_single_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            by_cases hkb : b = k
            · subst hkb; simp only [ite_true, ite_false, add_zero, zero_add]; omega
            · simp only [hkb, ite_true, ite_false, add_zero, zero_add]; try ring
          · have hcb1 : f.coeff b = 1 := by omega
            have hL : fL.coeff.support.Nonempty := by
              by_contra hempty
              have hfL0 := support_empty_eq_zero fL hempty
              have hev := congrArg eval1 hdecomp
              rw [hfL0, hfR0, hfM_eq, hca1, hcm1, hcb1] at hev
              simp only [eval1_add, eval1_single, eval1_zero] at hev
              omega
            refine ⟨AddMonoidAlgebra.single a 1 + AddMonoidAlgebra.single m 1,
              fL + AddMonoidAlgebra.single b 1,
              irreducible_of_eval1_eq_two _ (by simp only [eval1_add, eval1_single]), ?_, ?_⟩
            · apply irred_right_of_strict_left fL a b 1 (by omega) hL
              · intro k hk; have := hfL_sub k hk; omega
              · refine ⟨b, ?_⟩
                have hLb : ¬ (a < b ∧ 2 * b < a + b) := by omega
                simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hLb, ite_true, ite_false, add_zero, zero_add]
            · conv_lhs => rw [hdecomp]
              rw [hfR0, hfM_eq, hca1, hcm1, hcb1]
              apply AddMonoidAlgebra.ext; ext k
              simp only [coeff_add_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; ring
    · -- B2: c_m >= 2
      have hcm2 : 2 ≤ f.coeff m := by omega
      by_cases hcb2 : 2 ≤ f.coeff b
      · refine ⟨fL + AddMonoidAlgebra.single m (f.coeff m - 1) + AddMonoidAlgebra.single b 1,
          AddMonoidAlgebra.single a (f.coeff a) + AddMonoidAlgebra.single m 1 + fR + AddMonoidAlgebra.single b (f.coeff b - 1),
          hRightM (f.coeff m - 1) 1 (by omega) (by omega) (Or.inr rfl), ?_, ?_⟩
        · apply irreducible_of_left_gap_or_mid _ a m (by omega)
          · rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega
          · rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega
          · intro k hk
            rw [Finsupp.mem_support_iff] at hk
            simp only [coeff_add_eq, coeff_single_eq] at hk
            by_cases hka : a = k
            · left; omega
            · right
              by_cases hkm : m = k
              · omega
              · by_cases hkb : b = k
                · omega
                · simp only [hka, hkm, hkb, ite_false, zero_add, add_zero] at hk
                  have := (hfR_sub k (Finsupp.mem_support_iff.mpr hk)).2
                  omega
          · refine ⟨m, ?_⟩
            have ham' : a ≠ m := by omega
            have hbm' : b ≠ m := by omega
            have hRm : ¬ (m < b ∧ a + b < 2 * m) := by omega
            simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, ham', hbm', hRm, ite_true, ite_false, add_zero, zero_add]
          · right
            refine ⟨fun k hk => ?_, ?_⟩
            · rw [Finsupp.mem_support_iff] at hk
              simp only [coeff_add_eq, coeff_single_eq] at hk
              by_cases hka : a = k
              · omega
              · by_cases hkm : m = k
                · omega
                · by_cases hkb : b = k
                  · omega
                  · simp only [hka, hkm, hkb, ite_false, zero_add, add_zero] at hk
                    have := (hfR_sub k (Finsupp.mem_support_iff.mpr hk)).1
                    omega
            · have ham' : a ≠ m := by omega
              have hbm' : b ≠ m := by omega
              have hRm : ¬ (m < b ∧ a + b < 2 * m) := by omega
              simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, ham', hbm', hRm, ite_true, ite_false, add_zero, zero_add]
        · conv_lhs => rw [hdecomp]
          rw [hfM_eq]
          apply AddMonoidAlgebra.ext; ext k
          simp only [coeff_add_eq, coeff_single_eq]
          by_cases hkm : m = k
          · subst hkm
            have hbm : b ≠ m := by omega
            simp only [hbm, ite_true, ite_false, add_zero, zero_add]; omega
          · by_cases hkb : b = k
            · subst hkb; simp only [hkm, ite_true, ite_false, add_zero, zero_add]; omega
            · simp only [hkm, hkb, ite_true, ite_false, add_zero, zero_add]; try ring
      · have hcb1 : f.coeff b = 1 := by omega
        by_cases hca2 : 2 ≤ f.coeff a
        · refine ⟨AddMonoidAlgebra.single a 1 + AddMonoidAlgebra.single m (f.coeff m - 1) + fR,
            AddMonoidAlgebra.single a (f.coeff a - 1) + fL + AddMonoidAlgebra.single m 1 + AddMonoidAlgebra.single b 1,
            hLeftM 1 (f.coeff m - 1) (by omega) (by omega) (Or.inl rfl), ?_, ?_⟩
          · apply irreducible_of_right_gap_or_mid _ m b (by omega)
            · rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega
            · rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega
            · intro k hk
              rw [Finsupp.mem_support_iff] at hk
              simp only [coeff_add_eq, coeff_single_eq] at hk
              by_cases hkb : b = k
              · left; omega
              · right
                by_cases hkm : m = k
                · omega
                · by_cases hka : a = k
                  · omega
                  · simp only [hka, hkm, hkb, ite_false, zero_add, add_zero] at hk
                    have := (hfL_sub k (Finsupp.mem_support_iff.mpr hk)).2
                    omega
            · refine ⟨m, ?_⟩
              have ham' : a ≠ m := by omega
              have hbm' : b ≠ m := by omega
              have hLm : ¬ (a < m ∧ 2 * m < a + b) := by omega
              simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, ham', hbm', hLm, ite_true, ite_false, add_zero, zero_add]
            · right
              refine ⟨fun k hk => ?_, ?_⟩
              · rw [Finsupp.mem_support_iff] at hk
                simp only [coeff_add_eq, coeff_single_eq] at hk
                by_cases hkb : b = k
                · omega
                · by_cases hkm : m = k
                  · omega
                  · by_cases hka : a = k
                    · omega
                    · simp only [hka, hkm, hkb, ite_false, zero_add, add_zero] at hk
                      have := (hfL_sub k (Finsupp.mem_support_iff.mpr hk)).1
                      omega
              · have ham' : a ≠ m := by omega
                have hbm' : b ≠ m := by omega
                have hLm : ¬ (a < m ∧ 2 * m < a + b) := by omega
                simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, ham', hbm', hLm, ite_true, ite_false, add_zero, zero_add]
          · conv_lhs => rw [hdecomp]
            rw [hfM_eq, hcb1]
            apply AddMonoidAlgebra.ext; ext k
            simp only [coeff_add_eq, coeff_single_eq]
            by_cases hka : a = k
            · subst hka
              have hma : m ≠ a := by omega
              simp only [hma, ite_true, ite_false, add_zero, zero_add]; omega
            · by_cases hkm : m = k
              · subst hkm; simp only [hka, ite_true, ite_false, add_zero, zero_add]; omega
              · simp only [hka, hkm, ite_true, ite_false, add_zero, zero_add]; try ring
        · have hca1 : f.coeff a = 1 := by omega
          refine ⟨fL + AddMonoidAlgebra.single m 1 + AddMonoidAlgebra.single b 1,
            AddMonoidAlgebra.single a 1 + AddMonoidAlgebra.single m (f.coeff m - 1) + fR,
            hRightM 1 1 (by omega) (by omega) (Or.inl rfl),
            hLeftM 1 (f.coeff m - 1) (by omega) (by omega) (Or.inl rfl), ?_⟩
          conv_lhs => rw [hdecomp]
          rw [hfM_eq, hca1, hcb1]
          apply AddMonoidAlgebra.ext; ext k
          simp only [coeff_add_eq, coeff_single_eq]
          by_cases hkm : m = k
          · subst hkm; simp only [ite_true, ite_false, add_zero, zero_add]; omega
          · simp only [hkm, ite_true, ite_false, add_zero, zero_add]; try ring
  · -- Case A: M empty
    have hfM0 := support_empty_eq_zero fM hM
    by_cases hca2 : 2 ≤ f.coeff a
    · by_cases hcb2 : 2 ≤ f.coeff b
      · -- A1: c_a >= 2, c_b >= 2
        refine ⟨(AddMonoidAlgebra.single a 1 + fL) + AddMonoidAlgebra.single b (f.coeff b - 1),
          AddMonoidAlgebra.single a (f.coeff a - 1) + (fR + AddMonoidAlgebra.single b 1), ?_, ?_, ?_⟩
        · apply irred_right_of_strict_left (AddMonoidAlgebra.single a 1 + fL) a b (f.coeff b - 1) (by omega)
          · exact ⟨a, by rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega⟩
          · intro k hk
            by_cases hka : k = a
            · omega
            · rw [Finsupp.mem_support_iff, coeff_add_eq, coeff_single_eq, if_neg (Ne.symm hka), zero_add] at hk
              have := hfL_sub k (Finsupp.mem_support_iff.mpr hk)
              omega
          · refine ⟨a, ?_⟩
            have hba : b ≠ a := by omega
            have hLa : ¬ (a < a ∧ 2 * a < a + b) := by omega
            simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hba, hLa, ite_true, ite_false, add_zero, zero_add]
        · apply irred_left_of_strict_right (fR + AddMonoidAlgebra.single b 1) a b (f.coeff a - 1) (by omega)
          · exact ⟨b, by rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega⟩
          · intro k hk
            by_cases hkb : k = b
            · omega
            · rw [Finsupp.mem_support_iff, coeff_add_eq, coeff_single_eq, if_neg (Ne.symm hkb), add_zero] at hk
              have := hfR_sub k (Finsupp.mem_support_iff.mpr hk)
              omega
          · refine ⟨b, ?_⟩
            have hab' : a ≠ b := by omega
            have hRb : ¬ (b < b ∧ a + b < 2 * b) := by omega
            simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hab', hRb, ite_true, ite_false, add_zero, zero_add]
        · conv_lhs => rw [hdecomp]
          rw [hfM0]
          apply AddMonoidAlgebra.ext; ext k
          simp only [coeff_add_eq, coeff_single_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          by_cases hka : a = k
          · subst hka
            have hba : b ≠ a := by omega
            simp only [hba, ite_true, ite_false, add_zero, zero_add]; omega
          · by_cases hkb : b = k
            · subst hkb; simp only [hka, ite_true, ite_false, add_zero, zero_add]; omega
            · simp only [hka, hkb, ite_true, ite_false, add_zero, zero_add]; try ring
      · -- A3: c_a >= 2, c_b = 1, M empty
        have hcb1 : f.coeff b = 1 := by omega
        by_cases hR : fR.coeff.support.Nonempty
        · refine ⟨AddMonoidAlgebra.single a 1 + fR,
            (AddMonoidAlgebra.single a (f.coeff a - 1) + fL) + AddMonoidAlgebra.single b 1, ?_, ?_, ?_⟩
          · apply irred_left_of_strict_right fR a b 1 (by omega) hR
            · intro k hk; have := hfR_sub k hk; omega
            · refine ⟨a, ?_⟩
              have hRa : ¬ (a < b ∧ a + b < 2 * a) := by omega
              simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hRa, ite_true, ite_false, add_zero, zero_add]
          · apply irred_right_of_strict_left (AddMonoidAlgebra.single a (f.coeff a - 1) + fL) a b 1 (by omega)
            · exact ⟨a, by rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega⟩
            · intro k hk
              by_cases hka : k = a
              · omega
              · rw [Finsupp.mem_support_iff, coeff_add_eq, coeff_single_eq, if_neg (Ne.symm hka), zero_add] at hk
                have := hfL_sub k (Finsupp.mem_support_iff.mpr hk)
                omega
            · refine ⟨b, ?_⟩
              have hab' : a ≠ b := by omega
              have hLb : ¬ (a < b ∧ 2 * b < a + b) := by omega
              simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hab', hLb, ite_true, ite_false, add_zero, zero_add]
          · conv_lhs => rw [hdecomp]
            rw [hfM0, hcb1]
            apply AddMonoidAlgebra.ext; ext k
            simp only [coeff_add_eq, coeff_single_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            by_cases hka : a = k
            · subst hka; simp only [ite_true, ite_false, add_zero, zero_add]; omega
            · simp only [hka, ite_true, ite_false, add_zero, zero_add]; try ring
        · have hfR0 := support_empty_eq_zero fR hR
          by_cases hL : fL.coeff.support.Nonempty
          · let k0 := fL.coeff.support.min' hL
            have hk0_mem : k0 ∈ fL.coeff.support := Finset.min'_mem _ _
            have hk0_pos : 0 < fL.coeff k0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk0_mem)
            let fL' : LaurentPolynomial ℕ :=
              filterPart fL (fun k => k ≠ k0) + AddMonoidAlgebra.single k0 (fL.coeff k0 - 1)
            have hfL_split : fL = fL' + AddMonoidAlgebra.single k0 1 := by
              apply AddMonoidAlgebra.ext; ext k
              simp only [fL', coeff_add_eq, coeff_filterPart, coeff_single_eq]
              by_cases hk : k = k0
              · subst hk; simp only [ne_eq, not_true_eq_false, ite_true, ite_false, add_zero, zero_add]; omega
              · simp only [ne_eq, hk, Ne.symm hk, not_false_eq_true, ite_true, ite_false, add_zero, zero_add]
            have hfL'_sub : ∀ k ∈ fL'.coeff.support, a < k ∧ 2 * k < a + b := by
              intro k hk
              rw [Finsupp.mem_support_iff] at hk
              simp only [fL', coeff_add_eq, coeff_filterPart, coeff_single_eq] at hk
              by_cases hkk0 : k0 = k
              · subst hkk0; exact hfL_sub k0 hk0_mem
              · simp only [hkk0, ite_false, add_zero] at hk
                by_cases hne' : k ≠ k0
                · rw [if_pos hne'] at hk
                  exact hfL_sub k (Finsupp.mem_support_iff.mpr hk)
                · omega
            refine ⟨AddMonoidAlgebra.single a 1 + AddMonoidAlgebra.single k0 1,
              (AddMonoidAlgebra.single a (f.coeff a - 1) + fL') + AddMonoidAlgebra.single b 1,
              irreducible_of_eval1_eq_two _ (by simp only [eval1_add, eval1_single]), ?_, ?_⟩
            · apply irred_right_of_strict_left (AddMonoidAlgebra.single a (f.coeff a - 1) + fL') a b 1 (by omega)
              · exact ⟨a, by rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega⟩
              · intro k hk
                by_cases hka : k = a
                · omega
                · rw [Finsupp.mem_support_iff, coeff_add_eq, coeff_single_eq, if_neg (Ne.symm hka), zero_add] at hk
                  have := hfL'_sub k (Finsupp.mem_support_iff.mpr hk)
                  omega
              · refine ⟨b, ?_⟩
                have hab' : a ≠ b := by omega
                have hb_not : b ∉ fL'.coeff.support := fun hb' => by
                  have := (hfL'_sub b hb').2; omega
                have hfb0 : fL'.coeff b = 0 := Finsupp.notMem_support_iff.mp hb_not
                simp only [coeff_add_eq, coeff_single_eq, hab', hfb0, ite_true, ite_false, add_zero, zero_add]
            · conv_lhs => rw [hdecomp]
              rw [hfM0, hfR0, hcb1, hfL_split]
              apply AddMonoidAlgebra.ext; ext k
              simp only [coeff_add_eq, coeff_single_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
              by_cases hka : a = k
              · subst hka; simp only [ite_true, ite_false, add_zero, zero_add]; omega
              · simp only [hka, ite_true, ite_false, add_zero, zero_add]; try ring
          · have hfL0 := support_empty_eq_zero fL hL
            have hca3 : 3 ≤ f.coeff a := by
              have hev := congrArg eval1 hdecomp
              rw [hfL0, hfM0, hfR0, hcb1] at hev
              simp only [eval1_add, eval1_single, eval1_zero] at hev
              omega
            refine ⟨AddMonoidAlgebra.single a 2,
              AddMonoidAlgebra.single a (f.coeff a - 2) + AddMonoidAlgebra.single b 1,
              irreducible_of_eval1_eq_two _ (by simp only [eval1_single]), ?_, ?_⟩
            · apply irred_right_of_strict_left (AddMonoidAlgebra.single a (f.coeff a - 2)) a b 1 (by omega)
              · exact ⟨a, by rw [Finsupp.mem_support_iff]; simp only [coeff_single_eq, ite_true]; omega⟩
              · intro k hk
                rw [Finsupp.mem_support_iff, coeff_single_eq] at hk
                by_cases hka : a = k
                · omega
                · simp only [hka, ite_true, ite_false, add_zero, zero_add] at hk; omega
              · refine ⟨b, ?_⟩
                have hab' : a ≠ b := by omega
                simp only [coeff_add_eq, coeff_single_eq, hab', ite_true, ite_false, add_zero, zero_add]
            · conv_lhs => rw [hdecomp]
              rw [hfL0, hfM0, hfR0, hcb1]
              apply AddMonoidAlgebra.ext; ext k
              simp only [coeff_add_eq, coeff_single_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
              by_cases hka : a = k
              · subst hka; simp only [ite_true, ite_false, add_zero, zero_add]; omega
              · simp only [hka, ite_true, ite_false, add_zero, zero_add]
    · -- A2: c_a = 1, M empty
      have hca1 : f.coeff a = 1 := by omega
      by_cases hL : fL.coeff.support.Nonempty
      · by_cases hcb2 : 2 ≤ f.coeff b
        · refine ⟨fL + AddMonoidAlgebra.single b 1,
            AddMonoidAlgebra.single a 1 + (fR + AddMonoidAlgebra.single b (f.coeff b - 1)), ?_, ?_, ?_⟩
          · apply irred_right_of_strict_left fL a b 1 (by omega) hL
            · intro k hk; have := hfL_sub k hk; omega
            · refine ⟨b, ?_⟩
              have hLb : ¬ (a < b ∧ 2 * b < a + b) := by omega
              simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hLb, ite_true, ite_false, add_zero, zero_add]
          · apply irred_left_of_strict_right (fR + AddMonoidAlgebra.single b (f.coeff b - 1)) a b 1 (by omega)
            · exact ⟨b, by rw [Finsupp.mem_support_iff]; simp only [coeff_add_eq, coeff_single_eq, ite_true]; omega⟩
            · intro k hk
              by_cases hkb : k = b
              · omega
              · rw [Finsupp.mem_support_iff, coeff_add_eq, coeff_single_eq, if_neg (Ne.symm hkb), add_zero] at hk
                have := hfR_sub k (Finsupp.mem_support_iff.mpr hk)
                omega
            · refine ⟨a, ?_⟩
              have hba : b ≠ a := by omega
              have hRa : ¬ (a < b ∧ a + b < 2 * a) := by omega
              simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hba, hRa, ite_true, ite_false, add_zero, zero_add]
          · conv_lhs => rw [hdecomp]
            rw [hfM0, hca1]
            apply AddMonoidAlgebra.ext; ext k
            simp only [coeff_add_eq, coeff_single_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            by_cases hkb : b = k
            · subst hkb; simp only [ite_true, ite_false, add_zero, zero_add]; omega
            · simp only [hkb, ite_true, ite_false, add_zero, zero_add]; try ring
        · have hcb1 : f.coeff b = 1 := by omega
          by_cases hR : fR.coeff.support.Nonempty
          · refine ⟨fL + AddMonoidAlgebra.single b 1,
              AddMonoidAlgebra.single a 1 + fR, ?_, ?_, ?_⟩
            · apply irred_right_of_strict_left fL a b 1 (by omega) hL
              · intro k hk; have := hfL_sub k hk; omega
              · refine ⟨b, ?_⟩
                have hLb : ¬ (a < b ∧ 2 * b < a + b) := by omega
                simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hLb, ite_true, ite_false, add_zero, zero_add]
            · apply irred_left_of_strict_right fR a b 1 (by omega) hR
              · intro k hk; have := hfR_sub k hk; omega
              · refine ⟨a, ?_⟩
                have hRa : ¬ (a < b ∧ a + b < 2 * a) := by omega
                simp only [coeff_add_eq, fL, fR, fM, coeff_filterPart, coeff_single_eq, hRa, ite_true, ite_false, add_zero, zero_add]
            · conv_lhs => rw [hdecomp]
              rw [hfM0, hca1, hcb1]
              apply AddMonoidAlgebra.ext; ext k
              simp only [coeff_add_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; ring
          · have hfR0 := support_empty_eq_zero fR hR
            let k0 := fL.coeff.support.min' hL
            have hk0_mem : k0 ∈ fL.coeff.support := Finset.min'_mem _ _
            have hk0_pos : 0 < fL.coeff k0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk0_mem)
            let fL' : LaurentPolynomial ℕ :=
              filterPart fL (fun k => k ≠ k0) + AddMonoidAlgebra.single k0 (fL.coeff k0 - 1)
            have hfL_split : fL = fL' + AddMonoidAlgebra.single k0 1 := by
              apply AddMonoidAlgebra.ext; ext k
              simp only [fL', coeff_add_eq, coeff_filterPart, coeff_single_eq]
              by_cases hk : k = k0
              · subst hk; simp only [ne_eq, not_true_eq_false, ite_true, ite_false, add_zero, zero_add]; omega
              · simp only [ne_eq, hk, Ne.symm hk, not_false_eq_true, ite_true, ite_false, add_zero, zero_add]
            have hfL'_ne : fL'.coeff.support.Nonempty := by
              by_contra hempty
              have hfL'0 := support_empty_eq_zero fL' hempty
              have hev := congrArg eval1 hdecomp
              rw [hfL_split, hfL'0, hfM0, hfR0, hca1, hcb1] at hev
              simp only [eval1_add, eval1_single, eval1_zero] at hev
              omega
            have hfL'_sub : ∀ k ∈ fL'.coeff.support, a < k ∧ 2 * k < a + b := by
              intro k hk
              rw [Finsupp.mem_support_iff] at hk
              simp only [fL', coeff_add_eq, coeff_filterPart, coeff_single_eq] at hk
              by_cases hkk0 : k0 = k
              · subst hkk0; exact hfL_sub k0 hk0_mem
              · simp only [hkk0, ite_false, add_zero] at hk
                by_cases hne' : k ≠ k0
                · rw [if_pos hne'] at hk
                  exact hfL_sub k (Finsupp.mem_support_iff.mpr hk)
                · omega
            refine ⟨AddMonoidAlgebra.single a 1 + AddMonoidAlgebra.single k0 1,
              fL' + AddMonoidAlgebra.single b 1,
              irreducible_of_eval1_eq_two _ (by simp only [eval1_add, eval1_single]), ?_, ?_⟩
            · apply irred_right_of_strict_left fL' a b 1 (by omega) hfL'_ne
              · intro k hk; have := hfL'_sub k hk; omega
              · refine ⟨b, ?_⟩
                have hb_not : b ∉ fL'.coeff.support := fun hb' => by
                  have := (hfL'_sub b hb').2; omega
                have hfb0 : fL'.coeff b = 0 := Finsupp.notMem_support_iff.mp hb_not
                simp only [coeff_add_eq, coeff_single_eq, hfb0, ite_true, ite_false, add_zero, zero_add]
            · conv_lhs => rw [hdecomp]
              rw [hfM0, hfR0, hca1, hcb1, hfL_split]
              apply AddMonoidAlgebra.ext; ext k
              simp only [coeff_add_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; ring
      · have hfL0 := support_empty_eq_zero fL hL
        by_cases hR : fR.coeff.support.Nonempty
        · let k0 := fR.coeff.support.min' hR
          have hk0_mem : k0 ∈ fR.coeff.support := Finset.min'_mem _ _
          have hk0_pos : 0 < fR.coeff k0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk0_mem)
          let fR' : LaurentPolynomial ℕ :=
            filterPart fR (fun k => k ≠ k0) + AddMonoidAlgebra.single k0 (fR.coeff k0 - 1)
          have hfR_split : fR = fR' + AddMonoidAlgebra.single k0 1 := by
            apply AddMonoidAlgebra.ext; ext k
            simp only [fR', coeff_add_eq, coeff_filterPart, coeff_single_eq]
            by_cases hk : k = k0
            · subst hk; simp only [ne_eq, not_true_eq_false, ite_true, ite_false, add_zero, zero_add]; omega
            · simp only [ne_eq, hk, Ne.symm hk, not_false_eq_true, ite_true, ite_false, add_zero, zero_add]
          have hfR'_sub : ∀ k ∈ fR'.coeff.support, k < b ∧ a + b < 2 * k := by
            intro k hk
            rw [Finsupp.mem_support_iff] at hk
            simp only [fR', coeff_add_eq, coeff_filterPart, coeff_single_eq] at hk
            by_cases hkk0 : k0 = k
            · subst hkk0; exact hfR_sub k0 hk0_mem
            · simp only [hkk0, ite_false, add_zero] at hk
              by_cases hne' : k ≠ k0
              · rw [if_pos hne'] at hk
                exact hfR_sub k (Finsupp.mem_support_iff.mpr hk)
              · omega
          let tail : LaurentPolynomial ℕ := fR' + AddMonoidAlgebra.single b (f.coeff b - 1)
          have htail_ne : tail.coeff.support.Nonempty := by
            by_contra hempty
            have htail0 := support_empty_eq_zero tail hempty
            have hev := congrArg eval1 hdecomp
            have hsum_eq : AddMonoidAlgebra.single a (1 : ℕ) + 0 + 0 +
                (fR' + AddMonoidAlgebra.single k0 1) + AddMonoidAlgebra.single b (f.coeff b) =
                AddMonoidAlgebra.single a 1 + tail + AddMonoidAlgebra.single k0 1 + AddMonoidAlgebra.single b 1 := by
              apply AddMonoidAlgebra.ext; ext k
              simp only [tail, coeff_add_eq, coeff_single_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
              by_cases hkb : b = k
              · subst hkb; simp only [ite_true, ite_false, add_zero, zero_add]; omega
              · simp only [hkb, ite_true, ite_false, add_zero, zero_add]; try ring
            rw [hfL0, hfM0, hca1, hfR_split, hsum_eq, htail0] at hev
            simp only [eval1_add, eval1_single, eval1_zero] at hev
            omega
          refine ⟨AddMonoidAlgebra.single k0 1 + AddMonoidAlgebra.single b 1,
            AddMonoidAlgebra.single a 1 + tail,
            irreducible_of_eval1_eq_two _ (by simp only [eval1_add, eval1_single]), ?_, ?_⟩
          · have htail_prop : ∀ k ∈ tail.coeff.support, a + b < 2 * k ∧ k ≤ b := by
              intro k hk
              by_cases hkb : k = b
              · omega
              · rw [Finsupp.mem_support_iff, coeff_add_eq, coeff_single_eq, if_neg (Ne.symm hkb), add_zero] at hk
                have := hfR'_sub k (Finsupp.mem_support_iff.mpr hk)
                omega
            apply irred_left_of_strict_right tail a b 1 (by omega) htail_ne htail_prop
            refine ⟨a, ?_⟩
            have ha_not : a ∉ tail.coeff.support := fun ha' => by
              have := (htail_prop a ha').1; omega
            have hta0 : tail.coeff a = 0 := Finsupp.notMem_support_iff.mp ha_not
            simp only [coeff_add_eq, coeff_single_eq, hta0, ite_true, ite_false, add_zero, zero_add]
          · conv_lhs => rw [hdecomp]
            rw [hfL0, hfM0, hca1, hfR_split]
            apply AddMonoidAlgebra.ext; ext k
            simp only [tail, coeff_add_eq, coeff_single_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            by_cases hkb : b = k
            · subst hkb; simp only [ite_true, ite_false, add_zero, zero_add]; omega
            · simp only [hkb, ite_true, ite_false, add_zero, zero_add]; try ring
        · have hfR0 := support_empty_eq_zero fR hR
          have hcb3 : 3 ≤ f.coeff b := by
            have hev := congrArg eval1 hdecomp
            rw [hfL0, hfM0, hfR0, hca1] at hev
            simp only [eval1_add, eval1_single, eval1_zero] at hev
            omega
          refine ⟨AddMonoidAlgebra.single b 2,
            AddMonoidAlgebra.single a 1 + AddMonoidAlgebra.single b (f.coeff b - 2),
            irreducible_of_eval1_eq_two _ (by simp only [eval1_single]), ?_, ?_⟩
          · apply irred_left_of_strict_right (AddMonoidAlgebra.single b (f.coeff b - 2)) a b 1 (by omega)
            · exact ⟨b, by rw [Finsupp.mem_support_iff]; simp only [coeff_single_eq, ite_true]; omega⟩
            · intro k hk
              rw [Finsupp.mem_support_iff, coeff_single_eq] at hk
              by_cases hkb : b = k
              · omega
              · simp only [hkb, ite_true, ite_false, add_zero, zero_add] at hk; omega
            · refine ⟨a, ?_⟩
              have hba : b ≠ a := by omega
              simp only [coeff_add_eq, coeff_single_eq, hba, ite_true, ite_false, add_zero, zero_add]
          · conv_lhs => rw [hdecomp]
            rw [hfL0, hfM0, hfR0, hca1]
            apply AddMonoidAlgebra.ext; ext k
            simp only [coeff_add_eq, coeff_single_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            by_cases hkb : b = k
            · subst hkb; simp only [ite_true, ite_false, add_zero, zero_add]; omega
            · simp only [hkb, ite_true, ite_false, add_zero, zero_add]

end LaurentNatTwoIrreduciblesAux

theorem Conjectures.Goldbach.LaurentNatTwoIrreducibles : (by
    classical
    exact ∀ (f : LaurentPolynomial ℕ),
      3 < Finsupp.sum f.coeff (fun _ c => c) ∧ 1 < (f.coeff).support.card →
      ∃ g h : LaurentPolynomial ℕ, Irreducible g ∧ Irreducible h ∧ f = g + h) := by
  classical
  intro f ⟨hsum, hcard⟩
  exact LaurentNatTwoIrreduciblesAux.split_main f hsum hcard
