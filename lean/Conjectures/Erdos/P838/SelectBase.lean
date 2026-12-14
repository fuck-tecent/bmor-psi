import Conjectures.Erdos.P838.Basic

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838.Random

def bernoulli (p : ℝ) (I B : Finset ℕ) : ℝ :=
  ∏ r ∈ I, if r ∈ B then p else 1 - p

def mass (p : ℝ) (I : Finset ℕ) (E : Finset ℕ → Prop) : ℝ :=
  ∑ B ∈ I.powerset with E B, bernoulli p I B

def expect (p : ℝ) (I : Finset ℕ) (F : Finset ℕ → ℝ) : ℝ :=
  ∑ B ∈ I.powerset, bernoulli p I B * F B

theorem bernoulli_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (I B : Finset ℕ) :
    0 ≤ bernoulli p I B :=
  prod_nonneg (fun _ _ => ite_nonneg hp (sub_nonneg.mpr hp'))

theorem sum_choice_products (I : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ B ∈ I.powerset, ∏ r ∈ I, if r ∈ B then f r else g r) =
      ∏ r ∈ I, (f r + g r) := by
  rw [Finset.prod_add]
  refine sum_congr rfl (fun B hB => ?_)
  rw [prod_ite]
  have h₁ : I.filter (· ∈ B) = B := by
    ext r
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨mem_powerset.mp hB h, h⟩⟩
  have h₂ : I.filter (· ∉ B) = I \ B := by
    ext r
    exact mem_filter.trans mem_sdiff.symm
  rw [h₁, h₂]

theorem mass_superset (p : ℝ) {I A : Finset ℕ} (hA : A ⊆ I) :
    mass p I (fun B => A ⊆ B) = p ^ A.card := by
  let g := fun r => if r ∈ A then 0 else 1 - p
  have hprod (B : Finset ℕ) :
      (if A ⊆ B then bernoulli p I B else 0) =
        ∏ r ∈ I, if r ∈ B then p else g r := by
    by_cases hAB : A ⊆ B
    · rw [ite_eq_left hAB]
      refine prod_congr rfl (fun r _ => ?_)
      by_cases h : r ∈ B
      · simp [h]
      · have hrA : r ∉ A := fun hr => h (hAB hr)
        simp [g, h, hrA]
    · obtain ⟨r, hrA, hrB⟩ : ∃ r ∈ A, r ∉ B := by
        by_contra! hh
        exact hAB (fun r hr => hh r hr)
      rw [ite_eq_right hAB]
      exact (prod_eq_zero (hA hrA) (by simp [g, hrA, hrB])).symm
  have hsum : mass p I (fun B => A ⊆ B) =
      ∑ B ∈ I.powerset, ∏ r ∈ I, if r ∈ B then p else g r := by
    unfold mass
    rw [sum_filter]
    refine sum_congr rfl (fun B _ => ?_)
    by_cases h : A ⊆ B
    · simpa only [ite_eq_left h] using hprod B
    · simpa only [ite_eq_right h] using hprod B
  rw [hsum, sum_choice_products]
  have hfac (r : ℕ) : p + g r = if r ∈ A then p else 1 := by
    by_cases hr : r ∈ A <;> simp [g, hr]
  simp_rw [hfac]
  rw [prod_ite]
  have hfilter : I.filter (· ∈ A) = A := by
    ext r
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hA h, h⟩⟩
  rw [hfilter, prod_const_one, mul_one, prod_const]

theorem bernoulli_sum (p : ℝ) (I : Finset ℕ) : ∑ B ∈ I.powerset, bernoulli p I B = 1 := by
  simpa [mass] using mass_superset p (empty_subset I)

theorem mass_mem {p : ℝ} {I : Finset ℕ} {r : ℕ} (hr : r ∈ I) :
    mass p I (fun B => r ∈ B) = p := by
  simpa using mass_superset p (singleton_subset_iff.mpr hr : {r} ⊆ I)

theorem mass_pair {p : ℝ} {I : Finset ℕ} {r s : ℕ} (hr : r ∈ I) (hs : s ∈ I) (hne : r ≠ s) :
    mass p I (fun B => r ∈ B ∧ s ∈ B) = p ^ 2 := by
  have hsub : ({r, s} : Finset ℕ) ⊆ I := insert_subset hr (singleton_subset_iff.mpr hs)
  have hcard : ({r, s} : Finset ℕ).card = 2 := by simp [hne]
  simpa [insert_subset_iff, singleton_subset_iff, hcard] using mass_superset p hsub

theorem mass_mono {p : ℝ} {I : Finset ℕ} {E G : Finset ℕ → Prop} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hEG : ∀ B ∈ I.powerset, E B → G B) : mass p I E ≤ mass p I G := by
  unfold mass
  exact sum_le_sum_of_subset_of_nonneg (fun B h => mem_filter.mpr
    ⟨(mem_filter.mp h).1, hEG B (mem_filter.mp h).1 (mem_filter.mp h).2⟩)
      (fun B _ _ => bernoulli_nonneg hp hp' I B)

theorem mass_union_le {α : Type*} {p : ℝ} {I : Finset ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (J : Finset α) (E : α → Finset ℕ → Prop) :
    mass p I (fun B => ∃ i ∈ J, E i B) ≤ ∑ i ∈ J, mass p I (E i) := by
  unfold mass
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum (fun B _ => ?_)
  by_cases h : ∃ i ∈ J, E i B
  · obtain ⟨i, hi, hEi⟩ := h
    rw [ite_eq_left ⟨i, hi, hEi⟩]
    calc
      bernoulli p I B = (if E i B then bernoulli p I B else 0) := by simp [hEi]
      _ ≤ _ := single_le_sum (s := J) (f := fun j => if E j B then bernoulli p I B else 0)
        (fun _ _ => ite_nonneg (bernoulli_nonneg hp hp' I B) le_rfl) hi
  · rw [ite_eq_right h]
    exact sum_nonneg (fun j _ => ite_nonneg (bernoulli_nonneg hp hp' I B) le_rfl)

theorem expect_const (p : ℝ) (I : Finset ℕ) (c : ℝ) :
    expect p I (fun _ => c) = c := by
  rw [expect, ← sum_mul, bernoulli_sum, one_mul]

theorem expect_add (p : ℝ) (I : Finset ℕ) (f g : Finset ℕ → ℝ) :
    expect p I (fun B => f B + g B) = expect p I f + expect p I g := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_sub (p : ℝ) (I : Finset ℕ) (f g : Finset ℕ → ℝ) :
    expect p I (fun B => f B - g B) = expect p I f - expect p I g := by
  simp only [expect, mul_sub, sum_sub_distrib]

theorem expect_mul_const (p : ℝ) (I : Finset ℕ) (f : Finset ℕ → ℝ) (c : ℝ) :
    expect p I (fun B => f B * c) = expect p I f * c := by
  simp only [expect, ← mul_assoc, sum_mul]

theorem expect_finset_sum {α : Type*} (p : ℝ) (I : Finset ℕ) (J : Finset α)
    (f : α → Finset ℕ → ℝ) :
    expect p I (fun B => ∑ i ∈ J, f i B) = ∑ i ∈ J, expect p I (f i) := by
  simp only [expect, mul_sum]
  exact sum_comm

theorem expect_congr {p : ℝ} {I : Finset ℕ} {f g : Finset ℕ → ℝ}
    (h : ∀ B ∈ I.powerset, f B = g B) : expect p I f = expect p I g :=
  sum_congr rfl (fun B hB => congrArg (bernoulli p I B * ·) (h B hB))

def bit (B : Finset ℕ) (i : ℕ) : ℝ := if i ∈ B then 1 else 0

theorem expect_bit {p : ℝ} {I : Finset ℕ} {i : ℕ} (hi : i ∈ I) :
    expect p I (fun B => bit B i) = p := by

  calc
    _ = mass p I (fun B => i ∈ B) := by
      unfold mass expect
      rw [sum_filter]
      exact sum_congr rfl (fun B _ => by by_cases h : i ∈ B <;> simp [bit, h])
    _ = p := mass_mem hi

theorem expect_bit_mul_bit {p : ℝ} {I : Finset ℕ} {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) :
    expect p I (fun B => bit B i * bit B j) = if i = j then p else p ^ 2 := by
  by_cases heq : i = j
  · subst j
    rw [ite_eq_left rfl]
    calc
      _ = expect p I (fun B => bit B i) :=
        expect_congr (fun B _ => by by_cases h : i ∈ B <;> simp [bit, h])
      _ = p := expect_bit hi
  · rw [ite_eq_right heq]
    calc
      _ = mass p I (fun B => i ∈ B ∧ j ∈ B) := by
        unfold mass expect
        rw [sum_filter]
        exact sum_congr rfl (fun B _ => by
          by_cases h : i ∈ B <;> by_cases h' : j ∈ B <;> simp [bit, h, h'])
      _ = p ^ 2 := mass_pair hi hj heq

theorem expect_centered_bit_mul {p : ℝ} {I : Finset ℕ} {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) :
    expect p I (fun B => (bit B i - p) * (bit B j - p)) =
      if i = j then p * (1 - p) else 0 := by
  calc
    _ = expect p I (fun B => bit B i * bit B j - bit B i * p - bit B j * p + p ^ 2) :=
      expect_congr (fun B _ => by ring)
    _ = _ := by
      rw [expect_add, expect_sub, expect_sub, expect_mul_const, expect_mul_const,
        expect_bit_mul_bit hi hj, expect_bit hi, expect_bit hj, expect_const]
      split <;> ring

theorem selected_sum_variance (p : ℝ) (I : Finset ℕ) (w : ℕ → ℝ) :
    expect p I (fun B => ((∑ r ∈ B, w r) - p * ∑ r ∈ I, w r) ^ 2) =
      p * (1 - p) * ∑ r ∈ I, (w r) ^ 2 := by
  have hsplit (B : Finset ℕ) (hB : B ∈ I.powerset) :
      (∑ r ∈ B, w r) - p * ∑ r ∈ I, w r = ∑ r ∈ I, (bit B r - p) * w r := by
    have hfilter : I.filter (· ∈ B) = B := by
      ext r
      exact ⟨fun h => (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨mem_powerset.mp hB h, h⟩⟩
    rw [← hfilter, sum_filter, mul_sum]
    simp only [sub_mul, sum_sub_distrib]
    congr 1
    exact sum_congr rfl (fun i hiI => by by_cases hi : i ∈ B <;> simp [bit, hi, hiI])
  calc
    _ = expect p I (fun B => ∑ i ∈ I, ∑ j ∈ I,
        ((bit B i - p) * (bit B j - p)) * (w i * w j)) := by
      apply expect_congr
      intro B hB
      rw [hsplit B hB, pow_two, sum_mul_sum]
      exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
    _ = ∑ i ∈ I, (p * (1 - p)) * (w i) ^ 2 := by
      simp_rw [expect_finset_sum, expect_mul_const]
      refine sum_congr rfl (fun i hi => ?_)
      have hf (j : ℕ) (hj : j ∈ I) :
          expect p I (fun B => (bit B i - p) * (bit B j - p)) * (w i * w j) =
            if j = i then p * (1 - p) * (w i) ^ 2 else 0 := by
        rw [expect_centered_bit_mul hi hj]
        by_cases heq : j = i
        · subst j
          simp [pow_two]
        · simp [heq, Ne.symm heq]
      rw [sum_congr rfl hf, sum_ite_eq', ite_eq_left hi]
    _ = _ := by rw [mul_sum]

theorem selected_sum_variance_le {p : ℝ} (hp : 0 ≤ p) (I : Finset ℕ) (w : ℕ → ℝ) :
    expect p I (fun B => ((∑ r ∈ B, w r) - p * ∑ r ∈ I, w r) ^ 2) ≤
      p * ∑ r ∈ I, (w r) ^ 2 := by
  rw [selected_sum_variance]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp (by linarith))
    (sum_nonneg (fun r _ => sq_nonneg (w r)))

theorem selected_sum_deviation {p : ℝ} {t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 < t)
    (I : Finset ℕ) (w : ℕ → ℝ) :
    mass p I (fun B => t ≤ |(∑ r ∈ B, w r) - p * ∑ r ∈ I, w r|) ≤
      p * (∑ r ∈ I, (w r) ^ 2) / t ^ 2 := by
  apply (le_div_iff₀ (pow_pos ht 2)).mpr
  let f := fun B : Finset ℕ => (∑ r ∈ B, w r) - p * ∑ r ∈ I, w r
  unfold mass
  rw [sum_mul]
  calc
    _ ≤ ∑ B ∈ I.powerset with t ≤ |f B|, bernoulli p I B * (f B) ^ 2 := by
      apply sum_le_sum
      intro B hB
      have htB := (mem_filter.mp hB).2
      rw [← sq_abs (f B)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htB 2)
        (bernoulli_nonneg hp hp' I B)
    _ ≤ expect p I (fun B => (f B) ^ 2) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun B _ _ =>
        mul_nonneg (bernoulli_nonneg hp hp' I B) (sq_nonneg _))
    _ ≤ _ := selected_sum_variance_le hp I w

theorem selected_budget_tail {p : ℝ} {t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 < t)
    (I : Finset ℕ) (w : ℕ → ℝ) :
    mass p I (fun B => p * (∑ r ∈ I, w r) + t ≤ ∑ r ∈ B, w r) ≤
      p * (∑ r ∈ I, (w r) ^ 2) / t ^ 2 := by
  refine (mass_mono hp hp' (fun B _ h => ?_)).trans (selected_sum_deviation hp hp' ht I w)
  exact (show t ≤ (∑ r ∈ B, w r) - p * ∑ r ∈ I, w r by linarith).trans (le_abs_self _)

end Erdos838.Random
