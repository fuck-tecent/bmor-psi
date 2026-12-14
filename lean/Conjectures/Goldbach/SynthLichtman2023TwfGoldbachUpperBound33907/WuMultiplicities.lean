import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuMarks

/-!
SPDX-License-Identifier: Apache-2.0

A third mark gives k factorial distinct witnesses when there are
three plus k factors.  No independence of these witnesses is needed.
-/

noncomputable section
namespace WuChen
open Finset
open scoped Classical

private lemma markdiv {N m q : ℕ} (hq : q ∈ marks N m) :
    q ∈ m.primeFactors := (mem_filter.mp hq).1

private lemma strip {N m x q : ℕ} (hq : q ∈ (marks N m).erase x) :
    q ∈ m.primeFactors.erase x :=
  mem_erase.mpr ⟨(mem_erase.mp hq).1, markdiv (mem_of_mem_erase hq)⟩

private theorem orderings {N m k : ℕ} (hm : m < N) (hp : (N-m).Prime)
    (hsq : Squarefree m) (h : rough N m b) (ht : 3 ≤ (marks N m).card)
    (hk : m.primeFactors.card = k + 3) :
    ((marks N m).card - 2) * k.factorial ≤ (fibre k N m).card := by
  let U := marks N m
  have hu : U.Nonempty := card_pos.mp (show 0 < (marks N m).card by omega)
  let x := U.min' hu
  have hx : x ∈ U := U.min'_mem hu
  let V := U.erase x
  have hv : V.card = (marks N m).card - 1 := card_erase_of_mem hx
  have hv' : V.Nonempty := card_pos.mp (by omega)
  let y := V.min' hv'
  have hy : y ∈ V := V.min'_mem hv'
  let W := V.erase y
  have hw : W.card = (marks N m).card - 2 := by
    unfold W
    rw [card_erase_of_mem hy, hv]
    omega
  have hxy : x < y := U.min'_lt_of_mem_erase_min' hu hy
  have hyy : (y:ℝ) < (N:ℝ)^a := (mem_filter.mp (mem_of_mem_erase hy)).2.2
  have hrest (q : ℕ) (hq : q ∈ (m.primeFactors.erase x).erase y) : y < q := by
    obtain ⟨hqy,hq⟩ := mem_erase.mp hq
    obtain ⟨hqx,hq⟩ := mem_erase.mp hq
    by_cases hqa : (q:ℝ) < (N:ℝ)^a
    · have hqb := h q (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1
      have hqU : q ∈ U := mem_filter.mpr ⟨hq,hqb,hqa⟩
      exact V.min'_lt_of_mem_erase_min' hv' (mem_erase.mpr ⟨hqy,mem_erase.mpr ⟨hqx,hqU⟩⟩)
    exact Nat.cast_lt.mp (hyy.trans_le (le_of_not_gt hqa))
  let S := fibre k N m
  let f : Family k → ℕ := fun t => t.2.2.1
  calc
    _ = ∑ _z ∈ W, k.factorial := by rw [sum_const,smul_eq_mul,hw]
    _ ≤ ∑ z ∈ W, (S.filter (fun t => f t = z)).card := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hn,hz⟩ := mem_erase.mp hz
      have hz' : z ∈ (m.primeFactors.erase x).erase y := mem_erase.mpr ⟨hn, strip hz⟩
      exact one_mark hm hp hsq (markdiv hx) (strip hy) hz' (mem_filter.mp hx).2.1
        hxy (hrest z hz') (mem_filter.mp (mem_of_mem_erase hz)).2.2 hrest hk
    _ ≤ S.card :=
      (sum_card_fiberwise_eq_card_filter S W f).le.trans (card_filter_le _ _)

private theorem four_factors {N m : ℕ} (hm : (N:ℝ)^(3*a) < m)
    (hsq : Squarefree m) (ht : 3 ≤ (marks N m).card) : 4 ≤ m.primeFactors.card := by
  have hu : marks N m ⊆ m.primeFactors := filter_subset _ _
  by_contra! hf
  have hc : m.primeFactors.card = 3 := by have := card_le_card hu; omega
  have heq : marks N m = m.primeFactors := eq_of_subset_of_card_le hu (hc.symm ▸ ht)
  apply hm.not_ge
  calc
    (m:ℝ) = ∏ q ∈ m.primeFactors, (q:ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    _ ≤ ∏ _q ∈ m.primeFactors, (N:ℝ)^a := by
      apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      exact fun q hq => (mem_filter.mp (show q ∈ marks N m from heq.symm ▸ hq)).2.2.le
    _ = (N:ℝ)^(3*a) := by
      rw [prod_const,hc,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      push_cast
      rw [mul_comm a]

theorem marks_paid {N m : ℕ} (hN : 1 < N) (hm : m < N) (hp : (N-m).Prime)
    (hsq : Squarefree m) (h : rough N m b) (hlarge : (N:ℝ)^(3*a) < m) :
    ((marks N m).card:ℝ) ≤ 2 + extra N m := by
  by_cases ht : 3 ≤ (marks N m).card
  · have hl := four_factors hlarge hsq ht
    have hu := factors_le hN hm h
    have he : (((marks N m).card - 2:ℕ):ℝ) = ((marks N m).card:ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have aux (k : ℕ) (hk : m.primeFactors.card = k + 3) :
        (((marks N m).card:ℝ) - 2) * (k.factorial:ℝ) ≤ ((fibre k N m).card:ℝ) := by
      rw [← he]
      exact_mod_cast orderings hm hp hsq h ht hk
    have h1 := Nat.cast_nonneg (α := ℝ) (fibre 1 N m).card
    have h2 := Nat.cast_nonneg (α := ℝ) (fibre 2 N m).card
    have h3 := Nat.cast_nonneg (α := ℝ) (fibre 3 N m).card
    unfold extra
    rcases (show m.primeFactors.card = 4 ∨ m.primeFactors.card = 5 ∨
        m.primeFactors.card = 6 from by omega) with hk|hk|hk
    · have ht1 := aux 1 hk
      norm_num [Nat.factorial] at ht1
      linarith only [ht1,h2,h3]
    · have ht2 := aux 2 hk
      norm_num [Nat.factorial] at ht2
      linarith only [ht2,h1,h3]
    have ht3 := aux 3 hk
    norm_num [Nat.factorial] at ht3
    linarith only [ht3,h1,h2]
  have h2 : ((marks N m).card:ℝ) ≤ 2 := by
    exact_mod_cast (show (marks N m).card ≤ 2 by omega)
  exact h2.trans (le_add_of_nonneg_right (extra_nonneg _ _))

theorem total_extra (N : ℕ) (A : Finset ℕ) :
    ∑ m ∈ A, extra N m ≤ ((switched 1 N).card:ℝ) +
      ((switched 2 N).card:ℝ) / 2 + ((switched 3 N).card:ℝ) / 6 := by
  have aux (k : ℕ) : ∑ m ∈ A, ((fibre k N m).card:ℝ) ≤ ((switched k N).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr
      ((sum_card_fiberwise_eq_card_filter (switched k N) A prod).le.trans (card_filter_le _ _))
  simp only [extra, sum_add_distrib, ← sum_div]
  linarith only [aux 1, aux 2, aux 3]

end WuChen
end
