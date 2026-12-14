import Conjectures.Goldbach.ErdosSelfridge1975ConsecutiveProductNeverPower.SupportA

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (Apache-2.0).

Adapted from lefttosolve2/open-math-agents, commit
41949cf5a57a3e8bd5c63222e73e1ff314290a92,
proofs/Erdos137.erdos_137.variants.perfect_power.R1.H3.R1.H2.lean.
Strong valuation formalization: Genbox, PR 5357 (merge 98226adfec7b7eb3e58ec827182f018456efed38).
Full perfect-power assembly: YOHSUKE-TAKAHASHI, PR 6516
(merge fb9b6743108e13956aeaa6b03d5e8ca8d6d9a3c2), and subsequent project contributors.
Mathematical source: P. Erdos and J. L. Selfridge, Illinois J. Math. 19 (1975), 292-301.

Changes for Goldbach: split into four task support modules; expose only helpers used
across these module boundaries; place declarations in a task-specific namespace;
replace the upstream target-type dependency by an explicit theorem statement.
Compatibility changes for version 4.36: induction case labels and product monotonicity API.
The original proof and its local resource options are retained.
-/


open scoped BigOperators
open Finset

namespace Conjectures.Goldbach.ErdosSelfridgeProof

namespace ErdosSelfridge

theorem powerFreePart_injOn_interval {n k l : ℕ} (hk : 3 ≤ k) (hl : 2 ≤ l)
    (hn : k ^ l < n) (S : Finset ℕ) (hS : S ⊆ Icc (n + 1) (n + k)) :
    Set.InjOn (powerFreePart l) S := by
  intro x hx y hy hxy
  have hxl := (mem_Icc.mp (hS hx)).1
  have hxh := (mem_Icc.mp (hS hx)).2
  have hyl := (mem_Icc.mp (hS hy)).1
  have hyh := (mem_Icc.mp (hS hy)).2
  apply eq_of_close_equal_residues (r := 1) hk hn (by decide) (by omega)
    (by simpa using hxl) (by simpa using hxh) (by simpa using hyl) (by simpa using hyh)
  intro p
  rw [← powerFreePart_factorization, ← powerFreePart_factorization, hxy]


private def intervalMultipleCount (n k d : ℕ) : ℕ :=
  ((Icc (n + 1) (n + k)).filter (d ∣ ·)).card

private theorem intervalMultipleCount_bounds (n k d : ℕ) (hd : 0 < d) :
    k / d ≤ intervalMultipleCount n k d ∧ intervalMultipleCount n k d ≤ k / d + 1 := by
  have hI : Icc (n + 1) (n + k) = Ioc 0 (n + k) \ Ioc 0 n := by
    ext j
    simp only [mem_Icc, mem_sdiff, mem_Ioc]
    omega
  have hs : ((Ioc 0 n).filter (d ∣ ·)) ⊆ (Ioc 0 (n + k)).filter (d ∣ ·) := by
    intro j hj
    have h := mem_filter.mp hj
    have h' := mem_Ioc.mp h.1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h'.1, by omega⟩, h.2⟩
  have hfilter : (Icc (n + 1) (n + k)).filter (d ∣ ·) =
      ((Ioc 0 (n + k)).filter (d ∣ ·)) \ ((Ioc 0 n).filter (d ∣ ·)) := by
    rw [hI]
    ext j
    simp only [mem_filter, mem_sdiff]
    tauto
  unfold intervalMultipleCount
  rw [hfilter, card_sdiff_of_subset hs, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div, Nat.add_div hd, Nat.add_assoc, Nat.add_sub_cancel_left]
  constructor
  · exact Nat.le_add_right _ _
  · apply Nat.add_le_add_left
    split <;> decide

private theorem sum_le_factorial_factorization {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (∑ i ∈ Ico 1 b, a / p ^ i) ≤ a.factorial.factorization p := by
  let B := max b (Nat.log p a + 1)
  have hB : Nat.log p a < B := Nat.lt_of_succ_le (le_max_right _ _)
  rw [Nat.factorization_factorial hp hB]
  exact sum_le_sum_of_subset (Ico_subset_Ico_right (le_max_left _ _))

private theorem squareFreePart_factorization_plus_two_le {n k p : ℕ} (hp : p.Prime) :
    (∏ j ∈ Icc (n + 1) (n + k), powerFreePart 2 j).factorization p + k / p ^ 2 ≤
      k / p + k / p ^ 3 + 2 := by
  let I := Icc (n + 1) (n + k)
  have h0 (j : ℕ) (hj : j ∈ I) : j ≠ 0 := by
    have := (mem_Icc.mp hj).1
    omega
  have hP (j : ℕ) (hj : j ∈ I) : powerFreePart 2 j ≠ 0 := powerFreePart_nonzero (h0 j hj)
  have hpoint (j : ℕ) (hj : j ∈ I) :
      j.factorization p % 2 + (if p ^ 2 ∣ j then 1 else 0) ≤
        (if p ∣ j then 1 else 0) + (if p ^ 3 ∣ j then 1 else 0) := by
    have hp1 : p ∣ j ↔ 1 ≤ j.factorization p := by
      simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization (h0 j hj) (k := 1))
    simp only [hp1, hp.pow_dvd_iff_le_factorization (h0 j hj)]
    split <;> split <;> split <;> omega
  have h := sum_le_sum hpoint
  simp only [sum_add_distrib, sum_boole] at h
  change (∑ j ∈ I, j.factorization p % 2) + intervalMultipleCount n k (p ^ 2) ≤
      intervalMultipleCount n k p + intervalMultipleCount n k (p ^ 3) at h
  change (∏ j ∈ I, powerFreePart 2 j).factorization p + k / p ^ 2 ≤ _
  rw [Nat.factorization_prod_apply hP]
  simp only [powerFreePart_factorization]
  have h1 := (intervalMultipleCount_bounds n k p hp.pos).2
  have h2 := (intervalMultipleCount_bounds n k (p ^ 2) (pow_pos hp.pos _)).1
  have h3 := (intervalMultipleCount_bounds n k (p ^ 3) (pow_pos hp.pos _)).2
  omega

private theorem squareFreePart_two_factorization_plus_two_four_le (n k : ℕ) :
    (∏ j ∈ Icc (n + 1) (n + k), powerFreePart 2 j).factorization 2 + k / 4 + k / 16 ≤
      k / 2 + k / 8 + k / 32 + 3 := by
  let I := Icc (n + 1) (n + k)
  have h0 (j : ℕ) (hj : j ∈ I) : j ≠ 0 := by
    have := (mem_Icc.mp hj).1
    omega
  have hP (j : ℕ) (hj : j ∈ I) : powerFreePart 2 j ≠ 0 := powerFreePart_nonzero (h0 j hj)
  have hcond (j : ℕ) (hj : j ∈ I) (i : ℕ) : 2 ^ i ∣ j ↔ i ≤ j.factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (h0 j hj)
  have hpoint (j : ℕ) (hj : j ∈ I) :
      j.factorization 2 % 2 + (if 4 ∣ j then 1 else 0) + (if 16 ∣ j then 1 else 0) ≤
        (if 2 ∣ j then 1 else 0) + (if 8 ∣ j then 1 else 0) + (if 32 ∣ j then 1 else 0) := by
    have h1 := hcond j hj 1
    have h2 := hcond j hj 2
    have h3 := hcond j hj 3
    have h4 := hcond j hj 4
    have h5 := hcond j hj 5
    change (2 ∣ j ↔ 1 ≤ j.factorization 2) at h1
    change (4 ∣ j ↔ 2 ≤ j.factorization 2) at h2
    change (8 ∣ j ↔ 3 ≤ j.factorization 2) at h3
    change (16 ∣ j ↔ 4 ≤ j.factorization 2) at h4
    change (32 ∣ j ↔ 5 ≤ j.factorization 2) at h5
    simp only [h1, h2, h3, h4, h5]
    split <;> split <;> split <;> split <;> split <;> omega
  have h := sum_le_sum hpoint
  simp only [sum_add_distrib, sum_boole] at h
  change (∑ j ∈ I, j.factorization 2 % 2) + intervalMultipleCount n k 4 +
      intervalMultipleCount n k 16 ≤
        intervalMultipleCount n k 2 + intervalMultipleCount n k 8 +
          intervalMultipleCount n k 32 at h
  change (∏ j ∈ I, powerFreePart 2 j).factorization 2 + k / 4 + k / 16 ≤ _
  rw [Nat.factorization_prod_apply hP]
  simp only [powerFreePart_factorization]
  have h1 := (intervalMultipleCount_bounds n k 2 (by decide)).2
  have h2 := (intervalMultipleCount_bounds n k 4 (by decide)).1
  have h3 := (intervalMultipleCount_bounds n k 8 (by decide)).2
  have h4 := (intervalMultipleCount_bounds n k 16 (by decide)).1
  have h5 := (intervalMultipleCount_bounds n k 32 (by decide)).2
  omega


private theorem squarefree_count_le (x : ℕ) :
    3 * ((Icc 1 x).filter Squarefree).card ≤ 2 * x + 6 := by
  classical
  let I := Ioc 0 x
  let D₄ := I.filter (4 ∣ ·)
  let D₉ := I.filter (9 ∣ ·)
  let F := I.filter Squarefree
  have h4 : D₄.card = x / 4 := Nat.Ioc_filter_dvd_card_eq_div _ _
  have h9 : D₉.card = x / 9 := Nat.Ioc_filter_dvd_card_eq_div _ _
  have hI : Icc 1 x = I := by
    ext j
    simp only [I, mem_Icc, mem_Ioc]
    omega
  have hcap : D₄ ∩ D₉ = I.filter (36 ∣ ·) := by
    ext j
    simp only [D₄, D₉, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hj, h4⟩, _, h9⟩
      exact ⟨hj, (show Nat.lcm 4 9 = 36 by decide) ▸ Nat.lcm_dvd h4 h9⟩
    · rintro ⟨hj, hd⟩
      exact ⟨⟨hj, dvd_trans (by decide : 4 ∣ 36) hd⟩,
        hj, dvd_trans (by decide : 9 ∣ 36) hd⟩
  have hsum := card_union_add_card_inter D₄ D₉
  rw [h4, h9, hcap, Nat.Ioc_filter_dvd_card_eq_div] at hsum
  have hs : Disjoint F (D₄ ∪ D₉) := by
    rw [disjoint_left]
    intro j hj hm
    have hF := (mem_filter.mp hj).2
    rcases mem_union.mp hm with hm | hm
    · have h := (Nat.prime_two.pow_dvd_iff_le_factorization hF.ne_zero (k := 2)).1
        (mem_filter.mp hm).2
      have := hF.natFactorization_le_one 2
      omega
    · have h := ((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization
        hF.ne_zero (k := 2)).1 (mem_filter.mp hm).2
      have := hF.natFactorization_le_one 3
      omega
  have hsub : F ∪ (D₄ ∪ D₉) ⊆ I := by
    exact union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
  have hBound := card_le_card hsub
  rw [card_union_of_disjoint hs, Nat.card_Ioc, Nat.sub_zero] at hBound
  rw [hI]
  change 3 * F.card ≤ 2 * x + 6
  omega

private theorem squareFreePart_prod_lower_bound {n k : ℕ} (hk : 3 ≤ k) (hn : k ^ 2 < n) :
    3 ^ (k - 6) * (k - 6).factorial ≤
      2 ^ (k - 6) * ∏ j ∈ Icc (n + 1) (n + k), powerFreePart 2 j := by
  classical
  let I := Icc (n + 1) (n + k)
  let f := powerFreePart 2
  let A := I.image f
  have hI : I.card = k := by simp [I, Nat.card_Icc]
  have hi : Set.InjOn f I := powerFreePart_injOn_interval hk (by decide) hn I Subset.rfl
  have hA (a : ℕ) (ha : a ∈ A) : 0 < a ∧ Squarefree a := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    have hjpos := (mem_Icc.mp hj).1
    have h0 := powerFreePart_nonzero (l := 2) (m := j) (by omega)
    refine ⟨Nat.pos_of_ne_zero h0, Nat.squarefree_of_factorization_le_one h0 ?_⟩
    intro p
    rw [powerFreePart_factorization]
    omega
  have hcount (x : ℕ) : 3 * (A.filter (· ≤ x)).card ≤ 2 * x + 6 := by
    have hs : A.filter (· ≤ x) ⊆ (Icc 1 x).filter Squarefree := by
      intro j hj
      obtain ⟨hj, hle⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hA j hj).1, hle⟩, (hA j hj).2⟩
    exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans (squarefree_count_le x)
  have h := scaled_prod_ge_of_card_below A 6 3 2 (by decide) (fun a ha => (hA a ha).1) hcount
  simpa only [A, card_image_of_injOn hi, hI, prod_image hi, id_eq] using h


private def squareSavingPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13}

private def squareSaving (p : ℕ) : ℕ :=
  match p with
  | 2 => 650
  | 3 => 239
  | 5 => 81
  | 7 => 41
  | 11 => 16
  | 13 => 11
  | _ => 0


private theorem squareSavingPrime {p : ℕ} (hp : p ∈ squareSavingPrimes) : p.Prime := by
  simp only [squareSavingPrimes, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide


private theorem real_nat_div_bounds (x d : ℕ) (hd : 0 < d) :
    (x : ℝ) / d - 1 ≤ ((x / d : ℕ) : ℝ) ∧ ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / d := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have h : (d : ℝ) * ((x / d : ℕ) : ℝ) + ((x % d : ℕ) : ℝ) = (x : ℝ) := by
    exact_mod_cast Nat.div_add_mod x d
  have hm : ((x % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt x hd
  have hm0 : 0 ≤ ((x % d : ℕ) : ℝ) := by positivity
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hdR]
    linarith only [h, hm, add_mul (((x / d : ℕ) : ℝ)) 1 (d : ℝ),
      mul_comm (d : ℝ) (((x / d : ℕ) : ℝ)), one_mul (d : ℝ)]
  · rw [le_div_iff₀ hdR]
    linarith only [h, hm0, mul_comm (d : ℝ) (((x / d : ℕ) : ℝ))]


private theorem offDiag_eq_of_valuation_differences {n k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    (hn : k ^ l < n) (S : Finset ℕ) (hSI : S ⊆ Icc (n + 1) (n + k))
    (x y : S.offDiag)
    (hDiff : ∀ p : ℕ, (x.val.1.factorization p : ZMod l) - (x.val.2.factorization p : ZMod l) =
      (y.val.1.factorization p : ZMod l) - (y.val.2.factorization p : ZMod l)) :
    x = y := by
  have h0 (j : ℕ) (hj : j ∈ S) : j ≠ 0 := by
    have := (mem_Icc.mp (hSI hj)).1
    omega
  rcases x with ⟨⟨a, b⟩, hab⟩
  rcases y with ⟨⟨c, d⟩, hcd⟩
  have ⟨ha, hb, hne⟩ := mem_offDiag.mp hab
  have ⟨hc, hd, _⟩ := mem_offDiag.mp hcd
  have hFac (p : ℕ) : (a * d).factorization p % l = (c * b).factorization p % l := by
    rw [Nat.factorization_mul (h0 a ha) (h0 d hd), Nat.factorization_mul (h0 c hc) (h0 b hb)]
    simp only [Finsupp.add_apply]
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast
    exact sub_eq_sub_iff_add_eq_add.mp (hDiff p)
  have het := interval_products_residue_injective (r := 2) hk hn (by decide) (by omega)
    (a ::ₘ d ::ₘ 0) (c ::ₘ b ::ₘ 0) (by simp) (by simp)
    (by intro j hj; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hj
        rcases hj with rfl | rfl
        · exact hSI ha
        · exact hSI hd)
    (by intro j hj; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hj
        rcases hj with rfl | rfl
        · exact hSI hc
        · exact hSI hb)
    (by simpa using hFac)
  have ham : a ∈ (c ::ₘ b ::ₘ 0 : Multiset ℕ) := het ▸ Multiset.mem_cons_self _ _
  have hae : a = c := (by simpa using ham : a = c ∨ a = b).resolve_right hne
  subst c
  have hedb : d = b := by simpa using het
  subst d
  rfl

private theorem natCast_eq_zero_zmod_of_mod_eq_zero {v l : ℕ} (h : v % l = 0) :
    (v : ZMod l) = 0 := by
  rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff']
  simpa using h

theorem ordered_pair_counting_obstruction {n k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    (hn : k ^ l < n) (S P : Finset ℕ)
    (hSI : S ⊆ Icc (n + 1) (n + k))
    (hP : ∀ j ∈ S, ∀ p ∉ P, j.factorization p % l = 0) :
    S.card * (S.card - 1) ≤ l ^ P.card := by
  classical
  let _ : NeZero l := ⟨by omega⟩
  let f (x : S.offDiag) (p : P) : ZMod l :=
    (x.val.1.factorization p : ZMod l) - (x.val.2.factorization p : ZMod l)
  have inj : Function.Injective f := by
    intro x y hxy
    apply offDiag_eq_of_valuation_differences hk hl hn S hSI x y
    intro p
    by_cases hp : p ∈ P
    · exact congrFun hxy (⟨p, hp⟩ : P)
    · have hx := mem_offDiag.mp x.property
      have hy := mem_offDiag.mp y.property
      rw [natCast_eq_zero_zmod_of_mod_eq_zero (hP _ hx.1 p hp),
        natCast_eq_zero_zmod_of_mod_eq_zero (hP _ hx.2.1 p hp),
        natCast_eq_zero_zmod_of_mod_eq_zero (hP _ hy.1 p hp),
        natCast_eq_zero_zmod_of_mod_eq_zero (hP _ hy.2.1 p hp)]
  have h := Fintype.card_le_of_injective f inj
  simpa [Fintype.card_fun, ZMod.card, offDiag_card, Nat.mul_sub_left_distrib] using h

def unretainedPrimes (k : ℕ) (P : Finset ℕ) : Finset ℕ :=
  ((range k).filter Nat.Prime) \ P

def sieveUpperCount (k : ℕ) (P : Finset ℕ) : ℕ :=
  ∑ p ∈ unretainedPrimes k P, (k / p + 1)

private theorem sieveUpperCount_mono (P : Finset ℕ) : Monotone (sieveUpperCount · P) := by
  intro a b hab
  unfold sieveUpperCount
  have hs : unretainedPrimes a P ⊆ unretainedPrimes b P := by
    intro p hp
    have hp' := mem_sdiff.mp hp
    have hp'' := mem_filter.mp hp'.1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp hp''.1).trans_le hab), hp''.2⟩, hp'.2⟩
  calc
    _ ≤ ∑ p ∈ unretainedPrimes a P, (b / p + 1) :=
      sum_le_sum (fun p _ => Nat.add_le_add_right (Nat.div_le_div_right hab) _)
    _ ≤ _ := sum_le_sum_of_subset hs

private theorem small_prime_sieve {n k l : ℕ} (P : Finset ℕ)
    (hf : ∀ p, k ≤ p → p.Prime →
      l ∣ (∏ j ∈ Icc (n + 1) (n + k), j).factorization p) :
    ∃ S ⊆ Icc (n + 1) (n + k),
      k - sieveUpperCount k P ≤ S.card ∧
      ∀ j ∈ S, ∀ p ∉ P, j.factorization p % l = 0 := by
  classical
  let I := Icc (n + 1) (n + k)
  let Q := unretainedPrimes k P
  let D := Q.biUnion (fun p => I.filter (p ∣ ·))
  let S := I \ D
  have hDI : D ⊆ I := by
    intro j hj
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp hp).1
  have hD : D.card ≤ sieveUpperCount k P := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro p hp
    have hp' := (mem_filter.mp (mem_sdiff.mp hp).1).2
    exact (intervalMultipleCount_bounds n k p hp'.pos).2
  have hcard : I.card = k := by simp [I, Nat.card_Icc]
  refine ⟨S, sdiff_subset, ?_, ?_⟩
  · change k - _ ≤ (I \ D).card
    rw [card_sdiff_of_subset hDI, hcard]
    exact Nat.sub_le_sub_left hD _
  intro j hj p hp
  have hj' := mem_sdiff.mp hj
  by_cases hprime : p.Prime
  · by_cases hpk : p < k
    · have hpQ : p ∈ Q := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hpk, hprime⟩, hp⟩
      have hdvd : ¬ p ∣ j := fun h => hj'.2 (mem_biUnion.mpr
        ⟨p, hpQ, mem_filter.mpr ⟨hj'.1, h⟩⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hdvd]
    · rw [← powerFreePart_factorization]
      exact powerFreePart_of_failed_large_prime n k l hf hj'.1 (by omega)
  · simp [Nat.factorization_eq_zero_of_not_prime j hprime]


private theorem power_ratio_from_five {f m l : ℕ} (hl : 5 ≤ l)
    (hBase : 5 * 6 ^ m ≤ (f - 1 + 5) * 5 ^ m) :
    (l + 1) ^ m * l ≤ (l + (f - 1)) * l ^ m := by
  have lpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have l5 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  let u : ℝ := ((f - 1 : ℕ) : ℝ)
  let t : ℝ := 5 / l
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_iff₀ lpos).2 (by simpa using l5)
  have hrate : 5 * ((6 / 5 : ℝ) ^ m - 1) ≤ u := by
    have hB : 5 * (6 : ℝ) ^ m ≤ (u + 5) * (5 : ℝ) ^ m := by
      dsimp [u]
      exact_mod_cast hBase
    have hg : 0 < (5 : ℝ) ^ m := pow_pos (by norm_num) m
    apply (mul_le_mul_iff_left₀ hg).1
    calc
      5 * ((6 / 5 : ℝ) ^ m - 1) * (5 : ℝ) ^ m =
          5 * (6 : ℝ) ^ m - 5 * (5 : ℝ) ^ m := by
        rw [div_pow]
        field_simp
      _ ≤ u * (5 : ℝ) ^ m := by
        rw [add_mul] at hB
        linarith only [hB]
  have hc := (convexOn_pow (𝕜 := ℝ) m).2
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (6 / 5 : ℝ) ∈ Set.Ici 0 by norm_num)
    (sub_nonneg.mpr ht1) ht (show 1 - t + t = 1 by ring)
  simp only [smul_eq_mul, mul_one, one_pow] at hc
  have hmix : 1 - t + t * (6 / 5 : ℝ) = ((l : ℝ) + 1) / (l : ℝ) := by
    dsimp [t]
    field_simp; ring
  rw [hmix] at hc
  have hf : (((l : ℝ) + 1) / (l : ℝ)) ^ m ≤ ((l : ℝ) + u) / (l : ℝ) := by
    apply hc.trans
    calc
      1 - t + t * (6 / 5 : ℝ) ^ m = ((l : ℝ) + 5 * ((6 / 5 : ℝ) ^ m - 1)) / (l : ℝ) := by
        dsimp [t]
        field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hrate]) lpos.le
  rw [div_pow, div_le_div_iff₀ (pow_pos lpos _) lpos] at hf
  dsimp [u] at hf
  exact_mod_cast hf

private theorem choose_gt_pow_from_five {f m l : ℕ} (hf : 2 ≤ f) (hl : 5 ≤ l)
    (hBase : 5 ^ m < (f + 3).choose (f - 1))
    (hRatio : 5 * 6 ^ m ≤ (f - 1 + 5) * 5 ^ m) :
    l ^ m < (f + l - 2).choose (f - 1) := by
  induction l, hl using Nat.le_induction with
  | base => simpa only [show f + 5 - 2 = f + 3 by omega] using hBase
  | succ l hld ih =>
    have hr := power_ratio_from_five hld hRatio
    have h1 : f + l - 2 + 1 = f + (l + 1) - 2 := by omega
    have h2 : f + l - 2 + 1 - (f - 1) = l := by omega
    have h3 : l + (f - 1) = f + l - 2 + 1 := by omega
    rw [h3, h1] at hr
    have he := Nat.choose_mul_succ_eq (f + l - 2) (f - 1)
    rw [h2] at he
    have hp : 0 < f + l - 2 + 1 := by omega
    have hi : l ^ m * (f + l - 2 + 1) <
        (f + l - 2).choose (f - 1) * (f + l - 2 + 1) :=
      Nat.mul_lt_mul_of_pos_right ih hp
    rw [mul_comm (l ^ m)] at hi
    rw [he, h1] at hi
    exact Nat.lt_of_mul_lt_mul_right (hr.trans_lt hi)


private def sievePrimeSet (m : ℕ) : Finset ℕ :=
  ([2, 3, 5, 7, 11, 13, 17, 19].take m).toFinset

private structure SieveSeed (f m : ℕ) : Prop where
  card_eq : (sievePrimeSet m).card = m
  width : 2 ≤ f
  cube : 3 ^ m < f * (f - 1)
  fifth : 5 ^ m < (f + 3).choose 4
  ratio : 5 * 6 ^ m ≤ (f - 1 + 5) * 5 ^ m


private theorem fifthCertificate {f m : ℕ} (h : 5 ^ m < f.ascFactorial 4 / (4 : ℕ).factorial) :
    5 ^ m < (f + 3).choose 4 := by
  rw [show f + 3 = f + 4 - 1 by omega, Nat.choose_eq_asc_factorial_div_factorial' f 4]
  exact h

private theorem sieveSeed2 : SieveSeed 4 2 := ⟨by decide, by decide, by decide, fifthCertificate (by decide), by decide⟩
private theorem sieveSeed3 : SieveSeed 6 3 := ⟨by decide, by decide, by decide, fifthCertificate (by decide), by decide⟩
private theorem sieveSeed4 : SieveSeed 10 4 := ⟨by decide, by decide, by decide, fifthCertificate (by decide), by decide⟩
private theorem sieveSeed5 : SieveSeed 17 5 := ⟨by decide, by decide, by decide, fifthCertificate (by decide), by decide⟩
private theorem sieveSeed6 : SieveSeed 28 6 := ⟨by decide, by decide, by decide, fifthCertificate (by decide), by decide⟩
private theorem sieveSeed7 : SieveSeed 48 7 := ⟨by decide, by decide, by decide, fifthCertificate (by decide), by decide⟩
private theorem sieveSeed8 : SieveSeed 82 8 := ⟨by decide, by decide, by decide, fifthCertificate (by decide), by decide⟩

private inductive SieveCover : ℕ → ℕ → Prop
  | done (a : ℕ) : SieveCover a a
  | more {a b c f m : ℕ} (seed : SieveSeed f m) (hab : a < b)
      (cover : f + sieveUpperCount (b - 1) (sievePrimeSet m) ≤ a)
      (rest : SieveCover b c) : SieveCover a c


private def avoidsDivisors (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 =>
    if n < d * d then true else decide (n % d ≠ 0) && avoidsDivisors n (d + 1) fuel

private theorem avoidsDivisors_eq_true (n d fuel : ℕ) :
    avoidsDivisors n d fuel = true ↔
      ∀ q, d ≤ q → q < d + fuel → q * q ≤ n → ¬q ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [avoidsDivisors, Nat.add_zero, true_iff]
    omega
  | succ fuel ih =>
    rw [avoidsDivisors]
    split
    next h =>
      simp only [true_iff]
      intro q hd _ hq
      have hmul := Nat.mul_le_mul hd hd
      omega
    next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih, Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨hfirst, hrest⟩ q hd hq hqn
        by_cases heq : q = d
        · simpa only [heq] using hfirst
        · exact hrest q (by omega) (by omega) hqn
      · intro htrial
        exact ⟨htrial d le_rfl (by omega) (by omega), fun q hq hupper hqn =>
          htrial q (by omega) (by omega) hqn⟩

def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && avoidsDivisors p 2 p

theorem primeTest_eq_true {p : ℕ} : primeTest p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, avoidsDivisors_eq_true, Nat.le_sqrt]
  apply and_congr_right'
  constructor
  · intro h q hq hqp
    have hle := Nat.le_mul_self q
    exact h q hq (by omega) hqp
  · intro h q hq _ hqp
    exact h q hq hqp

set_option maxRecDepth 4096 in
private def sievePrimeList : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
    41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
    367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
    439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
    599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
    751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
    829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911,
    919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997
  ]

set_option maxRecDepth 4096 in
private def sievePrimeTable : Finset ℕ := ⟨sievePrimeList, by decide +kernel⟩

set_option maxRecDepth 8192 in
private theorem sievePrimeList_eq : ((List.range 1001).filter primeTest) = sievePrimeList := by
  decide +kernel

private theorem sievePrimeTable_eq : (range 1001).filter Nat.Prime = sievePrimeTable := by
  ext p
  change p ∈ (range 1001).filter Nat.Prime ↔ p ∈ (sievePrimeList : Multiset ℕ)
  rw [Multiset.mem_coe, ← sievePrimeList_eq]
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_filter, List.mem_range, primeTest_eq_true]

private theorem sieveUpperCount_use_table {k : ℕ} (hk : k ≤ 1001) (P : Finset ℕ) :
    sieveUpperCount k P = ∑ p ∈ (sievePrimeTable.filter (· < k)) \ P, (k / p + 1) := by
  have h : (range k).filter Nat.Prime = sievePrimeTable.filter (· < k) := by
    rw [← sievePrimeTable_eq]
    ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hpk, hp⟩
      exact ⟨⟨hpk.trans_le hk, hp⟩, hpk⟩
    · rintro ⟨⟨_, hp⟩, hpk⟩
      exact ⟨hpk, hp⟩
  simp only [sieveUpperCount, unretainedPrimes, h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem sieveCover_to_thousand : SieveCover 6 1001 := by
  refine .more (b := 8) sieveSeed2 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 12) sieveSeed3 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 14) sieveSeed2 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 18) sieveSeed3 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 22) sieveSeed3 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 30) sieveSeed4 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 38) sieveSeed3 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 48) sieveSeed4 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 60) sieveSeed4 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 74) sieveSeed4 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 90) sieveSeed5 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 108) sieveSeed5 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 130) sieveSeed5 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 155) sieveSeed6 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 184) sieveSeed6 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 217) sieveSeed6 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 254) sieveSeed6 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 294) sieveSeed6 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 338) sieveSeed6 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 387) sieveSeed7 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 438) sieveSeed7 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 493) sieveSeed7 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 554) sieveSeed7 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 618) sieveSeed7 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 684) sieveSeed8 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 758) sieveSeed8 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 834) sieveSeed8 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 915) sieveSeed8 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 998) sieveSeed8 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  refine .more (b := 1001) sieveSeed6 (by decide) (by rw [sieveUpperCount_use_table (by decide)]; decide) ?_
  exact .done _

private theorem sieveCover_point {a b : ℕ} (h : SieveCover a b) :
    ∀ k, a ≤ k → k < b →
      ∃ f m, SieveSeed f m ∧ f + sieveUpperCount k (sievePrimeSet m) ≤ k := by
  induction h with
  | done a => intro k hlo hhi; omega
  | @more a b c f m hseed hab hv hrest ih =>
    intro k hk hc
    by_cases hkb : b ≤ k
    · exact ih k hkb hc
    · refine ⟨f, m, hseed, (Nat.add_le_add_left ?_ _).trans (hv.trans hk)⟩
      exact sieveUpperCount_mono (sievePrimeSet m) (by omega)

theorem width_up_to_thousand_for_exponent_three_or_five_le {n k l : ℕ}
    (hk : 6 ≤ k) (hK : k ≤ 1000) (hl : l = 3 ∨ 5 ≤ l)
    (hend : ErdosSelfridge.firstPrimeAtLeast k ≤ n + k) :
    ∃ p, k ≤ p ∧ p.Prime ∧
      ¬ (l ∣ Nat.factorization (∏ j ∈ Icc (n + 1) (n + k), j) p) := by
  have hl3 : 3 ≤ l := by omega
  by_cases hn : n ≤ k
  · exact short_interval k l n (by omega) (by omega) hend hn
  by_contra! hf
  obtain ⟨i, hi, p, hpk, hp, hd⟩ := SylvesterSchur.exists_large_prime
    (show k < n + 1 by omega) (show 0 < k by omega)
  have hi' := mem_range.mp hi
  have hm : (n + 1) + i ∈ Icc (n + 1) (n + k) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hgt := modulus_growth_of_large_prime (by omega) (by omega : 2 ≤ l) hpk hp hm hd (hf p hpk.le hp)
  obtain ⟨f, m, seed, hkf⟩ := sieveCover_point sieveCover_to_thousand k hk (by omega)
  obtain ⟨S, hSI, hsize, hs⟩ := small_prime_sieve (sievePrimeSet m) hf
  have hfs : f ≤ S.card := by omega
  rcases hl with rfl | hl
  · have h := ordered_pair_counting_obstruction (by omega) (by decide) hgt S (sievePrimeSet m) hSI hs
    rw [seed.card_eq] at h
    exact (not_lt_of_ge ((Nat.mul_le_mul hfs (Nat.sub_le_sub_right hfs 1)).trans h)) seed.cube
  · have h := counting_obstruction (by omega) hgt (r := l - 1)
      (by omega) (by omega) S (sievePrimeSet m) hSI hs
    rw [seed.card_eq] at h
    have hchoose := Nat.choose_le_choose (l - 1) (show f + (l - 1) - 1 ≤ S.card + (l - 1) - 1 by omega)
    have hs' : f + l - 2 - (f - 1) = l - 1 := by have := seed.width; omega
    have ht : f - 1 ≤ f + l - 2 := by omega
    have heq := Nat.choose_symm ht
    rw [hs'] at heq
    rw [show f + (l - 1) - 1 = f + l - 2 by omega, heq] at hchoose
    have hBase : 5 ^ m < (f + 3).choose (f - 1) := by
      have hs := Nat.choose_symm (by omega : f - 1 ≤ f + 3)
      rw [show f + 3 - (f - 1) = 4 by have := seed.width; omega] at hs
      exact hs ▸ seed.fifth
    exact (not_lt_of_ge (hchoose.trans h))
      (choose_gt_pow_from_five seed.width hl hBase seed.ratio)


private def optionalValuation {Q : Finset ℕ} (t : Option Q) (p : Q) : ℕ :=
  if t = some p then 1 else 0

private theorem sparsePrimeTailTag (S Q : Finset ℕ)
    (hS : ∀ j ∈ S, j ≠ 0) (hQ : ∀ p ∈ Q, p.Prime)
    (hPair : ∀ j ∈ S, ∀ p ∈ Q, ∀ q ∈ Q, ¬ (p * q ∣ j)) :
    ∃ tag : S → Option Q,
      ∀ (j : S) (p : Q), (j.val).factorization p = optionalValuation (tag j) p := by
  classical
  have hex (j : S) : ∃ t : Option Q,
      ∀ p : Q, j.val.factorization p = optionalValuation t p := by
    by_cases h : ∃ q : Q, (q : ℕ) ∣ j.val
    · obtain ⟨q, hq⟩ := h
      refine ⟨some q, ?_⟩
      intro p
      by_cases hpq : q = p
      · subst p
        simp [optionalValuation]
        have h1 := (hQ q q.property).factorization_pos_of_dvd (hS j j.property) hq
        have h2 : ¬ 2 ≤ j.val.factorization q := by
          intro h
          exact hPair j j.property q q.property q q.property
            (by simpa only [pow_two] using
              ((hQ q q.property).pow_dvd_iff_le_factorization (hS j j.property)).2 h)
        omega
      · have hqd : ¬ (p : ℕ) ∣ j.val := by
          intro hd
          have hne : (q : ℕ) ≠ (p : ℕ) := fun e => hpq (Subtype.ext e)
          have hcop := (Nat.coprime_primes (hQ q q.property) (hQ p p.property)).2 hne
          exact hPair j j.property q q.property p p.property (hcop.mul_dvd_of_dvd_of_dvd hq hd)
        rw [Nat.factorization_eq_zero_of_not_dvd hqd, optionalValuation]
        simp [hpq]
    · refine ⟨none, ?_⟩
      intro p
      have hd : ¬ (p : ℕ) ∣ j.val := fun hp => h ⟨p, hp⟩
      simp [optionalValuation, Nat.factorization_eq_zero_of_not_dvd hd]
  choose t ht using hex
  exact ⟨t, ht⟩

private theorem factorization_multiset_map_prod {α : Type*} (M : Multiset α)
    (f : α → ℕ) (p : ℕ) (h0 : ∀ a ∈ M, f a ≠ 0) :
    (M.map f).prod.factorization p = (M.map (fun a => (f a).factorization p)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have hM0 : (M.map f).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro hz
      obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp hz
      exact h0 x (Multiset.mem_cons_of_mem hx) hx0
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [Nat.factorization_mul (h0 a (Multiset.mem_cons_self _ _)) hM0, Finsupp.add_apply,
      ih (fun b hb => h0 b (Multiset.mem_cons_of_mem hb))]

theorem counting_obstruction_with_sparse_tail {n k l r : ℕ} (hk : 3 ≤ k) (hn : k ^ l < n)
    (hr : 0 < r) (hrl : r < l) (S P Q : Finset ℕ)
    (hSI : S ⊆ Icc (n + 1) (n + k))
    (hPQ : ∀ j ∈ S, ∀ p ∉ P ∪ Q, j.factorization p % l = 0)
    (hQ : ∀ p ∈ Q, p.Prime)
    (hPair : ∀ j ∈ S, ∀ p ∈ Q, ∀ q ∈ Q, ¬ (p * q ∣ j)) :
    (S.card + r - 1).choose r ≤ l ^ P.card * (Q.card + r).choose r := by
  classical
  have hS (j : ℕ) (hj : j ∈ S) : j ≠ 0 := by
    have := (mem_Icc.mp (hSI hj)).1
    omega
  obtain ⟨tag, htag⟩ := sparsePrimeTailTag S Q hS hQ hPair
  let T := Sym (↑S) r
  let product (z : T) := ((Sym.map (Subtype.val : (↑S) → ℕ) z : Sym ℕ r) : Multiset ℕ)
  have hprodMem (z : T) {j : ℕ} (hj : j ∈ product z) : j ∈ S := by
    change j ∈ (z : Multiset S).map Subtype.val at hj
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hj
    exact v.property
  let code (z : T) : (P → Fin l) × Sym (Option (↑Q)) r :=
    (fun p => ⟨(product z).prod.factorization p % l, Nat.mod_lt _ (by omega)⟩, Sym.map tag z)
  have htail (z : T) (p : Q) : (product z).prod.factorization p =
      (((Sym.map tag z : Sym (Option (↑Q)) r) : Multiset (Option (↑Q))).map
        (fun t => optionalValuation t p)).sum := by
    change (((z : Multiset S).map Subtype.val).prod).factorization p =
      (((z : Multiset S).map tag).map (fun t => optionalValuation t p)).sum
    have hp := factorization_multiset_map_prod (z : Multiset S) (fun j : S => j.val) p
      (fun j _ => hS j j.property)
    rw [hp, Multiset.map_map]
    simp only [Function.comp_def, htag]
  have hinj : Function.Injective code := by
    intro x y hxy
    have hEQ : product x = product y := by
      apply interval_products_residue_injective hk hn hr hrl _ _ Sym.card_coe Sym.card_coe
        (fun _ hj => hSI (hprodMem x hj)) (fun _ hj => hSI (hprodMem y hj))
      intro p
      by_cases hp : p ∈ P
      · exact congrArg Fin.val (congrFun (congrArg Prod.fst hxy) (⟨p, hp⟩ : P))
      by_cases hq : p ∈ Q
      · rw [htail x (⟨p, hq⟩ : Q), htail y (⟨p, hq⟩ : Q)]
        have htag' : Sym.map tag x = Sym.map tag y := congrArg Prod.snd hxy
        rw [htag']
      · have h0 (z : T) : (product z).prod.factorization p % l = 0 :=
          multiset_factorization_mod_eq_zero l p (product z)
            (fun j hj => hS j (hprodMem z hj))
            (fun j hj => hPQ j (hprodMem z hj) p (by simp [hp, hq]))
        rw [h0 x, h0 y]
    apply Sym.map_injective Subtype.val_injective r
    exact Subtype.ext hEQ
  have h := Fintype.card_le_of_injective code hinj
  have he : Q.card + 1 + r - 1 = Q.card + r := by omega
  simpa [T, Sym.card_sym_eq_choose, Fintype.card_fun, he] using h


theorem factorial_factorization_of_lt_sq {n p : ℕ} (hp : p.Prime)
    (hn : n < p^2) : n.factorial.factorization p = n/p := by
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by decide) hn
  rw [Nat.factorization_factorial hp hlog, show Ico 1 2 = {1} by decide, sum_singleton, pow_one]

private theorem prime_dvd_sixth_block_multinomial {m p : ℕ} (hm : 4 ≤ m)
    (hp : p.Prime) (hmp : m < p) (hpm : p ≤ 6*m) :
    p ∣ (6*m).choose (3*m) * (3*m).choose m := by
  let A := (6*m).choose (3*m)
  let B := (3*m).choose m
  have hAn : A ≠ 0 := Nat.choose_ne_zero (by omega)
  have hBn : B ≠ 0 := Nat.choose_ne_zero (by omega)
  have hA : A * (3*m).factorial * (3*m).factorial = (6*m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 6*m) (k := 3*m) (by omega)
    simpa only [A, show 6*m-3*m = 3*m by omega] using h
  have hB : B * m.factorial * (2*m).factorial = (3*m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 3*m) (k := m) (by omega)
    simpa only [B, show 3*m-m = 2*m by omega] using h
  have he : A*B * (3*m).factorial * (2*m).factorial * m.factorial = (6*m).factorial := calc
    A*B * (3*m).factorial * (2*m).factorial * m.factorial =
      A * (3*m).factorial * (B * m.factorial * (2*m).factorial) := by ac_rfl
    _ = (6*m).factorial := by rw [hB, hA]
  have hp2 : 6*m < p^2 := by
    have h := Nat.pow_le_pow_left (by omega : m+1 ≤ p) 2
    nlinarith only [h, show 16 ≤ m^2 by
      exact Nat.pow_le_pow_left hm 2, show 0 ≤ (m-4)^2 by positivity, hm]
  have hfac := congrArg (fun a : ℕ => a.factorization p) he
  rw [Nat.factorization_mul (by positivity : (A*B*(3*m).factorial*(2*m).factorial) ≠ 0)
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul (by positivity : (A*B*(3*m).factorial) ≠ 0) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (mul_ne_zero hAn hBn) (Nat.factorial_ne_zero _)] at hfac
  simp only [Finsupp.add_apply] at hfac
  rw [factorial_factorization_of_lt_sq hp hp2,
    factorial_factorization_of_lt_sq hp (show 3*m < p^2 by omega),
    factorial_factorization_of_lt_sq hp (show 2*m < p^2 by omega),
    factorial_factorization_of_lt_sq hp (show m < p^2 by omega),
    Nat.div_eq_of_lt hmp] at hfac
  have hD (j a : ℕ) (hja : 6*m/j = a) : (6*m)/p/j = a/p := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm p j, ← Nat.div_div_eq_div_mul, hja]
  rw [← hD 2 (3*m) (by omega), ← hD 3 (2*m) (by omega)] at hfac
  have hLo : 1 ≤ (6*m)/p := (Nat.one_le_div_iff hp.pos).mpr hpm
  have hHi : (6*m)/p < 6 := (Nat.div_lt_iff_lt_mul hp.pos).mpr
    (Nat.mul_lt_mul_of_pos_left hmp (by decide))
  have hf : 0 < (A*B).factorization p := by omega
  exact Nat.dvd_of_mem_primeFactors (by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact hf.ne' : p ∈ (A*B).primeFactors)

private theorem primorial_sixth_le (m : ℕ) (hm : 4 ≤ m) :
    primorial (6*m) ≤ primorial m * 432^m := by
  have hC : (3*m).choose m * 4^m ≤ 27^m := by
    have hs := Finset.single_le_sum (s := range (3*m+1))
      (f := fun j => (1:ℕ)^j * 2^(3*m-j) * (3*m).choose j)
      (fun _ _ => Nat.zero_le _) (a := m) (mem_range.mpr (by omega))
    have ha : (3:ℕ)^(3*m) =
        ∑ j ∈ range (3*m+1), (1:ℕ)^j*2^(3*m-j)*(3*m).choose j := by
      simpa only [show (1:ℕ)+2=3 by decide, Nat.cast_id] using (add_pow (1:ℕ) 2 (3*m))
    rw [← ha] at hs
    simp only [one_pow, one_mul, show 3*m-m = 2*m by omega, pow_mul 2 2,
      show (2:ℕ)^2=4 by decide, pow_mul 3 3, show (3:ℕ)^3=27 by decide] at hs
    simpa only [Nat.mul_comm] using hs
  have hcbin : (6*m).choose (3*m) ≤ 64^m := by
    have h := Nat.centralBinom_le_four_pow (3*m)
    simpa only [Nat.centralBinom, show 2*(3*m)=6*m by ring, pow_mul 4 3,
      show (4:ℕ)^3=64 by decide] using h
  have hbound : (6*m).choose (3*m) * (3*m).choose m ≤ 432^m := calc
    (6*m).choose (3*m) * (3*m).choose m ≤ 64^m * (3*m).choose m :=
      Nat.mul_le_mul_right _ hcbin
    _ = 16^m * ((3*m).choose m * 4^m) := by
      rw [show (64:ℕ)=16*4 by decide, mul_pow]
      ac_rfl
    _ ≤ 16^m * 27^m := Nat.mul_le_mul_left _ hC
    _ = 432^m := by rw [← mul_pow]; rfl
  have hdiv : primorial (6*m) ∣ primorial m * ((6*m).choose (3*m) * (3*m).choose m) := by
    rw [show 6*m = m+(5*m) by omega, primorial_add]
    apply Nat.mul_dvd_mul_left
    refine prod_primes_dvd _ (fun _ h => (mem_filter.mp h).2.prime) ?_
    intro p hp
    obtain ⟨hpI,hpP⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hpI
    simpa only [show m+5*m=6*m by omega] using
      prime_dvd_sixth_block_multinomial hm hpP (by omega) (by omega)
  have hpos := mul_pos (primorial_pos m)
    (mul_pos (Nat.choose_pos (show 3*m ≤ 6*m by omega)) (Nat.choose_pos (show m ≤ 3*m by omega)))
  exact (Nat.le_of_dvd hpos hdiv).trans (Nat.mul_le_mul_left _ hbound)

private def PrimorialCertificate (a : ℕ) : List ℕ → Prop
  | [] => 300 ≤ a
  | b::l => 2^b*primorial b ≤ 7^a ∧ PrimorialCertificate (b+1) l

private theorem primorial_cert_lookup (l : List ℕ) {a n : ℕ}
    (han : a ≤ n) (hn : n < 300) (hl : PrimorialCertificate a l) :
    2^n*primorial n ≤ 7^n := by
  induction l generalizing a with
  | nil =>
    change 300 ≤ a at hl
    omega
  | cons b l ih =>
    rcases hl with ⟨hb,hl⟩
    by_cases hnb : n ≤ b
    · exact le_trans (Nat.mul_le_mul (pow_right_mono₀ (by decide) hnb) (primorial_mono hnb))
        (hb.trans (pow_right_mono₀ (by decide) han))
    · exact ih (by omega) hl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primorial_certificate :
    PrimorialCertificate 0 [0, 1, 3, 6, 10, 16, 22, 30, 40, 52, 66, 82, 102, 127, 156, 191, 232, 278, 299] := by
  simp only [PrimorialCertificate]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem primorial_rounding_bound (m : ℕ) (hm : 50 ≤ m) :
    96768^m*7^5 ≤ 7^(6*m) := by
  have h0 : 96768^50*7^5 ≤ (7:ℕ)^(6*50) := by decide +kernel
  let r := m-50
  have he : 50+r=m := by dsimp [r]; omega
  calc
    96768^m*7^5 = (96768^50*7^5)*96768^r := by
      conv_lhs => lhs; rw [← he, pow_add]
      simp only [Nat.mul_assoc, Nat.mul_comm]
    _ ≤ 7^(6*50)*(7^6)^r := Nat.mul_le_mul h0 (Nat.pow_le_pow_left (by decide) _)
    _ = 7^(6*m) := by rw [← pow_mul, ← pow_add, ← he, mul_add]

/-- The product of the primes up to n is at most (7/2)^n. -/
theorem primorial_le_seven_halves_pow (n : ℕ) : 2^n*primorial n ≤ 7^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 300
    · exact primorial_cert_lookup _ (Nat.zero_le _) hn primorial_certificate
    let m := (n+5)/6
    have hm : 50 ≤ m := by dsimp [m]; omega
    have hmn : m < n := by dsimp [m]; omega
    have hn6 : n ≤ 6*m := by dsimp [m]; omega
    have hshift : 6*m-n ≤ 5 := by dsimp [m]; omega
    have hbound := primorial_sixth_le m (by omega)
    have hC : 96768^m ≤ 7^n := by
      refine (Nat.le_of_mul_le_mul_right ?_ (show 0 < (7:ℕ)^(6*m-n) by positivity))
      calc
        96768^m*7^(6*m-n) ≤ 96768^m*7^5 :=
          Nat.mul_le_mul_left _ (pow_right_mono₀ (by decide) hshift)
        _ ≤ 7^(6*m) := primorial_rounding_bound m hm
        _ = 7^n*7^(6*m-n) := by rw [← pow_add, Nat.add_sub_of_le hn6]
    calc
      2^n*primorial n ≤ 2^(6*m)*primorial (6*m) :=
        Nat.mul_le_mul (pow_right_mono₀ (by decide) hn6) (primorial_mono hn6)
      _ ≤ 2^(6*m)*(primorial m*432^m) := Nat.mul_le_mul_left _ hbound
      _ = (2^5*432)^m*(2^m*primorial m) := by
        rw [show 6*m=5*m+m by omega, pow_add, pow_mul, mul_pow]
        ac_rfl
      _ ≤ (2^5*432)^m*7^m := Nat.mul_le_mul_left _ (ih m hmn)
      _ = 96768^m := by rw [← mul_pow]; rfl
      _ ≤ 7^n := hC

private theorem intervalMultipleCount_eq_sub (n k d : ℕ) :
    intervalMultipleCount n k d = (n+k)/d - n/d := by
  have h : (Icc (n+1) (n+k)).filter (d ∣ ·) =
      ((Ioc 0 (n+k)).filter (d ∣ ·)) \ ((Ioc 0 n).filter (d ∣ ·)) := by
    ext j
    simp only [mem_filter, mem_sdiff, mem_Icc, mem_Ioc]
    omega
  unfold intervalMultipleCount
  rw [h, card_sdiff_of_subset, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]
  intro j hj
  simp only [mem_filter, mem_Ioc] at hj ⊢
  omega

private theorem intervalMultipleCount_ceiling (n k d : ℕ) (hk : 0 < k) (hd : 0 < d) :
    intervalMultipleCount n k d ≤ (k-1)/d+1 := by
  rw [intervalMultipleCount_eq_sub]
  have h : n+k = (n % d+k)+d*(n/d) := by
    have hmod := Nat.div_add_mod n d
    omega
  nth_rw 1 [h]
  rw [Nat.add_mul_div_left _ _ hd, Nat.add_sub_cancel]
  have hlt := Nat.mod_lt n hd
  calc
    (n % d+k)/d ≤ ((k-1)+d)/d := Nat.div_le_div_right (by omega)
    _ = (k-1)/d+1 := by
      conv_lhs => lhs; rw [← Nat.mul_one d]
      rw [Nat.add_mul_div_left _ _ hd]

private theorem square_kernel_squarefree {j : ℕ} (hj : j ≠ 0) :
    Squarefree (powerFreePart 2 j) :=
  Nat.squarefree_of_factorization_le_one (powerFreePart_nonzero hj) fun p => by
    rw [powerFreePart_factorization]
    omega

private theorem square_kernel_primes_of_failure {n k j : ℕ}
    (hf : ∀ p, k ≤ p → p.Prime →
      2 ∣ (∏ i ∈ Icc (n+1) (n+k), i).factorization p)
    (hj : j ∈ Icc (n+1) (n+k)) :
    ∀ p ∈ (powerFreePart 2 j).primeFactors, p < k := by
  intro p hp
  by_contra! hpk
  have hz := powerFreePart_of_failed_large_prime n k 2 hf hj hpk
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact hp hz

private theorem count_small_square_kernels {n k m : ℕ} (hk : 3 ≤ k) (hn : k^2 < n)
    (T : Finset ℕ) (hTI : T ⊆ Icc (n+1) (n+k))
    (hs : ∀ j ∈ T, ∀ p ∈ (powerFreePart 2 j).primeFactors, p ≤ m) :
    T.card ≤ 2^(Nat.primesLE m).card := by
  let A := (Nat.primesLE m).powerset
  let f (j : T) : A :=
    ⟨(powerFreePart 2 j.val).primeFactors, Finset.mem_powerset.mpr (fun p hp =>
      Nat.mem_primesLE.mpr ⟨hs j.val j.property p hp, Nat.prime_of_mem_primeFactors hp⟩)⟩
  have hInj := powerFreePart_injOn_interval hk (by decide : 2 ≤ 2) hn T hTI
  have hF : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply hInj a.property b.property
    have h0 (x : T) : x.val ≠ 0 := by have := (mem_Icc.mp (hTI x.property)).1; omega
    have hpa := Nat.prod_primeFactors_of_squarefree (square_kernel_squarefree (h0 a))
    have hpb := Nat.prod_primeFactors_of_squarefree (square_kernel_squarefree (h0 b))
    have hEq : (powerFreePart 2 a.val).primeFactors = (powerFreePart 2 b.val).primeFactors :=
      congrArg Subtype.val he
    rw [hEq, hpb] at hpa
    exact hpa.symm
  have h := Fintype.card_le_of_injective f hF
  simpa only [A, Fintype.card_coe, Finset.card_powerset] using h

private def supportPrimesBetween (k m : ℕ) : Finset ℕ :=
  (range k).filter (fun p => m < p ∧ p.Prime)

private def squareKernelCap (k m : ℕ) : ℕ :=
  2^(Nat.primesLE m).card + ∑ p ∈ supportPrimesBetween k m, ((k-1)/p+1)

private theorem squareKernelCap_use_table {k m : ℕ} (hk : k ≤ 1001) (hm : m < 1001) :
    squareKernelCap k m =
      2^(sievePrimeTable.filter (· ≤ m)).card +
        ∑ p ∈ sievePrimeTable.filter (fun p => m < p ∧ p < k), ((k-1)/p+1) := by
  have hM : Nat.primesLE m = sievePrimeTable.filter (· ≤ m) := by
    rw [← sievePrimeTable_eq]
    ext p
    simp only [Nat.mem_primesLE, mem_filter, mem_range]
    constructor
    · rintro ⟨hpm, hp⟩
      exact ⟨⟨hpm.trans_lt hm, hp⟩, hpm⟩
    · rintro ⟨⟨_, hp⟩, hpm⟩
      exact ⟨hpm, hp⟩
  have hK : supportPrimesBetween k m = sievePrimeTable.filter (fun p => m < p ∧ p < k) := by
    rw [supportPrimesBetween, ← sievePrimeTable_eq]
    ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hpk, hmp, hp⟩
      exact ⟨⟨hpk.trans_le hk, hp⟩, hmp, hpk⟩
    · rintro ⟨⟨_, hp⟩, hmp, hpk⟩
      exact ⟨hpk, hmp, hp⟩
  rw [squareKernelCap, hM, hK]

private theorem squareKernelCap_monotone (m : ℕ) : Monotone (fun k => squareKernelCap k m) := by
  intro a b hab
  unfold squareKernelCap
  apply Nat.add_le_add_left
  have hsub : supportPrimesBetween a m ⊆ supportPrimesBetween b m :=
    Finset.filter_subset_filter _ (range_mono hab)
  apply (sum_le_sum fun p _ => Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right hab 1)) _).trans
  exact sum_le_sum_of_subset hsub

private theorem square_kernel_count_cap_of_failure {n k m : ℕ} (hk : 3 ≤ k) (hn : k^2 < n)
    (hf : ∀ p, k ≤ p → p.Prime →
      2 ∣ (∏ j ∈ Icc (n+1) (n+k), j).factorization p) :
    k ≤ squareKernelCap k m := by
  classical
  let I := Icc (n+1) (n+k)
  let P := supportPrimesBetween k m
  let D := P.biUnion (fun p => I.filter (p ∣ ·))
  let T := I \ D
  have hDI : D ⊆ I := by
    intro j hj
    obtain ⟨p, hp, hjp⟩ := Finset.mem_biUnion.mp hj
    exact (mem_filter.mp hjp).1
  have hTI : T ⊆ I := sdiff_subset
  have hD : D.card ≤ ∑ p ∈ P, ((k-1)/p+1) := by
    apply Finset.card_biUnion_le.trans
    refine sum_le_sum fun p hp => intervalMultipleCount_ceiling n k p (by omega) ?_
    exact ((mem_filter.mp hp).2.2).pos
  have hT : T.card ≤ 2^(Nat.primesLE m).card := by
    apply count_small_square_kernels hk hn T hTI
    intro j hj p hp
    by_contra! hmp
    have hij := hTI hj
    have hpk := square_kernel_primes_of_failure hf hij p hp
    have hpP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr hpk, hmp, Nat.prime_of_mem_primeFactors hp⟩
    have hjD : j ∈ D := Finset.mem_biUnion.mpr
      ⟨p, hpP, mem_filter.mpr ⟨hij, (Nat.dvd_of_mem_primeFactors hp).trans (powerFreePart_dvd 2 j)⟩⟩
    exact (mem_sdiff.mp hj).2 hjD
  have hcard : I.card = k := by simp [I, Nat.card_Icc]
  have hall : T.card = k-D.card := by
    rw [show T = I\D from rfl, card_sdiff_of_subset hDI, hcard]
  have hd : D.card ≤ k := (card_le_card hDI).trans_eq hcard
  unfold squareKernelCap
  change k ≤ 2^(Nat.primesLE m).card + ∑ p ∈ P, ((k-1)/p+1)
  omega

private def SquareWidthCertificate (a : ℕ) : List (ℕ × ℕ) → Prop
  | [] => 824 ≤ a
  | (b,m)::l => squareKernelCap b m < a ∧ SquareWidthCertificate (b+1) l

private theorem small_square_width_cert_lookup (l : List (ℕ × ℕ)) {a k : ℕ}
    (hk : k < 824) (hak : a ≤ k) (hl : SquareWidthCertificate a l) :
    ∃ m, squareKernelCap k m < k := by
  induction l generalizing a with
  | nil =>
    change 824 ≤ a at hl
    omega
  | cons z l ih =>
    obtain ⟨b,m⟩ := z
    rcases hl with ⟨hb, hs⟩
    by_cases hkb : k ≤ b
    · exact ⟨m, (squareKernelCap_monotone m hkb).trans_lt (hb.trans_le hak)⟩
    · exact ih (by omega) hs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem small_square_width_cert :
    SquareWidthCertificate 9
    [(10, 3), (11, 3), (13, 3), (14, 3), (15, 3), (17, 3), (19, 3), (20, 3),
     (22, 5), (23, 5), (26, 5), (29, 5), (33, 5), (37, 5), (41, 5), (44, 5),
     (47, 5), (52, 5), (56, 5), (61, 7), (67, 7), (73, 7), (79, 7), (87, 7),
     (95, 7), (103, 7), (111, 7), (119, 7), (130, 7), (139, 7), (149, 7), (158, 7),
     (167, 7), (176, 7), (186, 11), (197, 11), (208, 11), (221, 11), (233, 11), (246, 11),
     (259, 11), (271, 11), (283, 11), (295, 11), (307, 11), (318, 11), (331, 11), (344, 11),
     (356, 11), (368, 11), (379, 11), (390, 11), (401, 11), (411, 11), (416, 11), (426, 13),
     (436, 13), (445, 13), (456, 13), (465, 13), (474, 13), (483, 13), (493, 13), (503, 13),
     (514, 13), (524, 13), (535, 13), (547, 13), (558, 13), (569, 13), (580, 13), (591, 13),
     (601, 13), (611, 13), (619, 13), (629, 13), (639, 13), (647, 13), (655, 13), (662, 13),
     (668, 13), (674, 13), (681, 13), (688, 13), (695, 13), (701, 13), (708, 13), (713, 13),
     (719, 13), (725, 13), (732, 13), (739, 13), (744, 13), (749, 13), (754, 13), (759, 13),
     (763, 13), (767, 13), (772, 13), (776, 13), (779, 13), (782, 13), (786, 13), (789, 13),
     (793, 13), (797, 13), (799, 13), (802, 13), (805, 13), (808, 13), (811, 13), (813, 13),
     (815, 13), (817, 13), (818, 13), (820, 13), (821, 13), (822, 13), (823, 13)] := by
  simp only [SquareWidthCertificate]
  repeat' apply And.intro
  all_goals first | (rw [squareKernelCap_use_table (by decide) (by decide)]; decide +kernel) | decide

theorem square_prime_obstruction_small_generic {n k : ℕ} (hk : 9 ≤ k) (hk' : k < 824)
    (hn : k^2 < n) :
    ∃ p, k ≤ p ∧ p.Prime ∧
      ¬ (2 ∣ (∏ j ∈ Icc (n+1) (n+k), j).factorization p) := by
  by_contra! hf
  obtain ⟨m, hm⟩ := small_square_width_cert_lookup _ hk' hk small_square_width_cert
  exact (not_lt_of_ge (square_kernel_count_cap_of_failure (by omega) hn hf)) hm

private def cleanSquareOffsets (n k : ℕ) : Finset ℕ :=
  (Icc 1 k).filter (fun i => ¬ 5 ∣ n+i ∧ (k = 6 ∨ ¬ 7 ∣ n+i))

private theorem cleanSquareOffsets_mod (n k : ℕ) :
    cleanSquareOffsets (n % 35) k = cleanSquareOffsets n k := by
  have h (p i : ℕ) (hp : p ∣ 35) : p ∣ n % 35+i ↔ p ∣ n+i := by
    have hmod : n % 35 ≡ n [MOD 35] := Nat.mod_modEq n 35
    exact ((hmod.of_dvd hp).add_right i).dvd_iff (dvd_refl p)
  ext i
  simp only [cleanSquareOffsets, mem_filter, h 5 i (by decide), h 7 i (by decide)]

set_option maxRecDepth 10000 in
private theorem cleanSquareOffsets_cert : ∀ r : Fin 35,
    (5 ≤ (cleanSquareOffsets r 6).card ∨ Icc 2 5 ⊆ cleanSquareOffsets r 6) ∧
    (5 ≤ (cleanSquareOffsets r 8).card ∨ Icc 3 6 ⊆ cleanSquareOffsets r 8) := by decide

private theorem cleanSquareOffset_support {n k i : ℕ} (hk : k = 6 ∨ k = 8)
    (hf : ∀ p, k ≤ p → p.Prime →
      2 ∣ (∏ j ∈ Icc (n+1) (n+k), j).factorization p)
    (hi : i ∈ cleanSquareOffsets n k) :
    ∀ p ∈ (powerFreePart 2 (n+i)).primeFactors, p ≤ 3 := by
  intro p hp
  have hi' := mem_filter.mp hi
  have hiI := mem_Icc.mp hi'.1
  have hnI : n+i ∈ Icc (n+1) (n+k) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hpk := square_kernel_primes_of_failure hf hnI p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hd := (Nat.dvd_of_mem_primeFactors hp).trans (powerFreePart_dvd 2 (n+i))
  by_contra! hbig
  have hRange : p = 5 ∨ p = 7 := by
    have hp8 : p < 8 := by omega
    interval_cases p <;> norm_num at hprime <;> decide
  rcases hRange with rfl | rfl
  · exact hi'.2.1 hd
  · rcases hi'.2.2 with h6 | h7
    · omega
    · exact h7 hd

private theorem four_consecutive_kernels_cannot_all_be_small {n k d : ℕ}
    (hk : 3 ≤ k) (hn : k^2 < n) (hd : d+4 ≤ k)
    (hSup : ∀ j ∈ Icc (n+d+1) (n+d+4),
      ∀ p ∈ (powerFreePart 2 j).primeFactors, p ≤ 3) : False := by
  classical
  let J := Icc (n+d+1) (n+d+4)
  let A : Finset ℕ := {1,2,3,6}
  have hJ : J ⊆ Icc (n+1) (n+k) := by
    intro j hj
    have hm := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hInj := powerFreePart_injOn_interval hk (by decide : 2 ≤ 2) hn J hJ
  have hin : J.image (powerFreePart 2) ⊆ A := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have h0 : j ≠ 0 := by have := (mem_Icc.mp (hJ hj)).1; omega
    have hK := Nat.prod_primeFactors_of_squarefree (square_kernel_squarefree h0)
    have hsub : (powerFreePart 2 j).primeFactors ⊆ ({2,3} : Finset ℕ) := by
      intro p hp
      have h := hSup j hj p hp
      have hh := (Nat.prime_of_mem_primeFactors hp).two_le
      simp only [mem_insert, mem_singleton]
      omega
    let S := ({2,3} : Finset ℕ).powerset.image (fun s => ∏ p ∈ s, p)
    have hm : powerFreePart 2 j ∈ S :=
      mem_image.mpr ⟨_, Finset.mem_powerset.mpr hsub, hK⟩
    exact (show S = A by decide) ▸ hm
  have hcard : J.card = 4 := by simp [J, Nat.card_Icc] 
  have hEq : J.image (powerFreePart 2) = A := by
    apply Finset.eq_of_subset_of_card_le hin
    rw [Finset.card_image_of_injOn hInj, hcard]
    decide
  have hprod : ∏ j ∈ J, powerFreePart 2 j = (6 : ℕ)^2 := by
    calc
      (∏ j ∈ J, powerFreePart 2 j) = ∏ j ∈ J.image (powerFreePart 2), j := by rw [prod_image hInj]
      _ = (6 : ℕ)^2 := by rw [hEq]; decide
  apply not_square_four_factors (n+d) (6*∏ j ∈ J, powerRoot 2 j)
  change ∏ j ∈ J, j = _
  calc
    ∏ j ∈ J, j = ∏ j ∈ J, (powerFreePart 2 j * (powerRoot 2 j)^2) := by
      apply prod_congr rfl
      intro j hj
      exact (powerFreePart_mul_powerRoot 2 j (by have := (mem_Icc.mp (hJ hj)).1; omega)).symm
    _ = _ := by rw [Finset.prod_mul_distrib, hprod, Finset.prod_pow, mul_pow]

private theorem square_failure_impossible_6_8 {n k : ℕ} (hk : k = 6 ∨ k = 8)
    (hn : k^2 < n) (hf : ∀ p, k ≤ p → p.Prime →
      2 ∣ (∏ j ∈ Icc (n+1) (n+k), j).factorization p) : False := by
  let S := (cleanSquareOffsets n k).image (fun i => n+i)
  have hclean : ∀ j ∈ S, ∀ p ∈ (powerFreePart 2 j).primeFactors, p ≤ 3 := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact cleanSquareOffset_support hk hf hi
  have hSI : S ⊆ Icc (n+1) (n+k) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hm := mem_Icc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hcount := count_small_square_kernels (by omega) hn S hSI hclean
  rw [show (Nat.primesLE 3).card = 2 by decide] at hcount
  norm_num at hcount
  rw [Finset.card_image_of_injective _ (fun i j hi => Nat.add_left_cancel hi)] at hcount
  have hr := cleanSquareOffsets_cert ⟨n % 35, Nat.mod_lt _ (by decide)⟩
  change (5 ≤ (cleanSquareOffsets (n % 35) 6).card ∨ Icc 2 5 ⊆ cleanSquareOffsets (n % 35) 6) ∧
    (5 ≤ (cleanSquareOffsets (n % 35) 8).card ∨ Icc 3 6 ⊆ cleanSquareOffsets (n % 35) 8) at hr
  rw [cleanSquareOffsets_mod, cleanSquareOffsets_mod] at hr
  have mid (d : ℕ) (hd : d+4 ≤ k) (hIn : Icc (d+1) (d+4) ⊆ cleanSquareOffsets n k) : False := by
    apply four_consecutive_kernels_cannot_all_be_small (by omega) hn hd
    intro j hj
    have hj' := mem_Icc.mp hj
    have hoff : j-n ∈ Icc (d+1) (d+4) := mem_Icc.mpr ⟨by omega, by omega⟩
    have he : n+(j-n)=j := by omega
    have HC := cleanSquareOffset_support hk hf (hIn hoff)
    rwa [he] at HC
  rcases hk with rfl | rfl
  · rcases hr.1 with h | h
    · omega
    · exact mid 1 (by decide) h
  · rcases hr.2 with h | h
    · omega
    · exact mid 2 (by decide) h

theorem square_prime_obstruction_bounded {n k : ℕ}
    (hk : 3 ≤ k) (hu : k < 824) (hend : ErdosSelfridge.firstPrimeAtLeast k ≤ n+k) :
    ∃ p, k ≤ p ∧ p.Prime ∧
      ¬ (2 ∣ (∏ j ∈ Icc (n+1) (n+k), j).factorization p) := by
  by_cases hsmall : k ≤ 5
  · interval_cases k
    · exact three_factors 2 n (by decide)
    · exact four_factors 2 n (by decide) hend
    · exact five_factors 2 n (by decide) hend
  by_cases hn : n ≤ k
  · exact short_interval k 2 n hk (by decide) hend hn
  by_contra! h
  obtain ⟨i, hi, p, hpk, hp, hd⟩ := SylvesterSchur.exists_large_prime (by omega : k < n+1)
    (by omega : 0 < k)
  have hi' := mem_range.mp hi
  have hm : (n+1)+i ∈ Icc (n+1) (n+k) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hg := modulus_growth_of_large_prime (by omega) (by decide : 2 ≤ 2) hpk hp hm hd
    (h p hpk.le hp)
  by_cases hbig : 9 ≤ k
  · obtain ⟨q,hq,hq',hqbad⟩ := square_prime_obstruction_small_generic hbig hu hg
    exact hqbad (h q hq hq')
  by_cases hmid : k = 7
  · subst k
    have hc := square_kernel_count_cap_of_failure (m := 3) (by decide) hg h
    have hh : squareKernelCap 7 3 < 7 := by decide
    omega
  exact square_failure_impossible_6_8 (by omega) hg h

private def squarePrimeProduct (e : ℕ → ℕ) : ℕ :=
  ∏ p ∈ squareSavingPrimes, p^(e p)

private theorem squarePrimeProduct_pos (e : ℕ → ℕ) : 0 < squarePrimeProduct e :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun _p hp => pow_ne_zero _ (squareSavingPrime hp).ne_zero)

private theorem squarePrimeProduct_factorization (e : ℕ → ℕ) (p : ℕ) :
    (squarePrimeProduct e).factorization p = if p ∈ squareSavingPrimes then e p else 0 := by
  classical
  unfold squarePrimeProduct
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (squareSavingPrime hq).ne_zero)]
  by_cases hp : p ∈ squareSavingPrimes
  · rw [if_pos hp]
    have h := sum_eq_single_of_mem p hp (f := fun q => (q^(e q)).factorization p)
      (fun q hq hqp => by rw [(squareSavingPrime hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm])
    rw [h, Nat.factorization_pow_self (squareSavingPrime hp)]
  · rw [if_neg hp]
    apply sum_eq_zero
    intro q hq
    have hn : p ≠ q := fun h => hp (h ▸ hq)
    rw [(squareSavingPrime hq).factorization_pow, Finsupp.single_eq_of_ne hn]

private theorem squarePrimeProduct_pow (e : ℕ → ℕ) (q : ℕ) :
    squarePrimeProduct (fun p => e p * q) = squarePrimeProduct e ^ q := by
  simp only [squarePrimeProduct, pow_mul, Finset.prod_pow]

private theorem square_product_adjusted_dvd {n k : ℕ} (hk : 3 ≤ k)
    (hf : ∀ p, k ≤ p → p.Prime →
      2 ∣ (∏ j ∈ Icc (n+1) (n+k), j).factorization p)
    (e w : ℕ → ℕ)
    (h : ∀ p∈squareSavingPrimes, e p ≠ 0 →
      (∏ j ∈ Icc (n+1) (n+k), powerFreePart 2 j).factorization p + e p ≤
        (k-1).factorial.factorization p + w p) :
    (∏ j ∈ Icc (n+1) (n+k), powerFreePart 2 j) * squarePrimeProduct e ∣
      ((k-1).factorial * primorial (k-1)) * squarePrimeProduct w := by
  let A := ∏ j ∈ Icc (n+1) (n+k), powerFreePart 2 j
  let F := (k-1).factorial * primorial (k-1)
  have hA : A ≠ 0 := prod_ne_zero_iff.mpr (fun j hj => powerFreePart_nonzero (by
    have := (mem_Icc.mp hj).1
    omega))
  have hF : F ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero _) (primorial_ne_zero _)
  have hdiv := full_product_powerFreePart_dvd_factorial_mul_primorial_pow n k 2 (by omega) (by decide) hf
  have hbase : A ∣ F := by
    simpa only [A, F, primorial, show k-1+1 = k by omega, show 2-1=1 by decide, pow_one] using hdiv
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hA (squarePrimeProduct_pos _).ne')
    (mul_ne_zero hF (squarePrimeProduct_pos _).ne')).1
  intro p
  rw [Nat.factorization_mul hA (squarePrimeProduct_pos _).ne', Finsupp.add_apply,
    Nat.factorization_mul hF (squarePrimeProduct_pos _).ne', Finsupp.add_apply,
    squarePrimeProduct_factorization, squarePrimeProduct_factorization]
  have hF0 := (Nat.factorization_le_iff_dvd hA hF).2 hbase p
  by_cases hp : p ∈ squareSavingPrimes
  · rw [if_pos hp, if_pos hp]
    by_cases he : e p = 0
    · simpa only [he, add_zero] using hF0.trans (Nat.le_add_right _ _)
    · have h' := h p hp he
      have hF1 : F.factorization p =
          (k-1).factorial.factorization p + (primorial (k-1)).factorization p := by
        rw [show F = _ from rfl, Nat.factorization_mul (Nat.factorial_ne_zero _) (primorial_ne_zero _),
          Finsupp.add_apply]
      change A.factorization p + e p ≤ _ at h'
      omega
  · simpa only [if_neg hp, add_zero] using hF0

private theorem scaled_square_upper {n k E W : ℕ} (hk : 6 ≤ k) (hn : k^2 < n)
    (h : (∏ j ∈ Icc (n+1) (n+k), powerFreePart 2 j)*E ∣
      ((k-1).factorial*primorial (k-1))*W) (hw : 0 < W) :
    3^(k-6)*E ≤ 2^(k-6)*k^5*primorial (k-1)*W := by
  let A := ∏ j ∈ Icc (n+1) (n+k), powerFreePart 2 j
  let m := k-6
  have hm : m+5=k-1 := by dsimp [m]; omega
  have hlo : 3^m*m.factorial ≤ 2^m*A :=
    squareFreePart_prod_lower_bound (by omega) hn
  have hJ : A*E ≤ ((k-1).factorial*primorial (k-1))*W :=
    Nat.le_of_dvd (mul_pos (mul_pos (Nat.factorial_pos _) (primorial_pos _)) hw) h
  have hfac : (k-1).factorial ≤ m.factorial*k^5 := by
    have ha := Nat.ascFactorial_le_pow_add m 5
    have hf := Nat.factorial_mul_ascFactorial m 5
    rw [hm] at ha hf
    exact hf.symm.le.trans (Nat.mul_le_mul_left _ (ha.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)))
  apply Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos m)
  calc
    m.factorial*(3^m*E) = (3^m*m.factorial)*E := by ac_rfl
    _ ≤ (2^m*A)*E := Nat.mul_le_mul_right _ hlo
    _ = 2^m*(A*E) := by rw [mul_assoc]
    _ ≤ 2^m*(((k-1).factorial*primorial (k-1))*W) := Nat.mul_le_mul_left _ hJ
    _ ≤ 2^m*((m.factorial*k^5*primorial (k-1))*W) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfac))
    _ = _ := by ac_rfl

private def squareRate (p : ℕ) : ℕ := squareSaving p / 10

private theorem square_factorization_additive_saving {n k p : ℕ} (hk : 1 ≤ k)
    (hp : p ∈ squareSavingPrimes) :
    (∏ j ∈ Icc (n+1) (n+k), powerFreePart 2 j).factorization p +
        squareRate p * (k/100) ≤ (k-1).factorial.factorization p + 15 := by
  let A := ∏ j ∈ Icc (n+1) (n+k), powerFreePart 2 j
  let F := (k-1).factorial
  have hprime := squareSavingPrime hp
  have hK : 0 ≤ (k : ℝ) := by positivity
  have hloNat := sum_le_factorial_factorization hprime (k-1) 9
  have hL : (∑ i ∈ Ico 1 9, (((k : ℝ)-1)/(p : ℝ)^i-1)) ≤ (F.factorization p : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Ico 1 9, ((((k-1 : ℕ)/p^i : ℕ)) : ℝ) := by
        apply sum_le_sum
        intro i _
        have h := (real_nat_div_bounds (k-1) (p^i) (pow_pos hprime.pos i)).1
        simpa only [Nat.cast_sub hk, Nat.cast_one, Nat.cast_pow] using h
      _ ≤ _ := by exact_mod_cast hloNat
  have h3 : (A.factorization p : ℝ) + ((k/p^2 : ℕ) : ℝ) ≤
      ((k/p : ℕ) : ℝ) + ((k/p^3 : ℕ) : ℝ) + 2 := by
    exact_mod_cast squareFreePart_factorization_plus_two_le (n := n) (k := k) hprime
  have hUpper : (A.factorization p : ℝ) ≤ (k : ℝ)/p - (k : ℝ)/(p : ℝ)^2 +
      (k : ℝ)/(p : ℝ)^3 + 3 := by
    have h1 := (real_nat_div_bounds k p hprime.pos).2
    have h2 := (real_nat_div_bounds k (p^2) (pow_pos hprime.pos 2)).1
    have h3' := (real_nat_div_bounds k (p^3) (pow_pos hprime.pos 3)).2
    push_cast at h2 h3'
    linarith only [h1, h2, h3, h3']
  have h2 : (A.factorization 2 : ℝ) + ((k/4 : ℕ) : ℝ) + ((k/16 : ℕ) : ℝ) ≤
      ((k/2 : ℕ) : ℝ) + ((k/8 : ℕ) : ℝ) + ((k/32 : ℕ) : ℝ) + 3 := by
    exact_mod_cast squareFreePart_two_factorization_plus_two_four_le n k
  have hTwo : (A.factorization 2 : ℝ) ≤ (11/32 : ℝ) * (k : ℝ) + 5 := by
    have h₂ := (real_nat_div_bounds k 2 (by decide)).2
    have h₄ := (real_nat_div_bounds k 4 (by decide)).1
    have h₈ := (real_nat_div_bounds k 8 (by decide)).2
    have h₁₆ := (real_nat_div_bounds k 16 (by decide)).1
    have h₃₂ := (real_nat_div_bounds k 32 (by decide)).2
    norm_num at h₂ h₄ h₈ h₁₆ h₃₂
    linarith only [h2, h₂, h₄, h₈, h₁₆, h₃₂]
  have hQ : ((k/100 : ℕ) : ℝ) ≤ (k : ℝ)/100 := (real_nat_div_bounds k 100 (by decide)).2
  rw [show Ico 1 9 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide] at hL
  suffices h : (A.factorization p : ℝ) + (squareRate p : ℝ) * ((k/100 : ℕ) : ℝ) ≤
      (F.factorization p : ℝ) + 15 by exact_mod_cast h
  simp only [squareSavingPrimes, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [sum_insert, squareRate, squareSaving] at hL hTwo ⊢
    linarith only [hL, hTwo, hQ, hK]
  all_goals
    norm_num [sum_insert, squareRate, squareSaving] at hL hUpper ⊢
    linarith only [hL, hUpper, hQ, hK]

private def squareRateProduct : ℕ := squarePrimeProduct squareRate

private def squareTaxProduct : ℕ := squarePrimeProduct (fun _ => 15)

set_option maxRecDepth 8192 in
private theorem square_pow_rate :
    7^100*2^16 < 3^100*squareRateProduct := by decide +kernel

set_option maxRecDepth 8192 in
private theorem square_pow_tax :
    3^6*squareTaxProduct ≤ 2^233 := by decide

private theorem three_hundred_succ_le_two_pow (q : ℕ) (hq : 13 ≤ q) :
    300*(q+1) ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    omega

private theorem square_fifth_pow_le {k : ℕ} (hk : 4000 ≤ k) :
    k^5 ≤ 2^(2*(k/100)) := by
  let q := k/100
  let t := q/3
  have hq : 40 ≤ q := by dsimp [q]; omega
  have ht : 13 ≤ t := by dsimp [t]; omega
  have hk' : k ≤ 300*(t+1) := by dsimp [q,t] at *; omega
  have h := (Nat.pow_le_pow_left (hk'.trans (three_hundred_succ_le_two_pow _ ht)) 5)
  rw [← pow_mul] at h
  exact h.trans (pow_right_mono₀ (by decide) (show t*5 ≤ 2*q by dsimp [t]; omega))

private theorem square_large_rate_compare {k : ℕ} (hk : 4000 ≤ k) :
    7^k*k^5*(3^6*squareTaxProduct) < 3^k*squareRateProduct^(k/100) := by
  let q := k/100
  let r := k % 100
  have hq : 40 ≤ q := by dsimp [q]; omega
  have hr : r ≤ 100 := by dsimp [r]; omega
  have hkq : 100*q+r=k := by dsimp [q,r]; omega
  have hker : 7^r ≤ 3^r*2^200 := calc
    7^r ≤ (3*2^2)^r := Nat.pow_le_pow_left (by decide) _
    _ = 3^r*2^(2*r) := by rw [mul_pow, ← pow_mul]
    _ ≤ 3^r*2^200 := Nat.mul_le_mul_left _ (pow_right_mono₀ (by decide) (by omega))
  have hpow : (7^100*2^16)^q < (3^100*squareRateProduct)^q :=
    pow_lt_pow_left₀ square_pow_rate (Nat.zero_le _) (by omega : q ≠ 0)
  have hsplit (a : ℕ) : a^k = (a^100)^q*a^r := by
    rw [← pow_mul, ← pow_add, hkq]
  rw [show k/100=q from rfl]
  calc
    7^k*k^5*(3^6*squareTaxProduct)
      = ((7^100)^q*7^r)*k^5*(3^6*squareTaxProduct) := by
        rw [hsplit 7]
    _ ≤ ((7^100)^q*(3^r*2^200))*2^(2*q)*2^233 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hker)
        (square_fifth_pow_le hk)) square_pow_tax
    _ = (7^100)^q*3^r*2^(433+2*q) := by
      rw [show 433+2*q=200+2*q+233 by omega, pow_add, pow_add]
      ac_rfl
    _ ≤ (7^100)^q*3^r*2^(16*q) :=
      Nat.mul_le_mul_left _ (pow_right_mono₀ (by decide) (by omega))
    _ = 3^r*(7^100*2^16)^q := by rw [mul_pow, ← pow_mul (2:ℕ) 16 q]; ac_rfl
    _ < 3^r*(3^100*squareRateProduct)^q := Nat.mul_lt_mul_of_pos_left hpow (by positivity)
    _ = _ := by rw [mul_pow, hsplit 3]; ring

theorem square_prime_obstruction_from_4000 {n k : ℕ} (hk : 4000 ≤ k) (hn : k^2 < n) :
    ∃ p, k ≤ p ∧ p.Prime ∧ ¬ (2 ∣ (∏ j ∈ Icc (n+1) (n+k), j).factorization p) := by
  by_contra! hf
  let q := k/100
  have hD := square_product_adjusted_dvd (by omega : 3 ≤ k) hf (fun p => squareRate p*q)
    (fun _ => 15) (fun p hp _ => square_factorization_additive_saving (n := n) (k := k) (by omega) hp)
  rw [squarePrimeProduct_pow] at hD
  have h := scaled_square_upper (by omega) hn hD (squarePrimeProduct_pos _)
  change 3^(k-6)*squareRateProduct^q ≤ 2^(k-6)*k^5*primorial (k-1)*squareTaxProduct at h
  have hprim : 2^(k-6)*primorial (k-1) ≤ 7^k :=
    (Nat.mul_le_mul (pow_right_mono₀ (by decide) (Nat.sub_le _ _))
      (primorial_mono (Nat.sub_le _ _))).trans (primorial_le_seven_halves_pow k)
  have hcontra : 3^k*squareRateProduct^q ≤ 7^k*k^5*(3^6*squareTaxProduct) := calc
    3^k*squareRateProduct^q = (3^(k-6)*squareRateProduct^q)*3^6 := by
      have hsplit : (3:ℕ)^k = 3^(k-6)*3^6 := by
        rw [← pow_add, Nat.sub_add_cancel (show 6 ≤ k by omega)]
      rw [hsplit]
      ac_rfl
    _ ≤ (2^(k-6)*k^5*primorial (k-1)*squareTaxProduct)*3^6 := Nat.mul_le_mul_right _ h
    _ = (2^(k-6)*primorial (k-1))*k^5*(3^6*squareTaxProduct) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hprim)
  exact (not_lt_of_ge hcontra) (square_large_rate_compare hk)

private def squareDivFloorBonus (a p : ℕ) : ℕ :=
  a/p^2 + if p=2 then a/16 else 0

private def squareDivFloorCap (b p : ℕ) : ℕ :=
  b/p + b/p^3 + if p=2 then b/32+3 else 2

private def squareMidSaving (a b p : ℕ) : ℕ :=
  (∑ i ∈ Ico 1 9, (a-1)/p^i) + squareDivFloorBonus a p - squareDivFloorCap b p

private theorem square_mid_save_applies {n k a b p : ℕ} (hak : a ≤ k) (hkb : k ≤ b)
    (hp : p.Prime) (hn : squareMidSaving a b p ≠ 0) :
    (∏ j ∈ Icc (n+1) (n+k), powerFreePart 2 j).factorization p + squareMidSaving a b p ≤
      (k-1).factorial.factorization p := by
  let A := ∏ j ∈ Icc (n+1) (n+k), powerFreePart 2 j
  let L := ∑ i ∈ Ico 1 9, (a-1)/p^i
  have hF : L ≤ (k-1).factorial.factorization p := calc
    L ≤ ∑ i ∈ Ico 1 9, (k-1)/p^i :=
      sum_le_sum fun i _ => Nat.div_le_div_right (Nat.sub_le_sub_right hak 1)
    _ ≤ _ := sum_le_factorial_factorization hp (k-1) 9
  have hc : A.factorization p + squareDivFloorBonus k p ≤ squareDivFloorCap k p := by
    by_cases h2 : p = 2
    · subst p
      simpa only [A, squareDivFloorBonus, squareDivFloorCap, if_pos rfl, show (2:ℕ)^2=4 by decide,
        show (2:ℕ)^3=8 by decide, if_true, Nat.add_assoc] using
        squareFreePart_two_factorization_plus_two_four_le n k
    · simpa only [A, squareDivFloorBonus, squareDivFloorCap, if_neg h2, add_zero] using
        squareFreePart_factorization_plus_two_le (n := n) (k := k) hp
  have ha : squareDivFloorBonus a p ≤ squareDivFloorBonus k p := by
    unfold squareDivFloorBonus
    by_cases h2 : p=2
    · simp only [h2, if_true]
      exact Nat.add_le_add (Nat.div_le_div_right hak) (Nat.div_le_div_right hak)
    · simp only [if_neg h2, add_zero]
      exact Nat.div_le_div_right hak
  have hb : squareDivFloorCap k p ≤ squareDivFloorCap b p := by
    unfold squareDivFloorCap
    apply Nat.add_le_add (Nat.add_le_add (Nat.div_le_div_right hkb) (Nat.div_le_div_right hkb))
    by_cases h2 : p=2
    · simp only [h2, if_true]
      exact Nat.add_le_add_right (Nat.div_le_div_right hkb) _
    · simp only [if_neg h2, le_refl]
  have h := (Nat.add_le_add_left ha (A.factorization p)).trans (hc.trans hb)
  change L + squareDivFloorBonus a p - squareDivFloorCap b p ≠ 0 at hn
  change A.factorization p + (L + squareDivFloorBonus a p - squareDivFloorCap b p) ≤ _
  omega

private def squareDyadicLog (p : ℕ) : ℕ :=
  match p with
  | 2 => 64
  | 3 => 101
  | 5 => 148
  | 7 => 179
  | 11 => 221
  | 13 => 236
  | _ => 0

private theorem squareDyadicLog_correct {p : ℕ} (hp : p ∈ squareSavingPrimes) :
    2^(squareDyadicLog p) ≤ p^64 := by
  simp only [squareSavingPrimes, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem square_dyadic_product_le (e : ℕ → ℕ) :
    2^(∑ p ∈ squareSavingPrimes, squareDyadicLog p*e p) ≤ (squarePrimeProduct e)^64 := by
  rw [← Finset.prod_pow_eq_pow_sum, squarePrimeProduct, ← Finset.prod_pow]
  apply prod_le_prod'
  intro p hp
  calc
    2^(squareDyadicLog p*e p) = (2^(squareDyadicLog p))^(e p) := by rw [pow_mul]
    _ ≤ (p^64)^(e p) := Nat.pow_le_pow_left (squareDyadicLog_correct hp) _
    _ = (p^(e p))^64 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 64]

private def squareMidExponent (a b : ℕ) : ℕ :=
  101*(a-6)+384+∑ p ∈ squareSavingPrimes, squareDyadicLog p * squareMidSaving a b p

private theorem square_mid_strict_comparison {a b t : ℕ} (hpow : b ≤ 2^t)
    (h : 180*b+320*t < squareMidExponent a b) :
    7^b*b^5 < 3^(a-6)*2^6*squarePrimeProduct (squareMidSaving a b) := by
  have hR : (7^b*b^5)^64 ≤ 2^(180*b+320*t) := by
    calc
      (7^b*b^5)^64 = (7^64)^b*b^320 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm b 64]
      _ ≤ (2^180)^b*(2^t)^320 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left hpow _)
      _ = 2^(180*b+320*t) := by rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_comm t 320]
  have hL : 2^(squareMidExponent a b) ≤
      (3^(a-6)*2^6*squarePrimeProduct (squareMidSaving a b))^64 := by
    unfold squareMidExponent
    rw [pow_add, pow_add, mul_pow, mul_pow]
    apply Nat.mul_le_mul ?_ (square_dyadic_product_le _)
    apply Nat.mul_le_mul_right
    calc
      2^(101*(a-6)) = (2^101)^(a-6) := pow_mul _ _ _
      _ ≤ (3^64)^(a-6) := Nat.pow_le_pow_left (by decide) _
      _ = (3^(a-6))^64 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 64]
  have hlt := hR.trans_lt ((pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) h).trans_le hL)
  by_contra! hh
  exact hlt.not_ge (Nat.pow_le_pow_left hh 64)

private def SquareMidCertificate (a : ℕ) : List (ℕ × ℕ) → Prop
  | [] => 4000 ≤ a
  | (b,t)::l => b ≤ 2^t ∧ 180*b+320*t < squareMidExponent a b ∧ SquareMidCertificate (b+1) l

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem square_mid_certificate :
    SquareMidCertificate 824
    [(832, 10), (844, 10), (855, 10), (869, 10), (881, 10), (895, 10), (909, 10), (923, 10),
     (935, 10), (950, 10), (965, 10), (979, 10), (996, 10), (1013, 10), (1028, 11), (1046, 11),
     (1064, 11), (1082, 11), (1102, 11), (1122, 11), (1143, 11), (1164, 11), (1185, 11), (1209, 11),
     (1232, 11), (1259, 11), (1284, 11), (1311, 11), (1337, 11), (1365, 11), (1395, 11), (1427, 11),
     (1458, 11), (1493, 11), (1526, 11), (1562, 11), (1599, 11), (1637, 11), (1676, 11), (1715, 11),
     (1758, 11), (1802, 11), (1847, 11), (1892, 11), (1942, 11), (1992, 11), (2044, 11), (2096, 12),
     (2151, 12), (2207, 12), (2267, 12), (2328, 12), (2392, 12), (2457, 12), (2528, 12), (2599, 12),
     (2673, 12), (2750, 12), (2830, 12), (2912, 12), (2999, 12), (3086, 12), (3177, 12), (3273, 12),
     (3373, 12), (3472, 12), (3577, 12), (3688, 12), (3801, 12), (3919, 12), (3999, 12)] := by
  simp only [SquareMidCertificate]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem square_mid_cert_lookup (l : List (ℕ × ℕ)) {a k : ℕ}
    (ha : a ≤ k) (hk : k < 4000) (hl : SquareMidCertificate a l) :
    ∃ a' b t, a' ≤ k ∧ k ≤ b ∧ b ≤ 2^t ∧ 180*b+320*t < squareMidExponent a' b := by
  induction l generalizing a with
  | nil =>
    change 4000 ≤ a at hl
    omega
  | cons z l ih =>
    obtain ⟨b,t⟩ := z
    rcases hl with ⟨hb, ht, hl⟩
    by_cases hkb : k ≤ b
    · exact ⟨a,b,t,ha,hkb,hb,ht⟩
    · exact ih (by omega) hl

theorem square_prime_obstruction_middle {n k : ℕ} (hk : 824 ≤ k) (hk' : k < 4000)
    (hn : k^2 < n) :
    ∃ p, k ≤ p ∧ p.Prime ∧ ¬ (2 ∣ (∏ j ∈ Icc (n+1) (n+k), j).factorization p) := by
  by_contra! hf
  obtain ⟨a,b,t,ha,hb,hb',ht⟩ := square_mid_cert_lookup _ hk hk' square_mid_certificate
  let E := squarePrimeProduct (squareMidSaving a b)
  have hdiv : (∏ j ∈ Icc (n+1) (n+k), powerFreePart 2 j)*E ∣
      ((k-1).factorial*primorial (k-1))*1 := by
    have h := square_product_adjusted_dvd (by omega : 3 ≤ k) hf (squareMidSaving a b)
      (fun _ => 0) (fun p hp hn => (square_mid_save_applies ha hb (squareSavingPrime hp) hn).trans
        (Nat.le_add_right _ _))
    simpa only [E, squarePrimeProduct, pow_zero, prod_const_one] using h
  have h := scaled_square_upper (by omega) hn hdiv (by decide)
  rw [mul_one] at h
  have hP : 2^k*primorial (k-1) ≤ 7^b :=
    ((Nat.mul_le_mul_left _ (primorial_mono (Nat.sub_le _ _))).trans
      (primorial_le_seven_halves_pow k)).trans (pow_right_mono₀ (by decide) hb)
  have hu : 3^(a-6)*2^6*E ≤ 7^b*b^5 := calc
    3^(a-6)*2^6*E ≤ (3^(k-6)*E)*2^6 := by
      rw [Nat.mul_right_comm (3^(a-6)) _ E]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (pow_right_mono₀ (by decide) (Nat.sub_le_sub_right ha _)))
    _ ≤ (2^(k-6)*k^5*primorial (k-1))*2^6 := Nat.mul_le_mul_right _ h
    _ = (2^k*primorial (k-1))*k^5 := by
      have hs : (2:ℕ)^k = 2^(k-6)*2^6 := by
        rw [← pow_add, Nat.sub_add_cancel (show 6 ≤ k by omega)]
      rw [hs]
      ring
    _ ≤ 7^b*b^5 := Nat.mul_le_mul hP (Nat.pow_le_pow_left hb _)
  exact (not_lt_of_ge hu) (square_mid_strict_comparison hb' ht)

theorem square_prime_obstruction_all {n k : ℕ} (hk : 3 ≤ k)
    (hend : ErdosSelfridge.firstPrimeAtLeast k ≤ n+k) :
    ∃ p, k ≤ p ∧ p.Prime ∧ ¬ (2 ∣ (∏ j ∈ Icc (n+1) (n+k), j).factorization p) := by
  by_cases hbound : k < 824
  · exact square_prime_obstruction_bounded hk hbound hend
  by_cases hn : n ≤ k
  · exact short_interval k 2 n hk (by decide) hend hn
  by_contra! hf
  obtain ⟨i, hi, p, hpk, hp, hd⟩ := SylvesterSchur.exists_large_prime
    (show k < n+1 by omega) (show 0 < k by omega)
  have hi' := mem_range.mp hi
  have hm : (n+1)+i ∈ Icc (n+1) (n+k) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hgt := modulus_growth_of_large_prime (by omega) (by decide : 2 ≤ 2) hpk hp hm hd
    (hf p hpk.le hp)
  by_cases hlarge : 4000 ≤ k
  · obtain ⟨q,hq,hq',hbad⟩ := square_prime_obstruction_from_4000 hlarge hgt
    exact hbad (hf q hq hq')
  · obtain ⟨q,hq,hq',hbad⟩ := square_prime_obstruction_middle (by omega) (by omega) hgt
    exact hbad (hf q hq hq')


theorem consecutive_strong_of_even_exponent {n k l : ℕ} (hk : 3 ≤ k) (hl : 2 ∣ l)
    (hend : ErdosSelfridge.firstPrimeAtLeast k ≤ n + k) :
    ∃ p, k ≤ p ∧ p.Prime ∧
      ¬ (l ∣ Nat.factorization (∏ j ∈ Icc (n + 1) (n + k), j) p) := by
  obtain ⟨p, hpk, hp, hnd⟩ := square_prime_obstruction_all hk hend
  exact ⟨p, hpk, hp, fun h => hnd (dvd_trans hl h)⟩

theorem consecutive_strong_through_thousand {n k l : ℕ} (hk : 3 ≤ k) (hu : k ≤ 1000)
    (hl : 2 ≤ l) (hend : ErdosSelfridge.firstPrimeAtLeast k ≤ n + k) :
    ∃ p, k ≤ p ∧ p.Prime ∧
      ¬ (l ∣ Nat.factorization (∏ j ∈ Icc (n + 1) (n + k), j) p) := by
  by_cases he : 2 ∣ l
  · exact consecutive_strong_of_even_exponent hk he hend
  by_cases h₆ : 6 ≤ k
  · exact width_up_to_thousand_for_exponent_three_or_five_le h₆ (by omega) (by omega) hend
  interval_cases k
  · exact three_factors l n hl
  · exact four_factors l n hl hend
  · exact five_factors l n hl hend


theorem ordered_pair_counting_obstruction_with_sparse_tail {n k l : ℕ}
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hn : k ^ l < n) (S P Q : Finset ℕ)
    (hSI : S ⊆ Icc (n + 1) (n + k))
    (hPQ : ∀ j ∈ S, ∀ p ∉ P ∪ Q, j.factorization p % l = 0)
    (hQ : ∀ p ∈ Q, p.Prime)
    (hPair : ∀ j ∈ S, ∀ p ∈ Q, ∀ q ∈ Q, ¬ (p * q ∣ j)) :
    S.card * (S.card - 1) ≤ l ^ P.card * (Q.card + 1) ^ 2 := by
  classical
  let _ : NeZero l := ⟨by omega⟩
  have hS (j : ℕ) (hj : j ∈ S) : j ≠ 0 := by
    have := (mem_Icc.mp (hSI hj)).1
    omega
  obtain ⟨tag, htag⟩ := sparsePrimeTailTag S Q hS hQ hPair
  let left (x : S.offDiag) : S := ⟨x.val.1, (mem_offDiag.mp x.property).1⟩
  let right (x : S.offDiag) : S := ⟨x.val.2, (mem_offDiag.mp x.property).2.1⟩
  let f (x : S.offDiag) : (P → ZMod l) × Option (↑Q) × Option (↑Q) :=
    (fun p => (x.val.1.factorization p : ZMod l) - (x.val.2.factorization p : ZMod l),
      tag (left x), tag (right x))
  have inj : Function.Injective f := by
    intro x y hxy
    apply offDiag_eq_of_valuation_differences hk hl hn S hSI x y
    intro p
    by_cases hp : p ∈ P
    · exact congrFun (congrArg Prod.fst hxy) (⟨p, hp⟩ : P)
    by_cases hq : p ∈ Q
    · let q : Q := ⟨p, hq⟩
      have h₁ : tag (left x) = tag (left y) := congrArg (fun c => c.2.1) hxy
      have h₂ : tag (right x) = tag (right y) := congrArg (fun c => c.2.2) hxy
      change ((left x).val.factorization q : ZMod l) - ((right x).val.factorization q : ZMod l) =
        ((left y).val.factorization q : ZMod l) - ((right y).val.factorization q : ZMod l)
      rw [htag, htag, htag, htag, h₁, h₂]
    · have hpq : p ∉ P ∪ Q := by simp [hp, hq]
      have hx := mem_offDiag.mp x.property
      have hy := mem_offDiag.mp y.property
      rw [natCast_eq_zero_zmod_of_mod_eq_zero (hPQ _ hx.1 p hpq),
        natCast_eq_zero_zmod_of_mod_eq_zero (hPQ _ hx.2.1 p hpq),
        natCast_eq_zero_zmod_of_mod_eq_zero (hPQ _ hy.1 p hpq),
        natCast_eq_zero_zmod_of_mod_eq_zero (hPQ _ hy.2.1 p hpq)]
  have h := Fintype.card_le_of_injective f inj
  simpa [Fintype.card_fun, ZMod.card, offDiag_card, Nat.mul_sub_left_distrib, pow_two] using h

def symPairProduct : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨(· * ·), mul_comm⟩

def pairSieveUpperCount (k : ℕ) (Q : Finset ℕ) : ℕ :=
  ∑ z ∈ Q.sym2, (k / symPairProduct z + 1)

private theorem pairSieveUpperCount_mono (Q : Finset ℕ) : Monotone (pairSieveUpperCount · Q) := by
  intro a b hab
  unfold pairSieveUpperCount
  exact sum_le_sum (fun _ _ => Nat.add_le_add_right (Nat.div_le_div_right hab) _)

private theorem small_prime_sieve_with_sparse_tail {n k l : ℕ} (P Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime)
    (hf : ∀ p, k ≤ p → p.Prime →
      l ∣ (∏ j ∈ Icc (n + 1) (n + k), j).factorization p) :
    ∃ S ⊆ Icc (n + 1) (n + k),
      k - (sieveUpperCount k (P ∪ Q) + pairSieveUpperCount k Q) ≤ S.card ∧
      (∀ j ∈ S, ∀ p ∉ P ∪ Q, j.factorization p % l = 0) ∧
      (∀ j ∈ S, ∀ p ∈ Q, ∀ q ∈ Q, ¬ (p * q ∣ j)) := by
  classical
  obtain ⟨T, hTI, hTcard, hTout⟩ := small_prime_sieve (P ∪ Q) hf
  let I := Icc (n + 1) (n + k)
  let D := Q.sym2.biUnion (fun z => I.filter (symPairProduct z ∣ ·))
  let S := T \ D
  have hD : D.card ≤ pairSieveUpperCount k Q := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro z hz
    induction z using Sym2.ind with
    | h p q =>
      have hz' := mk_mem_sym2_iff.mp hz
      have hpos : 0 < p * q := Nat.mul_pos (hQ p hz'.1).pos (hQ q hz'.2).pos
      change intervalMultipleCount n k (p * q) ≤ k / (p * q) + 1
      exact (intervalMultipleCount_bounds n k _ hpos).2
  have hTS : S ⊆ T := sdiff_subset
  have hScard : T.card - D.card ≤ S.card := le_card_sdiff D T
  refine ⟨S, hTS.trans hTI, ?_, ?_, ?_⟩
  · omega
  · exact fun j hj p hp => hTout j (hTS hj) p hp
  · intro j hj p hp q hq hd
    have hbad : j ∈ D := mem_biUnion.mpr
      ⟨s(p, q), mk_mem_sym2_iff.mpr ⟨hp, hq⟩, mem_filter.mpr ⟨hTI (hTS hj), hd⟩⟩
    exact (mem_sdiff.mp hj).2 hbad


private theorem power_ratio_from_five_with_tail {f m q l : ℕ} (hl : 5 ≤ l)
    (hBase : (q + 5) * 6 ^ m ≤ (f - 1 + 5) * 5 ^ m) :
    (l + 1) ^ m * (l + q) ≤ (l + (f - 1)) * l ^ m := by
  have lpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have l5 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  let t : ℝ := 5 / l
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_iff₀ lpos).2 (by simpa using l5)
  have hc := (convexOn_pow (𝕜 := ℝ) m).2
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (show (6 / 5 : ℝ) ∈ Set.Ici 0 by norm_num)
    (sub_nonneg.mpr ht1) ht (show 1 - t + t = 1 by ring)
  simp only [smul_eq_mul, mul_one, one_pow] at hc
  have hmix : 1 - t + t * (6 / 5 : ℝ) = ((l : ℝ) + 1) / (l : ℝ) := by
    dsimp [t]
    field_simp; ring
  rw [hmix] at hc
  let c : ℝ := (6 / 5 : ℝ) ^ m - 1
  have hc0 : 0 ≤ c := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hconv : (((l : ℝ) + 1) / l) ^ m ≤ 1 + t * c := by
    calc
      _ ≤ 1 - t + t * (6 / 5 : ℝ) ^ m := hc
      _ = _ := by dsimp [c]; ring
  have hrate : ((q : ℝ) + 5) * (6 / 5 : ℝ) ^ m ≤ ((f - 1 : ℕ) : ℝ) + 5 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (by norm_num) _)]
    exact_mod_cast hBase
  have htc : t * ((l : ℝ) + q) ≤ (q : ℝ) + 5 := by
    calc
      t * ((l : ℝ) + q) = 5 + t * q := by
        dsimp [t]
        field_simp
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg q : 0 ≤ (q : ℝ))
        linarith
  have hout :
      (((l : ℝ) + 1) / (l : ℝ)) ^ m * ((l : ℝ) + q) ≤ (l : ℝ) + ((f - 1 : ℕ) : ℝ) := by
    calc
      _ ≤ (1 + t * c) * ((l : ℝ) + q) := mul_le_mul_of_nonneg_right hconv (by positivity)
      _ = ((l : ℝ) + q) + (t * ((l : ℝ) + q)) * c := by ring
      _ ≤ ((l : ℝ) + q) + ((q : ℝ) + 5) * c :=
        by exact add_le_add_right (mul_le_mul_of_nonneg_right htc hc0) _
      _ ≤ _ := by
        dsimp [c]
        linarith only [hrate, mul_sub (((q : ℝ) + 5)) ((6 / 5 : ℝ) ^ m) 1,
          mul_one ((q : ℝ) + 5)]
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos lpos _)] at hout
  exact_mod_cast hout

private theorem choose_gt_pow_from_five_with_tail {f m q l : ℕ}
    (hf : 2 ≤ f) (hl : 5 ≤ l)
    (hBase : 5 ^ m * (q + 4).choose q < (f + 3).choose (f - 1))
    (hRatio : (q + 5) * 6 ^ m ≤ (f - 1 + 5) * 5 ^ m) :
    l ^ m * (q + l - 1).choose q < (f + l - 2).choose (f - 1) := by
  induction l, hl using Nat.le_induction with
  | base =>
    simpa only [show f + 5 - 2 = f + 3 by omega, show q + 5 - 1 = q + 4 by omega] using hBase
  | succ l hl ih =>
    have hr := power_ratio_from_five_with_tail hl hRatio
    have hF := Nat.choose_mul_succ_eq (f + l - 2) (f - 1)
    have hQ := Nat.choose_mul_succ_eq (q + l - 1) q
    rw [show f + l - 2 + 1 - (f - 1) = l by omega] at hF
    rw [show q + l - 1 + 1 - q = l by omega] at hQ
    apply Nat.lt_of_mul_lt_mul_right
    calc
      ((l + 1) ^ m * (q + (l + 1) - 1).choose q) * l =
          ((l + 1) ^ m * (l + q)) * (q + l - 1).choose q := by
        rw [mul_assoc, show q + (l + 1) - 1 = q + l - 1 + 1 by omega, ← hQ,
          show q + l - 1 + 1 = l + q by omega]
        ac_rfl
      _ ≤ ((l + (f - 1)) * l ^ m) * (q + l - 1).choose q :=
        Nat.mul_le_mul_right _ hr
      _ = (l ^ m * (q + l - 1).choose q) * (f + l - 2 + 1) := by
        rw [show l + (f - 1) = f + l - 2 + 1 by omega]
        ac_rfl
      _ < (f + l - 2).choose (f - 1) * (f + l - 2 + 1) :=
        Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ = (f + (l + 1) - 2).choose (f - 1) * l := by
        rw [hF, show f + l - 2 + 1 = f + (l + 1) - 2 by omega]


theorem consecutive_strong_of_sparse_sieve_bound {n k l f : ℕ}
    (hk : 3 ≤ k) (hl : l = 3 ∨ 5 ≤ l)
    (hend : ErdosSelfridge.firstPrimeAtLeast k ≤ n + k) (P Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime)
    (hwidth : 2 ≤ f)
    (hsieve : f + sieveUpperCount k (P ∪ Q) + pairSieveUpperCount k Q ≤ k)
    (hcube : 3 ^ P.card * (Q.card + 1) ^ 2 < f * (f - 1))
    (hfifth : 5 ^ P.card * (Q.card + 4).choose Q.card < (f + 3).choose (f - 1))
    (hratio : (Q.card + 5) * 6 ^ P.card ≤ (f - 1 + 5) * 5 ^ P.card) :
    ∃ p, k ≤ p ∧ p.Prime ∧
      ¬ (l ∣ Nat.factorization (∏ j ∈ Icc (n + 1) (n + k), j) p) := by
  have hl3 : 3 ≤ l := by omega
  by_cases hn : n ≤ k
  · exact short_interval k l n hk (by omega) hend hn
  by_contra! hf
  obtain ⟨i, hi, p, hpk, hp, hd⟩ := SylvesterSchur.exists_large_prime
    (show k < n + 1 by omega) (show 0 < k by omega)
  have hi' := mem_range.mp hi
  have hm : n + 1 + i ∈ Icc (n + 1) (n + k) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hgt := modulus_growth_of_large_prime (by omega) (by omega : 2 ≤ l) hpk hp hm hd (hf p hpk.le hp)
  obtain ⟨S, hSI, hS, hSupp, hPair⟩ := small_prime_sieve_with_sparse_tail P Q hQ hf
  have hfs : f ≤ S.card := by omega
  rcases hl with rfl | hl
  · have h := ordered_pair_counting_obstruction_with_sparse_tail hk (by decide)
      hgt S P Q hSI hSupp hQ hPair
    exact (not_lt_of_ge ((Nat.mul_le_mul hfs (Nat.sub_le_sub_right hfs 1)).trans h)) hcube
  · have h := counting_obstruction_with_sparse_tail hk hgt (r := l - 1)
      (by omega) (by omega) S P Q hSI hSupp hQ hPair
    have hfchoose :=
      Nat.choose_le_choose (l - 1) (show f + (l - 1) - 1 ≤ S.card + (l - 1) - 1 by omega)
    have hs1 : f + l - 2 - (f - 1) = l - 1 := by omega
    have hs2 : f - 1 ≤ f + l - 2 := by omega
    have hSym := Nat.choose_symm hs2
    rw [hs1] at hSym
    rw [show f + (l - 1) - 1 = f + l - 2 by omega, hSym] at hfchoose
    have hqChoose : (Q.card + (l - 1)).choose (l - 1) = (Q.card + l - 1).choose Q.card := by
      rw [show Q.card + l - 1 = Q.card + (l - 1) by omega]
      exact (Nat.choose_symm_add (a := Q.card) (b := l - 1)).symm
    rw [hqChoose] at h
    exact (not_lt_of_ge (hfchoose.trans h))
      (choose_gt_pow_from_five_with_tail hwidth hl hfifth hratio)


inductive SparseSieveCover : ℕ → ℕ → Prop
  | done (a : ℕ) : SparseSieveCover a a
  | more {a b c f : ℕ} (P Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (hab : a < b) (hwidth : 2 ≤ f)
      (hsieve : f + sieveUpperCount (b - 1) (P ∪ Q) + pairSieveUpperCount (b - 1) Q ≤ a)
      (hcube : 3 ^ P.card * (Q.card + 1) ^ 2 < f * (f - 1))
      (hfifth : 5 ^ P.card * (Q.card + 4).choose Q.card < (f + 3).choose (f - 1))
      (hratio : (Q.card + 5) * 6 ^ P.card ≤ (f - 1 + 5) * 5 ^ P.card)
      (rest : SparseSieveCover b c) : SparseSieveCover a c

theorem consecutive_strong_of_sparse_sieve_cover {a b : ℕ} (cover : SparseSieveCover a b) :
    ∀ k l n : ℕ, a ≤ k → k < b → 3 ≤ k → (l = 3 ∨ 5 ≤ l) →
      ErdosSelfridge.firstPrimeAtLeast k ≤ n + k →
        ∃ p, k ≤ p ∧ p.Prime ∧
          ¬ (l ∣ Nat.factorization (∏ j ∈ Icc (n + 1) (n + k), j) p) := by
  induction cover with
  | done a => intro k l n hlow hhigh; omega
  | @more a b c f P Q hQ hab hwidth hsieve hcube hfifth hratio hrest ih =>
    intro k l n hlow hhigh hk hl hend
    by_cases hkb : b ≤ k
    · exact ih k l n hkb hhigh hk hl hend
    have hkb' : k ≤ b - 1 := by omega
    have h' : f + sieveUpperCount k (P ∪ Q) + pairSieveUpperCount k Q ≤ k :=
      (Nat.add_le_add (Nat.add_le_add_left (sieveUpperCount_mono (P ∪ Q) hkb') f)
        (pairSieveUpperCount_mono Q hkb')).trans (hsieve.trans hlow)
    exact consecutive_strong_of_sparse_sieve_bound hk hl hend P Q hQ hwidth h' hcube hfifth hratio

end ErdosSelfridge

end Conjectures.Goldbach.ErdosSelfridgeProof
