import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.LDegree
import Conjectures.Goldbach.R32B2gPliegoForm.Triples
import Conjectures.Goldbach.R32B2gPliegoForm.Deletion

/-!
The labelled family `F_n` controlling destroyed triples.

Members are pairs `(t ∪ elems P, t)` where `t` is a triple and `P` is a configuration of `g + 1`
pairs with a common sum whose largest element lies in `t`.  The family does not depend on the
random set.  A triple present in `S` but not in `clean g S` is the label of a present member.
-/

namespace PliegoFn

open Finset PliegoProb PliegoTriples PliegoDeletion

/-- All unordered pairs `a ≤ b` of positive integers with `a + b = m`. -/
def prs (m : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 m ×ˢ Icc 1 m).filter (fun x => x.1 ≤ x.2 ∧ x.1 + x.2 = m)

/-- Configurations with top `y`. -/
def cfgs (g y : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((range (2 * y + 1)).biUnion (fun m => (prs m).powersetCard (g + 1))).filter
    (fun P => y ∈ elems P ∧ ∀ x ∈ elems P, x ≤ y)

/-- The labelled family. -/
def fam (g u v n : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (tri u v n).biUnion (fun t => t.biUnion (fun y => (cfgs g y).image (fun P => (t ∪ elems P, t))))

lemma mem_fam {g u v n : ℕ} {q : Finset ℕ × Finset ℕ} :
    q ∈ fam g u v n ↔ ∃ t ∈ tri u v n, ∃ y ∈ t, ∃ P ∈ cfgs g y, q = (t ∪ elems P, t) := by
  unfold fam
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, y, hy, P, hP, rfl⟩
    exact ⟨t, ht, y, hy, P, hP, rfl⟩
  · rintro ⟨t, ht, y, hy, P, hP, rfl⟩
    exact ⟨t, ht, y, hy, P, hP, rfl⟩

lemma card_elems_le (P : Finset (ℕ × ℕ)) : (elems P).card ≤ 2 * P.card := by
  unfold elems
  calc _ ≤ ∑ q ∈ P, ({q.1, q.2} : Finset ℕ).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ P, 2 := by
        apply Finset.sum_le_sum
        intro q _
        exact (Finset.card_insert_le _ _).trans (by simp)
    _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma tri_card_le {u v n : ℕ} {t : Finset ℕ} (ht : t ∈ tri u v n) : t.card ≤ 3 := by
  unfold tri at ht
  rw [Finset.mem_image] at ht
  obtain ⟨q, _, rfl⟩ := ht
  unfold tset
  calc _ ≤ ({q.2, n - q.1 - q.2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
    _ ≤ (({n - q.1 - q.2} : Finset ℕ).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ = 3 := by simp

lemma elems_sub_of_cfgs {g y : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ cfgs g y) :
    elems P ⊆ Icc 1 y := by
  unfold cfgs at hP
  rw [Finset.mem_filter, Finset.mem_biUnion] at hP
  obtain ⟨⟨m, _, hPm⟩, _, hle⟩ := hP
  intro x hx
  rw [Finset.mem_Icc]
  refine ⟨?_, hle x hx⟩
  unfold elems at hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨q, hq, hx⟩ := hx
  have hq' := (Finset.mem_powersetCard.mp hPm).1 hq
  unfold prs at hq'
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> omega

lemma card_cfgs_elems_le {g y : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ cfgs g y) :
    (elems P).card ≤ 2 * g + 2 := by
  unfold cfgs at hP
  rw [Finset.mem_filter, Finset.mem_biUnion] at hP
  obtain ⟨⟨m, _, hPm⟩, _, _⟩ := hP
  have := card_elems_le P
  rw [(Finset.mem_powersetCard.mp hPm).2] at this
  omega

section Props

variable {g u v n : ℕ}

theorem fam_card_le : ∀ q ∈ fam g u v n, q.1.card ≤ 2 * g + 5 := by
  intro q hq
  obtain ⟨t, ht, y, _, P, hP, rfl⟩ := mem_fam.mp hq
  calc (t ∪ elems P).card ≤ t.card + (elems P).card := Finset.card_union_le _ _
    _ ≤ 3 + (2 * g + 2) := add_le_add (tri_card_le ht) (card_cfgs_elems_le hP)
    _ = 2 * g + 5 := by ring

theorem fam_label_sub : ∀ q ∈ fam g u v n, q.2 ⊆ q.1 := by
  intro q hq
  obtain ⟨t, _, y, _, P, _, rfl⟩ := mem_fam.mp hq
  exact Finset.subset_union_left

theorem fam_nonempty : ∀ q ∈ fam g u v n, q.1.Nonempty := by
  intro q hq
  obtain ⟨t, _, y, hy, P, _, rfl⟩ := mem_fam.mp hq
  exact ⟨y, Finset.mem_union_left _ hy⟩

theorem fam_sub (hu : 1 ≤ u) (hv : v < n / 4) : ∀ q ∈ fam g u v n, q.1 ⊆ Icc 1 n := by
  intro q hq
  obtain ⟨t, ht, y, hy, P, hP, rfl⟩ := mem_fam.mp hq
  have htn := tri_sub hu hv t ht
  apply Finset.union_subset htn
  intro x hx
  have h1 := elems_sub_of_cfgs hP hx
  have h2 := htn hy
  rw [Finset.mem_Icc] at h1 h2 ⊢
  omega

/-- A triple destroyed by the cleaning is the label of a present member. -/
theorem exists_present_of_destroyed {S : Finset ℕ} (h0 : (0 : ℕ) ∉ S) {t : Finset ℕ}
    (ht : t ∈ tri u v n) (htS : t ⊆ S) (htc : ¬ t ⊆ clean g S) :
    ∃ q ∈ fam g u v n, q.1 ⊆ S ∧ q.2 = t := by
  classical
  have hnd : ¬ Disjoint t (del g S) := fun hd => htc (subset_clean htS hd)
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨y, hyt, hyd⟩ := hnd
  obtain ⟨m, hm, P, hP, hyP, hPS, hle⟩ := exists_config_of_mem_del hyd
  have hPc : P ∈ cfgs g y := by
    unfold cfgs
    rw [Finset.mem_filter, Finset.mem_biUnion]
    refine ⟨⟨m, Finset.mem_range.mpr (by omega), ?_⟩, hyP, hle⟩
    rw [Finset.mem_powersetCard] at hP ⊢
    refine ⟨?_, hP.2⟩
    intro x hx
    have := mem_reps.mp (hP.1 hx)
    have hx1 : x.1 ≠ 0 := fun h => h0 (h ▸ this.2.1)
    unfold prs
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    omega
  exact ⟨(t ∪ elems P, t), mem_fam.mpr ⟨t, ht, y, hyt, P, hPc, rfl⟩,
    Finset.union_subset htS hPS, rfl⟩

/-- Present triples lost by cleaning are at most the number of labels of present members. -/
theorem cnt_le_cnt_clean_add (S : Finset ℕ) (h0 : (0 : ℕ) ∉ S) :
    cnt (tri u v n) S ≤ cnt (tri u v n) (clean g S) +
      (((fam g u v n).filter (fun q => q.1 ⊆ S)).image Prod.snd).card := by
  classical
  unfold cnt
  have hsplit : ∀ t ∈ tri u v n, (if t ⊆ S then (1 : ℝ) else 0) ≤
      (if t ⊆ clean g S then (1 : ℝ) else 0) +
        (if t ∈ ((fam g u v n).filter (fun q => q.1 ⊆ S)).image Prod.snd then 1 else 0) := by
    intro t ht
    by_cases h1 : t ⊆ S
    · by_cases h2 : t ⊆ clean g S
      · rw [if_pos h1, if_pos h2]
        have : (0 : ℝ) ≤ (if t ∈ ((fam g u v n).filter (fun q => q.1 ⊆ S)).image Prod.snd
          then 1 else 0) := by split_ifs <;> norm_num
        linarith
      · obtain ⟨q, hq, hqS, hqt⟩ := exists_present_of_destroyed h0 ht h1 h2
        have hmem : t ∈ ((fam g u v n).filter (fun q => q.1 ⊆ S)).image Prod.snd :=
          Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqS⟩, hqt⟩
        rw [if_pos h1, if_neg h2, if_pos hmem]
        norm_num
    · rw [if_neg h1]
      have a : (0 : ℝ) ≤ (if t ⊆ clean g S then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have b : (0 : ℝ) ≤ (if t ∈ ((fam g u v n).filter (fun q => q.1 ⊆ S)).image Prod.snd
          then 1 else 0) := by split_ifs <;> norm_num
      linarith
  calc _ ≤ ∑ t ∈ tri u v n, ((if t ⊆ clean g S then (1 : ℝ) else 0) +
        (if t ∈ ((fam g u v n).filter (fun q => q.1 ⊆ S)).image Prod.snd then 1 else 0)) :=
        Finset.sum_le_sum hsplit
    _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        apply add_le_add (le_refl _)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_le_card (fun t ht => (Finset.mem_filter.mp ht).2)

end Props

end PliegoFn
