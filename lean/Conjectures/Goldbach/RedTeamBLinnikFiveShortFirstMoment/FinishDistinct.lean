import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.FinishDefs

/-! Ordered samples with repetition versus the factorial-weighted subset sum.
Adding one exponent to a distinct tuple either extends a subset or repeats
one of its entries. Recursing gives the binomial coefficient for collisions. -/

noncomputable section
open Finset
namespace Five.Collision

def code (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2^i

private lemma smaller {s t : Finset ℕ} {i : ℕ} (hi : i ∈ t)
    (hs : ∀ j ∈ s, j < i) : code s < code t := by
  have h : s ⊆ range i := fun j hj => mem_range.mpr (hs j hj)
  have he : (∑ j ∈ range i, 2^j : ℕ) + 1 = 2^i := by
    simpa using geom_sum_mul_add (1 : ℕ) i
  have hl : code s ≤ ∑ j ∈ range i, (2:ℕ)^j :=
    sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
  have hu : 2^i ≤ code t := single_le_sum (f := fun j => 2^j) (fun _ _ => Nat.zero_le _) hi
  omega

private lemma comp {s t : Finset ℕ} (he : code s = code t) (hd : Disjoint s t) :
    s = ∅ := by
  by_contra h
  have hs := nonempty_iff_ne_empty.mpr h
  have ht : t.Nonempty := by
    by_contra! ht
    have hh := smaller (s:=t) hs.choose_spec (by simp [ht])
    omega
  have hi := max'_mem s hs
  have hj := max'_mem t ht
  rcases lt_trichotomy (s.max' hs) (t.max' ht) with hlt|heq|hgt
  · exact (smaller hj fun j hj' => (le_max' s j hj').trans_lt hlt).ne he
  · exact disjoint_left.mp hd hi (heq.symm ▸ hj)
  · exact (smaller hi fun j hj' => (le_max' t j hj').trans_lt hgt).ne he.symm

theorem code_injective : Function.Injective code := by
  suffices hs : ∀ s t, code s = code t → s ⊆ t from
    fun s t h => Subset.antisymm (hs s t h) (hs t s h.symm)
  intro s t h
  have a : code (s \ t) + code (s ∩ t) = code s := by
    unfold code
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have b : code (t \ s) + code (s ∩ t) = code t := by
    rw [inter_comm]
    unfold code
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have c := comp (s:=s \ t) (t:=t \ s) (by omega) (by
    exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
  exact sdiff_eq_empty_iff_subset.mp c

private def draws (s : Finset ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, g => g 0
  | k+1, g => ∑ i ∈ s, draws s k (fun m => g (2^i + m))

private def distinct (s : Finset ℕ) (k : ℕ) (g : ℕ → ℝ) : ℝ :=
  (k.factorial : ℝ) * ∑ t ∈ s.powersetCard k, g (code t)

private lemma insert_sum (s : Finset ℕ) {i : ℕ} (hi : i ∈ s) (k : ℕ) (g : ℕ → ℝ) :
    (∑ t ∈ s.powersetCard k with i ∉ t, g (2^i + code t)) =
      ∑ t ∈ s.powersetCard (k+1) with i ∈ t, g (code t) := by
  refine sum_bij' (fun t _ => insert i t) (fun t _ => t.erase i) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hi,ht⟩,
      by rw [card_insert_of_notMem hn, hc]⟩, mem_insert_self _ _⟩
  · intro t ht
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans ht,
      by rw [card_erase_of_mem hn,hc,Nat.add_sub_cancel]⟩, notMem_erase _ _⟩
  · exact fun t ht => erase_insert (mem_filter.mp ht).2
  · exact fun t ht => insert_erase (mem_filter.mp ht).2
  · intro t ht
    unfold code
    rw [sum_insert (mem_filter.mp ht).2]

private lemma split_sum (s : Finset ℕ) (k : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ s, distinct s k (fun m => g (2^i + m))) = distinct s (k+1) g +
      (k.factorial : ℝ) * ∑ i ∈ s, ∑ t ∈ s.powersetCard k with i ∈ t,
        g (2^i + code t) := by
  have h : (∑ i ∈ s, ∑ t ∈ s.powersetCard k with i ∉ t, g (2^i + code t)) =
      ((k+1 : ℕ) : ℝ) * ∑ t ∈ s.powersetCard (k+1), g (code t) := by
    rw [sum_congr rfl (fun i hi => insert_sum s hi k g)]
    simp only [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, hc, nsmul_eq_mul]
  unfold distinct
  simp only [← mul_sum]
  have hh : (∑ i ∈ s, ∑ t ∈ s.powersetCard k, g (2^i + code t)) =
      (∑ i ∈ s, ∑ t ∈ s.powersetCard k with i ∈ t, g (2^i + code t)) +
      ∑ i ∈ s, ∑ t ∈ s.powersetCard k with i ∉ t, g (2^i + code t) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_filter_add_sum_filter_not _ (fun t => i ∈ t) _).symm
  rw [hh,h,Nat.factorial_succ,Nat.cast_mul]
  ring

private lemma distinct_le (s : Finset ℕ) (k : ℕ) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) :
    distinct s k g ≤ draws s k g := by
  induction k generalizing g with
  | zero => simp [distinct, draws, code]
  | succ k ih =>
    rw [draws]
    refine le_trans ?_ (sum_le_sum fun i _ => ih (fun m => g (2^i + m)) (fun _ => hg _))
    rw [split_sum]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hg _))

private def repeats (s : Finset ℕ) (k : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, draws s k (fun m => g (2^i + (2^i + m)))

private lemma step (s : Finset ℕ) (k : ℕ) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) :
    (∑ i ∈ s, distinct s (k+1) (fun m => g (2^i + m))) ≤
      distinct s (k+2) g + ((k+1 : ℕ) : ℝ) * repeats s k g := by
  rw [split_sum, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
  refine add_le_add_right ?_ _
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  unfold repeats
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← insert_sum s hi k (fun m => g (2^i + m))]
  refine le_trans ?_ (distinct_le s k (fun m => g (2^i + (2^i + m))) (fun _ => hg _))
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => hg _) (Nat.cast_nonneg _)

private lemma repeats_succ (s : Finset ℕ) (k : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ s, repeats s k (fun m => g (2^i + m))) = repeats s (k+1) g := by
  unfold repeats
  simp only [draws]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  ext m
  congr 1
  ac_rfl

private lemma comparison (s : Finset ℕ) (k : ℕ) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) :
    draws s (k+2) g ≤ distinct s (k+2) g + ((k+2).choose 2 : ℝ) * repeats s k g := by
  induction k generalizing g with
  | zero =>
    have h : ∀ f, draws s 1 f = distinct s 1 f := by
      intro f
      simp [draws, distinct, powersetCard_one, code]
    rw [draws]
    simp only [h]
    simpa using step s 0 g hg
  | succ k ih =>
    rw [draws]
    refine le_trans (sum_le_sum fun i _ => ih (fun m => g (2^i + m)) (fun _ => hg _)) ?_
    rw [sum_add_distrib, ← mul_sum, repeats_succ]
    refine le_trans (add_le_add_left (step s (k+1) g hg) _) ?_
    rw [Nat.choose_succ_succ (k+2) 1, Nat.choose_one_right, show Nat.succ 1 = 2 by rfl]
    push_cast
    exact le_of_eq (by ring)

theorem five (s : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ i ∈ s, ∑ j ∈ s,
      g (2^a + 2^b + 2^c + 2^i + 2^j)) ≤
    120 * (∑ d ∈ (s.powersetCard 5).image code, g d) +
    10 * (∑ i ∈ s, ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, g (2^i + 2^i + (2^a + 2^b + 2^c))) := by
  rw [sum_image code_injective.injOn]
  have h := comparison s 3 g hg
  norm_num [distinct, repeats, draws, Nat.factorial, Nat.choose, add_assoc] at h
  simpa only [add_assoc] using h

end Five.Collision
