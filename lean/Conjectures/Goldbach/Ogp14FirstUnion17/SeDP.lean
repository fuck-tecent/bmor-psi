import Conjectures.Goldbach.Ogp14FirstUnion17.SeCore

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace FirstUnion.Seventeen

def row (s : ℕ) [Fact s.Prime] (t : ℤ) : Fin s := (ZMod.finEquiv s).symm (t : ZMod s)

def bins (s : ℕ) [Fact s.Prime] (T : Finset ℤ) : Fin s → Fin (T.card+1) :=
  fun j => ⟨(T.filter fun t => row s t = j).card,Nat.lt_succ_of_le (card_filter_le _ _)⟩

lemma bins_mem (s : ℕ) [Fact s.Prime] (T : Finset ℤ) :
    bins s T ∈ Artin190.parts s T.card := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa [bins] using sum_card_fiberwise_eq_card_filter T univ (row s)

lemma bins_image (s : ℕ) [Fact s.Prime] (T : Finset ℤ) :
    (univ.filter fun j => 0 < (bins s T j).val) = T.image (row s) := by
  ext j
  simp [bins,card_pos,Finset.Nonempty,mem_image]

def vanishes (s : ℕ) [Fact s.Prime] (a : Fin 6 → ZMod s) (x : ZMod s) :=
  (∑ k : Fin 6, a k * x^k.val) = 0

def rootRows (s : ℕ) [Fact s.Prime] (T : Finset ℤ) (a : Fin 6 → ZMod s) :=
  (T.image (row s)).filter fun j => (∑ k : Fin 6, a k * (ZMod.finEquiv s j)^k.val) = 0

lemma root_count (s : ℕ) [Fact s.Prime] (T : Finset ℤ) (J : Finset (Fin s))
    (hj : J ⊆ T.image (row s)) :
    (((univ.filter fun a : Fin 6 → ZMod s => a ≠ 0 ∧ rootRows s T a = J).card : ℕ) : ℤ) =
    Artin190.w s (T.image (row s)).card J.card := by
  let e := ZMod.finEquiv s
  have key := (Artin190.exact_distribution s ((T.image (row s)).image e)).1
    (J.image e) (image_mono e hj)
  dsimp only at key
  simp only [card_image_of_injective _ e.injective, filter_image, image_inj e.injective] at key
  simp only [rootRows, filter_image]
  exact key

lemma root_card (s : ℕ) [Fact s.Prime] (T : Finset ℤ) (a : Fin 6 → ZMod s) :
    (prune s T a).card = T.card - ∑ j ∈ rootRows s T a, (bins s T j).val := by
  unfold bins
  simp only [sum_card_fiberwise_eq_card_filter]
  have eq : (T.filter fun i => row s i ∈ rootRows s T a) =
      (T.filter fun i : ℤ => vanishes s a (i : ZMod s)) := by
    apply filter_congr
    intro i hi
    rw [rootRows,mem_filter, and_iff_right (mem_image_of_mem (row s) hi)]
    simp only [row,RingEquiv.apply_symm_apply,vanishes]
  rw [eq]
  have h := card_filter_add_card_filter_not (s := T) (fun i : ℤ => vanishes s a (i : ZMod s))
  unfold prune
  unfold vanishes at h ⊢
  rw [add_comm] at h
  refine Eq.trans ?_ (Nat.sub_eq_of_eq_add h.symm).symm
  congr 1
  ext t
  simp [ne_eq]

lemma group_rows (s : ℕ) [Fact s.Prime] (T : Finset ℤ) (h : ℕ → ℚ) :
    ∑ a : Fin 6 → ZMod s with a ≠ 0, h (prune s T a).card =
      ∑ J ∈ (T.image (row s)).powerset, (Artin190.w s (T.image (row s)).card J.card : ℚ) *
        h (T.card - ∑ j ∈ J, (bins s T j).val) := by
  have maps : ∀ a ∈ (univ.filter fun a : Fin 6 → ZMod s => a ≠ 0),
      rootRows s T a ∈ (T.image (row s)).powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun J hJ => ?_
  have count := root_count s T J (mem_powerset.mp hJ)
  rw [filter_filter, ← count, Int.cast_natCast]
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun a ha => ?_
  rw [root_card,(mem_filter.mp ha).2.2]

lemma step_bound (s : ℕ) [hp : Fact s.Prime] (S : Finset ℕ) (hne : s ∉ S)
    (h : ℕ → ℚ) (hzero : h 0 = 0) (lower : ∀ U, h (Finset.card U) ≤ value S U)
    (T : Finset ℤ) (hnon : 0 ≤ value (insert s S) T) :
    Artin190.step s h T.card ≤ value (insert s S) T := by
  rw [Artin190.step]
  split
  · exact hnon
  split
  next hpart =>
    refine (inf'_le _ (bins_mem s T)).trans ?_
    rw [value_insert s S hne,Artin190.score]
    rw [bins_image,← group_rows]
    obtain ⟨u,v,_⟩ := coef_pos s hp.out
    refine add_le_add (mul_le_mul_of_nonneg_left (lower T) u)
      (mul_le_mul_of_nonneg_left ?_ v)
    have pos0 : 0 ≤ value S (prune s T 0) := by
      refine le_trans ?_ (lower _)
      have he : prune s T 0 = ∅ := by simp [prune]
      rw [he,card_empty,hzero]
    refine (sum_le_sum (fun a _ => lower (prune s T a))).trans ?_
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro a ha hn
    have eq : a = 0 := by simpa [ha] using hn
    exact eq.symm ▸ pos0
  · exact hnon
end FirstUnion.Seventeen
end
