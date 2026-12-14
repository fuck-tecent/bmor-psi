import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixDefs
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixSafe
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadGreedy

/-!
# Packing a stopped set after reserving the marked terms

Insertion sort preserves the comparison between the lower endpoints,
the labels and the upper endpoints, even when their permutations differ.
The running total controls the greedy partition for any two capacities.
-/

noncomputable section
namespace Wang2.Tail.Six

section Order

variable {α β : Type} [LinearOrder α] [LinearOrder β]

private lemma insert_min {z : α} {zs : List α} (hs : (z::zs).Pairwise (· ≤ ·)) (x : α) :
    (z::zs).orderedInsert (· ≤ ·) x =
      min x z :: zs.orderedInsert (· ≤ ·) (max x z) := by
  by_cases h : x ≤ z
  · rw [List.orderedInsert_cons, ite_eq_left h, min_eq_left h, max_eq_right h]
    cases zs with
    | nil => rfl
    | cons y ys =>
      rw [List.orderedInsert_cons_of_le _ _ (List.rel_of_pairwise_cons hs (by simp : y ∈ y::ys))]
  · rw [List.orderedInsert_cons, ite_eq_right h, min_eq_right (le_of_not_ge h),
      max_eq_left (le_of_not_ge h)]

variable {f : α → ℝ} {g : β → ℝ}

private theorem insert_le (hf : Monotone f) (hg : Monotone g)
    {xs : List α} {ys : List β} (h : List.Forall₂ (fun x y => f x ≤ g y) xs ys)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) {x : α} {y : β} (hxy : f x ≤ g y) :
    List.Forall₂ (fun x y => f x ≤ g y) (xs.orderedInsert (· ≤ ·) x)
      (ys.orderedInsert (· ≤ ·) y) := by
  induction h generalizing x y with
  | nil => exact .cons hxy .nil
  | @cons a b as bs hab h ih =>
    rw [insert_min hx, insert_min hy]
    refine .cons ?_ (ih hx.of_cons hy.of_cons ?_)
    · rw [hf.map_min, hg.map_min]
      exact min_le_min hxy hab
    · rw [hf.map_max, hg.map_max]
      exact max_le_max hxy hab

private theorem sort_le (hf : Monotone f) (hg : Monotone g)
    {xs : List α} {ys : List β} (h : List.Forall₂ (fun x y => f x ≤ g y) xs ys) :
    List.Forall₂ (fun x y => f x ≤ g y) (xs.insertionSort (· ≤ ·))
      (ys.insertionSort (· ≤ ·)) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact insert_le hf hg ih (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _) hab

end Order

private theorem sort_bounds {ys : List ℝ} {xs : List (ℕ × ℕ)} (hi : List.Forall₂ InBin ys xs) :
    List.Forall₂ (fun (l : ℕ) (y : ℝ) => (l:ℝ) ≤ 10^6*y) ((xs.map Prod.fst).insertionSort (· ≤ ·))
      (ys.insertionSort (· ≤ ·)) ∧
    List.Forall₂ (fun (y : ℝ) (u : ℕ) => 10^6*y ≤ (u:ℝ)) (ys.insertionSort (· ≤ ·))
      ((xs.map Prod.snd).insertionSort (· ≤ ·)) := by
  have hf : Monotone (fun n : ℕ => (n:ℝ)) := fun _ _ h => Nat.cast_le.mpr h
  have hg : Monotone (fun y : ℝ => 10^6*y) :=
    fun _ _ h => mul_le_mul_of_nonneg_left h (by norm_num)
  refine ⟨sort_le hf hg ?_,sort_le hg hf ?_⟩
  · induction hi with
    | nil => exact .nil
    | cons h _ ih => exact .cons h.1 ih
  · induction hi with
    | nil => exact .nil
    | cons h _ ih => exact .cons h.2 ih

private lemma sum_lb (x : ℝ) (xs : List ℝ) (h : ∀ y ∈ xs, x ≤ y) :
    xs.length * x ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
    linarith [h y (by simp), ih (fun z hz => h z (by simp [hz]))]

private lemma walk_cover {a r : ℕ} {ls us : List ℕ} {ys : List ℝ}
    {s : Multiset ℝ} {δ : ℝ}
    (hl : List.Forall₂ (fun (l : ℕ) (y : ℝ) => (l:ℝ) ≤ 10^6*y) ls ys)
    (hu : List.Forall₂ (fun (y : ℝ) (u : ℕ) => 10^6*y ≤ (u:ℝ)) ys us)
    (hs : walk r a ls us = true) (ho : ys.Pairwise (· ≤ ·))
    (hc : Quad.Cover δ s) (ha : (a:ℝ) ≤ 10^6*(s.sum + δ))
    (hm : 10^6*(ys.sum + s.sum + δ) + r ≤ 580020) :
    Quad.Cover δ (s + (ys : Multiset ℝ)) := by
  induction hl generalizing a us s with
  | nil => simpa using hc
  | @cons l y ls ys hly hl ih =>
    cases hu with
    | @cons _ u _ us hyu hu =>
      simp only [walk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
      rw [List.sum_cons] at hm
      have hy : y ≤ s.sum + δ := by
        rcases hs.1 with h|h
        · have he : (u:ℝ) ≤ a := by exact_mod_cast h
          linarith
        · rw [hl.length_eq] at h
          have he : (580020:ℝ) ≤ (a:ℝ) * (ys.length + 2 : ℝ) + r := by exact_mod_cast h
          have hlo := sum_lb y ys (List.pairwise_cons.mp ho).1
          by_contra! hn
          have hz := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) ys.length)
          have hx := mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg (α:=ℝ) ys.length)
          linarith only [he, hz, hx, ha, hm, hlo, hn]
      change Quad.Cover δ (s + (y ::ₘ (ys : Multiset ℝ)))
      rw [Multiset.add_cons, ← Multiset.cons_add]
      refine ih hu hs.2 ho.of_cons (Quad.cover_cons hc hy) ?_ ?_
      · rw [Nat.cast_add, Multiset.sum_cons]
        linarith
      · rw [Multiset.sum_cons]
        linarith

theorem fits_of_safe_seed {a r : ℕ} {xs : List (ℕ × ℕ)} {ys b c s : List ℝ} {A t : ℝ}
    (hs : safe a r xs = true) (hi : List.Forall₂ InBin ys xs)
    (hcov : Quad.Cover t (s:Multiset ℝ)) (ht : 0 ≤ t)
    (hsa : (a:ℝ) ≤ 10^6*(s.sum + t))
    (ha : 0.02397 ≤ A) (ha' : A ≤ 0.41747)
    (hr : (r:ℝ) ≤ 10^6*(b.sum+c.sum)) (hr' : b.sum+c.sum ≤ 0.16255)
    (hc : 0 ≤ c.sum) (hk : b.sum+2*c.sum ≤ 0.17745)
    (hm : s.sum+ys.sum+b.sum+c.sum + t ≤ 0.58002)
    (hg : 0.1602 ≤ b.sum+2*c.sum+2*(0.58002-(s.sum+ys.sum+b.sum+c.sum)-t)) :
    Wang2.Sort.fits (↑(s ++ ys ++ b ++ c) : Multiset ℝ) A (0.58002-A) 0.1602 0.17745 := by
  rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add]
  by_cases hu : A ≤ s.sum + ys.sum + t
  · obtain ⟨hl,hup⟩ := sort_bounds hi
    have cov := walk_cover hl hup hs (List.pairwise_insertionSort _ _) hcov hsa (by
      rw [(List.perm_insertionSort _ ys).sum_eq]
      change 10^6*(ys.sum+s.sum+t)+(r:ℝ) ≤ _
      linarith only [hr,hm])
    rw [Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ ys)] at cov
    refine Quad.fits_of_cover _ b c A (0.58002-A) 0.1602 0.17745 t cov (by linarith) ?_ ?_ ?_ hk
    · rw [Multiset.sum_add]
      exact hu
    · rw [Multiset.sum_add]
      change t + (s.sum + ys.sum) + b.sum + c.sum ≤ _
      linarith
    · rw [Multiset.sum_add]
      change _ + 2 * (t + (s.sum + ys.sum) + b.sum + c.sum - A - _) ≤ b.sum + 2*c.sum
      linarith
  · refine ⟨(s:Multiset ℝ) + ys,0,b,c,by rw [add_zero],?_,?_,hk,?_⟩
    · rw [Multiset.sum_add]
      change s.sum + ys.sum ≤ A
      linarith
    · rw [Multiset.sum_zero]
      change 0 + b.sum + c.sum ≤ _
      linarith
    · rw [Multiset.sum_zero]
      change _ ≤ b.sum+2*c.sum+2*(_-(0+b.sum+c.sum))
      linarith

theorem fits_of_safe {a r : ℕ} {xs : List (ℕ × ℕ)} {ys b c : List ℝ} {A : ℝ}
    (hs : safe a r xs = true) (hi : List.Forall₂ InBin ys xs)
    (ha : 0.02397 ≤ A) (ha' : A ≤ 0.41747)
    (hr : (r:ℝ) ≤ 10^6*(b.sum+c.sum)) (hr' : b.sum+c.sum ≤ 0.16255)
    (hc : 0 ≤ c.sum) (hk : b.sum+2*c.sum ≤ 0.17745)
    (hm : ys.sum+b.sum+c.sum + a / (10^6:ℝ) ≤ 0.58002)
    (hg : 0.1602 ≤ b.sum+2*c.sum+2*(0.58002-(ys.sum+b.sum+c.sum)-a/(10^6:ℝ))) :
    Wang2.Sort.fits (↑(ys ++ b ++ c) : Multiset ℝ) A (0.58002-A) 0.1602 0.17745 := by
  simpa only [List.nil_append] using fits_of_safe_seed (s:=[]) (t:=a/(10^6:ℝ))
    hs hi (Quad.cover_zero _) (by positivity) (by rw [List.sum_nil]; linarith)
    ha ha' hr hr' hc hk (by simpa using hm) (by simpa using hg)

end Wang2.Tail.Six
end
