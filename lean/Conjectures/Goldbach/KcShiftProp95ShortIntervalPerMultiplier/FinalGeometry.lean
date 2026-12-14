import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Born
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
namespace KcShift95
open scoped BigOperators
open Finset Classical
open KcShiftP71
noncomputable section

def weightSum (R : Finset ℕ) (f : ℕ → ℝ) (u v : ℝ) : ℝ :=
  ∑ p ∈ R, if u ≤ (p:ℝ) ∧ (p:ℝ) ≤ v then f p else 0

def pairCoeff (x : ℝ) (N : ℤ) (a p : ℕ) : ℝ :=
  ∑ q ∈ rng x N, if p.Prime ∧ q.Prime ∧ (p:ℤ)-N = (a:ℤ)*(q:ℤ)
    then Real.log (p:ℝ)*Real.log (q:ℝ) else 0

def pairCount (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  weightSum (rng x N) (pairCoeff x N a) u v

def err (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  pairCount x N a u v-Sa N a*(v-u)/(a:ℝ)

lemma pairCount_unfold (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) :
    pairCount x N a u v = ∑ p ∈ rng x N,∑ q ∈ rng x N,
      if p.Prime ∧ q.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) ≤ v ∧ (p:ℤ)-N = (a:ℤ)*(q:ℤ)
        then Real.log (p:ℝ)*Real.log (q:ℝ) else 0 := by
  unfold pairCount weightSum pairCoeff
  refine sum_congr rfl fun p _ => ?_
  by_cases h : u ≤ (p:ℝ) ∧ (p:ℝ) ≤ v
  · rw [if_pos h]
    exact sum_congr rfl fun q _ => by simp [h.1,h.2]
  · rw [if_neg h]
    symm
    exact sum_eq_zero fun q _ => if_neg fun h' => h ⟨h'.2.2.1,h'.2.2.2.1⟩

def Cut (c : ℝ) : Prop := ∀ p : ℕ, (p:ℝ) ≠ c

lemma halfInt_cut (v : ℝ) : Cut ((⌊v⌋₊:ℝ)+1/2) := by
  intro p hp
  have h : (p:ℝ)*2 = (⌊v⌋₊:ℝ)*2+1 := by linarith
  have h' : p*2 = ⌊v⌋₊*2+1 := by exact_mod_cast h
  omega

lemma weightSum_zero {R : Finset ℕ} {f : ℕ → ℝ} {c : ℝ} (hc : Cut c) :
    weightSum R f c c = 0 := by
  unfold weightSum
  exact sum_eq_zero fun p _ => if_neg fun h => hc p (le_antisymm h.2 h.1)

lemma err_zero (x : ℝ) (N : ℤ) (a : ℕ) {c : ℝ} (hc : Cut c) :
    err x N a c c = 0 := by
  simp [err,pairCount,weightSum_zero hc]

lemma weightSum_cut {R : Finset ℕ} {f : ℕ → ℝ} {u v c : ℝ} (hc : Cut c) :
    weightSum R f u v =
      weightSum R f (min u c) (min v c)+weightSum R f (max u c) (max v c) := by
  unfold weightSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases lt_or_gt_of_ne (hc p) with hp | hp
  · simp [min_le_iff,le_min_iff,le_max_iff,max_le_iff,hp.le,not_le_of_gt hp]
  · simp [min_le_iff,le_min_iff,le_max_iff,max_le_iff,hp.le,not_le_of_gt hp]

lemma err_cut (x : ℝ) (N : ℤ) (a : ℕ) {u v c : ℝ} (hc : Cut c) :
    err x N a u v =
      err x N a (min u c) (min v c)+err x N a (max u c) (max v c) := by
  unfold err pairCount
  rw [weightSum_cut hc (u := u) (v := v)]
  have h (t : ℝ) : min t c+max t c=t+c := min_add_max _ _
  linear_combination (Sa N a/(a:ℝ))*(h v-h u)

lemma clipped_lengths {u v c l : ℝ} (huv : u ≤ v) (hl : v-u ≤ l) :
    min u c ≤ min v c ∧ max u c ≤ max v c ∧
      min v c-min u c ≤ l ∧ max v c-max u c ≤ l := by
  have hm := min_le_min_right c huv
  have hM := max_le_max_right c huv
  have h (t : ℝ) : min t c+max t c=t+c := min_add_max _ _
  exact ⟨hm,hM,by linarith [h u,h v],by linarith [h u,h v]⟩

lemma cells_contain {x l b : ℝ} (hl : 0 < l) (hx : b ≤ x-l) (hb : 0 ≤ b)
    (u v : ℕ → ℝ) (h : ∀ a, b ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a-u a ≤ l) :
    ∃ T : ℕ → ℝ × ℝ, Wide.Born.IsCells x l T ∧
      (∀ a, b ≤ (T a).1 ∧ (T a).1 ≤ u a ∧ v a ≤ (T a).2) := by
  let T := fun a : ℕ => (min (u a) (x-l),min (u a) (x-l)+l)
  have hp : 0 < x := by linarith
  refine ⟨T,⟨hl,by linarith,?_⟩,?_⟩
  · intro a
    have h0 : 0 ≤ min (u a) (x-l) := hb.trans (le_min (h a).1 hx)
    have h1 := min_le_right (u a) (x-l)
    exact ⟨h0,by change min (u a) (x-l) ≤ min (u a) (x-l)+l; linarith,
      by change min (u a) (x-l)+l ≤ x; linarith,by dsimp [T]; ring⟩
  · intro a
    obtain ⟨hu,huv,hv,hlen⟩ := h a
    exact ⟨le_min hu hx,min_le_left _ _,by change v a ≤ min (u a) (x-l)+l; rw [← min_add_add_right]; exact le_min (by linarith) (by linarith)⟩

lemma abs_sum_from_subset (s : Finset ℕ) (f : ℕ → ℝ) (B : ℝ)
    (h : ∀ t ⊆ s, |∑ a ∈ t,f a| ≤ B) :
    (∑ a ∈ s,|f a|) ≤ 2*B := by
  let pos := s.filter fun a => 0 ≤ f a
  let neg := s.filter fun a => ¬ 0 ≤ f a
  have hdis : Disjoint pos neg :=
    disjoint_left.mpr fun a ha hb => (mem_filter.mp hb).2 (mem_filter.mp ha).2
  have hu : pos ∪ neg = s := by
    ext a
    simp only [pos,neg,mem_union,mem_filter]
    tauto
  rw [← hu,sum_union hdis]
  have hp : (∑ a ∈ pos,|f a|) = ∑ a ∈ pos,f a :=
    sum_congr rfl fun a ha => abs_of_nonneg (mem_filter.mp ha).2
  have hn : (∑ a ∈ neg,|f a|) = -(∑ a ∈ neg,f a) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun a ha => abs_of_nonpos (le_of_not_ge (mem_filter.mp ha).2)
  rw [hp,hn]
  have hp := (abs_le.mp (h pos (filter_subset _ _))).2
  have hn := (abs_le.mp (h neg (filter_subset _ _))).1
  linarith

end
end KcShift95
