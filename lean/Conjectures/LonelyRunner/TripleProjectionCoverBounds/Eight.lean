import Conjectures.LonelyRunner.TripleProjectionCoverBounds.Pair

open Set MeasureTheory
namespace TripleCover
noncomputable section

variable {a : Idx → ℤ} {c : Idx → ℕ} {S : Set ℝ}

def Spread (S : Set ℝ) (a : Idx → ℤ) (c : Idx → ℕ) :=
  ∀ t ∈ S, t ∈ Ioo (0:ℝ) 1 ∧ ∃ d : ℝ, 0 < d ∧ d < 43/800 ∧ Broad a c t d

theorem measure_aux (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (hS : Spread S a c)
    (hs : (triples c).card = 8) {i j : Idx} (hne : i ≠ j) (hi : c i < 3) (hj : c j < 3)
    (m : ℤ) (hm : 0 < m) (he : m * (c i:ℤ) = c j)
    (hw : m * width (c i) + width (c j) ≤ 1/6)
    (h0 : 0 < m*width (c i) + width (c j) - m*(7/150)) :
    volume.real S ≤ 4 * (m*width (c i) + width (c j) - m*(7/150)) := by
  apply win_bound S (m * a i - a j) _ h0
  · have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    linarith
  intro t ht
  obtain ⟨hi',d,hd,hd',hb⟩ := hS t ht
  exact ⟨hi',pair_window hc hb hs hne hi hj hd hd' hm he hw⟩

theorem eight (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (hS : Spread S a c)
    (hs : (triples c).card = 8) (i j : Idx) (hne : i ≠ j) (hi : c i < 3) (hj : c j < 3) :
    (c i = 1 ∧ c j = 1 → volume.real S ≤ 67/300) ∧
    (c i ≠ c j → volume.real S ≤ 37/150) ∧
    (c i = 2 ∧ c j = 2 → volume.real S ≤ 7/30) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨e,f⟩
    refine (measure_aux hc hS hs hne hi hj 1 (by decide) ?_ ?_ ?_).trans ?_
    all_goals norm_num [width,e,f]
  · intro h
    have hi' := (hc i).1
    have hj' := (hc j).1
    have hor : (c i = 1 ∧ c j = 2) ∨ (c i = 2 ∧ c j = 1) := by omega
    rcases hor with ⟨e,f⟩ | ⟨e,f⟩
    · refine (measure_aux hc hS hs hne hi hj 2 (by decide) ?_ ?_ ?_).trans ?_
      all_goals norm_num [width,e,f]
    · refine (measure_aux hc hS hs hne.symm hj hi 2 (by decide) ?_ ?_ ?_).trans ?_
      all_goals norm_num [width,e,f]
  · rintro ⟨e,f⟩
    refine (measure_aux hc hS hs hne hi hj 1 (by decide) ?_ ?_ ?_).trans ?_
    all_goals norm_num [width,e,f]

theorem nine (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (hS : Spread S a c)
    (hs : (triples c).card = 9) : S = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  intro t ht
  obtain ⟨_,d,hd,hd',hb⟩ := hS t ht
  obtain ⟨y,hy,_⟩ := hole (triples c) a t 1 0 (1/100) d hd (by linarith)
    (by decide) (by norm_num) (by rw [hs]; push_cast; linarith)
  obtain ⟨i,hir,hi⟩ := projected hc hb (by omega) y
  exact hy i hir hi

end
end TripleCover
