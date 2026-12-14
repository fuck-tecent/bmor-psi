import Conjectures.LonelyRunner.TripleProjectionCoverBounds.Base
import Conjectures.LonelyRunner.ForbiddenTimeMaximum

open MeasureTheory Set
namespace TripleCover
noncomputable section

def arc (w b h : ℝ) := {t ∈ Ioo (0:ℝ) 1 | near (w * t + b) h}

theorem arc_finite (w b h : ℝ) : volume (arc w b h) ≠ ⊤ :=
  (measure_mono (show arc w b h ⊆ Ioo (0:ℝ) 1 from fun _ ht => ht.1)).trans_lt
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) |>.ne

theorem arc_bound (w : ℤ) (b h : ℝ) (hw : 0 < w) (hh : 0 < h) (hs : 2*h ≤ 1) :
    volume.real (arc w b h) ≤ 2*h := by
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have inc : arc w b h ⊆ {t ∈ Icc (0:ℝ) (0 + 1) | Forbidden.rho (w*t+b) < h} := by
    rintro t ⟨⟨h0,h1⟩,ht⟩
    exact ⟨⟨h0.le,by linarith⟩, (near_iff _ _).mp ht⟩
  refine (measureReal_mono inc (measure_ne_top_of_subset (fun t ht => ht.1)
    (show volume (Icc (0:ℝ) (0 + 1)) ≠ ⊤ by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))).trans ?_
  change Forbidden.duration 0 1 w h b ≤ 2*h
  rw [Forbidden.rescale (by norm_num) hw', div_le_iff₀ hw', mul_one]
  refine (Forbidden.maximum_bound hh hs _ _).trans ?_
  rw [Int.floor_intCast, Int.fract_intCast, min_eq_left (by linarith)]
  simp

theorem near_neg {x h : ℝ} (hx : near x h) : near (-x) h := by
  obtain ⟨n,hn⟩ := hx
  exact ⟨-n,by simpa only [Int.cast_neg,neg_sub_neg,abs_sub_comm] using hn⟩

theorem no_zero {h : ℝ} (hh : h < 1/3) : ¬ Window 0 h := by
  intro q
  rcases q with ⟨n,hn⟩|⟨n,hn⟩ <;> rw [abs_lt] at hn
  · have h0 : (0:ℝ) < n := by linarith
    have h1 : (n:ℝ) < 1 := by linarith
    norm_cast at h0 h1
    omega
  · have h0 : (-1:ℝ) < n := by linarith
    have h1 : (n:ℝ) < 0 := by linarith
    norm_cast at h0 h1
    omega

theorem win_bound (S : Set ℝ) (w : ℤ) (h : ℝ)
    (hh : 0 < h) (hs : h < 1/3)
    (hw : ∀ t ∈ S, t ∈ Ioo (0:ℝ) 1 ∧ Window (w*t) h) :
    volume.real S ≤ 4*h := by
  rcases lt_trichotomy w 0 with hw'|hw'|hw'
  · have inc : S ⊆ arc (-w:ℤ) (1/3) h ∪ arc (-w:ℤ) (-1/3) h := by
      intro t ht
      obtain ⟨hI,ha|ha⟩ := hw t ht
      · right
        exact ⟨hI,by rw [Int.cast_neg,show -(w:ℝ)*t+ -1/3 = -(w*t+1/3) by ring]; exact near_neg ha⟩
      · left
        exact ⟨hI,by rw [Int.cast_neg,show -(w:ℝ)*t+1/3 = -(w*t-1/3) by ring]; exact near_neg ha⟩
    refine (measureReal_mono inc (measure_union_ne_top (arc_finite _ _ _) (arc_finite _ _ _))).trans
      ((measureReal_union_le _ _).trans ?_)
    linarith [arc_bound (-w) (1/3) h (by omega) hh (by linarith),
      arc_bound (-w) (-1/3) h (by omega) hh (by linarith)]
  · subst w
    have hempty : S = ∅ := eq_empty_of_forall_notMem fun t ht =>
      (no_zero hs) (by simpa using (hw t ht).2)
    rw [hempty,measureReal_empty]
    positivity
  · have inc : S ⊆ arc w (1/3) h ∪ arc w (-1/3) h := by
      intro t ht
      obtain ⟨hI,ha|ha⟩ := hw t ht
      · exact Or.inl ⟨hI,ha⟩
      · exact Or.inr ⟨hI,by rw [show (w:ℝ)*t+ -1/3 = w*t-1/3 by ring]; exact ha⟩
    refine (measureReal_mono inc (measure_union_ne_top (arc_finite _ _ _) (arc_finite _ _ _))).trans
      ((measureReal_union_le _ _).trans ?_)
    linarith [arc_bound w (1/3) h hw' hh (by linarith),
      arc_bound w (-1/3) h hw' hh (by linarith)]

abbrev Idx := Fin 11

def misses (T : Finset Idx) (a : Idx → ℤ) (t y d : ℝ) :=
  ∀ i ∈ T, ¬ near (y + a i * t) d

theorem hole (T : Finset Idx) (a : Idx → ℤ) (t : ℝ) (m : ℤ) (b h d : ℝ)
    (hd : 0 < d) (hd1 : 2*d ≤ 1) (hm : 0 < m) (hh : 0 < h)
    (hbudget : (T.card:ℝ) * (2*d) + 2*h < 1) :
    ∃ y : ℝ, misses T a t y d ∧ ¬ near (m*y+b) h := by
  let A (i : Idx) := arc 1 (a i*t) d
  let U := ⋃ i ∈ T, A i
  have hu : U ⊆ Ioo (0:ℝ) 1 := by
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hy
    exact hi.1
  have hu' : volume U ≠ ⊤ := measure_ne_top_of_subset hu
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hb : volume.real U ≤ (T.card:ℝ) * (2*d) := by
    refine (measureReal_biUnion_finset_le T A).trans ?_
    calc
      _ ≤ ∑ _i ∈ T, (2*d:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [A] using (arc_bound 1 (a i*t) d (by norm_num) hd hd1)
      _ = _ := by simp
  have h0 : 0 ≤ (T.card:ℝ) * (2*d) := by positivity
  have ha := arc_bound m b h hm hh (by linarith)
  by_contra! he
  have inc : Ioo (0:ℝ) 1 ⊆ U ∪ arc m b h := by
    intro y hy
    by_cases hy' : misses T a t y d
    · exact Or.inr ⟨hy,he y hy'⟩
    · unfold misses at hy'
      push Not at hy'
      obtain ⟨i,hi,hh'⟩ := hy'
      exact Or.inl (mem_iUnion₂.mpr ⟨i,hi,hy,by simpa using hh'⟩)
  have ht := (measureReal_mono inc (measure_union_ne_top hu' (arc_finite _ _ _))).trans
    (measureReal_union_le _ _)
  rw [Real.volume_real_Ioo] at ht
  linarith [le_max_left (1-(0:ℝ)) 0]

end
end TripleCover
