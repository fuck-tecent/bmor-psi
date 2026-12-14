import Mathlib

open MeasureTheory Finset
open scoped Classical
namespace ASingle.MA

/-- A cardinality bound for separated samples controls the outer volume of
the entire exceptional set. No measurability hypothesis on the set is needed. -/
theorem spot_cover {B : Set ℝ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (h : ∀ T : Finset ℝ, (∀ t ∈ T, t ∈ B) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → R ≤ |t-u|) → (T.card : ℝ) ≤ M) :
    (volume B).toReal ≤ 2 * R * M := by
  let P (n : ℕ) := ∃ T : Finset ℝ, T.card = n ∧ (∀ t ∈ T, t ∈ B) ∧
    (∀ t ∈ T, ∀ u ∈ T, t ≠ u → R ≤ |t-u|)
  have hzero : P 0 := ⟨∅, by simp⟩
  obtain ⟨T, hcard, hsub, hsep⟩ := Nat.findGreatest_spec (Nat.zero_le ⌊M⌋₊) hzero
  let I (t : ℝ) := Set.Icc (t-R) (t+R)
  have hcover : B ⊆ ⋃ t ∈ T, I t := by
    intro x hx
    by_contra hn
    have hfar (t : ℝ) (ht : t ∈ T) : R < |x-t| := by
      by_contra! hle
      obtain ⟨ha,hb⟩ := abs_sub_le_iff.mp hle
      exact hn (Set.mem_iUnion₂.mpr ⟨t,ht,Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩)
    have hnew : x ∉ T := by
      intro hxt
      have hxx := hfar x hxt
      rw [sub_self,abs_zero] at hxx
      exact (not_lt_of_ge hR.le) hxx
    have hmem : ∀ t ∈ insert x T, t ∈ B := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact hx
      · exact hsub t ht
    have hpair : ∀ t ∈ insert x T, ∀ u ∈ insert x T, t ≠ u → R ≤ |t-u| := by
      intro t ht u hu hne
      rcases mem_insert.mp ht with rfl | htT <;> rcases mem_insert.mp hu with rfl | huT
      · exact (hne rfl).elim
      · exact (hfar _ huT).le
      · rw [abs_sub_comm]
        exact (hfar _ htT).le
      · exact hsep _ htT _ huT hne
    have hsize := (Nat.le_floor_iff hM).mpr (h _ hmem hpair)
    have hmax := Nat.le_findGreatest (P := P) hsize ⟨insert x T, rfl, hmem, hpair⟩
    rw [← hcard,card_insert_of_notMem hnew] at hmax
    exact (Nat.not_succ_le_self _) hmax
  have hfin : volume (⋃ t ∈ T, I t) ≠ ⊤ :=
    measure_biUnion_ne_top T.finite_toSet fun t _ => by
      unfold I
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
  have hlen (t : ℝ) : volume.real (I t) = 2 * R := by
    unfold I
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  calc
    (volume B).toReal ≤ volume.real (⋃ t ∈ T, I t) := measureReal_mono hcover hfin
    _ ≤ ∑ t ∈ T, volume.real (I t) := measureReal_biUnion_finset_le T I
    _ = 2 * R * (T.card:ℝ) := by simp only [hlen,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ 2 * R * M := mul_le_mul_of_nonneg_left (h T hsub hsep) (by positivity)

end ASingle.MA
