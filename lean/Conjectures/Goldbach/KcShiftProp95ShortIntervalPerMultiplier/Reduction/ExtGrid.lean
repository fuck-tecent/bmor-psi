import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.BadExt
namespace KcShift95.Reduction
open scoped BigOperators
open Classical MeasureTheory KcSec10.W
noncomputable section

/-- Fixed shift: the second ratio is a uniformly small perturbation of `-r`.
This allows one-dimensional rather than three-dimensional fibre cells. -/
def extGrid (G : ℕ) (ε : ℝ) (pos : Bool) (P : ℝ → Prop) : Finset ℕ :=
  (Finset.range G).filter (fun i => ∃ r s : ℝ,
    (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
    (if pos then 0 ≤ s ∧ s ≤ ε else -ε ≤ s ∧ s ≤ 0) ∧ ¬ P (-r + s))

theorem extGrid_card_le (G : ℕ) (hG : 1 ≤ G) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hεG : ε ≤ 16 / (G : ℝ)) (pos : Bool) (P : ℝ → Prop)
    (hper : ∀ r : ℝ, ∀ m : ℤ, P (r + m) ↔ P r) (μ : ℝ)
    (hmeas : volume.real (Set.Icc (0 : ℝ) 1 ∩ {r | ¬ P r}) ≤ μ)
    (Z : Finset ℝ) (hZ01 : ∀ z ∈ Z, 0 ≤ z ∧ z < 1)
    (hsw : ∀ r r' : ℝ, r ≤ r' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (r ≤ z + m ∧ z + m ≤ r')) →
      (P r ↔ P r')) :
    ((extGrid G ε pos P).card : ℝ) ≤ (G : ℝ) * μ + 54 * (Z.card : ℝ) := by
  cases pos with
  | true =>
    have hsub : extGrid G ε true P ⊆ badSlice G 0 ε P := by
      intro i hi
      simp only [extGrid, Finset.mem_filter, Bool.true_eq, ↓reduceIte] at hi
      obtain ⟨hi, r, s, hr0, hr1, hs, hp⟩ := hi
      exact Finset.mem_filter.mpr ⟨hi, -r+s, by linarith, by linarith, hp⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (badSlice_card_le G hG 0 ε le_rfl hε0 hε1 (by simpa) P hper μ hmeas Z hZ01 hsw)
  | false =>
    have hsub : extGrid G ε false P ⊆ badSlice G (1-ε) 1 P := by
      intro i hi
      simp only [extGrid, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte] at hi
      obtain ⟨hi, r, s, hr0, hr1, hs, hp⟩ := hi
      have hp' : ¬ P (-r+s+1) := by
        intro h
        have he : P (-r+s+1) ↔ P (-r+s) := by simpa using hper (-r+s) 1
        exact hp (he.mp h)
      exact Finset.mem_filter.mpr ⟨hi, -r+s+1, by linarith, by linarith, hp'⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (badSlice_card_le G hG (1-ε) 1 (by linarith) (by linarith) le_rfl (by linarith)
        P hper μ hmeas Z hZ01 hsw)

lemma actual_shift_small (N A B x y ε : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hx : A ≤ x) (hy : B ≤ y) (hε : |N| / (A * B) ≤ ε) :
    if decide (0 ≤ N) then 0 ≤ N / (x*y) ∧ N / (x*y) ≤ ε
      else -ε ≤ N / (x*y) ∧ N / (x*y) ≤ 0 := by
  have hxy : 0 < x*y := mul_pos (hA.trans_le hx) (hB.trans_le hy)
  have hxyAB : A*B ≤ x*y := mul_le_mul hx hy hB.le (hA.trans_le hx).le
  have hbound : |N/(x*y)| ≤ ε := by
    rw [abs_div, abs_of_pos hxy]
    exact (div_le_div_of_nonneg_left (abs_nonneg N) (mul_pos hA hB) hxyAB).trans hε
  split_ifs with h
  · have hN : 0 ≤ N := of_decide_eq_true h
    exact ⟨div_nonneg hN hxy.le, (abs_le.mp hbound).2⟩
  · have hN : N ≤ 0 := le_of_not_ge (by simpa using h)
    exact ⟨(abs_le.mp hbound).1, div_nonpos_of_nonpos_of_nonneg hN hxy.le⟩

lemma actual_mem_extGrid (G : ℕ) (hG : 1 ≤ G) (N A B x y r ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hx : A ≤ x) (hy : B ≤ y)
    (hε : |N| / (A*B) ≤ ε) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (P : ℝ → Prop) (hper : ∀ r : ℝ, ∀ m : ℤ, P (r + m) ↔ P r)
    (hp : ¬ P (Int.fract (-r + N/(x*y)))) :
    ⌊r * G⌋₊ ∈ extGrid G ε (decide (0 ≤ N)) P := by
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hrG : 0 ≤ r*G := mul_nonneg hr0 hGr.le
  have hfloor : (⌊r*G⌋₊ : ℝ) ≤ r*G := Nat.floor_le hrG
  have hceil : r*G < (⌊r*G⌋₊ : ℝ)+1 := Nat.lt_floor_add_one _
  have hiG : ⌊r*G⌋₊ < G := (Nat.floor_lt hrG).mpr (by nlinarith)
  have hp' : ¬ P (-r + N/(x*y)) := by
    intro h
    apply hp
    have e : Int.fract (-r+N/(x*y)) + (⌊-r+N/(x*y)⌋ : ℤ) = -r+N/(x*y) := by
      rw [Int.fract]; ring
    exact (hper _ _).mp (e ▸ h)
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiG, r, N/(x*y), ?_, ?_,
    actual_shift_small N A B x y ε hA hB hx hy hε, hp'⟩
  · exact (div_le_iff₀ hGr).mpr hfloor
  · exact (le_div_iff₀ hGr).mpr hceil.le
end
end KcShift95.Reduction
