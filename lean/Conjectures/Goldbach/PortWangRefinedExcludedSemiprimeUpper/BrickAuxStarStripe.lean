import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarGrid

/- BrickAuxStarStripe -/
section

/-! Monotone stripe assignment on a variable mesh. The weight bound is
adapted from the Goldbach-Proofs contributors' WeakChenLi2026S2SieveLower.QuadSum
(Apache-2.0). For a shared endpoint use the earliest interval that contains it. -/

open Finset
open scoped Classical
noncomputable section
namespace EXBrick.Star

variable {lo : ℕ → ℕ} {n : ℕ} {P : Finset ℕ} {x w : ℕ → ℝ}

def box (lo : ℕ → ℕ) (n : ℕ) (y : ℝ) : ℕ :=
  ((range n).filter fun j => (lo (j+1):ℝ)/10^6 < y).card

theorem box_mono (lo : ℕ → ℕ) (n : ℕ) : Monotone (box lo n) := by
  intro u v h
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le h⟩

private theorem cut_mono (hg : Grid lo n) {i j : ℕ} (h : i ≤ j) :
    (lo i:ℝ)/10^6 ≤ (lo j:ℝ)/10^6 :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (hg.mono h)) (by positivity)

private theorem box_le (hg : Grid lo n) {y : ℝ} {i : ℕ}
    (hy : y ≤ (lo (i+1):ℝ)/10^6) : box lo n y ≤ i := by
  refine le_trans (card_le_card (t := range i) ?_) (card_range i).le
  intro j hj
  refine mem_range.mpr (lt_of_not_ge fun h => ?_)
  exact (mem_filter.mp hj).2.not_ge (hy.trans (cut_mono hg (Nat.succ_le_succ h)))

theorem box_lt (hg : Grid lo n) {y : ℝ} (hy : y ≤ 0.19829) : box lo n y < n := by
  have hn : n ≠ 0 := by
    intro he
    have h := hg.last
    rw [he,hg.first] at h
    contradiction
  have h : box lo n y ≤ n - 1 := by
    apply box_le hg
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),hg.last]
    exact hy.trans (by norm_num)
  omega

theorem box_mem (hg : Grid lo n) {y : ℝ} (hl : 0.03794 ≤ y) (hu : y ≤ 0.19829) :
    mem lo (box lo n y) y := by
  constructor
  · cases he : box lo n y with
    | zero =>
      rw [hg.first]
      exact (by norm_num : (37940:ℝ)/10^6 ≤ 0.03794).trans hl
    | succ i =>
      by_contra h
      have := box_le hg (i := i) (le_of_not_ge h)
      omega
  · by_contra h
    have hlt := box_lt hg hu
    have hs : range (box lo n y + 1) ⊆ (range n).filter fun j => (lo (j+1):ℝ)/10^6 < y := by
      intro j hj
      have hj' := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        lt_of_le_of_lt (cut_mono hg hj') (lt_of_not_ge h)⟩
    have hbad : box lo n y + 1 ≤ box lo n y :=
      (card_range _).symm.le.trans (card_le_card hs)
    omega

def stripe (lo : ℕ → ℕ) (P : Finset ℕ) (x : ℕ → ℝ) (i : ℕ) : Finset ℕ :=
  P.filter fun p => mem lo i (x p)

theorem stripe_le (hg : Grid lo n) (hm : Wang2.Tail.Measure P x w 0.19829)
    {i : ℕ} (hi : i < n) : ∑ p ∈ stripe lo P x i, w p ≤ wt lo i := by
  have h₁ : (37940:ℝ) ≤ lo i :=
    by exact_mod_cast hg.first.ge.trans (hg.mono (Nat.zero_le i))
  have h₂ : (lo i:ℝ) ≤ lo (i+1) := Nat.cast_le.mpr (hg.mono (Nat.le_succ _))
  have h₃ : (lo (i+1):ℝ) ≤ 198290 :=
    by exact_mod_cast (hg.mono hi).trans hg.last.le
  have hp : (0:ℝ) < lo i := by linarith
  have hb : (0:ℝ) < lo (i+1) := hp.trans_le h₂
  have he : stripe lo P x i = P.filter fun p =>
      (lo i:ℝ)/10^6 ≤ x p ∧ x p ≤ (lo (i+1):ℝ)/10^6 := by
    ext p
    unfold stripe
    rw [mem_filter,mem_filter]
    rfl
  rw [he]
  refine (hm.weights ((lo i:ℝ)/10^6) ((lo (i+1):ℝ)/10^6)
    (by linarith) (by linarith) (by linarith)).trans ?_
  rw [div_div_div_cancel_right₀ (by norm_num : (10:ℝ)^6 ≠ 0)]
  unfold wt
  refine add_le_add ?_ le_rfl
  refine (Real.log_le_sub_one_of_pos (div_pos hb hp)).trans ?_
  rw [sub_div,div_self hp.ne']

end EXBrick.Star
end

end
