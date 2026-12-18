import Conjectures.BrownianBuriedPoints.Splice.LocalAccess
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Finset.Sort

namespace Conjectures.BrownianBuriedPoints.LocalAccessMain

noncomputable section

open Set Topology Conjectures.BrownianBuriedPoints.GridAccess
  Conjectures.BrownianBuriedPoints.LocalAccess

/-! ### Part A: Dual-ring midpoint path and crossing geometry -/

def dualEdgeMid (L t : ℕ) : ℂ :=
  if t < 6 * L + 1 then
    ((-(3 * (L : ℤ)) + (t : ℤ) : ℤ) : ℂ) +
      (((-(3 * (L : ℤ)) - 1 : ℤ) : ℝ) + 1 / 2 : ℝ) * Complex.I
  else if t < 2 * (6 * L + 1) then
    ((((3 * (L : ℤ) : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) +
      ((-(3 * (L : ℤ)) + ((t : ℤ) - (6 * (L : ℤ) + 1)) : ℤ) : ℂ) * Complex.I
  else if t < 3 * (6 * L + 1) then
    ((3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)) : ℤ) : ℂ) +
      ((((3 * (L : ℤ) : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I
  else
    ((((-(3 * (L : ℤ)) - 1 : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) +
      ((3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1)) : ℤ) : ℂ) * Complex.I

lemma convex_cellSq (c : ℤ × ℤ) : Convex ℝ (cellSq c) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rcases hz₁ with ⟨h1, h2, h3, h4⟩
  rcases hz₂ with ⟨g1, g2, g3, g4⟩
  simp only [cellSq, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ha1 := mul_le_mul_of_nonneg_left h1 ha
    have hb1 := mul_le_mul_of_nonneg_left g1 hb
    have hsum : a * (c.1 : ℝ) + b * (c.1 : ℝ) = (c.1 : ℝ) := by rw [← add_mul, hab, one_mul]
    linarith
  · have ha2 := mul_le_mul_of_nonneg_left h2 ha
    have hb2 := mul_le_mul_of_nonneg_left g2 hb
    have hsum : a * ((c.1 : ℝ) + 1) + b * ((c.1 : ℝ) + 1) = (c.1 : ℝ) + 1 := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have ha3 := mul_le_mul_of_nonneg_left h3 ha
    have hb3 := mul_le_mul_of_nonneg_left g3 hb
    have hsum : a * (c.2 : ℝ) + b * (c.2 : ℝ) = (c.2 : ℝ) := by rw [← add_mul, hab, one_mul]
    linarith
  · have ha4 := mul_le_mul_of_nonneg_left h4 ha
    have hb4 := mul_le_mul_of_nonneg_left g4 hb
    have hsum : a * ((c.2 : ℝ) + 1) + b * ((c.2 : ℝ) + 1) = (c.2 : ℝ) + 1 := by
      rw [← add_mul, hab, one_mul]
    linarith

lemma dualEdgeMid_mem_cellSq (L : ℕ) (_hL : 1 ≤ L) (t : ℕ) (_ht : t < 4 * (6 * L + 1)) :
    dualEdgeMid L t ∈ cellSq (dualCell L t) := by
  unfold dualEdgeMid dualCell
  by_cases h1 : t < 6 * L + 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    simp only [cellSq, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : t < 2 * (6 * L + 1)
    · rw [ite_eq_left h2, ite_eq_left h2]
      simp only [cellSq, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : t < 3 * (6 * L + 1)
      · rw [ite_eq_left h3, ite_eq_left h3]
        simp only [cellSq, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
          zero_add]
        push_cast
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [ite_eq_right h3, ite_eq_right h3]
        simp only [cellSq, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
          zero_add]
        push_cast
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma dualEdgeMid_mem_cellSq_next (L : ℕ) (hL : 1 ≤ L) (t : ℕ) (ht : t < 4 * (6 * L + 1)) :
    dualEdgeMid L t ∈ cellSq (dualCell L ((t + 1) % (4 * (6 * L + 1)))) := by
  set S := 6 * L + 1
  by_cases h1 : t < S
  · have hmod : (t + 1) % (4 * S) = t + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hc : dualCell L (t + 1) = (-(3 * (L : ℤ)) + (t : ℤ), -(3 * (L : ℤ)) - 1) := by
      unfold dualCell; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
    rw [hc]; unfold dualEdgeMid; rw [ite_eq_left h1]
    simp only [cellSq, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · by_cases h2 : t < 2 * S
    · have hmod : (t + 1) % (4 * S) = t + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hc : dualCell L (t + 1) =
          (3 * (L : ℤ), -(3 * (L : ℤ)) + ((t : ℤ) - (6 * (L : ℤ) + 1))) := by
        unfold dualCell; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
      rw [hc]; unfold dualEdgeMid; rw [ite_eq_right h1, ite_eq_left h2]
      simp only [cellSq, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · by_cases h3 : t < 3 * S
      · have hmod : (t + 1) % (4 * S) = t + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hc : dualCell L (t + 1) =
            (3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)) - 1, 3 * (L : ℤ)) := by
          unfold dualCell; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
        rw [hc]; unfold dualEdgeMid; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        simp only [cellSq, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
          zero_add]
        push_cast
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have hc : dualCell L ((t + 1) % (4 * S)) =
            (-(3 * (L : ℤ)) - 1, 3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1)) - 1) := by
          by_cases hlast : t + 1 = 4 * S
          · rw [hlast, Nat.mod_self]
            unfold dualCell; split_ifs <;> ext <;> simp only [Nat.cast_zero] <;> omega
          · rw [Nat.mod_eq_of_lt (by omega : t + 1 < 4 * S)]
            unfold dualCell; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
        rw [hc]; unfold dualEdgeMid; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        simp only [cellSq, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
          zero_add]
        push_cast
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma dualEdgeVal_walk_mem_W {P : List (ℤ × ℤ)} {W : Set ℂ} {L t : ℕ}
    (hseg : ∀ p ∈ List.zip P P.tail, stepSeg p.1 p.2 ⊆ W)
    (hval : dualEdgeVal (walkH P) (walkV P) L t = 1) :
    dualEdgeMid L t ∈ W := by
  have hH_mem : ∀ e : ℤ × ℤ, walkH P e ≠ 0 → hSeg e ⊆ W := by
    intro e he
    clear hval
    induction P with
    | nil => simp [walkH] at he
    | cons x xs ih =>
      cases xs with
      | nil => simp [walkH] at he
      | cons y ys =>
        simp only [walkH, Pi.add_apply] at he
        by_cases hs : stepH x y e = 0
        · rw [hs, zero_add] at he
          exact ih (fun p hp => hseg p (List.mem_cons_of_mem _ hp)) he
        · have hs1 : stepH x y e = 1 := (zmod2_eq_zero_or_one _).resolve_left hs
          rw [stepH_eq_one_seg hs1]
          exact hseg (x, y) List.mem_cons_self
  have hV_mem : ∀ e : ℤ × ℤ, walkV P e ≠ 0 → vSeg e ⊆ W := by
    intro e he
    clear hH_mem hval
    induction P with
    | nil => simp [walkV] at he
    | cons x xs ih =>
      cases xs with
      | nil => simp [walkV] at he
      | cons y ys =>
        simp only [walkV, Pi.add_apply] at he
        by_cases hs : stepV x y e = 0
        · rw [hs, zero_add] at he
          exact ih (fun p hp => hseg p (List.mem_cons_of_mem _ hp)) he
        · have hs1 : stepV x y e = 1 := (zmod2_eq_zero_or_one _).resolve_left hs
          rw [stepV_eq_one_seg hs1]
          exact hseg (x, y) List.mem_cons_self
  unfold dualEdgeVal at hval
  unfold dualEdgeMid
  by_cases h1 : t < 6 * L + 1
  · rw [ite_eq_left h1] at hval ⊢
    apply hV_mem _ (by rw [hval]; decide)
    simp only [vSeg, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    exact ⟨trivial, by push_cast; linarith, by push_cast; linarith⟩
  · rw [ite_eq_right h1] at hval ⊢
    by_cases h2 : t < 2 * (6 * L + 1)
    · rw [ite_eq_left h2] at hval ⊢
      apply hH_mem _ (by rw [hval]; decide)
      simp only [hSeg, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      exact ⟨by push_cast; linarith, by push_cast; linarith, trivial⟩
    · rw [ite_eq_right h2] at hval ⊢
      by_cases h3 : t < 3 * (6 * L + 1)
      · rw [ite_eq_left h3] at hval ⊢
        apply hV_mem _ (by rw [hval]; decide)
        simp only [vSeg, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
          zero_add]
        exact ⟨trivial, by push_cast; linarith, by push_cast; linarith⟩
      · rw [ite_eq_right h3] at hval ⊢
        apply hH_mem _ (by rw [hval]; decide)
        simp only [hSeg, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
          zero_add]
        exact ⟨by push_cast; linarith, by push_cast; linarith, trivial⟩

lemma dualEdgeVal_walk_exists_touch {P : List (ℤ × ℤ)} {L t : ℕ} (hL : 2 ≤ L)
    (ht : t < 4 * (6 * L + 1)) (hval : dualEdgeVal (walkH P) (walkV P) L t = 1) :
    ∃ w ∈ P, max |w.1| |w.2| ≤ 3 * (L : ℤ) + 1 ∧
      ((dualCell L t).1 = w.1 ∨ (dualCell L t).1 = w.1 - 1) ∧
      ((dualCell L t).2 = w.2 ∨ (dualCell L t).2 = w.2 - 1) := by
  set S := 6 * L + 1
  unfold dualEdgeVal at hval
  by_cases h1 : t < S
  · rw [ite_eq_left h1] at hval
    have hmem := (walkV_ne_zero_mem (by rw [hval]; decide)).1
    refine ⟨(-(3 * (L : ℤ)) + (t : ℤ), -(3 * (L : ℤ)) - 1), hmem, ?_, ?_, ?_⟩
    · dsimp; simp only [abs_eq_max_neg]; omega
    · unfold dualCell; rw [ite_eq_left h1]; right; dsimp; omega
    · unfold dualCell; rw [ite_eq_left h1]; left; rfl
  · rw [ite_eq_right h1] at hval
    by_cases h2 : t < 2 * S
    · rw [ite_eq_left h2] at hval
      have hmem := (walkH_ne_zero_mem (by rw [hval]; decide)).1
      refine ⟨(3 * (L : ℤ), -(3 * (L : ℤ)) + ((t : ℤ) - (6 * (L : ℤ) + 1))), hmem, ?_, ?_, ?_⟩
      · dsimp; simp only [abs_eq_max_neg]; omega
      · unfold dualCell; rw [ite_eq_right h1, ite_eq_left h2]; left; rfl
      · unfold dualCell; rw [ite_eq_right h1, ite_eq_left h2]; right; dsimp; omega
    · rw [ite_eq_right h2] at hval
      by_cases h3 : t < 3 * S
      · rw [ite_eq_left h3] at hval
        have hmem := (walkV_ne_zero_mem (by rw [hval]; decide)).1
        refine ⟨(3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)), 3 * (L : ℤ)), hmem, ?_, ?_, ?_⟩
        · dsimp; simp only [abs_eq_max_neg]; omega
        · unfold dualCell; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; left; rfl
        · unfold dualCell; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; left; rfl
      · rw [ite_eq_right h3] at hval
        have hmem := (walkH_ne_zero_mem (by rw [hval]; decide)).1
        refine ⟨(-(3 * (L : ℤ)) - 1, 3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1))),
          hmem, ?_, ?_, ?_⟩
        · dsimp; simp only [abs_eq_max_neg]; omega
        · unfold dualCell; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; left; rfl
        · unfold dualCell; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; left; rfl

lemma dualCell_bounds (L : ℕ) (_hL : 1 ≤ L) (t : ℕ) (ht : t < 4 * (6 * L + 1))
    {z : ℂ} (hz : z ∈ cellSq (dualCell L t)) :
    (3 * (L : ℝ)) ≤ max |z.re| |z.im| ∧ max |z.re| |z.im| ≤ 3 * (L : ℝ) + 1 := by
  rcases hz with ⟨h1, h2, h3, h4⟩
  unfold dualCell at h1 h2 h3 h4
  set S := 6 * L + 1
  by_cases c1 : t < S
  · rw [ite_eq_left c1] at h1 h2 h3 h4; dsimp at h1 h2 h3 h4; push_cast at h1 h2 h3 h4
    have htR : (t : ℝ) ≤ 6 * (L : ℝ) := by exact_mod_cast (by omega : t ≤ 6 * L)
    have hre : |z.re| ≤ 3 * (L : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have him1 : 3 * (L : ℝ) ≤ |z.im| := by rw [abs_of_nonpos (by linarith)]; linarith
    have him2 : |z.im| ≤ 3 * (L : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨le_max_of_le_right him1, max_le hre him2⟩
  · by_cases c2 : t < 2 * S
    · rw [ite_eq_right c1, ite_eq_left c2] at h1 h2 h3 h4; dsimp at h1 h2 h3 h4; push_cast at h1 h2 h3 h4
      have ht1 : 6 * (L : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (by omega : 6 * L + 1 ≤ t)
      have ht2 : (t : ℝ) ≤ 12 * (L : ℝ) + 1 := by exact_mod_cast (by omega : t ≤ 12 * L + 1)
      have hre1 : 3 * (L : ℝ) ≤ |z.re| := by rw [abs_of_nonneg (by linarith)]; linarith
      have hre2 : |z.re| ≤ 3 * (L : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have him : |z.im| ≤ 3 * (L : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨le_max_of_le_left hre1, max_le hre2 him⟩
    · by_cases c3 : t < 3 * S
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3] at h1 h2 h3 h4
        dsimp at h1 h2 h3 h4; push_cast at h1 h2 h3 h4
        have ht1 : 12 * (L : ℝ) + 2 ≤ (t : ℝ) := by exact_mod_cast (by omega : 12 * L + 2 ≤ t)
        have ht2 : (t : ℝ) ≤ 18 * (L : ℝ) + 2 := by exact_mod_cast (by omega : t ≤ 18 * L + 2)
        have hre : |z.re| ≤ 3 * (L : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have him1 : 3 * (L : ℝ) ≤ |z.im| := by rw [abs_of_nonneg (by linarith)]; linarith
        have him2 : |z.im| ≤ 3 * (L : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨le_max_of_le_right him1, max_le hre him2⟩
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3] at h1 h2 h3 h4
        dsimp at h1 h2 h3 h4; push_cast at h1 h2 h3 h4
        have ht1 : 18 * (L : ℝ) + 3 ≤ (t : ℝ) := by exact_mod_cast (by omega : 18 * L + 3 ≤ t)
        have ht2 : (t : ℝ) ≤ 24 * (L : ℝ) + 3 := by exact_mod_cast (by omega : t ≤ 24 * L + 3)
        have hre1 : 3 * (L : ℝ) ≤ |z.re| := by rw [abs_of_nonpos (by linarith)]; linarith
        have hre2 : |z.re| ≤ 3 * (L : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have him : |z.im| ≤ 3 * (L : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨le_max_of_le_left hre1, max_le hre2 him⟩

def dualArc (L t₀ len : ℕ) : Set ℂ :=
  ⋃ d ∈ Finset.Icc 1 len,
    segment ℝ (dualEdgeMid L ((t₀ + d - 1) % (4 * (6 * L + 1))))
      (dualEdgeMid L ((t₀ + d) % (4 * (6 * L + 1))))

lemma isConnected_dualArc (L t₀ len : ℕ) (hlen : 1 ≤ len) :
    IsConnected (dualArc L t₀ len) := by
  induction len with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have heq : dualArc L t₀ 1 =
          segment ℝ (dualEdgeMid L (t₀ % (4 * (6 * L + 1))))
            (dualEdgeMid L ((t₀ + 1) % (4 * (6 * L + 1)))) := by
        unfold dualArc
        simp only [Finset.Icc_self, Finset.mem_singleton, iUnion_iUnion_eq_left, add_tsub_cancel_right]
      rw [heq]
      exact (convex_segment _ _).isConnected ⟨_, left_mem_segment _ _ _⟩
    · have hk1 : 1 ≤ k := by omega
      have hsplit : dualArc L t₀ (k + 1) = dualArc L t₀ k ∪
          segment ℝ (dualEdgeMid L ((t₀ + k) % (4 * (6 * L + 1))))
            (dualEdgeMid L ((t₀ + (k + 1)) % (4 * (6 * L + 1)))) := by
        ext z
        simp only [dualArc, Set.mem_iUnion, Finset.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨d, ⟨hd1, hd2⟩, hz⟩
          by_cases hdk : d ≤ k
          · exact Or.inl ⟨d, ⟨hd1, hdk⟩, hz⟩
          · have hdeq : d = k + 1 := by omega
            subst hdeq
            simpa [add_tsub_cancel_right] using Or.inr hz
        · rintro (⟨d, ⟨hd1, hd2⟩, hz⟩ | hz)
          · exact ⟨d, ⟨hd1, by omega⟩, hz⟩
          · exact ⟨k + 1, ⟨by omega, le_rfl⟩, by simpa [add_tsub_cancel_right] using hz⟩
      rw [hsplit]
      refine IsConnected.union
        ⟨dualEdgeMid L ((t₀ + k) % (4 * (6 * L + 1))), ?_, left_mem_segment _ _ _⟩
        (ih hk1)
        ((convex_segment _ _).isConnected ⟨_, left_mem_segment _ _ _⟩)
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩) (right_mem_segment _ _ _)

lemma dualArc_subset_cells (L : ℕ) (hL : 1 ≤ L) (t₀ len : ℕ) :
    dualArc L t₀ len ⊆
      ⋃ d ∈ Finset.Icc 1 len, cellSq (dualCell L ((t₀ + d) % (4 * (6 * L + 1)))) := by
  intro z hz
  simp only [dualArc, Set.mem_iUnion, Finset.mem_Icc] at hz ⊢
  rcases hz with ⟨d, ⟨hd1, hd2⟩, hzseg⟩
  refine ⟨d, ⟨hd1, hd2⟩, ?_⟩
  set K := 4 * (6 * L + 1)
  have hK : 0 < K := by omega
  have hprev : ((t₀ + d - 1) % K + 1) % K = (t₀ + d) % K := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : t₀ + d - 1 + 1 = t₀ + d := by omega
    rw [this]
  have hm1 : dualEdgeMid L ((t₀ + d - 1) % K) ∈ cellSq (dualCell L ((t₀ + d) % K)) := by
    rw [← hprev]
    exact dualEdgeMid_mem_cellSq_next L hL _ (Nat.mod_lt _ hK)
  have hm2 : dualEdgeMid L ((t₀ + d) % K) ∈ cellSq (dualCell L ((t₀ + d) % K)) :=
    dualEdgeMid_mem_cellSq L hL _ (Nat.mod_lt _ hK)
  exact (convex_cellSq _).segment_subset hm1 hm2 hzseg

lemma dualArc_subset_ball (L : ℕ) (hL : 4 ≤ L) (t₀ len : ℕ) :
    dualArc L t₀ len ⊆ Metric.ball (0 : ℂ) (8 * (L : ℝ)) := by
  intro z hz
  have hcells := dualArc_subset_cells L (by omega) t₀ len hz
  simp only [Set.mem_iUnion, Finset.mem_Icc] at hcells
  rcases hcells with ⟨d, _, hzd⟩
  have hbd := (dualCell_bounds L (by omega) _ (Nat.mod_lt _ (by omega)) hzd).2
  rw [Metric.mem_ball, dist_zero_right]
  have hre : |z.re| ≤ 3 * (L : ℝ) + 1 := (le_max_left _ _).trans hbd
  have him : |z.im| ≤ 3 * (L : ℝ) + 1 := (le_max_right _ _).trans hbd
  have hLR : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hsq : ‖z‖ ^ 2 < (8 * (L : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : z.re ^ 2 ≤ (3 * (L : ℝ) + 1) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.re]
    have h2 : z.im ^ 2 ≤ (3 * (L : ℝ) + 1) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.im]
    nlinarith
  nlinarith [norm_nonneg z]

/-! ### Part B: The rescaled grid contradiction for `2 * M + 2` crossings -/

lemma sqArcH_ne_zero_max {R a l : ℕ} (hR : 1 ≤ R) {e : ℤ × ℤ} (h : sqArcH R a l e ≠ 0) :
    max |e.1| |e.2| = (R : ℤ) ∧ max |e.1 + 1| |e.2| = (R : ℤ) := by
  obtain ⟨s, _, hcase⟩ := sqArcH_ne_zero_mem R h
  have h1 := sqVert_max R hR ((a + s) % (8 * R)) (Nat.mod_lt _ (by omega))
  have h2 := sqVert_max R hR ((a + s + 1) % (8 * R)) (Nat.mod_lt _ (by omega))
  rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha] at h1; rw [← hb] at h2; exact ⟨h1, h2⟩
  · rw [← ha] at h1; rw [← hb] at h2; exact ⟨h2, h1⟩

lemma sqArcV_ne_zero_max {R a l : ℕ} (hR : 1 ≤ R) {e : ℤ × ℤ} (h : sqArcV R a l e ≠ 0) :
    max |e.1| |e.2| = (R : ℤ) ∧ max |e.1| |e.2 + 1| = (R : ℤ) := by
  obtain ⟨s, _, hcase⟩ := sqArcV_ne_zero_mem R h
  have h1 := sqVert_max R hR ((a + s) % (8 * R)) (Nat.mod_lt _ (by omega))
  have h2 := sqVert_max R hR ((a + s + 1) % (8 * R)) (Nat.mod_lt _ (by omega))
  rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha] at h1; rw [← hb] at h2; exact ⟨h1, h2⟩
  · rw [← ha] at h1; rw [← hb] at h2; exact ⟨h2, h1⟩

lemma dualEdgeVal_sqArc_eq_zero (L : ℕ) (hL : 4 ≤ L) (R a len t : ℕ)
    (hR : R = 2 * L ∨ R = 4 * L) (ht : t < 4 * (6 * L + 1)) :
    dualEdgeVal (sqArcH R a len) (sqArcV R a len) L t = 0 := by
  have hR1 : 1 ≤ R := by omega
  have hH0 : ∀ e : ℤ × ℤ, max |e.1| |e.2| = 3 * (L : ℤ) ∨ max |e.1| |e.2| = 3 * (L : ℤ) + 1 →
      sqArcH R a len e = 0 := by
    intro e he
    by_contra hne
    obtain ⟨s, _, hcase⟩ := sqArcH_ne_zero_mem R hne
    rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hm := sqVert_max R hR1 ((a + s) % (8 * R)) (Nat.mod_lt _ (by omega))
      rw [← h1] at hm; omega
    · have hm := sqVert_max R hR1 ((a + s + 1) % (8 * R)) (Nat.mod_lt _ (by omega))
      rw [← h2] at hm; omega
  have hV0 : ∀ e : ℤ × ℤ, max |e.1| |e.2| = 3 * (L : ℤ) ∨ max |e.1| |e.2| = 3 * (L : ℤ) + 1 →
      sqArcV R a len e = 0 := by
    intro e he
    by_contra hne
    obtain ⟨s, _, hcase⟩ := sqArcV_ne_zero_mem R hne
    rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hm := sqVert_max R hR1 ((a + s) % (8 * R)) (Nat.mod_lt _ (by omega))
      rw [← h1] at hm; omega
    · have hm := sqVert_max R hR1 ((a + s + 1) % (8 * R)) (Nat.mod_lt _ (by omega))
      rw [← h2] at hm; omega
  unfold dualEdgeVal
  set S := 6 * L + 1
  by_cases c1 : t < S
  · rw [ite_eq_left c1]; apply hV0; right; dsimp; simp only [abs_eq_max_neg]; omega
  · rw [ite_eq_right c1]
    by_cases c2 : t < 2 * S
    · rw [ite_eq_left c2]; apply hH0; left; dsimp; simp only [abs_eq_max_neg]; omega
    · rw [ite_eq_right c2]
      by_cases c3 : t < 3 * S
      · rw [ite_eq_left c3]; apply hV0; left; dsimp; simp only [abs_eq_max_neg]; omega
      · rw [ite_eq_right c3]; apply hH0; right; dsimp; simp only [abs_eq_max_neg]; omega

lemma no_many_crossing_walks {L M : ℕ} (hL : 8 ≤ L)
    {S' G' : Set ℂ} {y' : ℂ} (hG' : G' = connectedComponentIn S'ᶜ y')
    {K' : Fin M → Set ℂ}
    (hK'_sub : ∀ j, K' j ⊆ S')
    (hK'_conn : ∀ j, IsConnected (K' j))
    (hK'_diam : ∀ j, ∀ z₁ ∈ K' j, ∀ z₂ ∈ K' j, dist z₁ z₂ < (L : ℝ) / 4)
    (hS'_cov : S' ⊆ ⋃ j, K' j)
    {W' : Fin (2 * M + 2) → Set ℂ}
    (hW'_comp : ∀ i, ∃ z ∈ G' ∩ Metric.ball (0 : ℂ) (8 * (L : ℝ)),
      W' i = connectedComponentIn (G' ∩ Metric.ball (0 : ℂ) (8 * (L : ℝ))) z)
    (hW'_disj : Pairwise fun i j => Disjoint (W' i) (W' j))
    {P : Fin (2 * M + 2) → List (ℤ × ℤ)} (hP : ∀ i, P i ≠ [])
    (hP_nd : ∀ i, (P i).Nodup) (hP_w : ∀ i, IsGridWalk (P i))
    {idx : Fin (2 * M + 2) → ℕ} (hidx_lt : ∀ i, idx i < 16 * L)
    (hidx_mono : StrictMono idx)
    (hP_head : ∀ i, (P i).head (hP i) = sqVert (2 * L) (idx i))
    {outIdx : Fin (2 * M + 2) → ℕ} (hout_lt : ∀ i, outIdx i < 32 * L)
    (hP_last : ∀ i, (P i).getLast (hP i) = sqVert (4 * L) (outIdx i))
    (hP_int : ∀ i, ∀ w ∈ P i, w ≠ (P i).head (hP i) → w ≠ (P i).getLast (hP i) →
      (2 * L : ℤ) < max |w.1| |w.2| ∧ max |w.1| |w.2| < (4 * L : ℤ))
    (hP_seg : ∀ i, ∀ p ∈ List.zip (P i) (P i).tail, stepSeg p.1 p.2 ⊆ W' i) :
    False := by
  classical
  let N := 2 * M + 2
  set Kring := 4 * (6 * L + 1)
  set B : ℤ := 5 * (L : ℤ)
  have hKring : 0 < Kring := by omega
  have hidx_lt' : ∀ i, idx i < 8 * (2 * L) := fun i => by have := hidx_lt i; omega
  have hout_lt' : ∀ i, outIdx i < 8 * (4 * L) := fun i => by have := hout_lt i; omega
  -- Every vertex of P i has gridPt w ∈ W' i, hence P i and P j are vertex-disjoint for i ≠ j!
  have hP_vert_mem : ∀ i : Fin N, ∀ w ∈ P i, gridPt w ∈ W' i := by
    intro i w hw
    have hlen_aux : ∀ (L₀ : List (ℤ × ℤ)) (hL₀ : L₀ ≠ []),
        max |(L₀.head hL₀).1| |(L₀.head hL₀).2| = (2 * L : ℤ) →
        max |(L₀.getLast hL₀).1| |(L₀.getLast hL₀).2| = (4 * L : ℤ) →
        2 ≤ L₀.length := by
      intro L₀ hL₀ h1 h2
      cases L₀ with
      | nil => exact absurd rfl hL₀
      | cons a xs =>
        cases xs with
        | nil => simp only [List.head_cons, List.getLast_singleton] at h1 h2; omega
        | cons b rest => simp
    have hzip_cov : ∀ (L₀ : List (ℤ × ℤ)), 2 ≤ L₀.length → ∀ u ∈ L₀,
        ∃ p ∈ List.zip L₀ L₀.tail, u = p.1 ∨ u = p.2 := by
      intro L₀ hL₀ u hu
      induction L₀ with
      | nil => simp at hL₀
      | cons a xs ih =>
        cases xs with
        | nil => simp at hL₀
        | cons b ys =>
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ⟨(u, b), List.mem_cons_self, Or.inl rfl⟩
          · cases ys with
            | nil =>
              simp only [List.mem_singleton] at hu'
              exact ⟨(a, b), List.mem_cons_self, Or.inr hu'⟩
            | cons c zs =>
              obtain ⟨p, hp, hup⟩ := ih (by simp) hu'
              exact ⟨p, List.mem_cons_of_mem (a, b) hp, hup⟩
    have hm1 : max |((P i).head (hP i)).1| |((P i).head (hP i)).2| = (2 * L : ℤ) := by
      rw [hP_head i]; exact sqVert_max (2 * L) (by omega) (idx i) (hidx_lt' i)
    have hm2 : max |((P i).getLast (hP i)).1| |((P i).getLast (hP i)).2| = (4 * L : ℤ) := by
      rw [hP_last i]; exact sqVert_max (4 * L) (by omega) (outIdx i) (hout_lt' i)
    have hlen : 2 ≤ (P i).length := hlen_aux (P i) (hP i) hm1 hm2
    obtain ⟨p, hp, hwp⟩ := hzip_cov (P i) hlen w hw
    have hseg := hP_seg i p hp
    rcases hwp with rfl | rfl
    · exact hseg (left_mem_segment ℝ _ _)
    · exact hseg (right_mem_segment ℝ _ _)
  have hP_vdisj : ∀ i j : Fin N, i ≠ j → ∀ w, w ∈ P i → w ∉ P j := fun i j hij w hwi hwj =>
    Set.disjoint_left.mp (hW'_disj hij) (hP_vert_mem i w hwi) (hP_vert_mem j w hwj)
  have hP_max_le : ∀ i, ∀ w ∈ P i, max |w.1| |w.2| ≤ 4 * (L : ℤ) := by
    intro i w hw
    by_cases h1 : w = (P i).head (hP i)
    · rw [h1, hP_head i, sqVert_max (2 * L) (by omega) _ (hidx_lt' i)]; omega
    · by_cases h2 : w = (P i).getLast (hP i)
      · rw [h2, hP_last i, sqVert_max (4 * L) (by omega) _ (hout_lt' i)]; omega
      · exact (hP_int i w hw h1 h2).2.le
  -- Index helpers for pairs (2*m, 2*m + 1) for m : Fin (M + 1)
  let ev (m : Fin (M + 1)) : Fin N := ⟨2 * m.1, by omega⟩
  let od (m : Fin (M + 1)) : Fin N := ⟨2 * m.1 + 1, by omega⟩
  let lenIn (m : Fin (M + 1)) : ℕ := idx (od m) - idx (ev m)
  let lenOut (m : Fin (M + 1)) : ℕ := (outIdx (od m) + 32 * L - outIdx (ev m)) % (32 * L)
  -- Raw cycle (h0 m, v0 m) and parity-adjusted cycle (hC m, vC m)
  let h0 (m : Fin (M + 1)) : ℤ × ℤ → ZMod 2 :=
    walkH (P (ev m)) + walkH (P (od m)) +
      sqArcH (2 * L) (idx (ev m)) (lenIn m) + sqArcH (4 * L) (outIdx (ev m)) (lenOut m)
  let v0 (m : Fin (M + 1)) : ℤ × ℤ → ZMod 2 :=
    walkV (P (ev m)) + walkV (P (od m)) +
      sqArcV (2 * L) (idx (ev m)) (lenIn m) + sqArcV (4 * L) (outIdx (ev m)) (lenOut m)
  let hC (m : Fin (M + 1)) : ℤ × ℤ → ZMod 2 :=
    if parity (v0 m) B (0, 0) = 0 then h0 m else h0 m + sqArcH (4 * L) 0 (32 * L)
  let vC (m : Fin (M + 1)) : ℤ × ℤ → ZMod 2 :=
    if parity (v0 m) B (0, 0) = 0 then v0 m else v0 m + sqArcV (4 * L) 0 (32 * L)
  -- Property 1: bdry (hC m) (vC m) = 0 everywhere!
  have hC_bdry : ∀ m p, bdry (hC m) (vC m) p = 0 := by
    intro m p
    have hb0 : bdry (h0 m) (v0 m) p = 0 := by
      dsimp only [h0, v0]
      rw [bdry_add, bdry_add, bdry_add,
        bdry_walk (P (ev m)) (hP (ev m)) (hP_w (ev m)),
        bdry_walk (P (od m)) (hP (od m)) (hP_w (od m)),
        bdry_sqArc (2 * L) (by omega),
        bdry_sqArc (4 * L) (by omega)]
      have h1 : idx (ev m) % (8 * (2 * L)) = idx (ev m) :=
        Nat.mod_eq_of_lt (by have := hidx_lt (ev m); omega)
      have h2 : (idx (ev m) + lenIn m) % (8 * (2 * L)) = idx (od m) := by
        have hlt : idx (ev m) < idx (od m) := hidx_mono (show ev m < od m by simp [Fin.lt_def, ev, od])
        have hle : idx (ev m) + lenIn m = idx (od m) := by dsimp [lenIn]; omega
        rw [hle]; exact Nat.mod_eq_of_lt (by have := hidx_lt (od m); omega)
      have h3 : outIdx (ev m) % (8 * (4 * L)) = outIdx (ev m) :=
        Nat.mod_eq_of_lt (by have := hout_lt (ev m); omega)
      have h4 : (outIdx (ev m) + lenOut m) % (8 * (4 * L)) = outIdx (od m) := by
        have hmul : 8 * (4 * L) = 32 * L := by omega
        rw [hmul]
        dsimp [lenOut]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hlt := hout_lt (ev m)
        have hlt2 := hout_lt (od m)
        have hsum : outIdx (ev m) + (outIdx (od m) + 32 * L - outIdx (ev m)) =
            outIdx (od m) + 32 * L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [h1, h2, h3, h4, hP_head (ev m), hP_last (ev m), hP_head (od m), hP_last (od m)]
      -- Now we have (a + b) + (c + d) + (a + c) + (b + d) = 0 in ZMod 2!
      set a : ZMod 2 := if p = sqVert (2 * L) (idx (ev m)) then 1 else 0
      set b : ZMod 2 := if p = sqVert (4 * L) (outIdx (ev m)) then 1 else 0
      set c : ZMod 2 := if p = sqVert (2 * L) (idx (od m)) then 1 else 0
      set d : ZMod 2 := if p = sqVert (4 * L) (outIdx (od m)) then 1 else 0
      have hring : a + b + (c + d) + (a + c) + (b + d) =
          (a + a) + (b + b) + (c + c) + (d + d) := by ring
      rw [hring, zmod2_add_self a, zmod2_add_self b, zmod2_add_self c, zmod2_add_self d]; simp
    dsimp only [hC, vC]
    split_ifs
    · exact hb0
    · rw [bdry_add, hb0, zero_add]
      have hmul : 32 * L = 8 * (4 * L) := by omega
      rw [hmul]; exact bdry_sqPerim (4 * L) (by omega) p
  -- Property 2: support bounds at B = 5 * L
  have hC_suppH : ∀ m k y, B ≤ k → hC m (k, y) = 0 := by
    intro m k y hk
    have hP0 : ∀ i, walkH (P i) (k, y) = 0 := fun i => by
      by_contra hne
      have hm := hP_max_le i _ (walkH_ne_zero_mem hne).1
      dsimp at hm; simp only [abs_eq_max_neg] at hm; omega
    have hsq0 : ∀ R a l, R = 2 * L ∨ R = 4 * L → sqArcH R a l (k, y) = 0 := fun R a l hR => by
      by_contra hne
      have hm := (sqArcH_ne_zero_max (by omega) hne).1
      dsimp at hm; simp only [abs_eq_max_neg] at hm; omega
    have h0z : h0 m (k, y) = 0 := by
      dsimp only [h0, Pi.add_apply]
      rw [hP0 (ev m), hP0 (od m), hsq0 (2 * L) _ _ (Or.inl rfl), hsq0 (4 * L) _ _ (Or.inr rfl)]
      simp
    dsimp only [hC]; split_ifs
    · exact h0z
    · simp only [Pi.add_apply, h0z, zero_add, hsq0 (4 * L) _ _ (Or.inr rfl)]
  have hC_suppV : ∀ m k y, B < k → vC m (k, y) = 0 := by
    intro m k y hk
    have hP0 : ∀ i, walkV (P i) (k, y) = 0 := fun i => by
      by_contra hne
      have hm := hP_max_le i _ (walkV_ne_zero_mem hne).1
      dsimp at hm; simp only [abs_eq_max_neg] at hm; omega
    have hsq0 : ∀ R a l, R = 2 * L ∨ R = 4 * L → sqArcV R a l (k, y) = 0 := fun R a l hR => by
      by_contra hne
      have hm := (sqArcV_ne_zero_max (by omega) hne).1
      dsimp at hm; simp only [abs_eq_max_neg] at hm; omega
    have h0z : v0 m (k, y) = 0 := by
      dsimp only [v0, Pi.add_apply]
      rw [hP0 (ev m), hP0 (od m), hsq0 (2 * L) _ _ (Or.inl rfl), hsq0 (4 * L) _ _ (Or.inr rfl)]
      simp
    dsimp only [vC]; split_ifs
    · exact h0z
    · simp only [Pi.add_apply, h0z, zero_add, hsq0 (4 * L) _ _ (Or.inr rfl)]
  -- Property 3: parity (vC m) B (0, 0) = 0
  have hC_origin : ∀ m, parity (vC m) B (0, 0) = 0 := by
    intro m
    dsimp only [vC]
    split_ifs with hpar
    · exact hpar
    · have hp1 : parity (v0 m) B (0, 0) = 1 := (zmod2_eq_zero_or_one _).resolve_left hpar
      have hadd : parity (v0 m + sqArcV (4 * L) 0 (32 * L)) B (0, 0) =
          parity (v0 m) B (0, 0) + parity (sqArcV (4 * L) 0 (32 * L)) B (0, 0) := by
        unfold parity; simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [hadd, hp1]
      have hmul : 32 * L = 8 * (4 * L) := by omega
      rw [hmul, parity_sqPerim_origin (4 * L) (by omega) B (by omega)]
      exact zmod2_add_self 1
  -- Property 4: parity (vC m) B = 0 on [-2L, 2L - 1]²
  have hC_box : ∀ m (c : ℤ × ℤ),
      -(2 * L : ℤ) ≤ c.1 ∧ c.1 < (2 * L : ℤ) ∧ -(2 * L : ℤ) ≤ c.2 ∧ c.2 < (2 * L : ℤ) →
      parity (vC m) B c = 0 := by
    intro m c hc
    refine parity_zero_in_box (R := 2 * L) (by omega) (hC_bdry m) (hC_suppH m) (hC_suppV m)
      (hC_origin m) ?_ ?_ c (by simpa using hc)
    · intro x y hx1 hx2 hy1 hy2
      have hP0 : ∀ i, walkH (P i) (x, y) = 0 := fun i => by
        by_contra hne
        obtain ⟨hm1, hm2⟩ := walkH_ne_zero_mem hne
        have h1 : max |x| |y| ≤ 2 * (L : ℤ) := by simp only [abs_eq_max_neg]; omega
        have h2 : max |(x + 1)| |y| ≤ 2 * (L : ℤ) := by simp only [abs_eq_max_neg]; omega
        have heq1 : (x, y) = (P i).head (hP i) := by
          by_contra hne1
          have hne2 : (x, y) ≠ (P i).getLast (hP i) := by
            intro heq
            have hm := sqVert_max (4 * L) (by omega) _ (hout_lt' i)
            rw [← hP_last i, ← heq] at hm; dsimp at hm; omega
          have := (hP_int i (x, y) hm1 hne1 hne2).1; dsimp at this; omega
        have heq2 : (x + 1, y) = (P i).head (hP i) := by
          by_contra hne1
          have hne2 : (x + 1, y) ≠ (P i).getLast (hP i) := by
            intro heq
            have hm := sqVert_max (4 * L) (by omega) _ (hout_lt' i)
            rw [← hP_last i, ← heq] at hm; dsimp at hm; omega
          have := (hP_int i (x + 1, y) hm2 hne1 hne2).1; dsimp at this; omega
        have : (x, y) = (x + 1, y) := heq1.trans heq2.symm
        simp only [Prod.mk.injEq] at this; omega
      have hsq2 : sqArcH (2 * L) (idx (ev m)) (lenIn m) (x, y) = 0 := by
        by_contra hne
        have h1 := sqArcH_ne_zero_max (by omega) hne
        dsimp at h1; simp only [abs_eq_max_neg] at h1; omega
      have hsq4 : ∀ a l, sqArcH (4 * L) a l (x, y) = 0 := fun a l => by
        by_contra hne
        have m1 := (sqArcH_ne_zero_max (by omega) hne).1
        dsimp at m1; simp only [abs_eq_max_neg] at m1; omega
      have h0z : h0 m (x, y) = 0 := by
        dsimp only [h0, Pi.add_apply]; rw [hP0 (ev m), hP0 (od m), hsq2, hsq4]; simp
      dsimp only [hC]; split_ifs
      · exact h0z
      · simp only [Pi.add_apply, h0z, zero_add, hsq4]
    · intro x y hx1 hx2 hy1 hy2
      have hP0 : ∀ i, walkV (P i) (x, y) = 0 := fun i => by
        by_contra hne
        obtain ⟨hm1, hm2⟩ := walkV_ne_zero_mem hne
        have h1 : max |x| |y| ≤ 2 * (L : ℤ) := by simp only [abs_eq_max_neg]; omega
        have h2 : max |x| |y + 1| ≤ 2 * (L : ℤ) := by simp only [abs_eq_max_neg]; omega
        have heq1 : (x, y) = (P i).head (hP i) := by
          by_contra hne1
          have hne2 : (x, y) ≠ (P i).getLast (hP i) := by
            intro heq
            have hm := sqVert_max (4 * L) (by omega) _ (hout_lt' i)
            rw [← hP_last i, ← heq] at hm; dsimp at hm; omega
          have := (hP_int i (x, y) hm1 hne1 hne2).1; dsimp at this; omega
        have heq2 : (x, y + 1) = (P i).head (hP i) := by
          by_contra hne1
          have hne2 : (x, y + 1) ≠ (P i).getLast (hP i) := by
            intro heq
            have hm := sqVert_max (4 * L) (by omega) _ (hout_lt' i)
            rw [← hP_last i, ← heq] at hm; dsimp at hm; omega
          have := (hP_int i (x, y + 1) hm2 hne1 hne2).1; dsimp at this; omega
        have : (x, y) = (x, y + 1) := heq1.trans heq2.symm
        simp only [Prod.mk.injEq] at this; omega
      have hsq2 : sqArcV (2 * L) (idx (ev m)) (lenIn m) (x, y) = 0 := by
        by_contra hne
        have h1 := sqArcV_ne_zero_max (by omega) hne
        dsimp at h1; simp only [abs_eq_max_neg] at h1; omega
      have hsq4 : ∀ a l, sqArcV (4 * L) a l (x, y) = 0 := fun a l => by
        by_contra hne
        have m1 := (sqArcV_ne_zero_max (by omega) hne).1
        dsimp at m1; simp only [abs_eq_max_neg] at m1; omega
      have h0z : v0 m (x, y) = 0 := by
        dsimp only [v0, Pi.add_apply]; rw [hP0 (ev m), hP0 (od m), hsq2, hsq4]; simp
      dsimp only [vC]; split_ifs
      · exact h0z
      · simp only [Pi.add_apply, h0z, zero_add, hsq4]
  -- Property 5: For any k ∉ {ev m, od m}, every cell touching a non-last vertex of P k has parity 0!
  have hC_zero_along : ∀ (m : Fin (M + 1)) (k : Fin N), k ≠ ev m → k ≠ od m →
      ∀ w ∈ P k, w ≠ (P k).getLast (hP k) →
        ∀ c : ℤ × ℤ, (c.1 = w.1 ∨ c.1 = w.1 - 1) ∧ (c.2 = w.2 ∨ c.2 = w.2 - 1) →
          parity (vC m) B c = 0 := by
    intro m k hke hko
    -- First show no edge of (hC m, vC m) touches any non-last vertex w of P k
    have hno_touch : ∀ w ∈ P k, w ≠ (P k).getLast (hP k) →
        hC m w = 0 ∧ hC m (w.1 - 1, w.2) = 0 ∧ vC m w = 0 ∧ vC m (w.1, w.2 - 1) = 0 := by
      intro w hw hwlast
      have hnot_ev : w ∉ P (ev m) := hP_vdisj k (ev m) hke w hw
      have hnot_od : w ∉ P (od m) := hP_vdisj k (od m) hko w hw
      have hw_lt4 : max |w.1| |w.2| < 4 * (L : ℤ) := by
        by_cases hwh : w = (P k).head (hP k)
        · rw [hwh, hP_head k, sqVert_max (2 * L) (by omega) _ (hidx_lt' k)]; omega
        · exact (hP_int k w hw hwh hwlast).2
      have hnot_inArc : ∀ s ≤ lenIn m, w ≠ sqVert (2 * L) ((idx (ev m) + s) % (16 * L)) := by
        intro s hs hweq
        have hlt_od : idx (od m) < 16 * L := hidx_lt (od m)
        have hlt_ev : idx (ev m) < idx (od m) :=
          hidx_mono (show ev m < od m by simp [Fin.lt_def, ev, od])
        have hmod : (idx (ev m) + s) % (16 * L) = idx (ev m) + s :=
          Nat.mod_eq_of_lt (by dsimp [lenIn] at hs; omega)
        rw [hmod] at hweq
        have hw_eq2 : max |w.1| |w.2| = 2 * (L : ℤ) := by
          rw [hweq]; exact sqVert_max (2 * L) (by omega) _ (by dsimp [lenIn] at hs; omega)
        have hwh : w = (P k).head (hP k) := by
          by_contra hne
          have := (hP_int k w hw hne hwlast).1; omega
        rw [hwh, hP_head k] at hweq
        have hidx_eq : idx k = idx (ev m) + s :=
          sqVert_inj (2 * L) (by omega) (hidx_lt' k) (by dsimp [lenIn] at hs; omega) hweq
        have hge : idx (ev m) ≤ idx k := by omega
        have hle : idx k ≤ idx (od m) := by dsimp [lenIn] at hs; omega
        have h1 : ev m ≤ k := hidx_mono.le_iff_le.mp hge
        have h2 : k ≤ od m := hidx_mono.le_iff_le.mp hle
        have h1' : (ev m).1 ≤ k.1 := h1
        have h2' : k.1 ≤ (od m).1 := h2
        have hcases : k.1 = (ev m).1 ∨ k.1 = (od m).1 := by dsimp [ev, od] at h1' h2' ⊢; omega
        rcases hcases with h | h
        · exact hke (Fin.ext h)
        · exact hko (Fin.ext h)
      have hsq2H : ∀ e : ℤ × ℤ, (e = w ∨ (e.1 + 1, e.2) = w) →
          sqArcH (2 * L) (idx (ev m)) (lenIn m) e = 0 := by
        intro e he; by_contra hne
        obtain ⟨s, hs, hcase⟩ := sqArcH_ne_zero_mem (2 * L) hne
        have hm : 8 * (2 * L) = 16 * L := by omega
        rw [hm] at hcase
        rcases he with rfl | he2
        · rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hnot_inArc s hs.le h1
          · exact hnot_inArc (s + 1) hs h2
        · rcases hcase with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hnot_inArc (s + 1) hs (he2.symm.trans h2)
          · exact hnot_inArc s hs.le (he2.symm.trans h1)
      have hsq2V : ∀ e : ℤ × ℤ, (e = w ∨ (e.1, e.2 + 1) = w) →
          sqArcV (2 * L) (idx (ev m)) (lenIn m) e = 0 := by
        intro e he; by_contra hne
        obtain ⟨s, hs, hcase⟩ := sqArcV_ne_zero_mem (2 * L) hne
        have hm : 8 * (2 * L) = 16 * L := by omega
        rw [hm] at hcase
        rcases he with rfl | he2
        · rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hnot_inArc s hs.le h1
          · exact hnot_inArc (s + 1) hs h2
        · rcases hcase with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hnot_inArc (s + 1) hs (he2.symm.trans h2)
          · exact hnot_inArc s hs.le (he2.symm.trans h1)
      have hsq4H : ∀ a l (e : ℤ × ℤ), (e = w ∨ (e.1 + 1, e.2) = w) →
          sqArcH (4 * L) a l e = 0 := by
        intro a l e he; by_contra hne
        have hm := sqArcH_ne_zero_max (by omega) hne
        rcases he with rfl | he2
        · omega
        · rw [← he2] at hw_lt4; dsimp at hw_lt4; omega
      have hsq4V : ∀ a l (e : ℤ × ℤ), (e = w ∨ (e.1, e.2 + 1) = w) →
          sqArcV (4 * L) a l e = 0 := by
        intro a l e he; by_contra hne
        have hm := sqArcV_ne_zero_max (by omega) hne
        rcases he with rfl | he2
        · omega
        · rw [← he2] at hw_lt4; dsimp at hw_lt4; omega
      have hPH : ∀ i, w ∉ P i → ∀ e : ℤ × ℤ, (e = w ∨ (e.1 + 1, e.2) = w) → walkH (P i) e = 0 := by
        intro i hnot e he; by_contra hne
        have hm := walkH_ne_zero_mem hne
        rcases he with rfl | he2
        · exact hnot hm.1
        · rw [he2] at hm; exact hnot hm.2
      have hPV : ∀ i, w ∉ P i → ∀ e : ℤ × ℤ, (e = w ∨ (e.1, e.2 + 1) = w) → walkV (P i) e = 0 := by
        intro i hnot e he; by_contra hne
        have hm := walkV_ne_zero_mem hne
        rcases he with rfl | he2
        · exact hnot hm.1
        · rw [he2] at hm; exact hnot hm.2
      have hHl_eq : ((w.1 - 1, w.2).1 + 1, (w.1 - 1, w.2).2) = w := by ext <;> simp
      have hVd_eq : ((w.1, w.2 - 1).1, (w.1, w.2 - 1).2 + 1) = w := by ext <;> simp
      have h0H : ∀ e, (e = w ∨ (e.1 + 1, e.2) = w) → h0 m e = 0 := fun e he => by
        dsimp only [h0, Pi.add_apply]
        rw [hPH (ev m) hnot_ev e he, hPH (od m) hnot_od e he, hsq2H e he, hsq4H _ _ e he]; simp
      have h0V : ∀ e, (e = w ∨ (e.1, e.2 + 1) = w) → v0 m e = 0 := fun e he => by
        dsimp only [v0, Pi.add_apply]
        rw [hPV (ev m) hnot_ev e he, hPV (od m) hnot_od e he, hsq2V e he, hsq4V _ _ e he]; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [hC]; split_ifs
        · exact h0H w (Or.inl rfl)
        · simp only [Pi.add_apply, h0H w (Or.inl rfl), zero_add, hsq4H _ _ w (Or.inl rfl)]
      · dsimp only [hC]; split_ifs
        · exact h0H _ (Or.inr hHl_eq)
        · simp only [Pi.add_apply, h0H _ (Or.inr hHl_eq), zero_add, hsq4H _ _ _ (Or.inr hHl_eq)]
      · dsimp only [vC]; split_ifs
        · exact h0V w (Or.inl rfl)
        · simp only [Pi.add_apply, h0V w (Or.inl rfl), zero_add, hsq4V _ _ w (Or.inl rfl)]
      · dsimp only [vC]; split_ifs
        · exact h0V _ (Or.inr hVd_eq)
        · simp only [Pi.add_apply, h0V _ (Or.inr hVd_eq), zero_add, hsq4V _ _ _ (Or.inr hVd_eq)]
    -- Start cell touching (P k).head inside [-2L, 2L - 1]²
    have hstart : ∃ c : ℤ × ℤ,
        (c.1 = ((P k).head (hP k)).1 ∨ c.1 = ((P k).head (hP k)).1 - 1) ∧
        (c.2 = ((P k).head (hP k)).2 ∨ c.2 = ((P k).head (hP k)).2 - 1) ∧
        parity (vC m) B c = 0 := by
      set u := (P k).head (hP k)
      have hu : max |u.1| |u.2| = 2 * (L : ℤ) := by
        rw [show u = (P k).head (hP k) from rfl, hP_head k]
        exact sqVert_max (2 * L) (by omega) _ (hidx_lt' k)
      let c : ℤ × ℤ := (if u.1 < 2 * (L : ℤ) then u.1 else u.1 - 1,
        if u.2 < 2 * (L : ℤ) then u.2 else u.2 - 1)
      refine ⟨c, ?_, ?_, hC_box m c ?_⟩
      · dsimp [c]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      · dsimp [c]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      · dsimp [c]; simp only [abs_eq_max_neg] at hu; split_ifs <;> omega
    exact parity_zero_along_walk (hC_bdry m) (hC_suppH m) (hC_suppV m)
      (P k) (hP k) (hP_nd k) (hP_w k) hno_touch hstart
  -- Property 6: dualEdgeVal (hC m) (vC m) L t = dualEdgeVal P_{ev m} + dualEdgeVal P_{od m}
  have hC_dual : ∀ m t, t < Kring →
      dualEdgeVal (hC m) (vC m) L t =
        dualEdgeVal (walkH (P (ev m))) (walkV (P (ev m))) L t +
          dualEdgeVal (walkH (P (od m))) (walkV (P (od m))) L t := by
    intro m t ht
    have h0d : dualEdgeVal (h0 m) (v0 m) L t =
        dualEdgeVal (walkH (P (ev m))) (walkV (P (ev m))) L t +
          dualEdgeVal (walkH (P (od m))) (walkV (P (od m))) L t := by
      dsimp only [h0, v0]
      rw [dualEdgeVal_add, dualEdgeVal_add, dualEdgeVal_add,
        dualEdgeVal_sqArc_eq_zero L (by omega) (2 * L) _ _ t (Or.inl rfl) ht,
        dualEdgeVal_sqArc_eq_zero L (by omega) (4 * L) _ _ t (Or.inr rfl) ht, add_zero, add_zero]
    dsimp only [hC, vC]; split_ifs
    · exact h0d
    · rw [dualEdgeVal_add, h0d,
        dualEdgeVal_sqArc_eq_zero L (by omega) (4 * L) _ _ t (Or.inr rfl) ht, add_zero]
  -- Property 7: For each m : Fin (M + 1), cyclic_mixed_arc gives an arc hitting S' at some piece!
  have hex_hit : ∀ m : Fin (M + 1),
      ∃ (t₀ : Fin Kring) (len : ℕ) (d : ℕ) (s : ℂ) (j : Fin M),
        1 ≤ d ∧ d ≤ len ∧ len < Kring ∧
        (dualEdgeVal (walkH (P (ev m))) (walkV (P (ev m))) L t₀.1 = 1 ∨
          dualEdgeVal (walkH (P (od m))) (walkV (P (od m))) L t₀.1 = 1) ∧
        (∀ r : ℕ, 1 ≤ r → r ≤ len →
          parity (vC m) B (dualCell L ((t₀.1 + r) % Kring)) = 1) ∧
        s ∈ K' j ∧ s ∈ cellSq (dualCell L ((t₀.1 + d) % Kring)) := by
    intro m
    let f : Fin Kring → ZMod 2 := fun t => parity (vC m) B (dualCell L t.1)
    let a : Fin Kring → ZMod 2 := fun t => dualEdgeVal (walkH (P (ev m))) (walkV (P (ev m))) L t.1
    let b : Fin Kring → ZMod 2 := fun t => dualEdgeVal (walkH (P (od m))) (walkV (P (od m))) L t.1
    have hdisj_ab : ∀ t : Fin Kring, a t = 1 → b t = 0 := by
      intro t hat
      by_contra hbt
      have hbt1 : b t = 1 := (zmod2_eq_zero_or_one _).resolve_left hbt
      have hm1 := dualEdgeVal_walk_mem_W (hP_seg (ev m)) hat
      have hm2 := dualEdgeVal_walk_mem_W (hP_seg (od m)) hbt1
      have hne : ev m ≠ od m := by intro h; have := congrArg Fin.val h; dsimp [ev, od] at this; omega
      exact Set.disjoint_left.mp (hW'_disj hne) hm1 hm2
    have hstep_f : ∀ t : Fin Kring,
        f ⟨(t.1 + 1) % Kring, Nat.mod_lt _ hKring⟩ + f t = a t + b t := by
      intro t
      dsimp only [f, a, b]
      rw [parity_dualCell_step (hC m) (vC m) L (by omega) B (hC_bdry m) (hC_suppH m) (hC_suppV m)
        t.1 t.2, hC_dual m t.1 t.2]
    have hodd_a : ∑ t : Fin Kring, a t = 1 := by
      have hsum_eq : ∑ t : Fin Kring, a t =
          ∑ t ∈ Finset.range Kring, dualEdgeVal (walkH (P (ev m))) (walkV (P (ev m))) L t := by
        rw [Fin.sum_univ_eq_sum_range (fun t => dualEdgeVal (walkH (P (ev m))) (walkV (P (ev m))) L t)]
      rw [hsum_eq, sum_dualEdgeVal_walk L (by omega) (P (ev m)) (hP (ev m)) (hP_w (ev m))]
      have h1 : inBox3 L ((P (ev m)).head (hP (ev m))) = 1 := by
        have hm := sqVert_max (2 * L) (by omega) _ (hidx_lt' (ev m))
        rw [← hP_head (ev m)] at hm
        unfold inBox3; simp only [abs_eq_max_neg] at hm
        exact ite_eq_left (by omega)
      have h2 : inBox3 L ((P (ev m)).getLast (hP (ev m))) = 0 := by
        have hm := sqVert_max (4 * L) (by omega) _ (hout_lt' (ev m))
        rw [← hP_last (ev m)] at hm
        unfold inBox3; simp only [abs_eq_max_neg] at hm
        exact ite_eq_right (fun h => by omega)
      rw [h1, h2, add_zero]
    obtain ⟨t₀, len, hlen1, hlenK, hend, hpar1, _⟩ :=
      cyclic_mixed_arc hKring f a b hdisj_ab hstep_f hodd_a
    -- Show dualArc L t₀.1 len must meet S'!
    have hhits : (dualArc L t₀.1 len ∩ S').Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub_compl : dualArc L t₀.1 len ⊆ S'ᶜ := fun z hz hzS => by
        have : z ∈ (∅ : Set ℂ) := hempty ▸ ⟨hz, hzS⟩; exact this
      have hconn_arc := isConnected_dualArc L t₀.1 len hlen1
      have hball_arc := dualArc_subset_ball L (by omega) t₀.1 len
      have hm0 : dualEdgeMid L t₀.1 ∈ dualArc L t₀.1 len := by
        have hmod : (t₀.1 + 1 - 1) % Kring = t₀.1 := by
          rw [add_tsub_cancel_right, Nat.mod_eq_of_lt t₀.2]
        have hseg : dualEdgeMid L ((t₀.1 + 1 - 1) % Kring) ∈ dualArc L t₀.1 len :=
          Set.mem_biUnion (Finset.mem_Icc.mpr ⟨le_rfl, hlen1⟩) (left_mem_segment _ _ _)
        rwa [hmod] at hseg
      have hmL : dualEdgeMid L ((t₀.1 + len) % Kring) ∈ dualArc L t₀.1 len :=
        Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hlen1, le_rfl⟩) (right_mem_segment _ _ _)
      have hcontra : ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ →
          dualEdgeMid L t₀.1 ∈ W' i₁ → dualEdgeMid L ((t₀.1 + len) % Kring) ∈ W' i₂ → False := by
        intro i₁ i₂ hne hmem1 hmem2
        obtain ⟨z₁, hz₁, hW₁⟩ := hW'_comp i₁
        have hW₁_sub : W' i₁ ⊆ G' ∩ Metric.ball 0 (8 * (L : ℝ)) := by
          rw [hW₁]; exact connectedComponentIn_subset _ _
        have hm0_G : dualEdgeMid L t₀.1 ∈ G' := (hW₁_sub hmem1).1
        have harc_G : dualArc L t₀.1 len ⊆ G' := by
          rw [hG'] at hm0_G ⊢
          have heq : connectedComponentIn S'ᶜ y' = connectedComponentIn S'ᶜ (dualEdgeMid L t₀.1) :=
            connectedComponentIn_eq hm0_G
          rw [heq]
          exact hconn_arc.isPreconnected.subset_connectedComponentIn hm0 hsub_compl
        have harc_inter : dualArc L t₀.1 len ⊆ G' ∩ Metric.ball 0 (8 * (L : ℝ)) :=
          Set.subset_inter harc_G hball_arc
        have harc_W₁ : dualArc L t₀.1 len ⊆ W' i₁ := by
          rw [hW₁] at hmem1 ⊢
          rw [connectedComponentIn_eq hmem1]
          exact hconn_arc.isPreconnected.subset_connectedComponentIn hm0 harc_inter
        exact Set.disjoint_left.mp (hW'_disj hne) (harc_W₁ hmL) hmem2
      have hne_eo : ev m ≠ od m := by
        intro h; have := congrArg Fin.val h; dsimp [ev, od] at this; omega
      rcases hend with ⟨ha0, hbL⟩ | ⟨hb0, haL⟩
      · exact hcontra (ev m) (od m) hne_eo
          (dualEdgeVal_walk_mem_W (hP_seg (ev m)) ha0)
          (dualEdgeVal_walk_mem_W (hP_seg (od m)) hbL)
      · exact hcontra (od m) (ev m) hne_eo.symm
          (dualEdgeVal_walk_mem_W (hP_seg (od m)) hb0)
          (dualEdgeVal_walk_mem_W (hP_seg (ev m)) haL)
    rcases hhits with ⟨s, hs_arc, hs_S⟩
    have hs_cells := dualArc_subset_cells L (by omega) t₀.1 len hs_arc
    simp only [Set.mem_iUnion, Finset.mem_Icc] at hs_cells
    rcases hs_cells with ⟨d, ⟨hd1, hd2⟩, hs_cell⟩
    have hs_cov := hS'_cov hs_S
    simp only [Set.mem_iUnion] at hs_cov
    rcases hs_cov with ⟨j, hs_K⟩
    refine ⟨t₀, len, d, s, j, hd1, hd2, hlenK, ?_, hpar1, hs_K, hs_cell⟩
    rcases hend with ⟨ha0, _⟩ | ⟨hb0, _⟩
    · exact Or.inl ha0
    · exact Or.inr hb0
  -- Choose witness for each m : Fin (M + 1) and apply pigeonhole on piece index j : Fin M!
  choose t₀ len d s piece hd1 hd2 hlenK ht₀_hit hpar1 hs_K hs_cell using hex_hit
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨m₁, m₂, hne_m, hsame_piece⟩ := Fintype.exists_ne_map_eq_of_card_lt piece hcard
  set p := piece m₁
  have hs₁_K : s m₁ ∈ K' p := hs_K m₁
  have hs₂_K : s m₂ ∈ K' p := hsame_piece ▸ hs_K m₂
  -- Show parity (vC m₁) B (dualCell L ((t₀ m₂ + d m₂) % Kring)) = 0!
  have hdisj_ev2 : ev m₂ ≠ ev m₁ ∧ ev m₂ ≠ od m₁ := by
    constructor
    · intro h; have := congrArg Fin.val h; dsimp [ev] at this; exact hne_m (Fin.ext (by omega))
    · intro h; have := congrArg Fin.val h; dsimp [ev, od] at this; exact hne_m (Fin.ext (by omega))
  have hdisj_od2 : od m₂ ≠ ev m₁ ∧ od m₂ ≠ od m₁ := by
    constructor
    · intro h; have := congrArg Fin.val h; dsimp [ev, od] at this; exact hne_m (Fin.ext (by omega))
    · intro h; have := congrArg Fin.val h; dsimp [od] at this; exact hne_m (Fin.ext (by omega))
  have hdisj_ev1 : ev m₁ ≠ ev m₂ ∧ ev m₁ ≠ od m₂ := ⟨hdisj_ev2.1.symm, hdisj_od2.1.symm⟩
  have hdisj_od1 : od m₁ ≠ ev m₂ ∧ od m₁ ≠ od m₂ := ⟨hdisj_ev2.2.symm, hdisj_od2.2.symm⟩
  have hpar_m1_t0 : parity (vC m₁) B (dualCell L (t₀ m₂).1) = 0 := by
    rcases ht₀_hit m₂ with hev | hod
    · obtain ⟨w, hwP, hwmax, htouch1, htouch2⟩ :=
        dualEdgeVal_walk_exists_touch (by omega) (t₀ m₂).2 hev
      have hwlast : w ≠ (P (ev m₂)).getLast (hP (ev m₂)) := by
        intro h; rw [h, hP_last, sqVert_max (4 * L) (by omega) _ (hout_lt' _)] at hwmax; omega
      exact hC_zero_along m₁ (ev m₂) hdisj_ev2.1 hdisj_ev2.2 w hwP hwlast _ ⟨htouch1, htouch2⟩
    · obtain ⟨w, hwP, hwmax, htouch1, htouch2⟩ :=
        dualEdgeVal_walk_exists_touch (by omega) (t₀ m₂).2 hod
      have hwlast : w ≠ (P (od m₂)).getLast (hP (od m₂)) := by
        intro h; rw [h, hP_last, sqVert_max (4 * L) (by omega) _ (hout_lt' _)] at hwmax; omega
      exact hC_zero_along m₁ (od m₂) hdisj_od2.1 hdisj_od2.2 w hwP hwlast _ ⟨htouch1, htouch2⟩
  have hpar_m1_arc : ∀ r ≤ len m₂,
      parity (vC m₁) B (dualCell L (((t₀ m₂).1 + r) % Kring)) = 0 := by
    intro r hr
    induction r with
    | zero =>
      rw [add_zero, Nat.mod_eq_of_lt (t₀ m₂).2]; exact hpar_m1_t0
    | succ r ihr =>
      set idx_r := ((t₀ m₂).1 + r) % Kring
      have hidx_lt' : idx_r < Kring := Nat.mod_lt _ hKring
      have hnext : (idx_r + 1) % Kring = ((t₀ m₂).1 + (r + 1)) % Kring := by
        dsimp only [idx_r]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have hst := parity_dualCell_step (hC m₁) (vC m₁) L (by omega) B
        (hC_bdry m₁) (hC_suppH m₁) (hC_suppV m₁) idx_r hidx_lt'
      rw [hnext, ihr (by omega), add_zero, hC_dual m₁ idx_r hidx_lt'] at hst
      -- Both dualEdgeVal of ev m₁ and od m₁ vanish at idx_r!
      have hzero_k : ∀ k : Fin N, k ≠ ev m₂ → k ≠ od m₂ →
          dualEdgeVal (walkH (P k)) (walkV (P k)) L idx_r = 0 := by
        intro k hke hko
        by_contra hne
        have h1 : dualEdgeVal (walkH (P k)) (walkV (P k)) L idx_r = 1 :=
          (zmod2_eq_zero_or_one _).resolve_left hne
        by_cases hr0 : r = 0
        · subst hr0
          have hidx0 : idx_r = (t₀ m₂).1 := by
            dsimp only [idx_r]; rw [add_zero, Nat.mod_eq_of_lt (t₀ m₂).2]
          rw [hidx0] at h1
          have hm1 := dualEdgeVal_walk_mem_W (hP_seg k) h1
          rcases ht₀_hit m₂ with hev | hod
          · exact Set.disjoint_left.mp (hW'_disj hke) hm1 (dualEdgeVal_walk_mem_W (hP_seg _) hev)
          · exact Set.disjoint_left.mp (hW'_disj hko) hm1 (dualEdgeVal_walk_mem_W (hP_seg _) hod)
        · obtain ⟨w, hwP, hwmax, ht1, ht2⟩ := dualEdgeVal_walk_exists_touch (by omega) hidx_lt' h1
          have hwlast : w ≠ (P k).getLast (hP k) := by
            intro h; rw [h, hP_last, sqVert_max (4 * L) (by omega) _ (hout_lt' _)] at hwmax; omega
          have h0 := hC_zero_along m₂ k hke hko w hwP hwlast _ ⟨ht1, ht2⟩
          have h1' := hpar1 m₂ r (by omega) (by omega)
          rw [h0] at h1'
          exact absurd h1' (by decide)
      rw [hzero_k (ev m₁) hdisj_ev1.1 hdisj_ev1.2,
        hzero_k (od m₁) hdisj_od1.1 hdisj_od1.2, add_zero] at hst
      exact hst
  -- Now contradict parity_const_on_connected on K' p!
  have hK_annulus : ∀ z ∈ K' p,
      (2 * (L : ℝ)) < max |z.re| |z.im| ∧ max |z.re| |z.im| < (4 * (L : ℝ)) := by
    intro z hz
    have hds := hK'_diam p z hz (s m₁) hs₁_K
    have hre_le : |z.re - (s m₁).re| ≤ dist z (s m₁) := by
      simpa [Complex.sub_re, dist_eq_norm] using Complex.abs_re_le_norm (z - s m₁)
    have him_le : |z.im - (s m₁).im| ≤ dist z (s m₁) := by
      simpa [Complex.sub_im, dist_eq_norm] using Complex.abs_im_le_norm (z - s m₁)
    have hre_d : |z.re - (s m₁).re| < (L : ℝ) / 4 := hre_le.trans_lt hds
    have him_d : |z.im - (s m₁).im| < (L : ℝ) / 4 := him_le.trans_lt hds
    have hs_bd := dualCell_bounds L (by omega) _ (Nat.mod_lt _ hKring) (hs_cell m₁)
    have hLR : (8 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hre1 : |(s m₁).re| - (L : ℝ) / 4 < |z.re| := by
      have := abs_sub_abs_le_abs_sub (s m₁).re z.re
      rw [abs_sub_comm] at this; linarith
    have him1 : |(s m₁).im| - (L : ℝ) / 4 < |z.im| := by
      have := abs_sub_abs_le_abs_sub (s m₁).im z.im
      rw [abs_sub_comm] at this; linarith
    have hre2 : |z.re| < |(s m₁).re| + (L : ℝ) / 4 := by
      have := abs_sub_abs_le_abs_sub z.re (s m₁).re; linarith
    have him2 : |z.im| < |(s m₁).im| + (L : ℝ) / 4 := by
      have := abs_sub_abs_le_abs_sub z.im (s m₁).im; linarith
    constructor
    · rcases le_max_iff.mp hs_bd.1 with h1 | h2
      · exact lt_max_of_lt_left (by linarith)
      · exact lt_max_of_lt_right (by linarith)
    · refine max_lt ?_ ?_
      · have := (le_max_left _ _).trans hs_bd.2; linarith
      · have := (le_max_right _ _).trans hs_bd.2; linarith
  have hK_bdd : ∀ z ∈ K' p,
      -(B : ℝ) ≤ z.re ∧ z.re ≤ (B : ℝ) ∧ -(B : ℝ) ≤ z.im ∧ z.im ≤ (B : ℝ) := by
    intro z hz
    have hlt := (hK_annulus z hz).2
    have h1 : |z.re| < 4 * (L : ℝ) := (le_max_left _ _).trans_lt hlt
    have h2 : |z.im| < 4 * (L : ℝ) := (le_max_right _ _).trans_lt hlt
    rw [abs_lt] at h1 h2
    have hB : (B : ℝ) = 5 * (L : ℝ) := by push_cast [B]; ring
    rw [hB]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hK_disj_W : ∀ i : Fin N, Disjoint (K' p) (W' i) := by
    intro i
    rw [Set.disjoint_left]
    intro z hzK hzW
    obtain ⟨w, _, hWi⟩ := hW'_comp i
    rw [hWi] at hzW
    have hzG : z ∈ G' := (connectedComponentIn_subset _ _ hzW).1
    rw [hG'] at hzG
    exact connectedComponentIn_subset _ _ hzG (hK'_sub p hzK)
  have hK_disj_H : ∀ e, hC m₁ e ≠ 0 → Disjoint (K' p) (hSeg e) := by
    intro e he
    rw [Set.disjoint_left]
    intro z hzK hze
    have hwalkH_seg : ∀ i, walkH (P i) e ≠ 0 → hSeg e ⊆ W' i := by
      intro i hne
      have : ∀ (L₀ : List (ℤ × ℤ)), (∀ q ∈ List.zip L₀ L₀.tail, stepSeg q.1 q.2 ⊆ W' i) →
          walkH L₀ e ≠ 0 → hSeg e ⊆ W' i := by
        intro L₀ hsg hne'
        induction L₀ with
        | nil => simp [walkH] at hne'
        | cons x xs ih =>
          cases xs with
          | nil => simp [walkH] at hne'
          | cons y ys =>
            simp only [walkH, Pi.add_apply] at hne'
            by_cases hs : stepH x y e = 0
            · rw [hs, zero_add] at hne'
              exact ih (fun q hq => hsg q (List.mem_cons_of_mem _ hq)) hne'
            · rw [stepH_eq_one_seg ((zmod2_eq_zero_or_one _).resolve_left hs)]
              exact hsg (x, y) List.mem_cons_self
      exact this (P i) (hP_seg i) hne
    have hsqH_not : ∀ R a l, (R = 2 * L ∨ R = 4 * L) → sqArcH R a l e ≠ 0 → False := by
      intro R a l hR hne
      have hm1 := sqArcH_ne_zero_max (by omega) hne
      -- Hence |e.2| = R and |e.1| ≤ R, |e.1 + 1| ≤ R!
      have hey : |e.2| = (R : ℤ) := by
        simp only [abs_eq_max_neg] at hm1 ⊢; omega
      have hex1 : -(R : ℤ) ≤ e.1 ∧ e.1 + 1 ≤ (R : ℤ) := by
        simp only [abs_eq_max_neg] at hm1; omega
      rcases hze with ⟨hz1, hz2, hz3⟩
      have hzm : max |z.re| |z.im| = (R : ℝ) := by
        have hre : |z.re| ≤ (R : ℝ) := by
          have ha : -(R : ℝ) ≤ (e.1 : ℝ) := by exact_mod_cast hex1.1
          have hb : (e.1 : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast hex1.2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have him : |z.im| = (R : ℝ) := by
          rw [hz3]; exact_mod_cast hey
        rw [him, max_eq_right hre]
      have hann := hK_annulus z hzK
      rcases hR with rfl | rfl <;> push_cast at hzm <;> linarith
    -- One of the summands of hC m₁ e is nonzero!
    have hsum_ne : walkH (P (ev m₁)) e ≠ 0 ∨ walkH (P (od m₁)) e ≠ 0 ∨
        sqArcH (2 * L) (idx (ev m₁)) (lenIn m₁) e ≠ 0 ∨
        sqArcH (4 * L) (outIdx (ev m₁)) (lenOut m₁) e ≠ 0 ∨
        sqArcH (4 * L) 0 (32 * L) e ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨h1, h2, h3, h4, h5⟩
      apply he
      dsimp only [hC, h0]; split_ifs <;> simp [h1, h2, h3, h4, h5]
    rcases hsum_ne with h1 | h2 | h3 | h4 | h5
    · exact Set.disjoint_left.mp (hK_disj_W (ev m₁)) hzK (hwalkH_seg (ev m₁) h1 hze)
    · exact Set.disjoint_left.mp (hK_disj_W (od m₁)) hzK (hwalkH_seg (od m₁) h2 hze)
    · exact hsqH_not (2 * L) _ _ (Or.inl rfl) h3
    · exact hsqH_not (4 * L) _ _ (Or.inr rfl) h4
    · exact hsqH_not (4 * L) _ _ (Or.inr rfl) h5
  have hK_disj_V : ∀ e, vC m₁ e ≠ 0 → Disjoint (K' p) (vSeg e) := by
    intro e he
    rw [Set.disjoint_left]
    intro z hzK hze
    have hwalkV_seg : ∀ i, walkV (P i) e ≠ 0 → vSeg e ⊆ W' i := by
      intro i hne
      have : ∀ (L₀ : List (ℤ × ℤ)), (∀ q ∈ List.zip L₀ L₀.tail, stepSeg q.1 q.2 ⊆ W' i) →
          walkV L₀ e ≠ 0 → vSeg e ⊆ W' i := by
        intro L₀ hsg hne'
        induction L₀ with
        | nil => simp [walkV] at hne'
        | cons x xs ih =>
          cases xs with
          | nil => simp [walkV] at hne'
          | cons y ys =>
            simp only [walkV, Pi.add_apply] at hne'
            by_cases hs : stepV x y e = 0
            · rw [hs, zero_add] at hne'
              exact ih (fun q hq => hsg q (List.mem_cons_of_mem _ hq)) hne'
            · rw [stepV_eq_one_seg ((zmod2_eq_zero_or_one _).resolve_left hs)]
              exact hsg (x, y) List.mem_cons_self
      exact this (P i) (hP_seg i) hne
    have hsqV_not : ∀ R a l, (R = 2 * L ∨ R = 4 * L) → sqArcV R a l e ≠ 0 → False := by
      intro R a l hR hne
      have hm1 := sqArcV_ne_zero_max (by omega) hne
      have hex : |e.1| = (R : ℤ) := by
        simp only [abs_eq_max_neg] at hm1 ⊢; omega
      have hey1 : -(R : ℤ) ≤ e.2 ∧ e.2 + 1 ≤ (R : ℤ) := by
        simp only [abs_eq_max_neg] at hm1; omega
      rcases hze with ⟨hz1, hz2, hz3⟩
      have hzm : max |z.re| |z.im| = (R : ℝ) := by
        have him : |z.im| ≤ (R : ℝ) := by
          have ha : -(R : ℝ) ≤ (e.2 : ℝ) := by exact_mod_cast hey1.1
          have hb : (e.2 : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast hey1.2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hre : |z.re| = (R : ℝ) := by
          rw [hz1]; exact_mod_cast hex
        rw [hre, max_eq_left him]
      have hann := hK_annulus z hzK
      rcases hR with rfl | rfl <;> push_cast at hzm <;> linarith
    have hsum_ne : walkV (P (ev m₁)) e ≠ 0 ∨ walkV (P (od m₁)) e ≠ 0 ∨
        sqArcV (2 * L) (idx (ev m₁)) (lenIn m₁) e ≠ 0 ∨
        sqArcV (4 * L) (outIdx (ev m₁)) (lenOut m₁) e ≠ 0 ∨
        sqArcV (4 * L) 0 (32 * L) e ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨h1, h2, h3, h4, h5⟩
      apply he
      dsimp only [vC, v0]; split_ifs <;> simp [h1, h2, h3, h4, h5]
    rcases hsum_ne with h1 | h2 | h3 | h4 | h5
    · exact Set.disjoint_left.mp (hK_disj_W (ev m₁)) hzK (hwalkV_seg (ev m₁) h1 hze)
    · exact Set.disjoint_left.mp (hK_disj_W (od m₁)) hzK (hwalkV_seg (od m₁) h2 hze)
    · exact hsqV_not (2 * L) _ _ (Or.inl rfl) h3
    · exact hsqV_not (4 * L) _ _ (Or.inr rfl) h4
    · exact hsqV_not (4 * L) _ _ (Or.inr rfl) h5
  have hpeq := parity_const_on_connected (by omega : (1 : ℤ) ≤ B)
    (hC_bdry m₁) (hC_suppH m₁) (hC_suppV m₁)
    (hK'_conn p) hK_bdd hK_disj_H hK_disj_V
    hs₁_K (hs_cell m₁) hs₂_K (hs_cell m₂)
  rw [hpar1 m₁ (d m₁) (hd1 m₁) (hd2 m₁), hpar_m1_arc (d m₂) (hd2 m₂)] at hpeq
  exact absurd hpeq (by decide)

/-! ### Part C: Property S, finite crossing components, and local access -/

def PropertyS (S : Set ℂ) : Prop :=
  ∀ ε > 0, ∃ (M : ℕ) (K : Fin M → Set ℂ),
    (∀ j, K j ⊆ S) ∧ (∀ j, IsConnected (K j)) ∧
    (∀ j, ∀ z₁ ∈ K j, ∀ z₂ ∈ K j, dist z₁ z₂ < ε) ∧ S ⊆ ⋃ j, K j

lemma isOpen_connectedComponentIn_complex {U : Set ℂ} (hU : IsOpen U) (z : ℂ) :
    IsOpen (connectedComponentIn U z) := by
  rw [Metric.isOpen_iff]
  intro w hw
  have hwU : w ∈ U := connectedComponentIn_subset U z hw
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU w hwU
  refine ⟨r, hr, ?_⟩
  rw [connectedComponentIn_eq hw]
  exact ((convex_ball w r).isConnected ⟨w, Metric.mem_ball_self hr⟩).isPreconnected.subset_connectedComponentIn
    (Metric.mem_ball_self hr) hball

lemma isPathConnected_of_isOpen_isConnected_complex {W : Set ℂ}
    (hW_open : IsOpen W) (hW_conn : IsConnected W) : IsPathConnected W := by
  obtain ⟨a, ha⟩ := hW_conn.nonempty
  refine ⟨a, ha, ?_⟩
  let U := {b ∈ W | JoinedIn W a b}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro b ⟨hbW, hab⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open b hbW
    refine ⟨r, hr, fun z hz => ⟨hball hz, ?_⟩⟩
    have hbz := ((convex_ball b r).isPathConnected ⟨b, Metric.mem_ball_self hr⟩).joinedIn
      b (Metric.mem_ball_self hr) z hz
    exact hab.trans (hbz.mono hball)
  have hV_open : IsOpen (W \ U) := by
    rw [Metric.isOpen_iff]
    intro b ⟨hbW, hbU⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open b hbW
    refine ⟨r, hr, fun z hz => ⟨hball hz, fun ⟨_, haz⟩ => hbU ⟨hbW, ?_⟩⟩⟩
    have hzb := ((convex_ball b r).isPathConnected ⟨b, Metric.mem_ball_self hr⟩).joinedIn
      z hz b (Metric.mem_ball_self hr)
    exact haz.trans (hzb.mono hball)
  intro b hb
  by_contra hnot
  have hmem := hW_conn.isPreconnected U (W \ U) hU_open hV_open
    (fun z hz => by by_cases h : z ∈ U <;> simp [h, hz])
    ⟨a, ha, ha, JoinedIn.refl ha⟩ ⟨b, hb, hb, fun h => hnot h.2⟩
  rcases hmem with ⟨w, _, hw1, hw2⟩
  exact hw2.2 hw1

lemma exists_path_with_clearance {W : Set ℂ} (hW_open : IsOpen W) (hW_conn : IsConnected W)
    {a b : ℂ} (ha : a ∈ W) (hb : b ∈ W) :
    ∃ (γ : unitInterval → ℂ) (δ : ℝ), 0 < δ ∧ Continuous γ ∧ γ 0 = a ∧ γ 1 = b ∧
      ∀ t : unitInterval, Metric.ball (γ t) δ ⊆ W := by
  classical
  have hpc := isPathConnected_of_isOpen_isConnected_complex hW_open hW_conn
  obtain ⟨γ, hγW⟩ := hpc.joinedIn a ha b hb
  -- Compactness of γ '' univ ⊆ W yields uniform clearance δ > 0
  have hcomp : IsCompact (γ '' Set.univ) := isCompact_univ.image γ.continuous
  have hsub : γ '' Set.univ ⊆ W := by rintro _ ⟨t, _, rfl⟩; exact hγW t
  have hball_ex : ∀ z ∈ γ '' Set.univ, ∃ r > 0, Metric.ball z r ⊆ W := fun z hz =>
    Metric.isOpen_iff.mp hW_open z (hsub hz)
  choose rad hrad_pos hrad_sub using hball_ex
  have hcov : γ '' Set.univ ⊆ ⋃ z ∈ γ '' Set.univ, Metric.ball z (if hz : z ∈ γ '' Set.univ then rad z hz / 2 else 1) := by
    intro z hz
    refine Set.mem_biUnion hz ?_
    rw [dite_eq_left hz]
    exact Metric.mem_ball_self (half_pos (hrad_pos z hz))
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hcomp.elim_finite_subcover_image
    (fun z _ => Metric.isOpen_ball) hcov
  have hF_ne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have ha' : a ∈ γ '' Set.univ := ⟨0, trivial, γ.source⟩
    have := hF_cov ha'
    simp [h] at this
  let radF : ℂ → ℝ := fun z => if hz : z ∈ γ '' Set.univ then rad z hz / 2 else 1
  obtain ⟨z₀, hz₀Ft, hz₀_min'⟩ := hF_fin.toFinset.exists_min_image radF (hF_fin.toFinset_nonempty.mpr hF_ne)
  have hz₀F : z₀ ∈ F := hF_fin.mem_toFinset.mp hz₀Ft
  have hz₀_min : ∀ z ∈ F, radF z₀ ≤ radF z := fun z hz => hz₀_min' z (hF_fin.mem_toFinset.mpr hz)
  have hδ_pos : 0 < radF z₀ := by
    dsimp only [radF]
    rw [dite_eq_left (hF_sub hz₀F)]
    exact half_pos (hrad_pos z₀ (hF_sub hz₀F))
  refine ⟨γ, radF z₀, hδ_pos, γ.continuous, γ.source, γ.target, ?_⟩
  intro t w hw
  have ht_mem := hF_cov ⟨t, trivial, rfl⟩
  simp only [Set.mem_iUnion] at ht_mem
  rcases ht_mem with ⟨z, hzF, htz⟩
  have hz_im : z ∈ γ '' Set.univ := hF_sub hzF
  have hmin : radF z₀ ≤ rad z hz_im / 2 := by
    have := hz₀_min z hzF; dsimp only [radF] at this; rwa [dite_eq_left hz_im] at this
  rw [dite_eq_left hz_im] at htz
  apply hrad_sub z hz_im
  rw [Metric.mem_ball] at hw htz ⊢
  calc dist w z ≤ dist w (γ t) + dist (γ t) z := dist_triangle _ _ _
    _ < radF z₀ + rad z hz_im / 2 := add_lt_add hw htz
    _ ≤ rad z hz_im / 2 + rad z hz_im / 2 := by linarith
    _ = rad z hz_im := add_halves _

lemma component_reaches_outer {S : Set ℂ} (hS : IsClosed S) {y x : ℂ} {r : ℝ} (hr : 0 < r)
    (hG_not : ¬ connectedComponentIn Sᶜ y ⊆ Metric.ball x r)
    {z : ℂ} (hz : z ∈ connectedComponentIn Sᶜ y ∩ Metric.ball x r) :
    ∃ q ∈ connectedComponentIn (connectedComponentIn Sᶜ y ∩ Metric.ball x r) z,
      7 * r / 8 ≤ dist q x := by
  set G := connectedComponentIn Sᶜ y
  set W := connectedComponentIn (G ∩ Metric.ball x r) z
  by_contra hall
  push Not at hall
  have hG_open : IsOpen G := isOpen_connectedComponentIn_complex hS.isOpen_compl y
  have hW_open : IsOpen W := isOpen_connectedComponentIn_complex (hG_open.inter Metric.isOpen_ball) z
  have hW_sub_ball : W ⊆ Metric.ball x (7 * r / 8) := fun w hw => hall w hw
  -- Show G \ W is also open, contradicting connectedness of G!
  have hGW_open : IsOpen (G \ W) := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwG, hwW⟩
    by_cases hwb : w ∈ Metric.ball x r
    · -- w ∈ G ∩ ball x r, so its component W' in G ∩ ball x r is open and disjoint from W!
      let W' := connectedComponentIn (G ∩ Metric.ball x r) w
      have hW'_open : IsOpen W' :=
        isOpen_connectedComponentIn_complex (hG_open.inter Metric.isOpen_ball) w
      have hwW' : w ∈ W' := mem_connectedComponentIn ⟨hwG, hwb⟩
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hW'_open w hwW'
      refine ⟨ρ, hρ, fun u hu => ⟨(connectedComponentIn_subset _ _ (hball hu)).1, fun huW => ?_⟩⟩
      have heq : W' = W := by
        have h1 : W' = connectedComponentIn (G ∩ Metric.ball x r) u := connectedComponentIn_eq (hball hu)
        have h2 : W = connectedComponentIn (G ∩ Metric.ball x r) u := connectedComponentIn_eq huW
        exact h1.trans h2.symm
      exact hwW (heq ▸ hwW')
    · -- w ∉ ball x r, so dist w x ≥ r > 7r/8; ball w (r/8) is disjoint from ball x (7r/8) ⊇ W!
      obtain ⟨ρ, hρ, hballG⟩ := Metric.isOpen_iff.mp hG_open w hwG
      refine ⟨min ρ (r / 8), lt_min hρ (by linarith), fun u hu =>
        ⟨hballG (Metric.ball_subset_ball (min_le_left _ _) hu), fun huW => ?_⟩⟩
      have h1 : dist u w < r / 8 := Metric.ball_subset_ball (min_le_right _ _) hu
      have h2 : dist u x < 7 * r / 8 := hW_sub_ball huW
      have h3 : r ≤ dist w x := by rw [Metric.mem_ball] at hwb; linarith
      have htri : dist w x ≤ dist w u + dist u x := dist_triangle _ _ _
      rw [dist_comm w u] at htri
      linarith
  have hy_mem : y ∈ Sᶜ := by
    by_contra hy
    have hGe : G = ∅ := by
      dsimp only [G]; simp [connectedComponentIn, hy]
    rw [hGe] at hz; exact hz.1
  have hG_conn : IsConnected G := isConnected_connectedComponentIn_iff.mpr hy_mem
  obtain ⟨w₀, hw₀G, hw₀not⟩ := Set.not_subset.mp hG_not
  have hw₀_notW : w₀ ∉ W := fun h => hw₀not ((connectedComponentIn_subset _ _ h).2)
  have hmem := hG_conn.isPreconnected W (G \ W) hW_open hGW_open
    (fun w hw => by by_cases h : w ∈ W <;> simp [h, hw])
    ⟨z, hz.1, mem_connectedComponentIn hz⟩ ⟨w₀, hw₀G, hw₀G, hw₀_notW⟩
  rcases hmem with ⟨w, _, hw1, hw2⟩
  exact hw2.2 hw1

lemma finite_crossing_components {S : Set ℂ} (hS : IsClosed S) (hPS : PropertyS S)
    {y x : ℂ} {r : ℝ} (hr : 0 < r)
    (hG_not : ¬ connectedComponentIn Sᶜ y ⊆ Metric.ball x r) :
    ({W : Set ℂ | ∃ z ∈ connectedComponentIn Sᶜ y ∩ Metric.ball x (r / 8),
      W = connectedComponentIn (connectedComponentIn Sᶜ y ∩ Metric.ball x r) z}).Finite := by
  classical
  set G := connectedComponentIn Sᶜ y
  set ℱ := {W : Set ℂ | ∃ z ∈ G ∩ Metric.ball x (r / 8),
    W = connectedComponentIn (G ∩ Metric.ball x r) z}
  obtain ⟨M, K, hK_sub, hK_conn, hK_diam, hS_cov⟩ := hPS (r / 32) (by linarith)
  by_contra hinf
  have hinf' : ℱ.Infinite := hinf
  -- Extract N = 2 * M + 2 pairwise distinct elements of ℱ
  set N := 2 * M + 2
  have hex_inj : ∃ W : Fin N → Set ℂ, Function.Injective W ∧ ∀ i, W i ∈ ℱ := by
    obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq N
    let e := F.equivFinOfCardEq hF_card
    exact ⟨fun i => (e.symm i).1, fun i j h => e.symm.injective (Subtype.ext h),
      fun i => hF_sub (e.symm i).2⟩
  obtain ⟨W, hW_inj, hW_mem⟩ := hex_inj
  have hW_disj : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro w hwi hwj
    rcases hW_mem i with ⟨zi, _, hWi⟩
    rcases hW_mem j with ⟨zj, _, hWj⟩
    rw [hWi] at hwi; rw [hWj] at hwj
    have heq : W i = W j := by
      rw [hWi, hWj, connectedComponentIn_eq hwi, connectedComponentIn_eq hwj]
    exact hij (hW_inj heq)
  -- For each i, pick p_in ∈ W i ∩ ball x (r/8) and q_out ∈ W i with 7r/8 ≤ dist q_out x,
  -- and connect them with a path with positive clearance δ_i!
  have hG_open : IsOpen G := isOpen_connectedComponentIn_complex hS.isOpen_compl y
  have hpath_ex : ∀ i : Fin N, ∃ (p_in q_out : ℂ) (γ : unitInterval → ℂ) (δ : ℝ),
      0 < δ ∧ p_in ∈ Metric.ball x (r / 8) ∧ 7 * r / 8 ≤ dist q_out x ∧
      Continuous γ ∧ γ 0 = p_in ∧ γ 1 = q_out ∧
      ∀ t : unitInterval, Metric.ball (γ t) δ ⊆ W i := by
    intro i
    rcases hW_mem i with ⟨zi, ⟨hziG, hzib⟩, hWi⟩
    have hzi_r : zi ∈ G ∩ Metric.ball x r :=
      ⟨hziG, Metric.ball_subset_ball (by linarith) hzib⟩
    have hW_open : IsOpen (W i) := by
      rw [hWi]; exact isOpen_connectedComponentIn_complex (hG_open.inter Metric.isOpen_ball) zi
    have hW_conn : IsConnected (W i) := by
      rw [hWi]; exact isConnected_connectedComponentIn_iff.mpr hzi_r
    obtain ⟨q, hqW, hqd⟩ := component_reaches_outer hS hr hG_not hzi_r
    have hziW : zi ∈ W i := hWi ▸ mem_connectedComponentIn hzi_r
    have hqWi : q ∈ W i := hWi ▸ hqW
    obtain ⟨γ, δ, hδ, hγc, hγ0, hγ1, hγb⟩ := exists_path_with_clearance hW_open hW_conn hziW hqWi
    exact ⟨zi, q, γ, δ, hδ, hzib, hqd, hγc, hγ0, hγ1, hγb⟩
  choose p_in q_out γ δ hδ_pos hp_in hq_out hγ_cont hγ0 hγ1 hγ_ball using hpath_ex
  -- Take uniform δ₀ = min_i δ i > 0 and choose integer L ≥ 8 with 3 * (r / (8 * L)) < δ₀!
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.univ.exists_min_image δ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set δ₀ := δ i₀
  have hδ₀_pos : 0 < δ₀ := hδ_pos i₀
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (3 * r / (8 * δ₀))
  set L : ℕ := max 8 L₀
  have hL8 : 8 ≤ L := le_max_left 8 L₀
  set h : ℝ := r / (8 * (L : ℝ))
  have hh_pos : 0 < h := by positivity
  have h3h_lt : 3 * h < δ₀ := by
    have hLgt : 3 * r / (8 * δ₀) < (L : ℝ) := hL₀.trans_le (by exact_mod_cast le_max_right 8 L₀)
    rw [div_lt_iff₀ (by positivity)] at hLgt
    dsimp only [h]
    have : 3 * (r / (8 * (L : ℝ))) = 3 * r / (8 * (L : ℝ)) := by ring
    rw [this, div_lt_iff₀ (by positivity)]
    linarith
  -- Define affine rescaling homeomorphism φ z = (z - x) / h
  let φ : ℂ ≃ₜ ℂ :=
    { toFun := fun z => (z - x) / (h : ℂ)
      invFun := fun w => (h : ℂ) * w + x
      left_inv := fun z => by
        have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
        field_simp [hh0]; ring
      right_inv := fun w => by
        have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
        field_simp [hh0]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφ_dist : ∀ u v : ℂ, dist (φ u) (φ v) = dist u v / h := by
    intro u v
    change dist ((u - x) / (h : ℂ)) ((v - x) / (h : ℂ)) = dist u v / h
    rw [dist_eq_norm, dist_eq_norm, ← sub_div, sub_sub_sub_cancel_right, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
  have hφ_ball : ∀ c ρ, φ '' Metric.ball c ρ = Metric.ball (φ c) (ρ / h) := by
    intro c ρ
    ext w
    simp only [Set.mem_image, Metric.mem_ball]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hφ_dist]; exact div_lt_div_of_pos_right hz hh_pos
    · intro hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      have h1 : dist (φ (φ.symm w)) (φ c) < ρ / h := by rwa [φ.apply_symm_apply]
      rw [hφ_dist] at h1
      exact (div_lt_div_iff_of_pos_right hh_pos).mp h1
  have hφ_zero : φ x = 0 := by simp [φ]
  have hφ_ball_r : φ '' Metric.ball x r = Metric.ball (0 : ℂ) (8 * (L : ℝ)) := by
    rw [hφ_ball, hφ_zero]
    have : r / h = 8 * (L : ℝ) := by dsimp only [h]; field_simp [hh_pos.ne']
    rw [this]
  have hφ_connComp : ∀ (U : Set ℂ) (u : ℂ),
      φ '' connectedComponentIn U u = connectedComponentIn (φ '' U) (φ u) := by
    intro U u
    apply Set.Subset.antisymm
    · by_cases hu : u ∈ U
      · have hconn := (isConnected_connectedComponentIn_iff.mpr hu).image φ φ.continuous.continuousOn
        exact hconn.isPreconnected.subset_connectedComponentIn ⟨u, mem_connectedComponentIn hu, rfl⟩
          (Set.image_mono (connectedComponentIn_subset U u))
      · have hE : connectedComponentIn U u = ∅ := by simp [connectedComponentIn, hu]
        rw [hE, Set.image_empty]; exact Set.empty_subset _
    · intro w hw
      have hφu : φ u ∈ φ '' U := by
        by_contra h
        have hE : connectedComponentIn (φ '' U) (φ u) = ∅ := by simp [connectedComponentIn, h]
        rw [hE] at hw; exact hw
      have hu : u ∈ U := by rcases hφu with ⟨u', hu', heq⟩; rwa [← φ.injective heq]
      have hconn := (isConnected_connectedComponentIn_iff.mpr hφu).image φ.symm
        φ.symm.continuous.continuousOn
      have hsub : φ.symm '' connectedComponentIn (φ '' U) (φ u) ⊆ connectedComponentIn U u := by
        refine hconn.isPreconnected.subset_connectedComponentIn
          ⟨φ u, mem_connectedComponentIn hφu, φ.symm_apply_apply u⟩ ?_
        rintro _ ⟨v, hv, rfl⟩
        rcases connectedComponentIn_subset _ _ hv with ⟨v', hv', rfl⟩
        simpa [φ.symm_apply_apply] using hv'
      exact ⟨φ.symm w, hsub ⟨w, hw, rfl⟩, φ.apply_symm_apply w⟩
  -- Apply exists_crossing_grid_walk to each rescaled W' i = φ '' W i!
  set S' := φ '' S
  set G' := φ '' G
  set W' : Fin N → Set ℂ := fun i => φ '' W i
  set K' : Fin M → Set ℂ := fun j => φ '' K j
  have hG'_eq : G' = connectedComponentIn S'ᶜ (φ y) := by
    dsimp only [G', G, S']
    rw [hφ_connComp, Set.image_compl_eq φ.bijective]
  have hW'_comp : ∀ i, ∃ z ∈ G' ∩ Metric.ball (0 : ℂ) (8 * (L : ℝ)),
      W' i = connectedComponentIn (G' ∩ Metric.ball (0 : ℂ) (8 * (L : ℝ))) z := by
    intro i
    rcases hW_mem i with ⟨zi, ⟨hziG, hzib⟩, hWi⟩
    have hzi_r : zi ∈ G ∩ Metric.ball x r := ⟨hziG, Metric.ball_subset_ball (by linarith) hzib⟩
    refine ⟨φ zi, ?_, ?_⟩
    · rw [← hφ_ball_r, ← Set.image_inter φ.injective]; exact ⟨zi, hzi_r, rfl⟩
    · dsimp only [W']
      rw [hWi, hφ_connComp, Set.image_inter φ.injective, hφ_ball_r]
  have hW'_disj : Pairwise fun i j => Disjoint (W' i) (W' j) := fun i j hij =>
    Set.disjoint_image_of_injective φ.injective (hW_disj hij)
  have hwalk_ex : ∀ i : Fin N, ∃ (P : List (ℤ × ℤ)) (hP : P ≠ []),
      P.Nodup ∧ IsGridWalk P ∧
      max |(P.head hP).1| |(P.head hP).2| = (2 * L : ℤ) ∧
      max |(P.getLast hP).1| |(P.getLast hP).2| = (4 * L : ℤ) ∧
      (∀ w ∈ P, w ≠ P.head hP → w ≠ P.getLast hP →
        (2 * L : ℤ) < max |w.1| |w.2| ∧ max |w.1| |w.2| < (4 * L : ℤ)) ∧
      (∀ p ∈ List.zip P P.tail, stepSeg p.1 p.2 ⊆ W' i) := by
    intro i
    refine exists_crossing_grid_walk (W := W' i) (L := L) (by omega)
      (p_in := φ (p_in i)) (p_out := φ (q_out i)) ?_ ?_ ?_
    · have hnorm : ‖φ (p_in i)‖ < (L : ℝ) := by
        have h1 : dist (φ (p_in i)) 0 = dist (p_in i) x / h := by rw [← hφ_zero, hφ_dist]
        rw [dist_zero_right] at h1; rw [h1]
        have hp : dist (p_in i) x < r / 8 := hp_in i
        have hdiv : (r / 8) / h = (L : ℝ) := by dsimp only [h]; field_simp [hh_pos.ne']
        rw [← hdiv]; exact div_lt_div_of_pos_right hp hh_pos
      have hre : |(φ (p_in i)).re| < 2 * (L : ℝ) :=
        (Complex.abs_re_le_norm _).trans_lt (by linarith [show (0 : ℝ) < L by positivity])
      have him : |(φ (p_in i)).im| < 2 * (L : ℝ) :=
        (Complex.abs_im_le_norm _).trans_lt (by linarith [show (0 : ℝ) < L by positivity])
      exact ⟨hre, him⟩
    · have hnorm : 7 * (L : ℝ) ≤ ‖φ (q_out i)‖ := by
        have h1 : dist (φ (q_out i)) 0 = dist (q_out i) x / h := by rw [← hφ_zero, hφ_dist]
        rw [dist_zero_right] at h1; rw [h1]
        have hdiv : (7 * r / 8) / h = 7 * (L : ℝ) := by dsimp only [h]; field_simp [hh_pos.ne']
        rw [← hdiv]; exact div_le_div_of_nonneg_right (hq_out i) hh_pos.le
      by_contra hle
      push Not at hle
      have hre : |(φ (q_out i)).re| ≤ 4 * (L : ℝ) + 2 := (le_max_left _ _).trans hle
      have him : |(φ (q_out i)).im| ≤ 4 * (L : ℝ) + 2 := (le_max_right _ _).trans hle
      have hsq : ‖φ (q_out i)‖ ^ 2 ≤ 2 * (4 * (L : ℝ) + 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : (φ (q_out i)).re ^ 2 ≤ (4 * (L : ℝ) + 2) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (φ (q_out i)).re]
        have h2 : (φ (q_out i)).im ^ 2 ≤ (4 * (L : ℝ) + 2) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (φ (q_out i)).im]
        linarith
      have hLR : (8 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL8
      nlinarith [norm_nonneg (φ (q_out i))]
    · refine ⟨φ ∘ γ i, φ.continuous.comp (hγ_cont i), by simp [hγ0 i], by simp [hγ1 i], ?_⟩
      intro t
      have hδi : 3 * h < δ i := h3h_lt.trans_le (hi₀_min i (Finset.mem_univ i))
      have hsub : Metric.ball (φ (γ i t)) 3 = φ '' Metric.ball (γ i t) (3 * h) := by
        rw [hφ_ball, mul_div_cancel_right₀ _ hh_pos.ne']
      dsimp only [Function.comp_apply, W']
      rw [hsub]
      exact Set.image_mono ((Metric.ball_subset_ball hδi.le).trans (hγ_ball i t))
  choose P0 hP0 hP0_nd hP0_w hP0_head hP0_last hP0_int hP0_seg using hwalk_ex
  -- Extract indices idx0, outIdx0 on ∂Sq(2L), ∂Sq(4L)
  have hidx0_ex : ∀ i, ∃ k < 16 * L, sqVert (2 * L) k = (P0 i).head (hP0 i) := fun i => by
    simpa [show 8 * (2 * L) = 16 * L by omega] using sqVert_surj (2 * L) (by omega) _ (hP0_head i)
  have hout0_ex : ∀ i, ∃ k < 32 * L, sqVert (4 * L) k = (P0 i).getLast (hP0 i) := fun i => by
    simpa [show 8 * (4 * L) = 32 * L by omega] using sqVert_surj (4 * L) (by omega) _ (hP0_last i)
  choose idx0 hidx0_lt hidx0_eq using hidx0_ex
  choose out0 hout0_lt hout0_eq using hout0_ex
  -- Show idx0 is injective (because W' i are pairwise disjoint!)
  have hidx0_inj : Function.Injective idx0 := by
    intro i j hij
    by_contra hne
    have hhead_eq : (P0 i).head (hP0 i) = (P0 j).head (hP0 j) := by
      rw [← hidx0_eq i, ← hidx0_eq j, hij]
    have hmem_aux : ∀ (L₀ : List (ℤ × ℤ)) (hL₀ : L₀ ≠ []) (W₀ : Set ℂ),
        max |(L₀.head hL₀).1| |(L₀.head hL₀).2| = (2 * L : ℤ) →
        max |(L₀.getLast hL₀).1| |(L₀.getLast hL₀).2| = (4 * L : ℤ) →
        (∀ p ∈ List.zip L₀ L₀.tail, stepSeg p.1 p.2 ⊆ W₀) →
        gridPt (L₀.head hL₀) ∈ W₀ := by
      intro L₀ hL₀ W₀ h1 h2 hseg
      cases L₀ with
      | nil => exact absurd rfl hL₀
      | cons a xs =>
        cases xs with
        | nil =>
          simp only [List.head_cons, List.getLast_singleton] at h1 h2; omega
        | cons b rest =>
          exact hseg (a, b) List.mem_cons_self (left_mem_segment ℝ _ _)
    have hmem : ∀ k, gridPt ((P0 k).head (hP0 k)) ∈ W' k := fun k =>
      hmem_aux (P0 k) (hP0 k) (W' k) (hP0_head k) (hP0_last k) (hP0_seg k)
    exact Set.disjoint_left.mp (hW'_disj hne) (hmem i) (hhead_eq ▸ hmem j)
  -- Sort by idx0 using Finset.orderEmbOfFin!
  set S_idx : Finset ℕ := Finset.univ.image idx0
  have hS_card : S_idx.card = N := by
    rw [Finset.card_image_of_injective _ hidx0_inj, Finset.card_fin]
  let ord : Fin N ↪o ℕ := S_idx.orderEmbOfFin hS_card
  have hperm_ex : ∀ i : Fin N, ∃ j : Fin N, idx0 j = ord i := fun i => by
    have hm : ord i ∈ S_idx := Finset.orderEmbOfFin_mem S_idx hS_card i
    simpa [S_idx] using hm
  choose perm hperm_eq using hperm_ex
  have hperm_inj : Function.Injective perm := fun i j hij =>
    ord.injective ((hperm_eq i).symm.trans (congrArg idx0 hij |>.trans (hperm_eq j)))
  -- Apply no_many_crossing_walks to the sorted family!
  refine no_many_crossing_walks hL8 hG'_eq
    (K' := K')
    (fun j => Set.image_mono (hK_sub j))
    (fun j => (hK_conn j).image φ φ.continuous.continuousOn)
    (fun j z₁ hz₁ z₂ hz₂ => ?_)
    (by
      rintro z ⟨w, hw, rfl⟩
      have hw' := hS_cov hw
      simp only [Set.mem_iUnion] at hw' ⊢
      rcases hw' with ⟨j, hwj⟩
      exact ⟨j, w, hwj, rfl⟩)
    (W' := fun i => W' (perm i))
    (fun i => hW'_comp (perm i))
    (fun i j hij => hW'_disj (fun h => hij (hperm_inj h)))
    (P := fun i => P0 (perm i))
    (fun i => hP0 (perm i))
    (fun i => hP0_nd (perm i))
    (fun i => hP0_w (perm i))
    (idx := fun i => ord i)
    (fun i => hperm_eq i ▸ hidx0_lt (perm i))
    ord.strictMono
    (fun i => (hidx0_eq (perm i)).symm.trans (by rw [hperm_eq i]))
    (outIdx := fun i => out0 (perm i))
    (fun i => hout0_lt (perm i))
    (fun i => (hout0_eq (perm i)).symm)
    (fun i => hP0_int (perm i))
    (fun i => hP0_seg (perm i))
  -- Verify diameter of K' j < L / 4
  rcases hz₁ with ⟨u₁, hu₁, rfl⟩
  rcases hz₂ with ⟨u₂, hu₂, rfl⟩
  rw [hφ_dist]
  have hdiv : (r / 32) / h = (L : ℝ) / 4 := by dsimp only [h]; field_simp [hh_pos.ne']; ring
  rw [← hdiv]
  exact div_lt_div_of_pos_right (hK_diam j u₁ hu₁ u₂ hu₂) hh_pos

lemma local_access_peano {S : Set ℂ} (hS : IsClosed S) (hPS : PropertyS S)
    {y x : ℂ} (hy : y ∉ S) (hx : x ∈ frontier (connectedComponentIn Sᶜ y)) {r : ℝ} (hr : 0 < r) :
    ∃ W : Set ℂ, IsConnected W ∧ W ⊆ connectedComponentIn Sᶜ y ∩ Metric.ball x r ∧ x ∈ closure W := by
  set G := connectedComponentIn Sᶜ y
  by_cases hsub : G ⊆ Metric.ball x r
  · exact ⟨G, isConnected_connectedComponentIn_iff.mpr hy, Set.subset_inter Subset.rfl hsub, hx.1⟩
  · set ℱ := {W : Set ℂ | ∃ z ∈ G ∩ Metric.ball x (r / 8),
      W = connectedComponentIn (G ∩ Metric.ball x r) z}
    have hfin : ℱ.Finite := finite_crossing_components hS hPS hr hsub
    have hcov : G ∩ Metric.ball x (r / 8) ⊆ ⋃ W ∈ ℱ, W := by
      intro z hz
      refine Set.mem_biUnion ⟨z, hz, rfl⟩ ?_
      exact mem_connectedComponentIn ⟨hz.1, Metric.ball_subset_ball (by linarith) hz.2⟩
    have hx_cl : x ∈ closure (G ∩ Metric.ball x (r / 8)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w, hwG, hwd⟩ := Metric.mem_closure_iff.mp hx.1 (min ε (r / 8))
        (lt_min hε (by linarith))
      exact ⟨w, ⟨hwG, by rw [Metric.mem_ball, dist_comm]; exact hwd.trans_le (min_le_right _ _)⟩,
        hwd.trans_le (min_le_left _ _)⟩
    have hx_cl_u : x ∈ closure (⋃ W ∈ ℱ, W) := closure_mono hcov hx_cl
    rw [hfin.closure_biUnion] at hx_cl_u
    simp only [Set.mem_iUnion] at hx_cl_u
    rcases hx_cl_u with ⟨W, ⟨z, hz, rfl⟩, hxW⟩
    have hzr : z ∈ G ∩ Metric.ball x r := ⟨hz.1, Metric.ball_subset_ball (by linarith) hz.2⟩
    exact ⟨connectedComponentIn (G ∩ Metric.ball x r) z,
      isConnected_connectedComponentIn_iff.mpr hzr,
      connectedComponentIn_subset _ _, hxW⟩

lemma propertyS_of_two_intervals {X : ℝ → ℂ} (hX : Continuous X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    PropertyS (X '' Set.Icc 0 a ∪ X '' Set.Icc b 1) := by
  intro ε hε
  have hcomp : IsCompact (Set.Icc (min 0 b) (max a 1)) := isCompact_Icc
  have hunif := hcomp.uniformContinuousOn_of_continuous hX.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((max a 1 - min 0 b + 1) / δ)
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn; simp at hn
    have hnum : 0 < max a 1 - min 0 b + 1 := by
      have : min 0 b ≤ 0 := min_le_left _ _
      have : 1 ≤ max a 1 := le_max_right _ _
      linarith
    have : (0 : ℝ) < (max a 1 - min 0 b + 1) / δ := div_pos hnum hδ_pos
    linarith
  let segL (k : Fin n) : Set ℝ :=
    Set.Icc ((k.1 : ℝ) * a / (n : ℝ)) (((k.1 + 1 : ℕ) : ℝ) * a / (n : ℝ))
  let segR (k : Fin n) : Set ℝ :=
    Set.Icc (b + (k.1 : ℝ) * (1 - b) / (n : ℝ)) (b + ((k.1 + 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ))
  let K : Fin (n + n) → Set ℂ := fun j =>
    if hj : j.1 < n then X '' segL ⟨j.1, hj⟩ else X '' segR ⟨j.1 - n, by omega⟩
  have hlen_a : a / (n : ℝ) < δ := by
    have h1 : a ≤ max a 1 - min 0 b + 1 := by
      have : min 0 b ≤ 0 := min_le_left _ _
      have : a ≤ max a 1 := le_max_left _ _
      linarith
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_lt_iff₀ hnR]
    have h2 : max a 1 - min 0 b + 1 < (n : ℝ) * δ := by
      rwa [div_lt_iff₀ hδ_pos] at hn
    linarith
  have hlen_b : (1 - b) / (n : ℝ) < δ := by
    have h1 : 1 - b ≤ max a 1 - min 0 b + 1 := by
      have : min 0 b ≤ b := min_le_right _ _
      have : 1 ≤ max a 1 := le_max_right _ _
      linarith
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_lt_iff₀ hnR]
    have h2 : max a 1 - min 0 b + 1 < (n : ℝ) * δ := by
      rwa [div_lt_iff₀ hδ_pos] at hn
    linarith
  refine ⟨n + n, K, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [K]; split_ifs with hj
    · refine Set.Subset.trans (Set.image_mono ?_) Set.subset_union_left
      intro t ⟨ht1, ht2⟩
      refine ⟨le_trans (by positivity) ht1, ht2.trans ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have : ((j.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j.1 + 1 ≤ n by omega)
      nlinarith
    · refine Set.Subset.trans (Set.image_mono ?_) Set.subset_union_right
      intro t ⟨ht1, ht2⟩
      dsimp only [segR] at ht1 ht2
      have h1b : 0 ≤ 1 - b := by linarith
      have hpos_term : 0 ≤ ((j.1 - n : ℕ) : ℝ) * (1 - b) / (n : ℝ) := by positivity
      refine ⟨by linarith, ht2.trans ?_⟩
      have hle : ((j.1 - n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j.1 - n + 1 ≤ n by omega)
      have hfrac : ((j.1 - n + 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ) ≤ 1 - b := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
  · intro j
    dsimp only [K]; split_ifs with hj
    · refine (isConnected_Icc ?_).image X hX.continuousOn
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (j.1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j.1
      nlinarith
    · refine (isConnected_Icc ?_).image X hX.continuousOn
      have h1b : 0 ≤ 1 - b := by linarith
      have : ((j.1 - n : ℕ) : ℝ) ≤ ((j.1 - n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have hle : ((j.1 - n : ℕ) : ℝ) * (1 - b) / (n : ℝ) ≤
          ((j.1 - n + 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith
  · intro j z₁ hz₁ z₂ hz₂
    dsimp only [K] at hz₁ hz₂; split_ifs at hz₁ hz₂ with hj
    · rcases hz₁ with ⟨t₁, ⟨ht1a, ht1b⟩, rfl⟩
      rcases hz₂ with ⟨t₂, ⟨ht2a, ht2b⟩, rfl⟩
      have hsubL : ∀ t ∈ segL ⟨j.1, hj⟩, t ∈ Set.Icc (min 0 b) (max a 1) := by
        intro t ⟨h1, h2⟩
        have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j.1 + 1 ≤ n by omega)
        have hta : t ≤ a := h2.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)
        exact ⟨(min_le_left 0 b).trans ((by positivity : (0 : ℝ) ≤ _).trans h1),
          hta.trans (le_max_left a 1)⟩
      refine hδ t₁ (hsubL t₁ ⟨ht1a, ht1b⟩) t₂ (hsubL t₂ ⟨ht2a, ht2b⟩) ?_
      rw [Real.dist_eq, abs_lt]
      have hdiff : ((j.1 + 1 : ℕ) : ℝ) * a / (n : ℝ) - (j.1 : ℝ) * a / (n : ℝ) = a / (n : ℝ) := by
        push_cast; ring
      exact ⟨by linarith, by linarith⟩
    · rcases hz₁ with ⟨t₁, ⟨ht1a, ht1b⟩, rfl⟩
      rcases hz₂ with ⟨t₂, ⟨ht2a, ht2b⟩, rfl⟩
      have h1b : 0 ≤ 1 - b := by linarith
      have hsubR : ∀ t ∈ segR ⟨j.1 - n, by omega⟩, t ∈ Set.Icc (min 0 b) (max a 1) := by
        intro t ⟨h1, h2⟩
        dsimp only [segR] at h1 h2
        have hle : ((j.1 - n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j.1 - n + 1 ≤ n by omega)
        have hpos_term : 0 ≤ ((j.1 - n : ℕ) : ℝ) * (1 - b) / (n : ℝ) := by positivity
        have htb : b ≤ t := by linarith
        have ht1 : t ≤ 1 := by
          have : ((j.1 - n + 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ) ≤ 1 - b := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith
        exact ⟨(min_le_right 0 b).trans htb, ht1.trans (le_max_right a 1)⟩
      refine hδ t₁ (hsubR t₁ ⟨ht1a, ht1b⟩) t₂ (hsubR t₂ ⟨ht2a, ht2b⟩) ?_
      rw [Real.dist_eq, abs_lt]
      have hdiff : (b + ((j.1 - n + 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ)) -
          (b + ((j.1 - n : ℕ) : ℝ) * (1 - b) / (n : ℝ)) = (1 - b) / (n : ℝ) := by
        push_cast; ring
      exact ⟨by linarith, by linarith⟩
  · intro z hz
    simp only [Set.mem_iUnion]
    rcases hz with ⟨t, ⟨ht0, hta⟩, rfl⟩ | ⟨t, ⟨htb, ht1⟩, rfl⟩
    · by_cases ha0 : a = 0
      · have ht : t = 0 := by linarith
        subst ht; subst ha0
        refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp only [K]; rw [dite_eq_left (by omega : 0 < n)]
        exact ⟨0, by simp [segL], rfl⟩
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        let k : ℕ := min (n - 1) ⌊(n : ℝ) * t / a⌋₊
        have hk_lt : k < n := by omega
        refine ⟨⟨k, by omega⟩, ?_⟩
        dsimp only [K]; rw [dite_eq_left hk_lt]
        refine ⟨t, ⟨?_, ?_⟩, rfl⟩
        · dsimp only [segL]
          rw [div_le_iff₀ (by positivity)]
          have hk_le : (k : ℝ) ≤ (n : ℝ) * t / a :=
            (by exact_mod_cast min_le_right (n - 1) _ : (k : ℝ) ≤ (⌊(n : ℝ) * t / a⌋₊ : ℝ)).trans
              (Nat.floor_le (by positivity))
          have := (le_div_iff₀ ha_pos).mp hk_le
          linarith
        · dsimp only [segL]
          rw [le_div_iff₀ (by positivity)]
          by_cases hmin : ⌊(n : ℝ) * t / a⌋₊ < n - 1
          · have hk_eq : k = ⌊(n : ℝ) * t / a⌋₊ := Nat.min_eq_right (by omega)
            rw [hk_eq]
            have hlt : (n : ℝ) * t / a < ((⌊(n : ℝ) * t / a⌋₊ + 1 : ℕ) : ℝ) := by
              simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((n : ℝ) * t / a)
            have := (div_lt_iff₀ ha_pos).mp hlt
            linarith
          · have hk_eq : k = n - 1 := Nat.min_eq_left (by omega)
            have hk1 : ((k + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : k + 1 = n)
            rw [hk1]; nlinarith
    · by_cases hb1 : b = 1
      · have ht : t = 1 := by linarith
        subst ht; subst hb1
        refine ⟨⟨n, by omega⟩, ?_⟩
        dsimp only [K]; rw [dite_eq_right (by omega : ¬ n < n)]
        exact ⟨1, by simp [segR], rfl⟩
      · have h1b_pos : 0 < 1 - b := by
          have : b < 1 := lt_of_le_of_ne hb hb1; linarith
        let k : ℕ := min (n - 1) ⌊(n : ℝ) * (t - b) / (1 - b)⌋₊
        have hk_lt : k < n := by omega
        refine ⟨⟨n + k, by omega⟩, ?_⟩
        dsimp only [K]; rw [dite_eq_right (by omega : ¬ n + k < n)]
        have hsub_k : n + k - n = k := by omega
        refine ⟨t, ⟨?_, ?_⟩, rfl⟩
        · dsimp only [segR]; rw [hsub_k]
          have hk_le : (k : ℝ) ≤ (n : ℝ) * (t - b) / (1 - b) :=
            (by exact_mod_cast min_le_right (n - 1) _ :
              (k : ℝ) ≤ (⌊(n : ℝ) * (t - b) / (1 - b)⌋₊ : ℝ)).trans
              (Nat.floor_le (by positivity))
          have h1 := (le_div_iff₀ h1b_pos).mp hk_le
          have h2 : (k : ℝ) * (1 - b) / (n : ℝ) ≤ t - b := by
            rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        · dsimp only [segR]; rw [hsub_k]
          by_cases hmin : ⌊(n : ℝ) * (t - b) / (1 - b)⌋₊ < n - 1
          · have hk_eq : k = ⌊(n : ℝ) * (t - b) / (1 - b)⌋₊ := Nat.min_eq_right (by omega)
            rw [hk_eq]
            have hlt : (n : ℝ) * (t - b) / (1 - b) <
                ((⌊(n : ℝ) * (t - b) / (1 - b)⌋₊ + 1 : ℕ) : ℝ) := by
              simpa [Nat.cast_add, Nat.cast_one] using
                Nat.lt_floor_add_one ((n : ℝ) * (t - b) / (1 - b))
            have h1 := (div_lt_iff₀ h1b_pos).mp hlt
            have h2 : t - b ≤ ((⌊(n : ℝ) * (t - b) / (1 - b)⌋₊ + 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            linarith
          · have hk_eq : k = n - 1 := Nat.min_eq_left (by omega)
            have hk1 : ((k + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : k + 1 = n)
            rw [hk1]
            have h2 : (n : ℝ) * (1 - b) / (n : ℝ) = 1 - b :=
              mul_div_cancel_left₀ _ (by positivity)
            linarith

/-! ### Part D: Main topological splice lemma (`C ⊆ K (U ∪ V)`) -/

def KSet (S : Set ℂ) : Set ℂ :=
  S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}

lemma subset_K_of_disjoint_closed {X : ℝ → ℂ} (hX : Continuous X) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {C : Set ℂ} (hC_sub : C ⊆ KSet (X '' Set.Icc 0 1))
    (hdisj : Disjoint (X '' Set.Icc a b) (closure C)) :
    C ⊆ KSet (X '' Set.Icc 0 a ∪ X '' Set.Icc b 1) := by
  set U := X '' Set.Icc 0 a
  set V := X '' Set.Icc b 1
  set M := X '' Set.Icc a b
  set T := X '' Set.Icc 0 1
  have hT_eq : T = U ∪ V ∪ M := by
    ext z
    simp only [T, U, V, M, Set.mem_union, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      by_cases h1 : t ≤ a
      · exact Or.inl (Or.inl ⟨t, ⟨ht0, h1⟩, rfl⟩)
      · by_cases h2 : b ≤ t
        · exact Or.inl (Or.inr ⟨t, ⟨h2, ht1⟩, rfl⟩)
        · exact Or.inr ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ((⟨t, ⟨h1, h2⟩, rfl⟩ | ⟨t, ⟨h1, h2⟩, rfl⟩) | ⟨t, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨t, ⟨h1, h2.trans (hab.trans hb)⟩, rfl⟩
      · exact ⟨t, ⟨ha.trans (hab.trans h1), h2⟩, rfl⟩
      · exact ⟨t, ⟨ha.trans h1, h2.trans hb⟩, rfl⟩
  have hUV_closed : IsClosed (U ∪ V) :=
    (isCompact_Icc.image hX).isClosed.union (isCompact_Icc.image hX).isClosed
  have hM_closed : IsClosed M := (isCompact_Icc.image hX).isClosed
  have hT_closed : IsClosed T := (isCompact_Icc.image hX).isClosed
  have hPS : PropertyS (U ∪ V) := propertyS_of_two_intervals hX ha hb
  intro x hxC
  have hxKT : x ∈ KSet T := hC_sub hxC
  have hxnotM : x ∉ M := Set.disjoint_right.mp hdisj (subset_closure hxC)
  have hxUV : x ∈ U ∪ V := by
    have hxT : x ∈ T := hxKT.1
    rw [hT_eq] at hxT
    exact hxT.resolve_right hxnotM
  refine ⟨hxUV, ?_⟩
  rintro ⟨y, hyUV, hxf⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hM_closed.isOpen_compl x hxnotM
  obtain ⟨W, hW_conn, hW_sub, hxW⟩ := local_access_peano hUV_closed hPS hyUV hxf hr
  have hW_compl : W ⊆ Tᶜ := by
    intro w hw hzT
    rw [hT_eq] at hzT
    rcases hzT with hwUV | hwM
    · exact connectedComponentIn_subset (U ∪ V)ᶜ y (hW_sub hw).1 hwUV
    · exact hball (hW_sub hw).2 hwM
  obtain ⟨w₀, hw₀⟩ := hW_conn.nonempty
  have hw₀_notT : w₀ ∉ T := hW_compl hw₀
  have hW_in_comp : W ⊆ connectedComponentIn Tᶜ w₀ :=
    hW_conn.isPreconnected.subset_connectedComponentIn hw₀ hW_compl
  have hx_fr : x ∈ frontier (connectedComponentIn Tᶜ w₀) := by
    refine ⟨closure_mono hW_in_comp hxW, ?_⟩
    intro hx_int
    exact connectedComponentIn_subset Tᶜ w₀ (interior_subset hx_int) hxKT.1
  exact hxKT.2 ⟨w₀, hw₀_notT, hx_fr⟩

end

end Conjectures.BrownianBuriedPoints.LocalAccessMain
