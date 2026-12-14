import Conjectures.LonelyRunner.FivePrefixBoundForDistinctUndoubledStrips.Bounds
import Conjectures.LonelyRunner.FivePrefixBoundForDistinctUndoubledStrips.Checks

namespace Grid443

theorem every_at {f : ℕ → Bool} {n : ℕ} (h : every f n = true) (j : ℕ) (hj : j < n) :
    f j = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases he : j = m
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

-- For each depth one side is doubled, so the two children cover the box.
theorem split_width : ∀ n : Fin 13, ∀ j : Fin 4,
    width (n.val+1) j.val =
      if n.val % 4 + j.val = 3 then 2 * width n.val j.val else width n.val j.val := by
  decide +kernel

theorem tree_ok {b : I → F} (h0 : b 0 = 0) {n : ℕ} (hn : n ≤ 13)
    {a t c d : ℕ} (h : tree n a t c d = true)
    (ha : Within (b 1) a (width n 0)) (ht : Within (b 2) t (width n 1))
    (hc : Within (b 3) c (width n 2)) (hd : Within (b 4) d (width n 3)) :
    Result b := by
  induction n generalizing a t c d with
  | zero =>
    rw [tree] at h
    exact fits_ok h0 hn ha ht hc hd h
  | succ m ih =>
    rw [tree, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with doneBox | ⟨hl, hr⟩
    · exact fits_ok h0 hn ha ht hc hd doneBox
    have left := ih (by omega) hl
    have right := ih (by omega) hr
    have w (j : ℕ) (hj : j < 4) : width (m+1) j =
        if m % 4 + j = 3 then 2 * width m j else width m j :=
      split_width ⟨m,by omega⟩ ⟨j,hj⟩
    by_cases allLeft : Within (b 1) a (width m 0) ∧ Within (b 2) t (width m 1) ∧
        Within (b 3) c (width m 2) ∧ Within (b 4) d (width m 3)
    · exact left allLeft.1 allLeft.2.1 allLeft.2.2.1 allLeft.2.2.2
    have w0 := w 0 (by decide)
    have w1 := w 1 (by decide)
    have w2 := w 2 (by decide)
    have w3 := w 3 (by decide)
    unfold Within at ha ht hc hd allLeft right
    rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with h|h|h|h <;>
      norm_num [h] at w0 w1 w2 w3 <;> apply right <;> omega

theorem checked_stage (a t c : ℕ) (ha : a < 56) (ht : t < 56) (hc : c < 56) :
    stage (8*a) (8*t) (8*c) = true := by
  have h := every_at (every_at checked a ha) (t/7) (by omega)
  unfold sectionOK at h
  have e := every_at (every_at h (t % 7) (by omega)) c hc
  rwa [Nat.div_add_mod] at e

theorem result (b : I → F) (h0 : b 0 = 0) : Result b := by
  have lim (i : I) := (b i).val_lt
  have fit (i : I) : Within (b i) (8*((b i).val/8)) 8 := by unfold Within; omega
  have h := checked_stage ((b 1).val/8) ((b 2).val/8) ((b 3).val/8)
    (by have := lim 1; omega) (by have := lim 2; omega) (by have := lim 3; omega)
  unfold stage at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h|h
  · exact four_ok h0 (fit 1) (fit 2) (fit 3) h
  · have hh := every_at h ((b 4).val/16) (by have := lim 4; omega)
    exact tree_ok h0 (by decide) hh (fit 1) (fit 2) (fit 3)
      (show Within (b 4) (16*((b 4).val/16)) 16 from by unfold Within; omega)
end Grid443
