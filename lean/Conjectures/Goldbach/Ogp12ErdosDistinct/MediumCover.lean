import Conjectures.Goldbach.Ogp12ErdosDistinct.RankThree

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def Enclosed (S : Finset (ℤ × ℤ)) (B : ℝ) : Prop :=
  ∀ w ∈ S, |(w.1 : ℝ)| ≤ B ∧ |(w.2 : ℝ)| ≤ B

def RationalPoint (d : ℕ) (t : ℝ × ℝ) := whole (d * t.1) ∧ whole (d * t.2)

def displacement (t s : ℝ × ℝ) := max |t.1 - s.1| |t.2 - s.2|

def cramer (x y : ℤ × ℤ) (n : ℤ × ℤ → ℤ) : ℝ × ℝ :=
  (((n x : ℝ) * y.2 - n y * (x.2 : ℝ)) / wedge x y, ((x.1 : ℝ) * n y - y.1 * (n x : ℝ)) / wedge x y)

variable {S : Finset (ℤ × ℤ)} {x y : ℤ × ℤ} {B D : ℝ} {t : ℝ × ℝ}

lemma wedge_upper (h : Frame S x y) (hb : Enclosed S B) : (wedge x y : ℝ) ≤ 2 * B ^ 2 := by
  have hx := hb x h.left
  have hy := hb y h.right
  have hB := (abs_nonneg _).trans hx.1
  unfold wedge; push_cast
  refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul, abs_mul, two_mul, sq]
  exact add_le_add (mul_le_mul hx.1 hy.2 (abs_nonneg _) hB) (mul_le_mul hx.2 hy.1 (abs_nonneg _) hB)

lemma cramer_eq (h : Frame S x y) (n : ℤ × ℤ → ℤ) (z : ℤ × ℤ) :
    (wedge x y : ℝ) * ((n z : ℝ) - phaseDot z (cramer x y n)) = volumeForm x y n z := by
  have hp : (wedge x y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h.pos.ne'
  rw [volume_expansion h]; unfold phaseDot cramer; dsimp
  field_simp; unfold wedge; push_cast; ring

lemma cramer_whole (h : Frame S x y) (n : ℤ × ℤ → ℤ) (z : ℤ × ℤ) :
    whole ((↑(wedge x y / content x y n) : ℝ) * phaseDot z (cramer x y n)) := by
  obtain ⟨m, hm⟩ := volume_dvd x y n z
  let d := wedge x y / content x y n
  refine ⟨d * n z - m, ?_⟩
  have he : (d : ℝ) * content x y n = wedge x y := by exact_mod_cast Int.ediv_mul_cancel (content_left x y n)
  have hv := cramer_eq h n z
  rw [hm, Int.cast_mul, ← he] at hv
  have hpos : (content x y n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (h.content_pos n).ne'
  push_cast; apply mul_left_cancel₀ hpos
  change (content x y n : ℝ) * ((d : ℝ) * _) = _
  linarith only [hv]

lemma cramer_rational (h : Frame S x y) (n : ℤ × ℤ → ℤ) :
    RationalPoint (wedge x y / content x y n).toNat (cramer x y n) := by
  have hd := (h.quotient n).1
  have he : (↑(wedge x y / content x y n).toNat : ℝ) = (↑(wedge x y / content x y n) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hd.le
  unfold RationalPoint; rw [he]
  constructor
  · simpa [phaseDot] using cramer_whole h n (1,0)
  · simpa [phaseDot] using cramer_whole h n (0,1)

lemma Frame.invert (h : Frame S x y) (hb : Enclosed S B) {s : ℝ × ℝ}
    (hx : |phaseDot x t - phaseDot x s| ≤ D) (hy : |phaseDot y t - phaseDot y s| ≤ D) :
    displacement t s * wedge x y ≤ 2 * B * D := by
  let a := phaseDot x t - phaseDot x s
  let b := phaseDot y t - phaseDot y s
  have hB := (abs_nonneg _).trans (hb x h.left).1
  have hp : (0 : ℝ) < wedge x y := by exact_mod_cast h.pos
  have h₁ : (t.1 - s.1) * wedge x y = y.2 * a - x.2 * b := by
    unfold a b phaseDot wedge; push_cast; ring
  have h₂ : (t.2 - s.2) * wedge x y = x.1 * b - y.1 * a := by
    unfold a b phaseDot wedge; push_cast; ring
  have hterm {u v r l : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) (hr : |r| ≤ D) (hl : |l| ≤ D) :
      |u * r - v * l| ≤ 2 * B * D := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, two_mul, add_mul]
    exact add_le_add (mul_le_mul hu hr (abs_nonneg _) hB) (mul_le_mul hv hl (abs_nonneg _) hB)
  rw [displacement, max_mul_of_nonneg _ _ hp.le, max_le_iff]
  constructor
  · rw [← abs_of_pos hp, ← abs_mul, h₁]; exact hterm (hb y h.right).2 (hb x h.left).2 hx hy
  · rw [← abs_of_pos hp, ← abs_mul, h₂]; exact hterm (hb x h.left).1 (hb y h.right).1 hy hx

theorem medium_covering (hp : PrimitiveSet S) (hb : Enclosed S B) (hc : 2 < S.card)
    (hbig : 162 * B ^ 2 * D < S.card) (he : ∀ w ∈ S, NearInteger D (phaseDot w t)) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ s : ℝ × ℝ, RationalPoint d s ∧
      (S.card : ℝ) * d ≤ 18 * B ^ 2 ∧ (S.card : ℝ) * d * displacement t s ≤ 18 * B * D ∧
      ∀ w ∈ S, whole (phaseDot w s) := by
  choose! n hn using he
  obtain ⟨x, y, h⟩ := frame_exists hp hc
  have hd := (abs_nonneg _).trans (hn x h.left)
  have hxy := wedge_upper h hb
  have hsmall : 81 * (wedge x y : ℝ) * D < S.card := by
    linarith only [hbig, mul_le_mul_of_nonneg_right hxy hd]
  obtain ⟨hvol, hcount⟩ := rank_two h hn hsmall
  have hdp := (h.quotient n).1
  have hcast : (↑(wedge x y / content x y n).toNat : ℝ) = (↑(wedge x y / content x y n) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hdp.le
  have ht (w : ℤ × ℤ) (hw : w ∈ S) : phaseDot w (cramer x y n) = n w := by
    have heq := cramer_eq h n w
    rw [hvol w hw, Int.cast_zero] at heq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (Int.cast_ne_zero.mpr h.pos.ne'))).symm
  have hdiff (w : ℤ × ℤ) (hw : w ∈ S) : |phaseDot w t - phaseDot w (cramer x y n)| ≤ D := by
    rw [ht w hw]; exact hn w hw
  have hu := h.invert hb (hdiff x h.left) (hdiff y h.right)
  refine ⟨_, by omega, _, cramer_rational h n,
    ?_, ?_, fun w hw => ⟨n w, ht w hw⟩⟩
  · rw [hcast]; linarith only [hcount, hxy]
  · rw [hcast]
    have hpos : 0 ≤ displacement t (cramer x y n) := le_max_of_le_left (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right hcount hpos, hu]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
