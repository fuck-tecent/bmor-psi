import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomProfileGrid

/-! Logarithmic coordinates and the height estimate on a finite grid.
All heights used here are bounded by a fixed multiple of the original scale. -/

namespace Dwork.Tau.Mean.Geom.Profile

/-- For fixed logarithmic width m, the two arguments of F are log level and log height. -/
structure Laws (F : ℝ → ℝ → ℝ) (m r t D : ℝ) : Prop where
  thin : F r t ≤ max (max r m) (t-m) + D
  weil : F r t ≤ max r (m+t/2) + D
  height : ∀ b : ℝ, 0 ≤ b → b ≤ t →
    F r t ≤ max r (m+b) + D ∨ F r t ≤ (F r (t-b) + F r (t+b))/2 + D
  level : F r t ≤ max r m + D ∨
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ t-r+D ∧ F r t ≤ F s (min t (r+s)) + D

variable {F : ℝ → ℝ → ℝ} {m r t D W : ℝ}

lemma Laws.mono {D' : ℝ} (h : Laws F m r t D) (hd : D ≤ D') : Laws F m r t D' where
  thin := h.thin.trans (by gcongr)
  weil := h.weil.trans (by gcongr)
  height b hb hb' := (h.height b hb hb').imp
    (fun h₁ => h₁.trans (by gcongr)) (fun h₂ => h₂.trans (by gcongr))
  level := by
    rcases h.level with h₁ | ⟨s, hs, hs', hs''⟩
    · exact .inl (h₁.trans (by gcongr))
    · exact .inr ⟨s, hs, hs'.trans (by gcongr), hs''.trans (by gcongr)⟩

private lemma height_raw {n : ℕ} {t₀ : ℝ}
    (hn : 1 ≤ n) (hm : m ≤ r) (h₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (hw : t ≤ W)
    (hd : 0 < D) (hl : ∀ y, 0 ≤ y → y ≤ n*W → Laws F m r y D) :
    F r t ≤ max r (F r t₀) + (t-t₀)/2 + 2*(W/n) + (1+2*((n:ℝ)^2)^2)*D := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hw₀ := (h₀.trans ht).trans hw
  let b := (t-t₀) / n
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht) hn₀.le
  have hbn : (n : ℝ)*b = t-t₀ := mul_div_cancel₀ _ hn₀.ne'
  have hbw : b ≤ W/n :=
    div_le_div_of_nonneg_right ((sub_le_self _ h₀).trans hw) hn₀.le
  let y (j : ℕ) := F r (t₀+j*b) - j*b/2
  let A := max r (F r t₀) + b + D
  let a := W/((n : ℝ)^2)
  have ha : 0 ≤ a := by unfold a; positivity
  have hlim : ((n^2:ℕ):ℝ) * a = W := by
    rw [Nat.cast_pow, mul_div_cancel₀ _ (by positivity : (n:ℝ)^2 ≠ 0)]
  have hr : r ≤ max r (F r t₀) := le_max_left _ _
  have laws (j : ℕ) (hj : j ≤ n^2) : Laws F m r (t₀+j*b) D := by
    apply hl _ (by positivity)
    have hj' : (j:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hj
    have hmul : (j:ℝ)*b ≤ (n:ℝ)*(t-t₀) :=
      (mul_le_mul_of_nonneg_right hj' hb).trans_eq (by rw [sq, mul_assoc, hbn])
    nlinarith only [hmul, mul_le_mul_of_nonneg_left hw hn₀.le,
      mul_le_mul_of_nonneg_right hn' h₀]
  have hy₀ : y 0 ≤ A := by
    simp only [y, A, Nat.cast_zero, zero_mul, zero_div, add_zero, sub_zero]
    linarith [le_max_right r (F r t₀)]
  have hyL : y (n^2) ≤ A + ((n^2:ℕ):ℝ)*a := by
    rw [hlim]
    unfold y A
    have hu := (laws (n^2) le_rfl).weil
    have hp : 0 ≤ ((n^2:ℕ):ℝ)*b := by positivity
    rcases max_choice r (m + (t₀ + ((n^2:ℕ):ℝ)*b)/2) with he | he <;>
      rw [he] at hu <;> linarith
  have hy (j : ℕ) (hj : 0 < j) (hjn : j < n^2) :
      y j ≤ A ∨ y j ≤ (y (j-1)+y (j+1))/2 + D := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hbj : b ≤ (j:ℝ)*b := by simpa using mul_le_mul_of_nonneg_right hj' hb
    rcases (laws j hjn.le).height b hb (by linarith) with h | h
    · left
      unfold y A
      rcases max_choice r (m+b) with he | he <;> rw [he] at h <;> linarith
    · right
      unfold y
      rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one,
        show t₀ + ((j:ℝ)-1)*b = t₀ + (j:ℝ)*b-b by ring,
        show t₀ + ((j:ℝ)+1)*b = t₀ + (j:ℝ)*b+b by ring]
      linarith only [h]
  have hz := grid_bound y ha hd hy₀ hyL hy n (by simpa [sq] using Nat.mul_le_mul_left n hn)
  have he : (n : ℝ)*a = W/n := by unfold a; field_simp
  unfold y A at hz
  rw [Nat.cast_pow, hbn, he, add_sub_cancel] at hz
  linarith only [hz, hbw]

lemma height_le {n : ℕ} {t₀ η : ℝ}
    (hn : 1 ≤ n) (hη : 3 ≤ (n:ℝ)*η) (hm : m ≤ r) (h₀ : 0 ≤ t₀)
    (ht : t₀ ≤ t) (hw : t ≤ W) (hd : 0 < D)
    (hD : (1+2*((n:ℝ)^2)^2)*D ≤ η*W/3)
    (hl : ∀ y, 0 ≤ y → y ≤ n*W → Laws F m r y D) :
    F r t ≤ max r (F r t₀) + (t-t₀)/2 + η*W := by
  have hall := height_raw hn hm h₀ ht hw hd hl
  have h : W/n ≤ η*W/3 := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < n from hn) : (0:ℝ) < n)]
    linarith only [mul_le_mul_of_nonneg_right hη ((h₀.trans ht).trans hw)]
  linarith only [hall, hD, h]

end Dwork.Tau.Mean.Geom.Profile
