import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.CheckPrice

/-! Interpret the integer comparisons as inequalities between real numbers. -/

noncomputable section
open Finset Filter
namespace Compressed.Price
variable {j m n l u x y t b k r : ℕ} {g : Grid}


def value (x : ℕ) := (x:ℝ) / 100000000000000
def pt (x : ℕ) := (x:ℝ) / 320
def width (l u : ℕ) := pt u - pt l + 0.0000001
def chord (u : ℕ) := pt u - 3 + 0.0000001

lemma value_nn (x : ℕ) : 0 ≤ value x := by unfold value; positivity

lemma width_eq (h : l ≤ u) : (span l u : ℝ) = 320*10000000*width l u := by
  rw [span,den,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h]
  unfold width pt
  push_cast
  ring

lemma width_pos (h : l ≤ u) : 0 < width l u := by
  unfold width pt
  linarith [show (l:ℝ) ≤ u from Nat.cast_le.mpr h]

lemma value_sub (h : y ≤ x) : ((x-y:ℕ):ℝ) = 100000000000000*(value x-value y) := by
  rw [Nat.cast_sub h]
  unfold value
  ring

lemma pt_sub (h : 640 ≤ l) : ((l-320:ℕ):ℝ) = 320*(pt l-1) := by
  rw [Nat.cast_sub (by omega : 320 ≤ l)]
  unfold pt
  push_cast
  ring

lemma two_pt (h : 640 ≤ l) : (2:ℝ) ≤ pt l := by
  unfold pt
  linarith [show 640 ≤ (l:ℝ) by exact_mod_cast h]

lemma regular_ok (h : regular l u x y t = true) (hl : 640 ≤ l) (hu : l < u) :
    width l u * (value t / (pt l - 1)) ≤ value x - value y := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : (span l u:ℝ) * (t:ℝ) ≤
      10000000 * ((l-320:ℕ):ℝ) * ((x-y:ℕ):ℝ) := by
    unfold den at h
    exact_mod_cast h.2
  rw [width_eq hu.le,pt_sub hl,value_sub h.1] at hh
  have hp : 0 < pt l - 1 := by linarith [two_pt hl]
  rw [← mul_div_assoc,div_le_iff₀ hp,show value t = (t:ℝ)/100000000000000 from rfl]
  linarith only [hh]

def advance (l u b : ℕ) :=
  if l < 880 then 0.965251 - 1 / (pt u-1)
  else (1 + value b) / (2*pt l-4) - 1 / (pt u-1)

lemma early_ok (h : early l u x y b = true) (hl : 640 ≤ l) (hu : l < u) :
    width l u * max 0 (advance l u b) ≤ value x - value y := by
  simp only [early,Bool.and_eq_true,decide_eq_true_eq] at h
  have hdiff : 0 ≤ value x - value y :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (by norm_num))
  rw [mul_max_of_nonneg _ _ (width_pos hu.le).le, mul_zero]
  refine max_le hdiff ?_
  have hp : 0 < pt u-1 := by linarith [two_pt (hl.trans hu.le)]
  by_cases he : l < 880
  · rw [advance,ite_eq_left he]
    obtain ⟨hd,hc⟩ := h
    rw [ite_eq_left he,decide_eq_true_eq] at hc
    unfold den factor at hc
    have h' : (span l u:ℝ) * 96525100000000 * ((u-320:ℕ):ℝ) ≤
        320 * (10000000 * ((x-y:ℕ):ℝ)* ((u-320:ℕ):ℝ) + (span l u:ℝ)*100000000000000) := by
      exact_mod_cast hc
    rw [width_eq hu.le,pt_sub (hl.trans hu.le),value_sub hd] at h'
    field_simp
    linarith only [h']
  · rw [advance,ite_eq_right he]
    obtain ⟨hd,hc⟩ := h
    rw [ite_eq_right he,decide_eq_true_eq] at hc
    unfold den factor at hc
    have h' : (span l u:ℝ) * (100000000000000+(b:ℝ)) * ((u-320:ℕ):ℝ) ≤
        (10000000 * ((x-y:ℕ):ℝ)* ((u-320:ℕ):ℝ) + (span l u:ℝ)*100000000000000) *
          ((2*l-1280:ℕ):ℝ) := by exact_mod_cast hc
    have hl' : 0 < 2*pt l-4 := by
      unfold pt
      linarith [show 880 ≤ (l:ℝ) by exact_mod_cast le_of_not_gt he]
    have hh : ((2*l-1280:ℕ):ℝ) = 320 * (2*pt l-4) := by
      rw [Nat.cast_sub (by omega : 1280 ≤ 2*l)]
      unfold pt
      push_cast
      ring
    rw [width_eq hu.le,pt_sub (hl.trans hu.le),value_sub hd,hh] at h'
    rw [show value b = (b:ℝ)/100000000000000 from rfl]
    field_simp
    linarith only [h']

def upperFee (l u t : ℕ) :=
  if l < 960 then 0 else
  (if u ≤ 1040 then min (chord u) (value t) else value t) / (pt l-1)

lemma upper_ok (h : upperTest l u x y t = true) (hl : 640 ≤ l) (hu : l < u) :
    width l u * upperFee l u t ≤ value x - value y := by
  unfold upperTest at h
  unfold upperFee
  split
  · rename_i he
    rw [ite_eq_left he,decide_eq_true_eq] at h
    rw [mul_zero]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
  · rename_i he
    rw [ite_eq_right he] at h
    have h' := regular_ok h hl hu
    split
    · rename_i hh
      rw [ite_eq_left hh] at h'
      have hc : value (cap u) = chord u := by
        rw [value,cap,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 960 ≤ u)]
        unfold chord pt
        push_cast
        ring
      have hm : value (min (cap u) t) = min (chord u) (value t) := by
        rw [← hc,value,value,value,Nat.cast_min,min_div_div_right (by norm_num)]
      rwa [hm] at h'
    · rename_i hh
      rwa [ite_eq_right hh] at h'

end Compressed.Price
