import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.RowBounds

/-! Upper sums for the five types of nodes. -/

noncomputable section
open Finset Filter
namespace Compressed.Price
variable {j m n l u x y t b k r : ℕ} {g : Grid}


inductive Mode where
  | laterLower
  | laterUpper
  | second
  | first
  | initial

def level (g : Grid) (j : ℕ) := pt (g j).cut

def charge (g : Grid) (f : Mode) (j : ℕ) : ℝ :=
  value (match f with
    | .laterLower => (g j).a
    | .laterUpper => (g j).b
    | .second => (g j).c
    | .first => (g j).d
    | .initial => (g j).e)

def slope (g : Grid) (f : Mode) (j : ℕ) : ℝ :=
  let l := (g j).cut
  let u := (g (j+1)).cut
  let v := g (g j).back
  match f with
    | .laterLower =>
      if l < 960 then max 0 (advance l u (g 0).b) else value v.b / (pt l - 1)
    | .laterUpper => upperFee l u v.a
    | .second => value v.b / (pt l - 1)
    | .first => upperFee l u v.c
    | .initial => value v.d / (pt l - 1)

lemma charge_nn (g : Grid) (f : Mode) (j : ℕ) : 0 ≤ charge g f j := value_nn _

structure Bin (g : Grid) (j : ℕ) : Prop where
  lo : 640 ≤ (g j).cut
  inc : (g j).cut < (g (j+1)).cut
  side : (g j).cut < 880 → (g (j+1)).cut ≤ 880
  mid : (g j).cut < 960 → (g (j+1)).cut ≤ 960
  back : (g j).back ≤ j
  at_zero : (g j).cut < 960 → (g j).back = 0
  shift : 960 ≤ (g j).cut → (g (g j).back).cut + 320 ≤ (g j).cut

lemma ok_row (h : check g j = true) :
    Bin g j ∧ ∀ f : Mode, width (g j).cut (g (j+1)).cut * slope g f j ≤
      charge g f j - charge g f (j+1) := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hh,ha⟩,hb⟩,hc⟩,hd⟩,he⟩,hj⟩ := h
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨hl,hu⟩,h1⟩,h2⟩,h3⟩ := hh
  refine ⟨⟨hl,hu,h1,h2,of_decide_eq_true hj,?_,?_⟩,?_⟩
  · intro hx
    rw [ite_eq_left hx,decide_eq_true_eq] at h3
    exact h3
  · intro hx
    rw [ite_eq_right (not_lt.mpr hx),decide_eq_true_eq] at h3
    exact h3
  · intro f
    cases f with
    | laterLower =>
      simp only [slope,charge]
      unfold lowerTest at ha
      split
      · rename_i hh
        rw [ite_eq_left hh] at ha
        exact early_ok ha hl hu
      · rename_i hh
        rw [ite_eq_right hh] at ha
        exact regular_ok ha hl hu
    | laterUpper => exact upper_ok hb hl hu
    | second => exact regular_ok hc hl hu
    | first => exact upper_ok hd hl hu
    | initial => exact regular_ok he hl hu

lemma Bin.pos (h : Bin g j) : 2 ≤ level g j := two_pt h.lo

lemma Bin.strict (h : Bin g j) : level g j < level g (j+1) :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h.inc) (by norm_num)

lemma Bin.back_level (h : Bin g j) (hh : 960 ≤ (g j).cut) :
    level g (g j).back ≤ level g j - 1 := by
  have ht : ((g (g j).back).cut:ℝ)+320 ≤ (g j).cut := by exact_mod_cast h.shift hh
  unfold level pt
  linarith

lemma upper_nn {t : ℕ} (h : Bin g j) : 0 ≤ upperFee (g j).cut (g (j+1)).cut t := by
  unfold upperFee
  split
  · exact le_rfl
  · rename_i he
    have hu := h.inc
    have ht : (960:ℝ) ≤ (g (j+1)).cut := by exact_mod_cast (show 960 ≤ (g (j+1)).cut by omega)
    have hl : 1 ≤ pt (g j).cut := le_trans (by norm_num) h.pos
    apply div_nonneg _ (sub_nonneg.mpr hl)
    split
    · exact le_min (by unfold chord pt; linarith) (value_nn t)
    · exact value_nn _

lemma Bin.slope_nn (h : Bin g j) (f : Mode) : 0 ≤ slope g f j := by
  have hl : 1 ≤ pt (g j).cut := le_trans (by norm_num) h.pos
  cases f with
  | laterLower =>
    simp only [slope]
    split
    · exact le_max_left _ _
    · exact div_nonneg (value_nn _) (sub_nonneg.mpr hl)
  | laterUpper | first => exact upper_nn h
  | second | initial => exact div_nonneg (value_nn _) (sub_nonneg.mpr hl)

lemma Sound.bin (h : Sound g m) (hj : j < m) : Bin g j :=
  (ok_row (h.all j (Nat.zero_le _) hj)).1

lemma Sound.b_bounds (h : Sound g m) :
    0.045 ≤ charge g .laterUpper 0 ∧ charge g .laterUpper 0 ≤ 0.049 := by
  have h₁ : (4500000000000:ℝ) ≤ (g 0).b := by exact_mod_cast h.b₀
  have h₂ : ((g 0).b:ℝ) ≤ 4900000000000 := by exact_mod_cast h.b₁
  simp only [charge,value]
  constructor <;> linarith

lemma Sound.e_bound (h : Sound g m) :
    4/0.62459 * charge g .initial 311 ≤ 0.0879 := by
  have h₁ : ((g 311).e:ℝ) ≤ 1372200000000 := by exact_mod_cast h.price
  simp only [charge,value]
  linarith

end Compressed.Price
