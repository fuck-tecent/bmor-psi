import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.GridSteps
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Weights

section

/-! A common estimate for the total length of ordered disjoint cells. -/

noncomputable section
open Finset Filter
namespace Compressed.Price
variable {j m n l u x y t b k r : ℕ} {g : Grid}
open WuChen.Mesh
open scoped Classical
variable {i : ℕ} {a b l₀ u₀ R z ε : ℝ} {S : Finset ℕ}

lemma lengths (f g : ℕ → ℝ) (hab : a ≤ b)
    (h : ∀ i ∈ S, a ≤ f i ∧ f i ≤ g i ∧ g i ≤ b)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → g i ≤ f j) :
    ∑ i ∈ S, (g i - f i) ≤ b-a := by
  induction S using Finset.induction_on_max generalizing b with
  | empty => rw [sum_empty]; exact sub_nonneg.mpr hab
  | insert i S hi ih =>
    have hn : i ∉ S := fun he => (hi i he).false
    have hv := h i (mem_insert_self _ _)
    have hh (j) (hj : j ∈ S) : j ∈ insert i S := mem_insert_of_mem hj
    have hl := ih hv.1 (fun j hj =>
      ⟨(h _ (hh j hj)).1,(h _ (hh j hj)).2.1,
        hsep _ (hh j hj) i (mem_insert_self _ _) (hi j hj)⟩)
      (fun j hj k hk => hsep j (hh j hj) k (hh k hk))
    rw [sum_insert hn]
    linarith only [hl,hv.2.2]

def Precise (n : ℕ) := step n ≤ 0.0000000000000001

lemma precise : ∀ᶠ n : ℕ in atTop, Precise n :=
  step_zero.eventually_le_const (by norm_num : (0:ℝ) < 0.0000000000000001)

lemma Precise.fine (hn : Precise n) : Fine n :=
  le_trans hn (by norm_num)

structure Cell (n i : ℕ) (R : ℝ) : Prop where
  thin : Precise n
  low : bottom ≤ bot n i
  rp : 0 < R
  cap : R ≤ 1

namespace Cell
lemma bp (h : Cell n i R) : 0 < bot n i := bottom_pos.trans_le h.low
lemma tp (h : Cell n i R) : 0 < top n i := h.bp.trans (bot_lt n i)
lemma wt_nn (h : Cell n i R) : 0 ≤ wt n i :=
  sub_nonneg.mpr (Real.log_le_log h.bp (bot_lt n i).le)

lemma rat (h : Cell n i R) : top n i / bot n i ≤ 1.0000001 := by
  rw [div_le_iff₀ h.bp]
  have h₁ := h.thin
  have h₂ := h.low
  unfold bottom bot at h₂
  unfold Precise at h₁
  unfold bot
  linarith

lemma diff (h : Cell n i R) : R / bot n i - R / top n i ≤ 0.0000001 := by
  have hb := h.bp
  have ht := h.tp
  have hl := h.low
  unfold bottom at hl
  have hz := mul_le_mul hl (hl.trans (bot_lt n i).le) (by norm_num) hb.le
  have hthin := h.thin
  unfold Precise at hthin
  have hp : R * (top n i - bot n i) ≤ 0.0000000000000001 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr (bot_lt n i).le) h.cap).trans
      (by unfold bot; linarith)
  field_simp
  linarith only [hz,hp]

lemma weight (h : Cell n i R) :
    wt n i * (R / top n i) ≤ R / bot n i - R / top n i := by
  have hl := Real.log_le_sub_one_of_pos (div_pos h.tp h.bp)
  rw [Real.log_div h.tp.ne' h.bp.ne'] at hl
  have ht := h.tp
  have hb := h.bp
  refine (mul_le_mul_of_nonneg_right hl (div_nonneg h.rp.le ht.le)).trans_eq ?_
  field_simp

end Cell

structure Located (g : Grid) (j n i : ℕ) (R : ℝ) : Prop extends Cell n i R where
  row : Bin g j
  left : level g j ≤ R / top n i
  right : R / top n i < level g (j+1)

lemma span_sum (h : Bin g j) (hs : ∀ i ∈ S, Located g j n i R) :
    ∑ i ∈ S, wt n i * (R/top n i) ≤ width (g j).cut (g (j+1)).cut := by
  let f := fun i => -(R/bot n i)
  let p := fun i => -(R/top n i)
  have hle : ∑ i ∈ S, wt n i * (R/top n i) ≤ ∑ i ∈ S, (p i-f i) := by
    refine sum_le_sum fun i hi => (hs i hi).weight.trans_eq ?_
    unfold f p
    ring
  have hh : -(level g (j+1)+0.0000001) ≤ -(level g j) := by linarith [h.strict]
  refine hle.trans ((lengths f p hh ?_ ?_).trans_eq ?_)
  · intro i hi
    have hx := hs i hi
    exact ⟨neg_le_neg (by linarith only [hx.right,hx.diff]),
      neg_le_neg (div_le_div_of_nonneg_left hx.rp.le hx.bp (bot_lt n i).le),neg_le_neg hx.left⟩
  · intro i hi k hk hik
    have hx := hs i hi
    exact neg_le_neg (div_le_div_of_nonneg_left hx.rp.le hx.tp (top_gap hik))
  · unfold level width
    ring

end Compressed.Price

end
end

section

/-! Aggregating the discrete surplus over a cut at any edge. -/

noncomputable section
open Finset Filter
namespace Compressed.Price
variable {j m n l u x y t b k r : ℕ} {g : Grid}
open WuChen.Mesh
open scoped Classical
variable {i : ℕ} {a b l₀ u₀ R z ε : ℝ} {S : Finset ℕ}

def idx (g : Grid) (m : ℕ) (v : ℝ) := Nat.findGreatest (fun j => level g j ≤ v) m
def which (g : Grid) (m n : ℕ) (R : ℝ) (i : ℕ) := idx g m (R/top n i)
def excessCost (g : Grid) (m : ℕ) (f : Mode) (n : ℕ) (R : ℝ) (i : ℕ) :=
  4/top n i * slope g f (which g m n R i)

lemma Cell.locate (h : Cell n i R) (hg : Sound g m) (hj : j ≤ m) (hv : level g j ≤ R/top n i) :
    which g m n R i ∈ Ico j m ∧ Located g (which g m n R i) n i R := by
  let f := fun k => level g k ≤ R / top n i
  let k := Nat.findGreatest f m
  have h1 : j ≤ k := Nat.le_findGreatest (P:=f) hj hv
  have h2 : level g k ≤ R/top n i := Nat.findGreatest_spec (P:=f) hj hv
  have hs : 20000 < level g m := by
    unfold level pt
    linarith [show (6400000:ℝ) < (g m).cut by exact_mod_cast hg.stop]
  have ht : R/top n i ≤ 20000 := by
    rw [div_le_iff₀ h.tp]
    have hh := h.low.trans (bot_lt n i).le
    unfold bottom at hh
    linarith [h.cap]
  have h3 : k < m := lt_of_le_of_ne (Nat.findGreatest_le (P:=f) m) (by
    intro he
    exact hs.not_ge ((congrArg (level g) he).symm.le.trans (h2.trans ht)))
  have h4 : R/top n i < level g (k+1) :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P:=f) (Nat.lt_succ_self k) h3)
  exact ⟨mem_Ico.mpr ⟨h1,h3⟩,h,hg.bin h3,h2,h4⟩

lemma weighted_charge (hg : Sound g m) (f : Mode) (hj : j ≤ m) (hr : 0 < R)
    (hc : ∀ i ∈ S, Cell n i R) (hv : ∀ i ∈ S, level g j ≤ R/top n i) :
    ∑ i ∈ S, wt n i * excessCost g m f n R i ≤ 4/R * charge g f j := by
  have hh (i) (hi : i ∈ S) := (hc i hi).locate hg hj (hv i hi)
  have ht : (∑ k ∈ Ico j m, (charge g f k - charge g f (k+1))) ≤ charge g f j := by
    have h := Finset.sum_Ico_sub (charge g f) hj
    rw [sum_sub_distrib] at h ⊢
    linarith only [h,charge_nn g f m]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4/R))
  rw [← sum_fiberwise_of_maps_to (fun i hi => (hh i hi).1),mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hkm := (mem_Ico.mp hk).2
  have hbin := hg.bin hkm
  let T := S.filter fun i => which g m n R i = k
  have hloc : ∀ i ∈ T, Located g k n i R := by
    intro i hi
    obtain ⟨hs,he⟩ := mem_filter.mp hi
    rw [← he]
    exact (hh i hs).2
  have hn := hbin.slope_nn f
  calc
    _ = 4/R * ((∑ i ∈ T, wt n i * (R/top n i)) * slope g f k) := by
      rw [sum_mul,mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have ha := (hloc i hi).tp
      rw [excessCost,(mem_filter.mp hi).2]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (span_sum hbin hloc) hn).trans
          ((ok_row (hg.all k (Nat.zero_le _) hkm)).2 f)) (by positivity)

end Compressed.Price

end
end

section

/-! Transport of the child charges and the saving from discarding a
nonnegative lower count where its formal lower estimate is weak. -/

noncomputable section
open Finset Filter
namespace Compressed.Price
variable {j m n l u x y t b k r : ℕ} {g : Grid}
open WuChen.Mesh
open scoped Classical
variable {i : ℕ} {a b l₀ u₀ R z ε : ℝ} {S : Finset ℕ}
open WuChen.Ideal (plus minus plus_small minus_first)
variable {f : Mode}

def nextMode : Mode → Mode
  | .laterLower => .laterUpper
  | .laterUpper => .laterLower
  | .second => .laterUpper
  | .first => .second
  | .initial => .first

lemma Sound.zero (hg : Sound g m) : level g 0 = 2 := by
  norm_num [level,hg.start,pt]

namespace Located

variable (h : Located g j n i R)

include h

lemma lower : 2 * top n i ≤ R :=
  (le_div_iff₀ h.tp).mp (h.row.pos.trans h.left)

lemma residual : 0 < R - top n i := by linarith [h.lower,h.tp]

lemma side (hj : (g j).cut < 960) : R < 3*top n i := by
  have hu : level g (j+1) ≤ 3 := by
    unfold level pt
    linarith [show ((g (j+1)).cut:ℝ) ≤ 960 by exact_mod_cast h.row.mid hj]
  exact (div_lt_iff₀ h.tp).mp (h.right.trans_le hu)

lemma three (hj : 960 ≤ (g j).cut) : 3 * top n i ≤ R := by
  apply (le_div_iff₀ h.tp).mp
  refine le_trans ?_ h.left
  unfold level pt
  linarith [show (960:ℝ) ≤ (g j).cut by exact_mod_cast hj]

lemma high (ht : 3*top n i ≤ R) : 960 ≤ (g j).cut :=
  le_of_not_gt fun hj => (h.side hj).not_ge ht

lemma child_index (ht : 3*top n i ≤ R) :
    level g (g j).back ≤ (R - top n i)/bot n i := by
  refine (h.row.back_level (h.high ht)).trans ?_
  calc
    _ ≤ R/top n i - 1 := by linarith only [h.left]
    _ = (R-top n i)/top n i := by rw [sub_div,div_self h.tp.ne']
    _ ≤ _ := div_le_div_of_nonneg_left h.residual.le h.bp (bot_lt n i).le

lemma child_upper (hg : Sound g m) :
    level g (g j).back ≤ max 3 ((R - top n i)/bot n i) := by
  by_cases ht : 3*top n i ≤ R
  · exact (h.child_index ht).trans (le_max_right _ _)
  have he := h.row.at_zero (lt_of_not_ge fun hj => ht (h.three hj))
  rw [he,hg.zero]
  exact (by norm_num : (2:ℝ) ≤ 3).trans (le_max_left _ _)

lemma base_charge {X : ℝ} (hx : 0 ≤ X) :
    4/(R-top n i)*X ≤ 4/top n i * (X / (level g j - 1)) := by
  have hp : 0 < level g j-1 := by linarith [h.row.pos]
  have ht := h.tp
  have hr := h.residual
  have he : top n i * (level g j - 1) ≤ R - top n i := by
    linarith only [(le_div_iff₀ ht).mp h.left]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left he hx]

lemma regular (hf : f = .second ∨ f = .initial ∨ f = .laterLower ∧ 3*top n i ≤ R) :
    4/(R-top n i)*charge g (nextMode f) (g j).back ≤ 4/top n i * slope g f j := by
  rcases hf with rfl|rfl|⟨rfl,ht⟩
  · exact h.base_charge (value_nn _)
  · exact h.base_charge (value_nn _)
  · simp only [slope,ite_eq_right (not_lt.mpr (h.high ht))]
    exact h.base_charge (value_nn _)

lemma drop (ht : 3*top n i ≤ R) (hu : (g (j+1)).cut ≤ 1040) :
    0 ≤ minus (R-top n i) (bot n i) +
      4/top n i * (chord (g (j+1)).cut / (level g j-1)) := by
  have hb := h.bp
  have hh := bot_lt n i
  have hu' : level g (j+1) ≤ 3.25 := by
    unfold level pt
    linarith [show ((g (j+1)).cut:ℝ) ≤ 1040 by exact_mod_cast hu]
  have he : R/bot n i ≤ level g (j+1)+0.0000001 := by linarith only [h.diff,h.right]
  have h₁ : 2 * bot n i ≤ R-top n i := by linarith
  have h₂ : R-top n i ≤ 4*bot n i := by
    linarith only [(div_le_iff₀ hb).mp (he.trans (show level g (j+1)+0.0000001 ≤ 4 by linarith)),
      h.tp]
  rw [minus_first hb h₁ h₂,neg_add_eq_sub,sub_nonneg]
  have hd : 1 ≤ (R-top n i-bot n i)/bot n i := (le_div_iff₀ hb).mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hd)
  have hcut : (R-top n i-bot n i)/bot n i - 1 ≤ chord (g (j+1)).cut := by
    change _ ≤ level g (j+1) - 3 + 0.0000001
    rw [sub_le_iff_le_add,div_le_iff₀ hb]
    linarith only [(div_le_iff₀ hb).mp he,hh]
  exact (mul_le_mul_of_nonneg_left (hlog.trans hcut)
    (div_nonneg (by norm_num) h.residual.le)).trans
    (h.base_charge ((sub_nonneg.mpr hd).trans hcut))

lemma upper (ht : 3*top n i ≤ R) (hf : f = .laterUpper ∨ f = .first) :
    min 0 (minus (R-top n i) (bot n i) +
      4/(R-top n i)*charge g (nextMode f) (g j).back) ≤
      minus (R-top n i) (bot n i) + 4/top n i * slope g f j := by
  have he (t : ℕ) :
      min 0 (minus (R-top n i) (bot n i) + 4/(R-top n i)*value t) ≤
        minus (R-top n i) (bot n i) +
        4/top n i * upperFee (g j).cut (g (j+1)).cut t := by
    rw [upperFee,ite_eq_right (not_lt.mpr (h.high ht))]
    split
    · rename_i hu
      rcases le_total (chord (g (j+1)).cut) (value t) with hh|hh
      · rw [min_eq_left hh]
        exact (min_le_left _ _).trans (h.drop ht hu)
      · rw [min_eq_right hh]
        exact (min_le_right _ _).trans (add_le_add_right (h.base_charge (value_nn _)) _)
    · exact (min_le_right _ _).trans (add_le_add_right (h.base_charge (value_nn _)) _)
  rcases hf with rfl|rfl <;> exact he _

end Located
end Compressed.Price

end
end

section

/-! At the largest remaining odd cuts either pay for switching, or
shrink the residual level enough to accommodate the new exponent. -/

noncomputable section
open Finset Filter
namespace Compressed.Price
variable {j m n l u x y t b k r : ℕ} {g : Grid}
open WuChen.Mesh
open scoped Classical
variable {i : ℕ} {a b l₀ u₀ R z ε : ℝ} {S : Finset ℕ}
open WuChen.Ideal (plus minus plus_small minus_first)
variable {f : Mode}

namespace Located
variable (h : Located g j n i R)
include h

lemma early_side (hj : (g j).cut < 880) : R < 2.75 * top n i := by
  have hu : level g (j+1) ≤ 2.75 := by
    unfold level pt
    linarith [show ((g (j+1)).cut:ℝ) ≤ 880 by exact_mod_cast h.row.side hj]
  exact (div_lt_iff₀ h.tp).mp (h.right.trans_le hu)

lemma has_room (hj : 880 ≤ (g j).cut) : 2.75 * top n i ≤ R := by
  apply (le_div_iff₀ h.tp).mp
  refine le_trans ?_ h.left
  unfold level pt
  linarith [show (880:ℝ) ≤ (g j).cut by exact_mod_cast hj]

lemma early_base (ht : R < 3*top n i) :
    4/top n i * (1 / (level g (j+1)-1)) ≤ plus (R-top n i) (bot n i) := by
  have hu : R-top n i ≤ 3*bot n i := by
    linarith only [ht,(div_le_iff₀ h.bp).mp h.rat,h.bp]
  have hv : 0 < level g (j+1) - 1 := by linarith only [h.row.strict,h.row.pos]
  have hr := h.residual
  have hp := h.tp
  rw [plus_small hu]
  field_simp
  linarith only [(div_lt_iff₀ hp).mp h.right]

lemma switched (ht : R < 2.75*top n i) :
    3.861/bot n i ≤ plus (R-top n i) (bot n i) + 4/top n i * slope g .laterLower j := by
  have hj : (g j).cut < 880 := lt_of_not_ge fun he => ht.not_ge (h.has_room he)
  have hh := h.early_base (by linarith [h.tp])
  have hv : 3.861/bot n i ≤ 4/top n i * 0.965251 := by
    have hb := h.bp
    have hp := h.tp
    field_simp
    linarith only [(div_le_iff₀ hb).mp h.rat,hb]
  have hs : 0.965251 - 1 / (level g (j+1)-1) ≤ slope g .laterLower j := by
    simp only [slope,ite_eq_left (show (g j).cut < 960 by omega),advance,ite_eq_left hj]
    exact le_max_right _ _
  linarith only [hv,hh,mul_le_mul_of_nonneg_left hs (div_nonneg (by norm_num : (0:ℝ) ≤ 4)
    h.tp.le)]

lemma trimmed (ht : R < 3*top n i) (h₁ : 2.75*top n i ≤ R) :
    plus (2*R-4*top n i) (bot n i) +
      4/(2*R-4*top n i) * charge g .laterUpper 0 ≤
    plus (R-top n i) (bot n i) + 4/top n i * slope g .laterLower j := by
  have hl : 880 ≤ (g j).cut := le_of_not_gt fun he => (h.early_side he).not_ge h₁
  have hu : (g j).cut < 960 := lt_of_not_ge fun he => ht.not_ge (h.three he)
  have hl' : 0 < 2*level g j - 4 := by
    unfold level pt
    linarith only [show (880:ℝ) ≤ (g j).cut by exact_mod_cast hl]
  have hb := h.bp
  have hp := h.tp
  have he : 0 < 2*R-4*top n i := by linarith
  have h₂ : 2*R-4*top n i ≤ 3*bot n i := by
    linarith only [ht,(div_le_iff₀ hb).mp h.rat,hb]
  rw [plus_small h₂]
  let B := charge g .laterUpper 0
  have hs : (1+B)/(2*level g j-4) - 1/(level g (j+1)-1) ≤ slope g .laterLower j := by
    simp only [slope,ite_eq_left hu,advance,ite_eq_right (not_lt.mpr hl)]
    exact le_max_right _ _
  have hc : 4/(2*R-4*top n i) * (1+B) ≤ 4/top n i * ((1+B)/(2*level g j-4)) := by
    have hden : top n i * (2*level g j-4) ≤ 2*R-4*top n i := by
      linarith only [(le_div_iff₀ hp).mp h.left]
    have hn : 0 ≤ 1+B := add_nonneg zero_le_one (charge_nn ..)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hden hn]
  change 4/(2*R-4*top n i)+4/(2*R-4*top n i)*B ≤ _
  linarith only [hc,h.early_base ht,mul_le_mul_of_nonneg_left hs
    (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hp.le)]

end Located
end Compressed.Price

end
end
