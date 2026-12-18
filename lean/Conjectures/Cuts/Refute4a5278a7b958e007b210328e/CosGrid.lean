import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.View

open scoped Classical
open MeasureTheory Set Filter Real
noncomputable section
namespace Shift18.CosGrid

def base (P B : ℝ) (k : ℤ) := (((k:ℝ)+1/2)*π-P)/B
def pt (P B σ : ℝ) (k : ℤ) := base P B k - σ/B
def idx (P B x : ℝ) := (P+B*x)/π-1/2
def s (P B : ℝ) := Finset.Icc ⌈idx P B (-7)⌉ (⌈idx P B 7⌉+2)
def tile (P B : ℝ) (k : ℤ) := Ioc (pt P B (2*π) k) (pt P B 0 k)

theorem phase (P B σ : ℝ) (hB : 0 < B) (k : ℤ) :
    P+B*pt P B σ k+σ = ((k:ℝ)+1/2)*π := by
  unfold pt base
  field_simp
  ring

lemma idx_mono (P B : ℝ) (hB : 0 < B) : Monotone (idx P B) := by
  intro x y hxy
  unfold idx
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hxy hB.le) _) pi_pos.le) _

theorem idx_pt (P B σ : ℝ) (hB : 0 < B) (k : ℤ) :
    idx P B (pt P B σ k) = (k:ℝ) - σ/π := by
  unfold idx
  have e := phase P B σ hB k
  field_simp
  linarith

theorem point_mem (P B : ℝ) (hB : 0 < B) {σ : ℝ} (hσ : σ ∈ seg)
    (k : ℤ) (hp : |pt P B σ k| ≤ 7) : k ∈ s P B := by
  have h1 := idx_mono P B hB (abs_le.mp hp).1
  have h2 := idx_mono P B hB (abs_le.mp hp).2
  rw [idx_pt P B σ hB k] at h1 h2
  have hl : 0 ≤ σ/π := div_nonneg hσ.1 pi_pos.le
  have hu : σ/π ≤ 2 := (div_le_iff₀ pi_pos).mpr hσ.2
  rw [s,Finset.mem_Icc]
  refine ⟨Int.ceil_le.mpr (by linarith),?_⟩
  have h : (k:ℝ) ≤ (⌈idx P B 7⌉:ℝ)+2 := by
    linarith [Int.le_ceil (idx P B 7)]
  exact_mod_cast h

theorem s_bound (P B : ℝ) (hB : 10 ≤ B) : ((s P B).card : ℝ) ≤ 6*B := by
  have hb : 0 < B := by linarith
  have hle := Int.ceil_mono (idx_mono P B hb (show (-7:ℝ) ≤ 7 by norm_num))
  have h : (0:ℤ) ≤ (⌈idx P B 7⌉ + 2 + 1 - ⌈idx P B (-7)⌉) := by omega
  have hd : idx P B 7 - idx P B (-7) ≤ 5*B := by
    unfold idx
    field_simp
    nlinarith [Real.pi_gt_three]
  have hm : (((⌈idx P B 7⌉ + 2 + 1 - ⌈idx P B (-7)⌉:ℤ)):ℝ) ≤ 6*B := by
    push_cast
    linarith [Int.ceil_lt_add_one (idx P B 7),Int.le_ceil (idx P B (-7))]
  rw [s,Int.card_Icc]
  rw [←Int.cast_natCast,Int.toNat_of_nonneg h]
  exact hm

lemma tile_iff (P B x : ℝ) (hB : 0 < B) (k : ℤ) :
    x ∈ tile P B k ↔ k ∈ Finset.Ico ⌈idx P B x⌉ (⌈idx P B x⌉+2) := by
  have hi : ⌈idx P B x⌉+2 = ⌈idx P B x + ((2:ℤ):ℝ)⌉ :=
    (Int.ceil_add_intCast _ _).symm
  rw [tile,mem_Ioc,Finset.mem_Ico,hi,Int.ceil_le, ←not_le (a := ⌈idx P B x + ((2:ℤ):ℝ)⌉)
    (b := k), Int.ceil_le,not_le]
  unfold idx pt base
  push_cast
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;>
    field_simp at h1 h2 ⊢ <;> linarith

lemma tile_twice (P B x : ℝ) (hB : 0 < B) (hx : |x| ≤ 7) :
    ((s P B).filter (fun k => x ∈ tile P B k)).card = 2 := by
  have e : (s P B).filter (fun k => x ∈ tile P B k) =
      Finset.Ico ⌈idx P B x⌉ (⌈idx P B x⌉+2) := by
    ext k
    rw [Finset.mem_filter,tile_iff P B x hB]
    refine and_iff_right_of_imp ?_
    intro hk
    rw [Finset.mem_Ico] at hk
    have hl := Int.ceil_mono (idx_mono P B hB (abs_le.mp hx).1)
    have hu := Int.ceil_mono (idx_mono P B hB (abs_le.mp hx).2)
    rw [s,Finset.mem_Icc]
    omega
  rw [e,Int.card_Ico]
  omega

end Shift18.CosGrid
