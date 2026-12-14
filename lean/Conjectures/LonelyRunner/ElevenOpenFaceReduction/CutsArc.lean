import Mathlib
namespace EFace

def cutGood (x : ℚ) : Prop := 1 / 20 < Int.fract x ∧ Int.fract x < 19 / 20

private lemma cutGood_neg (x : ℚ) : cutGood x ↔ cutGood (-x) := by
  unfold cutGood
  by_cases hx : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr hx, hx]
  · rw [Int.fract_neg hx]
    constructor <;> intro h <;> constructor <;> linarith

private lemma cutGood_shift (x : ℚ) :
    cutGood x ↔ ¬ Int.fract (x+1/20) ≤ 1/10 := by
  unfold cutGood
  rw [← Int.fract_fract_add, not_le]
  have a := Int.fract_nonneg x
  have b := Int.fract_lt_one x
  by_cases hx : Int.fract x < 19/20
  · have eq : ⌊Int.fract x + 1/20⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [show Int.fract (Int.fract x+1/20) = Int.fract x+1/20 by
      rw [Int.fract,eq,Int.cast_zero,sub_zero]]
    constructor
    · intro h
      linarith
    · intro h
      exact ⟨by linarith,hx⟩
  · have eq : ⌊Int.fract x + 1/20⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [show Int.fract (Int.fract x+1/20) = Int.fract x+1/20-1 by
      rw [Int.fract,eq,Int.cast_one]]
    constructor <;> intro h <;> exfalso <;> linarith

def phase0 (s : ℤ) (x : ℚ) := Int.fract ((if s < 0 then -x else x) + 1/20)

lemma cutGood_rot (s : ℤ) (x v : ℚ) :
    cutGood (x+s*v) ↔ ¬ Int.fract (phase0 s x + (s.natAbs:ℚ)*v) ≤ 1/10 := by
  unfold phase0
  rw [Int.fract_fract_add, ← Int.cast_natCast (R := ℚ), Int.natCast_natAbs]
  split
  · rename_i h
    rw [cutGood_neg,cutGood_shift,abs_of_neg h,Int.cast_neg]
    ring_nf
  · rename_i h
    rw [cutGood_shift, abs_of_nonneg (le_of_not_gt h)]
    ring_nf

lemma cutGood_interval {q m v : ℕ} (hm : 0 < m) (hv : v < q)
    (y : ℚ) (hy : 0 ≤ y) (hu : y < 1) :
    Int.fract (y + (m:ℚ)*((v:ℚ)/q)) ≤ 1/10 ↔
      ∃ n ∈ Finset.range (m+1),
        min q (⌈(q:ℚ)*((n:ℚ)-y)/m⌉ : ℤ).toNat ≤ v ∧
        v < min q (⌊(q:ℚ)*((n:ℚ)+1/10-y)/m⌋ + 1 : ℤ).toNat := by
  let t := y + (m:ℚ)*((v:ℚ)/q)
  have qm : 0 < (q:ℚ) := by exact_mod_cast (by omega : 0 < q)
  have mm : 0 < (m:ℚ) := by exact_mod_cast hm
  have tl : 0 ≤ t := by unfold t; positivity
  have th : t < (m:ℚ)+1 := by
    have hlt : (v:ℚ)/q < 1 := (div_lt_one qm).mpr (by exact_mod_cast hv)
    unfold t
    linarith [mul_lt_mul_of_pos_left hlt mm]
  have coord (n : ℕ) :
      (min q (⌈(q:ℚ)*((n:ℚ)-y)/m⌉ : ℤ).toNat ≤ v ∧
        v < min q (⌊(q:ℚ)*((n:ℚ)+1/10-y)/m⌋ + 1 : ℤ).toNat) ↔
      (n:ℚ) ≤ t ∧ t ≤ (n:ℚ)+1/10 := by
    have low (l : ℤ) : min q l.toNat ≤ v ↔ l ≤ (v:ℤ) := by omega
    have high (r : ℤ) : v < min q (r+1).toNat ↔ (v:ℤ) ≤ r := by omega
    rw [low,high,Int.ceil_le,Int.le_floor,Int.cast_natCast,div_le_iff₀ mm,le_div_iff₀ mm]
    unfold t
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ qm, ← le_sub_iff_add_le', div_le_iff₀ qm]
    constructor <;> intro h <;> constructor <;> linarith
  simp_rw [coord]
  change Int.fract t ≤ 1/10 ↔ _
  constructor
  · intro h
    have h0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr tl
    have h1 : ⌊t⌋ < (m:ℤ)+1 := Int.floor_lt.mpr (by push_cast; exact th)
    refine ⟨⌊t⌋.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [Int.fract] at h
    exact ⟨Int.floor_le _,by linarith⟩
  · rintro ⟨n,_,h,h'⟩
    have e : ⌊t⌋ = (n:ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact ⟨h,by linarith⟩)
    rw [Int.fract,e,Int.cast_natCast]
    linarith

end EFace
