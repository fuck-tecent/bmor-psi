import Mathlib

namespace SGrid

private lemma grid {h a : ℕ} (hh : 0<h) (ha : 150000 < h/Nat.gcd h a) (u L : ℝ) (hl : 0 ≤ L) :
    (((Finset.range h).filter (fun j : ℕ =>
       Int.fract (u + (j:ℝ)*a/h) ≤ L)).card : ℝ) <
       (L + 1/150000)*(h:ℝ) := by
  let g := Nat.gcd h a
  let d := h/g
  let b := a/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left a hh
  have hd : 150000 < d := ha
  have hdp : 0 < d := by omega
  have cop : Nat.Coprime d b := Nat.coprime_div_gcd_div_gcd hg
  have hdg : d*g = h := Nat.div_mul_cancel (Nat.gcd_dvd_left h a)
  have hbg : b*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_right h a)
  let x (j : ℕ) := u + (j:ℝ)*a/h
  let z (j : ℕ) : ℤ := (j:ℤ)*b - (d:ℤ)*⌊x j⌋
  let lo := -(d:ℝ)*u
  let hi := lo + L*(d:ℝ)
  let T := Finset.Icc ⌈lo⌉ ⌊hi⌋
  let A := (Finset.range h).filter (fun j : ℕ => Int.fract (x j) ≤ L)
  have cnt : A.card ≤ (T ×ˢ Finset.range g).card := by
    apply Finset.card_le_card_of_injOn (fun j => (z j, j/d))
    · intro j hj
      obtain ⟨hj,hx⟩ := Finset.mem_filter.mp hj
      have eq : (z j:ℝ) = lo + (d:ℝ)*Int.fract (x j) := by
        have e : x j = u + (j:ℝ)*b/d := by
          unfold x
          rw [← hdg, ← hbg]
          push_cast
          field_simp
        unfold z lo
        push_cast
        rw [Int.fract,e]
        field_simp
        ring
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩,
        Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hdp).mpr ?_)⟩
      · simp only [eq]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Int.fract_nonneg _))
      · simp only [eq,hi]
        rw [mul_comm (d:ℝ)]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hx (by positivity)) _
      · simpa only [mul_comm g,hdg] using Finset.mem_range.mp hj
    · intro i _ j _ e
      obtain ⟨ez,ed⟩ := Prod.mk.inj e
      have hm : i*b ≡ j*b [MOD d] := by
        rw [Nat.modEq_iff_dvd]
        refine ⟨⌊x j⌋ - ⌊x i⌋, ?_⟩
        unfold z at ez
        push_cast
        rw [mul_sub]
        linarith only [ez]
      have eij : i % d = j % d := Nat.ModEq.cancel_right_of_coprime cop hm
      exact (Nat.mod_add_div i d).symm.trans (by rw [eij,ed,Nat.mod_add_div])
  have len : (T.card:ℝ) ≤ 1 + L*(d:ℝ) := by
    unfold T
    rw [Int.card_Icc]
    by_cases he : 0 ≤ ⌊hi⌋ + 1 - ⌈lo⌉
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg he]
      push_cast
      have eq : hi = lo + L*(d:ℝ) := rfl
      linarith [Int.floor_le hi, Int.le_ceil lo]
    · rw [Int.toNat_eq_zero.mpr (by omega)]
      simp only [Nat.cast_zero]
      positivity
  rw [Finset.card_product,Finset.card_range] at cnt
  change (A.card:ℝ) < _
  apply lt_of_le_of_lt (Nat.cast_le.mpr cnt)
  rw [Nat.cast_mul,← hdg,Nat.cast_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right len (Nat.cast_nonneg g))
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (Nat.cast_pos.mpr hg)
  have : 150000 < (d:ℝ) := by exact_mod_cast hd
  linarith


theorem generic {h a : ℕ} (hh : 0<h) (ha : 150000 < h/Nat.gcd h a) (u L : ℝ) (hl : 0 ≤ L) :
    (∑ j ∈ Finset.range h, if Int.fract (u + (j:ℝ)*a/h) ≤ L then (1:ℝ) else 0) <
      (L+1/150000)*(h:ℝ) := by
  simp only [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one]
  exact grid hh ha u L hl

end SGrid
