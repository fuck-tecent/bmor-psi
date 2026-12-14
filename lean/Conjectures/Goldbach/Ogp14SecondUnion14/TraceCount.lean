import Conjectures.Goldbach.Ogp14SecondUnion14.Frobenius
import Conjectures.Goldbach.Ogp14SecondUnion14.Fields

open Finset FiniteLevel
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def traceBox (root ell : ℕ) :=
  let size := ((4 * root / ell : ℕ) : ℤ)
  Icc (-size) size ×ˢ Icc 1 (3 * root^2 / ell^2)

def fromPair (ell : ℕ) (pair : ℤ × ℕ) :=
  (1 + (ell : ℤ) * pair.1 + (ell : ℤ)^2 * pair.2).toNat

lemma trace_box_cover {bound root ell prime : ℕ} (hr : 0 < root) (upper : bound ≤ root^2)
    (he : 0 < ell) (hit : tracePair bound ell prime) :
    prime ∈ (traceBox root ell).image (fromPair ell) := by
  obtain ⟨congr,order,hpos,small,⟨mult,rfl⟩,trace⟩ := hit
  have ub : 4 * (bound : ℤ) ≤ (2 * (root : ℤ)) ^ 2 := by
    have aux : (bound : ℤ) ≤ (root : ℤ) ^ 2 := by exact_mod_cast upper
    linarith
  have lo := Int.natAbs_le_iff_sq_le.mpr (trace.trans ub)
  have dvd : (ell : ℤ) ∣ (prime : ℤ) - 1 := by
    simpa using Nat.modEq_iff_dvd.mp congr.symm
  obtain ⟨offset,eq⟩ := dvd_sub dvd (show (ell : ℤ) ∣ ((ell^2*mult : ℕ) : ℤ) from
    Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _))
  have short : offset.natAbs ≤ 4 * root / ell := by
    rw [Nat.le_div_iff_mul_le he,mul_comm,← Int.natAbs_natCast ell,← Int.natAbs_mul,← eq]
    omega
  refine mem_image.mpr ⟨(offset,mult),mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩,?_⟩
  · change -((4 * root / ell : ℕ) : ℤ) ≤ offset ∧ offset ≤ ((4 * root / ell : ℕ) : ℤ)
    generalize 4 * root / ell = size at short ⊢
    omega
  · change 1 ≤ mult ∧ mult ≤ 3 * root^2 / ell^2
    refine ⟨Nat.pos_of_ne_zero (by intro zero; simp [zero] at hpos),?_⟩
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    nlinarith
  · simp only [fromPair,← eq,Nat.cast_mul,Nat.cast_pow]
    ring_nf
    simp

lemma trace_box_count {root ell : ℕ} (hr : 0 < root) (he : 0 < ell) :
    ((traceBox root ell).card : ℝ) ≤ 30 * (root : ℝ)^3 / (ell : ℝ)^3 := by
  let size := 4 * root / ell
  let count := 3 * root^2 / ell^2
  have eq : (traceBox root ell).card = (2 * size + 1) * count := by
    simp only [traceBox,card_product,Int.card_Icc,Nat.card_Icc, Nat.add_sub_cancel]
    unfold size count
    congr 1
    omega
  rw [eq,Nat.cast_mul]
  by_cases zero : count = 0
  · rw [zero,Nat.cast_zero,mul_zero]; positivity
  have ht : ell ≤ 2 * root := by
    have pos : 1 ≤ 3 * root^2 / ell^2 := Nat.pos_of_ne_zero zero
    rw [Nat.le_div_iff_mul_le (by positivity)] at pos
    nlinarith
  have fst : 2 * size * ell + ell ≤ 10 * root := by
    have low : size * ell ≤ 4 * root := Nat.div_mul_le_self _ _
    linarith
  have snd : count * ell^2 ≤ 3 * root^2 := Nat.div_mul_le_self _ _
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast calc
    (2 * size + 1) * count * ell^3 = (2 * size * ell + ell) * (count * ell^2) := by ring
    _ ≤ 10 * root * (3 * root^2) := Nat.mul_le_mul fst snd
    _ = 30 * root^3 := by ring

def farTorsion (bound top : ℕ) :=
  (primesTo bound).filter fun prime => ∃ ell, top < ell ∧ tracePair bound ell prime

theorem far_bound {root top bound : ℕ} (hr : 0 < root) (upper : bound ≤ root^2)
    (ht : 0 < top) (le : top ≤ 2*root) :
    ((farTorsion bound top).card : ℝ) ≤ 30 * (root : ℝ)^3 / (top : ℝ)^2 := by
  let extra := fun idx => (traceBox root (idx+1)).image (fromPair (idx+1))
  have sub : farTorsion bound top ⊆ (Ico top (2*root)).biUnion extra := by
    intro prime mem
    obtain ⟨_,ell,big,hit⟩ := mem_filter.mp mem
    have size : ell ≤ 2*root := by
      obtain ⟨_,order,pos,small,dvd,_⟩ := hit
      have := (Nat.le_of_dvd pos dvd).trans small
      nlinarith
    refine mem_biUnion.mpr ⟨ell-1,mem_Ico.mpr (by omega),?_⟩
    unfold extra
    rw [Nat.sub_add_cancel (by omega : 1 ≤ ell)]
    exact trace_box_cover hr upper (by omega) hit
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)) ?_
  let val := 30 * (root : ℝ)^3 / top
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ idx ∈ Ico top (2*root), val / multiplicity idx := by
      apply sum_le_sum
      intro idx mem
      have big := (mem_Ico.mp mem).1
      refine (Nat.cast_le.mpr card_image_le).trans ((trace_box_count hr (Nat.succ_pos idx)).trans ?_)
      unfold val multiplicity
      push_cast
      have low : (top : ℝ) ≤ idx := by exact_mod_cast big
      have pos : 0 < (idx : ℝ) := by exact_mod_cast ht.trans_le big
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right low pos.le]
    _ ≤ val / top := by rw [reciprocal_sum ht le]; unfold val; exact sub_le_self _ (by positivity)
    _ = _ := by rw [sq, ← div_div]

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
