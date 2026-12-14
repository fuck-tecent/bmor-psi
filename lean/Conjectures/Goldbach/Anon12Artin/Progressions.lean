import Conjectures.Goldbach.Anon12Artin.Completion
import Conjectures.Goldbach.Anon12Artin.Exclusions

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Finset Ogp12FiWeighted_aux
open Conjectures.Goldbach.Anon12Artin_aux.Circle

noncomputable section

def side (H d a : ℕ) := (H + d - 1 - a) / d

lemma index_lt {d : ℕ} (hd : 0 < d) (H a j : ℕ) : j < side H d a ↔ a + d*j < H := by
  rw [side, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hd, Nat.succ_mul, Nat.mul_comm j]
  omega

lemma side_le {d : ℕ} (hd : 0 < d) (H a : ℕ) : side H d a ≤ H := by
  apply not_lt.mp
  rw [index_lt hd]
  exact not_lt.mpr ((Nat.le_mul_of_pos_left H hd).trans (Nat.le_add_left _ _))

lemma side_estimate {d a : ℕ} (ha : a < d) (H : ℕ) :
    |(side H d a : ℝ) - (H : ℝ)/d| ≤ 1 := by
  have hd : 0 < d := by omega
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlow : H ≤ side H d a * d + d := by
    have hn := mt (index_lt hd H a (side H d a)).mpr (lt_irrefl _)
    rw [Nat.mul_comm d] at hn
    omega
  have hhigh : side H d a * d ≤ H+d := by
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  have hlow' : (H : ℝ) ≤ side H d a * (d : ℝ) + d := by exact_mod_cast hlow
  have hhigh' : (side H d a : ℝ) * d ≤ H + (d : ℝ) := by exact_mod_cast hhigh
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [hlow', hhigh']

def onCircle (q : ℕ) (pt : ℕ × ℕ) : ℝ := if Nat.ModEq q (normPair pt) 1 then 1 else 0

def region (H q d : ℕ) (pt : ℕ × ℕ) : ℝ :=
  ∑ j ∈ range (side H d pt.1), ∑ k ∈ range (side H d pt.2),
    onCircle q (pt.1 + d*j, pt.2 + d*k)

lemma region_fiber {d : ℕ} (hd : 0 < d) (H q : ℕ) {pt : ℕ × ℕ} (hp : pt ∈ bad d) :
    region H q d pt = ∑ z ∈ range H ×ˢ range H with residue d z = pt, onCircle q z := by
  obtain ⟨ha,hb⟩ := (mem_bad.mp hp).1
  rw [region, ← sum_product']
  refine sum_bij (fun z _ => (pt.1+d*z.1,pt.2+d*z.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hj,hk⟩ := mem_product.mp hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ((index_lt hd _ _ _).mp (mem_range.mp hj)),
      mem_range.mpr ((index_lt hd _ _ _).mp (mem_range.mp hk))⟩, ?_⟩
    simp only [residue, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Prod.mk.eta]
  · intro z _ w _ he
    simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd he.1) (Nat.eq_of_mul_eq_mul_left hd he.2)
  · intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    obtain ⟨hj,hk⟩ := mem_product.mp hz'
    have hx : pt.1+d*(z.1/d) = z.1 := by rw [← he]; exact Nat.mod_add_div _ _
    have hy : pt.2+d*(z.2/d) = z.2 := by rw [← he]; exact Nat.mod_add_div _ _
    refine ⟨(z.1/d,z.2/d), mem_product.mpr ⟨mem_range.mpr ((index_lt hd _ _ _).mpr ?_),
      mem_range.mpr ((index_lt hd _ _ _).mpr ?_)⟩, Prod.ext hx hy⟩
    · exact hx.trans_lt (mem_range.mp hj)
    · exact hy.trans_lt (mem_range.mp hk)

lemma samples_sum {d : ℕ} (hd : 0 < d) (X q : ℕ) :
    multiples (samples true 0 X q) (probe true) d = ∑ pt ∈ bad d, region (height X+1) q d pt := by
  rw [sum_congr rfl (fun _ hp => region_fiber hd (height X+1) q hp), sum_fiberwise_eq_sum_filter]
  unfold multiples onCircle
  rw [sum_boole]
  congr 2
  ext z
  simp only [samples, mem_filter, bad_residue hd, conditions, ite_true]
  tauto

lemma region_error {d q : ℕ} [Fact q.Prime] (hq : 2 < q) (hc : d.Coprime q)
    (H : ℕ) (pt : ℕ × ℕ) :
    |region H q d pt - (side H d pt.1 : ℝ) * side H d pt.2 / q| ≤
      Circle.loss q (side H d pt.1) * (Circle.loss q (side H d pt.2) * (2 * Real.sqrt q)) := by
  have hd : (d : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d q).mp
    ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm)
  have he (j k : ℕ) : kernel ((pt.1 : ZMod q) + (d : ZMod q) * (j : ZMod q))
      ((pt.2 : ZMod q) + (d : ZMod q) * (k : ZMod q)) =
      (onCircle q (pt.1 + d*j, pt.2 + d*k) : ℂ) - (q : ℂ)⁻¹ := by
    have heq := (ZMod.natCast_eq_natCast_iff (normPair (pt.1 + d*j, pt.2 + d*k)) 1 q).symm
    simp only [normPair, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at heq
    simp only [kernel, onCircle, normPair, heq, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  have hh := rectangle hq pt.1 pt.2 d hd (side H d pt.1) (side H d pt.2)
  simp only [he, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← Complex.ofReal_sum] at hh
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  simpa only [region,div_eq_mul_inv,mul_assoc] using hh

lemma region_bound {d q : ℕ} [Fact q.Prime] (hq : 2 < q) (hc : d.Coprime q)
    (H : ℕ) {pt : ℕ × ℕ} (hp : pt ∈ bad d) :
    |region H q d pt - ((H : ℝ)/d)^2 / q| ≤
      Circle.loss q H * (Circle.loss q H * (2 * Real.sqrt q)) + 2 * H / q := by
  obtain ⟨ha,hb⟩ := (mem_bad.mp hp).1
  have hd : 0 < d := by omega
  have hs (a : ℕ) : (side H d a : ℝ) ≤ H := Nat.cast_le.mpr (side_le hd _ _)
  have hl (a : ℕ) : Circle.loss q (side H d a) ≤ Circle.loss q H := by
    unfold Circle.loss; gcongr; exact side_le hd _ _
  have hh : (H : ℝ)/d ≤ H := div_le_self (by positivity) (by exact_mod_cast hd)
  have hh0 := loss_nonneg (q := q) H
  have hb0 := loss_nonneg (q := q) (side H d pt.2)
  refine (abs_sub_le _ _ _).trans (add_le_add ((region_error hq hc H pt).trans ?_) ?_)
  · gcongr <;> apply hl
  · rw [← sub_div, abs_div, show |(q : ℝ)| = q from abs_of_nonneg (Nat.cast_nonneg q)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [show (side H d pt.1 : ℝ) * side H d pt.2 - ((H : ℝ)/d)^2 =
      ((side H d pt.1 : ℝ) - H/d) * side H d pt.2 + (H : ℝ)/d * (side H d pt.2 - H/d) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul,
      show |(side H d pt.2 : ℝ)| = side H d pt.2 from abs_of_nonneg (Nat.cast_nonneg _),
      show |(H : ℝ)/d| = (H : ℝ)/d from abs_of_nonneg (by positivity), two_mul]
    exact add_le_add ((mul_le_of_le_one_left (by positivity) (side_estimate ha H)).trans (hs _))
      ((mul_le_of_le_one_right (by positivity) (side_estimate hb H)).trans hh)

end

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
