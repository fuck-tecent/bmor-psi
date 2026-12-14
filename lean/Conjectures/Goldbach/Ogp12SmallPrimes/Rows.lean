import Conjectures.Goldbach.Ogp12SmallPrimes.Axis

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Gaussian

open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open Finset
noncomputable section

def parityScale (q : ℕ) : ℕ := if Odd q then 2 else 1

lemma parityScale_pos (q : ℕ) : 1 ≤ parityScale q := by unfold parityScale; split <;> decide

theorem typeIRow_residue (q v : ℕ) : ∃ b : ℕ, ∀ m : ℤ,
    (Int.ModEq q m v ∧ (Odd q → (2 : ℤ) ∣ m)) ↔ Int.ModEq (↑(parityScale q * q)) m b := by
  by_cases ho : Odd q
  · let b := Nat.chineseRemainder (Nat.coprime_two_left.mpr ho) 0 v
    have hb : Int.ModEq q b.val v := Int.natCast_modEq_iff.mpr b.property.2
    have h2 : Int.ModEq 2 b.val 0 := by exact_mod_cast Int.natCast_modEq_iff.mpr b.property.1
    refine ⟨b, fun m => ?_⟩
    rw [parityScale, ite_eq_left ho, Nat.cast_mul, Nat.cast_ofNat,
      ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using Nat.coprime_two_left.mpr ho)]
    exact ⟨fun h => ⟨(Int.modEq_zero_iff_dvd.mpr (h.2 ho)).trans h2.symm, h.1.trans hb.symm⟩,
      fun h => ⟨h.2.trans hb, fun _ => Int.modEq_zero_iff_dvd.mp (h.1.trans h2)⟩⟩
  · exact ⟨v, fun m => by simp [parityScale, ho]⟩

lemma interval_residue_bound {d : ℕ} (hd : 1 ≤ d) (a b v : ℤ) (hab : a ≤ b) :
    |(((Ioc a b).filter fun m => Int.ModEq d m v).card : ℝ) - ((b : ℝ) - a) / d| ≤ 1 := by
  let lo := ((a : ℚ) - v) / d
  let hi := ((b : ℚ) - v) / d
  have hle : lo ≤ hi := by unfold lo hi; gcongr
  have hc := Int.Ioc_filter_modEq_card a b (Int.natCast_pos.mpr hd) v
  change ((_:ℕ):ℤ) = max (⌊hi⌋ - ⌊lo⌋) 0 at hc
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hle))] at hc
  have hh : (((Ioc a b).filter fun m => Int.ModEq d m v).card : ℚ) =
      (⌊hi⌋ : ℚ) - (⌊lo⌋ : ℚ) := by exact_mod_cast hc
  have hb : |(((Ioc a b).filter fun m => Int.ModEq d m v).card : ℚ) - ((b : ℚ) - a) / d| ≤ 1 := by
    rw [hh, show ((b : ℚ) - a) / d = hi - lo by unfold hi lo; ring, abs_le]
    constructor <;> linarith only [Int.floor_le lo, Int.floor_le hi,
      Int.lt_floor_add_one lo, Int.lt_floor_add_one hi]
  exact_mod_cast hb

def typeICode (q : ℕ) (z : ℕ × ℤ) : ℕ × ℕ := (z.1 % q, (z.2 : ZMod q).val)

lemma typeICode_eq {q : ℕ} [NeZero q] {z : ℕ × ℤ} {r : ℕ × ℕ} (hr : r.2 < q) :
    typeICode q z = r ↔ z.1 % q = r.1 ∧ Int.ModEq q z.2 r.2 := by
  rw [typeICode, Prod.ext_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
  exact and_congr_right' ⟨fun he => by rw [← he, ZMod.natCast_zmod_val],
    fun he => by simp [he, ZMod.val_natCast_of_lt hr]⟩

open Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares (saw)

def crtPoint (q d a n v : ℕ) : ℤ :=
  (d : ℤ) * (((d : ZMod q)⁻¹).val : ℤ) * v - ((d : ℤ) - a) * q * n

lemma crtPoint_iff {q d : ℕ} [NeZero q] (hc : d.Coprime q) (a n v : ℕ) (m : ℤ) :
    Int.ModEq (↑(q * d)) m (crtPoint q d a n v) ↔
      Int.ModEq q m v ∧ residual d (q * a % d) (n, m) = 0 := by
  rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hc.symm),
    ← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff,
    crtPoint, Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.residual, sub_eq_zero]
  have hu := (ZMod.isUnit_iff_coprime d q).mpr hc
  push_cast
  simp only [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_mod,
    ZMod.mul_inv_of_unit _ hu, one_mul, zero_mul, mul_zero, sub_zero]
  exact and_congr_right' (by rw [Nat.cast_mul]; ring_nf)

lemma crtPoint_shift {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (a n v : ℕ) (x : ℤ) :
    ((x : ℝ) - crtPoint q d a n v) / ((q * d : ℕ) : ℝ) =
      center q (d, a) n v + rowShift q d x := by
  simp only [center, rootSample, rowShift, crtPoint]
  push_cast
  field_simp; ring

theorem residue_saw {Q : ℕ} (hQ : 0 < Q) {x y : ℤ} (hxy : x ≤ y) (b : ℤ) :
    (((Ioc x y).filter fun m => Int.ModEq Q m b).card : ℝ) - ((y : ℝ) - x) / Q =
    saw (((x : ℝ) - b) / Q) - saw (((y : ℝ) - b) / Q) := by
  let lo := ((x : ℚ) - b) / Q
  let hi := ((y : ℚ) - b) / Q
  have hle : lo ≤ hi := by unfold lo hi; gcongr
  have hh := Int.Ioc_filter_modEq_card x y (Int.natCast_pos.mpr hQ) b
  change ((_:ℕ):ℤ) = max (⌊hi⌋ - ⌊lo⌋) 0 at hh
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hle))] at hh
  have he : (((Ioc x y).filter fun m => Int.ModEq Q m b).card : ℝ) =
      (⌊(hi : ℝ)⌋ : ℝ) - (⌊(lo : ℝ)⌋ : ℝ) := by
    rw [Rat.floor_cast, Rat.floor_cast]; exact_mod_cast hh
  unfold hi lo at he
  push_cast at he
  rw [he, saw, saw]; ring

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Gaussian
