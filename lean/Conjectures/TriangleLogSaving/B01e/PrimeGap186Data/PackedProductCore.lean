import Mathlib
import Conjectures.TriangleLogSaving.F01b.PrimeGap186Packing.PackedNat
import Conjectures.TriangleLogSaving.B01e.PrimeGap186Data.ConvolutionCore

section
/-!
# A rounded packed product is a lower approximation to truncated convolution

The output is masked to `n` cells, so a later product may keep a shorter initial segment.
A per-digit loss of one fixed-point unit suffices.
-/

open Finset

namespace Physical186.PackedNat

def lowField (w n x : ℕ) := x &&& (((1:ℕ) <<< (w*n))-1)

def roundedMul (w b n x y : ℕ) : ℕ :=
  floorPacked b (lowField w n x * lowField w n y) (highMask w b n)

noncomputable def scaled (w b n x : ℕ) (i : Fin n) : ℝ := (get w x i:ℝ) / 2^b

theorem scaled_nonneg (w b n x : ℕ) (i : Fin n) : 0 ≤ scaled w b n x i := by
  unfold scaled
  positivity

theorem lowField_pack (w n x : ℕ) : lowField w n x = pack (2^w) n (get w x) := by
  rw [pack_get,lowField,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]

theorem get_roundedMul {w b n x y i : ℕ} (hw : 0 < w) (hb : b ≤ w) (hi : i < n)
    (hM : (∑ j ∈ range n, get w x j) * (∑ j ∈ range n, get w y j) < 2^w) :
    get w (roundedMul w b n x y) i =
      convolution n n (get w x) (get w y) i / 2^b := by
  rw [roundedMul,get_rounded hw hb hi,lowField_pack,lowField_pack,get_mul _ _ (by omega) hM]

theorem scaled_mass (w b n x : ℕ) :
    ConvolutionError.mass (scaled w b n x) = ((∑ j ∈ range n, get w x j : ℕ):ℝ) / 2^b := by
  simp only [ConvolutionError.mass,scaled,Nat.cast_sum,sum_div]
  exact Fin.sum_univ_eq_sum_range (fun j => (get w x j:ℝ) / 2^b) n

theorem conv_scaled (w b n x y : ℕ) (i : Fin n) :
    ConvolutionError.conv (scaled w b n x) (scaled w b n y) i =
      (convolution n n (get w x) (get w y) i : ℝ) / (2^b)^2 := by
  simp only [ConvolutionError.conv,scaled,convolution,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_zero,Nat.cast_mul,sum_div,ite_div,zero_div,div_mul_div_comm,sq]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [← Fin.sum_univ_eq_sum_range]

theorem scaled_roundedMul {w b n x y : ℕ} (hw : 0 < w) (hb : b ≤ w)
    (hM : (∑ j ∈ range n, get w x j) * (∑ j ∈ range n, get w y j) < 2^w)
    (i : Fin n) :
    let v := ConvolutionError.conv (scaled w b n x) (scaled w b n y) i -
      scaled w b n (roundedMul w b n x y) i
    0 ≤ v ∧ v ≤ 1 / 2^b := by
  have h := ConvolutionError.rounding_loss
    (convolution n n (get w x) (get w y) i) (2^b) (Nat.two_pow_pos _)
  push_cast at h
  rw [conv_scaled,scaled,get_roundedMul hw hb i.isLt hM]
  exact h

end Physical186.PackedNat
end

