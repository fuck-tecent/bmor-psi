import Mathlib
import Conjectures.TriangleLogSaving.F01b.PrimeGap186Packing.PackedNat

section
/-!
# Recover the first binomial moments with a single small-modulus remainder

For X = sum aᵢ B^i the Taylor expansion at 1 has natural coefficients
Tₖ = sum aᵢ choose(i,k). Taking X modulo (B-1)^K retains its first K digits
in base B-1 whenever the binomial moments are less than that base. This
avoids multiplying two full-length packed arrays for the final dot product.
-/

namespace Physical186.PackedNat
open Finset

def binMoment (n : ℕ) (a : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range n, a i * i.choose k

private theorem pow_binomial {D i N : ℕ} (hi : i < N) :
    (D+1)^i = ∑ k ∈ range N, D^k * i.choose k := by
  rw [add_pow]
  simp only [one_pow,mul_one,Nat.cast_id]
  apply sum_subset (range_mono (show i+1 ≤ N by omega))
  intro k _ hk
  rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega),mul_zero]

theorem pack_taylor (D K n : ℕ) (a : ℕ → ℕ) :
    pack (D+1) n a = pack D (K+n) (binMoment n a) := by
  simp only [pack,binMoment,sum_mul]
  rw [sum_comm (s := range (K+n))]
  apply sum_congr rfl
  intro i hi
  rw [pow_binomial (N := K+n) (by have := mem_range.mp hi; omega),mul_sum]
  exact sum_congr rfl (fun _ _ => by ac_rfl)

theorem pack_taylor_mod {D K n : ℕ} {a : ℕ → ℕ}
    (h : ∀ k < K, binMoment n a k < D) :
    pack (D+1) n a % D^K = pack D K (binMoment n a) := by
  rw [pack_taylor D K n a, pack_append, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (pack_lt _ h)]

theorem binMoment_le {n K k : ℕ} (a : ℕ → ℕ) (hk : k ≤ K) :
    binMoment n a k ≤ (∑ i ∈ range n, a i) * n^K := by
  rw [binMoment,sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans
    ((Nat.pow_le_pow_left hi'.le _).trans (Nat.pow_le_pow_right (by omega) hk)))

def taylor (w K x : ℕ) : ℕ := x % (((1:ℕ) <<< w)-1)^K

def binDigit (w k y : ℕ) : ℕ :=
  let D := ((1:ℕ) <<< w)-1
  y / D^k % D

theorem binDigit_taylor {w K n : ℕ} {a : ℕ → ℕ} (hw : 0 < w)
    (h : (∑ i ∈ range n, a i) * n^K < 2^w - 1) {k : ℕ} (hk : k ≤ K) :
    binDigit w k (taylor w (K+1) (pack (2^w) n a)) = binMoment n a k := by
  have hD : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) hw.ne'
  have hfit (i : ℕ) (hi : i < K+1) : binMoment n a i < 2^w-1 :=
    (binMoment_le a (by omega : i ≤ K)).trans_lt h
  have he := pack_taylor_mod hfit
  rw [Nat.sub_add_cancel hD.le] at he
  simp only [taylor,binDigit,Nat.shiftLeft_eq,one_mul,he]
  exact digit_pack (by omega) (by omega : k < K+1) _ hfit

end Physical186.PackedNat
end

