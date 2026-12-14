import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Term
import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Mask

namespace Phase

private lemma ble {i t : ℕ} (ht : t < 2048) (hi : i ≤ 10) :
    lane (bitmask i) t ≤ 1 := by
  have := bitmask_ok ht hi
  have := w_cases t i
  omega

private lemma bitAnd {m : ℕ} (t : ℕ) (ht : t<2048) :
    lane (bitmask 0 &&& m) t = 0 ∨ lane (bitmask 0 &&& m) t = 1 := by
  rw [lane_and]
  have h := Nat.and_le_left (n:=lane (bitmask 0) t) (m:=lane m t)
  have := ble ht (show 0 ≤ 10 by decide)
  omega

def ca (c : ℤ) (a : ℕ → ℤ) : Row :=
  plus (term (low 2048) c)
    (block (List.range 11) (fun i => term (bitmask 0 &&& bitmask i) (a i)))

lemma ca_ok (c : ℤ) (a : ℕ → ℤ) :
    Sound (ca c a) (fun t => c + ∑ i ∈ Finset.range 11, a i * w t 0 * w t i) := by
  apply plus_ok (f := fun _ => c) (g := fun t => ∑ i ∈ Finset.range 11, a i * w t 0 * w t i)
  · apply sound_congr (term_ok c (m := low 2048) (fun _ h => Or.inr (lane_low h)))
    intro t ht
    rw [lane_low ht, Nat.cast_one, mul_one]
  · apply range_ok 11 _ (fun i t => a i * w t 0 * w t i)
    intro i hi
    have hil : i ≤ 10 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    apply sound_congr (term_ok (a i) (m := bitmask 0 &&& bitmask i) bitAnd)
    intro t ht
    rw [lane_and,band_ok (ble ht (Nat.zero_le _)) _ (ble ht hil),Nat.cast_mul,
      bitmask_ok ht (Nat.zero_le _),bitmask_ok ht hil,mul_assoc]

def tri (t d : ℕ) : ℤ := w t 0 * w t d * w t (2*d)

def triple (d : ℕ) (c : ℤ) : Row :=
  term (bitmask 0 &&& (bitmask d &&& bitmask (2*d))) c

lemma triple_ok {d : ℕ} (hd : d ≤ 3) (c : ℤ) :
    Sound (triple d c) (fun t => c * tri t d) := by
  apply sound_congr (term_ok c (m := bitmask 0 &&& (bitmask d &&& bitmask (2*d))) bitAnd)
  intro t ht
  have h : d ≤ 10 := by omega
  have k : 2*d ≤ 10 := by omega
  have hl : lane (bitmask d &&& bitmask (2*d)) t ≤ 1 := by
    rw [lane_and]
    exact Nat.and_le_left.trans (ble ht h)
  rw [lane_and,band_ok (ble ht (Nat.zero_le _)) _ hl,lane_and,
    band_ok (ble ht h) _ (ble ht k),Nat.cast_mul,Nat.cast_mul,
    bitmask_ok ht (Nat.zero_le _),bitmask_ok ht h,bitmask_ok ht k,tri,mul_assoc (w t 0)]

end Phase
