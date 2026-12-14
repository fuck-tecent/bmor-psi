import Conjectures.LonelyRunner.FivePrefixBoundForDistinctUndoubledStrips.Packed

import Mathlib.Algebra.Field.ZMod

namespace Grid443
open Finset

-- The strip written in point coordinates, with step b and first point s.
def band (b : ℕ) (s : F) (n : ℕ) :=
  (range n).image fun j : ℕ => s + (j : F) * b

theorem band_inj {b n : ℕ} (hb : (b : F) ≠ 0) (hn : n ≤ 443) (s : F) :
    Set.InjOn (fun j : ℕ => s + (j : F) * b) ↑(range n) := by
  intro i hi j hj he
  have eq : (i : F) = (j : F) := mul_right_cancel₀ hb (add_left_cancel he)
  have h := congrArg ZMod.val eq
  rwa [ZMod.val_cast_of_lt ((mem_range.mp hi).trans_le hn),
    ZMod.val_cast_of_lt ((mem_range.mp hj).trans_le hn)] at h

theorem band_card {b n : ℕ} (hb : (b : F) ≠ 0) (hn : n ≤ 443) (s : F) :
    (band b s n).card = n := by
  rw [band, card_image_of_injOn (band_inj hb hn s), card_range]

theorem code_band {b n : ℕ} (hb : (b : F) ≠ 0) (hn : n ≤ 443) (s : F) :
    code (band b s n) = ∑ j ∈ range n, 256 ^ (s + (j : F) * b).val := by
  have he (S : Finset F) : code S = ∑ x ∈ S, 256 ^ x.val := by
    unfold code pack mark
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
  rw [he, band, sum_image (band_inj hb hn s)]

theorem kernel_sum (b n : ℕ) :
    kernel b n = ∑ j ∈ range n, 256 ^ ((j : F) * b).val := by
  induction n with
  | zero => simp [kernel]
  | succ i ih =>
    rw [kernel, ih, sum_range_succ, Nat.shiftLeft_eq, one_mul, pow_mul,
        ← Nat.cast_mul, ZMod.val_natCast]
    rfl

theorem kernel_code {b n : ℕ} (hb : (b : F) ≠ 0) (hn : n ≤ 443) :
    kernel b n = code (band b 0 n) := by
  rw [kernel_sum, code_band hb hn]; simp

-- The congruence wraps a translation past the last byte back to the first.
theorem cycle (s x : F) :
    256^x.val * 256^s.val ≡ 256^(x+s).val [MOD bits] := by
  rw [← pow_add, ZMod.val_add]
  by_cases h : x.val+s.val < 443
  · rw [Nat.mod_eq_of_lt h]
  · have hv := x.val_lt
    have hw := s.val_lt
    have hp : 256^443 ≡ 1 [MOD bits] := by decide +kernel
    have he : x.val+s.val = x.val+s.val - 443 + 443 := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    conv => lhs; arg 2; rw [he]
    rw [pow_add]
    simpa only [mul_one] using hp.mul_left (256^(x.val+s.val-443))

theorem reduce_pack {f : F → ℕ} {z : ℕ}
    (hf : ∀ x, f x ≤ 200) (h : z ≡ pack f [MOD bits]) :
    z % bits = pack f := Eq.trans h (Nat.mod_eq_of_lt (pack_lt hf))

theorem cell_code {b : ℕ} (hb : (b : F) ≠ 0) (t w : ℕ) :
    cell b t w = code (band b ((↑(t+w-1) : F)*b) (44-w)) := by
  unfold cell
  rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, pow_mul, kernel_sum]
  apply reduce_pack (fun i => (mark_le _ i).trans (by decide))
  change _ ≡ code _ [MOD bits]
  rw [code_band hb (by omega : 44-w ≤ 443), sum_mul]
  apply Nat.ModEq.sum
  intro j _
  have e := cycle ((↑(t+w-1) : F)*b) ((j : F)*b)
  rw [add_comm ((j : F)*b), ← Nat.cast_mul (t+w-1) b, ZMod.val_natCast] at e
  simpa only [Nat.cast_mul, show (2:ℕ)^8 = 256 by decide] using e

theorem shift_pack (f : F → ℕ) (s : F) :
    pack f * 256^s.val ≡ pack (fun x => f (x-s)) [MOD bits] := by
  unfold pack
  rw [sum_mul, ← Equiv.sum_comp (Equiv.addRight s) (fun x : F => 256^x.val * f (x-s))]
  apply Nat.ModEq.sum
  intro x _
  change 256^x.val * f x * 256^s.val ≡ 256^(x+s).val * f (x+s-s) [MOD bits]
  rw [add_sub_cancel_right, mul_right_comm]
  exact (cycle s x).mul_right _

theorem inter_sum (S : Finset F) {b : ℕ} (hb : (b : F) ≠ 0) (s : F) :
    (band b s 43 ∩ S).card = ∑ j ∈ range 43, mark S (s + (j : F)*b) := by
  have eq : band b s 43 ∩ S = (band b s 43).filter fun i => i ∈ S := by
    ext; simp
  rw [eq, card_filter, band, sum_image (band_inj hb (by decide : 43 ≤ 443) s)]
  rfl

theorem hits_code (S : Finset F) {b : ℕ} (hb : (b : F) ≠ 0) (hl : b < 443) :
    hits (code S) b = pack (fun x => (band b x 43 ∩ S).card) := by
  unfold hits
  apply reduce_pack
  · intro x
    exact (card_le_card inter_subset_left).trans
      ((band_card hb (by decide : 43 ≤ 443) x).le.trans (by decide))
  simp only [inter_sum S hb]
  change code S * kernel (443-b) 43 ≡ _ [MOD bits]
  rw [kernel_sum, Finset.mul_sum]
  have hsum : (pack fun x => ∑ j ∈ range 43, mark S (x + (j : F)*b)) =
      ∑ j ∈ range 43, pack (fun x => mark S (x + (j : F)*b)) := by
    simp only [pack, Finset.mul_sum]
    rw [sum_comm]
  rw [hsum]
  apply Nat.ModEq.sum
  intro j _
  have e := shift_pack (mark S) ((j:F) * (↑(443-b) : F))
  simp only [Nat.cast_sub hl.le, ZMod.natCast_self, zero_sub, mul_neg, sub_neg_eq_add] at e ⊢
  exact e

theorem probe_le {f : F → ℕ} (hf : ∀ x, f x ≤ 43) {m n : ℕ}
    (hm : ∀ x, m ≤ f x) (hn : n ≤ 16) (x : F) : probe (pack f) m n ≤ f x := by
  change (bif Nat.beq (Nat.land (pack f + ones * (128-(m+n))) high) high then m+n else m) ≤ f x
  by_cases hc : (pack f + ones * (128-(m+n))) &&& high = high
  · have hb : Nat.beq (Nat.land (pack f + ones * (128-(m+n))) high) high = true :=
      Nat.beq_eq.mpr hc
    rw [hb]
    change m+n ≤ f x
    have e := congrArg (fun z => byte z x.val) hc
    have hband (y z i : ℕ) : byte (y &&& z) i = byte y i &&& byte z i := by
      unfold byte
      rw [Nat.shiftRight_and_distrib]
      exact Nat.and_mod_two_pow (n:=8)
    have hi : byte high x.val = 128 := by
      rw [high, ← pack_const, byte_pack _ (by intro; decide)]
    rw [hband, hi] at e
    have hle := e.ge.trans Nat.and_le_left
    have hp : pack f + ones * (128-(m+n)) = pack (fun z => f z + (128-(m+n))) := by
      rw [← pack_const]
      simp only [pack, mul_add, sum_add_distrib]
    rw [hp, byte_pack _ (fun z => by have := hf z; omega)] at hle
    have := hf x
    have := hm x
    omega
  · have hb : Nat.beq (Nat.land (pack f + ones * (128-(m+n))) high) high = false :=
      Bool.eq_false_iff.mpr (fun h => hc (Nat.beq_eq.mp h))
    rw [hb]
    exact hm x

theorem low_le (S : Finset F) {b : ℕ} (hb : (b : F) ≠ 0) (hl : b < 443) (x : F) :
    low (code S) b ≤ (band b x 43 ∩ S).card := by
  let f := fun s => (band b s 43 ∩ S).card
  have hf : ∀ s, f s ≤ 43 := fun s =>
    (card_le_card inter_subset_left).trans (band_card hb (by decide : 43 ≤ 443) s).le
  unfold low
  rw [hits_code S hb hl]
  exact probe_le hf (probe_le hf (probe_le hf (probe_le hf
    (fun _ => Nat.zero_le _) (by decide)) (by decide)) (by decide)) (by decide) x

end Grid443
