import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Base
open Finset
namespace TF

def mask (A : Finset (ZMod 401)) : ℕ := ∑ x ∈ A, 1024 ^ x.val
def fastArc (inv s : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k n => n + (1 <<< (10 * Nat.mod (inv*(s+k)) 401))) 41

private lemma fastEq (inv s n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun k r => r + (1 <<< (10 * Nat.mod (inv*(s+k)) 401))) n =
    ∑ k ∈ range n, 1024 ^ Nat.mod (inv*(s+k)) 401 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    change _ + (1 <<< _) = _
    rw [ih, Nat.shiftLeft_eq, one_mul, pow_mul]
    rfl

lemma maskArc {a : ZMod 401} (inv s : ℕ) (hi : a * (inv : ZMod 401) = 1) :
    mask (arc a s) = fastArc inv s := by
  unfold fastArc mask
  rw [fastEq]
  symm
  let g := fun k : ℕ => (↑(inv*(s+k)) : ZMod 401)
  have eq (k : ℕ) : a * g k - (s:ZMod 401) = k := by
    simp only [g, Nat.cast_mul, Nat.cast_add, ← mul_assoc, hi, one_mul, add_sub_cancel_left]
  have back (x : ZMod 401) : g (a*x-s).val = x := by
    simp only [g, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel, ← mul_assoc,
      mul_comm (inv:ZMod 401) a, hi, one_mul]
  refine sum_bij (fun k _ => g k) ?_ ?_ ?_ ?_
  · intro k hk
    have kl := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_univ _, by rw [eq,ZMod.val_natCast_of_lt (by omega)]; exact kl⟩
  · intro k hk l hl e
    have kle := mem_range.mp hk
    have lle := mem_range.mp hl
    have ee := congrArg (fun x => (a*x-s).val) e
    rw [eq,eq,ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at ee
    exact ee
  · intro x hx
    exact ⟨_,mem_range.mpr (mem_filter.mp hx).2,back x⟩
  · intro k _
    rw [show (g k).val = _ from ZMod.val_natCast 401 _]
    rfl

lemma cardMask (A : Finset (ZMod 401)) : A.card = Nat.mod (mask A) 1023 := by
  have eq : (mask A : ZMod 1023) = A.card := by
    unfold mask
    push_cast
    rw [show (1024:ZMod 1023) = 1 by decide +kernel]
    simp
  have le := card_le_univ A
  rw [ZMod.card] at le
  have h := congrArg ZMod.val eq
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at h
  exact h.symm

end TF
