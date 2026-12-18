import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Sizes

namespace Rev23
open Finset

def gate (s a b z l x y h : ℕ) : Bool :=
  let t := delta s a b z
  if t ≤ 0 then true else
  if delta s l a x * delta s l b y ≤ (l : ℤ)*(s-l : ℕ)*t then true else
  decide (0 ≤ delta l x y h ∨ 0 ≤ delta (s-l) (a-x) (b-y) (z-h))

theorem forbid {s a b z l r x y u v h w : ℕ}
    (hs : l+r=s) (ha : x+u=a) (hb : y+v=b) (hz : h+w=z)
    (g : gate s a b z l x y h = true)
    (t : 0 < delta s a b z)
    (p : delta l x y h < 0) (q : delta r u v w < 0) : False := by
  subst s a b z
  have pos : 0 < (l:ℤ)+r := by
    by_contra! hle
    have hzero : l+r=0 := by omega
    rw [hzero] at t
    simp only [delta,Nat.cast_zero,zero_mul] at t
    have hh : 0 ≤ (↑(x+u) : ℤ)*↑(y+v) := by positivity
    omega
  have identity :
      delta (l+r) l (x+u) x * delta (l+r) l (y+v) y =
      (l:ℤ)*r*delta (l+r) (x+u) (y+v) (h+w) -
        (l+r)*((r:ℤ)*delta l x y h+(l:ℤ)*delta r u v w) := by
    unfold delta
    push_cast
    ring
  have hn : (r:ℤ)*delta l x y h+(l:ℤ)*delta r u v w < 0 := by
    rcases (Nat.zero_le r).eq_or_lt with he|he
    · subst r
      simp only [Nat.cast_zero,zero_mul,zero_add,add_zero] at pos ⊢
      exact mul_neg_of_pos_of_neg pos q
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by exact_mod_cast he) p)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) q.le)
  have hbig := mul_neg_of_pos_of_neg pos hn
  simp only [gate, Nat.add_sub_cancel_left,not_le.mpr t,ite_false,
    identity] at g
  split at g
  · omega
  · simp only [decide_eq_true_eq] at g
    omega
end Rev23
