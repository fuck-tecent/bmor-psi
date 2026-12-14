import Conjectures.Goldbach.Ogp13DominantTail.OgModel

namespace OG
open Finset
noncomputable section

def cap (K : ℕ) := K + AP.period K + AP.period K * bound K
def idx (K r n : ℕ) := K+r+AP.period K*n
def sub (u : ℕ → ℂ) (K r n : ℕ) := u (idx K r n)

def Pre (x : Input) (α : ℝ) (u : ℕ → ℂ) : Prop :=
  let (P,l,r,d,c,v) := x
  let k := c.length
  Root P l r d α ∧
    (∀ i < k, (d : ℂ)*u i = val α (v.getD i [])) ∧
    (∀ n < cap (width P c) - k, (d : ℂ)*u (n+k) =
      ∑ i ∈ range k, val α (c.getD i []) * u (n+i))

def Match (mode M K : ℕ) (u : ℕ → ℂ) : Prop :=
  if mode = 2 then ∃ r < AP.period K, Witness mode M K (sub u K r)
  else ∀ r < AP.period K, Witness mode M K (sub u K r)

def Has (mode M : ℕ) (x : Input) : Prop :=
  let (P,_,_,_,c,_) := x
  ∃ (α : ℝ) (u : ℕ → ℂ), Pre x α u ∧ Match mode M (width P c) u

theorem le_cap (P : List ℤ) (c : Data) : c.length ≤ cap (width P c) := by
  have : c.length ≤ width P c := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold cap
  omega

theorem idx_lt {K r n : ℕ} (hr : r < AP.period K) (hn : n < bound K) :
    idx K r n < cap K :=
  Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_left hr _) (Nat.mul_le_mul_left _ hn.le)
