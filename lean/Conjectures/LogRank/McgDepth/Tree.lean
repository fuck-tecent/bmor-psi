import Mathlib

namespace MCdepth
open Finset
variable {n : ℕ}
inductive Tree (n : ℕ) where
  | leaf (v : ℝ)
  | fork (Q : Finset (Fin n)) (no yes : Tree n)

namespace Tree
abbrev S (n : ℕ) := Finset (Fin n)
def ask : Tree n → S n
  | leaf _ => ∅
  | fork Q _ _ => Q
def output : Tree n → ℝ
  | leaf v => v
  | fork _ _ _ => 0
def next (b : Bool) : Tree n → Tree n
  | leaf v => leaf v
  | fork _ l r => if b then r else l
def child (X : S n) (t : Tree n) := next (decide (ask t ⊆ X)) t
def node (t : Tree n) (v : ℕ) : Tree n :=
  if h : v < 2 then t else next (decide (v % 2 = 1)) (node t (v/2))
termination_by v
decreasing_by omega

def step (t : Tree n) (X : S n) (v : ℕ) :=
  2*v + (if ask (node t v) ⊆ X then 1 else 0)

theorem run (t : Tree n) (X : S n) (d : ℕ) :
    0 < (step t X)^[d] 1 ∧
    node t ((step t X)^[d] 1) = (child X)^[d] t := by
  induction d with
  | zero => simp [node]
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (child X)]
    generalize (step t X)^[d] 1 = v at *
    obtain ⟨hv,he⟩ := ih
    rw [← he, step, child]
    split_ifs with h
    · rw [node,dite_eq_right (by omega),show (2*v+1) % 2=1 by omega,
        show (2*v+1)/2=v by omega]
      simp [h]
    · rw [node,dite_eq_right (by omega),show (2*v+0) % 2=0 by omega,
        show (2*v+0)/2=v by omega]
      simp [h];omega

def Can (f : S n → ℝ) (P : S n → Prop) (d : ℕ) :=
  ∃ t : Tree n, ∀ X, P X → f X = output ((child X)^[d] t)

variable {f : S n → ℝ} {P Q : S n → Prop} {d : ℕ}
theorem constant (v : ℝ) (h : ∀ X, P X → f X = v) : Can f P d := by
  refine ⟨leaf v,fun X hx => ?_⟩
  rw [Function.iterate_fixed (show child X (leaf v) = leaf v from rfl), h X hx]
  rfl

theorem Can.mono (h : Can f P d) (e : ∀ X, Q X → P X) : Can f Q d :=
  h.imp fun _ ht X hx => ht X (e X hx)

theorem branch (A : S n)
    (h₀ : Can f (fun X => P X ∧ ¬ A ⊆ X) d)
    (h₁ : Can f (fun X => P X ∧ A ⊆ X) d) : Can f P (d+1) := by
  obtain ⟨l,hl⟩ := h₀
  obtain ⟨r,hr⟩ := h₁
  refine ⟨fork A l r,fun X hx => ?_⟩
  rw [Function.iterate_succ_apply]
  by_cases h : A ⊆ X
  · simpa [child,ask,next,h] using hr X ⟨hx,h⟩
  · simpa [child,ask,next,h] using hl X ⟨hx,h⟩

theorem Can.pad (h : Can f P d) : Can f P (d+1) :=
  branch ∅ (h.mono fun _ hx => hx.1) (h.mono fun _ hx => hx.1)

theorem binary (Y : ℕ → S n) (l r k : ℕ) (h : l ≤ r) (e : r ≤ l + 2^k)
    (each : ∀ i, l ≤ i → i < r →
      Can f (fun X => P X ∧ Y i ⊆ X ∧ ¬ Y (i+1) ⊆ X) d) :
    Can f (fun X => P X ∧ Y l ⊆ X ∧ ¬ Y r ⊆ X) (d+k) := by
  induction k generalizing l r with
  | zero =>
    simp at e
    by_cases hl : l = r
    · subst r
      exact constant 0 fun _ hx => (hx.2.2 hx.2.1).elim
    · have : r = l+1 := by omega
      subst r
      exact each l le_rfl (by omega)
  | succ k ih =>
    rw [pow_succ] at e
    let m := min r (l + 2^k)
    have hm : l ≤ m ∧ m ≤ r ∧ m ≤ l+2^k ∧ r ≤ m+2^k := by unfold m;omega
    apply branch (Y m)
    · exact (ih l m hm.1 hm.2.2.1 fun i hi hi' => each i hi (by omega)).mono
        fun _ hx => ⟨hx.1.1,hx.1.2.1,hx.2⟩
    · exact (ih m r hm.2.1 hm.2.2.2 fun i hi hi' => each i (by omega) hi').mono
        fun _ hx => ⟨hx.1.1,hx.2,hx.1.2.2⟩
end Tree
end MCdepth
