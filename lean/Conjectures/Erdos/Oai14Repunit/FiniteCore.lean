import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Primality.Lucas

namespace RepunitProof
namespace Check

open Mathlib.Tactic.Primality

def Factors (fs : List (ℕ × ℕ)) : Prop := ∀ f ∈ fs, f.1.Prime

theorem nilP : Factors [] := by simp [Factors]

theorem addP {p : ℕ} (e : ℕ) (hp : p.Prime) {fs : List (ℕ × ℕ)} (h : Factors fs) :
    Factors ((p,e) :: fs) :=
  List.forall_mem_cons.mpr ⟨hp, h⟩

theorem certify (p a : ℕ) {fs : List (ℕ × ℕ)} (h : Factors fs)
    (ok : lucasCheck p a fs = true) : p.Prime :=
  prime_of_lucasCheck h ok

def pack {p : ℕ} (hp : p.Prime) : {q : ℕ // q.Prime} := ⟨p, hp⟩

def rep (x n : ℕ) := ∑ j ∈ Finset.range n, x ^ j

def Good (x n : ℕ) : Prop :=
  ¬ (∀ p : ℕ, p.Prime → p ∣ rep x n → p^3 ∣ rep x n)

def hit (x n p : ℕ) : Bool :=
  let r := (x^n-1)/(x-1)
  r % p == 0 && r % (p^3) != 0

theorem hit_good {x n p : ℕ} (hx : 2 ≤ x) (hp : p.Prime)
    (h : hit x n p = true) : Good x n := by
  have he : (x^n - 1)/(x-1) = rep x n := by
    rw [← geom_sum_mul_of_one_le (by omega : 1 ≤ x) n]
    exact Nat.mul_div_cancel _ (by omega)
  simp only [hit, he, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  intro hf
  exact h.2 (Nat.dvd_iff_mod_eq_zero.mp (hf p hp (Nat.dvd_iff_mod_eq_zero.mpr h.1)))

def scan (n : ℕ) (r : ℕ) : ℕ → List {q : ℕ // q.Prime} → Bool
  | l, [] => l == r
  | l, p :: ps => hit l n p.val && scan n r (l+1) ps

def Row (n l r : ℕ) : Prop :=
  ∀ x, 2 ≤ x → l ≤ x → x < r → Good x n

theorem of_scan (n l r : ℕ) (ps : List {q : ℕ // q.Prime})
    (h : scan n r l ps = true) : Row n l r := by
  induction ps generalizing l with
  | nil =>
    simp only [scan, beq_iff_eq] at h
    intro x hx hl hr
    omega
  | cons p ps ih =>
    simp only [scan, Bool.and_eq_true] at h
    intro x hx hl hr
    rcases hl.eq_or_lt with rfl | hlt
    · exact hit_good hx p.property h.1
    · exact ih (l+1) h.2 x hx hlt hr

theorem joinRow {n l m r : ℕ} (a : Row n l m) (b : Row n m r) : Row n l r := by
  intro x hx hl hr
  rcases lt_or_ge x m with h | h
  · exact a x hx hl h
  · exact b x hx h hr

def Span (k : ℕ) : Prop :=
  ∀ x n : ℕ, 2 ≤ x → k ≤ n → x^(n-6) < 2^67 → Good x n

theorem endSpan : Span 73 := by
  intro x n hx hn hb
  exact (not_le.mpr hb ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 67 ≤ n-6 by omega)).trans (Nat.pow_le_pow_left hx _))).elim

theorem addSpan {k r : ℕ} (row : Row k 2 r) (he : 2^67 ≤ r^(k-6))
    (more : Span (k+1)) : Span k := by
  intro x n hx hn hb
  rcases hn.eq_or_lt with rfl | hlt
  · exact row x hx hx (lt_of_not_ge (fun h => not_le.mpr hb
      (he.trans (Nat.pow_le_pow_left h _))))
  · exact more x n hx hlt hb

end Check
end RepunitProof
