import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Computability.Ackermann
import Mathlib.Tactic.Linarith

namespace Conjectures.JoshiAbc.FaltingsAckermannBounds

namespace InitialFunction

def step (x : ℕ) : ℕ := (x + 2) ^ (x + 2)

private theorem sq_le_step (t : ℕ) : (t + 2) ^ 2 ≤ step t :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem le_step (t : ℕ) : t ≤ step t := by
  apply le_trans _ (sq_le_step t)
  have h : (t + 2)^1 ≤ (t + 2)^2 := Nat.pow_le_pow_right (by omega) (by decide)
  simp only [pow_one] at h
  omega

private theorem levelMono (t : ℕ) : Monotone (fun i : ℕ => step^[i] t) := by
  apply monotone_nat_of_le_succ
  intro i
  change step^[i] t ≤ step^[i + 1] t
  rw [Function.iterate_succ_apply']
  exact le_step _

private theorem sum_le_step {x y t : ℕ} (hx : x ≤ t) (hy : y ≤ t) :
    x + y ≤ step t := by
  apply le_trans _ (sq_le_step t)
  have h := Nat.mul_le_mul_left (t + 2) (show 2 ≤ t + 2 by omega)
  rw [pow_two]
  omega

private theorem mul_le_step {x y t : ℕ} (hx : x ≤ t) (hy : y ≤ t) :
    x * y ≤ step t :=
  (Nat.mul_le_mul (show x ≤ t + 2 by omega) (show y ≤ t + 2 by omega)).trans
    (by simpa only [pow_two] using sq_le_step t)

private theorem pow_le_step {x y t : ℕ} (hx : x ≤ t) (hy : y ≤ t) :
    x ^ y ≤ step t :=
  (Nat.pow_le_pow_left (show x ≤ t + 2 by omega) y).trans
    (Nat.pow_le_pow_right (by omega) (show y ≤ t + 2 by omega))

/-- A bound uniform over all initial inputs below the current level. -/
private structure Bound (f : ℕ → ℕ) (i : ℕ) : Prop where
  le : ∀ t, 100000 ≤ t → ∀ k, k ≤ t → f k ≤ step^[i] t

private theorem idB : Bound (fun x => x) 0 := by
  constructor
  intro t _ k hk
  exact hk

private theorem constB (c : ℕ) (h : c ≤ 100000) : Bound (fun _ => c) 0 := by
  constructor
  intro t ht k _
  exact h.trans ht

private theorem binaryB {op : ℕ → ℕ → ℕ} {f g : ℕ → ℕ} {i j : ℕ}
    (h : ∀ {x y t}, x ≤ t → y ≤ t → op x y ≤ step t)
    (hf : Bound f i) (hg : Bound g j) :
    Bound (fun k => op (f k) (g k)) (max i j + 1) := by
  constructor
  intro t ht k hk
  rw [Function.iterate_succ_apply']
  exact h ((hf.le t ht k hk).trans (levelMono t (le_max_left i j)))
    ((hg.le t ht k hk).trans (levelMono t (le_max_right i j)))

private theorem compB {f g : ℕ → ℕ} {i j : ℕ} (hf : Bound f i) (hg : Bound g j) :
    Bound (fun k => f (g k)) (i + j) := by
  constructor
  intro t ht k hk
  rw [Function.iterate_add_apply]
  exact hf.le _ (ht.trans (levelMono t (Nat.zero_le j))) _ (hg.le t ht k hk)

private theorem sumB {f : ℕ → ℕ} {i : ℕ} (hf : Bound f i) :
    Bound (fun k => ∑ j ∈ Finset.range (k + 1), f j) (i + 2) := by
  constructor
  intro t ht k hk
  have hn : k + 1 ≤ step^[i + 1] t :=
    (sum_le_step hk (show 1 ≤ t by omega)).trans (levelMono t (show 1 ≤ i + 1 by omega))
  calc
    _ ≤ ∑ _j ∈ Finset.range (k + 1), step^[i] t := by
      apply Finset.sum_le_sum
      intro j hj
      exact hf.le _ ht _ (by have := Finset.mem_range.mp hj; omega)
    _ = (k + 1) * step^[i] t := by simp
    _ ≤ step (step^[i + 1] t) :=
      mul_le_step hn (levelMono t (Nat.le_succ i))
    _ = _ := (Function.iterate_succ_apply' step (i + 1) t).symm


def D : ℕ → ℕ := fun (k : ℕ) =>
  let b := k ^ 2;
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1);
  let Ab := 4 * k * (5 + (b + 2) * E + 2 * b);
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * k ^ 2);
  let Y := 7 * k * H * b * E ^ 3 * Ab ^ 2;
  100 * b * k * E ^ 3 * Ab * Y ^ (2 * b) + 100

private theorem hD : Bound D 17 := by
  let b (k : ℕ) : ℕ := k ^ 2
  have hb : Bound b 1 :=
    (binaryB pow_le_step idB (constB 2 (by decide)))
  let E (k : ℕ) : ℕ := 100 * ((b k) + 1) * k * (10 ^ 4 * (b k) ^ 2 * (2 * (b k)) ^ (b k) * k + 1)
  have hE : Bound E 7 :=
    (binaryB mul_le_step (binaryB mul_le_step (binaryB mul_le_step (constB 100 (by decide)) (binaryB
      sum_le_step hb (constB 1 (by decide)))) idB) (binaryB sum_le_step (binaryB mul_le_step (binaryB
      mul_le_step (binaryB mul_le_step (binaryB pow_le_step (constB 10 (by decide)) (constB 4 (by decide)))
      (binaryB pow_le_step hb (constB 2 (by decide)))) (binaryB pow_le_step (binaryB mul_le_step (constB 2
      (by decide)) hb) hb)) idB) (constB 1 (by decide))))
  let Ab (k : ℕ) : ℕ := 4 * k * (5 + ((b k) + 2) * (E k) + 2 * (b k))
  have hAb : Bound Ab 11 :=
    (binaryB mul_le_step (binaryB mul_le_step (constB 4 (by decide)) idB) (binaryB sum_le_step (binaryB
      sum_le_step (constB 5 (by decide)) (binaryB mul_le_step (binaryB sum_le_step hb (constB 2 (by
      decide))) hE)) (binaryB mul_le_step (constB 2 (by decide)) hb)))
  let H (k : ℕ) : ℕ := (3 ^ (25 + (b k)) * (E k) ^ ((b k) + 2)) ^ (8 * k ^ 2)
  have hH : Bound H 10 :=
    (binaryB pow_le_step (binaryB mul_le_step (binaryB pow_le_step (constB 3 (by decide)) (binaryB
      sum_le_step (constB 25 (by decide)) hb)) (binaryB pow_le_step hE (binaryB sum_le_step hb (constB 2 (by
      decide))))) (binaryB mul_le_step (constB 8 (by decide)) (binaryB pow_le_step idB (constB 2 (by
      decide)))))
  let Y (k : ℕ) : ℕ := 7 * k * (H k) * (b k) * (E k) ^ 3 * (Ab k) ^ 2
  have hY : Bound Y 14 :=
    (binaryB mul_le_step (binaryB mul_le_step (binaryB mul_le_step (binaryB mul_le_step (binaryB mul_le_step
      (constB 7 (by decide)) idB) hH) hb) (binaryB pow_le_step hE (constB 3 (by decide)))) (binaryB
      pow_le_step hAb (constB 2 (by decide))))
  exact (binaryB sum_le_step (binaryB mul_le_step (binaryB mul_le_step (binaryB mul_le_step (binaryB
    mul_le_step (binaryB mul_le_step (constB 100 (by decide)) hb) idB) (binaryB pow_le_step hE (constB 3 (by
    decide)))) hAb) (binaryB pow_le_step hY (binaryB mul_le_step (constB 2 (by decide)) hb))) (constB 100
    (by decide)))

def P : ℕ → ℕ := fun (m : ℕ) => 2 ^ 2 ^ (100000 * m + 100000)

private theorem hP : Bound P 4 := by
  exact (binaryB pow_le_step (constB 2 (by decide)) (binaryB pow_le_step (constB 2 (by decide)) (binaryB
    sum_le_step (binaryB mul_le_step (constB 100000 (by decide)) idB) (constB 100000 (by decide)))))

def C : ℕ → ℕ := fun (k : ℕ) =>
  let t := 1000 * k ^ 8;
  let s := 2 ^ 2 ^ 2 ^ (t + 4);
  (10 ^ 4 * k ^ 8 * ((P (2 * s * D (20 * s ^ 4)) + 1) * s + 1)) ^ 2

private theorem hC : Bound C 35 := by
  let t (k : ℕ) : ℕ := 1000 * k ^ 8
  have ht : Bound t 2 :=
    (binaryB mul_le_step (constB 1000 (by decide)) (binaryB pow_le_step idB (constB 8 (by decide))))
  let s (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ ((t k) + 4)
  have hs : Bound s 6 :=
    (binaryB pow_le_step (constB 2 (by decide)) (binaryB pow_le_step (constB 2 (by decide)) (binaryB
      pow_le_step (constB 2 (by decide)) (binaryB sum_le_step ht (constB 4 (by decide))))))
  exact (binaryB pow_le_step (binaryB mul_le_step (binaryB mul_le_step (binaryB pow_le_step (constB 10 (by
    decide)) (constB 4 (by decide))) (binaryB pow_le_step idB (constB 8 (by decide)))) (binaryB sum_le_step
    (binaryB mul_le_step (binaryB sum_le_step (compB hP (binaryB mul_le_step (binaryB mul_le_step (constB 2
    (by decide)) hs) (compB hD (binaryB mul_le_step (constB 20 (by decide)) (binaryB pow_le_step hs (constB
    4 (by decide))))))) (constB 1 (by decide))) hs) (constB 1 (by decide)))) (constB 2 (by decide)))

def S : ℕ → ℕ := fun (k : ℕ) => 32 * (k + 1) ^ 2 * (128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 5 + 16 * (k + 1) ^ 3)

private theorem hS : Bound S 7 := by
  exact (binaryB mul_le_step (binaryB mul_le_step (constB 32 (by decide)) (binaryB pow_le_step (binaryB
    sum_le_step idB (constB 1 (by decide))) (constB 2 (by decide)))) (binaryB sum_le_step (binaryB
    sum_le_step (binaryB mul_le_step (binaryB mul_le_step (constB 128 (by decide)) (binaryB pow_le_step
    (binaryB sum_le_step idB (constB 2 (by decide))) (constB 2 (by decide)))) (binaryB pow_le_step (binaryB
    sum_le_step idB (constB 2 (by decide))) (constB 5 (by decide)))) (binaryB mul_le_step (constB 16 (by
    decide)) (binaryB pow_le_step (binaryB sum_le_step idB (constB 2 (by decide))) (constB 5 (by decide)))))
    (binaryB mul_le_step (constB 16 (by decide)) (binaryB pow_le_step (binaryB sum_le_step idB (constB 1 (by
    decide))) (constB 3 (by decide))))))

def base : ℕ → ℕ := fun k => (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (C (S j) + 1) * (S j + 1)

private theorem base_bound : Bound base 47 :=
  binaryB sum_le_step
    (binaryB pow_le_step (binaryB sum_le_step idB (constB 2 (by decide))) (binaryB sum_le_step idB (constB 2
      (by decide))))
    (sumB (binaryB mul_le_step (binaryB sum_le_step (compB hC (compB hS idB)) (constB 1 (by decide)))
      (binaryB sum_le_step (compB hS idB) (constB 1 (by decide)))))

theorem base_le (k : ℕ) : base k ≤ step^[1000] (max k 100000) :=
  (base_bound.le _ (le_max_right _ _) k (le_max_left _ _)).trans
    (levelMono _ (show 47 ≤ 1000 by decide))

end InitialFunction

namespace ElementaryGrowth

private theorem square_le_three (x : ℕ) : (x + 2)^2 ≤ ack 3 x := by
  induction x with
  | zero => rw [ack_three]; decide
  | succ x ih =>
    rw [show ack 3 (x + 1) = 2 * ack 3 x + 3 from
      (ack_succ_succ 2 x).trans (ack_two _)]
    nlinarith only [ih, Nat.zero_le (x*x)]

private theorem pow_le_three (x : ℕ) : 2^x ≤ ack 3 x := by
  rw [ack_three, pow_add]
  have h : 0 < 2^x := Nat.pow_pos (by decide)
  norm_num only [Nat.reducePow]
  omega

private theorem step_le (x : ℕ) : (x+2)^(x+2) ≤ ack 3 (ack 3 x) := by
  calc
    (x+2)^(x+2) ≤ (2^(x+2))^(x+2) :=
      Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self)) _
    _ = 2^((x+2)^2) := by rw [← pow_mul, pow_two]
    _ ≤ 2^(ack 3 x) := Nat.pow_le_pow_right (by decide) (square_le_three x)
    _ ≤ ack 3 (ack 3 x) := pow_le_three _

private theorem four_large (k : ℕ) : k + 100000 ≤ ack 4 (k+5) := by
  induction k with
  | zero =>
    have h0 : ack 4 0 = 13 := (ack_succ_zero 3).trans (by rw [ack_three]; decide)
    have h1 : 14 ≤ ack 4 1 := by
      rw [ack_succ_succ 3 0, h0, ack_three]
      decide
    calc
      0 + 100000 ≤ ack 3 14 := by rw [ack_three]; decide
      _ ≤ ack 3 (ack 4 1) := ack_mono_right 3 h1
      _ = ack 4 2 := (ack_succ_succ 3 1).symm
      _ ≤ ack 4 (0+5) := ack_mono_right 4 (by decide)
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add]
    exact Nat.succ_le_of_lt (ih.trans_lt
      (ack_strictMono_right 4 (Nat.lt_succ_self (k+5))))

private theorem tower_le (k n : ℕ) :
    (fun x : ℕ => (x+2)^(x+2))^[n] (max k 100000) ≤ ack 4 (k+5+2*n) := by
  induction n with
  | zero =>
    have h := four_large k
    simpa only [Function.iterate_zero_apply, Nat.mul_zero, Nat.add_zero] using
      (max_le (by omega : k ≤ ack 4 (k+5)) (by omega : 100000 ≤ ack 4 (k+5)))
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ ≤ ack 3 (ack 3 _) := step_le _
      _ ≤ ack 3 (ack 3 (ack 4 (k+5+2*n))) :=
        ack_mono_right 3 (ack_mono_right 3 ih)
      _ = ack 4 (k+5+2*n+1+1) := by rw [ack_succ_succ 3, ack_succ_succ 3]
      _ = _ := congrArg (ack 4) (by omega)

theorem absorb (k : ℕ) :
    (fun x : ℕ => (x+2)^(x+2))^[1000] (max k 100000) + 5 ≤
      (ack 4)^[3] (k+5) := by
  have h := four_large k
  have hin : k+5+2*1000 ≤ ack 4 (k+5) := by omega
  have hbound := (tower_le k 1000).trans (ack_mono_right 4 hin)
  have hbig := add_add_one_le_ack 4 (ack 4 (ack 4 (k+5)))
  change _ ≤ ack 4 (ack 4 (ack 4 (k+5)))
  omega

end ElementaryGrowth

namespace FaltingsIteration

private theorem threeSteps (m t : ℕ) :
    (ack m)^[3] (ack (m + 1) t) = ack (m + 1) (t + 3) := by
  change ack m (ack m (ack m (ack (m + 1) t))) = _
  rw [ack_succ_succ m (t + 2), ack_succ_succ m (t + 1), ack_succ_succ m t]

private theorem iterateBound {m : ℕ} {G : ℕ → ℕ}
    (hG : ∀ x, G x + 5 ≤ (ack m)^[3] (x + 5)) (b n : ℕ) :
    G^[n] b + 5 ≤ ack (m + 1) (b + 5 + 3 * n) := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply, Nat.mul_zero, Nat.add_zero] using
      (lt_ack_right (m + 1) (b + 5)).le
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      G (G^[n] b) + 5 ≤ (ack m)^[3] (G^[n] b + 5) := hG _
      _ ≤ (ack m)^[3] (ack (m + 1) (b + 5 + 3 * n)) := (ack_mono_right m).iterate 3 ih
      _ = ack (m + 1) (b + 5 + 3 * n + 3) := threeSteps m _
      _ = _ := by rw [Nat.mul_succ, Nat.add_assoc]

private theorem rowMargin {m : ℕ} (hm : 4 ≤ m) (b : ℕ) :
    b + 5 + 299 ≤ ack (m + 1) (b + 5) := by
  induction b with
  | zero =>
    calc
      304 ≤ ack 3 6 := by rw [ack_three]; decide
      _ ≤ ack 3 (ack 4 4) := ack_mono_right 3 (by have := add_add_one_le_ack 4 4; omega)
      _ = ack 4 5 := (ack_succ_succ 3 4).symm
      _ ≤ ack (m + 1) 5 := ack_mono_left 5 (by omega)
  | succ b ih =>
    have h := ack_strictMono_right (m + 1) (show b + 5 < b.succ + 5 by omega)
    simp only [Nat.succ_eq_add_one] at h ⊢
    omega

private theorem rowDouble {m : ℕ} (hm : 4 ≤ m) (t : ℕ) :
    2 * ack (m + 1) t ≤ ack (m + 1) (t + 1) := by
  rw [ack_succ_succ]
  have h : ack 2 (ack (m + 1) t) ≤ ack m (ack (m + 1) t) :=
    ack_mono_left (ack (m + 1) t) (show 2 ≤ m by omega)
  rw [ack_two] at h
  omega

theorem jumpBound {m : ℕ} (hm : 4 ≤ m) {G : ℕ → ℕ}
    (hG : ∀ x, G x + 5 ≤ (ack m)^[3] (x + 5)) (b : ℕ) :
    G^[G^[99] b] b + 5 ≤ (ack (m + 1))^[3] (b + 5) := by
  let t := b + 5
  let u := G^[99] b
  have countBound : u + 5 ≤ ack (m + 1) (t + 297) := iterateBound hG b 99
  have ht : t ≤ ack (m + 1) (t + 297) := by
    have := lt_ack_right (m + 1) (t + 297)
    omega
  have dbl₁ : 2 * ack (m + 1) (t + 297) ≤ ack (m + 1) (t + 298) := rowDouble hm (t + 297)
  have dbl₂ : 2 * ack (m + 1) (t + 298) ≤ ack (m + 1) (t + 299) := rowDouble hm (t + 298)
  have indexBound : t + 3 * u ≤ ack (m + 1) (t + 299) := by omega
  calc
    G^[u] b + 5 ≤ ack (m + 1) (t + 3 * u) := iterateBound hG b u
    _ ≤ ack (m + 1) (ack (m + 1) (t + 299)) := ack_mono_right _ indexBound
    _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) t)) :=
      ack_mono_right _ (ack_mono_right _ (rowMargin hm b))


def jump (g : ℕ → ℕ) (b : ℕ) : ℕ := g^[g^[99] b] b

/-- Each application of the jump raises the row of the majorant by one. -/
theorem liftRows {m : ℕ} (hm : 4 ≤ m) {g : ℕ → ℕ}
    (hg : ∀ b, g b + 5 ≤ (ack m)^[3] (b + 5)) (n : ℕ) :
    ∀ b, (jump^[n] g) b + 5 ≤ (ack (m + n))^[3] (b + 5) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply']
    exact jumpBound (m := m + n) (by omega) ih b


theorem absorbThree {m : ℕ} (hm : 4 ≤ m) (b : ℕ) :
    (ack m)^[3] (b + 5) ≤ ack (m + 1) (b + 5) := by
  have h : b + 5 ≤ ack (m + 1) (b + 2) := by
    have := add_add_one_le_ack (m + 1) (b + 2)
    omega
  exact ((ack_mono_right m).iterate 3 h).trans (threeSteps m (b + 2)).le

end FaltingsIteration

end Conjectures.JoshiAbc.FaltingsAckermannBounds

open Conjectures.JoshiAbc.FaltingsAckermannBounds

theorem Conjectures.JoshiAbc.AlpogeEffectiveFaltingsAckermannIterates : (let J := fun (G : ℕ → ℕ) (b : ℕ) => G^[G^[99] b] b;
let D := fun (k : ℕ) =>
  let b := k ^ 2;
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1);
  let Ab := 4 * k * (5 + (b + 2) * E + 2 * b);
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * k ^ 2);
  let Y := 7 * k * H * b * E ^ 3 * Ab ^ 2;
  100 * b * k * E ^ 3 * Ab * Y ^ (2 * b) + 100;
let P := fun (m : ℕ) => 2 ^ 2 ^ (100000 * m + 100000);
let C := fun (k : ℕ) =>
  let t := 1000 * k ^ 8;
  let s := 2 ^ 2 ^ 2 ^ (t + 4);
  (10 ^ 4 * k ^ 8 * ((P (2 * s * D (20 * s ^ 4)) + 1) * s + 1)) ^ 2;
let S := fun (k : ℕ) => 32 * (k + 1) ^ 2 * (128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 5 + 16 * (k + 1) ^ 3);
let V := J^[7] (fun k => (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (C (S j) + 1) * (S j + 1));
∀ j b : ℕ, J^[j] V b ≤ ack (12 + j) (b + 5)) := by
  intro J D P C S V j b
  have initial (k : ℕ) : InitialFunction.base k + 5 ≤ (ack 4)^[3] (k + 5) :=
    (Nat.add_le_add_right (InitialFunction.base_le k) 5).trans (ElementaryGrowth.absorb k)
  change (FaltingsIteration.jump^[j] (FaltingsIteration.jump^[7] InitialFunction.base)) b ≤ _
  rw [← Function.iterate_add_apply]
  have h := FaltingsIteration.liftRows (m := 4) (by decide) initial (j + 7) b
  have hfinal := FaltingsIteration.absorbThree (m := 4 + (j + 7)) (by omega) b
  rw [show 12 + j = 4 + (j + 7) + 1 by omega]
  exact (Nat.le_add_right _ 5).trans (h.trans hfinal)
