import Conjectures.Erdos.P1186.M03
import Conjectures.Erdos.P1186.M21
import Mathlib.Algebra.BigOperators.Field

/- M05A: PART 1 OF M05 FIRST-SLAB CERTIFICATE (1/5 <= M <= 3/10, SPLIT FOR POLICY V3.2 <= 128 KIB/FILE).
   UPSTREAM CREDITS, FULL APACHE-2.0, MIT, CC BY 4.0, AND NOTICES IN CONJECTURES/ERDOS/P1186.LEAN. -/

/- M05: R1.H1.R1.H2 FIRST-SLAB CERTIFICATE (1/5 <= M <= 3/10, PR #35030; ADAPTS DREADPIRATECHAN/ERDOS-1186 V1.0.0 CODE APACHE-2.0 & DATA CC BY 4.0, COPYRIGHT 2026 CHANDLER SNIVELY; SPARSE DECODER JUSTUSKLOCKE-CLOUD PR #31250).
   ADAPTED FROM LEFTTOSOLVE2/OPEN-MATH-AGENTS (43b93376863504b013d32a228979b5b85199cabd), APACHE-2.0.
   MODIFIED: PER-ROW PAIR/CZ CHECKS 0..129 SPLIT INTO SIBLING MODULES M34..M38 (ASSEMBLED IN CONJECTURES.ERDOS.P1186) AND LIN_OK BATCHED INTO 26 FIVE-ROW CHECKS LIN0..LIN25 FOR BOUNDED KERNEL MEMORY.
   UPSTREAM CREDITS, FULL APACHE-2.0, MIT, CC BY 4.0, AND NOTICES IN CONJECTURES.ERDOS.P1186. -/

/-
Adapted exact middle-interval certificate from Chandler Snively v1.0.0, commit
0b0155ead09841892690b9f9c469d1ff0edaff4c. The argument is due to Carlos Toledo.
The formal adaptations are Apache-2.0, Copyright 2026 Chandler Snively.
Packed certificate data by Chandler Snively are reused under CC BY 4.0. The first-slab
transfer and sparse decoder are adapted from justusklocke-cloud, PR 31250.
-/
namespace Erdos1186Port.H2Low

/-- Sorted stored column entries. A field contains a column byte and an unsigned value. -/
structure SparseRow where
  length : Nat
  width : Nat
  word : Nat

def digit (word width index : Nat) : Nat :=
  (word >>> (width*index)) &&& ((1 <<< width)-1)

private def findColumn (row : SparseRow) (column : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      let field := digit row.word (row.width+8) mid
      let found := field &&& 255
      if column = found then field >>> 8
      else if column < found then findColumn row column fuel lo mid
      else findColumn row column fuel (mid+1) hi
    else 0

def SparseRow.entry (row : SparseRow) (column : Nat) : Nat :=
  findColumn row column row.length 0 row.length


end Erdos1186Port.H2Low

namespace Erdos1186Port.H2Ex
open Finset Erdos1186Port.Shared.Erdos1186Region2
structure Grid where
  N : ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  ai : ℕ → ℚ
  bi : ℕ → ℚ
  sgn : ℕ → ℤ
  A4 : ℕ → ℕ → ℕ
def Grid.len (G : Grid) (i : ℕ) : ℕ := G.hi i - G.lo i
def Grid.wt (G : Grid) (i : ℕ) : ℚ := (G.len i : ℚ) / 1096
noncomputable def Grid.pterm (G : Grid) (i j : ℕ) (yi yj : ℝ) : ℝ :=
  let P : ℝ := (G.wt i : ℝ) * G.wt j * yi * yj
  let Ain : ℝ := (G.A4 i j : ℝ) / (4 * 1096 ^ 2)
  let Aout : ℝ := (G.wt i : ℝ) * G.wt j - Ain
  if G.sgn i * G.sgn j = 1 then max 0 (P - Aout) else max (-Ain) (-P)
noncomputable def Grid.Lval (G : Grid) (y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range G.N, ((G.ai i : ℝ) * y i + (G.bi i : ℝ) * y i ^ 2)
    + ∑ i ∈ range G.N, ∑ j ∈ range G.N, G.pterm i j (y i) (y j)
noncomputable def Grid.mval (G : Grid) (y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range G.N, (G.wt i : ℝ) * y i
def RegionLB (G : Grid) (lo hi : ℚ) : Prop :=
  ∀ y : ℕ → ℝ, (∀ i < G.N, 0 ≤ y i ∧ y i ≤ 1) → (lo : ℝ) ≤ G.mval y →
    G.mval y ≤ hi → 0 ≤ G.Lval y
def G24 : Grid where
  N := 130
  lo := g24Endpoint
  hi := fun i => g24Endpoint (i+1)
  ai := fun i => (digit g24AlphaWord 9 (min i (129-i)) : ℚ) / 300304
  bi := fun i => (digit g24BetaWord 9 (min i (129-i)) : ℚ) / 1801824
  sgn := fun i => if g24Sign i then 1 else -1
  A4 := g24Area4
end Erdos1186Port.H2Ex

namespace Erdos1186Port.H2Night2

open Finset
def dotL : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

theorem dotL_comm : ∀ a b : List ℤ, dotL a b = dotL b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp only [dotL]
      rw [dotL_comm as bs, mul_comm]

theorem dotL_eq_sum : ∀ (a b : List ℤ) (n : ℕ), a.length ≤ n →
    dotL a b = ∑ k ∈ range n, a.getD k 0 * b.getD k 0
  | [], b, n, _ => by
      cases b <;> simp [dotL]
  | x :: as, b, n, h => by
      cases n with
      | zero => simp at h
      | succ m =>
        cases b with
        | nil => simp [dotL]
        | cons y bs =>
          have ih := dotL_eq_sum as bs m (by simpa using h)
          rw [Finset.sum_range_succ']
          simp [dotL, ih]
          ring
theorem psd_of_dom (L : ℕ) (E : ℕ → ℕ → ℝ) (hsym : ∀ i j, E i j = E j i)
    (hdom : ∀ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, |E i j| ≤ 2 * E i i) (x : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, E i j * x i * x j := by
  have key : ∀ i j, 0 ≤ E i j * x i * x j + |E i j| / 2 * (x i ^ 2 + x j ^ 2)
      - (if i = j then (E i i + |E i i|) * x i ^ 2 else 0) := by
    intro i j
    by_cases h : i = j
    · subst h
      simp
      ring_nf
      exact le_refl _
    · simp only [h, if_false, sub_zero]
      rcases abs_cases (E i j) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
        nlinarith [sq_nonneg (x i + x j), abs_nonneg (E i j)]
      · rw [h1]
        have := abs_nonneg (E i j)
        rw [h1] at this
        nlinarith [sq_nonneg (x i - x j)]
  have h1 : 0 ≤ ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (E i j * x i * x j + |E i j| / 2 * (x i ^ 2 + x j ^ 2)
      - (if i = j then (E i i + |E i i|) * x i ^ 2 else 0)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => key i j

  have hA : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, |E i j| / 2 * x i ^ 2 =
      ∑ i ∈ Icc 1 L, (∑ j ∈ Icc 1 L, |E i j|) / 2 * x i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← Finset.sum_div]
  have hB : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, |E i j| / 2 * x j ^ 2 =
      ∑ i ∈ Icc 1 L, (∑ j ∈ Icc 1 L, |E i j|) / 2 * x i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← Finset.sum_div]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym]
  have hC : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (if i = j then (E i i + |E i i|) * x i ^ 2 else 0) =
      ∑ i ∈ Icc 1 L, (E i i + |E i i|) * x i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_ite_eq]
    simp [hi]
  have hsplit : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (E i j * x i * x j + |E i j| / 2 * (x i ^ 2 + x j ^ 2)
      - (if i = j then (E i i + |E i i|) * x i ^ 2 else 0)) =
      (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, E i j * x i * x j)
      + (∑ i ∈ Icc 1 L, (∑ j ∈ Icc 1 L, |E i j|) / 2 * x i ^ 2) * 2
      - ∑ i ∈ Icc 1 L, (E i i + |E i i|) * x i ^ 2 := by
    have e1 : ∀ i j, E i j * x i * x j + |E i j| / 2 * (x i ^ 2 + x j ^ 2)
        - (if i = j then (E i i + |E i i|) * x i ^ 2 else 0)
        = E i j * x i * x j + (|E i j| / 2 * x i ^ 2 + |E i j| / 2 * x j ^ 2)
          - (if i = j then (E i i + |E i i|) * x i ^ 2 else 0) := fun i j => by ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB, hC]
    ring
  rw [hsplit] at h1
  have h2 : ∑ i ∈ Icc 1 L, (∑ j ∈ Icc 1 L, |E i j|) / 2 * x i ^ 2 ≤
      ∑ i ∈ Icc 1 L, E i i * x i ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have := hdom i hi
    have hx := sq_nonneg (x i)
    nlinarith
  have h3 : 0 ≤ ∑ i ∈ Icc 1 L, (|E i i| - E i i) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [le_abs_self (E i i)]) (sq_nonneg _)
  have h4 : ∑ i ∈ Icc 1 L, (E i i + |E i i|) * x i ^ 2 =
      ∑ i ∈ Icc 1 L, E i i * x i ^ 2 + ∑ i ∈ Icc 1 L, |E i i| * x i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h5 : ∑ i ∈ Icc 1 L, (|E i i| - E i i) * x i ^ 2 =
      ∑ i ∈ Icc 1 L, |E i i| * x i ^ 2 - ∑ i ∈ Icc 1 L, E i i * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

theorem gram_nonneg (L n : ℕ) (c : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (∑ k ∈ range n, c i k * c j k) * x i * x j := by
  have e : ∀ i j, (∑ k ∈ range n, c i k * c j k) * x i * x j =
      ∑ k ∈ range n, (c i k * x i) * (c j k * x j) := by
    intro i j
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (∑ k ∈ range n, c i k * c j k) * x i * x j =
      ∑ k ∈ range n, (∑ i ∈ Icc 1 L, c i k * x i) ^ 2 := by
    simp only [e, sq, Finset.sum_mul_sum]
    calc _ = ∑ i ∈ Icc 1 L, ∑ k ∈ range n, ∑ j ∈ Icc 1 L, (c i k * x i) * (c j k * x j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [this]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

end Erdos1186Port.H2Night2
namespace Erdos1186Port.H2Ex

open Finset Erdos1186Port.H2Night2

/- ### Packed integer tables -/

/-- Signed digit `j` of the packed natural number `r` in base `2^W` (digit minus `2^(W-1)`). -/
def dec (W r j : ℕ) : ℤ := (((r / 2 ^ (W * j)) % 2 ^ W : ℕ) : ℤ) - ((2 ^ (W - 1) : ℕ) : ℤ)

/-- Entry `(i, j)` of a table given as a list of packed rows. -/
def tb (W : ℕ) (rows : List ℕ) (i j : ℕ) : ℤ := dec W (rows.getD i 0) j

/-- Entry `i` of a packed vector. -/
def vc (W : ℕ) (v : ℕ) (i : ℕ) : ℤ := dec W v i

/- ### Elementary sum lemmas -/

theorem sum_Icc_one {β : Type*} [AddCommMonoid β] (L : ℕ) (f : ℕ → β) :
    ∑ a ∈ Icc 1 L, f a = ∑ t ∈ range L, f (1 + t) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]

/- ### Quadratic polynomials in `n` variables with integer coefficients -/

/-- `c0 + Σ l_i y_i + Σ_{ij} q_ij y_i y_j`. -/
noncomputable def evq (n : ℕ) (c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) : ℝ :=
  (c0 : ℝ) + ∑ i ∈ range n, (l i : ℝ) * y i + ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)

theorem evq_add (n : ℕ) (c0 c0' : ℤ) (l l' : ℕ → ℤ) (q q' : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    evq n (c0 + c0') (fun i => l i + l' i) (fun i j => q i j + q' i j) y
      = evq n c0 l q y + evq n c0' l' q' y := by
  unfold evq
  push_cast
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem evq_neg (n : ℕ) (c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    evq n (-c0) (fun i => -l i) (fun i j => -q i j) y = -evq n c0 l q y := by
  unfold evq
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem evq_smul (n : ℕ) (u c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    (u : ℝ) * evq n c0 l q y = evq n (u * c0) (fun i => u * l i) (fun i j => u * q i j) y := by
  unfold evq
  have h1 : (u : ℝ) * ∑ i ∈ range n, (l i : ℝ) * y i = ∑ i ∈ range n, ((u * l i : ℤ) : ℝ) * y i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have h2 : (u : ℝ) * ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, ((u * q i j : ℤ) : ℝ) * (y i * y j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [mul_add, mul_add, h1, h2]
  push_cast
  ring

/-- The quadratic part only sees `q i j + q j i`. -/
theorem sum_sym (n : ℕ) (q q' : ℕ → ℕ → ℤ) (y : ℕ → ℝ)
    (hq : ∀ i < n, ∀ j < n, q i j + q j i = q' i j + q' j i) :
    ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, (q' i j : ℝ) * (y i * y j) := by
  have e1 : ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, (q j i : ℝ) * (y i * y j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have e2 : ∑ i ∈ range n, ∑ j ∈ range n, (q' i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, (q' j i : ℝ) * (y i * y j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have e3 : ∑ i ∈ range n, ∑ j ∈ range n, ((q i j : ℝ) + (q j i : ℝ)) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, ((q' i j : ℝ) + (q' j i : ℝ)) * (y i * y j) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have := hq i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    have : ((q i j : ℝ) + (q j i : ℝ)) = ((q' i j : ℝ) + (q' j i : ℝ)) := by exact_mod_cast this
    rw [this]
  simp only [add_mul, Finset.sum_add_distrib] at e3
  linarith

theorem evq_congr (n : ℕ) (c0 c0' : ℤ) (l l' : ℕ → ℤ) (q q' : ℕ → ℕ → ℤ) (y : ℕ → ℝ)
    (h0 : c0 = c0') (hl : ∀ i < n, l i = l' i) (hq : ∀ i < n, ∀ j < n, q i j + q j i = q' i j + q' j i) :
    evq n c0 l q y = evq n c0' l' q' y := by
  unfold evq
  rw [h0, sum_sym n q q' y hq]
  have : ∑ i ∈ range n, (l i : ℝ) * y i = ∑ i ∈ range n, (l' i : ℝ) * y i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hl i (Finset.mem_range.mp hi)]
  rw [this]

/-- sum over `Icc 1 (n+1)` = first term + the rest shifted by two. -/
theorem sum_Icc_split {β : Type*} [AddCommMonoid β] (n : ℕ) (F : ℕ → β) :
    ∑ a ∈ Icc 1 (n + 1), F a = F 1 + ∑ i ∈ range n, F (i + 2) := by
  rw [sum_Icc_one, Finset.sum_range_succ', add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show 1 + (i + 1) = i + 2 by omega]

/-- Gram expansion: indices `1` (the constant) and `i + 2` (the variable `y i`). -/
theorem gram_ev (n : ℕ) (M : ℕ → ℕ → ℤ) (x y : ℕ → ℝ) (h1 : x 1 = 1) (h2 : ∀ i, x (i + 2) = y i) :
    ∑ a ∈ Icc 1 (n + 1), ∑ b ∈ Icc 1 (n + 1), (M a b : ℝ) * x a * x b =
      evq n (M 1 1) (fun i => M 1 (i + 2) + M (i + 2) 1) (fun i j => M (i + 2) (j + 2)) y := by
  have hs : ∀ a : ℕ, ∑ b ∈ Icc 1 (n + 1), (M a b : ℝ) * x a * x b
      = (M a 1 : ℝ) * x a * x 1 + ∑ j ∈ range n, (M a (j + 2) : ℝ) * x a * x (j + 2) :=
    fun a => sum_Icc_split n (fun b => (M a b : ℝ) * x a * x b)
  simp only [hs]
  rw [sum_Icc_split n (fun a => (M a 1 : ℝ) * x a * x 1 + ∑ j ∈ range n, (M a (j + 2) : ℝ) * x a * x (j + 2))]
  simp only [h1, h2]
  unfold evq
  push_cast
  simp only [Finset.sum_add_distrib, add_mul, mul_one, mul_assoc]
  ring

/- ### The exact pair counts -/

def Qn : ℤ := 1099511627776
def Dz : ℤ := Qn * 360364800

def A4v (G : Grid) (i j : ℕ) : ℕ := G.A4 i j
theorem A4v_eq (G : Grid) (i j : ℕ) : A4v G i j = G.A4 i j := rfl

def sgnP (G : Grid) (i j : ℕ) : ℤ := if G.sgn i * G.sgn j = 1 then 1 else -1

/-- integer coefficient of `y_i y_j`:  `300 (Q - θ) len_i len_j`. -/
def Kp (G : Grid) (θ : ℤ) (i j : ℕ) : ℤ := 300 * (Qn - θ) * (G.len i : ℤ) * (G.len j : ℤ)

/-- integer constant of the pair bound. -/
def cp (G : Grid) (θ : ℤ) (i j : ℕ) : ℤ :=
  if G.sgn i * G.sgn j = 1 then 75 * (Qn - θ) * (4 * (G.len i : ℤ) * (G.len j : ℤ) - (A4v G i j : ℤ))
  else 75 * θ * (A4v G i j : ℤ)

theorem pterm_scaled (G : Grid) (i j : ℕ) (θ : ℤ) (h0 : 0 ≤ θ) (h1 : θ ≤ Qn) (yi yj : ℝ) :
    ((sgnP G i j * Kp G θ i j : ℤ) : ℝ) * (yi * yj) - (cp G θ i j : ℝ)
      ≤ (Dz : ℝ) * G.pterm i j yi yj := by
  have hA := A4v_eq G i j
  unfold Grid.pterm sgnP Kp cp Grid.wt
  rw [hA]
  simp only [Qn, Dz] at *
  have hθ0 : (0 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast h0
  have hθ1 : (θ : ℝ) ≤ 1099511627776 := by exact_mod_cast h1
  push_cast
  set a : ℝ := (G.len i : ℝ) with ha
  set b : ℝ := (G.len j : ℝ) with hb
  set A : ℝ := (G.A4 i j : ℝ) with hAd
  by_cases hs : G.sgn i * G.sgn j = 1
  · simp only [hs, if_true]
    set u : ℝ := a / 1096 * (b / 1096) * yi * yj - (a / 1096 * (b / 1096) - A / (4 * 1096 ^ 2)) with hu
    have hm1 : u ≤ max 0 u := le_max_right _ _
    have hm2 : 0 ≤ max 0 u := le_max_left _ _
    have key : (1099511627776 * 360364800 : ℝ) * ((1 - (θ : ℝ) / 1099511627776) * u)
        = 1 * (300 * (1099511627776 - (θ : ℝ)) * a * b) * (yi * yj)
          - 75 * (1099511627776 - (θ : ℝ)) * (4 * a * b - A) := by
      rw [hu]
      field_simp
      ring
    have hq : 0 ≤ 1 - (θ : ℝ) / 1099511627776 := by
      rw [sub_nonneg, div_le_one (by norm_num)]; exact hθ1
    have ht : 0 ≤ (θ : ℝ) / 1099511627776 := by positivity
    have hle : (1 - (θ : ℝ) / 1099511627776) * u ≤ max 0 u := by
      nlinarith [mul_nonneg hq (sub_nonneg.mpr hm1), mul_nonneg ht hm2]
    have hD : (0 : ℝ) ≤ 1099511627776 * 360364800 := by norm_num
    have hh := mul_le_mul_of_nonneg_left hle hD
    rw [← key]
    linarith
  · simp only [hs, if_false]
    set P : ℝ := a / 1096 * (b / 1096) * yi * yj with hP
    set Ain : ℝ := A / (4 * 1096 ^ 2) with hAin
    have hm1 : -Ain ≤ max (-Ain) (-P) := le_max_left _ _
    have hm2 : -P ≤ max (-Ain) (-P) := le_max_right _ _
    have key : (1099511627776 * 360364800 : ℝ) * ((θ : ℝ) / 1099511627776 * (-Ain)
          + (1 - (θ : ℝ) / 1099511627776) * (-P))
        = (-1 * (300 * (1099511627776 - (θ : ℝ)) * a * b)) * (yi * yj) - 75 * (θ : ℝ) * A := by
      rw [hP, hAin]
      field_simp
      ring
    have hq : 0 ≤ 1 - (θ : ℝ) / 1099511627776 := by
      rw [sub_nonneg, div_le_one (by norm_num)]; exact hθ1
    have ht : 0 ≤ (θ : ℝ) / 1099511627776 := by positivity
    have hle : (θ : ℝ) / 1099511627776 * (-Ain) + (1 - (θ : ℝ) / 1099511627776) * (-P)
        ≤ max (-Ain) (-P) := by
      nlinarith [mul_nonneg ht (sub_nonneg.mpr hm1), mul_nonneg hq (sub_nonneg.mpr hm2)]
    have hD : (0 : ℝ) ≤ 1099511627776 * 360364800 := by norm_num
    have hh := mul_le_mul_of_nonneg_left hle hD
    rw [← key]
    linarith

end Erdos1186Port.H2Ex

namespace Erdos1186Port.H2Ex

open Finset Erdos1186Port.H2Night2

/- ### Affine functions and the double-sum expansion -/

/-- `c + Σ_k e_k y_k`. -/
noncomputable def afn (n : ℕ) (c : ℤ) (e : ℕ → ℤ) (y : ℕ → ℝ) : ℝ := (c : ℝ) + ∑ k ∈ range n, (e k : ℝ) * y k

theorem afn_mul (n : ℕ) (c d : ℤ) (e f : ℕ → ℤ) (y : ℕ → ℝ) :
    afn n c e y * afn n d f y = evq n (c * d) (fun i => c * f i + d * e i) (fun i j => e i * f j) y := by
  unfold afn evq
  have h1 : ∑ i ∈ range n, (((c * f i + d * e i : ℤ) : ℝ)) * y i
      = (c : ℝ) * ∑ i ∈ range n, (f i : ℝ) * y i + (d : ℝ) * ∑ i ∈ range n, (e i : ℝ) * y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have h2 : (∑ i ∈ range n, (e i : ℝ) * y i) * ∑ j ∈ range n, (f j : ℝ) * y j
      = ∑ i ∈ range n, ∑ j ∈ range n, ((e i * f j : ℤ) : ℝ) * (y i * y j) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [h1, ← h2]
  push_cast
  ring

theorem sum2_aff (n : ℕ) (u t u' t' : ℤ) (C : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, (C i j : ℝ) * (((u : ℝ) + t * y i) * ((u' : ℝ) + t' * y j))
      = evq n (u * u' * ∑ i ∈ range n, ∑ j ∈ range n, C i j)
          (fun a => u * t' * (∑ i ∈ range n, C i a) + t * u' * (∑ j ∈ range n, C a j))
          (fun i j => t * t' * C i j) y := by
  unfold evq
  have key : ∀ i j, (C i j : ℝ) * (((u : ℝ) + t * y i) * ((u' : ℝ) + t' * y j))
      = ((u * u' : ℤ) : ℝ) * (C i j : ℝ) + ((u * t' : ℤ) : ℝ) * (C i j : ℝ) * y j
        + ((t * u' : ℤ) : ℝ) * (C i j : ℝ) * y i + ((t * t' * C i j : ℤ) : ℝ) * (y i * y j) := by
    intro i j
    push_cast
    ring
  simp only [key, Finset.sum_add_distrib]
  have e1 : ∑ i ∈ range n, ∑ j ∈ range n, ((u * u' : ℤ) : ℝ) * (C i j : ℝ)
      = ((u * u' * ∑ i ∈ range n, ∑ j ∈ range n, C i j : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have e2 : ∑ i ∈ range n, ∑ j ∈ range n, ((u * t' : ℤ) : ℝ) * (C i j : ℝ) * y j
      = ∑ a ∈ range n, ((u * t' * ∑ i ∈ range n, C i a : ℤ) : ℝ) * y a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  have e3 : ∑ i ∈ range n, ∑ j ∈ range n, ((t * u' : ℤ) : ℝ) * (C i j : ℝ) * y i
      = ∑ a ∈ range n, ((t * u' * ∑ j ∈ range n, C a j : ℤ) : ℝ) * y a := by
    apply Finset.sum_congr rfl
    intro a _
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [e1, e2, e3]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/- ### The form side -/

/-- The form tables (already multiplied by the common factor), and the integer data of `R·m`, `R·lo`, `R·hi`. -/
structure FD where
  n : ℕ
  Yv : ℕ → ℤ
  Ov : ℕ → ℤ
  A1 : ℕ → ℤ
  A2 : ℕ → ℤ
  A3 : ℕ → ℤ
  A4 : ℕ → ℤ
  YY : ℕ → ℕ → ℤ
  OO : ℕ → ℕ → ℤ
  YO : ℕ → ℕ → ℤ
  pp : ℤ
  rr : ℤ
  ss : ℤ
  om : ℕ → ℤ
  Lo : ℤ
  Hi : ℤ

/-- `R = 20 · 1096`, `U = R²`. -/
def Rr : ℤ := 21920
def Uu : ℤ := 21920 * 21920

namespace FD

/-- The nonnegative combination of atom products (atoms `y_i`, `1 - y_i`, `m - lo`, `hi - m`). -/
noncomputable def FSr (d : FD) (m lo hi : ℝ) (y : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range d.n, ((d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i)))
  + ((d.pp : ℝ) * (m - lo) + (d.rr : ℝ) * (hi - m))
  + ∑ i ∈ range d.n, ∑ j ∈ range d.n, ((d.YY i j : ℝ) * (y i * y j)
      + (d.OO i j : ℝ) * ((1 - y i) * (1 - y j)) + (d.YO i j : ℝ) * (y i * (1 - y j)))
  + ∑ i ∈ range d.n, ((d.A1 i : ℝ) * (y i * (m - lo)) + (d.A2 i : ℝ) * ((1 - y i) * (m - lo))
      + (d.A3 i : ℝ) * (y i * (hi - m)) + (d.A4 i : ℝ) * ((1 - y i) * (hi - m)))
  + (d.ss : ℝ) * ((m - lo) * (hi - m))

/-- all multipliers are `≥ 0`. -/
structure Nonneg (d : FD) : Prop where
  Yv : ∀ i < d.n, 0 ≤ d.Yv i
  Ov : ∀ i < d.n, 0 ≤ d.Ov i
  A1 : ∀ i < d.n, 0 ≤ d.A1 i
  A2 : ∀ i < d.n, 0 ≤ d.A2 i
  A3 : ∀ i < d.n, 0 ≤ d.A3 i
  A4 : ∀ i < d.n, 0 ≤ d.A4 i
  YY : ∀ i < d.n, ∀ j < d.n, 0 ≤ d.YY i j
  OO : ∀ i < d.n, ∀ j < d.n, 0 ≤ d.OO i j
  YO : ∀ i < d.n, ∀ j < d.n, 0 ≤ d.YO i j
  pp : 0 ≤ d.pp
  rr : 0 ≤ d.rr
  ss : 0 ≤ d.ss

theorem FSr_nonneg (d : FD) (h : d.Nonneg) (m lo hi : ℝ) (y : ℕ → ℝ) (hy : ∀ i < d.n, 0 ≤ y i ∧ y i ≤ 1)
    (hl : lo ≤ m) (hh : m ≤ hi) : 0 ≤ d.FSr m lo hi y := by
  have ml : 0 ≤ m - lo := by linarith
  have hm : 0 ≤ hi - m := by linarith
  have c : ∀ z : ℤ, 0 ≤ z → (0 : ℝ) ≤ (z : ℝ) := fun z hz => by exact_mod_cast hz
  unfold FSr
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · refine Finset.sum_nonneg fun i hi' => ?_
    have hi'' := Finset.mem_range.mp hi'
    obtain ⟨h0, h1⟩ := hy i hi''
    exact add_nonneg (mul_nonneg (c _ (h.Yv i hi'')) h0) (mul_nonneg (c _ (h.Ov i hi'')) (by linarith))
  · exact add_nonneg (mul_nonneg (c _ h.pp) ml) (mul_nonneg (c _ h.rr) hm)
  · refine Finset.sum_nonneg fun i hi' => Finset.sum_nonneg fun j hj' => ?_
    have hi'' := Finset.mem_range.mp hi'
    have hj'' := Finset.mem_range.mp hj'
    obtain ⟨a0, a1⟩ := hy i hi''
    obtain ⟨b0, b1⟩ := hy j hj''
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (c _ (h.YY i hi'' j hj'')) (mul_nonneg a0 b0)
    · exact mul_nonneg (c _ (h.OO i hi'' j hj'')) (mul_nonneg (by linarith) (by linarith))
    · exact mul_nonneg (c _ (h.YO i hi'' j hj'')) (mul_nonneg a0 (by linarith))
  · refine Finset.sum_nonneg fun i hi' => ?_
    have hi'' := Finset.mem_range.mp hi'
    obtain ⟨a0, a1⟩ := hy i hi''
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact mul_nonneg (c _ (h.A1 i hi'')) (mul_nonneg a0 ml)
    · exact mul_nonneg (c _ (h.A2 i hi'')) (mul_nonneg (by linarith) ml)
    · exact mul_nonneg (c _ (h.A3 i hi'')) (mul_nonneg a0 hm)
    · exact mul_nonneg (c _ (h.A4 i hi'')) (mul_nonneg (by linarith) hm)
  · exact mul_nonneg (c _ h.ss) (mul_nonneg ml hm)

/- #### The integer coefficients of `U · FSr` -/

def u1 (d : FD) (i : ℕ) : ℤ := d.A1 i - d.A2 i
def u2 (d : FD) (i : ℕ) : ℤ := d.A3 i - d.A4 i
def u10 (d : FD) : ℤ := (∑ i ∈ range d.n, d.A2 i) + d.pp
def u20 (d : FD) : ℤ := (∑ i ∈ range d.n, d.A4 i) + d.rr

def cF (d : FD) : ℤ :=
  Uu * ((∑ i ∈ range d.n, d.Ov i) + ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.OO i j)
    + Rr * (-d.Lo * d.u10 + d.Hi * d.u20) - d.ss * d.Lo * d.Hi

def lF (d : FD) (a : ℕ) : ℤ :=
  Uu * (d.Yv a - d.Ov a - (∑ j ∈ range d.n, d.OO a j) - (∑ i ∈ range d.n, d.OO i a) + ∑ j ∈ range d.n, d.YO a j)
    + Rr * (d.om a * d.u10 - d.Lo * d.u1 a - d.om a * d.u20 + d.Hi * d.u2 a)
    + d.ss * d.om a * (d.Lo + d.Hi)

def qF (d : FD) (i j : ℕ) : ℤ :=
  Uu * (d.YY i j + d.OO i j - d.YO i j) + Rr * d.om j * (d.u1 i - d.u2 i) - d.ss * d.om i * d.om j

theorem evq_zero (n : ℕ) (y : ℕ → ℝ) : evq n 0 (fun _ => 0) (fun _ _ => 0) y = 0 := by
  simp [evq]

theorem evq_afn (n : ℕ) (c : ℤ) (e : ℕ → ℤ) (y : ℕ → ℝ) :
    afn n c e y = evq n c e (fun _ _ => 0) y := by
  simp [afn, evq]

/-- `U · FSr = evq cF lF qF`, where `R m = Σ om y`, `R lo = Lo`, `R hi = Hi`. -/
theorem FSr_evq (d : FD) (m lo hi : ℝ) (y : ℕ → ℝ)
    (hm : (Rr : ℝ) * m = ∑ k ∈ range d.n, (d.om k : ℝ) * y k)
    (hlo : (Rr : ℝ) * lo = d.Lo) (hhi : (Rr : ℝ) * hi = d.Hi) :
    (Uu : ℝ) * d.FSr m lo hi y = evq d.n d.cF d.lF d.qF y := by
  have hUR : (Uu : ℝ) = (Rr : ℝ) * (Rr : ℝ) := by norm_num [Uu, Rr]
  have hml : (Rr : ℝ) * (m - lo) = afn d.n (-d.Lo) d.om y := by
    unfold afn
    push_cast
    rw [mul_sub, hm, hlo]
    ring
  have hhm : (Rr : ℝ) * (hi - m) = afn d.n d.Hi (fun k => - d.om k) y := by
    unfold afn
    push_cast
    rw [mul_sub, hm, hhi]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  -- the four groups
  have g1 : ∑ i ∈ range d.n, ((d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i))
      = evq d.n (∑ i ∈ range d.n, d.Ov i) (fun a => d.Yv a - d.Ov a) (fun _ _ => 0) y := by
    unfold evq
    simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have : ∀ i, (d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i)
        = (d.Ov i : ℝ) + ((d.Yv i - d.Ov i : ℤ) : ℝ) * y i := by
      intro i
      push_cast
      ring
    simp only [this, Finset.sum_add_distrib]
    push_cast
    rfl
  have hGml : afn d.n d.u10 d.u1 y
      = (d.pp : ℝ) + ∑ i ∈ range d.n, ((d.A1 i : ℝ) * y i + (d.A2 i : ℝ) * (1 - y i)) := by
    unfold afn FD.u10 FD.u1
    have : ∀ i, (d.A1 i : ℝ) * y i + (d.A2 i : ℝ) * (1 - y i)
        = (d.A2 i : ℝ) + ((d.A1 i - d.A2 i : ℤ) : ℝ) * y i := by
      intro i
      push_cast
      ring
    simp only [this, Finset.sum_add_distrib]
    push_cast
    ring
  have hGhm : afn d.n d.u20 d.u2 y
      = (d.rr : ℝ) + ∑ i ∈ range d.n, ((d.A3 i : ℝ) * y i + (d.A4 i : ℝ) * (1 - y i)) := by
    unfold afn FD.u20 FD.u2
    have : ∀ i, (d.A3 i : ℝ) * y i + (d.A4 i : ℝ) * (1 - y i)
        = (d.A4 i : ℝ) + ((d.A3 i - d.A4 i : ℤ) : ℝ) * y i := by
      intro i
      push_cast
      ring
    simp only [this, Finset.sum_add_distrib]
    push_cast
    ring
  have g2 : (d.pp : ℝ) * (m - lo) + (d.rr : ℝ) * (hi - m)
      + ∑ i ∈ range d.n, ((d.A1 i : ℝ) * (y i * (m - lo)) + (d.A2 i : ℝ) * ((1 - y i) * (m - lo))
        + (d.A3 i : ℝ) * (y i * (hi - m)) + (d.A4 i : ℝ) * ((1 - y i) * (hi - m)))
      = afn d.n d.u10 d.u1 y * (m - lo) + afn d.n d.u20 d.u2 y * (hi - m) := by
    rw [hGml, hGhm]
    have e : ∀ i, (d.A1 i : ℝ) * (y i * (m - lo)) + (d.A2 i : ℝ) * ((1 - y i) * (m - lo))
        + (d.A3 i : ℝ) * (y i * (hi - m)) + (d.A4 i : ℝ) * ((1 - y i) * (hi - m))
        = ((d.A1 i : ℝ) * y i + (d.A2 i : ℝ) * (1 - y i)) * (m - lo)
          + ((d.A3 i : ℝ) * y i + (d.A4 i : ℝ) * (1 - y i)) * (hi - m) := by
      intro i
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have g3 : ∑ i ∈ range d.n, ∑ j ∈ range d.n, ((d.YY i j : ℝ) * (y i * y j)
      + (d.OO i j : ℝ) * ((1 - y i) * (1 - y j)) + (d.YO i j : ℝ) * (y i * (1 - y j)))
      = evq d.n (0 * 0 * ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.YY i j)
          (fun a => 0 * 1 * (∑ i ∈ range d.n, d.YY i a) + 1 * 0 * (∑ j ∈ range d.n, d.YY a j))
          (fun i j => 1 * 1 * d.YY i j) y
        + evq d.n (1 * 1 * ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.OO i j)
          (fun a => 1 * (-1) * (∑ i ∈ range d.n, d.OO i a) + (-1) * 1 * (∑ j ∈ range d.n, d.OO a j))
          (fun i j => (-1) * (-1) * d.OO i j) y
        + evq d.n (0 * 1 * ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.YO i j)
          (fun a => 0 * (-1) * (∑ i ∈ range d.n, d.YO i a) + 1 * 1 * (∑ j ∈ range d.n, d.YO a j))
          (fun i j => 1 * (-1) * d.YO i j) y := by
    rw [← sum2_aff d.n 0 1 0 1 d.YY y, ← sum2_aff d.n 1 (-1) 1 (-1) d.OO y,
      ← sum2_aff d.n 0 1 1 (-1) d.YO y]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  have g5 : (d.ss : ℝ) * ((m - lo) * (hi - m)) * (Uu : ℝ)
      = (d.ss : ℝ) * (afn d.n (-d.Lo) d.om y * afn d.n d.Hi (fun k => - d.om k) y) := by
    rw [← hml, ← hhm, hUR]
    ring
  -- assemble
  have hFS : d.FSr m lo hi y
      = ∑ i ∈ range d.n, ((d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i))
        + ∑ i ∈ range d.n, ∑ j ∈ range d.n, ((d.YY i j : ℝ) * (y i * y j)
          + (d.OO i j : ℝ) * ((1 - y i) * (1 - y j)) + (d.YO i j : ℝ) * (y i * (1 - y j)))
        + (afn d.n d.u10 d.u1 y * (m - lo) + afn d.n d.u20 d.u2 y * (hi - m))
        + (d.ss : ℝ) * ((m - lo) * (hi - m)) := by
    rw [← g2]
    unfold FD.FSr
    ring
  have hG2 : (Uu : ℝ) * (afn d.n d.u10 d.u1 y * (m - lo) + afn d.n d.u20 d.u2 y * (hi - m))
      = (Rr : ℝ) * (afn d.n d.u10 d.u1 y * afn d.n (-d.Lo) d.om y
          + afn d.n d.u20 d.u2 y * afn d.n d.Hi (fun k => - d.om k) y) := by
    rw [← hml, ← hhm, hUR]
    ring
  rw [hFS, mul_add, mul_add, mul_add, hG2, g1, g3, mul_comm (Uu : ℝ) ((d.ss : ℝ) * _), g5,
    afn_mul, afn_mul, afn_mul]
  simp only [mul_add, evq_smul, ← evq_add]
  apply evq_congr
  · unfold FD.cF FD.u10 FD.u20
    ring
  · intro a _
    unfold FD.lF FD.u10 FD.u20 FD.u1 FD.u2
    ring
  · intro i _ j _
    unfold FD.qF FD.u1 FD.u2
    ring

end FD

/- ### The pair side -/

/-- The data of the pair part: integer accessors of the grid and the table `θ` (numerators over `Qn`). -/
structure PD where
  G : Grid
  lenz : ℕ → ℤ
  sgz : ℕ → ℤ
  alz : ℕ → ℤ
  btz : ℕ → ℤ
  a4z : ℕ → ℕ → ℤ
  th : ℕ → ℕ → ℤ

namespace PD

def sz (d : PD) (i j : ℕ) : ℤ := if d.sgz i * d.sgz j = 1 then 1 else -1

def Kz (d : PD) (i j : ℕ) : ℤ := 300 * (Qn - d.th i j) * d.lenz i * d.lenz j

def cz (d : PD) (i j : ℕ) : ℤ :=
  if d.sgz i * d.sgz j = 1 then 75 * (Qn - d.th i j) * (4 * d.lenz i * d.lenz j - d.a4z i j)
  else 75 * d.th i j * d.a4z i j

/-- the integer-coefficient lower bound of `Dz · Lval`. -/
noncomputable def PS (d : PD) (y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range d.G.N, ((d.alz i : ℝ) * y i + (d.btz i : ℝ) * y i ^ 2)
    + ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((d.sz i j * d.Kz i j : ℤ) : ℝ) * (y i * y j) - (d.cz i j : ℝ))

/-- the accessors agree with the grid; `θ ∈ [0, Qn]`. -/
structure Ok (d : PD) : Prop where
  len : ∀ i < d.G.N, d.lenz i = (d.G.len i : ℤ)
  sg : ∀ i < d.G.N, d.sgz i = d.G.sgn i
  al : ∀ i < d.G.N, d.G.ai i * (Dz : ℚ) = (d.alz i : ℚ)
  bt : ∀ i < d.G.N, d.G.bi i * (Dz : ℚ) = (d.btz i : ℚ)
  a4 : ∀ i < d.G.N, ∀ j < d.G.N, d.a4z i j = (d.G.A4 i j : ℤ)
  th : ∀ i < d.G.N, ∀ j < d.G.N, 0 ≤ d.th i j ∧ d.th i j ≤ Qn

theorem PS_le (d : PD) (h : d.Ok) (y : ℕ → ℝ) : d.PS y ≤ (Dz : ℝ) * d.G.Lval y := by
  unfold PS Grid.Lval
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  apply add_le_add
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have ha : (d.G.ai i : ℝ) * (Dz : ℝ) = (d.alz i : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (h.al i hi')
      simpa using this
    have hb : (d.G.bi i : ℝ) * (Dz : ℝ) = (d.btz i : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (h.bt i hi')
      simpa using this
    rw [← ha, ← hb]
    ring
  · apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have key := pterm_scaled d.G i j (d.th i j) (h.th i hi' j hj').1 (h.th i hi' j hj').2 (y i) (y j)
    have e1 : sgnP d.G i j * Kp d.G (d.th i j) i j = d.sz i j * d.Kz i j := by
      unfold sgnP Kp sz Kz
      rw [h.len i hi', h.len j hj', h.sg i hi', h.sg j hj']
    have e2 : cp d.G (d.th i j) i j = d.cz i j := by
      unfold cp cz
      rw [A4v_eq, h.len i hi', h.len j hj', h.sg i hi', h.sg j hj', h.a4 i hi' j hj']
    rw [e1, e2] at key
    exact key

/-- the integer coefficients of `U · PS`. -/
def cP (d : PD) : ℤ := -Uu * ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, d.cz i j
def lP (d : PD) (a : ℕ) : ℤ := Uu * d.alz a
def qP (d : PD) (i j : ℕ) : ℤ := Uu * (d.sz i j * d.Kz i j + if i = j then d.btz i else 0)

theorem PS_evq (d : PD) (y : ℕ → ℝ) : (Uu : ℝ) * d.PS y = evq d.G.N d.cP d.lP d.qP y := by
  have e : d.PS y = evq d.G.N (-∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, d.cz i j) d.alz
      (fun i j => d.sz i j * d.Kz i j + if i = j then d.btz i else 0) y := by
    unfold PS evq
    have hb : ∀ i ∈ range d.G.N, (d.btz i : ℝ) * y i ^ 2
        = ∑ j ∈ range d.G.N, (((if i = j then d.btz i else 0 : ℤ)) : ℝ) * (y i * y j) := by
      intro i hi
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp [sq]
      · intro j _ hji
        simp [Ne.symm hji]
    have hb' : ∑ i ∈ range d.G.N, (d.btz i : ℝ) * y i ^ 2
        = ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((if i = j then d.btz i else 0 : ℤ)) : ℝ) * (y i * y j) :=
      Finset.sum_congr rfl hb
    have hc : ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((d.sz i j * d.Kz i j : ℤ) : ℝ) * (y i * y j) - (d.cz i j : ℝ))
        = ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((d.sz i j * d.Kz i j : ℤ) : ℝ) * (y i * y j))
          - ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (d.cz i j : ℝ) := by
      simp only [Finset.sum_sub_distrib]
    rw [hc, Finset.sum_add_distrib, hb']
    have hq : ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((d.sz i j * d.Kz i j + if i = j then d.btz i else 0 : ℤ)) : ℝ) * (y i * y j)
        = ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((d.sz i j * d.Kz i j : ℤ) : ℝ) * (y i * y j))
          + ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((if i = j then d.btz i else 0 : ℤ)) : ℝ) * (y i * y j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    rw [hq]
    push_cast
    ring
  rw [e, evq_smul]
  apply evq_congr
  · unfold cP
    ring
  · intro i _
    rfl
  · intro i _ j _
    rfl

end PD

theorem evq_sub3 (n : ℕ) (c c' c'' : ℤ) (l l' l'' : ℕ → ℤ) (q q' q'' : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    evq n (c - c' - c'') (fun i => l i - l' i - l'' i) (fun i j => q i j - q' i j - q'' i j) y
      = evq n c l q y - evq n c' l' q' y - evq n c'' l'' q'' y := by
  unfold evq
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- The abstract certificate theorem: from the integer data to `RegionLB`. -/
theorem region_of_data (pd : PD) (fd : FD) (loN hiN : ℤ)
    (hok : pd.Ok) (hfn : fd.Nonneg) (hn : fd.n = pd.G.N)
    (hom : ∀ i < pd.G.N, fd.om i = 20 * pd.lenz i) (hLo : fd.Lo = 1096 * loN) (hHi : fd.Hi = 1096 * hiN)
    (cT : ℤ) (lT : ℕ → ℤ) (qT : ℕ → ℕ → ℤ)
    (hT : ∀ y : ℕ → ℝ, (∀ i < pd.G.N, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ evq pd.G.N cT lT qT y)
    (Nm : ℕ → ℕ → ℤ)
    (hpsd : ∀ x : ℕ → ℝ, 0 ≤ ∑ a ∈ Icc 1 (pd.G.N + 1), ∑ b ∈ Icc 1 (pd.G.N + 1), (Nm a b : ℝ) * x a * x b)
    (h00 : Uu * Nm 1 1 = pd.cP - fd.cF - cT)
    (h0i : ∀ i < pd.G.N, 2 * Uu * Nm 1 (i + 2) = pd.lP i - fd.lF i - lT i)
    (hi0 : ∀ i < pd.G.N, 2 * Uu * Nm (i + 2) 1 = pd.lP i - fd.lF i - lT i)
    (hij : ∀ i < pd.G.N, ∀ j < pd.G.N, 2 * Uu * Nm (i + 2) (j + 2)
      = (pd.qP i j - fd.qF i j - qT i j) + (pd.qP j i - fd.qF j i - qT j i)) :
    RegionLB pd.G ((loN : ℚ) / 20) ((hiN : ℚ) / 20) := by
  intro y hy hlo hhi
  have hy' : ∀ i < fd.n, 0 ≤ y i ∧ y i ≤ 1 := by
    rw [hn]; exact hy
  -- R m
  have hRm : (Rr : ℝ) * pd.G.mval y = ∑ k ∈ range fd.n, (fd.om k : ℝ) * y k := by
    unfold Grid.mval
    rw [Finset.mul_sum, hn]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hom k hk', hok.len k hk']
    unfold Grid.wt Rr
    push_cast
    ring
  have hRlo : (Rr : ℝ) * (((loN : ℚ) / 20 : ℚ) : ℝ) = fd.Lo := by
    rw [hLo]; unfold Rr; push_cast; ring
  have hRhi : (Rr : ℝ) * (((hiN : ℚ) / 20 : ℚ) : ℝ) = fd.Hi := by
    rw [hHi]; unfold Rr; push_cast; ring
  have hFS := fd.FSr_nonneg hfn (pd.G.mval y) (((loN : ℚ) / 20 : ℚ) : ℝ) (((hiN : ℚ) / 20 : ℚ) : ℝ) y hy' hlo hhi
  have hFSe := FD.FSr_evq fd (pd.G.mval y) (((loN : ℚ) / 20 : ℚ) : ℝ) (((hiN : ℚ) / 20 : ℚ) : ℝ) y hRm hRlo hRhi
  have hFSe' : (Uu : ℝ) * fd.FSr (pd.G.mval y) (((loN : ℚ) / 20 : ℚ) : ℝ) (((hiN : ℚ) / 20 : ℚ) : ℝ) y
      = evq pd.G.N fd.cF fd.lF fd.qF y := by
    rw [← hn]; exact hFSe
  have hPS := PD.PS_evq pd y
  have hPSle := PD.PS_le pd hok y
  have hTy := hT y hy
  -- the matrix
  set x : ℕ → ℝ := fun a => if a = 1 then 1 else y (a - 2) with hx
  have hx1 : x 1 = 1 := by simp [hx]
  have hx2 : ∀ i, x (i + 2) = y i := by
    intro i
    simp [hx]
  have hg := gram_ev pd.G.N Nm x y hx1 hx2
  have hpos := hpsd x
  rw [hg] at hpos
  have hmat : (Uu : ℝ) * evq pd.G.N (Nm 1 1) (fun i => Nm 1 (i + 2) + Nm (i + 2) 1) (fun i j => Nm (i + 2) (j + 2)) y
      = evq pd.G.N (pd.cP - fd.cF - cT) (fun i => pd.lP i - fd.lF i - lT i)
          (fun i j => pd.qP i j - fd.qF i j - qT i j) y := by
    rw [evq_smul]
    apply evq_congr
    · exact h00
    · intro i hi
      have a := h0i i hi
      have b := hi0 i hi
      linarith
    · intro i hi j hj
      have a := hij i hi j hj
      have b := hij j hj i hi
      linarith
  rw [evq_sub3, ← hPS, ← hFSe'] at hmat
  have hU : (0 : ℝ) < Uu := by norm_num [Uu]
  have hD : (0 : ℝ) < Dz := by norm_num [Dz, Qn]
  have hprod : 0 ≤ (Uu : ℝ) * evq pd.G.N (Nm 1 1) (fun i => Nm 1 (i + 2) + Nm (i + 2) 1)
      (fun i j => Nm (i + 2) (j + 2)) y := mul_nonneg hU.le hpos
  have h1 : 0 ≤ (Uu : ℝ) * pd.PS y := by
    have := mul_nonneg hU.le hFS
    linarith
  have h2 : 0 ≤ pd.PS y := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hU hneg
    linarith
  have h3 : 0 ≤ (Dz : ℝ) * pd.G.Lval y := le_trans h2 hPSle
  exact (mul_nonneg_iff_of_pos_left hD).mp h3

end Erdos1186Port.H2Ex

namespace Erdos1186Port.H2Ex

open Finset Erdos1186Port.H2Night2

/- ### The tables of one region -/

structure Tabs where
  n : ℕ
  loN : ℤ
  hiN : ℤ
  Zn : ℤ
  ppn : ℤ
  rrn : ℤ
  ssn : ℤ
  Wg : ℕ
  vlo : ℕ
  vhi : ℕ
  vlen : ℕ
  vsg : ℕ
  Wa : ℕ
  vAl : ℕ
  vBt : ℕ
  Wf : ℕ
  vYv : ℕ
  vOv : ℕ
  vA1 : ℕ
  vA2 : ℕ
  vA3 : ℕ
  vA4 : ℕ
  YYT : ℕ → ℕ → ℤ
  OOT : ℕ → ℕ → ℤ
  YOT : ℕ → ℕ → ℤ
  Wt : ℕ
  thT : ℕ → ℕ → ℤ
  Wn : ℕ
  NT : ℕ → ℕ → ℤ
  crows : List (List ℤ)
  czr : List ℤ

def mkPD (T : Tabs) (G : Grid) : PD where
  G := G
  lenz := vc T.Wg T.vlen
  sgz := vc T.Wg T.vsg
  alz := vc T.Wa T.vAl
  btz := vc T.Wa T.vBt
  a4z := fun i j => G.A4 i j
  th := T.thT

def mkFD (T : Tabs) : FD where
  n := T.n
  Yv := fun i => T.Zn * vc T.Wf T.vYv i
  Ov := fun i => T.Zn * vc T.Wf T.vOv i
  A1 := fun i => T.Zn * vc T.Wf T.vA1 i
  A2 := fun i => T.Zn * vc T.Wf T.vA2 i
  A3 := fun i => T.Zn * vc T.Wf T.vA3 i
  A4 := fun i => T.Zn * vc T.Wf T.vA4 i
  YY := fun i j => T.Zn * T.YYT i j
  OO := fun i j => T.Zn * T.OOT i j
  YO := fun i j => T.Zn * T.YOT i j
  pp := T.Zn * T.ppn
  rr := T.Zn * T.rrn
  ss := T.Zn * T.ssn
  om := fun i => 20 * vc T.Wg T.vlen i
  Lo := 1096 * T.loN
  Hi := 1096 * T.hiN

/-- the matrix of the certificate, indices `1 .. n+1` (index `1` is the constant). -/
def Nmat (T : Tabs) (a b : ℕ) : ℤ := T.NT (a - 1) (b - 1)

/- ### Bool checks -/

/-- grid vectors agree with the grid; `α, β` are the integers `a_i Dz`, `b_i Dz`. -/
def gridChk (T : Tabs) (G : Grid) (i : ℕ) : Bool :=
  decide (vc T.Wg T.vlo i = (G.lo i : ℤ) ∧ vc T.Wg T.vhi i = (G.hi i : ℤ) ∧ vc T.Wg T.vlen i = (G.len i : ℤ) ∧
    vc T.Wg T.vsg i = G.sgn i ∧ G.ai i * (Dz : ℚ) = ((vc T.Wa T.vAl i : ℤ) : ℚ) ∧
    G.bi i * (Dz : ℚ) = ((vc T.Wa T.vBt i : ℤ) : ℚ))

/-- the multiplier vectors are `≥ 0`. -/
def vecChk (T : Tabs) (i : ℕ) : Bool :=
  decide (0 ≤ vc T.Wf T.vYv i ∧ 0 ≤ vc T.Wf T.vOv i ∧ 0 ≤ vc T.Wf T.vA1 i ∧ 0 ≤ vc T.Wf T.vA2 i ∧
    0 ≤ vc T.Wf T.vA3 i ∧ 0 ≤ vc T.Wf T.vA4 i)

def scalChk (T : Tabs) : Bool := decide (0 ≤ T.ppn ∧ 0 ≤ T.rrn ∧ 0 ≤ T.ssn ∧ 0 < T.Zn)

/-- the extra (triangle) term of the matrix identity. -/
structure Tri where
  cT : ℤ
  lT : ℕ → ℤ
  qT : ℕ → ℕ → ℤ

def Tri.zero : Tri := ⟨0, fun _ => 0, fun _ _ => 0⟩

/-- pair entry `(i, j)`: ranges of `θ` and the form multipliers, and the identity for `2U N_{ij}`. -/
def pairChk (T : Tabs) (G : Grid) (tr : Tri) (i j : ℕ) : Bool :=
  decide ((0 ≤ T.thT i j ∧ T.thT i j ≤ Qn) ∧ 0 ≤ T.YYT i j ∧ 0 ≤ T.OOT i j ∧
    0 ≤ T.YOT i j ∧
    2 * Uu * Nmat T (i + 2) (j + 2) =
      ((mkPD T G).qP i j - (mkFD T).qF i j - tr.qT i j) + ((mkPD T G).qP j i - (mkFD T).qF j i - tr.qT j i))

/-- constant and linear entries. -/
def linChk (T : Tabs) (G : Grid) (tr : Tri) (i : ℕ) : Bool :=
  decide (2 * Uu * Nmat T 1 (i + 2) = (mkPD T G).lP i - (mkFD T).lF i - tr.lT i ∧
    2 * Uu * Nmat T (i + 2) 1 = (mkPD T G).lP i - (mkFD T).lF i - tr.lT i)

/-- row sums of the constant coefficients `cz` (claimed in the tables, checked row by row). -/
def czRowChk (T : Tabs) (G : Grid) (i : ℕ) : Bool :=
  decide ((∑ j ∈ range G.N, (mkPD T G).cz i j) = T.czr.getD i 0)

def constChk (T : Tabs) (G : Grid) (tr : Tri) : Bool :=
  decide (Uu * Nmat T 1 1 = -Uu * (∑ i ∈ range G.N, T.czr.getD i 0) - (mkFD T).cF - tr.cT)

/- ### Diagonal dominance of `N - C Cᵀ` -/

def absSumRow (nr : ℕ → ℤ) (ri : List ℤ) : ℕ → List (List ℤ) → ℕ
  | _, [] => 0
  | j, rj :: rest => (nr j - dotL ri rj).natAbs + absSumRow nr ri (j + 1) rest

def domRow (T : Tabs) (a : ℕ) : Bool :=
  decide (((absSumRow (T.NT a) (T.crows.getD a []) 0 T.crows : ℕ) : ℤ)
    ≤ 2 * (T.NT a a - dotL (T.crows.getD a []) (T.crows.getD a [])))

def lenChk (T : Tabs) : Bool :=
  decide (T.crows.length = T.n + 1) && T.crows.all (fun r => decide (r.length ≤ T.n + 1))

theorem absSumRow_eq (nr : ℕ → ℤ) (ri : List ℤ) :
    ∀ (rows : List (List ℤ)) (j0 : ℕ),
      ((absSumRow nr ri j0 rows : ℕ) : ℤ) =
        ∑ t ∈ range rows.length, |nr (j0 + t) - dotL ri (rows.getD t [])|
  | [], j0 => by simp [absSumRow]
  | rj :: rest, j0 => by
      have ih := absSumRow_eq nr ri rest (j0 + 1)
      have hsum : ∑ t ∈ range rest.length, |nr (j0 + 1 + t) - dotL ri (rest.getD t [])| =
          ∑ t ∈ range rest.length, |nr (j0 + (t + 1)) - dotL ri (rest.getD t [])| := by
        apply Finset.sum_congr rfl
        intro t _
        rw [show j0 + 1 + t = j0 + (t + 1) by omega]
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [absSumRow, List.getD_cons_succ, List.getD_cons_zero, add_zero]
      push_cast
      rw [ih, hsum, add_comm]

theorem domRow_sound (T : Tabs) (hrows : T.crows.length = T.n + 1) (a : ℕ) (h : domRow T a = true) :
    ∑ b ∈ Icc 1 (T.n + 1), |Nmat T (a + 1) b - dotL (T.crows.getD a []) (T.crows.getD (b - 1) [])|
      ≤ 2 * (Nmat T (a + 1) (a + 1) - dotL (T.crows.getD a []) (T.crows.getD a [])) := by
  unfold domRow at h
  have h' := of_decide_eq_true h
  rw [absSumRow_eq, hrows] at h'
  have e : ∑ b ∈ Icc 1 (T.n + 1), |Nmat T (a + 1) b - dotL (T.crows.getD a []) (T.crows.getD (b - 1) [])|
      = ∑ t ∈ range (T.n + 1), |T.NT a (0 + t) - dotL (T.crows.getD a []) (T.crows.getD t [])| := by
    rw [sum_Icc_one]
    apply Finset.sum_congr rfl
    intro t _
    unfold Nmat
    simp
  rw [e]
  unfold Nmat
  simpa using h'

/- ### Positive semidefiniteness from the dominance rows -/

theorem psd_of_rows (L : ℕ) (Nm : ℕ → ℕ → ℤ) (crow : ℕ → List ℤ)
    (hlen : ∀ i ∈ Icc 1 L, (crow i).length ≤ L)
    (hsym : ∀ i ∈ Icc 1 L, ∀ j ∈ Icc 1 L, Nm i j = Nm j i)
    (hdom : ∀ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, |Nm i j - dotL (crow i) (crow j)|
      ≤ 2 * (Nm i i - dotL (crow i) (crow i))) (x : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (Nm i j : ℝ) * x i * x j := by
  set c : ℕ → ℕ → ℝ := fun i k => (((crow i).getD k 0 : ℤ) : ℝ) with hc
  set Er : ℕ → ℕ → ℝ := fun i j =>
    if i ∈ Icc 1 L ∧ j ∈ Icc 1 L then ((Nm i j - dotL (crow i) (crow j) : ℤ) : ℝ) else 0 with hEr
  have hG := gram_nonneg L L c x
  have hEs : ∀ i j, Er i j = Er j i := by
    intro i j
    simp only [hEr]
    by_cases h : i ∈ Icc 1 L ∧ j ∈ Icc 1 L
    · have h' : j ∈ Icc 1 L ∧ i ∈ Icc 1 L := ⟨h.2, h.1⟩
      rw [if_pos h, if_pos h', hsym i h.1 j h.2, dotL_comm (crow i) (crow j)]
    · have h' : ¬ (j ∈ Icc 1 L ∧ i ∈ Icc 1 L) := fun hh => h ⟨hh.2, hh.1⟩
      rw [if_neg h, if_neg h']
  have hE := psd_of_dom L Er hEs
    (fun i hi => by
      have hd := hdom i hi
      have e : ∀ j ∈ Icc 1 L, |Er i j| = |((Nm i j - dotL (crow i) (crow j) : ℤ) : ℝ)| := by
        intro j hj
        simp only [hEr]
        rw [if_pos ⟨hi, hj⟩]
      have e2 : Er i i = ((Nm i i - dotL (crow i) (crow i) : ℤ) : ℝ) := by
        simp only [hEr]
        rw [if_pos ⟨hi, hi⟩]
      rw [Finset.sum_congr rfl e, e2]
      have hcast : (∑ j ∈ Icc 1 L, |((Nm i j - dotL (crow i) (crow j) : ℤ) : ℝ)|)
          = ((∑ j ∈ Icc 1 L, |Nm i j - dotL (crow i) (crow j)| : ℤ) : ℝ) := by
        push_cast
        rfl
      rw [hcast]
      exact_mod_cast hd) x
  have hsum : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (Nm i j : ℝ) * x i * x j =
      (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (∑ k ∈ range L, c i k * c j k) * x i * x j)
      + ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, Er i j * x i * x j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hd : dotL (crow i) (crow j) = ∑ k ∈ range L, (crow i).getD k 0 * (crow j).getD k 0 :=
      dotL_eq_sum _ _ _ (hlen i hi)
    have e : (Nm i j : ℝ) = (∑ k ∈ range L, c i k * c j k) + Er i j := by
      simp only [hEr, hc]
      rw [if_pos ⟨hi, hj⟩]
      have : (Nm i j : ℤ) = (∑ k ∈ range L, (crow i).getD k 0 * (crow j).getD k 0) + (Nm i j - dotL (crow i) (crow j)) := by
        rw [← hd]; ring
      have h2 := congrArg (fun z : ℤ => (z : ℝ)) this
      simp only [Int.cast_add, Int.cast_sum, Int.cast_mul] at h2
      exact h2
    rw [e]
    ring
  rw [hsum]
  exact add_nonneg hG hE

/- ### From the Bool checks to `RegionLB` -/

theorem gridChk_spec (T : Tabs) (G : Grid) (i : ℕ) (h : gridChk T G i = true) :
    vc T.Wg T.vlo i = (G.lo i : ℤ) ∧ vc T.Wg T.vhi i = (G.hi i : ℤ) ∧ vc T.Wg T.vlen i = (G.len i : ℤ) ∧
    vc T.Wg T.vsg i = G.sgn i ∧ G.ai i * (Dz : ℚ) = ((vc T.Wa T.vAl i : ℤ) : ℚ) ∧
    G.bi i * (Dz : ℚ) = ((vc T.Wa T.vBt i : ℤ) : ℚ) := of_decide_eq_true h

theorem vecChk_spec (T : Tabs) (i : ℕ) (h : vecChk T i = true) :
    0 ≤ vc T.Wf T.vYv i ∧ 0 ≤ vc T.Wf T.vOv i ∧ 0 ≤ vc T.Wf T.vA1 i ∧ 0 ≤ vc T.Wf T.vA2 i ∧
    0 ≤ vc T.Wf T.vA3 i ∧ 0 ≤ vc T.Wf T.vA4 i := of_decide_eq_true h

theorem scalChk_spec (T : Tabs) (h : scalChk T = true) : 0 ≤ T.ppn ∧ 0 ≤ T.rrn ∧ 0 ≤ T.ssn ∧ 0 < T.Zn :=
  of_decide_eq_true h

theorem pairChk_spec (T : Tabs) (G : Grid) (tr : Tri) (i j : ℕ) (h : pairChk T G tr i j = true) :
    (0 ≤ T.thT i j ∧ T.thT i j ≤ Qn) ∧ 0 ≤ T.YYT i j ∧ 0 ≤ T.OOT i j ∧
    0 ≤ T.YOT i j ∧
    2 * Uu * Nmat T (i + 2) (j + 2) =
      ((mkPD T G).qP i j - (mkFD T).qF i j - tr.qT i j) + ((mkPD T G).qP j i - (mkFD T).qF j i - tr.qT j i) :=
  of_decide_eq_true h

theorem linChk_spec (T : Tabs) (G : Grid) (tr : Tri) (i : ℕ) (h : linChk T G tr i = true) :
    2 * Uu * Nmat T 1 (i + 2) = (mkPD T G).lP i - (mkFD T).lF i - tr.lT i ∧
    2 * Uu * Nmat T (i + 2) 1 = (mkPD T G).lP i - (mkFD T).lF i - tr.lT i := of_decide_eq_true h

theorem cP_eq (T : Tabs) (G : Grid) (hcz : ∀ i < G.N, czRowChk T G i = true) :
    (mkPD T G).cP = -Uu * ∑ i ∈ range G.N, T.czr.getD i 0 := by
  unfold PD.cP
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact of_decide_eq_true (hcz i (Finset.mem_range.mp hi))

theorem constChk_spec (T : Tabs) (G : Grid) (tr : Tri) (hcz : ∀ i < G.N, czRowChk T G i = true)
    (h : constChk T G tr = true) :
    Uu * Nmat T 1 1 = (mkPD T G).cP - (mkFD T).cF - tr.cT := by
  rw [cP_eq T G hcz]
  exact of_decide_eq_true h

theorem two_Uu_ne : (2 * Uu : ℤ) ≠ 0 := by unfold Uu; norm_num

theorem Nsym (T : Tabs) (G : Grid) (tr : Tri)
    (hlin : ∀ i < G.N, linChk T G tr i = true)
    (hpair : ∀ i < G.N, ∀ j < G.N, pairChk T G tr i j = true) :
    ∀ a ∈ Icc 1 (G.N + 1), ∀ b ∈ Icc 1 (G.N + 1), Nmat T a b = Nmat T b a := by
  intro a ha b hb
  rw [Finset.mem_Icc] at ha hb
  by_cases h1 : a = 1
  · subst h1
    by_cases h2 : b = 1
    · subst h2; rfl
    · obtain ⟨j, rfl⟩ : ∃ j, b = j + 2 := ⟨b - 2, by omega⟩
      have hl := linChk_spec T G tr j (hlin j (by omega))
      exact mul_left_cancel₀ two_Uu_ne (hl.1.trans hl.2.symm)
  · obtain ⟨i, rfl⟩ : ∃ i, a = i + 2 := ⟨a - 2, by omega⟩
    by_cases h2 : b = 1
    · subst h2
      have hl := linChk_spec T G tr i (hlin i (by omega))
      exact mul_left_cancel₀ two_Uu_ne (hl.2.trans hl.1.symm)
    · obtain ⟨j, rfl⟩ : ∃ j, b = j + 2 := ⟨b - 2, by omega⟩
      have e1 := (pairChk_spec T G tr i j (hpair i (by omega) j (by omega))).2.2.2.2
      have e2 := (pairChk_spec T G tr j i (hpair j (by omega) i (by omega))).2.2.2.2
      refine mul_left_cancel₀ two_Uu_ne ?_
      rw [e1, e2]
      ring

theorem lenChk_spec (T : Tabs) (h : lenChk T = true) :
    T.crows.length = T.n + 1 ∧ ∀ r ∈ T.crows, r.length ≤ T.n + 1 := by
  unfold lenChk at h
  rw [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1, ?_⟩
  intro r hr
  have := List.all_eq_true.mp h.2 r hr
  exact of_decide_eq_true this

theorem region_of_tabs_aux (T : Tabs) (G : Grid) (tr : Tri) (hn : T.n = G.N)
    (hgrid : ∀ i < G.N, gridChk T G i = true)
    (hvec : ∀ i < G.N, vecChk T i = true)
    (hscal : scalChk T = true)
    (hpair : ∀ i < G.N, ∀ j < G.N, pairChk T G tr i j = true)
    (hlin : ∀ i < G.N, linChk T G tr i = true)
    (hcz : ∀ i < G.N, czRowChk T G i = true)
    (hconst : constChk T G tr = true)
    (hlen : lenChk T = true)
    (hdom : ∀ a < G.N + 1, domRow T a = true)
    (hT : ∀ y : ℕ → ℝ, (∀ i < T.n, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ evq T.n tr.cT tr.lT tr.qT y) :
    RegionLB G ((T.loN : ℚ) / 20) ((T.hiN : ℚ) / 20) := by
  have hT' : ∀ y : ℕ → ℝ, (∀ i < G.N, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ evq G.N tr.cT tr.lT tr.qT y := by
    intro y hy
    rw [← hn]
    rw [← hn] at hy
    exact hT y hy
  obtain ⟨hppn, hrrn, hssn, hZn⟩ := scalChk_spec T hscal
  have hok : (mkPD T G).Ok := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; exact (gridChk_spec T G i (hgrid i hi)).2.2.1
    · intro i hi; exact (gridChk_spec T G i (hgrid i hi)).2.2.2.1
    · intro i hi; exact (gridChk_spec T G i (hgrid i hi)).2.2.2.2.1
    · intro i hi; exact (gridChk_spec T G i (hgrid i hi)).2.2.2.2.2
    · intro i hi j hj; rfl
    · intro i hi j hj
      exact (pairChk_spec T G tr i j (hpair i hi j hj)).1
  have hfn : (mkFD T).Nonneg := by
    have hz : ∀ x : ℤ, 0 ≤ x → 0 ≤ T.Zn * x := fun x hx => mul_nonneg hZn.le hx
    have hn' : (mkFD T).n = G.N := hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).1
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).2.1
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).2.2.1
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).2.2.2.1
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).2.2.2.2.1
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).2.2.2.2.2
    · intro i hi j hj
      exact hz _ (pairChk_spec T G tr i j (hpair i (hn' ▸ hi) j (hn' ▸ hj))).2.1
    · intro i hi j hj
      exact hz _ (pairChk_spec T G tr i j (hpair i (hn' ▸ hi) j (hn' ▸ hj))).2.2.1
    · intro i hi j hj
      exact hz _ (pairChk_spec T G tr i j (hpair i (hn' ▸ hi) j (hn' ▸ hj))).2.2.2.1
    · exact hz _ hppn
    · exact hz _ hrrn
    · exact hz _ hssn
  obtain ⟨hcl, hrl⟩ := lenChk_spec T hlen
  have hpsd : ∀ x : ℕ → ℝ, 0 ≤ ∑ a ∈ Icc 1 (G.N + 1), ∑ b ∈ Icc 1 (G.N + 1), (Nmat T a b : ℝ) * x a * x b := by
    intro x
    refine psd_of_rows (G.N + 1) (Nmat T) (fun i => T.crows.getD (i - 1) []) ?_ (Nsym T G tr hlin hpair) ?_ x
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hlt : i - 1 < T.crows.length := by omega
      have hmem : T.crows.getD (i - 1) [] ∈ T.crows := by
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      show (T.crows.getD (i - 1) []).length ≤ G.N + 1
      rw [← hn]
      exact hrl _ hmem
    · intro i hi
      rw [Finset.mem_Icc] at hi
      obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
      have h := domRow_sound T (by omega) a (hdom a (by omega))
      simp only [Nat.add_sub_cancel]
      rw [hn] at h
      exact h
  exact region_of_data (mkPD T G) (mkFD T) T.loN T.hiN hok hfn hn (fun _ _ => rfl) rfl rfl tr.cT tr.lT tr.qT hT'
    (Nmat T) hpsd (constChk_spec T G tr hcz hconst)
    (fun i hi => (linChk_spec T G tr i (hlin i hi)).1)
    (fun i hi => (linChk_spec T G tr i (hlin i hi)).2)
    (fun i hi j hj => (pairChk_spec T G tr i j (hpair i hi j hj)).2.2.2.2)

/-- The same, with the cell count given as a literal `m` so that the hypotheses never unfold `G.N`. -/
theorem region_of_tabs (T : Tabs) (G : Grid) (tr : Tri) (m : ℕ) (hm : G.N = m) (hn : T.n = m)
    (hgrid : ∀ i < m, gridChk T G i = true)
    (hvec : ∀ i < m, vecChk T i = true)
    (hscal : scalChk T = true)
    (hpair : ∀ i < m, ∀ j < m, pairChk T G tr i j = true)
    (hlin : ∀ i < m, linChk T G tr i = true)
    (hcz : ∀ i < m, czRowChk T G i = true)
    (hconst : constChk T G tr = true)
    (hlen : lenChk T = true)
    (hdom : ∀ a < m + 1, domRow T a = true)
    (hT : ∀ y : ℕ → ℝ, (∀ i < T.n, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ evq T.n tr.cT tr.lT tr.qT y) :
    RegionLB G ((T.loN : ℚ) / 20) ((T.hiN : ℚ) / 20) := by
  subst hm
  exact region_of_tabs_aux T G tr hn hgrid hvec hscal hpair hlin hcz hconst hlen hdom hT

/- ### Chunked `∀ i < n` from `List.all` over `range'` -/

theorem all_range_of {f : ℕ → Bool} {a k : ℕ} (h : (List.range' a k).all f = true) :
    ∀ i, a ≤ i → i < a + k → f i = true := by
  intro i h1 h2
  have := List.all_eq_true.mp h i (by rw [List.mem_range']; exact ⟨i - a, by omega, by omega⟩)
  exact this

theorem all_range0_of {f : ℕ → Bool} {n : ℕ} (h : (List.range n).all f = true) : ∀ i, i < n → f i = true := by
  intro i hi
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem all_range_of2 {f : ℕ → ℕ → Bool} {a k n : ℕ}
    (h : (List.range' a k).all (fun i => (List.range n).all (fun j => f i j)) = true) :
    ∀ i, a ≤ i → i < a + k → ∀ j, j < n → f i j = true := by
  intro i h1 h2 j hj
  have h3 := all_range_of h i h1 h2
  exact all_range0_of h3 j hj

theorem all_range_of2c {f : ℕ → ℕ → Bool} {g : ℕ → Bool} {a k n : ℕ}
    (h : (List.range' a k).all (fun i => (List.range n).all (fun j => f i j) && g i) = true) :
    ∀ i, a ≤ i → i < a + k → (∀ j, j < n → f i j = true) ∧ g i = true := by
  intro i h1 h2
  have h3 := all_range_of h i h1 h2
  rw [Bool.and_eq_true] at h3
  exact ⟨fun j hj => all_range0_of h3.1 j hj, h3.2⟩

theorem Tri.zero_ok (n : ℕ) :
    ∀ y : ℕ → ℝ, (∀ i < n, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ evq n Tri.zero.cT Tri.zero.lT Tri.zero.qT y := by
  intro y _
  exact le_of_eq (FD.evq_zero n y).symm

end Erdos1186Port.H2Ex

namespace Erdos1186Port.H2Ex.R2


set_option maxRecDepth 100000 in
private def YYTSparse : List Erdos1186Port.H2Low.SparseRow := [
  ⟨66, 26, 0x319f80000127d000004df00000777b0000111e800001d790000111e043030b75157257dd000009270000024dbc00028f6e00000b9ac134459650068f75900001ab630004115880003d761261c05581d64a805f1d0c3d97800005557000036148000455510725805412f41a44f20d0fd939f5ef754d0009cb9302abccf390000678e00058db372b1b0e8d85dd9b635d54f564d09e3728332d72a2cc8415fb831000018ca4000063280aada6090ec2ca72364475c888a8179e2100002448000002c1f000007c7800001c1d0000068700000341b00000d0680000391900000e06082eeb017000010c5800002214000013c39f064820d1ea5b04300000620900000bc200000340700000bc1800001f0500000e4100c9bb603⟩,
  ⟨58, 26, 0x3fdf40000d97c00003c5ec0000ef7a000025de40001fd7800014edd453f6c57400002d5cc0000ae710000665ac0000b96900002e5a00000c1670000305980001366500005c5900001436300004dd880011096100982e1809c6c435f0000309619a12944f6c95479394445744d004cd0d30001e224b106aba0e00009f1370005b64d8024db1356a3b40cccdac005310000f7c90cbd2ad2390537e8880052dd2103ba9c080000f411f0000db07800040a1d0000dec700000b11b00002c4680004301700009984c00016512000059444f507e80d21fb444300006910900002942000013c0700004ac1800006405000028c1040693603⟩,
  ⟨49, 26, 0x20760002401d400000c6d0000109b000000e629a0e315863fdabd6000039897c2677245e000001d5c00000756000001d540000075400000494c7b828d5246b66e14698445f50d99565d3818dc724d0fc728130000bca4a04a6065243e5c8948000001d000000073f000001cf80000073d0000024f07e851f3b4529728e8af9345395d30b40e07a9770372d1f670d89da9f1359b2fd70d09e131a335fd9144c822a11a31000001ca400000728000001c9c0000082600000e091551e122351b9bec88001a1b21000024c3000003e03⟩,
  ⟨29, 26, 0xe481000062dd0085637731254e59c8450c4f711194455a8000242690000b65740074ea517e025e540f479354f7dc50c5387376964c2cc86352c87174448000007d142f81a344a29b0e90c4d6e8c390001b9cd8926c33353782e94d157fd0732108319cc4c2f97b2333db1c88800e43f2109e948028c3494c09⟩,
  ⟨52, 24, 0x1281000036750000137300001372000013710000106900167d600000415d0000275c0000215b00001f5a00001d5900001d58039e954d24a0164846e1e34710ba084600003a45000011440000234300001e4200001e410ffc3e3900008a380000da370070c73502d7f13440485733d65f9d3242b5b3302f258b2f0001352e00002c2d00002c2c00002c2b0000272a2b596523143a7d2281dbb6219884bd2005c6501f00004d1e00003d1d00002b1c0000171515870f14000053130000241200002411b4e2ce0cd425f10b0000610a⟩,
  ⟨47, 25, 0x4e040001a30009ede9750004a530000015d7400004cb80000045b47f563278000351240f8ff290352c38473673eba3000001d14000006840000034100000f1d0f53e18e4000a8e7016943f370001701b00122d4d401b6d468652bf833490a569916cdbdcc0616ece5e00000a2e00000196800000cb0000006560000032a0000081211214a88ced12a84458e42321444b7b10000001c7c0000083c0000031d0000620b00001c45400000a280000031300000189000000c47463132183c1d550b⟩,
  ⟨33, 26, 0x7181000039a00000041750000069b000002e6b0012a91823d14325f11b0641780000175d000007d495482ce510c7e885414eb6034f287ddc139397d334d19fe3a93098b45a4b000476128187f7549122e7b1200000013c0000058ecfee0323a0b12cc8e59e2c4a3815909f8dd0c6a003637d0ac8d65f2e4f3442f4f1ccdbbdcb6326477b2cc400000325⟩,
  ⟨33, 26, 0x4281000036e00000051750000065b00000306b0012bad826d03a65f127b6a97800001b5d0000065488cb85d514f0594941e779794f1b2ab8d3a89afe04d2f8d8f130f7e48d4b0837f4128000218490e07031200000013c0000048ecbf9c703a277255ce4c2ceba380000b34dc0005d1360b12604d5a713473422c67bccd2cbc51322972308c400000325⟩,
  ⟨35, 26, 0x1e81000023e00000089750000045b00000426b000bc2d80e047bb5f0a425b97800001c5d00000514806505b5160d9f4d42b805f24f1404c0d3b62e91a4d667b96131619e954b1173c91280001ae490eb5e29200000013c0000038ec0001aa3a3bdea90e4c395e5380000368dc00020a3611082a8d48fdb3b3425e4b94ccea443e32066a418c40000022506becac8c01494322⟩,
  ⟨47, 26, 0x3c81000083200000006770000031d80000066e0000021b400000e6c00000258800000657000001d5800000755000001d5000000e53000012148000459510cacfcd40000edb4b00016752a4aa0c6490c25a252000000740000001cfc0000073e0000020f400000f3c0000130ec00004a3a1819b40e40002ce380000990dca2f43936000839cd44287ff341a3c350c8199f7d31000001ca400000728000001c9c00000b261112f349433264f2406078e48c0016432178c72c45c0001121660952f43456c2530c⟩,
  ⟨57, 24, 0x25810000057800000e770000127600001a7000001a6f00001d6e392be96d00000e6c00001d6500002464000030630000b2621ba6bb612a35ca5e000025570000285600002955000029540000925300013452000ac7512d6766508c52954f3be7694e0241354d0003a94ade8ec2490e0b1848000039400000393f00003d3e00003b3d0000183c1c993e3b0000e73a308afc397466c73800051037515d6136001f433501892e34000046290000462800003e2700002e26000028250000452400008b1b00008b1a0000bc190000b3180000bc170000cb100000cc0f2080640edcbaee0d⟩,
  ⟨50, 26, 0x81fc00000c78000004ddcd053dd76000004dc00000136f0000065b89fe4f26d0000599b000012d6b000005d9400001e64000008d8c00006b624f05779840000215d00000515c000014560000051540000145400001214c0000e9523829a894417cf13502795c6d3c0005ce4bb29ddd128000018400000060fc00001c3e0000058f40000623b009696ce919d3793904e942ce0027778342cce364cd0e11753203ffd38c4000014290000050a0000015270000030980000331b00000cc68000025190000090600000221000000883c0000210e⟩,
  ⟨41, 25, 0x3f1b12810002fcc00006029fc00006cfa00293c7c0000243d8000155e800012cf252faca74000024b98000145c80000a2e2359f0a6c13db4ab5eac9225a8000128d200008d6800002f33800017998d4417cbedd0ca65ea6d57eae916bc79700000bcb60000275a000012ac8000095613422ca9a0039c14c0005fb25c8d0e812acf1cec8a53632844000013a180000b1080000588200013b384cd59819c7353f0c800006c360000361a⟩,
  ⟨42, 26, 0x15117b60455acaf80000047df8425e747596abf11d0000163730e62cb9c835ede6710000069b14f08236bdd5c6fda80001236900003c5a0006023600049ef17d2e712d5ed5890c1740001815c045cbc16c00028a5115f193142a418724f5f1cc513b041ed84d36420b1324964614b6ddd5612b63306545187c9d510001e2a4300005d108000174410000128e8d51db93900008bcd87288663500de35cd073299d3348e3904c95edc62311978420b426750d2c⟩,
  ⟨52, 25, 0x3163f0000049f40000a6ea0000d0740000133980000c5c8000064e20000196b6bc83c350000095a4000048d000001a6700000d330005b91800031f4be1bef175e6f7fbcae9fc200972773b96b60000a85a0000352c80001a961a9f2329e47000a4e000665a6562bc792c0007269400462c467c22c5228000101100001a2860000ed42000076a0adbb9f4d1ce3b5464946035311fed5d980000224bc000ed25c100d1f2d001c639615e0924ac00b9225424dbee1f04aa7d8f0002edc740003003800000c150000610a0003acc4c1892cc240c37bb11⟩,
  ⟨48, 25, 0x3a0c183f0000049f40000b2ea722cf674000018398000105c8000082e20006ad6a000015b480000a9a0000038ce00001c6608e09aae942e38971672ca0b60000dc5a000053ac800029d601ce07ca00133f84cf9eaa4a5a49b88518e6b1da8a00004744000074218000399080001cc820020733501f05a9a36d0058c8a5ad6e627f6a8e30346e6b97c9400f4b80007205a0003a12c0001c0158001398a979437c401e99761f0003858f0000dbc740001c63800000d150000d70a01711644c0644e0240331ea11⟩,
  ⟨49, 25, 0x73f3467e0000093e8000165d4e3cd30e800003073000020b90000105c4000d6ed400002b690000153400000719c000038cc1104175d28b623ae2d2ee096c0001b6b40000a759000053ac00d5b5d340a7ff499eb02314b49cc95231c94fa514000090880000e843000072a10000395047065ce66daf5c73231a1a118a33aba8c0cd961c5f25f7472e0001bf968000e2cb00006e8560004d82a079f5311df84190857c81fc401d8c401f00035b0f0000d7c740001c43800000d150000d80a019ca104c045a7a2402342111⟩,
  ⟨55, 25, 0x282040001ff0000001b770000093b0000089c0000044de0000226e00008bb68000035b0000034ca00001e64000012b180000e1883c61bec00009e65f2293de2f00001395c0000d2ac00007255000039aa24efe4d4c928e76a49df2f75158180ca838b4ecd3c001ec2980001644a0001a0a4af72af52000017c800000be3f00032a1f01ee0a8f5b554e67915fbc63b0442459d16bc9b8e41c282470000312370dd4ef1b0877e44cca43c906409cef331000048148000240a00001624e0000b82610545c92eee8a1c9041cc4c460000501b0000280d0000380640001be3000004417⟩,
  ⟨52, 25, 0x504080003fe00000036ee00001276000011380000089bc000044dc0001176d000006b600000699400003cc80000256300001c31079d7b9800013c8be3c2f115e0000272b80001a5580000e4aa0000735449d95d29924db2d493c4d76a29ad8fe5086853f278003d9d300002c89400034149557bfb2400002f90000017c7e0006603e03deba1eb6ac150f22c2526760885bb3a195f631c8386adce00006246e1bac5a360f8ba0998000240a4000120500000b12700005c13082ab2c97770778480000501b0000280d0000380640001be3000004417⟩,
  ⟨54, 25, 0x6910200010e8000000fbb8000065d8000046e00000236f0000103710faea9b4000020d800001e65000015b200000c18c0000aec4000090610098c130000200d7c7234ecbc000044570000302b0000199540000d0a9c3482f536e0cbea92ec330d44508932a0ca07854f2d64dba700004f12a3774029361e68a4800005ea000002f4fc0027fc7c000fe63d36ca559e1d751d0ec000fa67414efce3900014c9c0000660dc0066b66a26bb18334632be190000190a40000c85000008c270000581300001ac94000052480000771b00003b0d00002fc640001903000001d17⟩,
  ⟨51, 27, 0x14a040000063f800000778069cd82ee281a945d800006c3800000d86f0793b68dc1f45999b400000f36000012a6501b9132c80019c6d8c00006ab1034130261048308ac01b4a7c97c000058ab80005d1560022c42aa0a29d31513ac929298f01d115230fb9c4a247e1e0d40b42efba78a340fa4e238aa76953cf25152400026f2000004db3f0a6ce547c0552284f40000209e000020f3b1a380287411dcec8e40000889c0109f6c3306f605464167fc6cc400187294800314f2806868ae4ee5777dc980000041280000aa1b0000154340000214640000418c000000917⟩,
  ⟨56, 27, 0x80fe0000069ec00000cbd000001179000001af00000039dc00007cbb0346896750000034e80000035c0000006b780000106e000003adb1e61c8db042a4413580000126a0000020ca000004d90000009b1800001a620000226c254a887980ed55cc2f8ef67bb5e0000018ae000002d58000005aa800000b540000078a413822e94540344928298d2294f3aa34689d6b57f5134cd764b261ac157b4b21d6de094000002d000000059f800000c3e00000147a00000a0ec0003079d0520fec3920fd3f86835811d4ccd1b90619042b76531000001652000002ca000000593800000726000001c360000038680000060c800000c18⟩,
  ⟨35, 26, 0x32810000646000000b77e000004df40000257c00000b9ec00002f7a00000fde400011c760b759a5d550deb6740000061cc000018720000061c47d7f406c3d30641ac016e8a6a0000065a40000196800000659c00001966215bf7180c39bc65f1e5cec978240cb9511726e414192651f4f45145713a8ff79b4d263300130dee82c4b000124d280000fe3a42e97a8d0627f2e31⟩,
  ⟨46, 26, 0x79600420e907e6b1b7d5d7641e45742d1a0bdcc8bef567223e48a9c40000136c00da431aeec06f96a00006fda40000a96700002a59904961e6023eee497817d7f25d00000f9700000345b000039d68000062590000189600001d6510a93dd1419ca1fb4f58139053a34f1034d88c1de5332f4d274ba41df51280000114500009f911978ae24321f31cd0887c5ac41000e77cd680d2933480e1710cda7177b32109ba1cc59aff762d26c55f0b00c85b02b000064ca80000071f0000040740000141c⟩,
  ⟨50, 26, 0x66df800000f7d0000241d40000c374000009dcc00002d7200000b5c400002469000008da000001867000006198001598600002ab57c1ca6e35e1e62d357463856a5c14c598d6c00009c5a00001d56400007558094737d40f186c84f313f77538606e3a4d1e535513112a5054b00002951c0000bd465f3070d140000544400002050c00009e420000279040acfbd39000043cd80038213500d49f0d013da11310002e04c0d4b9522fd103740b80004032d0001070b000045c2b0000548a80000f320000069c7c0000621e00001787400005d1c⟩,
  ⟨40, 25, 0x443a80002c1d0000058e400002c71000011b480057d180000f92be16d7325e0de618ae8a5dacd700029c8b600009b5a00003b2c80001d96084fcb4a0c807344f2d3f7026917f2153126d074960000b34700005e2322f7a11140000a68800007e4300004da1000026d0400ad486a59ea84320b431e98cd64ff4c09c1aca5f16a7e22e0001f7968001098b0000990560001622a0000fd0f8000194780000ba3a0000561c⟩,
  ⟨42, 25, 0xbcea00001c7300000f390000079c40001b4d4000018690014213000041997c54e384bc2815d85d1274992e00001f56c00008eb4000042590000212c0b65629380df4fe9a28e7534c000745a580004fd1c0001a68c2dd2b34500001422000010d0c00007e8400003f41001e441a8548444d07e2f6e668502803251cbee18e69333cc0e599d65f2f54202e0000541680002a4b0000158560000682a0000b38f80001247800007c3a0000381c⟩,
  ⟨43, 26, 0x5e750000071cc00001e720000079c40000d96a0000061a400001366000a231800010715f0cb56b9785041635d127340d7000007d5b000011d68000042590000109603726664e01d59253453d3c14c0003a112c00014047000034d185b9ee34500000a1100000434300000fd0800003f41000f40cd4201bb13414a47e4ccb3021a32483e5e8c7349d093039617fcbe5eaa712e00002a4b40000a92c00002b4ac0000682a00005a07c0000491e00000f8740000381c⟩,
  ⟨47, 26, 0x1d3d5881000054a0000001e770000059d8000019700000065bc00001d6e0000555b40000116c000006d940000216400000a58c0000346205a37ad780000325700000ed5800003e5500000fd509f1ffc530d2ce6148013ef6512cc87c5409f63d54f0ea61d138b07e284d04166f12463a00f48000013d0000004f3f0000564f88f4ec63d29a939cf0d174633b92b7dd4e8df10e4399f26930e0eb2731373679d70d8efc7fe358e0a92cd00000392900000e4a0000047270000218980000292500000dc900c9f9423⟩,
  ⟨46, 26, 0x771a0400017b8000000a5dc00001d760000075c000001d6f00000a9b80ce23f6d0000051b00000226500000a1900000306300000a18852b9625f14753597800003d5700001555800005b550000175505a83f353029f4214800149b5107b4b7d40632cd84f063aaf9384c2a844a31e9969242fe31a4800001790000005e3f20b39fcf89db9ef3d3c5665cf0e3de503b9b8e6b4e8edd29f39adc7bf0e1197e5d378360458d91ae7e3350000108a40000422800001489c00006f2600000689400002b24⟩,
  ⟨47, 25, 0x73a040002ad0000003377000010bb0000089c0000044de00002d6e015468b68000051b000004eca00002c6400001a3180000b9885a4766be30a20b5e0000212b800018d580000e0aa000074541845a829814a1d948000c44a2148db95037eb0fa789851f138628f94945aa857490b9f53a400001a9000000d47e4381093e2860059e9d12870f0dba912773a732a3a3084fc9cd5410d0e110e7ee6efd178f364070311a8000130a4000098500000622700004893000004c9400003e480628cb23⟩,
  ⟨46, 27, 0xd6d1c0800010f80000001cfe0000025e000005bbb800005c760000070e000000e1bc00002c3700000c66d0000032d800000e994000017320000033630000052c408dba717c2457222f00000535700000d8ac00001fd5400003faa10b48f0530f817daa4129c3154432484f2796e2b664a03cded692120f91d2000006fa000000df3f0b19f2a7c4901134f492253d9e15929233b8af1d56746a26988e6d7dfdf1c211e4103768235b66c0000180a40000301400000902700000de4c0000024940011689183cb9cc22⟩,
  ⟨24, 28, 0x6c1810001a908026117687f01efb6c7714419d676000007f6e041bf196d00001366c000031a6100091a160001993a5f05cc01a5e15b38175308dbfd4522b1cb174a06316634800000af4000000af3f000019e3e2b8e67e3d097c6323c23dbb4d3ba1666133a3c688a239⟩,
  ⟨39, 27, 0x336728604007aa84026574b77f0004008fa0002585f00b008d3d80047d67a0006e14f209a5d21d0000c24b98239ba770046c686de04f3c65b81091b3b694c8fb26c1613402d62f39761a80008e43480013e2680006654ce000cf819800cef7b081684b2602b36ec0be1a18fe178b8ebfb2e8002cab5c955c59c96553aff128b0cc94a487945ec48002ac3a8e1d3cc590039cf411f800c61f3e2abadd67a77e7874f0c3b1431dd37a7ec3a⟩,
  ⟨41, 28, 0x1cec89c8109e404280000178d7f0000d3d7e2377e757b289b7ed7a07534ce790eb8ec87503ef2d8740672e77730002c816d210ef616c068adb16b000083a6900006c1680000ca2670000cae6607157fd6403a99b86307cf2eb620418f4a6118b90786067d05b65f21a7edb5e50639595d21d4acc5c0001cda5a9842ed94b3ddf77b4a5ee2c4c490740cf3481c7b047440001e2b400001e583f36183fa3e245bdfa3d018aee23904320a0320000de72d00018382c0000a7a2b⟩,
  ⟨48, 27, 0x1252f79020c82fe1fc1a044f3d852f1ca7a08a6162f20acbd15dc64b016ba94000e974033cfd8e6100dd05c01d49853782095096e18e40f6d81f735f1ac4289703502471946903558ced009b403d9c180867b301681c5650b7a0e6c80d801e98c20328eb1080f7f561149cabcc0862fdb57c8ed12a2f25a983a5d13d9d7eb806540ad681c088e2c85e7c79585ac2ca2991b5c5252cb2bb6e251574cfb491084de090220a5051c1869602286bd91c4405cad0e800bdb284fd1eb27e9f02fef7d39194b2c264000f2e8bc073013170c7496c2d⟩,
  ⟨43, 28, 0x9de7e00000437d00000517c00000177b000001b7a000001d790000022761572a5e75359c408740e356117300007ec7200007bb7102063726a07088cd69018ada668022e42067045c5766616a35a2604e0975a5f22886375e45fade25d00000b15c00000315b05506585a09cb8ff5909c95375805262f74f4d56bb14c85a376b4b2eaed1e4a248caf849067b3f94811623384400000be43000029942000029a410281521330bbbaf131000040730018518a2d01730cc2c044f62e2b0be41c12a⟩,
  ⟨39, 26, 0x4a7e000009df40000257c0000011ec0000047a0000011e448654d750000359d09b3fd6730b12f7dc82ec1bc7100000eda86359ff690a4f451a027cb736713e57ad98003f9d60787f3c17cad01d15e0000345740000135b0000789680001eb5900007ad60673a374ff7291c5350281514cca582512cc9e95c4a00000611000007f43622fa050988c78b4100169d4d0aff0df320001ac4b40007932c00068dcac0006622a⟩,
  ⟨39, 28, 0x1f7d00000047c000005c75008e95d74163eb2a7308fc7957209699067100000376a053b3a06900019f66800000766700000766600000315d00000135c00000495b001627d5a000047c59000047d586e3d6b14d2af80574c59841be4b0091e18480000010460000012454cb2b1444804ce0a431f37928421f3c2df4100053cc3500195ea3404c355c330c2718d3201a533d3100000132f000002d2e188a5b32d0fe7d972c14fdf322b19bab482a⟩,
  ⟨38, 26, 0x75f4000027750000281cc0000f67200003d5c40000d26a0000249a40000916800001059c0000416600058757c3170c15e144d5e9740001a75c00081456c0005805a000073d640001cf5850397f5386dd9ec4d22dcff9311a42b54b49247751b4d7115455b14e19126340104312d1d41084b898c410006b54d424c146330bde108c4005b0730001913cbc00064c2e1433770b45fac3b2c151dbe8aca7bc3a2a⟩,
  ⟨40, 26, 0x6df40000257500001b9cc0000b97200002e5c40000616a00001c9a40000746800000f99c00003e660c01d8d788abf345d000053d7000045e5b00008656800011459000045160d4eb2d4e2acf6993401013c4c000b9f12e98948e473f3b6bd1b1fcb434545a6d751233b767430eefe7d083b50e14102dbec4e400197c3505d000cd033f69c330a7f240c546c0e8300e01ed4bc0003f52e4ec471cb475e8662c015ebb4ac5760992a⟩,
  ⟨40, 26, 0x6df40000257500001b9cc0000b97200002e5c40000616a00001c9a40000746800000f99c00003e661389c45788a86665d00005397000045e5b00008656800011459000045160f3f8704e2b669593400ffdd4c000b97d2d1f66f748a640ea11cfd2c7246c7fb531151691f2448cf92dd0c3b5448420ee2719040b82a2390006620d41a7f5d340f7c0e0c5468f94300dfb9a4bc0003f42e4e4a7f4b477c4442c015fd68ac5728bd2a⟩,
  ⟨40, 27, 0xb50200002c600000003bf800000678000004aee0000051d800002538000004a6f0000082dc00002f1b4000006360000032650000076c800001098c00002931000011f570000910ac000250d5400059eaa394d8495334b60b0a53ead441441e64e2a808a32a14f07a25949c00061c93000039220000071f3f00063927c37c5cccf40000aa9e05295263b11f5eac741184c9ce40004bb9c0004c58370604d986c0908ca4cc2ab0c399010213b31⟩,
  ⟨39, 27, 0x11604000003bf8000007780000052ee000004dd80000313800000626f00000aedc0000f9db4000005b600000396500000a4c800001898c000035b10000565570001a26ac00073ed540012ab2a3f1154e533a357dca508d973d441f36802808d996b4f08b9df29c0005249303dbbed2007c31c03f0bc0ed87c262784cf40000d11e00007133b156ee98742d6b884e400021e1c00002c7370000ae06c0008f48d40fcc77198449bbd32⟩,
  ⟨38, 26, 0x10a040000077f000001de000002a77000004dd80000697000001a5bc00005e6e0009ad9b400000b6c00000f9940000596400001c58c00007b6200035055c00270f56001b7255428a99754f7501c94dc1ec8552b7ef4e5466b367c502fa5cf13d11985a4e0005d313042a923401199980fd0dac6d3e1f18cdcf40001913c0000d44ecca24a43a303ada4e40002a8380000a18dc00049736021e068d03ff89832⟩,
  ⟨34, 27, 0x20c080000077f000000ef000000a9dc000009bb000006a7000000d4de0000181b80d8e4db6800000b6c000007eca000016d9000003ab1800007a620002692ae000ba5d582179eaaa8d72a5e54f3b6f26a6e05d0e14b1183342884c8c12503cdd8989e63cdb613839d280a006eca4c3f41441967c3cc25e4f40000c09e00003283b30f56e874441b974e40001469c000026d37⟩,
  ⟨30, 28, 0x127f000000e78000009f77000003f7608fdcb67008faf0b6f1e29e196e280f27c6d09cdc6e6505effcf6403513246311a15346217a199d6138e8c95573e39f83563dc508d55788aec354c276e555365f04ca5242afc7d514b2441b50019482b4001951203f168d3493e0339c053d00000123c00000513b338729d3a13d025d3915fa47d38⟩,
  ⟨33, 27, 0x7b5cd47f000003cf60000061e8000009bc80000527800002d0ee000031dd81f75ee3803ed1376f1caf52edc3b112d1b400001d36038f2946501d5570c801817058c422f75b10a377e86135bdd56ae74d7f4158e148dcaab80334354cc1124ea6ccab0d148dc49c5a8800013f40000027e7e1e79fc4f80000b49e822bdc13b3779340742464f7ce43a18a19c000005437⟩,
  ⟨36, 27, 0x873023f24badfc065a8abf17e41657b0c69468f400d64c9e44ebd2b3b00002947400001b2e622caa11c045c44bb78c2cbbe6e2ffd128da1e8cb71b024499fb580001f06a000659eca0008c0d9000033ab185cfab5629cffca2af0a8b43d597271e0aae438086549510194a68018ff1482c2999a400011ca40000239a7e3c57620f83540da1e80002b83c10d4f0e76f80432ce90e70109c800386838⟩,
  ⟨42, 27, 0xc4d8cc0a1afcad7f302f94efc1421699ecdb1a1dbd16bf64b7908d6886ee0565025d80046b8ba8709da87401670f8e42561905c05e8f8eb7866c4036e29818f2da868f1adb04a097c3582843676a033eef6d20bd22f1a05a6b64b280f0c62630bd7cd8ae0a2441d592f43442a8787b98548fe08b8a63cc9165241d7b38a400cd42b440278bec86040041d0807ee19209b71a7d4030ade687e59f4a54f856e2331ea23d3443c51b190e772973060e92afe581cba6f7cb38⟩,
  ⟨51, 27, 0x40463a604efff21c03106b0e7f37f797cfc0e5eaadf4302d2e3e0c5974c7b2a1b9d4f47fc8bfde443515ebb8743ad87650d9186e82033c05cc27682c389123ba77024e9888de46d4b55b8fd5aaf36a7c67fc6c3e76054d66d3c5cda86f43c4348a486746808f5d38ce15ccf519852da05b284dd9b0640b9eb4ac61f5d8518824cb74ae843f6db5c0ea2a2eae1d64139585a923baa9fb538f5448a04289225cac2d206d8c1aa305245364309d9c46841314e1504a7309ba01339cce3f3f3954a7c33a4dacf52bce551e309dc5b3bbfbe4ee74be6e098e656c3849c05de04b37⟩,
  ⟨45, 26, 0xb295b3816a130fe02462d017f60ace8df8d4f2dc7b3d55d2de8688ba2790fa929ddc00928e7551a3b69d02bf9b3731c9acb9b8c6d17b6d7080429b127aa836b536acdda8da60a169131cb9da01fdfa467097bdb59841d2316506ff8859025b468635b4c8bd68c8426b593896e4d6039c39c570ebb2b159053c7f5554c542d51127cc2492a4e9b52066d13647129cf8d14339a1a420cbd1e10480036840198ca7cfcf321ca3e11b9840f59534843c4f37ddceef6b5bb3a54fe5b4e5b745e238⟩,
  ⟨41, 28, 0x10f7b8a810d4d11f8002605b27f000e4037d12331927b1f66b077a3112fb779001d8a0770005feb7524cc9c57400153037100019316d545096d6c268af456b1ec73c46a076642e690547d4668001afc367001bcf1660a45cc965000ab446346fbfbc5c80934635b06510bf5a0aa5d5d590aa5f8a5804c7e844808cc2164700943874617ddc914501088d2440b32b4643015d69d42014fc0d4104658a63f22d27083e21e515f3c06e7a173b56069c23a1ef6691392b0831138⟩,
  ⟨48, 27, 0x6aa702004689a002bdd6abf87fe4727e08e4314f62aa24d5e8cd383fbc8003782751b1371ce80003f55cc00b7bab9018a46171000228ee00004559bcbcb6adb607b91646b47e4712d4163a0b5a41bede4b4029fdf7670a9a67eccbbee9317a641a2eae90a4c0a5c517f67cb61d559196800ebee2c801d67f580003b8eae00060e958000eba2a91e73d64907cf47a9048773b11c190884230faa8dd4511e63e4887d7cb210c2afa46a1058b562410003d60800007a80fc0018819f000144b3d0a68f4c788518a0ce875cb8e1c84e46f938⟩,
  ⟨38, 28, 0x27ff800001a0d7f0a8348d7e07431c77b14dd2367a14ed4c9790000a5c78000056976000125e7522baf2a74139cd5a731d0aeec721be51b47117ed1e06c0d4fe006b34de84e6a0ffcbc26908d92a9680000c21670000c19664848edc609d19eff5f49398ea5e861e8495d32604675c5d1a8e65b13110ef5a000237a59000237c580000713491f09d77480256ad6470e2579a460ccb98345053a096440a4ea7b4300021183a09df14439⟩,
  ⟨46, 26, 0x2d8dfc0001177d0001b59f0000ebd7b00145d5e870cdb879000120de000033177b63f3c1d910c00b757707c69d00003ac7300003adc80000ec710000551c00001546f00004adb914393f6d3b6040db00007a86b97ed7c9a800016b690000535a00001286700004a1985878d3640e3fc358d72675a62b7c0391854f964460f403aad7d793c865ec15ec1974d4811c5c00006bd6c0002325a00008456400021058000141129ccc2af49001e2a120730396472ac13b5100001d74300005910800016441⟩,
  ⟨40, 27, 0x7721b0fe0000235f4000051be015e4e97b0000488f400006ede52874983c0dd15e8770000a3ce0000146dbc865638b74cbbb386d00000c8d20000191a00000403380000806602fb0e4ca2fa49e9902a0e69b183d1d1962296df64c18ee95ed7cb918212f223baa65d0000152b200002a5605ec17ea81e12c464f1e807a69c37cbb7130000276a59d2d8874acc33d84929b9fe29221f74112396dffb6460983e168800002050c00003f21000007e41⟩,
  ⟨40, 26, 0x845de5fc0042ed7e05bd729f405c8d87c11512b5ec220a4f7a0dede39e42a1b77780320fe5dc001d7976313abd1c0ba548e6f639ba4db81324cd67056e6d9986aab1f650c227b590128f7c6319a9da9885d07af61207be2d808eec6e5f35196d1788471cd5d024b5e96d1b35e858106dc9544307bb2502e8e1a53c935c464e297d8e13447ba894c71638492c006ab44aa14bf492518d287488ced9611cf4e88b4606e594d100e219043⟩,
  ⟨30, 27, 0x24c3aa3e8360df17c0000028f6000004de800000b3c800007a7300000e2e400001c5c40000523480000b46800002e0ce00005c5980002e5b00c16b345e0000188b4a0c11c16541dc8aac05e37744e36c2c009a51c4cf1301c5fa225860506c4a938c2949293e809121d0a5e72397fd1ea46016728e8800002ad0c00003fa1000007f41⟩,
  ⟨24, 25, 0x78b4e3e9b94425f00004f8e6811b687241d0e53880002cda4000168d00000d46700006a3300000416e4922beb4f6438a597b28d62c3c828713c0d429a9a3d55fb4c6f0b9c25e3da76126473268917b408747000023220162dbd0c0001368400009b41⟩,
  ⟨26, 26, 0x81f80000357d000001df16d146d75d8bdf05d0e263a9731f122d5c877fc3a7160258e9a48c91ea680af50c59c57a878660cd3769780000125bd3b36156b1def8a59c77e61d6052e6d94e75a1ddd34f8fb224c3220e092c00000545000007510000096430ae3951082b91be41⟩,
  ⟨34, 27, 0x14f292bf00000117d0000006f816db6bdd4312a1f3a000003f7300000a4e40000149c401967cb500000516900000a0d000000999c00001333206cd065f12fd8c4bc468ba7d7400000c2e4bd3c8f5b2d990f2b443bf42564879f1f2c00fe9de500adde2c9811588452c55b2f02507d9ea44902e4b429000012b11c000020a3000001c4500000b68800001e50c0000dca100001b941⟩,
  ⟨31, 28, 0x24ae4a77e00000227d00000037c00000267500001657400000c273000013c72000013b711ccb9e66a000008069000007e68000003f67000003f6600000b05d00000665c82c05cf5b253e7965a22b15015922b51955801543b1500ea0f574d214cebb4c079749a4b00e75324800000b4470014ef446000009445000007244000027143000076a42000076a41⟩,
  ⟨27, 25, 0x71f4000006f800002c7500007639800048dc8000242e2a0fd936a00004d348000265a0000076ce00003b660001952edf8b05573a45060b652e0605a2082a9ac901efc560235e2ca03b88724e1fe9a8a691941113000014c8c3a728f450000d8a20003b710c0022fe8400118041⟩,
  ⟨27, 25, 0x71f4000006f800002c7500007639800048dc8000242e2a134b86a00004d348000265a0000076ce00003b66000195aedf81be573a4f452b6530b645a2030f1ac90263d560235ab4a03cc8bb4e1ded34a693795453000014c8c3a8ab1450000d8a20003b710c00230a8400118641⟩,
  ⟨28, 25, 0x1740800001de0000078ee00001776000063380000319bc00018edc02bbe36d000005b60000169940000d8c8000085630000773100002c584ef284ac00019515f15705aaf000213d5ceaff88ac51bcbe553a17cbaa044c3594c000238a400103951cf721b284df75013d00345c9c0017e74c⟩,
  ⟨30, 25, 0x5d020000077800001e3b800005dd800018ce00000c66f000063b700a8d11b4000016d800005a650000363200002158c0001dac40000b1613b309a3000065817c556536bc00084e573b16192b148398554e67d10a81142935300008e2900040d946cc2110a12a623c4f372203a70c44b4134002fc69800010b4b⟩,
  ⟨30, 26, 0xb2040000077f000001de000003f77000006dd8000371700000dd1bc0006196e15ddcd5b400000c6c000053d947ee01a641120a718c59c18562000069184418f8a60cc866dd7dfc0c5e5e001436d5c6a8fc3563a51d8d561a39fc5451f54614c76f236523a67a514561f79c50819c4e13cef2bcf4e7e1ab11340024834c⟩,
  ⟨29, 26, 0x77f0000021e000003b770000059d8000fd5700003f1dbc00f8a46e0673efdb400000a6c2381dcd9497b64c6413f85098d2477b562a774871856d95e2608470e397cd10a225728664c1588c338c553cc3bb550261d8d5300054dd486d8f3351307926d4111524b4f1164c5d380011234c00001c52422051c48⟩,
  ⟨26, 26, 0x25fc0000017b0000005e800000f780000065dceb1ec1703acebd1bc66b17d6e0000105b4a89462653c50221907239b6634a374b5888f46be617567d298000014b57000080d580002025500007bd50000012530000999457fdd7750ca80a5d3d2bcedc4ed637fbd3460287a4c⟩,
  ⟨29, 26, 0x7874077f0000059ec0000127a0000039e40000527808eb0e1dc0000597647de4e1c11fb02d6f19a1561b80001df6d000009db0d5762365394a6f1906c78c163562a9bd8a31d8b3616855485804f041757000110d58000358550000d0d500000565307d0ef9489ec8e751965a83942d3a5024f4cb7cfd38a39c294d⟩,
  ⟨31, 28, 0x126c33e7f1005cb37b0afca7e7a000018a7900006a4760000046740000b42700000b516f000045a6e0c4ea336d00004946c00000e76b2472ef66526c1fe16413c794c6345f3c7c62a0af81761566bed360077ba775709ea70d560c94c415517be6e15434aada7531c1e21b523f7e7f6514d5c1105062271194f30911d14e5d753bd4d231cd6c4c005a52d4b⟩,
  ⟨40, 26, 0x8bdba6049ccd7f7f14e5175f80e40b17d0f07b99f0368eee7b235b675e8fc70c07919aa701e031187e77438be41d8b05be7741676af9c02f37dd6f04f1fedb86254896d1359341b00a7fe36937ce05994efdd63641a2413d8d9f49a962e95ad318413bdfe5f0bb3481780a521e59029cd4160597a0e572e1236d58a7a9525534f97655172133d5332e60594a4fc920519048435431f26724f56b5e293a6143714d3ec0919308ffc6f4b⟩,
  ⟨32, 27, 0x295020e2bed200d89f91bf80000887d0000e9af85e4d0e5ec66d3d2bd0ec3ae77900589acf0168794ddc37a4cb3b000016a7505b20bce00b72f41bc00015337000013d6d5279dc4caafe13d990ab91f631dc392b7620001598ae0000cdd580001152a80002145409c4f36a605261bd480014dea8b1d05ce508b81b749e5e412313979703da68476e5d4c⟩,
  ⟨19, 26, 0x21d4810002f3e007ba46e7f00003a9f41a43137c1395b55ec0003387a0000349e40002f36f0000691b8f45d2065466941d908490a06385d22a588103195570000aa95800021e550000829506c69a14f⟩,
  ⟨20, 26, 0x275f026040016da803025d51fc0005ca7e0000be1f126301e7b0001b05e80001db792703b05e04f84f4770000905d06a5ad2701a91abdbc00010769350f25995f6379d643cab0658f36156062001a0755c00207e52⟩,
  ⟨28, 25, 0x3cc4dfc080941e601bc533efec360117e00541fbe800ced9f198411af6376ae97a30a4313c8007701e0003172ee825fa674001bd6b98006801c800549edc0036126a00116034800b7cda0007476ce003b36667176c932c7e79d5910790aac60032295b000cd62d000638d640031c4b0001b4056⟩,
  ⟨27, 26, 0x3b53c47812316a7a033459147f450e22df8066fcb7d005d329f22a89d77b6fec949e97449ea79057e665e002c73c77012fa09d80881d0742ca4a55cc084c9f7252257f1b15735936ba8e8bcda8072eb1690ae100d9c4bcd8466a575ab9940046655c01221156c1d2ab65907c89196011177f55⟩,
  ⟨27, 25, 0x25d4956065b9ca900dba1827f58c8c63f0eeee71f4fce5b6f92c20fe7b4348a2bd13352fde4ccc9beec8aeefe753de8f03a0f29419c4403be4e0247df76f14c47db706b9471b57f9ba8d9f18a336a20fdffb3953a24d98606092ba488ad65b11d5d52d0df6629644f8ba6ae22e32256⟩,
  ⟨28, 26, 0x6a372ce060aa9da7f56b1ee5f8e1734e7d1e73ebdf198769b7b4517101e8de41ec791f99615e11e8e50764e9e49dd4f6f6c97442d0ef5cce915747236195b1c479c29e702a5d5adb863c3cd6d6fdc705b1e2069f6a1a531f9a0879306672cf8fb5984748215f2d0672578e564c25c2f2ac096c6b38a857⟩,
  ⟨30, 25, 0x722bbb029ffecf8012cf853f99659d9f862616afb83b60b7b545b893d0612a95e434030cf014275a76283e0abad9242a9d14776eee65fae7472318458b882c03e5c070e7f6da4b89626c1450fdb597b5325a82ea7d6d21c0dc8684c7cacb3cdb9601997d30bcba2860ac5b166332ad094b2fd64774f10b011508057⟩,
  ⟨17, 26, 0x4660bd7d141a5a1f00001257b0000451e8000145790a32d9dcc9f1cc0722d11cfdc4000b65694d4f161a1978e1767cbe9c4d980004465d00008896c003d8c5a552f7d56554a80a58⟩,
  ⟨15, 24, 0x30f96b7d2f28047c00007a7374be0b726de55171daf1246950d4bd6873571067e6a31366000262600037cc5e0000135b002e245a3c378e593c0b9958⟩,
  ⟨14, 26, 0x449f400000a7c0000d1dcd3536da724e1683dc73f33c469453cba5a133980d6799cd2699814dba85e00000b56c0007295a000191d6400064658⟩,
  ⟨19, 25, 0xadf4000006f8326c787400614e398078fddc80843e4e3d0de7a6a00023ab4800120da000014ace0000a566000627afb6dd7ed780fd8ecba0004125cd69eeb2d9d418156a355864b31a6fe858⟩,
  ⟨18, 24, 0x2b7d0000037c0083cc74003867730ebd287205f19d71be6ba66a000491690004c5680000a5670000a5660012075f0688f15d0004425cf420175b3edda25a7880275978e78858⟩,
  ⟨16, 25, 0x15be800000df06d3dc2e6009efc72009536b882edc61a8000a32d200061168000053b380002a1987f204eba0006905c9f51e2ad9135ac5683ed068b21f197d58⟩,
  ⟨16, 25, 0x133e800000df0001488e6000b047200056638800064da8000274d200014e6800003133800018999921fb8ba0005c65ccc9eb3adad0986d68b6b5dab25b3e8258⟩,
  ⟨15, 14, 0x688102ba000077f001de0046770051d808e700239bc0636ed1f5b400b6c00ed940446401418c06662⟩,
  ⟨15, 14, 0x688102ba000077f001de0046770051d808e700239bc0636ed791b400b6c00ed940446401418c06662⟩,
  ⟨14, 22, 0xfe04000077f00001de00003f77000055d8000b1700002c5bc0008e6edef261b40000b6c000139940005b640001c98c0009562⟩,
  ⟨13, 26, 0x87f000002de0000030770000031d80000c0700000301bc0000b76ee39a519b40000076c00002959400007a6400002e58c00006462⟩,
  ⟨13, 23, 0x37b000006f4000009e616ac2bc000026774b030ce095c3d9bc00032b70000086d00004eca00006990000093180000962⟩,
  ⟨6, 25, 0x51eea7020003ff80155335bc6bde9ddc35e4f2cde00003365⟩,
  ⟨14, 25, 0x19d62cf02d44b51809197353fa99bd59f844a65cfa4d337f7c09f5e5bd8844d9de453feccf01122047113ca6eb80296cf194291866c6001c8362⟩,
  ⟨10, 26, 0x56e4796063d5f9380276db6dfc7995487e035a64df46b6f287c0001bb9ec0016e07a0024bade4328d2b62⟩,
  ⟨8, 25, 0x5de24dc080153f6000036fefe00971d7e48f6fa3e9a1c8e5f00031c2f14bdf1b71⟩,
  ⟨6, 24, 0x82810333868093f2727d8da9707cc1b46d72c613aa71⟩,
  ⟨9, 22, 0xa20487d00001df2582ac7373b969c9b6a9c710004fda400166680004b19c0012d66⟩,
  ⟨11, 20, 0x21810029180000567d000047ce9dd0730704272020367100077690007b6800052670005266⟩,
  ⟨11, 14, 0x353800101f40037ca8c1cc5eb721639c40106a01c9a407168010d9c04366⟩,
  ⟨10, 10, 0x6606e0800a9f579733e5c8f8711c9a469680e99c3a66⟩,
  ⟨10, 8, 0x3781ab80a577337634754d704d6f756ea46d0f6c⟩,
  ⟨10, 8, 0x3781ab80a577337634754d704d6f756ea46d0f6c⟩,
  ⟨9, 8, 0x3a819c80fe772476e570e56fd56e876d0c6c⟩,
  ⟨9, 8, 0x38819b80e9772476e270e26fe06e856d0c6c⟩,
  ⟨9, 26, 0xa460d68100013ce000000127f81cdde5e0000090770000125c00000486f0000075b80000096d⟩,
  ⟨2, 9, 0x18ef92a78⟩,
  ⟨8, 7, 0x30fbadf01bd837a06f231cc6b90d71⟩,
  ⟨5, 21, 0x16f4547d00002be0002ddcc0038ee4001c271⟩,
  ⟨5, 21, 0x4b7d00001be35f209cde22ece50fcf071⟩,
  ⟨5, 18, 0x217d0000df015d573a3ef5ca806e71⟩,
  ⟨5, 18, 0x217d0000df015e273a6c41ca848271⟩,
  ⟨4, 9, 0x18c0a520272ee2176⟩,
  ⟨4, 9, 0x18c0a520274ee2176⟩,
  ⟨4, 22, 0x126040009580807d1ddc0001f76⟩,
  ⟨5, 25, 0x1da7fe58178660c400000039fedda9d0f0e0ea9277⟩,
  ⟨6, 25, 0xd4f84d0280470980000043bfaaec28df736bc04f847a0bf78⟩,
  ⟨2, 24, 0xd8275b7d3bb4a87c⟩,
  ⟨2, 22, 0xb99a31f8000687d⟩,
  ⟨3, 24, 0x628100076c80b313e97e⟩,
  ⟨2, 8, 0x2f819e80⟩,
  ⟨2, 9, 0x6d032f80⟩,
  ⟨2, 9, 0x5d031780⟩,
  ⟨2, 7, 0xfc0e180⟩,
  ⟨2, 8, 0x3a819e80⟩,
  ⟨3, 23, 0x212e5e06cc019c000003f7f⟩,
  ⟨0, 1, 0⟩,
  ⟨0, 1, 0⟩,
  ⟨0, 1, 0⟩
]
set_option maxRecDepth 100000 in
def YYT (i j : ℕ) : ℤ := (((YYTSparse[i]?.map fun r => r.entry j).getD 0) : ℤ)
set_option maxRecDepth 100000 in
private def OOTSparse : List Erdos1186Port.H2Low.SparseRow := [
  ⟨6, 3, 0x23dc7a8f342203c06⟩,
  ⟨4, 2, 0xdef7ac1f06⟩,
  ⟨2, 3, 0x3bdf7a⟩,
  ⟨4, 3, 0x8f71e983b06⟩,
  ⟨33, 6, 0x117d39f10734dc937141a5068459d1661d6e45a99666582112143850a141b8b6f2cbcaf32a147d01e5875f1c2053613e04b811802aa092c1cd06⟩,
  ⟨33, 6, 0xd7d19f0e7341c907141a5068359cd66316e45a91664581514844590e142850442e84b612c84adb2a2c7d61e6c7661c3453e13a44a9114428d09⟩,
  ⟨86, 24, 0x481000003800000077f0000047e0000277b0000227a00002f7900000778000035770000307600000475000011700000116f0000196e935a9f6d00002e6c0000056b00001c6500002064000027630000326200000461000003600000035f0000035e0000055d0000085c00001257000013560000145500001454000047530000085200000351000003500000034f0000034e0000034d0000034c0000034b0000034a00000349000003480000034700000346000011400000113f0000143e0000113d014f1f3c00000a3b0000043a000003390000033800000337000003360000033500000334000003330000033200000331000003300000032f00001129000011280000122700001a2600000425000003240000032300000322000003210000032000000b1b00000b1a00000c1900000c1800000417000003160000031500000d1000000d0f00000c0e0000030d0000030c0000030b⟩,
  ⟨87, 20, 0x4810000380000077f000047e000217b000227a0003e7900007780002577000447600004750000e700000e6f000136e0058d6d0004a6c000056b000096a000146500016640001c630002d6200005610000360000035f000035e000055d0000a5c0000f570000f560000f550000f540004d53000085200003510000350000034f000034e000034d000034c000034b000034a00003490000348000034700003460000d400000d3f0000f3e0000e3de8ece3c0000a3b000043a0000339000033800003370000336000033500003340000333000033200003310000330000032f0000e290000e280000e270001426000042500004240000323000032200003210000320000091b000091a0000a190000a180000317000031600003150000a100000a0f000090e000030d000030c000030b⟩,
  ⟨33, 21, 0x481000163d8000ede800018ee00052760000fba000075b621458d8000076b00006b200003d8c00038c4000095700004ab0000255400012a80001c53000052900002100000107e000093e000041e800048f00001a76000053a0000414800020a0000124e0000b26000021280001090000082e0000316⟩,
  ⟨30, 12, 0x77b0127801177030700306f01b6e0086d01a650126400f6300562059570c8560cf550ce541a1401a23f09c3e0143d44329448288c527010260381b0381a0401904218056100560f03e0e⟩,
  ⟨27, 6, 0x317b99e917839c0e6f31b866d3194a64258d0573d58f553d5124048fd03e54a55284c9dc1b70698195c61510543d40e⟩,
  ⟨3, 7, 0xbdee13d4b79⟩,
  ⟨2, 3, 0x23dc7a⟩,
  ⟨1, 6, 0x2379⟩,
  ⟨29, 6, 0xf7d35f0f734dc937149a5268499d2661d6e15a81660582511b43850a1418cb632c90aea2a107cd1e447581c1851c13d04b411⟩,
  ⟨29, 7, 0x137d1ef851ccdb91b7130d261a0bb3976610b6c969b2cb6581488950d7a12f41625ac4b1915c02a083e3878a0e9e1c0c28944f0896111⟩,
  ⟨29, 7, 0x127d1ef851ccdb91b7130d261a0bb3976610b6c569b2cb6581488950d7a12f41625ac4b1915c02a083e3878a0e9e1c0c28944f0896111⟩,
  ⟨28, 7, 0x24f63de96bc0e7746e08dbcb37076d24ca39905b1846274aed959c2ab854b48168fe59f0d3de653cca32138826bc37786b00cde18⟩,
  ⟨28, 7, 0x24f63de96bc0e7746e08dbcb37076d24ca39905b1846274aed959c2ab854b48168fe59f0d3de653cca32138826bc37786b00cde18⟩,
  ⟨28, 6, 0x65ed37a69e0c7759c166f3db866d3994c64298c462715dc567155c54910243f88f8b3d8ca63288c9c726ac6eb1a9066418⟩,
  ⟨28, 24, 0x94c9117b0296987a00001f790000087800000677000007700000076f0000066e0000036d0000066500000564000005630000026200000757000007560000075500000754000007400000073f0000063e0000043d0000072900000728000007270000071b0000071a0000061900000618⟩,
  ⟨3, 20, 0x2c7b000497afe5a179⟩,
  ⟨2, 3, 0x2bdd7a⟩,
  ⟨1, 4, 0x97a⟩,
  ⟨25, 7, 0x117d20f84dcccb9197130d261a0ab3956610b6e169dacbb581688990da2134417c5af8b2015ca2a083e347890e9c1c⟩,
  ⟨25, 7, 0x117d1ef84dcccb9197130d261a0ab3956610b6e169e2cbc581688990da2134417c5afcb2095cb2a083e347890e9b1c⟩,
  ⟨25, 7, 0x117d1af84dccc3918712cd259a0ab3956610b6e56a0acc15814889d0d8213041985b30b2815d22a083e387898e9d1c⟩,
  ⟨25, 7, 0x117d1af84dccc3918712cd259a0ab3956610b6e56a0acc15814889d0d8213041985b34b2815d22a083e387898e9d1c⟩,
  ⟨26, 5, 0x3af757a63cdde18ef1708b7b9b8cdad655b2258c8c5757b2b5956ca8253da06cffa7ca3dd14e8a364e726⟩,
  ⟨25, 6, 0x217b5de8e7945e0a7739c0e6f31b856d2d94964218c362415d0564555154490123f4cf883d48a5228489c626⟩,
  ⟨25, 6, 0x277b71e90793de09772dc0b6f29b856d29948641d8c362355cd563554d543500d3f38f873d38a4e28389c526⟩,
  ⟨23, 6, 0x347bb5e9c7915e047711c046f11b826d11943640d8c4571158455115044010fc43e0cf442910a0427⟩,
  ⟨2, 3, 0x23dd7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 3, 0x2bdd7a⟩,
  ⟨2, 4, 0x87ba7a⟩,
  ⟨19, 4, 0x77db7c77387287186986886786685a85985884384284182d82c82b82a⟩,
  ⟨21, 7, 0x247d46f885cd9b933716ed2dda1c33b86610b7856ba2cf4581a88ed0eda15b41945b2cb2695f22a⟩,
  ⟨21, 8, 0x257d237c21733672367139693a683d673d66085b705a865986580d444643764277415c2d5d2c612ba12a⟩,
  ⟨21, 8, 0x257d237c21733672367139693a683d673d66085b705a865986580d444643774277415c2d5d2c612ba12a⟩,
  ⟨20, 7, 0x24f63deac3c0f7776e0edbcdb7076d2eca41906318462a2af1d5a3aac754b88170fdd1f0c3d⟩,
  ⟨20, 8, 0x137b0f7ac8780f773870386f1b6e076d166510640c63046249573856385538544540453f2f3e0c3d⟩,
  ⟨21, 8, 0x147b107a0979d1780f773970396f1c6e076d176511640c63046249573856375537544340433f2e3e0c3d⟩,
  ⟨21, 8, 0x147b107a0979d2780f773970396f1c6e076d176511640d63046249573756375536544340433f2e3e0c3d⟩,
  ⟨3, 7, 0x121ee9bd1c79⟩,
  ⟨3, 4, 0x87b87aa79⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨1, 3, 0x57c⟩,
  ⟨15, 4, 0x87d87c973a72a71a69a68a67a66c5ad59d58a43c42c41⟩,
  ⟨17, 7, 0x207d2af86dcd2b9257148d291a12b3a56610b6e16a22cc4581488950d9213241⟩,
  ⟨17, 7, 0x217d40f889cd8b9317168d2d1a17b3af6610b7696bfacff581888d90e7a14f41⟩,
  ⟨17, 7, 0x217d40f889cd8b9317168d2d1a17b3af6610b7696bfacff581888d90e7a14f41⟩,
  ⟨16, 10, 0x45ec0e7ab39e01277175c05d6f08db8076d06d9412640358c046215d5c40560fd543f54⟩,
  ⟨16, 10, 0x45ec0e7ab3de01277175c05d6f08db8076d06d9412640358c046215d5c40560fd543f54⟩,
  ⟨17, 8, 0x147b0f7a0879a07810774f704f6f226e066d1d6513640d6304623b572f562e552e54⟩,
  ⟨15, 5, 0x45edef4879a3c35c1adeb6e236ad952c87636abb1598aac54⟩,
  ⟨3, 20, 0x9e4d17b8c4557a0001279⟩,
  ⟨3, 4, 0xb7bb7ad79⟩,
  ⟨2, 3, 0x23dc7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨3, 2, 0x37c9a266⟩,
  ⟨13, 7, 0x2f7d3ef88dcd8b9317174d2eda24b3c96610b7156ac2cd858⟩,
  ⟨13, 7, 0x2f7d40f88dcd8b9317176d2eda2533ca6610b7156acacd958⟩,
  ⟨13, 7, 0x2f7d40f88dcd939327178d2f5a2633cd6610b71d6ae2cdc58⟩,
  ⟨13, 8, 0x327d1a7c29733f723f71446946684e674e66085b685a9b599b58⟩,
  ⟨12, 11, 0x22f6039ea293c014770f6e01edbc11b70076d034ca0499006b180462⟩,
  ⟨12, 11, 0x22f6039ea2c3c014770f6e01edbc11b70076d034ca0499006b180462⟩,
  ⟨12, 16, 0x127b000e7a8d3d7800127700657000656f00236e00076d001b65001264000d63000462⟩,
  ⟨10, 5, 0x34f747a5bcc1e10e086f3b71d94cc8563⟩,
  ⟨3, 3, 0x11ee3d479⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨9, 4, 0x57dc7c473472471469468467466⟩,
  ⟨9, 5, 0x107db3e31cdce4e716b4b5a1ccee66⟩,
  ⟨9, 5, 0x177dd3e45ce6e5371934c9a26cf366⟩,
  ⟨9, 6, 0x207da5f187375c9d7175a5c68759dd66⟩,
  ⟨8, 7, 0x16f625e9cbc1b77c2e185bd5b7076d⟩,
  ⟨8, 7, 0x16f625e9cbc1b77c2e185bd5b7076d⟩,
  ⟨8, 7, 0x18f629ea23c1777c4e189bd237066d⟩,
  ⟨8, 7, 0x18f629ea33c1777c0e181bd237066d⟩,
  ⟨2, 3, 0x23db7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨5, 4, 0x87dd7c673672671⟩,
  ⟨5, 6, 0x367dfdf1c7391ca471⟩,
  ⟨5, 7, 0x387d52f8d9cf1b96371⟩,
  ⟨5, 7, 0x387d52f8d9cf1b96371⟩,
  ⟨4, 7, 0x1af62deaa3c1577⟩,
  ⟨4, 7, 0x1af62deaa3c1577⟩,
  ⟨4, 7, 0x18f625ea5bc1377⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨2, 2, 0xdef7a⟩,
  ⟨1, 2, 0x37a⟩,
  ⟨2, 6, 0x81f517c⟩,
  ⟨2, 6, 0xa9f4d7c⟩,
  ⟨0, 1, 0⟩,
  ⟨4, 4, 0x48138037eb7d⟩,
  ⟨4, 4, 0x48138037ed7d⟩,
  ⟨1, 1, 0x17f⟩,
  ⟨0, 1, 0⟩,
  ⟨0, 1, 0⟩,
  ⟨0, 1, 0⟩,
  ⟨0, 1, 0⟩,
  ⟨0, 1, 0⟩
]
set_option maxRecDepth 100000 in
def OOT (i j : ℕ) : ℤ := (((OOTSparse[i]?.map fun r => r.entry j).getD 0) : ℤ)

end Erdos1186Port.H2Ex.R2
