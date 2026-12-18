import Mathlib

/- Three copies of the zero-sum block [1,-1,-1,0,1] start at
1,8,16 or at 1,9,16. A triple of span at most 10 cannot meet
both outer copies. Thus the same two gaps occur for every
short triple. The squared convolution does see the ordering. -/
namespace HalfSpanExample
open Finset

def a : ℕ → ℤ
  | 1 | 5 | 8 | 12 | 16 | 20 => 1
  | 2 | 3 | 9 | 10 | 17 | 18 => -1
  | _ => 0

def d : ℕ → ℤ
  | 1 | 5 | 9 | 13 | 16 | 20 => 1
  | 2 | 3 | 10 | 11 | 17 | 18 => -1
  | _ => 0

def s (f : ℕ → ℤ) (t : ℕ) :=
  ∑ i ∈ Icc 1 (min 20 t), f i * ∑ j ∈ Icc 1 (min 20 (t-i)), f j

lemma total : ∑ i ∈ Icc 1 20, a i = 0 := by decide +kernel
lemma total' : ∑ i ∈ Icc 1 20, d i = 0 := by decide +kernel
lemma alphabet : ∀ i : Fin 21, a i = -1 ∨ a i = 0 ∨ a i = 1 := by decide +kernel
lemma alphabet' : ∀ i : Fin 21, d i = -1 ∨ d i = 0 ∨ d i = 1 := by decide +kernel
lemma first : (∑ i ∈ Icc (1:ℕ) 20, (i:ℤ) * a i) = ∑ i ∈ Icc (1:ℕ) 20, (i:ℤ) * d i := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma pair : ∀ k : Fin 20,
    (∑ i ∈ Icc 1 (20-k.val), a i*a (i+k.val)) =
    ∑ i ∈ Icc 1 (20-k.val), d i*d (i+k.val) := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma triple : ∀ i j : Fin 11, i ≤ j →
    (∑ x ∈ Icc 1 (20-j.val), a x*a (x+i.val)*a (x+j.val)) =
    ∑ x ∈ Icc 1 (20-j.val), d x*d (x+i.val)*d (x+j.val) := by decide +kernel

lemma peak : s a 21 = 7 := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma upper : ∀ t : Fin 41, |s d t| ≤ 6 := by decide +kernel

end HalfSpanExample

open HalfSpanExample Finset in
theorem Conjectures.Cuts.Refutebacb83e75299a80a09476560 : ¬ (
open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let P := fun (a : ℕ → ℝ) (N : ℕ) =>
  (Finset.range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
let C := fun (a : ℕ → ℝ) (N k : ℕ) => ∑ i ∈ Finset.Icc 1 (N-k), a i*a (i+k)
let T := fun (a : ℕ → ℝ) (N i j : ℕ) =>
  ∑ x ∈ Finset.Icc 1 (N-j), a x*a (x+i)*a (x+j)
let ok := fun (a : ℕ → ℝ) (N : ℕ) =>
  a 1 = 1 ∧ a N = 1 ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0 ∧
  ∀ i ∈ Finset.Icc 1 N, a i = -1 ∨ a i = 0 ∨ a i = 1
∀ (N : ℕ) (a d : ℕ → ℝ), 2 ≤ N → ok a N → ok d N →
(∑ i ∈ Finset.Icc 1 N, (i:ℝ)*a i) = (∑ i ∈ Finset.Icc 1 N, (i:ℝ)*d i) →
(∀ k < N, C a N k = C d N k) →
(∀ i j : ℕ, i ≤ j → j ≤ N/2 → T a N i j = T d N i j) → P a N = P d N
) := by
  intro H
  let A : ℕ → ℝ := fun i => a i
  let D : ℕ → ℝ := fun i => d i
  have hA : A 1 = 1 ∧ A 20 = 1 ∧ (∑ i ∈ Icc 1 20, A i) = 0 ∧
      ∀ i ∈ Icc 1 20, A i = -1 ∨ A i = 0 ∨ A i = 1 := by
    unfold A
    refine ⟨by norm_num [a],by norm_num [a],by exact_mod_cast total,?_⟩
    intro i hi
    have ht := alphabet ⟨i,Nat.lt_succ_of_le (mem_Icc.mp hi).2⟩
    exact_mod_cast ht
  have hD : D 1 = 1 ∧ D 20 = 1 ∧ (∑ i ∈ Icc 1 20, D i) = 0 ∧
      ∀ i ∈ Icc 1 20, D i = -1 ∨ D i = 0 ∨ D i = 1 := by
    unfold D
    refine ⟨by norm_num [d],by norm_num [d],by exact_mod_cast total',?_⟩
    intro i hi
    have ht := alphabet' ⟨i,Nat.lt_succ_of_le (mem_Icc.mp hi).2⟩
    exact_mod_cast ht
  have HH := H 20 A D (by norm_num) hA hD
    (by unfold A D; exact_mod_cast first)
    (by intro k hk; dsimp only [A,D]; exact_mod_cast pair ⟨k,hk⟩)
    (by
      intro i j hij hj
      dsimp only [A,D]
      exact_mod_cast triple ⟨i,by omega⟩ ⟨j,by omega⟩ hij)
  let S := fun (f : ℕ → ℝ) (t : ℕ) =>
    ∑ i ∈ Icc 1 (min 20 t), f i * ∑ j ∈ Icc 1 (min 20 (t-i)), f j
  let I := range 41
  have hI : I.Nonempty := by unfold I; simp
  change I.sup' hI (fun t => |S A t|) = I.sup' hI (fun t => |S D t|) at HH
  have h1 : (7:ℝ) ≤ I.sup' hI (fun t => |S A t|) := by
    have h : S A 21 = 7 := by
      dsimp only [S,A]
      have hp := peak
      unfold s at hp
      exact_mod_cast hp
    apply le_trans _ (Finset.le_sup' (fun t => |S A t|) (by decide : 21 ∈ I))
    norm_num [h]
  have h2 : I.sup' hI (fun t => |S D t|) ≤ (6:ℝ) := by
    apply Finset.sup'_le
    intro t ht
    have h := upper ⟨t,mem_range.mp ht⟩
    unfold s at h
    dsimp only [S,D]
    exact_mod_cast h
  linarith
