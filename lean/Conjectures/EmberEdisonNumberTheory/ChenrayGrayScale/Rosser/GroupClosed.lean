import Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser.Split
import Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser.Symm
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/tree/ac3ddfb89ad29579bfb398e213a45e9999dfe493/k2/ChenRay
Adapted for Goldbach Proofs.
-/

namespace Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser

open Finset

def pass (j : ℕ) : Bool → ℕ → ℕ → Bool
  | _, 0, _ => true
  | true, r + 1, k => decide (3 * j < k) && pass j false r (k - j)
  | false, r + 1, k => pass j true r (k - j)

def stAfter (ε : Bool) (r : ℕ) : Bool := if r % 2 = 0 then ε else !ε

def baseOf (T : Tab) : Bool → ℕ → ℝ
  | true, k => 1 + T true k
  | false, k => 1 - T false k

noncomputable def stepsDet (j : ℕ) : List ℝ → Tab → Tab
  | [], T => T
  | g :: gs, T => Step (det j g) (stepsDet j gs T)

def cf (j : ℕ) (gs : List ℝ) (T : Tab) (ε : Bool) (k N : ℕ) : ℝ :=
  ∑ r ∈ range N, (-1) ^ r * esym gs r *
    (if pass j ε r k then baseOf T (stAfter ε r) (k - r * j) else 0)

lemma esym_of_length_lt : ∀ {gs : List ℝ} {r : ℕ}, gs.length < r → esym gs r = 0
  | [], r + 1, _ => rfl
  | g :: gs, r + 1, h => by
    simp only [List.length_cons] at h
    simp only [esym, esym_of_length_lt (gs := gs) (r := r + 1) (by omega),
      esym_of_length_lt (gs := gs) (r := r) (by omega)]
    ring

lemma stAfter_succ (ε : Bool) (r : ℕ) : stAfter ε (r + 1) = stAfter (!ε) r := by
  unfold stAfter
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · have : (r + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (r + 1) % 2 = 0 := by omega
    simp [h, this]

lemma baseOf_step_det (j : ℕ) (g : ℝ) (hg : g < 1) (S : Tab) (ε : Bool) (k : ℕ) :
    baseOf (Step (det j g) S) ε k * (1 - g) =
      baseOf S ε k - g * (if pass j ε 1 k then baseOf S (!ε) (k - j) else 0) := by
  have h1 : (1 : ℝ) - g ≠ 0 := by linarith
  have hd : ∀ a : ℝ, a / (1 - g) * (1 - g) = a := fun a => div_mul_cancel₀ a h1
  cases ε
  · simp only [baseOf, Step, det, Item.g, psum_cons, psum_nil, pass, Bool.not_false, ↓reduceIte, add_zero]
    rw [sub_mul, hd]; ring
  · simp only [baseOf, Step, det, Item.g, psum_cons, psum_nil, pass, Bool.not_true, Bool.and_true, add_zero]
    rw [add_mul, hd]
    by_cases hc : 3 * j < k
    · simp only [hc, decide_true, ↓reduceIte]; ring
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; ring

lemma pass_succ (j : ℕ) (ε : Bool) (r k : ℕ) :
    pass j ε (r + 1) k = (pass j ε 1 k && pass j (!ε) r (k - j)) := by
  cases ε <;> simp [pass]

theorem cf_eq (j : ℕ) (T : Tab) : ∀ (gs : List ℝ), (∀ g ∈ gs, g < 1) →
    ∀ (ε : Bool) (k N : ℕ), gs.length + 1 ≤ N →
      baseOf (stepsDet j gs T) ε k * prodc gs = cf j gs T ε k N
  | [], _, ε, k, N, hN => by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [cf, sum_range_succ']
    have : ∀ r ∈ range M, (-1 : ℝ) ^ (r + 1) * esym [] (r + 1) *
        (if pass j ε (r + 1) k then baseOf T (stAfter ε (r + 1)) (k - (r + 1) * j) else 0) = 0 := by
      intro r _; simp [esym]
    rw [sum_eq_zero this]
    simp [stepsDet, prodc, pass, stAfter]
  | g :: gs, hg, ε, k, N, hN => by
    have hg' : ∀ x ∈ gs, x < 1 := fun x hx => hg x (by simp [hx])
    have hg0 := hg g (by simp)
    simp only [List.length_cons] at hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have ihε := cf_eq j T gs hg' ε k (M + 1) (by omega)
    have ihn := cf_eq j T gs hg' (!ε) (k - j) M (by omega)

    have e1 : baseOf (stepsDet j (g :: gs) T) ε k * prodc (g :: gs) =
        baseOf (stepsDet j gs T) ε k * prodc gs -
          g * (if pass j ε 1 k then baseOf (stepsDet j gs T) (!ε) (k - j) * prodc gs else 0) := by
      simp only [stepsDet, prodc]
      rw [← mul_assoc, baseOf_step_det j g hg0]
      split_ifs <;> ring
    rw [e1, ihε, ihn]

    unfold cf
    rw [sum_range_succ' _ M, sum_range_succ' (fun r => (-1 : ℝ) ^ r * esym (g :: gs) r * _) M]
    have hsplit : ∀ r ∈ range M, (-1 : ℝ) ^ (r + 1) * esym (g :: gs) (r + 1) *
        (if pass j ε (r + 1) k then baseOf T (stAfter ε (r + 1)) (k - (r + 1) * j) else 0) =
        (-1) ^ (r + 1) * esym gs (r + 1) *
          (if pass j ε (r + 1) k then baseOf T (stAfter ε (r + 1)) (k - (r + 1) * j) else 0) -
        g * (if pass j ε 1 k then (-1) ^ r * esym gs r *
          (if pass j (!ε) r (k - j) then baseOf T (stAfter (!ε) r) (k - j - r * j) else 0)
          else 0) := by
      intro r _
      rw [pass_succ, stAfter_succ, show k - (r + 1) * j = k - j - r * j by
        rw [Nat.sub_sub]; congr 1; ring]
      simp only [esym]
      by_cases h1 : pass j ε 1 k
      · simp only [h1, Bool.true_and, ↓reduceIte]; split_ifs <;> ring
      · simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; ring
    rw [sum_congr rfl hsplit, sum_sub_distrib]
    have hpull : ∑ r ∈ range M, g * (if pass j ε 1 k then (-1 : ℝ) ^ r * esym gs r *
        (if pass j (!ε) r (k - j) then baseOf T (stAfter (!ε) r) (k - j - r * j) else 0) else 0) =
        g * (if pass j ε 1 k then ∑ r ∈ range M, (-1 : ℝ) ^ r * esym gs r *
        (if pass j (!ε) r (k - j) then baseOf T (stAfter (!ε) r) (k - j - r * j) else 0) else 0) := by
      rw [← Finset.mul_sum]; congr 1; split_ifs <;> simp
    rw [hpull]
    simp only [esym_zero, pow_zero, one_mul, zero_mul, Nat.sub_zero]
    ring

end Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser
