import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching (release/v3.0 (blob identical to feat/chenray-gray), commit 9cd39507d69a9b9029674950f834f6fdfc7be926).
Source ChenRay.Rosser.Weights (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace ChenrayClassicalMassPair.ChenRay.Rosser

def psum (f : ℕ × ℝ → ℝ) : List (ℕ × ℝ) → ℝ
  | [] => 0
  | p :: ps => f p + psum f ps

@[simp] lemma psum_nil (f : ℕ × ℝ → ℝ) : psum f [] = 0 := rfl
@[simp] lemma psum_cons (f : ℕ × ℝ → ℝ) (p : ℕ × ℝ) (ps : List (ℕ × ℝ)) :
    psum f (p :: ps) = f p + psum f ps := rfl

lemma psum_le {f g : ℕ × ℝ → ℝ} : ∀ {l : List (ℕ × ℝ)}, (∀ p ∈ l, f p ≤ g p) →
    psum f l ≤ psum g l
  | [], _ => le_rfl
  | p :: ps, h => by
    simp only [psum_cons]
    exact add_le_add (h p (by simp)) (psum_le fun q hq => h q (by simp [hq]))

lemma psum_add (f g : ℕ × ℝ → ℝ) : ∀ l, psum (fun p => f p + g p) l = psum f l + psum g l
  | [] => by simp
  | p :: ps => by simp only [psum_cons, psum_add f g ps]; ring

lemma psum_sub (f g : ℕ × ℝ → ℝ) : ∀ l, psum (fun p => f p - g p) l = psum f l - psum g l
  | [] => by simp
  | p :: ps => by simp only [psum_cons, psum_sub f g ps]; ring

lemma psum_mul_left (c : ℝ) (f : ℕ × ℝ → ℝ) : ∀ l, psum (fun p => c * f p) l = c * psum f l
  | [] => by simp
  | p :: ps => by simp only [psum_cons, psum_mul_left c f ps]; ring

lemma psum_nonneg {f : ℕ × ℝ → ℝ} {l : List (ℕ × ℝ)} (h : ∀ p ∈ l, 0 ≤ f p) : 0 ≤ psum f l := by
  have := psum_le (f := fun _ => 0) (g := f) h
  have h0 : psum (fun _ => (0 : ℝ)) l = 0 := by
    have := psum_mul_left 0 (fun _ => (1 : ℝ)) l; simpa using this
  linarith

structure Item where
  parts : List (ℕ × ℝ)

def Item.g (x : Item) : ℝ := psum Prod.snd x.parts

structure Item.Valid (x : Item) : Prop where
  nonneg : ∀ p ∈ x.parts, 0 ≤ p.2
  g_le : x.g ≤ 1

def V : List Item → ℝ
  | [] => 1
  | x :: L => (1 - x.g) * V L

lemma V_nonneg : ∀ {L : List Item}, (∀ x ∈ L, x.Valid) → 0 ≤ V L
  | [], _ => by simp [V]
  | x :: L, h => by
    simp only [V]
    exact mul_nonneg (by linarith [(h x (by simp)).g_le]) (V_nonneg fun y hy => h y (by simp [hy]))

def Wb (base : Bool → ℤ → ℝ) : Bool → ℤ → List Item → ℝ
  | ε, k, [] => base ε k
  | true, k, x :: L => Wb base true k L -
      psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * Wb base false (k - p.1) L else 0) x.parts
  | false, k, x :: L => Wb base false k L -
      psum (fun p => p.2 * Wb base true (k - p.1) L) x.parts

def W (ε : Bool) (k : ℤ) (L : List Item) : ℝ := Wb (fun _ _ => 1) ε k L

@[simp] lemma W_nil (ε : Bool) (k : ℤ) : W ε k [] = 1 := by cases ε <;> rfl

lemma W_true_cons (k : ℤ) (x : Item) (L : List Item) : W true k (x :: L) = W true k L -
    psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * W false (k - p.1) L else 0) x.parts := rfl

lemma W_false_cons (k : ℤ) (x : Item) (L : List Item) : W false k (x :: L) = W false k L -
    psum (fun p => p.2 * W true (k - p.1) L) x.parts := rfl

theorem V_le_W : ∀ {L : List Item}, (∀ x ∈ L, x.Valid) →
    ∀ k, V L ≤ W true k L ∧ W false k L ≤ V L
  | [], _, k => by simp [V]
  | x :: L, h, k => by
    have hx := h x (by simp)
    have hL : ∀ y ∈ L, y.Valid := fun y hy => h y (by simp [hy])
    have hV := V_nonneg hL
    have ih := V_le_W hL
    constructor
    · rw [W_true_cons]
      have : psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * W false (k - p.1) L else 0) x.parts
          ≤ psum (fun p => V L * p.2) x.parts := by
        apply psum_le; intro p hp
        have hw := hx.nonneg p hp
        split_ifs
        · nlinarith [(ih (k - p.1)).2]
        · positivity
      rw [psum_mul_left] at this
      have h1 := (ih k).1
      simp only [V]; unfold Item.g at *
      nlinarith
    · rw [W_false_cons]
      have : psum (fun p => V L * p.2) x.parts ≤
          psum (fun p => p.2 * W true (k - p.1) L) x.parts := by
        apply psum_le; intro p hp
        have hw := hx.nonneg p hp
        nlinarith [(ih (k - p.1)).1]
      rw [psum_mul_left] at this
      have h1 := (ih k).2
      simp only [V]; unfold Item.g at *
      nlinarith

end ChenrayClassicalMassPair.ChenRay.Rosser
