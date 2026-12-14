import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Support.Moments

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Support.MCompare (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Support

open ChenRay.Rosser

def PartsLe (f : ℝ) (x' x : Item) : Prop :=
  List.Forall₂ (fun a b : ℕ × ℝ => a.1 = b.1 ∧ 0 ≤ a.2 ∧ a.2 ≤ f * b.2) x'.parts x.parts

inductive MDom : List Item → List Item → ℝ → Prop
  | nil : MDom [] [] 1
  | cons {x' x : Item} {L' L : List Item} {F : ℝ} (f : ℝ) : 1 ≤ f → PartsLe f x' x →
      MDom L' L F → MDom (x' :: L') (x :: L) (f * F)

lemma psum_dom {f F : ℝ} (hf : 0 ≤ f) {G' G : ℕ → ℝ} (hG : ∀ c, 0 ≤ G c)
    (hG' : ∀ c, G' c ≤ F * G c) (hF : 0 ≤ F) :
    ∀ {ps' ps : List (ℕ × ℝ)}, List.Forall₂ (fun a b : ℕ × ℝ => a.1 = b.1 ∧ 0 ≤ a.2 ∧ a.2 ≤ f * b.2)
      ps' ps → (∀ b ∈ ps, 0 ≤ b.2) →
      psum (fun a => a.2 * G' a.1) ps' ≤ f * F * psum (fun b => b.2 * G b.1) ps
  | [], [], .nil, _ => by simp
  | a :: ps', b :: ps, .cons hab hr, hN => by
    simp only [psum_cons]
    obtain ⟨h1, h2, h3⟩ := hab
    have hb : 0 ≤ b.2 := hN b (by simp)
    have ih := psum_dom hf hG hG' hF hr fun c hc => hN c (by simp [hc])
    have : a.2 * G' a.1 ≤ f * F * (b.2 * G b.1) := by
      rw [h1]
      calc a.2 * G' b.1 ≤ a.2 * (F * G b.1) := mul_le_mul_of_nonneg_left (hG' _) h2
        _ ≤ (f * b.2) * (F * G b.1) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hF (hG _))
        _ = f * F * (b.2 * G b.1) := by ring
    rw [mul_add]; exact add_le_add this ih

lemma MDom.one_le : ∀ {L' L : List Item} {F : ℝ}, MDom L' L F → 1 ≤ F
  | _, _, _, .nil => le_rfl
  | _, _, _, .cons f hf _ h => one_le_mul_of_one_le_of_one_le hf h.one_le

theorem M_le_of_MDom : ∀ {L' L : List Item} {F : ℝ}, MDom L' L F → (∀ x ∈ L, NN x) →
    ∀ ε k, M ε k L' ≤ F * M ε k L
  | _, _, _, .nil, _, ε, k => by simp
  | x' :: L', x :: L, _, .cons (F := F) f hf hx hL, hN, ε, k => by
    have hNL : ∀ y ∈ L, NN y := fun y hy => hN y (by simp [hy])
    have hNx : NN x := hN x (by simp)
    have ih := M_le_of_MDom hL hNL
    have hF := hL.one_le
    have hM := M_nonneg hNL
    have hf0 : (0 : ℝ) ≤ f := by linarith
    have hF0 : (0 : ℝ) ≤ F := by linarith
    have hMx : ∀ ε' kk, M ε' kk L' ≤ f * F * M ε' kk L := fun ε' kk =>
      (ih ε' kk).trans (by nlinarith [hM ε' kk, mul_nonneg hF0 (hM ε' kk)])
    cases ε
    · simp only [M]
      have hs := psum_dom (f := f) (F := F) hf0 (G := fun c => M true (k - c) L)
        (G' := fun c => M true (k - c) L') (fun c => hM _ _) (fun c => ih _ _) hF0 hx hNx
      calc M false k L' + psum (fun p => p.2 * M true (k - p.1) L') x'.parts
          ≤ f * F * M false k L + f * F * psum (fun p => p.2 * M true (k - p.1) L) x.parts := add_le_add (hMx _ _) hs
        _ = f * F * (M false k L + psum (fun p => p.2 * M true (k - p.1) L) x.parts) := by ring
    · simp only [M]
      have e : ∀ (L0 : List Item), psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * M false (k - p.1) L0
          else 0) = psum (fun p => p.2 * (if 3 * (p.1 : ℤ) < k then M false (k - p.1) L0 else 0)) := by
        intro L0; congr 1; funext p; split_ifs <;> simp
      rw [e, e]
      have hs := psum_dom (f := f) (F := F) hf0
        (G := fun c => if 3 * (c : ℤ) < k then M false (k - c) L else 0)
        (G' := fun c => if 3 * (c : ℤ) < k then M false (k - c) L' else 0)
        (fun c => by split_ifs <;> simp [hM]) (fun c => by split_ifs <;> simp [ih]) hF0 hx hNx
      calc M true k L' + psum (fun p => p.2 * (if 3 * (p.1 : ℤ) < k then M false (k - p.1) L'
            else 0)) x'.parts
          ≤ f * F * M true k L + f * F * psum (fun p => p.2 * (if 3 * (p.1 : ℤ) < k then
            M false (k - p.1) L else 0)) x.parts := add_le_add (hMx _ _) hs
        _ = _ := by ring

end ChenRay.Support
