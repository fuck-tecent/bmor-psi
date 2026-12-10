import Mathlib
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_01_01
namespace Erdos634.Draft.LemmaCShapes

def TA (θ : Fin 3 → ℝ) (x y z : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), θ (σ 0) = x ∧ θ (σ 1) = y ∧ θ (σ 2) = z

theorem ta_of_idx (θ : Fin 3 → ℝ) (x y z : ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hx : θ i = x) (hy : θ j = y) (hz : θ l = z) : TA θ x y z := by
  have key : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → Function.Bijective ![i, j, l] := by decide
  refine ⟨Equiv.ofBijective _ (key i j l hij hil hjl), ?_, ?_, ?_⟩
  · simpa using hx
  · simpa using hy
  · simpa using hz

theorem fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

set_option maxHeartbeats 4000000 in
theorem shapes_threeTwo (θ : Fin 3 → ℝ) (u v w : ℝ) (P Q R : Fin 3 → ℕ)
    (hu : u = 2 * w + v) (hrel : 3 * w + 2 * v = Real.pi)
    (hθ : ∀ k, θ k = (P k : ℝ) * u + (Q k : ℝ) * v + (R k : ℝ) * w)
    (hP : P 0 + P 1 + P 2 = 0) (hQ : Q 0 + Q 1 + Q 2 = 2) (hR : R 0 + R 1 + R 2 = 3)
    (hpos : ∀ k, 1 ≤ P k + Q k + R k) :
    TA θ v v (3 * w) ∨
    TA θ (w + v) (w + v) w ∨
    TA θ (2 * w) v (w + v) ∨
    TA θ (2 * w) w (2 * v) ∨
    TA θ w w (w + 2 * v) ∨
    TA θ w v u := by
  have h0 := hθ 0; have h1 := hθ 1; have h2 := hθ 2
  have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2
  have hPk : P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0 := by omega
  obtain ⟨hP0, hP1, hP2⟩ := hPk
  rcases (by omega : Q 0 = 0 ∨ Q 0 = 1 ∨ Q 0 = 2) with e0 | e0 | e0
  · 
    rcases (by omega : R 0 = 1 ∨ R 0 = 2 ∨ R 0 = 3) with e1 | e1 | e1
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1 ∨ Q 1 = 2) with e2 | e2 | e2
      · 
        rcases (by omega : R 1 = 1 ∨ R 1 = 2) with e3 | e3
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1 ∨ R 1 = 2) with e3 | e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1 ∨ Q 1 = 2) with e2 | e2 | e2
      · 
        obtain e3 : R 1 = 1 := by omega
        obtain e4 : Q 2 = 2 := by omega
        obtain e5 : R 2 = 0 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))
      · 
        obtain e3 : R 1 = 0 := by omega
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 1 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
    · 
      obtain e2 : Q 1 = 1 := by omega
      obtain e3 : R 1 = 0 := by omega
      obtain e4 : Q 2 = 1 := by omega
      obtain e5 : R 2 = 0 := by omega
      rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
      push_cast at h0 h1 h2
      exact Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
  · 
    rcases (by omega : R 0 = 0 ∨ R 0 = 1 ∨ R 0 = 2) with e1 | e1 | e1
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1) with e2 | e2
      · 
        rcases (by omega : R 1 = 1 ∨ R 1 = 2 ∨ R 1 = 3) with e3 | e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1 ∨ R 1 = 2) with e3 | e3 | e3
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 3 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1) with e2 | e2
      · 
        rcases (by omega : R 1 = 1 ∨ R 1 = 2) with e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1) with e2 | e2
      · 
        obtain e3 : R 1 = 1 := by omega
        obtain e4 : Q 2 = 1 := by omega
        obtain e5 : R 2 = 0 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
      · 
        obtain e3 : R 1 = 0 := by omega
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 1 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
  · 
    rcases (by omega : R 0 = 0 ∨ R 0 = 1) with e1 | e1
    · 
      obtain e2 : Q 1 = 0 := by omega
      rcases (by omega : R 1 = 1 ∨ R 1 = 2) with e3 | e3
      · 
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 2 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
      · 
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 1 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
    · 
      obtain e2 : Q 1 = 0 := by omega
      obtain e3 : R 1 = 1 := by omega
      obtain e4 : Q 2 = 0 := by omega
      obtain e5 : R 2 = 1 := by omega
      rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
      push_cast at h0 h1 h2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))

set_option maxHeartbeats 4000000 in
theorem shapes_twoAlpha (θ : Fin 3 → ℝ) (u v w : ℝ) (P Q R : Fin 3 → ℕ)
    (hu : u = 2 * w) (hv : v = Real.pi - 3 * w)
    (hθ : ∀ k, θ k = (P k : ℝ) * u + (Q k : ℝ) * v + (R k : ℝ) * w)
    (hP : P 0 + P 1 + P 2 = 0) (hQ : Q 0 + Q 1 + Q 2 = 1) (hR : R 0 + R 1 + R 2 = 3)
    (hpos : ∀ k, 1 ≤ P k + Q k + R k) :
    TA θ w w (v + w) ∨
    TA θ w v u := by
  have h0 := hθ 0; have h1 := hθ 1; have h2 := hθ 2
  have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2
  have hPk : P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0 := by omega
  obtain ⟨hP0, hP1, hP2⟩ := hPk
  rcases (by omega : Q 0 = 0 ∨ Q 0 = 1) with e0 | e0
  · 
    rcases (by omega : R 0 = 1 ∨ R 0 = 2) with e1 | e1
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1) with e2 | e2
      · 
        rcases (by omega : R 1 = 1 ∨ R 1 = 2) with e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1) with e2 | e2
      · 
        obtain e3 : R 1 = 1 := by omega
        obtain e4 : Q 2 = 1 := by omega
        obtain e5 : R 2 = 0 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
      · 
        obtain e3 : R 1 = 0 := by omega
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 1 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
  · 
    rcases (by omega : R 0 = 0 ∨ R 0 = 1) with e1 | e1
    · 
      obtain e2 : Q 1 = 0 := by omega
      rcases (by omega : R 1 = 1 ∨ R 1 = 2) with e3 | e3
      · 
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 2 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
      · 
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 1 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
    · 
      obtain e2 : Q 1 = 0 := by omega
      obtain e3 : R 1 = 1 := by omega
      obtain e4 : Q 2 = 0 := by omega
      obtain e5 : R 2 = 1 := by omega
      rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
      push_cast at h0 h1 h2
      exact Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))

set_option maxHeartbeats 4000000 in
theorem shapes_right (θ : Fin 3 → ℝ) (u v w : ℝ) (P Q R : Fin 3 → ℕ)
    (hu : u = Real.pi / 2) (hw : w = Real.pi / 2 - v)
    (hθ : ∀ k, θ k = (P k : ℝ) * u + (Q k : ℝ) * v + (R k : ℝ) * w)
    (hP : P 0 + P 1 + P 2 = 0) (hQ : Q 0 + Q 1 + Q 2 = 2) (hR : R 0 + R 1 + R 2 = 2)
    (hpos : ∀ k, 1 ≤ P k + Q k + R k) :
    TA θ v v (2 * w) ∨
    TA θ (2 * v) w w ∨
    TA θ u v w := by
  have h0 := hθ 0; have h1 := hθ 1; have h2 := hθ 2
  have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2
  have hPk : P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0 := by omega
  obtain ⟨hP0, hP1, hP2⟩ := hPk
  rcases (by omega : Q 0 = 0 ∨ Q 0 = 1 ∨ Q 0 = 2) with e0 | e0 | e0
  · 
    rcases (by omega : R 0 = 1 ∨ R 0 = 2) with e1 | e1
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1 ∨ Q 1 = 2) with e2 | e2 | e2
      · 
        obtain e3 : R 1 = 1 := by omega
        obtain e4 : Q 2 = 2 := by omega
        obtain e5 : R 2 = 0 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
      · 
        obtain e3 : R 1 = 0 := by omega
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 1 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
    · 
      obtain e2 : Q 1 = 1 := by omega
      obtain e3 : R 1 = 0 := by omega
      obtain e4 : Q 2 = 1 := by omega
      obtain e5 : R 2 = 0 := by omega
      rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
      push_cast at h0 h1 h2
      exact Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
  · 
    rcases (by omega : R 0 = 0 ∨ R 0 = 1) with e1 | e1
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1) with e2 | e2
      · 
        rcases (by omega : R 1 = 1 ∨ R 1 = 2) with e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1) with e2 | e2
      · 
        obtain e3 : R 1 = 1 := by omega
        obtain e4 : Q 2 = 1 := by omega
        obtain e5 : R 2 = 0 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
      · 
        obtain e3 : R 1 = 0 := by omega
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 1 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
  · 
    obtain e1 : R 0 = 0 := by omega
    obtain e2 : Q 1 = 0 := by omega
    obtain e3 : R 1 = 1 := by omega
    obtain e4 : Q 2 = 0 := by omega
    obtain e5 : R 2 = 1 := by omega
    rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
    push_cast at h0 h1 h2
    exact Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))

set_option maxHeartbeats 4000000 in
theorem shapes_twoPiThree (θ : Fin 3 → ℝ) (u v w : ℝ) (P Q R : Fin 3 → ℕ)
    (hu : u = 2 * Real.pi / 3) (hv : v = Real.pi / 3 - w)
    (hθ : ∀ k, θ k = (P k : ℝ) * u + (Q k : ℝ) * v + (R k : ℝ) * w)
    (hP : P 0 + P 1 + P 2 = 0) (hQ : Q 0 + Q 1 + Q 2 = 3) (hR : R 0 + R 1 + R 2 = 3)
    (hpos : ∀ k, 1 ≤ P k + Q k + R k) :
    (∀ k, θ k = Real.pi / 3) ∨
    TA θ w w (w + 3 * v) ∨
    TA θ v v (v + 3 * w) ∨
    TA θ w (w + v) (w + 2 * v) ∨
    TA θ v (w + v) (2 * w + v) ∨
    TA θ (2 * w) (2 * v) (w + v) ∨
    TA θ w (2 * w) (3 * v) ∨
    TA θ v (2 * v) (3 * w) ∨
    TA θ w (2 * v) (2 * w + v) ∨
    TA θ v (2 * w) (w + 2 * v) ∨
    TA θ w v u := by
  have h0 := hθ 0; have h1 := hθ 1; have h2 := hθ 2
  have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2
  have hPk : P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0 := by omega
  obtain ⟨hP0, hP1, hP2⟩ := hPk
  rcases (by omega : Q 0 = 0 ∨ Q 0 = 1 ∨ Q 0 = 2 ∨ Q 0 = 3) with e0 | e0 | e0 | e0
  · 
    rcases (by omega : R 0 = 1 ∨ R 0 = 2 ∨ R 0 = 3) with e1 | e1 | e1
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1 ∨ Q 1 = 2 ∨ Q 1 = 3) with e2 | e2 | e2 | e2
      · 
        rcases (by omega : R 1 = 1 ∨ R 1 = 2) with e3 | e3
        · 
          obtain e4 : Q 2 = 3 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
        · 
          obtain e4 : Q 2 = 3 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1 ∨ R 1 = 2) with e3 | e3 | e3
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1 ∨ R 1 = 2) with e3 | e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1 ∨ Q 1 = 2 ∨ Q 1 = 3) with e2 | e2 | e2 | e2
      · 
        obtain e3 : R 1 = 1 := by omega
        obtain e4 : Q 2 = 3 := by omega
        obtain e5 : R 2 = 0 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
      · 
        obtain e3 : R 1 = 0 := by omega
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 1 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))
    · 
      rcases (by omega : Q 1 = 1 ∨ Q 1 = 2) with e2 | e2
      · 
        obtain e3 : R 1 = 0 := by omega
        obtain e4 : Q 2 = 2 := by omega
        obtain e5 : R 2 = 0 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))
      · 
        obtain e3 : R 1 = 0 := by omega
        obtain e4 : Q 2 = 1 := by omega
        obtain e5 : R 2 = 0 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))
  · 
    rcases (by omega : R 0 = 0 ∨ R 0 = 1 ∨ R 0 = 2 ∨ R 0 = 3) with e1 | e1 | e1 | e1
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1 ∨ Q 1 = 2) with e2 | e2 | e2
      · 
        rcases (by omega : R 1 = 1 ∨ R 1 = 2 ∨ R 1 = 3) with e3 | e3 | e3
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1 ∨ R 1 = 2 ∨ R 1 = 3) with e3 | e3 | e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 3 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1 ∨ R 1 = 2) with e3 | e3 | e3
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 3 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 0 2 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1 ∨ Q 1 = 2) with e2 | e2 | e2
      · 
        rcases (by omega : R 1 = 1 ∨ R 1 = 2) with e3 | e3
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
        · 
          obtain e4 : Q 2 = 2 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1 ∨ R 1 = 2) with e3 | e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inl (fun k => by rcases fin3 k with rfl | rfl | rfl <;> linarith)
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1 ∨ Q 1 = 2) with e2 | e2 | e2
      · 
        obtain e3 : R 1 = 1 := by omega
        obtain e4 : Q 2 = 2 := by omega
        obtain e5 : R 2 = 0 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))
      · 
        obtain e3 : R 1 = 0 := by omega
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 1 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))))
    · 
      obtain e2 : Q 1 = 1 := by omega
      obtain e3 : R 1 = 0 := by omega
      obtain e4 : Q 2 = 1 := by omega
      obtain e5 : R 2 = 0 := by omega
      rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
      push_cast at h0 h1 h2
      exact Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))
  · 
    rcases (by omega : R 0 = 0 ∨ R 0 = 1 ∨ R 0 = 2) with e1 | e1 | e1
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1) with e2 | e2
      · 
        rcases (by omega : R 1 = 1 ∨ R 1 = 2 ∨ R 1 = 3) with e3 | e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1 ∨ R 1 = 2) with e3 | e3 | e3
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 3 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 0 2 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 0 1 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))))
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1) with e2 | e2
      · 
        rcases (by omega : R 1 = 1 ∨ R 1 = 2) with e3 | e3
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
        · 
          obtain e4 : Q 2 = 1 := by omega
          obtain e5 : R 2 = 0 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
      · 
        rcases (by omega : R 1 = 0 ∨ R 1 = 1) with e3 | e3
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 2 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
        · 
          obtain e4 : Q 2 = 0 := by omega
          obtain e5 : R 2 = 1 := by omega
          rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
          push_cast at h0 h1 h2
          exact Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))
    · 
      rcases (by omega : Q 1 = 0 ∨ Q 1 = 1) with e2 | e2
      · 
        obtain e3 : R 1 = 1 := by omega
        obtain e4 : Q 2 = 1 := by omega
        obtain e5 : R 2 = 0 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
      · 
        obtain e3 : R 1 = 0 := by omega
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 1 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))))))))))
  · 
    rcases (by omega : R 0 = 0 ∨ R 0 = 1) with e1 | e1
    · 
      obtain e2 : Q 1 = 0 := by omega
      rcases (by omega : R 1 = 1 ∨ R 1 = 2) with e3 | e3
      · 
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 2 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))
      · 
        obtain e4 : Q 2 = 0 := by omega
        obtain e5 : R 2 = 1 := by omega
        rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
        push_cast at h0 h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ta_of_idx θ _ _ _ 2 1 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith))))))))
    · 
      obtain e2 : Q 1 = 0 := by omega
      obtain e3 : R 1 = 1 := by omega
      obtain e4 : Q 2 = 0 := by omega
      obtain e5 : R 2 = 1 := by omega
      rw [hP0, e0, e1] at h0; rw [hP1, e2, e3] at h1; rw [hP2, e4, e5] at h2
      push_cast at h0 h1 h2
      exact Or.inr (Or.inl (ta_of_idx θ _ _ _ 1 2 0 (by decide) (by decide) (by decide) (by linarith) (by linarith) (by linarith)))

end Erdos634.Draft.LemmaCShapes
end PackMod_01_01

section PackMod_01_02
namespace Erdos634.OrderForcing

def offsets (mirrored : Bool) : List ℤ := if mirrored then [-1, 0, 2] else [-2, 0, 1]

theorem offset_range {m : Bool} {o : ℤ} (h : o ∈ offsets m) : -2 ≤ o ∧ o ≤ 2 := by
  cases m <;> simp [offsets] at h <;> rcases h with h | h | h <;> omega

theorem adjacent_label_bound {L L' o o' : ℤ} {m m' : Bool}
    (ho : o ∈ offsets m) (ho' : o' ∈ offsets m')
    (hshare : L + o = L' + o') : |L - L'| ≤ 4 := by
  have h1 := offset_range ho
  have h2 := offset_range ho'
  rw [abs_le]
  omega

theorem adjacent_label_bound_sharp :
    ∃ (L L' o o' : ℤ), o ∈ offsets false ∧ o' ∈ offsets true ∧ L + o = L' + o' ∧ L - L' = 4 :=
  ⟨4, 0, -2, 2, by simp [offsets], by simp [offsets], by norm_num, by norm_num⟩

theorem straight_junction_cases (na nb ng : ℕ) (h1 : na + 2 * ng = 3) (h2 : nb + ng = 2) :
    (na = 3 ∧ nb = 2 ∧ ng = 0) ∨ (na = 1 ∧ nb = 1 ∧ ng = 1) := by omega

theorem straight_junction_gamma_bound (na nb ng : ℕ)
    (h1 : na + 2 * ng = 3) (h2 : nb + ng = 2) : ng ≤ 1 := by omega

theorem gamma_far_absorbing (k : ℕ) (orient : ℕ → Bool)
    (habs : ∀ i, i + 1 < k → orient i = true → orient (i + 1) = true) :
    ∀ i j, i ≤ j → j < k → orient i = true → orient j = true := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro _ hi; exact hi
  | succ n hn ih =>
      intro hjk hi
      exact habs n hjk (ih (Nat.lt_of_succ_lt hjk) hi)

theorem full_vertex_equiv (na nb ng : ℕ) :
    (na + 2 * ng = 6 ∧ nb + ng = 4) ↔ (2 * na + ng = 3 * nb ∧ na + 2 = 2 * nb) := by omega

theorem full_vertex_cases (na nb ng : ℕ) (h1 : 2 * na + ng = 3 * nb) (h2 : na + 2 = 2 * nb) :
    (na = 0 ∧ nb = 1 ∧ ng = 3) ∨ (na = 2 ∧ nb = 2 ∧ ng = 2) ∨
    (na = 4 ∧ nb = 3 ∧ ng = 1) ∨ (na = 6 ∧ nb = 4 ∧ ng = 0) := by omega

theorem run_label_word (k : ℕ) (orient : ℕ → Bool)
    (habs : ∀ i, i + 1 < k → orient i = true → orient (i + 1) = true)
    (label : ℕ → ℤ) (hlab : ∀ i, label i = if orient i then -2 else -4) :
    ∀ i j, i ≤ j → j < k → label i = -2 → label j = -2 := by
  intro i j hij hjk hi
  have hoi : orient i = true := by
    cases hcase : orient i with
    | false =>
        exfalso
        rw [hlab i, hcase] at hi
        norm_num at hi
    | true => rfl
  have := gamma_far_absorbing k orient habs i j hij hjk hoi
  simp [hlab j, this]

theorem first_run_kill (na nb ng : ℕ) (h1 : na + 2 * ng = 3) (h2 : nb + ng = 2)
    (h : (2 ≤ na ∧ 1 ≤ ng) ∨ (1 ≤ na ∧ 2 ≤ ng)) : False := by omega

theorem mirrored_filler_outside {f : ℕ} (hf : 3 ≤ f) : 3 * f^2 < f^3 + 1 := by nlinarith

theorem direct_filler_outside {f : ℕ} (hf : 4 ≤ f) : 3 * f^2 + f < f^3 + 1 := by nlinarith

theorem two_c_single_run (n : ℕ) (w : ℕ → Bool)
    (hc : ∀ i, i < n → (w i = false ↔ (i = 0 ∨ i = n - 1)))
    {k : ℕ} (h0 : 0 < k) (hk : k < n - 1) : w k = true := by
  have := hc k (by omega)
  rcases hcase : w k with _ | _
  · have := (this).mp hcase
    omega
  · rfl

theorem p_le_f_sub_three {f p R : ℕ} (hR : R + p = f) (h3 : 3 ≤ R) : p ≤ f - 3 := by omega

theorem beta_slot_unique (na nb ng : ℕ) (h1 : na + 2 * ng = 0) (h2 : nb + ng = 1) :
    na = 0 ∧ nb = 1 ∧ ng = 0 := by omega

theorem alpha_slot_unique (na nb ng : ℕ) (h1 : na + 2 * ng = 1) (h2 : nb + ng = 0) :
    na = 1 ∧ nb = 0 ∧ ng = 0 := by omega

theorem wedge_gamma_cases (na nb ng : ℕ) (h1 : na + 2 * ng = 2) (h2 : nb + ng = 1) :
    (na = 0 ∧ nb = 0 ∧ ng = 1) ∨ (na = 2 ∧ nb = 1 ∧ ng = 0) := by omega

theorem through_edge_exclusive (na nb ng : ℕ)
    (h1 : na + 2 * ng + 3 = 3) (h2 : nb + ng + 2 = 2) :
    na = 0 ∧ nb = 0 ∧ ng = 0 := by omega

theorem gaps_4_15_16 :
    (∀ x y z : ℕ, x * 4 + y * 15 + z * 16 ≠ 11) ∧
    (∀ x y z : ℕ, x * 4 + y * 15 + z * 16 ≠ 14) ∧
    (∀ x y z : ℕ, x * 4 + y * 15 + z * 16 ≠ 26) := by
  refine ⟨fun x y z => ?_, fun x y z => ?_, fun x y z => ?_⟩ <;> omega

theorem partition_30 (x y z : ℕ) (h : x * 4 + y * 15 + z * 16 = 30) :
    x = 0 ∧ y = 2 ∧ z = 0 := by omega

theorem cascade_reaches {f q : ℕ} (h3 : 3 ≤ q) (hqf : q ≤ f) : (q - 2) * f < f * f := by
  have h1 : q - 2 < f := by omega
  have h2 : 0 < f := by omega
  exact (Nat.mul_lt_mul_right h2).mpr h1

theorem reversal_covers {f bp cp : ℕ} (hf : 3 ≤ f) (hb3 : 3 ≤ bp) (hbf : bp ≤ f)
    (hc2 : 2 ≤ cp) (hcf : cp ≤ f + 1) (hne : bp ≠ cp) :
    bp < cp ∨ cp + 1 = bp ∨
    (cp + 1 < bp ∧ 3 ≤ f + 3 - bp ∧ f + 3 - bp ≤ f ∧ f + 3 - bp < f + 3 - cp) := by omega

theorem partition_2b {f x y z : ℕ} (hf : 3 ≤ f)
    (h : x * f + y * (f * f - 1) + z * (f * f) = 2 * (f * f) - 2) :
    x = 0 ∧ y = 2 ∧ z = 0 := by
  have hff : 9 ≤ f * f := by nlinarith
  have hz : z ≤ 1 := by
    by_contra hz2
    have h1 : 2 ≤ z := by omega
    have h2 : 2 * (f * f) ≤ z * (f * f) := Nat.mul_le_mul_right _ h1
    omega
  have hfd2 : ¬ f ∣ 2 := fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega
  have hfd1 : ¬ f ∣ 1 := fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega
  interval_cases z
  · have hy : y ≤ 2 := by
      by_contra hy3
      have h1 : 3 ≤ y := by omega
      have h2 : 3 * (f * f - 1) ≤ y * (f * f - 1) := Nat.mul_le_mul_right _ h1
      omega
    interval_cases y
    · exfalso
      have h2 : f ∣ x * f := ⟨x, Nat.mul_comm x f⟩
      have h3 : f ∣ 2 * (f * f) := ⟨2 * f, by ring⟩
      have h5 : 2 * (f * f) - x * f = 2 := by omega
      have h4 : f ∣ 2 := by have h6 := Nat.dvd_sub h3 h2; rwa [h5] at h6
      exact hfd2 h4
    · exfalso
      have h2 : f ∣ x * f := ⟨x, Nat.mul_comm x f⟩
      have h3 : f ∣ f * f := ⟨f, rfl⟩
      have h5 : f * f - x * f = 1 := by omega
      have h4 : f ∣ 1 := by have h6 := Nat.dvd_sub h3 h2; rwa [h5] at h6
      exact hfd1 h4
    · have hx : x * f = 0 := by omega
      rcases Nat.mul_eq_zero.mp hx with h0 | h0
      · exact ⟨h0, rfl, rfl⟩
      · omega
  · exfalso
    have hy : y ≤ 1 := by
      by_contra hy2
      have h1 : 2 ≤ y := by omega
      have h2 : 2 * (f * f - 1) ≤ y * (f * f - 1) := Nat.mul_le_mul_right _ h1
      omega
    interval_cases y
    · have h2 : f ∣ x * f := ⟨x, Nat.mul_comm x f⟩
      have h3 : f ∣ f * f := ⟨f, rfl⟩
      have h5 : f * f - x * f = 2 := by omega
      have h4 : f ∣ 2 := by have h6 := Nat.dvd_sub h3 h2; rwa [h5] at h6
      exact hfd2 h4
    · omega

theorem partition_jb {f j x y z : ℕ} (hf : 3 ≤ f) (hj1 : 1 ≤ j) (hjf : j < f)
    (h : x * f + y * (f * f - 1) + z * (f * f) = j * (f * f - 1)) :
    x = 0 ∧ y = j ∧ z = 0 := by
  have hff : 9 ≤ f * f := by nlinarith
  have hy : y ≤ j := by
    by_contra hyj
    have h1 : j + 1 ≤ y := by omega
    have h2 : (j + 1) * (f * f - 1) ≤ y * (f * f - 1) := Nat.mul_le_mul_right _ h1
    have h3 : (j + 1) * (f * f - 1) = j * (f * f - 1) + (f * f - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hexp : y * (f * f - 1) + (j - y) * (f * f - 1) = j * (f * f - 1) := by
    rw [← Nat.add_mul]; congr 1; omega
  have hxz : x * f + z * (f * f) = (j - y) * (f * f - 1) := by omega
  have hdvd : f ∣ (j - y) * (f * f - 1) := by
    rw [← hxz]
    exact Nat.dvd_add ⟨x, Nat.mul_comm x f⟩ ⟨z * f, by ring⟩
  have hsucc : (j - y) * (f * f) = (j - y) * (f * f - 1) + (j - y) := by
    obtain ⟨B, hB⟩ : ∃ B, f * f = B + 1 := ⟨f * f - 1, by omega⟩
    rw [hB, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
  have hdvd2 : f ∣ (j - y) := by
    have h4 : f ∣ (j - y) * (f * f) := ⟨(j - y) * f, by ring⟩
    have h5 : (j - y) * (f * f) - (j - y) * (f * f - 1) = j - y := by omega
    have h6 := Nat.dvd_sub h4 hdvd
    rwa [h5] at h6
  have hyj : y = j := by
    rcases Nat.eq_zero_or_pos (j - y) with h0 | h0
    · omega
    · exact absurd (Nat.le_of_dvd h0 hdvd2) (by omega)
  subst hyj
  have h8 : (y - y) * (f * f - 1) = 0 := by rw [Nat.sub_self, Nat.zero_mul]
  have hx0 : x * f = 0 ∧ z * (f * f) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hx0.1 with h0 | h0
  · rcases Nat.mul_eq_zero.mp hx0.2 with h1 | h1
    · exact ⟨h0, rfl, h1⟩
    · omega
  · omega

theorem south_cover {f x y z : ℕ} (hf : 3 ≤ f)
    (h : x * f + y * (f * f - 1) + z * (f * f) = f * f - f) :
    x = f - 1 ∧ y = 0 ∧ z = 0 := by
  have hff : 9 ≤ f * f := by nlinarith
  have hy : y = 0 := by
    by_contra hy1
    have h1 : 1 ≤ y := by omega
    have h2 : 1 * (f * f - 1) ≤ y * (f * f - 1) := Nat.mul_le_mul_right _ h1
    omega
  have hz : z = 0 := by
    by_contra hz1
    have h1 : 1 ≤ z := by omega
    have h2 : 1 * (f * f) ≤ z * (f * f) := Nat.mul_le_mul_right _ h1
    omega
  subst hy; subst hz
  have hx : x * f = f * f - f := by omega
  have hfe : (f - 1) * f + f = f * f := by
    obtain ⟨g, hg⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    subst hg
    simp only [Nat.add_sub_cancel]
    ring
  have : x * f = (f - 1) * f := by omega
  have hxf : x = f - 1 := Nat.eq_of_mul_eq_mul_right (by omega) this
  exact ⟨hxf, rfl, rfl⟩

theorem south_cover_straddle {f x y z t : ℕ} (hf : 3 ≤ f) (ht1 : 1 ≤ t) (htf : t < f)
    (h : x * f + y * (f * f - 1) + z * (f * f) + t = f * f - f) :
    False := by
  have hff : 9 ≤ f * f := by nlinarith
  have hy : y = 0 := by
    by_contra hy1
    have h1 : 1 ≤ y := by omega
    have h2 : 1 * (f * f - 1) ≤ y * (f * f - 1) := Nat.mul_le_mul_right _ h1
    omega
  have hz : z = 0 := by
    by_contra hz1
    have h1 : 1 ≤ z := by omega
    have h2 : 1 * (f * f) ≤ z * (f * f) := Nat.mul_le_mul_right _ h1
    omega
  subst hy; subst hz
  have hdvd : f ∣ t := by
    have h2 : f ∣ x * f := ⟨x, Nat.mul_comm x f⟩
    have h3 : f ∣ f * f := ⟨f, rfl⟩
    have h4 : f ∣ f := dvd_refl f
    have h5 : f * f - f - (x * f) = t := by omega
    have h6 := Nat.dvd_sub (Nat.dvd_sub h3 h4) h2
    rwa [h5] at h6
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

theorem alpha_vertex_gap {f n K : ℕ} (hf : 2 ≤ f) (h : n * f + 1 = K * (f * f)) : False := by
  have h2 : f ∣ n * f := ⟨n, Nat.mul_comm n f⟩
  have h3 : f ∣ K * (f * f) := ⟨K * f, by ring⟩
  have h5 : K * (f * f) - n * f = 1 := by omega
  have h4 : f ∣ 1 := by have h6 := Nat.dvd_sub h3 h2; rwa [h5] at h6
  exact absurd (Nat.le_of_dvd (by norm_num) h4) (by omega)

theorem alpha_vertex_gap_gen {e f : ℕ} (hf : 2 ≤ f) (hco : Nat.Coprime e f) :
    ¬ (f * f ∣ e * e) ∧ ¬ (f ∣ e * e * e) := by
  have hfe : Nat.Coprime f e := hco.symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hff : f ∣ f * f := ⟨f, rfl⟩
    have h1 : f ∣ e * e := hff.trans h
    have := (hfe.mul_right hfe).eq_one_of_dvd h1
    omega
  · have := ((hfe.mul_right hfe).mul_right hfe).eq_one_of_dvd h
    omega

theorem anti_brick_side {f : ℕ} (hf : 2 ≤ f) :
    (f * f) * (f * f) - 2 * (f * f) + 2 ≠ f * f ∧
    (f * f) * (f * f) - 2 * (f * f) + 2 ≠ (f * f - 1) * (f * f - 1) ∧
    (f * f) * (f * f) - 2 * (f * f) + 2 ≠ (f * f) * (f * f) := by
  have hG : 4 ≤ f * f := by nlinarith
  obtain ⟨H, hH⟩ : ∃ H, f * f = H + 4 := ⟨f * f - 4, by omega⟩
  rw [hH]
  have e0 : (H + 4) * (H + 4) = 2 * (H + 4) + (H * H + 6 * H + 8) := by ring
  have e1 : (H + 4) * (H + 4) - 2 * (H + 4) + 2 = H * H + 6 * H + 10 := by omega
  have e2 : (H + 4 - 1) * (H + 4 - 1) = H * H + 6 * H + 9 := by
    have : H + 4 - 1 = H + 3 := by omega
    rw [this]; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [e1] <;> [skip; rw [e2]; rw [e0]] <;> omega

theorem fork_label_pin (L : ℤ) :
    ((L + 1 = -3 ∧ L - 2 = 0) ∨ (L - 2 = -3 ∧ L + 1 = 0) ∨
     (L - 1 = -3 ∧ L + 2 = 0) ∨ (L + 2 = -3 ∧ L - 1 = 0)) ↔ (L = -1 ∨ L = -2) := by omega

theorem east_cover_gap {f x y z : ℕ} (hf : 3 ≤ f)
    (h : x * f + y * (f * f - 1) + z * (f * f) = f * f - 1 - f) : False := by
  have hff : 9 ≤ f * f := by nlinarith
  have hy : y = 0 := by
    by_contra hy1
    have h1 : 1 ≤ y := by omega
    have h2 : 1 * (f * f - 1) ≤ y * (f * f - 1) := Nat.mul_le_mul_right _ h1
    omega
  have hz : z = 0 := by
    by_contra hz1
    have h1 : 1 ≤ z := by omega
    have h2 : 1 * (f * f) ≤ z * (f * f) := Nat.mul_le_mul_right _ h1
    omega
  subst hy; subst hz
  simp only [Nat.zero_mul, Nat.add_zero] at h
  have hgf : f + 1 ≤ f * f := by nlinarith
  have hxf : x * f + f + 1 = f * f := by omega
  have h2 : f ∣ x * f := ⟨x, Nat.mul_comm x f⟩
  have h3 : f ∣ f * f := ⟨f, rfl⟩
  have h5 : f * f - x * f - f = 1 := by omega
  have h4 : f ∣ 1 := by
    have h6 := Nat.dvd_sub (Nat.dvd_sub h3 h2) (dvd_refl f)
    rwa [h5] at h6
  exact absurd (Nat.le_of_dvd (by norm_num) h4) (by omega)

theorem gap_2b_minus_c {f x y z : ℕ} (hf : 3 ≤ f)
    (h : x * f + y * (f * f - 1) + z * (f * f) = f * f - 2) : False := by
  have hff : 9 ≤ f * f := by nlinarith
  have hy : y = 0 := by
    by_contra hy1
    have h1 : 1 ≤ y := by omega
    have h2 : 1 * (f * f - 1) ≤ y * (f * f - 1) := Nat.mul_le_mul_right _ h1
    omega
  have hz : z = 0 := by
    by_contra hz1
    have h1 : 1 ≤ z := by omega
    have h2 : 1 * (f * f) ≤ z * (f * f) := Nat.mul_le_mul_right _ h1
    omega
  subst hy; subst hz
  simp only [Nat.zero_mul, Nat.add_zero] at h
  have hgf : 2 ≤ f * f := by nlinarith
  have h2 : f ∣ x * f := ⟨x, Nat.mul_comm x f⟩
  have h3 : f ∣ f * f := ⟨f, rfl⟩
  have h5 : f * f - x * f = 2 := by omega
  have h4 : f ∣ 2 := by have h6 := Nat.dvd_sub h3 h2; rwa [h5] at h6
  exact absurd (Nat.le_of_dvd (by norm_num) h4) (by omega)

theorem gap_2b_minus_a {f x y z : ℕ} (hf : 3 ≤ f)
    (h : x * f + y * (f * f - 1) + z * (f * f) + f + 2 = 2 * (f * f)) : False := by
  have hff : 9 ≤ f * f := by nlinarith
  
  have hy2 : y ≤ 2 := by
    by_contra hy
    have h1 : 3 ≤ y := by omega
    have h2 : 3 * (f * f - 1) ≤ y * (f * f - 1) := Nat.mul_le_mul_right _ h1
    omega
  have hz1 : z ≤ 1 := by
    by_contra hz
    have h1 : 2 ≤ z := by omega
    have h2 : 2 * (f * f) ≤ z * (f * f) := Nat.mul_le_mul_right _ h1
    omega
  have hxf : f ∣ x * f := ⟨x, Nat.mul_comm x f⟩
  have hf2 : f ∣ f * f := ⟨f, rfl⟩
  have hzf : f ∣ z * (f * f) := Dvd.dvd.mul_left hf2 z
  have hbig : f ∣ 2 * (f * f) := Dvd.dvd.mul_left hf2 2
  have hsum : f ∣ x * f + z * (f * f) + f := dvd_add (dvd_add hxf hzf) (dvd_refl f)
  interval_cases y
  · 
    have heq : 2 * (f * f) - (x * f + z * (f * f) + f) = 2 := by omega
    have hd : f ∣ 2 := by have h6 := Nat.dvd_sub hbig hsum; rwa [heq] at h6
    exact absurd (Nat.le_of_dvd (by norm_num) hd) (by omega)
  · 
    have heq : f * f - (x * f + z * (f * f) + f) = 1 := by omega
    have hd : f ∣ 1 := by have h6 := Nat.dvd_sub hf2 hsum; rwa [heq] at h6
    exact absurd (Nat.le_of_dvd (by norm_num) hd) (by omega)
  · 
    omega

theorem gap_jb_minus_multiple {f j t x y z : ℕ} (hf : 3 ≤ f) (hj : 1 ≤ j) (hjf : j < f)
    (ht : 0 < t) (htf : f ∣ t)
    (h : x * f + y * (f * f - 1) + z * (f * f) + t = j * (f * f - 1)) : False := by
  have hff : 9 ≤ f * f := by nlinarith
  obtain ⟨B, hB⟩ : ∃ B, f * f = B + 1 := ⟨f * f - 1, by omega⟩
  rw [hB] at h
  simp only [Nat.add_sub_cancel] at h
  
  have hB1 : 8 ≤ B := by omega
  
  have hzB : z * (B + 1) = z * B + z := by ring
  have h' : x * f + y * B + z * B + z + t = j * B := by omega
  
  have hyz : y + z < j := by
    by_contra hc
    push_neg at hc
    have hle : j * B ≤ (y + z) * B := Nat.mul_le_mul_right _ hc
    have hsplit : (y + z) * B = y * B + z * B := by ring
    omega
  obtain ⟨s, hs⟩ : ∃ s, j = y + z + s := ⟨j - (y + z), by omega⟩
  have hs1 : 1 ≤ s := by omega
  
  have key : x * f + z + t = s * B := by
    have e : j * B = y * B + z * B + s * B := by rw [hs]; ring
    omega
  
  have key2 : s * (f * f) = x * f + s + z + t := by rw [hB]; nlinarith [key]
  have hdvd : f ∣ s + z + t := by
    have h1 : f ∣ s * (f * f) := ⟨s * f, by ring⟩
    have h2 : f ∣ x * f := ⟨x, Nat.mul_comm x f⟩
    have h3 : s * (f * f) - x * f = s + z + t := by omega
    have h4 := Nat.dvd_sub h1 h2
    rwa [h3] at h4
  have hsz : f ∣ s + z := by
    have h5 := Nat.dvd_sub hdvd htf
    have h6 : s + z + t - t = s + z := by omega
    rwa [h6] at h5
  
  exact absurd (Nat.le_of_dvd (by omega) hsz) (by omega)

theorem gap_jb_minus_multiple_gen {e f j t x y z B : ℕ} (he : 1 ≤ e) (hef : e < f)
    (hco : Nat.Coprime f (e * e)) (hj : 1 ≤ j) (hjf : j < f) (ht : 0 < t) (htf : f ∣ t)
    (hB : f * f = B + e * e)
    (h : x * (e * f) + y * B + z * (f * f) + t = j * B) : False := by
  have hBpos : 0 < B := by nlinarith
  have e1 : z * (f * f) = z * B + z * (e * e) := by rw [hB]; ring
  
  have hyz : y + z < j := by
    by_contra hcon
    push_neg at hcon
    have h2 : j * B ≤ (y + z) * B := Nat.mul_le_mul_right _ hcon
    have h3 : (y + z) * B = y * B + z * B := by ring
    omega
  obtain ⟨s, hs⟩ : ∃ s, j = y + z + s := ⟨j - (y + z), by omega⟩
  have hs1 : 1 ≤ s := by omega
  have key : x * (e * f) + z * (e * e) + t = s * B := by
    have e2 : j * B = y * B + z * B + s * B := by rw [hs]; ring
    omega
  have key2 : s * (f * f) = x * (e * f) + e * e * (s + z) + t := by
    have e4 : s * (f * f) = s * B + s * (e * e) := by rw [hB]; ring
    have e3 : e * e * (s + z) = s * (e * e) + z * (e * e) := by ring
    omega
  have hdvd : f ∣ e * e * (s + z) := by
    have h1 : f ∣ s * (f * f) := ⟨s * f, by ring⟩
    have h2 : f ∣ x * (e * f) := ⟨x * e, by ring⟩
    have h3 : s * (f * f) - x * (e * f) - t = e * e * (s + z) := by omega
    have h5 := Nat.dvd_sub (Nat.dvd_sub h1 h2) htf
    rwa [h3] at h5
  have hsz : f ∣ (s + z) := (Nat.Coprime.dvd_of_dvd_mul_left hco) hdvd
  have hpos : 0 < s + z := by omega
  exact absurd (Nat.le_of_dvd hpos hsz) (by omega)

theorem pincer_window {f bp cp : ℕ} (hf : 3 ≤ f) (hf5 : f ≤ 5)
    (hb3 : 3 ≤ bp) (hbf : bp ≤ f) (hc2 : 2 ≤ cp) (hcf : cp ≤ f + 1) (hne : bp ≠ cp) :
    (bp < cp ∧ bp ≤ 4) ∨ (cp < bp ∧ f + 3 - bp ≤ 4) ∨
    (cp = bp + 1 ∧ f + 3 - cp ≤ 4) ∨ (bp = cp + 1 ∧ cp ≤ 4) := by omega

theorem apex_figure (x y z : ℕ) (h1 : x + 2 * z = 3) (h2 : y + z = 0) :
    x = 3 ∧ y = 0 ∧ z = 0 := by omega

theorem descent_ident (f : ℤ) :
    (3 * f ^ 2 - 1) + (f ^ 2 - 1) * (2 * f ^ 2 - 1) = 2 * f ^ 4 := by ring

theorem sinb_ident (f : ℤ) :
    4 * f ^ 6 - (3 * f ^ 2 - 1) ^ 2 = (f ^ 2 - 1) ^ 2 * (4 * f ^ 2 - 1) := by ring

theorem ladder_no_base {f K : ℕ} (h : (HMod.hMod (K) (f)) ≠ 0) : ¬ (f * f ∣ K) := by
  intro hd
  have h2 : f ∣ K := dvd_trans (Dvd.intro f rfl) hd
  omega

theorem consecutive_gap {f m x1 y1 z1 x2 y2 z2 : ℕ} (hf : 3 ≤ f)
    (h1 : x1 * f + y1 * (f * f - 1) + z1 * (f * f) = m)
    (h2 : x2 * f + y2 * (f * f - 1) + z2 * (f * f) = m + 1) :
    f * f ≤ m + 1 := by
  have hff : 9 ≤ f * f := by nlinarith
  by_contra hcon
  push_neg at hcon
  have hy2 : y2 ≤ 1 := by
    by_contra h
    have hh : 2 ≤ y2 := by omega
    have := Nat.mul_le_mul_right (f * f - 1) hh
    omega
  have hz2 : z2 = 0 := by
    by_contra h
    have hh : 1 ≤ z2 := by omega
    have := Nat.mul_le_mul_right (f * f) hh
    omega
  have hy1 : y1 ≤ 1 := by
    by_contra h
    have hh : 2 ≤ y1 := by omega
    have := Nat.mul_le_mul_right (f * f - 1) hh
    omega
  have hz1 : z1 = 0 := by
    by_contra h
    have hh : 1 ≤ z1 := by omega
    have := Nat.mul_le_mul_right (f * f) hh
    omega
  subst hz1; subst hz2
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at h1 h2
  have hfm : f ∣ f * f := ⟨f, rfl⟩
  interval_cases y1 <;> interval_cases y2 <;>
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at h1 h2
  · 
    have d1 : f ∣ m := by rw [← h1]; exact ⟨x1, Nat.mul_comm x1 f⟩
    have d2 : f ∣ m + 1 := by rw [← h2]; exact ⟨x2, Nat.mul_comm x2 f⟩
    have hd : f ∣ 1 := by have h6 := Nat.dvd_sub d2 d1; simpa using h6
    have := Nat.le_of_dvd (by norm_num) hd; omega
  · 
    have hx2 : x2 * f = 0 := by omega
    have d1 : f ∣ m := by rw [← h1]; exact ⟨x1, Nat.mul_comm x1 f⟩
    have hm : m + 2 = f * f := by omega
    have hd : f ∣ 2 := by
      have hdm : f ∣ m + 2 := hm ▸ hfm
      have h6 := Nat.dvd_sub hdm d1; simpa using h6
    have := Nat.le_of_dvd (by norm_num) hd; omega
  · omega
  · omega

theorem ladder_three_strips (f : ℕ) : 2 * (f * f - 1) < (f * f - 1) + f * f ∨ f = 0 := by
  rcases Nat.eq_zero_or_pos f with h | h
  · right; exact h
  · left
    have : 1 ≤ f * f := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega

theorem strips_tall (f : ℕ) : f ^ 3 = f * f ^ 2 := by ring

theorem pincer_window_four {f bp cp : ℕ} (hf : 3 ≤ f) (hf6 : f ≤ 6)
    (hb3 : 3 ≤ bp) (hbf : bp ≤ f) (hc2 : 2 ≤ cp) (hcf : cp ≤ f + 1) (hne : bp ≠ cp) :
    (bp < cp ∧ bp ≤ 5) ∨ (cp < bp ∧ f + 3 - bp ≤ 5) ∨
    (cp = bp + 1 ∧ f + 3 - cp ≤ 5) ∨ (bp = cp + 1 ∧ cp ≤ 5) := by omega

theorem chain_needs_small_lines {f bp k : ℕ} (hf : 3 ≤ f) (hb3 : 3 ≤ bp) (hbf : bp ≤ f)
    (hk : k ≤ bp - 1) : k < f := by omega

theorem vertex_census {N n1 n2 v1 v2 v3 v4 : ℕ}
    (ha : 3 + n1 + 3 * n2 + 2 * v2 + 4 * v3 + 6 * v4 = N)
    (hb : 2 + n1 + 2 * n2 + v1 + 2 * v2 + 3 * v3 + 4 * v4 = N)
    (hg : n1 + 3 * v1 + 2 * v2 + v3 = N) :
    v1 = 1 + n2 + v3 + 2 * v4 := by omega

theorem climber_mandatory {N n1 n2 v1 v2 v3 v4 : ℕ}
    (ha : 3 + n1 + 3 * n2 + 2 * v2 + 4 * v3 + 6 * v4 = N)
    (hb : 2 + n1 + 2 * n2 + v1 + 2 * v2 + 3 * v3 + 4 * v4 = N)
    (hg : n1 + 3 * v1 + 2 * v2 + v3 = N) : 1 ≤ v1 := by omega

theorem cos_alpha_closed (f : ℤ) :
    2 * f ^ 2 * ((f ^ 2 - 1) ^ 2 + (f ^ 2) ^ 2 - f ^ 2)
      = (2 * f ^ 2 - 1) * (2 * (f ^ 2 - 1) * f ^ 2) := by ring

theorem cos_beta_gamma_closed (f : ℤ) :
    (2 * f ^ 3 * (f ^ 2 + (f ^ 2) ^ 2 - (f ^ 2 - 1) ^ 2) = (3 * f ^ 2 - 1) * (2 * f * f ^ 2))
    ∧ (2 * f * (f ^ 2 + (f ^ 2 - 1) ^ 2 - (f ^ 2) ^ 2) = -(2 * f * (f ^ 2 - 1)) + 0) := by
  constructor <;> ring_nf <;> ring

theorem shadow_footage_e1 (f : ℤ) (hf : 2 ≤ f) :
    (3 * f ^ 2 - 1) * (f ^ 2 - 1) - 2 * f ^ 4 < (f ^ 2 - 1) * f ^ 2 := by nlinarith

theorem crossing_tangency (f k : ℤ) :
    k * ((f ^ 2 - 1) * (2 * f ^ 2 - 1) + (3 * f ^ 2 - 1)) - 2 * f ^ 4
      = (k - 1) * (2 * f ^ 4) := by ring

theorem mirrored_left_junction (na nb ng : ℕ) (h1 : na + 2 * ng = 3) (h2 : nb + ng = 2)
    (hb : 2 ≤ nb) : na = 3 ∧ nb = 2 ∧ ng = 0 := by omega

theorem escape_charge {N n1 n2 v1 v2 v3 v4 : ℕ} (hn2 : 1 ≤ n2)
    (ha : 3 + n1 + 3 * n2 + 2 * v2 + 4 * v3 + 6 * v4 = N)
    (hb : 2 + n1 + 2 * n2 + v1 + 2 * v2 + 3 * v3 + 4 * v4 = N)
    (hg : n1 + 3 * v1 + 2 * v2 + v3 = N) : 2 ≤ v1 := by omega

theorem brick_mate_vertex : 2 + 2 * 2 = 6 ∧ 2 + 2 = 4 := by omega

theorem partition_jb_gen {e f j x y z B : ℕ} (he : 1 ≤ e) (hef : e < f) (hjf : j < f)
    (hco : Nat.Coprime f (e * e)) (hB : f * f = B + e * e)
    (h : x * (e * f) + y * B + z * (f * f) = j * B) :
    x = 0 ∧ y = j ∧ z = 0 := by
  have hBpos : 0 < B := by nlinarith
  have e1 : z * (f * f) = z * B + z * (e * e) := by rw [hB]; ring
  have hyz : y + z ≤ j := by
    by_contra hcon
    have h1 : j + 1 ≤ y + z := by omega
    have h2 : (j + 1) * B ≤ (y + z) * B := Nat.mul_le_mul_right _ h1
    have h3 : (y + z) * B = y * B + z * B := by ring
    have h4 : (j + 1) * B = j * B + B := by ring
    omega
  obtain ⟨w, hw⟩ : ∃ w, j = y + z + w := ⟨j - y - z, by omega⟩
  have e2 : (y + z + w) * B = y * B + z * B + w * B := by ring
  have e3 : w * (f * f) = w * B + w * (e * e) := by rw [hB]; ring
  have e4 : e * e * (z + w) = z * (e * e) + w * (e * e) := by ring
  have hkey : e * e * (z + w) + x * (e * f) = w * (f * f) := by
    subst hw; omega
  have hdvd : f ∣ e * e * (z + w) := by
    have h1 : f ∣ w * (f * f) := ⟨w * f, by ring⟩
    have h2 : f ∣ x * (e * f) := ⟨x * e, by ring⟩
    have hle : x * (e * f) ≤ w * (f * f) := by omega
    have h3 : w * (f * f) - x * (e * f) = e * e * (z + w) := by omega
    have h5 := Nat.dvd_sub h1 h2
    rwa [h3] at h5
  have hzw : f ∣ (z + w) := (Nat.Coprime.dvd_of_dvd_mul_left hco) hdvd
  have hzw0 : z + w = 0 := by
    rcases Nat.eq_zero_or_pos (z + w) with h0 | h0
    · exact h0
    · exact absurd (Nat.le_of_dvd h0 hzw) (by omega)
  have hz : z = 0 := by omega
  have hw0 : w = 0 := by omega
  have hy : y = j := by omega
  rw [hz, hw0] at hkey
  simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at hkey
  have hx : x * (e * f) = 0 := hkey
  refine ⟨?_, hy, hz⟩
  rcases Nat.mul_eq_zero.mp hx with h0 | h0
  · exact h0
  · exfalso
    have : 0 < e * f := Nat.mul_pos (by omega) (by omega)
    omega

theorem partition_c_sub_a {e f x y z B : ℕ} (he : 1 ≤ e) (hef : e < f)
    (hB : f * f = B + e * e)
    (h : x * (e * f) + y * B + z * (f * f) = f * (f - e)) :
    y = 0 ∧ z = 0 ∧ x * e = f - e := by
  have hf0 : 0 < f := by omega
  have hee : e * e < e * f := Nat.mul_lt_mul_of_pos_left hef (by omega)
  have hff : e * f < f * f := Nat.mul_lt_mul_of_pos_right hef hf0
  have hfe : f * (f - e) = f * f - e * f := by
    rw [Nat.mul_sub, Nat.mul_comm f e]
  have hlt : f * (f - e) < B := by omega
  have hy : y = 0 := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · exact h0
    · exfalso
      have := Nat.le_mul_of_pos_left B h0
      omega
  subst hy
  have h' : f * (x * e + z * f) = f * (f - e) := by
    rw [← h]; ring
  have hdiv : x * e + z * f = f - e := Nat.eq_of_mul_eq_mul_left hf0 h'
  have hz : z = 0 := by
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · exact h0
    · exfalso
      have := Nat.le_mul_of_pos_left f h0
      omega
  subst hz
  exact ⟨rfl, rfl, by omega⟩

theorem partition_c_sub_a_one {f x y z B : ℕ} (hf : 2 ≤ f) (hB : f * f = B + 1)
    (h : x * (1 * f) + y * B + z * (f * f) = f * (f - 1)) :
    x = f - 1 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨hy, hz, hx⟩ := partition_c_sub_a (e := 1) le_rfl (by omega) (by simpa using hB) h
  exact ⟨by simpa using hx, hy, hz⟩

theorem partition_c_sub_a_gap {e f x y z B : ℕ} (he : 2 ≤ e) (hef : e < f)
    (hco : Nat.Coprime e f) (hB : f * f = B + e * e)
    (h : x * (e * f) + y * B + z * (f * f) = f * (f - e)) : False := by
  obtain ⟨-, -, hx⟩ := partition_c_sub_a (by omega) hef hB h
  have hdvd : e ∣ f := by
    have h1 : e ∣ f - e := ⟨x, by rw [← hx]; ring⟩
    have h2 : f = (f - e) + e := by omega
    rw [h2]
    exact Nat.dvd_add h1 (dvd_refl e)
  have := Nat.Coprime.eq_one_of_dvd hco hdvd
  omega

end Erdos634.OrderForcing

namespace Erdos634.OrderForcing

theorem census_gamma_dependent {N n1 n2 v1 v2 v3 v4 : ℕ}
    (ha : 3 + n1 + 3 * n2 + 2 * v2 + 4 * v3 + 6 * v4 = N)
    (hb : 2 + n1 + 2 * n2 + v1 + 2 * v2 + 3 * v3 + 4 * v4 = N) :
    n1 + 3 * v1 + 2 * v2 + v3 = N := by omega

theorem census_single_relation {N n1 n2 v1 v2 v3 v4 : ℕ}
    (ha : 3 + n1 + 3 * n2 + 2 * v2 + 4 * v3 + 6 * v4 = N)
    (hb : 2 + n1 + 2 * n2 + v1 + 2 * v2 + 3 * v3 + 4 * v4 = N) :
    v1 = 1 + n2 + v3 + 2 * v4 := by omega

end Erdos634.OrderForcing

namespace Erdos634.OrderForcing

theorem mirrored_foot_offset_cleared (e f : ℤ) :
    e * (3 * f ^ 2 - e ^ 2) - 3 * (e * f) * f = -(e ^ 3) := by ring

theorem mirrored_foot_offset (e f cb : ℝ) (hf : f ≠ 0)
    (hcb : cb = e * (3 * f ^ 2 - e ^ 2) / (2 * f ^ 3)) :
    2 * f ^ 2 * cb - 3 * (e * f) = -(e ^ 3) / f := by
  subst hcb
  field_simp
  ring

end Erdos634.OrderForcing
end PackMod_01_02

section PackMod_01_03
namespace Erdos634.Inflation

def isSide (x : ℕ) : Prop := x = 3 ∨ x = 8 ∨ x = 9

theorem three_le_of_isSide {x : ℕ} (h : isSide x) : 3 ≤ x := by
  rcases h with h | h | h <;> omega

theorem sum_zero_or_three {w : List ℕ} (h : ∀ x ∈ w, isSide x) : w.sum = 0 ∨ 3 ≤ w.sum := by
  match w with
  | [] => left; simp
  | x :: t =>
      right
      have := three_le_of_isSide (h x (by simp))
      simp only [List.sum_cons]
      omega

theorem middle_three (w : List ℕ) (h : ∀ x ∈ w, isSide x) (hs : w.sum = 3) : w = [3] := by
  match w with
  | [] => simp at hs
  | [x] => simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs; simp [hs]
  | x :: y :: t =>
      have hx := three_le_of_isSide (h x (by simp))
      have hy := three_le_of_isSide (h y (by simp))
      simp only [List.sum_cons] at hs
      omega

theorem middle_eight (w : List ℕ) (h : ∀ x ∈ w, isSide x) (hs : w.sum = 8) : w = [8] := by
  match w with
  | [] => simp at hs
  | [x] => simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs; simp [hs]
  | x :: y :: t =>
      exfalso
      have hx := h x (by simp)
      have hy := h y (by simp)
      have ht := sum_zero_or_three (w := t) (fun z hz => h z (by simp [hz]))
      simp only [List.sum_cons] at hs
      rcases hx with h'|h'|h' <;> rcases hy with h''|h''|h'' <;>
        rw [h', h''] at hs <;> omega

theorem middle_nine (w : List ℕ) (h : ∀ x ∈ w, isSide x) (hs : w.sum = 9) :
    w = [9] ∨ w = [3, 3, 3] := by
  match w with
  | [] => simp at hs
  | [x] => simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs; exact Or.inl (by simp [hs])
  | [x, y] =>
      exfalso
      rcases h x (by simp) with h'|h'|h' <;> rcases h y (by simp) with h''|h''|h'' <;>
        simp only [List.sum_cons, List.sum_nil, h', h''] at hs <;> omega
  | [x, y, z] =>
      right
      have hx := h x (by simp); have hy := h y (by simp); have hz := h z (by simp)
      simp only [List.sum_cons, List.sum_nil] at hs
      rcases hx with h'|h'|h' <;> rcases hy with h''|h''|h'' <;> rcases hz with h'''|h'''|h''' <;>
        simp_all <;> omega
  | x :: y :: z :: u :: t =>
      exfalso
      have hx := three_le_of_isSide (h x (by simp))
      have hy := three_le_of_isSide (h y (by simp))
      have hz := three_le_of_isSide (h z (by simp))
      have hu := three_le_of_isSide (h u (by simp))
      simp only [List.sum_cons] at hs
      omega

theorem c_side_words : ([9, 9, 9] : List ℕ).sum = 27 ∧ ([9, 3, 3, 3, 9] : List ℕ).sum = 27 := by
  constructor <;> decide

theorem a_b_sides_rigid : ([3, 3, 3] : List ℕ).sum = 9 ∧ ([8, 8, 8] : List ℕ).sum = 24 := by
  constructor <;> decide

theorem residual_105 (x y z : ℕ) (h : 21 * x + 40 * y + 49 * z = 105) :
    x = 5 ∧ y = 0 ∧ z = 0 := by
  have hy : y ≤ 2 := by omega
  have hz : z ≤ 2 := by omega
  interval_cases y <;> interval_cases z <;> omega

theorem residual_200 (x y z : ℕ) (h : 21 * x + 40 * y + 49 * z = 200) :
    x = 0 ∧ y = 5 ∧ z = 0 := by
  have hy : y ≤ 5 := by omega
  have hz : z ≤ 4 := by omega
  interval_cases y <;> interval_cases z <;> omega

theorem residual_245 (x y z : ℕ) (h : 21 * x + 40 * y + 49 * z = 245) :
    (x = 0 ∧ y = 0 ∧ z = 5) ∨ (x = 7 ∧ y = 0 ∧ z = 2) := by
  have hy : y ≤ 6 := by omega
  have hz : z ≤ 5 := by omega
  interval_cases y <;> interval_cases z <;> omega

theorem c_side_profiles_37 :
    49 + (49 * 5) + 49 = 343 ∧ 49 + (21 * 7 + 49 * 2) + 49 = 343 := by
  constructor <;> decide

theorem inflation_smaller_37 : 49 < 138 := by decide

theorem residual_126 (x y z : ℕ) (h : 21 * x + 40 * y + 49 * z = 126) :
    x = 6 ∧ y = 0 ∧ z = 0 := by
  have hy : y ≤ 3 := by omega
  have hz : z ≤ 2 := by omega
  interval_cases y <;> interval_cases z <;> omega

theorem residual_240 (x y z : ℕ) (h : 21 * x + 40 * y + 49 * z = 240) :
    x = 0 ∧ y = 6 ∧ z = 0 := by
  have hy : y ≤ 6 := by omega
  have hz : z ≤ 4 := by omega
  interval_cases y <;> interval_cases z <;> omega

theorem residual_13_sides (x y z : ℕ) :
    (3 * x + 8 * y + 9 * z = 6 → x = 2 ∧ y = 0 ∧ z = 0)
  ∧ (3 * x + 8 * y + 9 * z = 16 → x = 0 ∧ y = 2 ∧ z = 0) := by
  constructor <;> intro h <;> [skip; skip] <;>
    (have hy : y ≤ 2 := by omega
     have hz : z ≤ 1 := by omega
     interval_cases y <;> interval_cases z <;> omega)

theorem beta_not_nat_multiple {al be : ℝ} (hal : 0 < al)
    (hsum : 3 * al + 2 * be = Real.pi) (hirr : Irrational (al / Real.pi)) (k : ℕ) :
    be ≠ k * al := by
  intro h
  subst h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hval : al / Real.pi = 1 / (3 + 2 * k) := by
    have h3 : al * (3 + 2 * (k : ℝ)) = Real.pi := by linarith
    have hne : (3 : ℝ) + 2 * k ≠ 0 := by positivity
    field_simp
    linarith [h3]
  exact hirr ⟨1 / (3 + 2 * (k : ℚ)), by push_cast [hval]; norm_num⟩

theorem beta_corner_single {al be : ℝ} (hal : 0 < al)
    (hsum : 3 * al + 2 * be = Real.pi) (hirr : Irrational (al / Real.pi)) :
    ∀ k : ℕ, be ≠ k * al := fun k => beta_not_nat_multiple hal hsum hirr k

theorem residual_40 (x y z : ℕ) (h : 10 * x + 21 * y + 25 * z = 40) :
    x = 4 ∧ y = 0 ∧ z = 0 := by
  have hy : y ≤ 1 := by omega
  have hz : z ≤ 1 := by omega
  interval_cases y <;> interval_cases z <;> omega

theorem residual_84 (x y z : ℕ) (h : 10 * x + 21 * y + 25 * z = 84) :
    x = 0 ∧ y = 4 ∧ z = 0 := by
  have hy : y ≤ 4 := by omega
  have hz : z ≤ 3 := by omega
  interval_cases y <;> interval_cases z <;> omega

theorem residual_75 (x y z : ℕ) (h : 10 * x + 21 * y + 25 * z = 75) :
    (x = 0 ∧ y = 0 ∧ z = 3) ∨ (x = 5 ∧ y = 0 ∧ z = 1) := by
  have hy : y ≤ 3 := by omega
  have hz : z ≤ 3 := by omega
  interval_cases y <;> interval_cases z <;> omega

theorem p1_profiles_total :
    3 * 3 + 2 * 9 = 27 ∧ 5 * 10 + 3 * 25 = 125 ∧ 7 * 21 + 4 * 49 = 343 := by
  refine ⟨by decide, by decide, by decide⟩

theorem parity_forces_same_parity (e f I B : ℕ)
    (hslots : 3 * f ^ 2 = 2 * I + B) (hbdy : B + e = 4 * f) :
    (HMod.hMod (e) (2)) = (HMod.hMod (f) (2)) := by
  have hsq : (HMod.hMod (f ^ 2) (2)) = (HMod.hMod (f) (2)) := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one f with h | h <;> rw [h] <;> rfl
  omega

theorem parity_kills_25 (I B : ℕ) (hs : 3 * 5 ^ 2 = 2 * I + B) (hb : B + 2 = 4 * 5) : False := by
  have := parity_forces_same_parity 2 5 I B hs hb; omega

theorem parity_kills_49 (I B : ℕ) (hs : 3 * 9 ^ 2 = 2 * I + B) (hb : B + 4 = 4 * 9) : False := by
  have := parity_forces_same_parity 4 9 I B hs hb; omega

theorem parity_silent_witnesses :
    (3 * 3 ^ 2 = 2 * 8 + 11 ∧ 11 + 1 = 4 * 3) ∧ (3 * 7 ^ 2 = 2 * 61 + 25 ∧ 25 + 3 = 4 * 7) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

theorem two_of_sandwich {α : Type*} [DecidableEq α] (x : α) (M : List α) :
    2 ≤ (x :: (M ++ [x])).count x := by
  simp [List.count_cons, List.count_append]

theorem p1_c_count_ge_two {α : Type*} [DecidableEq α] (x : α) (M : List α) (e f : ℕ)
    (hcount : (x :: (M ++ [x])).count x = f - e) : 2 ≤ f - e := by
  rw [← hcount]; exact two_of_sandwich x M

theorem no_p1_word_at_e_pred {α : Type*} [DecidableEq α] (x : α) (M : List α) (f : ℕ) (hf : 2 ≤ f)
    (hcount : (x :: (M ++ [x])).count x = f - (f - 1)) : False := by
  have h := p1_c_count_ge_two x M (f - 1) f hcount
  omega

abbrev Fig := ℕ × ℕ × ℕ

def straightFigs : List Fig := [(1, 1, 1), (3, 2, 0)]

def admissible (F : Fig) (yBeta : Bool) : Bool :=
  1 ≤ F.1 && (if yBeta then 1 ≤ F.2.1 else 1 ≤ F.2.2)

def residue (F : Fig) (yBeta : Bool) : Fig :=
  if yBeta then (F.1 - 1, F.2.1 - 1, F.2.2) else (F.1 - 1, F.2.1, F.2.2 - 1)

theorem junction_three :
    ((straightFigs.flatMap (fun F => [(F, true), (F, false)])).filter
      (fun p => admissible p.1 p.2)).length = 3 := by decide

theorem junction_residues :
    ((straightFigs.flatMap (fun F => [(F, true), (F, false)])).filter
      (fun p => admissible p.1 p.2)).map (fun p => residue p.1 p.2)
      = [(0, 0, 1), (0, 1, 0), (2, 1, 0)] := by decide

inductive Orient | BG | GB
  deriving DecidableEq, Repr

open Orient

def rightAngle : Orient → Bool
  | BG => false   
  | GB => true    

def leftAngle : Orient → Bool
  | BG => true    
  | GB => false   

def isAAB (l r : Orient) : Bool := rightAngle l && leftAngle r

theorem isAAB_unique :
    ([(BG,BG),(BG,GB),(GB,BG),(GB,GB)].filter (fun p => isAAB p.1 p.2)).length = 1 := by decide

theorem no_two_adjacent_AAB (t₁ t₂ t₃ : Orient) : ¬(isAAB t₁ t₂ ∧ isAAB t₂ t₃) := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [isAAB, rightAngle, leftAngle]

theorem AAB_forces_alternation (t₁ t₂ t₃ : Orient) (h : isAAB t₁ t₂ = true) :
    isAAB t₂ t₃ = false := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> simp_all [isAAB, rightAngle, leftAngle]

theorem base_accounts (e f : ℕ) :
    f * (e * f) + e * (f * f - e * e) + e * (f * f) = e * (3 * f * f - e * e) ∨ f < e := by
  rcases lt_or_ge f e with h | h
  · right; exact h
  · left
    have h2 : e * e ≤ f * f := Nat.mul_le_mul h h
    have h3 : e * e ≤ 3 * f * f := le_trans h2 (by nlinarith)
    zify [h2, h3]; ring

theorem east_smaller (e f : ℕ) (h : e < f) : e * e < f * f :=
  Nat.mul_lt_mul_of_lt_of_le h (le_of_lt h) (Nat.pos_of_ne_zero (by rintro rfl; omega))

def admissiblePair (l r : Orient) : Bool := rightAngle l || leftAngle r

theorem BG_GB_forbidden : admissiblePair BG GB = false := by decide

theorem others_admissible :
    admissiblePair BG BG = true ∧ admissiblePair GB BG = true ∧ admissiblePair GB GB = true := by
  decide

theorem AAB_iff_transition (l r : Orient) : isAAB l r = true ↔ l = GB ∧ r = BG := by
  cases l <;> cases r <;> simp [isAAB, rightAngle, leftAngle]

theorem orient_monotone :
    ∀ L : List Orient, L.IsChain (fun l r => admissiblePair l r = true) →
      ∃ j k, L = List.replicate j GB ++ List.replicate k BG := by
  intro L
  induction L with
  | nil => intro _; exact ⟨0, 0, rfl⟩
  | cons x t ih =>
    intro h
    cases t with
    | nil => cases x
             · exact ⟨0, 1, rfl⟩
             · exact ⟨1, 0, rfl⟩
    | cons y t' =>
      obtain ⟨hxy, hrest⟩ : admissiblePair x y = true ∧ (y :: t').IsChain (fun l r => admissiblePair l r = true) := by
        cases h with | cons_cons hh ht => exact ⟨hh, ht⟩
      obtain ⟨j, k, hjk⟩ := ih hrest
      cases x with
      | BG =>
        
        have hy : y = BG := by
          cases y
          · rfl
          · simp [admissiblePair, rightAngle, leftAngle] at hxy
        subst hy
        cases j with
        | zero =>
          refine ⟨0, k + 1, ?_⟩
          simp only [List.replicate_zero, List.nil_append] at hjk ⊢
          rw [List.replicate_succ]
          exact congrArg (BG :: ·) hjk
        | succ n => simp [List.replicate_succ] at hjk
      | GB =>
        refine ⟨j + 1, k, ?_⟩
        rw [List.replicate_succ, List.cons_append]
        exact congrArg (GB :: ·) hjk

theorem a_unsplittable (e f b na nb nc : ℕ) (he : 1 ≤ e) (hef : e < f)
    (hcop : Nat.Coprime e f) (hb : b + e ^ 2 = f ^ 2)
    (heq : na * (e * f) + nb * b + nc * f ^ 2 = e * f) :
    na = 1 ∧ nb = 0 ∧ nc = 0 := by
  have hf2 : 2 ≤ f := by omega
  have hbpos : 0 < b := by
    have : e ^ 2 < f ^ 2 := Nat.pow_lt_pow_left hef (by norm_num)
    omega
  have hef0 : 0 < e * f := Nat.mul_pos (by omega) (by omega)
  have hlt : e * f < f ^ 2 := by nlinarith
  have hnc : nc = 0 := by
    by_contra h
    have : 1 * f ^ 2 ≤ nc * f ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  subst hnc
  have hna1 : na ≤ 1 := by
    by_contra h
    have : 2 * (e * f) ≤ na * (e * f) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsum : nb * b + na * (e * f) = e * f := by omega
  have hnb : nb = 0 := by
    rcases Nat.lt_or_ge nb 1 with h | h
    · omega
    · exfalso
      have hbf : nb * b + nb * e ^ 2 = nb * f ^ 2 := by rw [← Nat.mul_add, hb]
      have h1 : f ∣ nb * b := by
        interval_cases na
        · exact ⟨e, by rw [mul_comm f e]; omega⟩
        · exact ⟨0, by omega⟩
      have hdvd : f ∣ nb * e ^ 2 :=
        (Nat.dvd_add_right h1).mp (by rw [hbf]; exact ⟨nb * f, by ring⟩)
      have hfnb : f ∣ nb :=
        Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_right 2 hcop.symm) hdvd
      have hge : f ≤ nb := Nat.le_of_dvd (by omega) hfnb
      have h1' : f * b ≤ nb * b := Nat.mul_le_mul_right _ hge
      have h2 : f * b + f * e ^ 2 = f * f ^ 2 := by rw [← Nat.mul_add, hb]
      interval_cases na <;> nlinarith [h1', h2, sq_nonneg (f - e)]
  subst hnb
  refine ⟨?_, rfl, rfl⟩
  interval_cases na <;> omega

theorem f_dvd_nb (e f b nb : ℕ) (hcop : Nat.Coprime e f) (hb : b + e ^ 2 = f ^ 2)
    (hz : (f : ℤ) ∣ (nb : ℤ) * (b : ℤ)) : f ∣ nb := by
  have hbz : (b : ℤ) + (e : ℤ) ^ 2 = (f : ℤ) ^ 2 := by exact_mod_cast hb
  have hz2 : (f : ℤ) ∣ (nb : ℤ) * (e : ℤ) ^ 2 := by
    have hrw : (nb : ℤ) * (e : ℤ) ^ 2 = (nb : ℤ) * (f : ℤ) ^ 2 - (nb : ℤ) * (b : ℤ) := by
      linear_combination (nb : ℤ) * hbz
    rw [hrw]; exact dvd_sub ⟨(nb : ℤ) * f, by ring⟩ hz
  have hnat : f ∣ nb * e ^ 2 := by exact_mod_cast hz2
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_right 2 hcop.symm) hnat

theorem a_side_no_b (e f b k na nb nc : ℕ) (he : 1 ≤ e) (hef : e < f)
    (hcop : Nat.Coprime e f) (hb : b + e ^ 2 = f ^ 2) (hk : k ≤ f)
    (heq : na * (e * f) + nb * b + nc * f ^ 2 = k * (e * f)) :
    nb = 0 := by
  have hbz : (b : ℤ) + (e : ℤ) ^ 2 = (f : ℤ) ^ 2 := by exact_mod_cast hb
  have hcast : (na : ℤ) * ((e : ℤ) * f) + (nb : ℤ) * b + (nc : ℤ) * (f : ℤ) ^ 2
      = (k : ℤ) * ((e : ℤ) * f) := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) heq
  have hfnb : f ∣ nb :=
    f_dvd_nb e f b nb hcop hb ⟨(k : ℤ) * e - na * e - nc * f, by linear_combination hcast⟩
  obtain ⟨s, hs⟩ := hfnb
  subst hs
  have hfz : ((f : ℤ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hez0 : ((e : ℤ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (na : ℤ) * e + (s : ℤ) * b + (nc : ℤ) * f = (k : ℤ) * e := by
    refine mul_left_cancel₀ hfz ?_
    push_cast at hcast ⊢; linear_combination hcast
  
  have hdz : (e : ℤ) ∣ (f : ℤ) * ((s : ℤ) * f + nc) :=
    ⟨(s : ℤ) * e + k - na, by linear_combination h2 - (s : ℤ) * hbz⟩
  have hdn : e ∣ f * (s * f + nc) := by exact_mod_cast hdz
  obtain ⟨t, ht⟩ := Nat.Coprime.dvd_of_dvd_mul_left hcop hdn
  have htz : (s : ℤ) * f + nc = (e : ℤ) * t := by exact_mod_cast ht
  have h4 : (na : ℤ) + (t : ℤ) * f = (k : ℤ) + (s : ℤ) * e := by
    refine mul_left_cancel₀ hez0 ?_
    linear_combination h2 - (s : ℤ) * hbz - (f : ℤ) * htz
  by_contra hcon
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (by simp [h]) hcon
    · exact h
  have hsz : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
  have hez : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
  have hefz : (e : ℤ) < f := by exact_mod_cast hef
  have hkz : (k : ℤ) ≤ f := by exact_mod_cast hk
  have hnaz : (0 : ℤ) ≤ (na : ℤ) := Int.natCast_nonneg na
  have hncz : (0 : ℤ) ≤ (nc : ℤ) := Int.natCast_nonneg nc
  have hts : (s : ℤ) < (t : ℤ) := by nlinarith
  nlinarith [hts, h4, hnaz, hkz, hsz, hefz]

theorem a_side_words (e f k na nc : ℕ) (he : 1 ≤ e) (hef : e < f) (hcop : Nat.Coprime e f)
    (heq : na * (e * f) + nc * f ^ 2 = k * (e * f)) :
    ∃ q, na + q * f = k ∧ nc = q * e := by
  have h2 : na * e + nc * f = k * e := by
    have hz : (f : ℤ) * ((na : ℤ) * e + (nc : ℤ) * f) = (f : ℤ) * ((k : ℤ) * e) := by
      have hc : (na : ℤ) * ((e : ℤ) * f) + (nc : ℤ) * (f : ℤ) ^ 2 = (k : ℤ) * ((e : ℤ) * f) := by
        exact_mod_cast heq
      linear_combination hc
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr (show f ≠ 0 by omega)) hz
  have hnak : na ≤ k := Nat.le_of_mul_le_mul_right (by omega : na * e ≤ k * e) (by omega)
  have hsub : (k - na) * e = nc * f := by rw [Nat.sub_mul]; omega
  obtain ⟨q, hq⟩ :=
    Nat.Coprime.dvd_of_dvd_mul_right hcop.symm (⟨nc, by rw [hsub, Nat.mul_comm]⟩ : f ∣ (k - na) * e)
  refine ⟨q, by rw [Nat.mul_comm]; omega, ?_⟩
  refine Nat.eq_of_mul_eq_mul_right (show 0 < f by omega) ?_
  rw [← hsub, hq]; ring

theorem a_side_rigid (e f k na nc : ℕ) (he : 1 ≤ e) (hef : e < f) (hcop : Nat.Coprime e f)
    (hkf : k < f) (heq : na * (e * f) + nc * f ^ 2 = k * (e * f)) :
    na = k ∧ nc = 0 := by
  obtain ⟨q, h1, h2⟩ := a_side_words e f k na nc he hef hcop heq
  have hq : q = 0 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact h
    · exact absurd h1 (by have : f ≤ q * f := Nat.le_mul_of_pos_left f h; omega)
  subst hq; omega

theorem a_side_all_c (e f k na nc : ℕ) (he : 1 ≤ e) (hef : e < f) (hcop : Nat.Coprime e f)
    (hk : k ≤ f) (hk0 : 0 < k) (hna : na = 0)
    (heq : na * (e * f) + nc * f ^ 2 = k * (e * f)) :
    k = f ∧ nc = e ∧ nc * f = k * e := by
  obtain ⟨q, h1, h2⟩ := a_side_words e f k na nc he hef hcop heq
  subst hna
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact h
  have hqle : q ≤ 1 := Nat.le_of_mul_le_mul_right (by omega : q * f ≤ 1 * f) (by omega)
  have : q = 1 := by omega
  subst this
  refine ⟨by omega, by omega, ?_⟩
  have hkf : k = f := by omega
  have hnce : nc = e := by omega
  rw [hkf, hnce]; exact Nat.mul_comm e f

theorem b_side_rigid (e f b k na nb nc : ℕ) (he : 1 ≤ e) (hef : e < f)
    (hcop : Nat.Coprime e f) (hb : b + e ^ 2 = f ^ 2) (hk : k < f)
    (heq : na * (e * f) + nb * b + nc * f ^ 2 = k * b) :
    na = 0 ∧ nb = k ∧ nc = 0 := by
  have hbpos : 0 < b := by
    have : e ^ 2 < f ^ 2 := Nat.pow_lt_pow_left hef (by norm_num)
    omega
  
  have hmul : nb * b ≤ k * b := by omega
  have hnbk : nb ≤ k := Nat.le_of_mul_le_mul_right hmul hbpos
  
  have hdb : na * (e * f) + nc * f ^ 2 = (k - nb) * b := by
    have h1 : (k - nb) * b + nb * b = k * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hnbk]
    omega
  have hfd : f ∣ (k - nb) := by
    have h1 : f ∣ (k - nb) * b := by
      rw [← hdb]; exact Nat.dvd_add ⟨na * e, by ring⟩ ⟨nc * f, by ring⟩
    have hsum : (k - nb) * b + (k - nb) * e ^ 2 = (k - nb) * f ^ 2 := by
      rw [← Nat.mul_add, hb]
    have h2 : f ∣ (k - nb) * e ^ 2 := by
      have h3 : f ∣ (k - nb) * f ^ 2 := ⟨(k - nb) * f, by ring⟩
      have h4 : (k - nb) * e ^ 2 = (k - nb) * f ^ 2 - (k - nb) * b := by omega
      rw [h4]; exact Nat.dvd_sub h3 h1
    exact (Nat.Coprime.pow_right 2 hcop.symm).dvd_of_dvd_mul_right h2
  
  have hnb : nb = k := by
    rcases hfd with ⟨j, hj⟩
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp only [Nat.mul_zero] at hj; omega
    · exfalso; have : f ≤ f * j := Nat.le_mul_of_pos_right f h; omega
  subst hnb
  have hef0 : 0 < e * f := Nat.mul_pos (by omega) (by omega)
  have hf2 : 0 < f ^ 2 := pow_pos (by omega : 0 < f) 2
  constructor
  · by_contra h
    have : 1 * (e * f) ≤ na * (e * f) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨rfl, ?_⟩
  by_contra h
  have : 1 * f ^ 2 ≤ nc * f ^ 2 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem c_side_no_b (e f b k na nb nc : ℕ) (he : 1 ≤ e) (hef : e < f)
    (hcop : Nat.Coprime e f) (hb : b + e ^ 2 = f ^ 2) (hk : k < f)
    (heq : na * (e * f) + nb * b + nc * f ^ 2 = k * f ^ 2) :
    nb = 0 := by
  have hbz : (b : ℤ) + (e : ℤ) ^ 2 = (f : ℤ) ^ 2 := by exact_mod_cast hb
  have hcast : (na : ℤ) * ((e : ℤ) * f) + (nb : ℤ) * b + (nc : ℤ) * (f : ℤ) ^ 2
      = (k : ℤ) * (f : ℤ) ^ 2 := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) heq
  
  have hfnb : f ∣ nb :=
    f_dvd_nb e f b nb hcop hb ⟨(k : ℤ) * f - na * e - nc * f, by linear_combination hcast⟩
  obtain ⟨s, hs⟩ := hfnb
  subst hs
  by_contra hcon
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (by simp [h]) hcon
    · exact h
  have hfz : ((f : ℤ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hez0 : ((e : ℤ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  
  have h2 : (na : ℤ) * e + (s : ℤ) * b + (nc : ℤ) * f = (k : ℤ) * f := by
    refine mul_left_cancel₀ hfz ?_
    push_cast at hcast ⊢; linear_combination hcast
  
  have hkle : k ≤ s * f + nc := by
    have : f ≤ s * f := Nat.le_mul_of_pos_left f hs1
    omega
  have hcastq : (((s * f + nc - k : ℕ)) : ℤ) = ((s : ℤ) * f + nc) - k := by
    push_cast [Nat.cast_sub hkle]; ring
  have hdz : (e : ℤ) ∣ (f : ℤ) * (((s : ℤ) * f + nc) - k) :=
    ⟨(s : ℤ) * e - na, by linear_combination h2 - (s : ℤ) * hbz⟩
  have hdn : e ∣ f * (s * f + nc - k) := by
    rw [← hcastq] at hdz
    exact_mod_cast hdz
  obtain ⟨t, ht⟩ := Nat.Coprime.dvd_of_dvd_mul_left hcop hdn
  have htz : ((s : ℤ) * f + nc) - k = (e : ℤ) * t := by
    have h3 : ((s * f + nc - k : ℕ) : ℤ) = ((e : ℤ)) * t := by exact_mod_cast ht
    rw [← hcastq]; exact h3
  
  have h4 : (na : ℤ) + (t : ℤ) * f = (s : ℤ) * e := by
    refine mul_left_cancel₀ hez0 ?_
    linear_combination h2 - (s : ℤ) * hbz - (f : ℤ) * htz
  
  have hsz : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
  have hez : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
  have hefz : (e : ℤ) < f := by exact_mod_cast hef
  have hkz : (k : ℤ) < f := by exact_mod_cast hk
  have hnaz : (0 : ℤ) ≤ (na : ℤ) := Int.natCast_nonneg na
  have hncz : (0 : ℤ) ≤ (nc : ℤ) := Int.natCast_nonneg nc
  
  have htf : (t : ℤ) * f ≤ (s : ℤ) * e := by linarith
  have h9 : (s : ℤ) * e < (s : ℤ) * f := mul_lt_mul_of_pos_left hefz (by linarith)
  have hts : (t : ℤ) < s := lt_of_mul_lt_mul_right (by linarith) (by linarith : (0 : ℤ) ≤ (f : ℤ))
  
  have h5a : (e : ℤ) * t ≤ (e : ℤ) * (s - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5b : (e : ℤ) * (s - 1) ≤ ((f : ℤ) - 1) * (s - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h6 : (s : ℤ) * f - f + 1 ≤ (e : ℤ) * t := by linarith
  have hexp : ((f : ℤ) - 1) * ((s : ℤ) - 1) = (f : ℤ) * s - f - s + 1 := by ring
  have hcomm : (s : ℤ) * f = (f : ℤ) * s := by ring
  linarith

theorem c_side_words_scale (e f k na nc : ℕ) (he : 1 ≤ e) (hef : e < f) (hcop : Nat.Coprime e f)
    (heq : na * (e * f) + nc * f ^ 2 = k * f ^ 2) :
    ∃ q, na = q * f ∧ q * e + nc = k := by
  have hf0 : 0 < f := by omega
  have h2 : na * e + nc * f = k * f := by
    have hz : (f : ℤ) * ((na : ℤ) * e + (nc : ℤ) * f) = (f : ℤ) * ((k : ℤ) * f) := by
      have hc : (na : ℤ) * ((e : ℤ) * f) + (nc : ℤ) * (f : ℤ) ^ 2 = (k : ℤ) * (f : ℤ) ^ 2 := by
        exact_mod_cast heq
      linear_combination hc
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr (show f ≠ 0 by omega)) hz
  have hfna : f ∣ na := by
    have h3 : f ∣ na * e := by
      have hk : f ∣ k * f := ⟨k, Nat.mul_comm k f⟩
      have hc : f ∣ nc * f := ⟨nc, Nat.mul_comm nc f⟩
      have h5 : na * e = k * f - nc * f := by omega
      rw [h5]; exact Nat.dvd_sub hk hc
    exact (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_right h3
  obtain ⟨q, hq⟩ := hfna
  refine ⟨q, by rw [hq, Nat.mul_comm], ?_⟩
  refine Nat.eq_of_mul_eq_mul_left hf0 ?_
  calc f * (q * e + nc) = (f * q) * e + nc * f := by ring
    _ = k * f := by rw [← hq]; exact h2
    _ = f * k := by ring

theorem c_side_b_word_at_f (e f b : ℕ) (hef : e ≤ f) (hb : b + e ^ 2 = f ^ 2) :
    e * (e * f) + f * b + 0 * f ^ 2 = f * f ^ 2 := by
  have hz : (b : ℤ) + (e : ℤ) ^ 2 = (f : ℤ) ^ 2 := by exact_mod_cast hb
  have : (e : ℤ) * ((e : ℤ) * f) + (f : ℤ) * b + 0 * (f : ℤ) ^ 2 = (f : ℤ) * (f : ℤ) ^ 2 := by
    linear_combination (f : ℤ) * hz
  exact_mod_cast this

theorem b_side_alt_word_at_f (e f b : ℕ) (hef : e ≤ f) (hb : b + e ^ 2 = f ^ 2) :
    (f - e) * (e * f) + 0 * b + (f - e) * f ^ 2 = f * b := by
  have hz : (b : ℤ) + (e : ℤ) ^ 2 = (f : ℤ) ^ 2 := by exact_mod_cast hb
  have hz2 : ((f - e : ℕ) : ℤ) = (f : ℤ) - e := by
    push_cast [Nat.cast_sub hef]; ring
  have : ((f - e : ℕ) : ℤ) * ((e : ℤ) * f) + 0 * b + ((f - e : ℕ) : ℤ) * (f : ℤ) ^ 2
      = (f : ℤ) * b := by
    rw [hz2]; linear_combination (-(f : ℤ)) * hz
  exact_mod_cast this

end Erdos634.Inflation
end PackMod_01_03

section PackMod_01_04
namespace Erdos634.FourCompCongruence

private theorem three_zero : (3 : ZMod 3) = 0 := rfl

theorem not_both_even {e f : ℤ} (hc : IsCoprime e f) : ¬ ((2 : ℤ) ∣ e ∧ (2 : ℤ) ∣ f) := by
  rintro ⟨he, hf⟩
  obtain ⟨u, v, huv⟩ := hc
  have h2 : (2 : ℤ) ∣ 1 := by
    rw [← huv]; exact dvd_add (Dvd.dvd.mul_left he u) (Dvd.dvd.mul_left hf v)
  omega

theorem even_iff_zmod4 (e : ℤ) : (2 : ℤ) ∣ e ↔ (((e : ZMod 4)) = 0 ∨ ((e : ZMod 4)) = 2) := by
  constructor
  · rintro ⟨k, rfl⟩
    have key : ∀ K : ZMod 4, 2 * K = 0 ∨ 2 * K = 2 := by decide
    have h := key ((k : ZMod 4))
    push_cast
    exact h
  · intro h
    rcases h with h | h
    · have h4 : (4 : ℤ) ∣ e := (ZMod.intCast_zmod_eq_zero_iff_dvd e 4).mp h
      obtain ⟨c, hc⟩ := h4; exact ⟨2 * c, by linarith⟩
    · have h0 : ((e - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h]; ring
      have h4 : (4 : ℤ) ∣ (e - 2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h0
      obtain ⟨c, hc⟩ := h4; exact ⟨2 * c + 1, by linarith⟩

theorem B_never_square {e f v : ℤ} (hc : IsCoprime e f) : 3 * f ^ 2 - e ^ 2 ≠ v ^ 2 := by
  intro h
  have hcast : 3 * ((f : ZMod 3)) ^ 2 - ((e : ZMod 3)) ^ 2 = ((v : ZMod 3)) ^ 2 := by
    have := congrArg (fun z : ℤ => (z : ZMod 3)) h; push_cast at this; exact this
  have h3 : ((v : ZMod 3)) ^ 2 + ((e : ZMod 3)) ^ 2 = 0 := by
    linear_combination -hcast + ((f : ZMod 3)) ^ 2 * three_zero
  have key : ∀ V E : ZMod 3, V ^ 2 + E ^ 2 = 0 → V = 0 ∧ E = 0 := by decide
  obtain ⟨hv0, he0⟩ := key _ _ h3
  have hve : (3 : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp hv0
  have hee : (3 : ℤ) ∣ e := (ZMod.intCast_zmod_eq_zero_iff_dvd e 3).mp he0
  obtain ⟨a, ha⟩ := hee
  obtain ⟨b, hb⟩ := hve
  have hf2 : f ^ 2 = 3 * (a ^ 2 + b ^ 2) := by
    rw [ha, hb] at h; nlinarith [h]
  have hff : ((f : ZMod 3)) ^ 2 = 0 := by
    have hc2 : ((f : ZMod 3)) ^ 2 = 3 * (((a : ZMod 3)) ^ 2 + ((b : ZMod 3)) ^ 2) := by
      have := congrArg (fun z : ℤ => (z : ZMod 3)) hf2; push_cast at this; exact this
    rw [hc2, three_zero, zero_mul]
  have keyf : ∀ F : ZMod 3, F ^ 2 = 0 → F = 0 := by decide
  have hfd : (3 : ℤ) ∣ f := (ZMod.intCast_zmod_eq_zero_iff_dvd f 3).mp (keyf _ hff)
  obtain ⟨u, w, huv⟩ := hc
  have hone : (3 : ℤ) ∣ 1 := by
    rw [← huv]
    exact dvd_add (Dvd.dvd.mul_left ⟨a, ha⟩ u) (Dvd.dvd.mul_left hfd w)
  omega

theorem A_square_forces {e f u : ℤ} (hc : IsCoprime e f) (h : 2 * f ^ 2 - e ^ 2 = u ^ 2) :
    (((3 * f ^ 2 - e ^ 2 : ℤ)) : ZMod 4) = 2 := by
  have hne := not_both_even hc
  have hE : ¬ (((e : ZMod 4)) = 0 ∨ ((e : ZMod 4)) = 2) ∨
            ¬ (((f : ZMod 4)) = 0 ∨ ((f : ZMod 4)) = 2) := by
    by_contra hcon
    push_neg at hcon
    exact hne ⟨(even_iff_zmod4 e).mpr hcon.1, (even_iff_zmod4 f).mpr hcon.2⟩
  have h4 : 2 * ((f : ZMod 4)) ^ 2 - ((e : ZMod 4)) ^ 2 = ((u : ZMod 4)) ^ 2 := by
    have := congrArg (fun z : ℤ => (z : ZMod 4)) h; push_cast at this; exact this
  have key : ∀ E F U : ZMod 4,
      2 * F ^ 2 - E ^ 2 = U ^ 2 →
      (¬ (E = 0 ∨ E = 2) ∨ ¬ (F = 0 ∨ F = 2)) →
      3 * F ^ 2 - E ^ 2 = 2 := by decide
  have hres := key _ _ _ h4 hE
  push_cast
  exact hres

theorem fourcomp_prime_eq_two {e f u v : ℤ} {N : ℕ} (hc : IsCoprime e f) (hN : Nat.Prime N)
    (hA : 2 * f ^ 2 - e ^ 2 = u ^ 2) (hB : 3 * f ^ 2 - e ^ 2 = (N : ℤ) * v ^ 2) : N = 2 := by
  have h2 := A_square_forces hc hA
  rw [hB] at h2
  push_cast at h2
  have key : ∀ Nz Vz : ZMod 4, Nz * Vz ^ 2 = 2 → Nz = 2 := by decide
  have hNz : ((N : ZMod 4)) = 2 := key _ _ h2
  have h0 : (((N : ℤ) - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hNz]; ring
  have hd4 : (4 : ℤ) ∣ ((N : ℤ) - 2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h0
  obtain ⟨c, hcc⟩ := hd4
  have hd2 : (2 : ℤ) ∣ (N : ℤ) := ⟨2 * c + 1, by linarith⟩
  have hd2n : (2 : ℕ) ∣ N := by exact_mod_cast hd2
  exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hN).mp hd2n).symm

theorem fourcomp_no_odd_prime {e f : ℤ} {N : ℕ} (hc : IsCoprime e f) (hN : Nat.Prime N)
    (hsplit : (∃ u v : ℤ, 2 * f ^ 2 - e ^ 2 = (N : ℤ) * u ^ 2 ∧ 3 * f ^ 2 - e ^ 2 = v ^ 2) ∨
              (∃ u v : ℤ, 2 * f ^ 2 - e ^ 2 = u ^ 2 ∧ 3 * f ^ 2 - e ^ 2 = (N : ℤ) * v ^ 2)) :
    N = 2 := by
  rcases hsplit with ⟨u, v, _, hv⟩ | ⟨u, v, hu, hv⟩
  · exact absurd hv (B_never_square hc)
  · exact fourcomp_prime_eq_two hc hN hu hv

end Erdos634.FourCompCongruence
end PackMod_01_04

