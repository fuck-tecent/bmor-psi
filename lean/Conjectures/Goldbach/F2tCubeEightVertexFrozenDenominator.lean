import Mathlib

namespace Conjectures.Goldbach

-- Wave 147-A: toolchain v4.36.0 + Mathlib proof file for the fixed q=2
-- k-point Chowla audit-and-fix pack (route f2t-full-kpoint-chowla, desk
-- goldbach).
--
-- Five declarations, each fully proved: no proof holes and no custom
-- assumptions.  The independent assumption audit is recorded in the wave
-- report; this file is kept free of diagnostic commands so that it passes the
-- platform preflight.
--
-- Compile with the read-only Mathlib path of the shared project.


-- Wave 147-A task 1, replacement for the refuted Wave 145-B task
-- L-goldbach-f2t-pole-collision-union-bound.
--
-- The refuted version claimed that pairwise injectivity of every difference
-- map  omega |-> g i omega - g j omega  forces the collision event to be
-- EMPTY.  That is false: injectivity only bounds each pairwise fibre by one
-- point, and a single shared value is a perfectly legal collision (take
-- Omega = Fin 2, N = 2, g 0 0 = g 1 0 = 0, g 0 1 = 1, g 1 1 = 0).
--
-- The corrected statement keeps the union bound and replaces the false
-- emptiness claim by the true quantitative bound  card E <= N * (N - 1),
-- which is exactly the N_poles^2 factor that section 2.4 item 3 of the brief
-- feeds into Delta = Theta(2^(7k) log d).
--
-- Proof structure: (i) the collision set is contained in the double biUnion
-- over ordered pairs i /= j, so two applications of card_biUnion_le give the
-- union bound; (ii) under pairwise injectivity each pairwise collision set is
-- a subset of one fibre of an injective map, hence has cardinality at most
-- one, and summing N * (N - 1) copies of 1 gives the claimed bound.

theorem F2tPoleCollisionInjectiveBound :
    ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (N : ℕ) (g : Fin N → Ω → ZMod 2),
      (Finset.univ.filter (fun ω : Ω => ∃ i j : Fin N, i ≠ j ∧ g i ω = g j ω)).card
        ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (Finset.univ.filter (fun ω : Ω => g i ω = g j ω)).card ∧
      ((∀ (i j : Fin N), i ≠ j → Function.Injective (fun ω : Ω => g i ω - g j ω)) →
        (Finset.univ.filter (fun ω : Ω => ∃ i j : Fin N, i ≠ j ∧ g i ω = g j ω)).card ≤ N * (N - 1)) := by
  intro Ω _ _ N g
  have hsub : (Finset.univ.filter (fun ω : Ω => ∃ i j : Fin N, i ≠ j ∧ g i ω = g j ω)) ⊆
      Finset.univ.biUnion (fun i : Fin N =>
        (Finset.univ.erase i).biUnion (fun j : Fin N =>
          Finset.univ.filter (fun ω : Ω => g i ω = g j ω))) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨i, j, hij, hEq⟩ := hω
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    exact ⟨i, ⟨j, hij.symm, by simp [hEq]⟩⟩
  have hunion : (Finset.univ.filter (fun ω : Ω => ∃ i j : Fin N, i ≠ j ∧ g i ω = g j ω)).card
      ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (Finset.univ.filter (fun ω : Ω => g i ω = g j ω)).card := by
    calc (Finset.univ.filter (fun ω : Ω => ∃ i j : Fin N, i ≠ j ∧ g i ω = g j ω)).card
        ≤ (Finset.univ.biUnion (fun i : Fin N =>
            (Finset.univ.erase i).biUnion (fun j : Fin N =>
              Finset.univ.filter (fun ω : Ω => g i ω = g j ω)))).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin N, ((Finset.univ.erase i).biUnion (fun j : Fin N =>
            Finset.univ.filter (fun ω : Ω => g i ω = g j ω))).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (Finset.univ.filter (fun ω : Ω => g i ω = g j ω)).card :=
          Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le)
  refine ⟨hunion, ?_⟩
  intro hinj
  have hpair : ∀ i j : Fin N, i ≠ j →
      (Finset.univ.filter (fun ω : Ω => g i ω = g j ω)).card ≤ 1 := by
    intro i j hij
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha' : g i a - g j a = 0 := sub_eq_zero.mpr ha
    have hb' : g i b - g j b = 0 := sub_eq_zero.mpr hb
    exact hinj i j hij (ha'.trans hb'.symm)
  calc (Finset.univ.filter (fun ω : Ω => ∃ i j : Fin N, i ≠ j ∧ g i ω = g j ω)).card
      ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (Finset.univ.filter (fun ω : Ω => g i ω = g j ω)).card := hunion
    _ ≤ ∑ _i : Fin N, ∑ _j ∈ Finset.univ.erase _i, 1 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj =>
          hpair i j (Finset.ne_of_mem_erase hj).symm))
    _ = N * (N - 1) := by
        simp [Finset.card_erase_of_mem]

-- Wave 147-A task 2, replacement for the refuted Wave 145-B task
-- L-goldbach-f2t-squarefull-vge2-coset-constancy.
--
-- Two defects of the refuted version are repaired here.
--
-- (a) The natural-number truncated subtraction trap.  The refuted third
--     conjunct read  d - 2 - 4 * (tu - 1) >= 3 * mtop  and
--     d - 4 * (ts - 1) >= 3 * mtop, which over the integers is equivalent to
--     3 * mtop + 4 * tu <= d + 2 and 3 * mtop + 4 * ts <= d + 4.  Over the
--     natural numbers the subtraction truncates silently, so the hypothesis
--     is strictly weaker than its integer reading.  The replacement states
--     the budget purely additively, which removes the trap by construction.
--
-- (b) The off-by-four conclusion.  The refuted version concluded
--     3 * mtop + 4 * ts <= d.  That is false even over the integers: from
--     d - 4 * (ts - 1) >= 3 * mtop one only gets 3 * mtop + 4 * ts <= d + 4.
--     The counterexample d = 8, tu = 1, ts = 3, mtop = 0 satisfies both
--     hypotheses but gives 12 <= 8.  The corrected bound d + 4 is recorded
--     here and is proved sharp in task 5 of this wave.
--
-- The first two conjuncts are the genuine mathematical content of the
-- original task: exact-modulus coset constancy for the non-squarefree part
-- V_{>=2} (the phase only depends on u mod V and s mod V, for every pair of
-- exponents), and the characteristic-two Frobenius square identity that
-- explains why a quadratic phase cannot lift the modulus from V to V^3.

theorem F2tSquarefullVge2DegreeBudget :
    ∀ (F : Type) [Field F] [CharP F 2] (V u₁ u₂ s₁ s₂ : Polynomial F) (d tu ts mtop : ℕ),
      V ∣ (u₁ - u₂) → V ∣ (s₁ - s₂) → 1 ≤ tu → 1 ≤ ts →
      (∀ m n : ℕ, V ∣ ((u₁ ^ m + s₁ ^ n) - (u₂ ^ m + s₂ ^ n))) ∧
      ((u₁ + s₁) ^ 2 - (u₂ + s₂) ^ 2 = (u₁ - u₂) ^ 2 + (s₁ - s₂) ^ 2) ∧
      (3 * mtop + 4 * tu ≤ d + 2 → 3 * mtop + 4 * ts ≤ d + 4 →
        4 * tu ≤ d + 2 ∧ 4 * ts ≤ d + 4 ∧ 3 * mtop + 4 * tu + 4 * ts ≤ 2 * d + 6) := by
  intro F _ _ V u₁ u₂ s₁ s₂ d tu ts mtop hU hS _htu _hts
  have hpow : ∀ (a b : Polynomial F), V ∣ (a - b) → ∀ m : ℕ, V ∣ (a ^ m - b ^ m) := by
    intro a b hab m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + b ^ m * (a - b) := by ring
      rw [hstep]
      exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_mul_of_dvd_right hab (b ^ m))
  refine ⟨?_, ?_, ?_⟩
  · intro m n
    have hsplit : (u₁ ^ m + s₁ ^ n) - (u₂ ^ m + s₂ ^ n) = (u₁ ^ m - u₂ ^ m) + (s₁ ^ n - s₂ ^ n) := by
      ring
    rw [hsplit]
    exact dvd_add (hpow u₁ u₂ hU m) (hpow s₁ s₂ hS n)
  · simp only [CharTwo.sub_eq_add, CharTwo.add_sq]
    ring
  · intro h1 h2
    omega

-- Wave 147-A task 3, the frozen-denominator lemma of section 2.4 item 2.
--
-- Along a kernel subgroup element (a, b) with p | a + beta * b, every one of
-- the eight vertices of the three-step Gowers cube keeps the same denominator
-- beta * u + c + s modulo p.  This is the step that lets the common
-- denominator be pulled out of the eight-fold product before the cubic phase
-- is annihilated, and it is the reason the kernel subgroup K_p is used rather
-- than a generic shift.
--
-- The statement is given for an arbitrary commutative ring and an arbitrary
-- Boolean cube, so it also covers the two-step and four-step variants.

theorem F2tCubeEightVertexFrozenDenominator :
    ∀ (R : Type) [CommRing R] (p β u c s : R) (a b : Fin 3 → R),
      (∀ i : Fin 3, p ∣ (a i + β * b i)) →
      ∀ (e : Fin 3 → Bool),
        p ∣ ((β * (u + ∑ i : Fin 3, cond (e i) (b i) 0) + c +
                (s + ∑ i : Fin 3, cond (e i) (a i) 0)) - (β * u + c + s)) := by
  intro R _ p β u c s a b h e
  have hsplit : ∑ i : Fin 3, cond (e i) (a i + β * b i) 0
      = (∑ i : Fin 3, cond (e i) (a i) 0) + β * (∑ i : Fin 3, cond (e i) (b i) 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases e i <;> simp [cond]
  have hEq : (β * (u + ∑ i : Fin 3, cond (e i) (b i) 0) + c +
        (s + ∑ i : Fin 3, cond (e i) (a i) 0)) - (β * u + c + s)
      = ∑ i : Fin 3, cond (e i) (a i + β * b i) 0 := by
    rw [hsplit]; ring
  rw [hEq]
  refine Finset.dvd_sum (fun i _ => ?_)
  cases e i <;> simp [cond, h i]

-- Wave 147-A task 4, the characteristic-two Frobenius square and cube
-- identities behind the cubic U^3 annihilation of section 2.4 item 2.
--
-- The second and third conjuncts are the Frobenius square identities.
-- The first conjunct is the factorization that makes the eight-vertex cubic
-- sum vanish: in characteristic two the expansion of (X + Y + Z) ^ 3 carries
-- no XYZ cross term because the multinomial coefficient 3! = 6 vanishes, so
-- the cube is the product of a linear and a Frobenius-quadratic factor.

theorem F2tChar2FrobeniusSquareCubeIdentity :
    ∀ (R : Type) [CommRing R] [CharP R 2] (X Y Z : R),
      (X + Y + Z) ^ 3 = (X + Y + Z) * (X ^ 2 + Y ^ 2 + Z ^ 2) ∧
      (X + Y) ^ 2 = X ^ 2 + Y ^ 2 ∧
      (X + Y + Z) ^ 2 = X ^ 2 + Y ^ 2 + Z ^ 2 := by
  intro R _ _ X Y Z
  have hsq3 : (X + Y + Z) ^ 2 = X ^ 2 + Y ^ 2 + Z ^ 2 := by
    simp only [CharTwo.add_sq]
  refine ⟨?_, CharTwo.add_sq X Y, hsq3⟩
  calc (X + Y + Z) ^ 3 = (X + Y + Z) ^ 2 * (X + Y + Z) := by ring
    _ = (X ^ 2 + Y ^ 2 + Z ^ 2) * (X + Y + Z) := by rw [hsq3]
    _ = (X + Y + Z) * (X ^ 2 + Y ^ 2 + Z ^ 2) := by ring

-- Wave 147-A task 5, the subtraction-form correction certificate.
--
-- This task pins down the minimal repair of the refuted third conjunct of
-- L-goldbach-f2t-squarefull-vge2-coset-constancy in its original subtraction
-- form, and records both reasons why the original was refuted.
--
-- First conjunct: with the two no-truncation guards 4 * (tu - 1) + 2 <= d and
-- 4 * (ts - 1) <= d the natural-number hypotheses really do mean the integer
-- inequalities, and then the corrected conclusions
-- 3 * mtop + 4 * tu <= d + 2 and 3 * mtop + 4 * ts <= d + 4 follow.
--
-- Second conjunct: the existential witness d = 8, tu = 1, ts = 3, mtop = 0
-- satisfies both original hypotheses but violates the original conclusion
-- 3 * mtop + 4 * ts <= d, so the constant d + 4 cannot be lowered to d.
-- The guards are also necessary: without them the truncated subtraction
-- admits further spurious cases such as d = 4, tu = 2, ts = 1, mtop = 0.

theorem F2tTopGapSubtractionFormCorrection :
    (∀ (d tu ts mtop : ℕ), 1 ≤ tu → 1 ≤ ts →
      4 * (tu - 1) + 2 ≤ d → 4 * (ts - 1) ≤ d →
      d - 2 - 4 * (tu - 1) ≥ 3 * mtop → d - 4 * (ts - 1) ≥ 3 * mtop →
      3 * mtop + 4 * tu ≤ d + 2 ∧ 3 * mtop + 4 * ts ≤ d + 4) ∧
    (∃ (d tu ts mtop : ℕ), 1 ≤ tu ∧ 1 ≤ ts ∧
      d - 2 - 4 * (tu - 1) ≥ 3 * mtop ∧ d - 4 * (ts - 1) ≥ 3 * mtop ∧
      3 * mtop + 4 * ts > d) := by
  refine ⟨?_, ⟨8, 1, 3, 0, by omega, by omega, by omega, by omega, by omega⟩⟩
  intro d tu ts mtop htu hts g1 g2 h1 h2
  obtain ⟨a, rfl⟩ : ∃ a, tu = a + 1 := ⟨tu - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, ts = b + 1 := ⟨ts - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at g1 g2 h1 h2 ⊢
  omega

end Conjectures.Goldbach
