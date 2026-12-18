import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Weighted

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

namespace Scholz.Chain

open Finset

variable (C : Chain)

open Classical in
 
noncomputable def wsp (Φ : Finset ℕ) (x : ℕ → ℕ) (u : ℕ) : ℕ := if u ∈ Φ then x u else 1

open Classical in
 
noncomputable def Wt (Φ : Finset ℕ) (x : ℕ → ℕ) (v : ℕ) (u : ℕ) : ℕ :=
  if u = v then 1 else
  if hu : v < u ∧ u ≤ C.N then
    have h1 : C.bp u < u := C.bp_lt u (by omega) hu.2
    have h2 : C.sp u < u := C.sp_lt (by omega) hu.2
    Wt Φ x v (C.bp u) + wsp Φ x u * Wt Φ x v (C.sp u)
  else 0
termination_by u

lemma Wt_self (Φ : Finset ℕ) (x : ℕ → ℕ) (v : ℕ) : C.Wt Φ x v v = 1 := by
  rw [Wt, if_pos rfl]

lemma Wt_of_lt (Φ : Finset ℕ) (x : ℕ → ℕ) {v u : ℕ} (h : u < v) : C.Wt Φ x v u = 0 := by
  rw [Wt, if_neg (by omega), dif_neg (by omega)]

lemma Wt_unfold (Φ : Finset ℕ) (x : ℕ → ℕ) {v u : ℕ} (h : v < u) (hN : u ≤ C.N) :
    C.Wt Φ x v u = C.Wt Φ x v (C.bp u) + wsp Φ x u * C.Wt Φ x v (C.sp u) := by
  rw [Wt, if_neg (by omega), dif_pos ⟨h, hN⟩]

lemma Wt_zero_eq_W (Φ : Finset ℕ) (x : ℕ → ℕ) : ∀ u, C.Wt Φ x 0 u = C.W Φ x u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases Nat.eq_zero_or_pos u with rfl | h0
    · rw [Wt_self, W_zero]
    · by_cases hN : u ≤ C.N
      · rw [C.Wt_unfold Φ x h0 hN, C.W_unfold Φ x h0 hN, ih _ (C.bp_lt u h0 hN),
          ih _ (C.sp_lt h0 hN)]; rfl
      · rw [Wt, if_neg (by omega), dif_neg (by omega), W, dif_neg (by omega), if_neg (by omega)]

lemma Wt_congr (Φ : Finset ℕ) {x x' : ℕ → ℕ} (v : ℕ) :
    ∀ u, (∀ t, t ≤ u → x t = x' t) → C.Wt Φ x v u = C.Wt Φ x' v u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hx
    by_cases huv : u = v
    · subst huv; rw [Wt_self, Wt_self]
    by_cases hu : v < u ∧ u ≤ C.N
    · have h1 := C.bp_lt u (by omega) hu.2
      have h2 := C.sp_lt (by omega) hu.2
      rw [C.Wt_unfold Φ x hu.1 hu.2, C.Wt_unfold Φ x' hu.1 hu.2,
        ih _ h1 (fun t ht => hx t (by omega)), ih _ h2 (fun t ht => hx t (by omega))]
      simp only [wsp, hx u le_rfl]
    · rw [Wt, if_neg huv, dif_neg hu, Wt, if_neg huv, dif_neg hu]

theorem Wt_incr (Φ : Finset ℕ) {x x' : ℕ → ℕ} {g : ℕ} (hgΦ : g ∈ Φ) (hg0 : 0 < g)
    (hgN : g ≤ C.N) (hxg : x g = 0) (hx'g : x' g = 1) (hxx : ∀ t, t ≠ g → x t = x' t) :
    ∀ u, C.W Φ x' u = C.W Φ x u + C.Wt Φ x g u * C.W Φ x (C.sp g) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases lt_trichotomy u g with hlt | rfl | hgt
    · rw [C.Wt_of_lt Φ x hlt, zero_mul, add_zero, ← C.Wt_zero_eq_W, ← C.Wt_zero_eq_W]
      exact C.Wt_congr Φ 0 u (fun t ht => (hxx t (by omega)).symm)
    · have hb := C.bp_lt u hg0 hgN
      have hs := C.sp_lt hg0 hgN
      rw [C.W_unfold Φ x' hg0 hgN, C.W_unfold Φ x hg0 hgN, Wt_self, if_pos hgΦ, if_pos hgΦ,
        hxg, hx'g]
      have e : C.W Φ x' (C.bp u) = C.W Φ x (C.bp u) := by
        rw [← C.Wt_zero_eq_W, ← C.Wt_zero_eq_W]
        exact C.Wt_congr Φ 0 _ (fun t ht => (hxx t (by omega)).symm)
      have e2 : C.W Φ x' (C.sp u) = C.W Φ x (C.sp u) := by
        rw [← C.Wt_zero_eq_W, ← C.Wt_zero_eq_W]
        exact C.Wt_congr Φ 0 _ (fun t ht => (hxx t (by omega)).symm)
      rw [e, e2]; ring
    · by_cases huN : u ≤ C.N
      · have h0 : 0 < u := by omega
        have hb := C.bp_lt u h0 huN
        have hs := C.sp_lt h0 huN
        rw [C.W_unfold Φ x' h0 huN, C.W_unfold Φ x h0 huN, C.Wt_unfold Φ x hgt huN,
          ih _ hb, ih _ hs]
        have hw : (if u ∈ Φ then x' u else 1) = (if u ∈ Φ then x u else 1) := by
          rw [hxx u (by omega)]
        rw [hw]; unfold wsp; ring
      · rw [W, dif_neg (by omega), if_neg (by omega), W, dif_neg (by omega), if_neg (by omega),
          Wt, if_neg (by omega), dif_neg (by omega)]; simp

end Scholz.Chain
