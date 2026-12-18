import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Except
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Avoid

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

namespace Scholz

open Finset

namespace Chain

variable (C : Chain)

lemma cnt_zero_of_jump {Φ S : Finset ℕ} {j f : ℕ} (hjΦ : j ∈ Φ) (hjS : j ∈ S) (hfS : f ∈ S)
    (hf1 : C.sp j < f) (hf2 : f < j) :
    ∀ u, j ≤ u → u ≤ C.N → C.cnt Φ S 0 u = 0 := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hju huN
    have hu0 : 0 < u := by omega
    rw [C.cnt_unfold hu0 huN]
    rcases lt_or_eq_of_le hju with hlt | rfl
    · 
      have hterm : ∀ p, p < u → Disjoint S (Ioo p u) → C.cnt Φ S 0 p = 0 := by
        intro p hpu hd
        by_cases hpj : j ≤ p
        · exact ih p hpu hpj (by omega)
        · exfalso; rw [not_le] at hpj
          exact Finset.disjoint_left.mp hd hjS (Finset.mem_Ioo.mpr ⟨hpj, hlt⟩)
      unfold bterm sterm
      have h1 := C.bp_lt u hu0 huN
      have h2 := C.sp_lt hu0 huN
      split_ifs with a b c d <;> simp_all
    · unfold bterm sterm
      have hnd : ¬ Disjoint S (Ioo (C.sp j) j) := fun hd =>
        Finset.disjoint_left.mp hd hfS (Finset.mem_Ioo.mpr ⟨hf1, hf2⟩)
      rw [if_pos ⟨hjΦ, hjS⟩, if_neg (fun h => h.2 hjS), if_neg hnd]

lemma cnt_zero_of_unread {Φ S : Finset ℕ} {j : ℕ} (hjS : j ∈ S)
    (hread : ∀ u, j < u → u ≤ C.N → C.bp u ≠ j ∧ (C.sp u = j → u ∈ Φ ∧ u ∉ S)) :
    ∀ u, j < u → u ≤ C.N → C.cnt Φ S 0 u = 0 := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hju huN
    have hu0 : 0 < u := by omega
    rw [C.cnt_unfold hu0 huN]
    have h1 := C.bp_lt u hu0 huN
    have h2 := C.sp_lt hu0 huN
    obtain ⟨hb, hs⟩ := hread u hju huN
    have hterm : ∀ p, p < u → p ≠ j → Disjoint S (Ioo p u) → C.cnt Φ S 0 p = 0 := by
      intro p hpu hpj hd
      rcases lt_or_gt_of_ne hpj with hlt | hgt
      · exfalso
        exact Finset.disjoint_left.mp hd hjS (Finset.mem_Ioo.mpr ⟨hlt, hju⟩)
      · exact ih p hpu hgt (by omega)
    unfold bterm sterm
    by_cases hspj : C.sp u = j
    · obtain ⟨huΦ, huS⟩ := hs hspj
      rw [if_neg (show ¬ (u ∈ Φ ∧ u ∈ S) from fun h => huS h.2),
        if_pos (show u ∈ Φ ∧ u ∉ S from ⟨huΦ, huS⟩), Nat.add_zero]
      split_ifs with hd
      · exact hterm _ h1 hb hd
      · rfl
    · split_ifs <;> simp_all

end Chain

namespace Setting

variable (P : Setting)

theorem pairs_le (Q : List (ℕ × ℕ)) (pat : ℕ × ℕ → Bool × Bool)
    (hnd : (pairElems Q).Nodup) (hsub : ∀ x ∈ pairElems Q, x ∈ P.C.Fset 10)
    (hfeas : ∀ S ∈ (P.C.Fset 10).powerset, P.C.ec 10 S P.C.N ≠ 0 → Avoids Q pat S) :
    (Q.length : ℝ) ≤ 2 ^ 17 * P.K := by
  classical
  set m := Q.length
  have hw := P.C.weight_le 10 (by norm_num)
  rw [P.nu_Y] at hw
  have hsubF : (P.C.Fset 10).powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0) ⊆
      (P.C.Fset 10).powerset.filter (fun S => Avoids Q pat S) := by
    intro S hS
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1, hfeas S hS.1 hS.2⟩
  have hcard := card_avoid Q (P.C.Fset 10) pat hnd hsub
  have h1 : P.n * 4 ^ m ≤ ((2 * 10 + 4) * P.C.nB 10 + 1) * (3 ^ m * 2 ^ P.C.nF 10) := by
    calc P.n * 4 ^ m ≤ ((2 * 10 + 4) * P.C.nB 10 + 1) *
          ((P.C.Fset 10).powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0)).card * 4 ^ m :=
          Nat.mul_le_mul_right _ hw
      _ ≤ ((2 * 10 + 4) * P.C.nB 10 + 1) *
          ((P.C.Fset 10).powerset.filter (fun S => Avoids Q pat S)).card * 4 ^ m := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; exact Finset.card_le_card hsubF
      _ = ((2 * 10 + 4) * P.C.nB 10 + 1) * (3 ^ m * 2 ^ P.C.nF 10) := by
          rw [mul_assoc, hcard]; rfl
  
  have hn := P.hn
  have h2 : (2 : ℝ) ^ P.c * 4 ^ m < ((24 : ℝ) * P.C.nB 10 + 1) * (3 ^ m * 2 ^ P.C.nF 10) := by
    have : ((2 ^ P.c * 4 ^ m : ℕ) : ℝ) < (((2 * 10 + 4) * P.C.nB 10 + 1) * (3 ^ m * 2 ^ P.C.nF 10) : ℕ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hn (by positivity)) h1
    push_cast at this; linarith
  have h3 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h2
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  have h5 : Real.logb 2 3 ≤ 8 / 5 := by
    have : (3 : ℝ) ^ 5 ≤ 2 ^ 8 := by norm_num
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) this
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    push_cast at this; linarith
  rw [h4] at h3
  
  have hB := P.nB_le' 10 le_rfl
  have hK := P.K_ge
  have hbc := P.b_le_c
  have hl := logb_le_shift ((24 : ℝ) * P.C.nB 10 + 1) (by positivity) 20
  have hBK : ((24 : ℝ) * P.C.nB 10 + 1) / 2 ^ 20 ≤ P.K / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast at hB; nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  push_cast at h3 hl
  nlinarith

end Setting

end Scholz
