import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Sec3l

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

lemma frac_bounds (a b : ℝ) (l : ℕ) (hl : 1 ≤ l) (ha : 0 < a)
    (h1 : 2 ^ (l - 1) * a ≤ b) (h2 : b ≤ 2 ^ l * a) :
    (1 / 2 : ℝ) ^ (l + 2) ≤ a / (2 * b + a) ∧ a / (2 * b + a) ≤ (1 / 2 : ℝ) ^ l := by
  have hp : (2 : ℝ) ^ l = 2 * 2 ^ (l - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℝ) < 2 ^ (l - 1) := by positivity
  have hb : 0 < b := lt_of_lt_of_le (by positivity) h1
  rw [one_div_pow, one_div_pow]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
    have h1' : (1 : ℝ) ≤ 2 ^ (l - 1) := one_le_pow₀ (by norm_num)
    rw [hp] at h2 ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1' ha.le]
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [hp]; nlinarith

def Good (i : ℕ) : Prop :=
  i < P.C.nF 10 ∧ P.Cl (P.gate i) ∧ 1 ≤ P.epsv (P.gate i) ∧
    P.C.bp (P.C.sp (P.gate i) + 1) = P.C.sp (P.gate i) ∧
    (P.C.sp (P.gate i) ∈ P.C.Fset 10 →
      P.Cl (P.C.sp (P.gate i)) ∧
        P.C.bp (P.C.sp (P.C.sp (P.gate i)) + 1) = P.C.sp (P.C.sp (P.gate i))) ∧
    (P.HasNext (P.gate i) → P.Cl (P.nxt (P.gate i)) ∧ 1 ≤ P.epsv (P.nxt (P.gate i)))

section NineP

variable {i : ℕ} (hG : P.Good i)
include hG

lemma Lf_cases : P.Lf i = 1 ∨
    (P.C.sp (P.gate i) ∈ P.Iset i ∧
      (1 / 2 : ℝ) ^ (P.C.l 10 (P.C.sp (P.gate i)) + 2) ≤ P.Lf i - 1 ∧
      P.Lf i - 1 ≤ (1 / 2 : ℝ) ^ P.C.l 10 (P.C.sp (P.gate i))) := by
  classical
  obtain ⟨hi, hg, he, hent, hL, -⟩ := hG
  obtain ⟨-, hs⟩ := P.U1_par hg
  rcases hs with hs | ⟨hs, hUF⟩
  · left; exact P.Lf_eq_one_of_UU hi hg hent hs
  · 
    have hspan := P.Cl_span hg
    have hje := P.Cl_j_eq hg
    have hjN := (P.Cl_pos hg).2
    have hG1 := P.Cl_G_mid hg (m := 1) le_rfl (by omega)
    have hnF : P.C.sp (P.gate i) + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hG1
    obtain ⟨⟨hU0, hUN⟩, -⟩ := (P.C.mem_Fset).mp hUF
    have hUbp := P.U_bp hg hUF
    
    have hW1 : P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) + 1) =
        P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i)) +
          P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) - 1) := by
      rw [P.C.W_unfold _ _ (u := P.C.sp (P.gate i) + 1) (by omega) (by omega), if_neg hnF,
        hent, hs, one_mul]
    have hWU : P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i)) =
        P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) - 1) +
          P.xI i (P.C.sp (P.gate i)) * P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.C.sp (P.gate i))) := by
      rw [P.C.W_unfold _ _ (u := P.C.sp (P.gate i)) hU0 hUN, if_pos hUF, hUbp]
    have hWm := P.W_pos (P.xI i) (P.C.sp (P.gate i) - 1) (by omega)
    by_cases hx : P.C.sp (P.gate i) ∈ P.Iset i
    · right
      have hx1 : P.xI i (P.C.sp (P.gate i)) = 1 := by unfold xI ind; rw [if_pos hx]
      rw [hx1, one_mul] at hWU
      obtain ⟨hLc, hLent⟩ := hL hUF
      obtain ⟨b1, b2⟩ := P.W_A_bounds hLc (P.xI i) hLent
      have hspanL := P.Cl_span hLc
      have hULpos := P.W_pos (P.xI i) (P.C.sp (P.C.sp (P.gate i)))
        (by have := P.C.sp_lt hU0 hUN; omega)
      have hlL : P.C.l 10 (P.C.sp (P.gate i)) =
          P.C.h 10 (P.C.sp (P.gate i)) - P.C.h 10 (P.C.sp (P.C.sp (P.gate i))) := rfl
      have hf := frac_bounds (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.C.sp (P.gate i))) : ℝ)
        (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) - 1) : ℝ)
        (P.C.l 10 (P.C.sp (P.gate i))) (by rw [hlL]; omega) (by exact_mod_cast hULpos)
        (by rw [hlL]; exact_mod_cast b1) (by rw [hlL]; exact_mod_cast b2)
      have heq : P.Lf i - 1 = (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.C.sp (P.gate i))) : ℝ) /
          (2 * (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) - 1) : ℝ) +
            (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.C.sp (P.gate i))) : ℝ)) := by
        unfold Lf
        rw [hW1, hWU]
        push_cast
        have : (0 : ℝ) < (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) - 1) : ℝ) := by
          exact_mod_cast hWm
        field_simp
        ring
      rw [heq]
      exact ⟨hx, hf.1, hf.2⟩
    · left
      have hx0 : P.xI i (P.C.sp (P.gate i)) = 0 := (P.xI_eq_zero_iff).mpr hx
      rw [hx0, zero_mul, add_zero] at hWU
      unfold Lf
      rw [hW1, hWU]
      push_cast
      have : (0 : ℝ) < (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) - 1) : ℝ) := by
        exact_mod_cast hWm
      field_simp
      ring

lemma Rf_cases : P.Rf i = 1 ∨
    (P.HasNext (P.gate i) ∧ P.nxt (P.gate i) ∈ P.Iset i ∧
      (1 / 2 : ℝ) ^ (P.C.l 10 (P.nxt (P.gate i)) + 2) ≤ P.Rf i - 1 ∧
      P.Rf i - 1 ≤ (1 / 2 : ℝ) ^ P.C.l 10 (P.nxt (P.gate i))) := by
  classical
  obtain ⟨hi, hg, he, hent, -, hR⟩ := hG
  have hpos := P.cTR_pos hi hg
  have hcr : (0 : ℝ) < 2 * (P.cT i : ℝ) + P.cR i := by exact_mod_cast hpos
  have he2 := P.epsv_le_two (P.gate i)
  rcases (show P.epsv (P.gate i) = 1 ∨ P.epsv (P.gate i) = 2 by omega) with h1 | h2
  · 
    have hRf : P.Rf i - 1 = (P.cR i : ℝ) / (2 * P.cT i + P.cR i) := by
      unfold Rf; rw [h1]; push_cast; field_simp; ring
    have hc := P.cR_eq hi hg
    by_cases hn : P.HasNext (P.gate i) ∧ P.nxt (P.gate i) ∈ P.Iset i ∧
        0 < P.C.Wt (P.C.Fset 10) (P.xI i) (P.nxt (P.gate i)) P.C.N
    · right
      obtain ⟨hn1, hn2, hn3⟩ := hn
      refine ⟨hn1, hn2, ?_⟩
      have hx1 : P.xI i (P.nxt (P.gate i)) = 1 := by unfold xI ind; rw [if_pos hn2]
      rw [if_pos hn1, hx1, mul_one] at hc
      obtain ⟨hRc, hRe⟩ := hR hn1
      have hsR := (P.nxt_spec hn1).2
      obtain ⟨b1, b2⟩ := P.Wt_U1_bounds hRc (P.xI i) hRe
      rw [hsR] at b1 b2
      have hlR : P.C.l 10 (P.nxt (P.gate i)) =
          P.C.h 10 (P.nxt (P.gate i)) - P.C.h 10 (P.C.sp (P.nxt (P.gate i))) := rfl
      have hspanR := P.Cl_span hRc
      have hf := frac_bounds (P.cR i : ℝ) (P.cT i : ℝ) (P.C.l 10 (P.nxt (P.gate i)))
        (by rw [hlR]; omega) (by rw [hc]; exact_mod_cast hn3)
        (by rw [hc, hlR, hsR]; unfold cT; exact_mod_cast b1)
        (by rw [hc, hlR, hsR]; unfold cT; exact_mod_cast b2)
      rw [hRf]; exact hf
    · left
      have hc0 : P.cR i = 0 := by
        rw [hc]
        split_ifs with hn1
        · by_cases hn2 : P.nxt (P.gate i) ∈ P.Iset i
          · have : P.C.Wt (P.C.Fset 10) (P.xI i) (P.nxt (P.gate i)) P.C.N = 0 := by
              by_contra h0; exact hn ⟨hn1, hn2, Nat.pos_of_ne_zero h0⟩
            rw [this, zero_mul]
          · rw [(P.xI_eq_zero_iff).mpr hn2, mul_zero]
        · rfl
      have := hRf; rw [hc0] at this; simp at this; linarith
  · left
    unfold Rf; rw [h2]; push_cast; field_simp

theorem nine_prime :
    1 ≤ P.Lf i * P.Rf i ∧
      (P.Lf i * P.Rf i = 1 ∨
        ∃ f, f ∈ P.Iset i ∧ (f = P.C.sp (P.gate i) ∨ (P.HasNext (P.gate i) ∧ f = P.nxt (P.gate i))) ∧
          (1 / 2 : ℝ) ^ (P.C.l 10 f + 2) ≤ P.Lf i * P.Rf i - 1 ∧
          P.Lf i * P.Rf i - 1 ≤ 3 * (1 / 2 : ℝ) ^ P.C.l 10 f) := by
  have hL := P.Lf_cases hG
  have hR := P.Rf_cases hG
  have hLge : 1 ≤ P.Lf i := by rcases hL with h | ⟨_, h1, _⟩ <;> [linarith; linarith [show (0:ℝ) ≤ (1/2)^(P.C.l 10 (P.C.sp (P.gate i)) + 2) by positivity]]
  have hRge : 1 ≤ P.Rf i := by rcases hR with h | ⟨_, _, h1, _⟩ <;> [linarith; linarith [show (0:ℝ) ≤ (1/2)^(P.C.l 10 (P.nxt (P.gate i)) + 2) by positivity]]
  refine ⟨by nlinarith, ?_⟩
  rcases hL with hL1 | ⟨hLx, hL1, hL2⟩ <;> rcases hR with hR1 | ⟨hRn, hRx, hR1, hR2⟩
  · left; rw [hL1, hR1]; ring
  · right
    refine ⟨_, hRx, Or.inr ⟨hRn, rfl⟩, ?_, ?_⟩
    · rw [hL1]; linarith
    · rw [hL1]; have : (0 : ℝ) ≤ (1 / 2) ^ P.C.l 10 (P.nxt (P.gate i)) := by positivity
      linarith
  · right
    refine ⟨_, hLx, Or.inl rfl, ?_, ?_⟩
    · rw [hR1]; linarith
    · rw [hR1]; have : (0 : ℝ) ≤ (1 / 2) ^ P.C.l 10 (P.C.sp (P.gate i)) := by positivity
      linarith
  · right
    
    have hp1 : (0 : ℝ) ≤ (1 / 2) ^ P.C.l 10 (P.C.sp (P.gate i)) := by positivity
    have hp2 : (0 : ℝ) ≤ (1 / 2) ^ P.C.l 10 (P.nxt (P.gate i)) := by positivity
    have hle1 : (1 / 2 : ℝ) ^ P.C.l 10 (P.C.sp (P.gate i)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle2 : (1 / 2 : ℝ) ^ P.C.l 10 (P.nxt (P.gate i)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rcases le_total (P.C.l 10 (P.C.sp (P.gate i))) (P.C.l 10 (P.nxt (P.gate i))) with hle | hle
    · have hmono : (1 / 2 : ℝ) ^ P.C.l 10 (P.nxt (P.gate i)) ≤
          (1 / 2) ^ P.C.l 10 (P.C.sp (P.gate i)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      refine ⟨_, hLx, Or.inl rfl, ?_, ?_⟩
      · nlinarith
      · nlinarith
    · have hmono : (1 / 2 : ℝ) ^ P.C.l 10 (P.C.sp (P.gate i)) ≤
          (1 / 2) ^ P.C.l 10 (P.nxt (P.gate i)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      refine ⟨_, hRx, Or.inr ⟨hRn, rfl⟩, ?_, ?_⟩
      · nlinarith
      · nlinarith

end NineP

end Scholz.Setting
