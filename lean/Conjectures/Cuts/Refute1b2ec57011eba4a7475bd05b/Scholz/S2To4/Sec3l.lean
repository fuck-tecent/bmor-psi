import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Sec3k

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

noncomputable def Lf (i : ℕ) : ℝ :=
  2 * (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i)) : ℝ) /
    (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) + 1) : ℝ)

noncomputable def Rf (i : ℕ) : ℝ :=
  2 * ((P.epsv (P.gate i) : ℝ) * P.cT i + P.cR i) /
    ((P.epsv (P.gate i) : ℝ) * (2 * P.cT i + P.cR i))

noncomputable def wexp (i : ℕ) : ℕ := P.C.l 10 (P.gate i) + 2 - P.epsv (P.gate i)

lemma epsv_le_two (g : ℕ) : P.epsv g ≤ 2 := by unfold epsv; split_ifs <;> omega

section Nine

variable {i : ℕ} (hi : i < P.C.nF 10) (hg : P.Cl (P.gate i))
include hi hg

lemma Yi_pos : 1 ≤ P.Yi i := by
  have : P.Yi i = P.C.W (P.C.Fset 10) (P.xI i) P.C.N := by
    unfold Yi xI; exact P.C.Ycnt_eq_W 10 (P.Iset_sub i hi.le)
  rw [this]; exact P.W_pos _ P.C.N le_rfl

lemma cTR_pos : 1 ≤ 2 * P.cT i + P.cR i := by
  have h := P.Yi_pos hi hg
  rw [P.Yi_eq hi hg] at h
  by_contra hc; push_neg at hc
  have : 2 * P.cT i + P.cR i = 0 := by omega
  rw [this, zero_mul] at h; omega

theorem Q_nine (he : 1 ≤ P.epsv (P.gate i)) :
    (P.Yi (i + 1) : ℝ) = P.Yi i * (1 + (1 / 2 : ℝ) ^ P.wexp i * P.Lf i * P.Rf i) := by
  have hspan := P.Cl_span hg
  have hY := P.Yi_eq hi hg
  have hY' := P.Yi_succ_eq hi hg
  have hA := P.W_A hg (P.xI i)
  have hpos := P.cTR_pos hi hg
  have hW1 := P.W_pos (P.xI i) (P.C.sp (P.gate i) + 1)
    (by have := P.Cl_j_eq hg; have := (P.Cl_pos hg).2; omega)
  have he2 := P.epsv_le_two (P.gate i)
  obtain ⟨m, hm⟩ : ∃ m, P.C.h 10 (P.gate i) - P.C.h 10 (P.C.sp (P.gate i)) = m + 1 :=
    ⟨P.C.h 10 (P.gate i) - P.C.h 10 (P.C.sp (P.gate i)) - 1, by omega⟩
  rw [show P.C.h 10 (P.gate i) - P.C.h 10 (P.C.sp (P.gate i)) - 1 = m by omega] at hA
  have hYr : (P.Yi i : ℝ) = (2 * (P.cT i : ℝ) + P.cR i) *
      (2 ^ m * (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) + 1) : ℝ)) := by
    rw [hY, hA]; push_cast; ring
  have hW1r : (0 : ℝ) < (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) + 1) : ℝ) := by
    exact_mod_cast hW1
  have hcr : (0 : ℝ) < 2 * (P.cT i : ℝ) + P.cR i := by exact_mod_cast hpos
  have hlg : P.C.l 10 (P.gate i) = m + 1 := hm
  unfold Lf Rf wexp
  rcases (show P.epsv (P.gate i) = 1 ∨ P.epsv (P.gate i) = 2 by omega) with h1 | h2
  · have hY'r : (P.Yi (i + 1) : ℝ) = P.Yi i + (1 * (P.cT i : ℝ) + P.cR i) *
        (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i)) : ℝ) := by
      rw [hY', h1]; push_cast; ring
    rw [hlg, h1, show m + 1 + 2 - 1 = m + 2 by omega, Nat.cast_one, hY'r, hYr]
    rw [one_div_pow]
    field_simp
    ring
  · have hY'r : (P.Yi (i + 1) : ℝ) = P.Yi i + (2 * (P.cT i : ℝ) + P.cR i) *
        (P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i)) : ℝ) := by
      rw [hY', h2]; push_cast; ring
    rw [hlg, h2, show m + 1 + 2 - 2 = m + 1 by omega, hY'r, hYr]
    push_cast
    rw [one_div_pow]
    field_simp
    ring

lemma Lf_ge (hent : P.C.bp (P.C.sp (P.gate i) + 1) = P.C.sp (P.gate i)) : 1 ≤ P.Lf i := by
  obtain ⟨b1, b2⟩ := P.W_U1_bounds hg (P.xI i) hent
  have hW1 := P.W_pos (P.xI i) (P.C.sp (P.gate i) + 1)
    (by have := P.Cl_j_eq hg; have := (P.Cl_pos hg).2; omega)
  unfold Lf
  rw [le_div_iff₀ (by exact_mod_cast hW1), one_mul]
  exact_mod_cast b2

lemma Lf_eq_one_of_UU (hb : P.C.bp (P.C.sp (P.gate i) + 1) = P.C.sp (P.gate i))
    (hs : P.C.sp (P.C.sp (P.gate i) + 1) = P.C.sp (P.gate i)) : P.Lf i = 1 := by
  have hspan := P.Cl_span hg
  have hje := P.Cl_j_eq hg
  have hjN := (P.Cl_pos hg).2
  have hG := P.Cl_G_mid hg (m := 1) le_rfl (by omega)
  have hnF : P.C.sp (P.gate i) + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hG
  have hWU := P.W_pos (P.xI i) (P.C.sp (P.gate i)) (by omega)
  unfold Lf
  rw [P.C.W_unfold _ _ (u := P.C.sp (P.gate i) + 1) (by omega) (by omega), if_neg hnF, hb, hs]
  push_cast
  field_simp
  ring

end Nine

end Scholz.Setting
