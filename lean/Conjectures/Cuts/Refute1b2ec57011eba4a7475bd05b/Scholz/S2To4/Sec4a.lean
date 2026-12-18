import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Sec33c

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

def OrdG (g : ℕ) : Prop := ∃ p, p < P.C.nF 10 ∧ P.gate p = g ∧ P.Ord p

noncomputable def topOf (g : ℕ) : ℕ := if P.epsv g = 2 then g else g + 1

noncomputable def wOf (g : ℕ) : ℕ := P.C.l 10 g + 2 - P.epsv g

section Seg

variable {g : ℕ} (hg : P.OrdG g)
include hg

lemma OrdG_good : ∃ p, p < P.C.nF 10 ∧ P.gate p = g ∧ P.Good p ∧ P.StructOK p := by
  obtain ⟨p, hp, rfl, ho⟩ := hg
  exact ⟨p, hp, rfl, (P.Ord_spec ho).1, ho.2⟩

lemma OrdG_Cl : P.Cl g := by
  obtain ⟨p, -, rfl, hG, -⟩ := P.OrdG_good hg
  exact hG.2.1

lemma OrdG_eps : P.epsv g = 1 ∨ P.epsv g = 2 := by
  obtain ⟨p, -, rfl, hG, -⟩ := P.OrdG_good hg
  have := hG.2.2.1
  have := P.epsv_le_two (P.gate p)
  omega

lemma OrdG_ent : P.C.bp (P.C.sp g + 1) = P.C.sp g ∧ P.C.sp (P.C.sp g + 1) = P.C.sp g := by
  obtain ⟨p, -, rfl, hG, hS⟩ := P.OrdG_good hg
  exact ⟨hG.2.2.2.1, hS.1⟩

lemma OrdG_next : P.HasNext g → P.epsv g = 2 := by
  obtain ⟨p, -, rfl, -, hS⟩ := P.OrdG_good hg
  exact hS.2

lemma OrdG_F : g ∈ P.C.Fset 10 := P.Cl_F (P.OrdG_Cl hg)

lemma top_par : P.C.bp (g + 1) = g ∧
    (P.epsv g = 1 → P.C.sp (g + 1) = g - 1) ∧ (P.epsv g = 2 → P.C.sp (g + 1) = g) := by
  have hc := P.OrdG_Cl hg
  obtain ⟨hb, hs⟩ := P.Cl_top_par hc
  have he := P.OrdG_eps hg
  have hg0 := (P.Cl_pos hc).1
  have hsle := P.C.sp_le_bp (g + 1) (by omega) (P.Cl_top hc).1
  unfold epsv at he
  refine ⟨?_, ?_, ?_⟩
  · rcases hb with hb | hb
    · rcases hs with hs | hs
      · rw [if_neg (by omega), if_neg (by omega)] at he; omega
      · omega
    · exact hb
  · intro h1
    unfold epsv at h1
    rcases hb with hb | hb <;> rcases hs with hs | hs
    · rw [if_neg (by omega), if_neg (by omega)] at h1; omega
    · omega
    · exact hs
    · rw [if_pos hb, if_pos hs] at h1; omega
  · intro h2
    unfold epsv at h2
    rcases hs with hs | hs
    · by_cases hb' : P.C.bp (g + 1) = g
      · rw [if_pos hb', if_neg (by omega)] at h2; omega
      · rw [if_neg hb', if_neg (by omega)] at h2; omega
    · exact hs

lemma sp_lt_g : P.C.sp g < g := by
  have hc := P.OrdG_Cl hg
  exact P.C.sp_lt (P.Cl_pos hc).1 (P.Cl_pos hc).2

lemma top_ge : g ≤ P.topOf g ∧ P.topOf g ≤ g + 1 := by
  unfold topOf; split_ifs <;> omega

lemma top_le_N : P.topOf g ≤ P.C.N := by
  have := (P.Cl_top (P.OrdG_Cl hg)).1
  have := P.top_ge hg
  omega

lemma w_eq_h : P.wOf g = P.C.h 10 (P.topOf g) - P.C.h 10 (P.C.sp g) := by
  have hc := P.OrdG_Cl hg
  have hspan := P.Cl_span hc
  have ht := (P.Cl_top hc).2.1
  have he := P.OrdG_eps hg
  unfold wOf topOf Chain.l
  rcases he with h | h
  · rw [if_neg (by omega), h, ht]; omega
  · rw [if_pos h, h]; omega

theorem seg_W (x : ℕ → ℕ) :
    P.C.W (P.C.Fset 10) x (P.topOf g) = (2 ^ P.wOf g + x g) * P.C.W (P.C.Fset 10) x (P.C.sp g) := by
  have hc := P.OrdG_Cl hg
  have hspan := P.Cl_span hc
  have hje := P.Cl_j_eq hc
  obtain ⟨hg0, hgN⟩ := P.Cl_pos hc
  obtain ⟨hb1, hs1⟩ := P.OrdG_ent hg
  have hG1 := P.Cl_G_mid hc (m := 1) le_rfl (by omega)
  have hnF1 : P.C.sp g + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hG1
  have hW1 : P.C.W (P.C.Fset 10) x (P.C.sp g + 1) = 2 * P.C.W (P.C.Fset 10) x (P.C.sp g) := by
    rw [P.C.W_unfold _ _ (u := P.C.sp g + 1) (by omega) (by omega), if_neg hnF1, hb1, hs1]; ring
  have hA := P.W_A hc x
  rw [hW1] at hA
  have hAl : P.C.W (P.C.Fset 10) x (g - 1) = 2 ^ P.C.l 10 g * P.C.W (P.C.Fset 10) x (P.C.sp g) := by
    rw [hA]; unfold Chain.l
    rw [← mul_assoc, ← pow_succ]; congr 2; omega
  have hWg : P.C.W (P.C.Fset 10) x g =
      P.C.W (P.C.Fset 10) x (g - 1) + x g * P.C.W (P.C.Fset 10) x (P.C.sp g) := by
    rw [P.C.W_unfold _ _ (u := g) hg0 hgN, if_pos (P.OrdG_F hg), P.Cl_bp hc]
  obtain ⟨hbT, hT1, hT2⟩ := P.top_par hg
  rcases P.OrdG_eps hg with he | he
  · have hT3 := (P.Cl_top hc).2.2
    have hnFT : g + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hT3
    unfold topOf wOf; rw [if_neg (by omega), he]
    rw [P.C.W_unfold _ _ (u := g + 1) (by omega) (P.Cl_top hc).1, if_neg hnFT, hbT, hT1 he, hWg, hAl,
      show P.C.l 10 g + 2 - 1 = P.C.l 10 g + 1 by omega, pow_succ]
    ring
  · unfold topOf wOf; rw [if_pos he, he, hWg, hAl, show P.C.l 10 g + 2 - 2 = P.C.l 10 g by omega]
    ring

theorem seg_isolated {u : ℕ} (hu0 : 0 < u) (huN : u ≤ P.C.N)
    (hout : u ≤ P.C.sp g ∨ P.topOf g < u) :
    ¬ (P.C.sp g < P.C.bp u ∧ P.C.bp u < P.topOf g) ∧
      ¬ (P.C.sp g < P.C.sp u ∧ P.C.sp u < P.topOf g) := by
  have hc := P.OrdG_Cl hg
  have hb := P.C.bp_lt u hu0 huN
  have hs := P.C.sp_lt hu0 huN
  have ht := P.top_ge hg
  obtain ⟨hbT, hT1, hT2⟩ := P.top_par hg
  have he := P.OrdG_eps hg
  constructor
  · rintro ⟨h1, h2⟩
    rcases hout with h | h
    · omega
    · rcases P.Cl_reader_bp hc hu0 huN h1 (by omega) with h' | ⟨h', h''⟩
      · omega
      · subst h''
        rcases he with he | he
        · unfold topOf at h; rw [if_neg (by omega)] at h; omega
        · rw [hbT] at h'; have := (P.Cl_pos hc).1; omega
  · rintro ⟨h1, h2⟩
    rcases hout with h | h
    · omega
    · rcases P.Cl_reader_sp hc hu0 huN h1 (by omega) with ⟨h', -⟩ | ⟨h', h''⟩ | ⟨h', hR⟩
      · omega
      · subst h''
        rcases he with he | he
        · unfold topOf at h; rw [if_neg (by omega)] at h; omega
        · rw [hT2 he] at h'; have := (P.Cl_pos hc).1; omega
      · have hn : P.HasNext g := ⟨u, hR, h'⟩
        have := P.OrdG_next hg hn
        unfold topOf at h2 h; rw [if_pos this] at h2; omega

end Seg

theorem seg_disjoint {g g' : ℕ} (hg : P.OrdG g) (hg' : P.OrdG g') (hlt : g < g') :
    P.topOf g ≤ P.C.sp g' := by
  have hc' := P.OrdG_Cl hg'
  have hrem' := (P.mem_Rem).mp hc'.1
  have hgF := P.OrdG_F hg
  
  have hge : g ≤ P.C.sp g' := by
    by_contra h; push_neg at h
    exact hrem'.2.1 ⟨g, hgF, h, hlt⟩
  unfold topOf
  split_ifs with he
  · exact hge
  · rcases lt_or_eq_of_le hge with h | h
    · omega
    · exfalso
      have hn : P.HasNext g := ⟨g', hc'.1, h.symm⟩
      exact he (P.OrdG_next hg hn)

end Scholz.Setting
