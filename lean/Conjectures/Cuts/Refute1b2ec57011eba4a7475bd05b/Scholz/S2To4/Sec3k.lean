import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Sec3j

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

section Right

variable {R : ℕ} (hR : P.Cl R) (x : ℕ → ℕ)
include hR

lemma edge_zero_of_not_reader {v u : ℕ}
    (hb : P.C.bp u ≠ v) (hs : P.C.sp u = v → wsp (P.C.Fset 10) x u = 0) :
    P.C.edge (P.C.Fset 10) x u v = 0 := by
  classical
  unfold edge; rw [if_neg hb]
  by_cases h : P.C.sp u = v
  · rw [if_pos h, hs h]
  · rw [if_neg h]; ring

lemma Wt_inner {m : ℕ} (hm1 : 1 ≤ m) (hm : m < P.C.h 10 R - P.C.h 10 (P.C.sp R)) :
    P.C.Wt (P.C.Fset 10) x (P.C.sp R + m) P.C.N =
      2 * P.C.Wt (P.C.Fset 10) x (P.C.sp R + m + 1) P.C.N := by
  classical
  have hje := P.Cl_j_eq hR
  have hspan := P.Cl_span hR
  have hRN := P.Cl_lt_N hR
  have hle := P.C.Wt_lastedge (P.C.Fset 10) x (P.C.sp R + m) P.C.N (by omega) le_rfl
  rw [hle, Finset.sum_eq_single (P.C.sp R + m + 1)]
  · obtain ⟨e1, e2⟩ := P.Cl_double hR (m := m + 1) (by omega) (by omega)
    have hG := P.Cl_G_mid hR (m := m + 1) (by omega) (by omega)
    have hnF : P.C.sp R + m + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hG
    unfold edge wsp
    rw [if_neg hnF, show P.C.sp R + m + 1 = P.C.sp R + (m + 1) by ring, e1, e2]
    simp only [show P.C.sp R + (m + 1) - 1 = P.C.sp R + m by omega, if_true]
    ring
  · intro u hu hne
    rw [Finset.mem_Ioc] at hu
    rw [P.edge_zero_of_not_reader hR x (u := u) (v := P.C.sp R + m), mul_zero]
    · intro hb
      rcases P.Cl_reader_bp hR (u := u) (by omega) hu.2 (by omega) (by omega) with h | ⟨h1, _⟩
      · exact hne (by omega)
      · omega
    · intro hs
      rcases P.Cl_reader_sp hR (u := u) (by omega) hu.2 (by omega) (by omega) with
        ⟨h, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd (by omega) hne
      · omega
      · omega
  · intro h; exfalso; apply h; rw [Finset.mem_Ioc]; omega

lemma Wt_A_eq : P.C.Wt (P.C.Fset 10) x (R - 1) P.C.N =
    P.C.Wt (P.C.Fset 10) x R P.C.N + (2 - P.epsv R) * P.C.Wt (P.C.Fset 10) x (R + 1) P.C.N := by
  classical
  have hje := P.Cl_j_eq hR
  have hspan := P.Cl_span hR
  have hRN := P.Cl_lt_N hR
  obtain ⟨hT1, hT2, hT3⟩ := P.Cl_top hR
  obtain ⟨hR0, -⟩ := P.Cl_pos hR
  have hle := P.C.Wt_lastedge (P.C.Fset 10) x (R - 1) P.C.N (by omega) le_rfl
  rw [hle]
  have hRmem : R ∈ Finset.Ioc (R - 1) P.C.N := by rw [Finset.mem_Ioc]; omega
  have hTmem : R + 1 ∈ (Finset.Ioc (R - 1) P.C.N).erase R := by
    rw [Finset.mem_erase, Finset.mem_Ioc]; omega
  rw [← Finset.add_sum_erase _ _ hRmem, ← Finset.add_sum_erase _ _ hTmem]
  have hrest : ∑ u ∈ ((Finset.Ioc (R - 1) P.C.N).erase R).erase (R + 1),
      P.C.Wt (P.C.Fset 10) x u P.C.N * P.C.edge (P.C.Fset 10) x u (R - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_Ioc] at hu
    rw [P.edge_zero_of_not_reader hR x (u := u) (v := R - 1), mul_zero]
    · intro hb
      rcases P.Cl_reader_bp hR (u := u) (by omega) hu.2.2.2 (by omega) (by omega) with h | ⟨_, h⟩
      · exact hu.2.1 (by omega)
      · exact hu.1 h
    · intro hs
      rcases P.Cl_reader_sp hR (u := u) (by omega) hu.2.2.2 (by omega) (by omega) with
        ⟨h, _⟩ | ⟨_, h⟩ | ⟨h1, _⟩
      · exact absurd (by omega) hu.2.1
      · exact absurd h hu.1
      · omega
  rw [hrest, add_zero]
  have hRF := P.Cl_F hR
  have hTF : R + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hT3
  have eR : P.C.edge (P.C.Fset 10) x R (R - 1) = 1 := by
    unfold edge
    rw [P.Cl_bp hR, if_pos rfl, if_neg (by omega)]; ring
  have eT : P.C.edge (P.C.Fset 10) x (R + 1) (R - 1) = 2 - P.epsv R := by
    obtain ⟨hb, hs⟩ := P.Cl_top_par hR
    unfold edge wsp epsv
    rw [if_neg hTF]
    rcases hb with hb | hb <;> rcases hs with hs | hs <;> rw [hb, hs] <;>
      simp only [if_true, if_false, show R - 1 ≠ R by omega, show R ≠ R - 1 by omega] <;> ring
  rw [eR, eT]; ring

lemma Wt_R_ge : P.epsv R * P.C.Wt (P.C.Fset 10) x (R + 1) P.C.N ≤
    P.C.Wt (P.C.Fset 10) x R P.C.N := by
  classical
  have hRN := P.Cl_lt_N hR
  obtain ⟨hT1, hT2, hT3⟩ := P.Cl_top hR
  have hle := P.C.Wt_lastedge (P.C.Fset 10) x R P.C.N hRN le_rfl
  rw [hle]
  have hTmem : R + 1 ∈ Finset.Ioc R P.C.N := by rw [Finset.mem_Ioc]; omega
  have hTF : R + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hT3
  have eT : P.C.edge (P.C.Fset 10) x (R + 1) R = P.epsv R := by
    unfold edge wsp epsv; rw [if_neg hTF]; ring
  calc P.epsv R * P.C.Wt (P.C.Fset 10) x (R + 1) P.C.N
      = P.C.Wt (P.C.Fset 10) x (R + 1) P.C.N * P.C.edge (P.C.Fset 10) x (R + 1) R := by
        rw [eT]; ring
    _ ≤ _ := Finset.single_le_sum (f := fun u => P.C.Wt (P.C.Fset 10) x u P.C.N *
          P.C.edge (P.C.Fset 10) x u R) (fun _ _ => Nat.zero_le _) hTmem

lemma Wt_U1_bounds (he : 1 ≤ P.epsv R) :
    2 ^ (P.C.h 10 R - P.C.h 10 (P.C.sp R) - 1) * P.C.Wt (P.C.Fset 10) x R P.C.N ≤
        P.C.Wt (P.C.Fset 10) x (P.C.sp R + 1) P.C.N ∧
      P.C.Wt (P.C.Fset 10) x (P.C.sp R + 1) P.C.N ≤
        2 ^ (P.C.h 10 R - P.C.h 10 (P.C.sp R)) * P.C.Wt (P.C.Fset 10) x R P.C.N := by
  have hje := P.Cl_j_eq hR
  have hspan := P.Cl_span hR
  set l := P.C.h 10 R - P.C.h 10 (P.C.sp R) with hl
  
  have key : ∀ k, k ≤ l - 1 → P.C.Wt (P.C.Fset 10) x (P.C.sp R + 1) P.C.N =
      2 ^ k * P.C.Wt (P.C.Fset 10) x (P.C.sp R + 1 + k) P.C.N := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih (by omega), show P.C.sp R + 1 + k = P.C.sp R + (1 + k) by ring,
        P.Wt_inner hR x (m := 1 + k) (by omega) (by omega),
        show P.C.sp R + (1 + k) + 1 = P.C.sp R + 1 + (k + 1) by ring, pow_succ]; ring
  have hA := key (l - 1) le_rfl
  rw [show P.C.sp R + 1 + (l - 1) = R - 1 by omega, P.Wt_A_eq hR x] at hA
  have hge := P.Wt_R_ge hR x
  have he2 : P.epsv R ≤ 2 := by unfold epsv; split_ifs <;> omega
  have hp : (2 : ℕ) ^ l = 2 ^ (l - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  rw [hA, hp]
  constructor
  · exact Nat.mul_le_mul_left _ (by omega)
  · rw [mul_assoc]; apply Nat.mul_le_mul_left
    have : (2 - P.epsv R) * P.C.Wt (P.C.Fset 10) x (R + 1) P.C.N ≤
        P.C.Wt (P.C.Fset 10) x R P.C.N := by
      have h1 : 2 - P.epsv R ≤ P.epsv R := by omega
      exact le_trans (Nat.mul_le_mul_right _ h1) hge
    omega

end Right

open Classical in
 
lemma cR_eq {i : ℕ} (hi : i < P.C.nF 10) (hg : P.Cl (P.gate i)) :
    P.cR i = if P.HasNext (P.gate i) then
      P.C.Wt (P.C.Fset 10) (P.xI i) (P.nxt (P.gate i)) P.C.N * P.xI i (P.nxt (P.gate i)) else 0 := by
  classical
  obtain ⟨hg0, hgN⟩ := P.Cl_pos hg
  have hsp := P.C.sp_lt hg0 hgN
  have hzero : ∀ u ∈ (Finset.Ioc (P.gate i) P.C.N).erase (P.gate i + 1),
      u ≠ P.nxt (P.gate i) ∨ ¬ P.HasNext (P.gate i) →
      P.C.Wt (P.C.Fset 10) (P.xI i) u P.C.N * P.C.edge (P.C.Fset 10) (P.xI i) u (P.gate i) = 0 := by
    intro u hu hor
    rw [Finset.mem_erase, Finset.mem_Ioc] at hu
    rw [P.edge_zero_of_not_reader hg (P.xI i) (u := u) (v := P.gate i), mul_zero]
    · intro hb
      rcases P.Cl_reader_bp hg (u := u) (by omega) hu.2.2 (by omega) (by omega) with h | ⟨h1, _⟩
      · exact hu.1 (by omega)
      · omega
    · intro hs
      rcases P.Cl_reader_sp hg (u := u) (by omega) hu.2.2 (by omega) (by omega) with
        ⟨h, _⟩ | ⟨h1, _⟩ | ⟨_, huR⟩
      · exact absurd (by omega) hu.1
      · omega
      · exfalso
        rcases hor with h | h
        · exact h (P.nxt_eq huR hs).symm
        · exact h ⟨u, huR, hs⟩
  unfold cR
  by_cases hn : P.HasNext (P.gate i)
  · rw [if_pos hn]
    obtain ⟨hR, hs⟩ := P.nxt_spec hn
    have hRF := ((P.mem_Rem).mp hR).1
    have hlt : P.gate i < P.nxt (P.gate i) := by
      have := P.C.sp_lt ((P.C.mem_Fset).mp hRF).1.1 ((P.C.mem_Fset).mp hRF).1.2
      rwa [hs] at this
    have hne : P.nxt (P.gate i) ≠ P.gate i + 1 := by
      intro h
      obtain ⟨-, -, hT3⟩ := P.Cl_top hg
      exact P.C.F_not_G hRF (h ▸ hT3)
    have hmem : P.nxt (P.gate i) ∈ (Finset.Ioc (P.gate i) P.C.N).erase (P.gate i + 1) := by
      rw [Finset.mem_erase, Finset.mem_Ioc]
      exact ⟨hne, hlt, ((P.C.mem_Fset).mp hRF).1.2⟩
    rw [Finset.sum_eq_single_of_mem _ hmem (fun u hu hne' => hzero u hu (Or.inl hne'))]
    congr 1
    unfold edge wsp
    have hb : P.C.bp (P.nxt (P.gate i)) ≠ P.gate i := by
      intro hb
      have := P.C.sp_le_bp _ ((P.C.mem_Fset).mp hRF).1.1 ((P.C.mem_Fset).mp hRF).1.2
      have := (P.mem_Rem).mp hR
      have hl := this.2.2
      unfold Chain.l at hl
      have := P.C.h_mono 10 (le_of_eq hs.symm)
      rw [hs] at *
      
      have hlay := P.C.F_bp_layer (by norm_num) hRF
      rw [hb] at hlay
      omega
    rw [if_neg hb, if_pos hRF, if_pos hs]; ring
  · rw [if_neg hn]
    exact Finset.sum_eq_zero (fun u hu => hzero u hu (Or.inr hn))

end Scholz.Setting
