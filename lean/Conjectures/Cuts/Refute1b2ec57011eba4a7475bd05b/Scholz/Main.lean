import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S1.Upper
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S1.ToChain
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Sec4Path
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.ToInput912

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

theorem two_pow_c_le_n : 2 ^ c ≤ n := Nat.le_add_right _ _

theorem n_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos c) two_pow_c_le_n

theorem counterexample_of_lowerBound (hLB : LowerBound) :
    n - 1 + additionChainLength n < additionChainLength (2 ^ n - 1) := by
  have hY : 0 < 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) n_pos
    omega
  obtain ⟨ch, hch, hlast, hlen⟩ := exists_chain_length_eq (2 ^ n - 1) hY
  have h1 := hLB ch hch hlast
  have h2 := additionChainLength_n_le
  omega

theorem not_scholz_of_lowerBound (hLB : LowerBound) :
    ¬ ∀ (N : ℕ), 0 < N → additionChainLength (2 ^ N - 1) ≤ N - 1 + additionChainLength N := by
  intro h
  have := h n n_pos
  have := counterexample_of_lowerBound hLB
  omega

theorem lowerBound : LowerBound := by
  intro ch hch hlast
  by_contra hle
  push Not at hle
  obtain ⟨C, hCN, hCa, _⟩ := exists_chain_of_list ch hch hlast
  let P : Setting :=
    { C := C
      n := n
      c := c
      K := K
      hY := hCa
      hN := by omega
      hn := two_pow_c_lt_n
      hK := two_pow_20_le_K }
  obtain ⟨LS⟩ := P.exists_LongStr rfl rfl rfl
  obtain ⟨S5⟩ := LS.exists_Sec5Out rfl rfl rfl
  let PD := LS.mkPathData rfl rfl S5
  have hA1R : |LS.toTruncData.val (LS.toTruncData.A 1)| + 1 ≤ (PD.Rr : ℤ) := by
    have hv : LS.toTruncData.val (LS.toTruncData.A 1) = (LS.Ai 1 : ℤ) :=
      LS.symVal_ASym le_rfl (by have := LS.hr_pos; omega)
    rw [hv, abs_of_nonneg (Int.natCast_nonneg _)]
    have h1 : LS.Ai 1 < LS.Rs 1 := by
      rw [LS.Rs_succ 0, LS.Rs_zero]; exact LS.hAi1_lt
    have h2 : LS.Rs 1 < LS.Rs 3 := LS.Rs_lt (by norm_num)
    have h3 : LS.Ai 1 + 1 ≤ LS.Rs 3 := by omega
    exact_mod_cast h3
  have hA1 : 0 < LS.toTruncData.val (LS.toTruncData.A 1) :=
    LS.toTruncData.A_pos 1 le_rfl (by have := LS.hr_pos; omega)
  exact S58.TruncData.false_of_PathData PD S5.H S5.Bd hA1R hA1 S5.hi02
    S5.V S5.hrc S5.hcol_card S5.hColHyp

theorem counterexample : n - 1 + additionChainLength n < additionChainLength (2 ^ n - 1) :=
  counterexample_of_lowerBound lowerBound

theorem not_scholz :
    ¬ ∀ (N : ℕ), 0 < N → additionChainLength (2 ^ N - 1) ≤ N - 1 + additionChainLength N :=
  not_scholz_of_lowerBound lowerBound

end Scholz
