import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Sec3q
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Sec3r
import Mathlib.Combinatorics.Colex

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

def bitsF (s : ℕ) : Finset ℕ := s.bitIndices.toFinset

lemma mem_bitsF {s k : ℕ} : k ∈ bitsF s ↔ s.testBit k = true := by
  unfold bitsF; rw [List.mem_toFinset, Nat.mem_bitIndices]

lemma lt_of_mem_bitsF {s k j : ℕ} (hs : s < 2 ^ j) (hk : k ∈ bitsF s) : k < j := by
  unfold bitsF at hk; rw [List.mem_toFinset] at hk
  have := Nat.two_pow_le_of_mem_bitIndices hk
  by_contra hc; rw [not_lt] at hc
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hc
  omega

noncomputable def wg (i k : ℕ) : ℕ := P.gate (i + k)

noncomputable def Jset (i s : ℕ) : Finset ℕ := (bitsF s).image (P.wg i)

noncomputable def paths (i s : ℕ) : ℕ :=
  P.C.Prod (P.C.Fset 10) (P.xI i) P.C.N (P.Jset i s)

lemma Iset_add (i j : ℕ) : P.Iset (i + j) = P.Iset i ∪ (Finset.range j).image (P.wg i) := by
  ext t
  simp only [Iset, wg, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    by_cases h : m < i
    · exact Or.inl ⟨m, h, rfl⟩
    · exact Or.inr ⟨m - i, by omega, by rw [show i + (m - i) = m by omega]⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨m, by omega, rfl⟩
    · exact ⟨i + k, by omega, rfl⟩

lemma wg_inj {i j k k' : ℕ} (hij : i + j ≤ P.C.nF 10) (hk : k < j) (hk' : k' < j)
    (h : P.wg i k = P.wg i k') : k = k' := by
  unfold wg at h
  have := P.gate_inj (by omega) (by omega) h
  omega

theorem Yi_add_eq_sum {i j : ℕ} (hij : i + j ≤ P.C.nF 10) :
    P.Yi (i + j) = ∑ s ∈ Finset.range (2 ^ j), P.paths i s := by
  classical
  set Jw := (Finset.range j).image (P.wg i) with hJw
  have hIF := P.Iset_sub i (by omega)
  have hJF : Jw ⊆ P.C.Fset 10 := by
    intro t ht; rw [Finset.mem_image] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    exact P.gate_mem (by rw [Finset.mem_range] at hk; omega)
  have hdis : Disjoint (P.Iset i) Jw := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    unfold Iset at ht1
    rw [Finset.mem_image] at ht1 ht2
    obtain ⟨m, hm, rfl⟩ := ht1
    obtain ⟨k, hk, hk2⟩ := ht2
    rw [Finset.mem_range] at hm hk
    unfold wg at hk2
    have := P.gate_inj (by omega) (by omega) hk2
    omega
  have hY : P.Yi (i + j) = P.C.W (P.C.Fset 10) (ind (P.Iset i ∪ Jw)) P.C.N := by
    unfold Yi; rw [P.Iset_add]; exact P.C.Ycnt_eq_W 10 (by rw [← P.Iset_add]; exact P.Iset_sub _ hij)
  rw [hY, P.C.expand (P.C.Fset 10) (P.Iset i) Jw hJF
    (fun t ht => ((P.C.mem_Fset).mp (hJF ht)).1) hdis P.C.N]
  symm
  apply Finset.sum_nbij' (fun s => P.Jset i s)
    (fun T => ∑ k ∈ (Finset.range j).filter (fun k => P.wg i k ∈ T), 2 ^ k)
  · intro s hs
    rw [Finset.mem_range] at hs
    rw [Finset.mem_powerset]
    intro t ht
    unfold Jset at ht; rw [Finset.mem_image] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (lt_of_mem_bitsF hs hk))
  · intro T _
    rw [Finset.mem_range]
    exact Nat.geomSum_lt (le_refl 2) (fun k hk => Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  · intro s hs
    rw [Finset.mem_range] at hs
    have hU : (Finset.range j).filter (fun k => P.wg i k ∈ P.Jset i s) = bitsF s := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Jset, Finset.mem_image]
      constructor
      · rintro ⟨hk, k', hk', he⟩
        have := P.wg_inj hij hk (lt_of_mem_bitsF hs hk') he.symm
        rw [this]; exact hk'
      · intro hk
        exact ⟨lt_of_mem_bitsF hs hk, k, hk, rfl⟩
    rw [hU]; unfold bitsF; exact Finset.sum_toFinset_bitIndices_two_pow s
  · intro T hT
    rw [Finset.mem_powerset] at hT
    unfold Jset bitsF
    rw [Finset.toFinset_bitIndices_sum_two_pow]
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact hk
    · intro ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hT ht)
      exact ⟨k, ⟨Finset.mem_range.mp hk, ht⟩, rfl⟩
  · intro s _; rfl

end Scholz.Setting
