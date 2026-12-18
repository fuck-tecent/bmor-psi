import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpSound.DynamicProgramming
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTreeMoments.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertTree

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdinaryCertAudit.lean#L22-L847
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators
open BuchstabSwitchingK2.SmoothExplicitFormula

/-! ## Section 1: Elementary Tail, Table-Checker, and Monotonicity Bridges -/

/-- Telescoping upper bound for unsieved large-prime inverse-square sums:
    `∑_{q ∈ largePrimesReal N X} 1 / q^2 ≤ 1 / (X - 1)` for every `X > 1`. -/
theorem largePrimes_inv_sq_sum_le {N : ℕ} {X : ℝ} (hX : 1 < X) :
    (∑ q ∈ largePrimesReal N X, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤ 1 / (X - 1) := by
  have hX0 : 0 ≤ X := by linarith
  set a : ℕ := Nat.floor X + 1
  have ha2 : 2 ≤ a := by
    have : 1 ≤ Nat.floor X := (Nat.le_floor_iff hX0).mpr (by norm_num; linarith)
    lia
  set b : ℕ := max N a
  have hab : a ≤ b := le_max_right N a
  have hsub : largePrimesReal N X ⊆ Finset.Ico a b := by
    intro q hq
    simp only [largePrimesReal, Finset.mem_filter, Finset.mem_range] at hq
    simp only [Finset.mem_Ico]
    have hfl : Nat.floor X < q := (Nat.floor_lt hX0).mpr hq.2.2.2
    exact ⟨by lia, lt_of_lt_of_le hq.1 (le_max_left N a)⟩
  have h1 : (∑ q ∈ largePrimesReal N X, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
      ∑ n ∈ Finset.Ico a b, (1 : ℝ) / ((n : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 : (∑ n ∈ Finset.Ico a b, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤
      ∑ n ∈ Finset.Ico a b, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn2 : 2 ≤ n := le_trans ha2 (Finset.mem_Ico.mp hn).1
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hdiff : (1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      field_simp [hnm1.ne', hn_pos.ne']; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (mul_pos hn_pos hnm1) (by nlinarith)
  have htele : ∀ m : ℕ, a ≤ m →
      (∑ n ∈ Finset.Ico a m, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ))) =
        1 / ((a : ℝ) - 1) - 1 / ((m : ℝ) - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      rw [Finset.sum_Ico_succ_top hak, ih]
      have hk1 : (k + 1 : ℕ) - 1 = k := Nat.add_sub_cancel k 1
      have hcast : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
      rw [hcast]; ring
  have h3 : (∑ n ∈ Finset.Ico a b, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ))) ≤ 1 / ((a : ℝ) - 1) := by
    rw [htele b hab]
    have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha2.trans hab)
    have hpos : (0 : ℝ) ≤ 1 / ((b : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith
  have h4 : 1 / ((a : ℝ) - 1) ≤ 1 / (X - 1) := by
    have ha_sub : (a : ℝ) - 1 = (Nat.floor X : ℝ) := by dsimp [a]; push_cast; ring
    rw [ha_sub]
    have hlt : X - 1 < (Nat.floor X : ℝ) := by linarith [Nat.lt_floor_add_one X]
    exact one_div_le_one_div_of_le (by linarith) hlt.le
  exact h1.trans (h2.trans (h3.trans h4))

/-- Soundness of `sumBinSquareMass`: bounds `∑ 1/q^2` over medium primes in bins `jStart..jEnd`. -/
theorem sumBinSquareMass_sound {grid : SharedPrimeGrid} {maxBin jStart jEnd N : ℕ}
    (heven : Even N) (hv : PrimeGridValid grid maxBin)
    (h1 : 1 ≤ jStart) (h12 : jStart ≤ jEnd) (h2 : jEnd ≤ maxBin)
    (hnn : 0 ≤ sumBinSquareMass grid.bins jStart jEnd) :
    (∑ q ∈ mediumPrimesReal N
        (Real.exp (((jStart - 1 : ℕ) : ℝ) / (grid.stepInv : ℝ)))
        (Real.exp ((jEnd : ℝ) / (grid.stepInv : ℝ))),
      (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
      (sumBinSquareMass grid.bins jStart jEnd : ℝ) / (SCALE : ℝ) := by
  have hgo : ∀ (fuel j : ℕ) (acc : ℤ),
      jStart ≤ j → jEnd + 1 - j ≤ fuel → 0 ≤ acc →
      0 ≤ sumBinSquareMass.go grid.bins jEnd fuel j acc →
      (∑ k ∈ Finset.Icc j jEnd,
        match grid.bins.get k with | some box => box.squareMassHi | none => 0) + acc =
        sumBinSquareMass.go grid.bins jEnd fuel j acc := by
    intro fuel
    induction fuel with
    | zero =>
      intro j acc _ hfuel _ _
      have hgt : jEnd < j := by lia
      have hemp : Finset.Icc j jEnd = ∅ := Finset.Icc_eq_empty (by lia)
      simp [sumBinSquareMass.go, hemp]
    | succ f ih =>
      intro j acc hj hfuel hacc hres
      unfold sumBinSquareMass.go at hres ⊢
      by_cases hgt : j > jEnd
      · simp only [hgt, ↓reduceIte] at hres ⊢
        have hemp : Finset.Icc j jEnd = ∅ := Finset.Icc_eq_empty (by lia)
        simp [hemp]
      · simp only [hgt, ↓reduceIte] at hres ⊢
        obtain ⟨box, hget, _⟩ := hv.2 j (h1.trans hj) (by lia)
        rw [hget] at hres ⊢
        by_cases hlt0 : box.squareMassHi < 0
        · have hb : bltInt box.squareMassHi 0 = true := by rw [bltInt_eq]; exact decide_eq_true hlt0
          simp only [hb, ↓reduceIte] at hres; lia
        · have hb : bltInt box.squareMassHi 0 = false := by rw [bltInt_eq]; exact decide_eq_false hlt0
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hres ⊢
          have hIcc : Finset.Icc j jEnd = insert j (Finset.Icc (j + 1) jEnd) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
          rw [hIcc, Finset.sum_insert (by simp), hget]
          have hrec := ih (j + 1) (acc + box.squareMassHi) (by lia) (by lia) (by lia) hres
          linarith
  have hsum_eq : (∑ k ∈ Finset.Icc jStart jEnd,
      match grid.bins.get k with | some box => box.squareMassHi | none => 0) =
      sumBinSquareMass grid.bins jStart jEnd := by
    have := hgo (jEnd + 1 - jStart + 1) jStart 0 le_rfl (by lia) le_rfl hnn
    simpa [sumBinSquareMass] using this
  rw [sum_mediumPrimes_eq_sum_bins hv.1 (by lia : jStart - 1 ≤ jEnd)]
  have hsub_eq : jStart - 1 + 1 = jStart := by lia
  rw [hsub_eq, show Finset.Ico jStart (jEnd + 1) = Finset.Icc jStart jEnd by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; lia]
  rw [← hsum_eq, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases Finset.mem_Icc.mp hj with ⟨hja, hjb⟩
  obtain ⟨box, hget, hbv⟩ := hv.2 j (h1.trans hja) (hjb.trans h2)
  rw [hget]
  have hsub_bin : primeBinSet N grid.stepInv j ⊆
      oddPrimesInBin (binLo grid.stepInv j) (binHi grid.stepInv j) := by
    intro q hq
    simp only [primeBinSet, Finset.mem_filter] at hq
    rw [mem_oddPrimesInBin_iff]
    have hq_ne2 : q ≠ 2 := fun h2q => hq.2.2.1 (h2q ▸ even_iff_two_dvd.mp heven)
    exact ⟨hq.2.2.2.1, hq.2.2.2.2, hq.2.1, by have := hq.2.1.two_le; lia⟩
  have h1_le : (∑ q ∈ primeBinSet N grid.stepInv j, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
      oddPrimeBinInvSqMass (binLo grid.stepInv j) (binHi grid.stepInv j) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_bin fun _ _ _ => by positivity
  exact h1_le.trans ((oddPrimeBinInvSqMass_le_squareMass _ _).trans hbv.squareMass_valid)

/-- Soundness of `checkDpTabForCfg`: extracts every certified `.plain` and `.folded` row check
    for `dpCfgId` at any `rowIdx` stored in `dpTab`. -/
theorem checkDpTabForCfg_sound {dpCfgId : ℕ} {gapUp18 : List ℤ} {cntUp18 : List SciHi18}
    {foldUpB0 foldUpD0 foldUpBP foldUpDP : List SciHi18} {hasPlain hasFold hasPrim : Bool}
    {dpTab : DpRowTab}
    (h : checkDpTabForCfg dpCfgId gapUp18 cntUp18 foldUpB0 foldUpD0 foldUpBP foldUpDP
      hasPlain hasFold hasPrim dpTab = true)
    {rowIdx : ℕ} {row : OrdDpRow} (hget : dpTab.get rowIdx = some row) :
    (fun r => match r with
    | .plain id k gapHi countSci =>
      id = dpCfgId →
        hasPlain = true ∧ 0 ≤ gapUp18.getD k (-1) ∧
        ceilDiv (gapUp18.getD k (-1)) OrdS18 ≤ gapHi ∧
        (cntUp18.getD k SciHi18.zero).leSciHi countSci = true
    | .folded id k md gapHi fCountSci fDegSci =>
      id = dpCfgId →
        hasFold = true ∧ 0 ≤ gapUp18.getD k (-1) ∧
        ceilDiv (gapUp18.getD k (-1)) OrdS18 ≤ gapHi ∧
        (md = 2 → hasPrim = true ∧
          (foldUpBP.getD k SciHi18.zero).leSciHi fCountSci = true ∧
          (foldUpDP.getD k SciHi18.zero).leSciHi fDegSci = true) ∧
        (md = 1 →
          (foldUpB0.getD k SciHi18.zero).leSciHi fCountSci = true ∧
          (foldUpD0.getD k SciHi18.zero).leSciHi fDegSci = true) ∧
        (md ≠ 2 → md ≠ 1 →
          (foldUpB0.getD k SciHi18.zero).leSciHi fCountSci = true)
    | .pruned _ _ _ => True) row := by
  induction dpTab generalizing rowIdx with
  | empty => simp [DpRowTab.get] at hget
  | node r ev od ihEv ihOd =>
    unfold checkDpTabForCfg at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hok, hEv⟩, hOd⟩
    cases rowIdx with
    | zero =>
      simp only [DpRowTab.get, Option.some.injEq] at hget
      subst hget
      cases r with
      | plain id k gapHi countSci =>
        intro hid; subst hid
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
        cases hasPlain with
        | false => simp at hok
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq,
            decide_eq_true_eq] at hok
          exact ⟨rfl, hok.1.1, hok.1.2, hok.2⟩
      | folded id k md gapHi fCountSci fDegSci =>
        intro hid; subst hid
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
        cases hasFold with
        | false => simp at hok
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases h2 : md = 2
          · subst h2
            simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq,
              decide_eq_true_eq] at hok
            exact ⟨rfl, hok.1.1.1.1, hok.1.1.1.2, fun _ => ⟨hok.1.1.2, hok.1.2, hok.2⟩,
              fun h => by lia, fun h _ => absurd rfl h⟩
          · by_cases h1 : md = 1
            · subst h1
              simp only [beq_false_of_ne h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hok
              exact ⟨rfl, hok.1.1.1, hok.1.1.2, fun h => by lia, fun _ => ⟨hok.1.2, hok.2⟩,
                fun _ h => absurd rfl h⟩
            · simp only [beq_false_of_ne h2, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte,
                Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hok
              exact ⟨rfl, hok.1.1, hok.1.2, fun h => absurd h h2, fun h => absurd h h1, fun _ _ => hok.2⟩
      | pruned _ _ _ => trivial
    | succ k' =>
      simp only [DpRowTab.get] at hget
      by_cases hev : (k' % 2 == 0) = true
      · simp only [hev, ↓reduceIte] at hget; exact ihEv hEv hget
      · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hget; exact ihOd hOd hget

private lemma tokenListLen_eq_foldl (toks : List ℕ) :
    ∀ acc : ℕ, toks.foldl (fun a tok => a + tok % 512) acc = acc + tokenListLen toks := by
  induction toks with
  | nil => intro acc; simp [tokenListLen]
  | cons tok rest ih =>
    intro acc
    simp only [List.foldl_cons, tokenListLen, ih (acc + tok % 512)]
    lia

private lemma checkRunLoopPruned_sound {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {treeMaxLog18 : ℕ → ℤ} {c : FiniteCellCert} {expectedNumPrimes pPower : ℕ} :
    ∀ (rem j₀ rowIdx₀ step j rowIdx : ℕ),
      checkRunLoopPruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower rem j₀ rowIdx₀ step = true →
      InRunLoop rem j₀ rowIdx₀ step j rowIdx →
      checkPrunedRowAt grids dpTab treeMaxLog18 c expectedNumPrimes pPower j rowIdx = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ ⟨t, ht, _⟩; lia
  | succ r ih =>
    intro j₀ rowIdx₀ step j rowIdx hchk ⟨t, ht, hj, hrow⟩
    unfold checkRunLoopPruned at hchk
    simp only [Bool.and_eq_true] at hchk
    cases t with
    | zero => simpa [hj, hrow] using hchk.1
    | succ t' =>
      refine ih (j₀ + 1) (rowIdx₀ + step) step j rowIdx hchk.2 ⟨t', by lia, by lia, ?_⟩
      rw [hrow]; ring

private lemma checkTokenListPruned_sound {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {treeMaxLog18 : ℕ → ℤ} {c : FiniteCellCert} {expectedNumPrimes pPower : ℕ} :
    ∀ (j₀ : ℕ) (toks : List ℕ) (j rowIdx : ℕ),
      checkTokenListPruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower j₀ toks = true →
      InTokenList j₀ toks j rowIdx →
      checkPrunedRowAt grids dpTab treeMaxLog18 c expectedNumPrimes pPower j rowIdx = true := by
  intro j₀ toks
  induction toks generalizing j₀ with
  | nil => intro _ _ _ h; exact False.elim h
  | cons tok rest ih =>
    intro j rowIdx hchk hin
    unfold checkTokenListPruned at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hin with h1 | h2
    · exact checkRunLoopPruned_sound _ _ _ _ j rowIdx hchk.1 h1
    · exact ih (j₀ + tok % 512) j rowIdx hchk.2 h2

private lemma checkWitRunTreePruned_sound {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {treeMaxLog18 : ℕ → ℤ} {c : FiniteCellCert} {expectedNumPrimes pPower : ℕ} :
    ∀ (j₀ : ℕ) (tr : WitRunTree) (jEnd : ℕ),
      checkWitRunTreePruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower j₀ tr = some jEnd →
      jEnd = j₀ + witRunTreeLen tr ∧
      ∀ j rowIdx, InWitRunTree j₀ tr j rowIdx →
        checkPrunedRowAt grids dpTab treeMaxLog18 c expectedNumPrimes pPower j rowIdx = true := by
  intro j₀ tr
  induction tr generalizing j₀ with
  | empty =>
    intro jEnd h
    simp only [checkWitRunTreePruned, Option.some.injEq] at h
    exact ⟨by simp [witRunTreeLen, h], fun _ _ hin => False.elim hin⟩
  | leaf toks =>
    intro jEnd h
    unfold checkWitRunTreePruned at h
    by_cases htok : checkTokenListPruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower j₀ toks = true
    · simp only [htok, ↓reduceIte, Option.some.injEq] at h
      refine ⟨by rw [← h, tokenListLen_eq_foldl]; simp [witRunTreeLen], fun j rowIdx hin => ?_⟩
      exact checkTokenListPruned_sound j₀ toks j rowIdx htok hin
    · simp only [htok, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | branch l r ihl ihr =>
    intro jEnd h
    unfold checkWitRunTreePruned at h
    cases hl : checkWitRunTreePruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower j₀ l with
    | none => simp [hl] at h
    | some jMid =>
      simp only [hl] at h
      obtain ⟨hmid, hlin⟩ := ihl j₀ jMid hl
      obtain ⟨hend, hrin⟩ := ihr jMid jEnd h
      refine ⟨by simp [witRunTreeLen, hend, hmid, Nat.add_assoc], fun j rowIdx hin => ?_⟩
      rcases hin with h1 | h2
      · exact hlin j rowIdx h1
      · exact hrin j rowIdx (hmid ▸ h2)

/-- Soundness of `checkCellPrunedRows`: every `(pPower, j, rowIdx)` occurring in `c.firstWits` or
    `c.squareWits` satisfies `checkPrunedRowAt ... = true`. -/
theorem checkCellPrunedRows_sound {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {treeMaxLog18 : ℕ → ℤ} {c : FiniteCellCert} {expectedNumPrimes : ℕ}
    (h : checkCellPrunedRows grids dpTab treeMaxLog18 c expectedNumPrimes = true)
    {pPower j rowIdx : ℕ} (huse : CellUsesRow c pPower j rowIdx) :
    checkPrunedRowAt grids dpTab treeMaxLog18 c expectedNumPrimes pPower j rowIdx = true := by
  unfold checkCellPrunedRows at h
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
  rcases h with ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩
  rcases huse with ⟨rfl, hin⟩ | ⟨rfl, hin⟩
  · exact (checkWitRunTreePruned_sound _ _ _ h1).2 j rowIdx hin
  · exact (checkWitRunTreePruned_sound _ _ _ h2).2 j rowIdx hin

/-- Exact monotonicity of `x ↦ betaZeroBoundReal x x` on `[0, ∞)` via `Real.add_one_le_exp`! -/
theorem betaZeroBoundReal_mono {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    betaZeroBoundReal x x ≤ betaZeroBoundReal M M := by
  unfold betaZeroBoundReal
  refine max_le (le_max_left _ _) ?_
  by_cases hx1 : x ≤ 1
  · refine le_trans ?_ (le_max_left _ _)
    have hexp : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · push Not at hx1
    refine le_trans ?_ (le_max_right _ _)
    have hdiff_nn : 0 ≤ (M - x) / 2 := by linarith
    have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hexp_x : Real.exp (-x / 2) ≤ 2 / 3 := by
      have h1 : Real.exp (-x / 2) ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
        rw [Real.exp_neg]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hexp_half
        linarith
      exact h1.trans h2
    have hsub_exp : Real.exp (-x / 2) - Real.exp (-M / 2) ≤ Real.exp (-x / 2) * ((M - x) / 2) := by
      have hfac : Real.exp (-M / 2) = Real.exp (-x / 2) * Real.exp (-((M - x) / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hlow : 1 - (M - x) / 2 ≤ Real.exp (-((M - x) / 2)) := by
        linarith [Real.add_one_le_exp (-((M - x) / 2))]
      rw [hfac]
      have hmul := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (-x / 2)).le
      linarith
    have hprod : Real.exp (-x / 2) * ((M - x) / 2) ≤ (2 / 3 : ℝ) * ((M - x) / 2) :=
      mul_le_mul_of_nonneg_right hexp_x hdiff_nn
    linarith

/-- Every prime listed in `ordFoldBlock stepInv foldPrime` is prime and `≥ 3`, and its length is
    at most `7` (for `foldPrime = 19`) or `14` (for `foldPrime = 47`). -/
theorem ordFoldBlock_props (stepInv foldPrime : ℕ) :
    (∀ q ∈ (ordFoldBlock stepInv foldPrime).2, q.1.Prime ∧ 3 ≤ q.1) ∧
    ((ordFoldBlock stepInv foldPrime).2.map Prod.fst).Nodup ∧
    (foldPrime = 19 → (ordFoldBlock stepInv foldPrime).2.length ≤ 7) ∧
    (foldPrime = 47 → (ordFoldBlock stepInv foldPrime).2.length ≤ 14) := by
  have h19 : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19] : List ℕ), p.Prime ∧ 3 ≤ p := by decide +kernel
  have h47 : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), p.Prime ∧ 3 ≤ p := by
    decide +kernel
  unfold ordFoldBlock
  split_ifs with c1 c2 c3 c4
  · refine ⟨fun q hq => h19 q.1 (by simp at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto),
      by decide, fun _ => by decide, fun h => by simp at c1; lia⟩
  · refine ⟨fun q hq => h47 q.1 (by simp at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto),
      by decide, fun h => by simp at c2; lia, fun _ => by decide⟩
  · refine ⟨fun q hq => h19 q.1 (by simp at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto),
      by decide, fun _ => by decide, fun h => by simp at c3; lia⟩
  · refine ⟨fun q hq => h47 q.1 (by simp at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto),
      by decide, fun h => by simp at c4; lia, fun _ => by decide⟩
  · exact ⟨fun _ h => by simp at h, by simp, fun _ => by simp, fun _ => by simp⟩

/-! ## Section 2: Constructive `OrdinaryBudget.PrimeGridHyp` Builder (`build_primeGridHyp`) -/

private lemma ceilDiv_S18_scale_le {v gapHi : ℤ} (h : ceilDiv v OrdS18 ≤ gapHi) :
    (v : ℝ) / (S28 : ℝ) ≤ (gapHi : ℝ) / (SCALE : ℝ) := by
  have hcd : (v : ℝ) ≤ (ceilDiv v OrdS18 : ℝ) * (OrdS18 : ℝ) := by
    exact_mod_cast self_le_ceilDiv_mul v S18_pos
  have hle : (ceilDiv v OrdS18 : ℝ) ≤ (gapHi : ℝ) := by exact_mod_cast h
  have hmul : (S28 : ℝ) = (SCALE : ℝ) * (OrdS18 : ℝ) := by exact_mod_cast S28_eq_SCALE_mul_S18
  rw [hmul, div_le_div_iff₀ (mul_pos SCALE_real_pos S18_real_pos) SCALE_real_pos]
  have h1 : (v : ℝ) ≤ (gapHi : ℝ) * (OrdS18 : ℝ) := hcd.trans (mul_le_mul_of_nonneg_right hle S18_real_pos.le)
  exact (mul_le_mul_of_nonneg_right h1 SCALE_real_pos.le).trans_eq (by ring)

/-- Existence core for `build_primeGridHyp` (kept in `Prop` so projections of `build_primeGridHyp`
    reduce in 1 step without unfolding tactic proof terms). -/
private theorem build_primeGridHyp_exists
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {bins18 : ℕ → PrimeBin18} {treeEntries : List TreeCertEntry}
    {c : FiniteCellCert} {N maxBin cap : ℕ}
    {foldUpB0 foldUpD0 foldUpBP foldUpDP : List SciHi18}
    {hasFold hasPrim : Bool} {fCntLo18 fDegLo18 : SciHi18}
    (heven : Even N)
    (hstep_eq : grid.stepInv = c.stepInv)
    (hgrid : PrimeGridValid grid maxBin)
    (hmaxBin : max c.yBin (c.ordCap / 2) ≤ maxBin)
    (hmaxBin14 : c.ordCap / 2 < 13 * c.stepInv → 14 * c.stepInv ≤ maxBin)
    (h2z : 2 * c.zBin ≤ cap)
    (hloCap : c.lowerCap ≤ cap)
    (hbins18 : ∀ j, 1 ≤ j → j ≤ c.zBin → PrimeBin18Valid c.stepInv j (bins18 j))
    (htreeTab : checkTreeMetaTab treeEntries grids.treeMetaTab = true)
    (htreeBound : ∀ idx tm, grids.treeMetaTab.get idx = some tm → idx < treeEntries.length)
    (hdp : checkDpTabForCfg c.dpCfgId (runGapDp18 bins18 c.zBin cap).1 (runCountDp18 bins18 c.zBin cap).1
      foldUpB0 foldUpD0 foldUpBP foldUpDP true hasFold hasPrim dpTab = true)
    (hscal : checkCellOrdScalars grid bins18 c
      ((runGapDp18 bins18 c.zBin cap).2.getD c.lowerCap (-1))
      ((runCountDp18 bins18 c.zBin cap).2.getD c.lowerCap SciHi18.zero)
      fCntLo18 fDegLo18 = true)
    (hpruned : checkCellPrunedRows grids dpTab
      (fun idx => (computeTreeMoments18 (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2)
      c (allPrimesOfBins c.stepInv c.zBin).length = true) :
    ∃ h : PrimeGridHyp grids grid dpTab c N,
      h.allPrimes = allPrimesOfBins c.stepInv c.zBin ∧
      h.volReal = (computeVolLo18 bins18 c.zBin : ℝ) / (OrdS18 : ℝ) ∧
      h.foldBlockLen = (if c.ordFoldPrime = 0 then 0 else if c.ordFoldPrime = 19 then 7 else if c.ordFoldPrime = 47 then 14 else 0) ∧
      h.foldCoprimeMod = (if c.ordFoldPrime = 0 then 1 else ∏ p ∈ (((ordFoldBlock c.stepInv c.ordFoldPrime).2).map Prod.fst).toFinset.filter (fun p => ¬ p ∣ N), p) ∧
      h.treeOf = (fun idx => (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree) ∧
      h.treePrime = (fun i => oddPrimes52.getD i 3) := by
  -- Unpack `checkCellOrdScalars`
  have hsi : 0 < c.stepInv := hstep_eq ▸ hgrid.1
  unfold checkCellOrdScalars at hscal
  set v18 : ℤ := computeVolLo18 bins18 c.zBin
  have hguard : ¬ (bleInt v18 0 || c.aDen == 0 || c.bDen == 0 || c.stepInv == 0) = true := by
    intro hg; simp only [hg, ↓reduceIte, Bool.false_eq_true] at hscal
  simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hscal
  simp only [Bool.or_eq_true, bleInt_eq, beq_iff_eq, decide_eq_true_eq, not_or] at hguard
  have hv18_pos : 0 < v18 := by lia
  have haDen_pos : 0 < c.aDen := Nat.pos_of_ne_zero hguard.1.1.2
  have hbDen_pos : 0 < c.bDen := Nat.pos_of_ne_zero hguard.1.2
  have hvNat_eq : (v18.toNat : ℝ) = (v18 : ℝ) := by
    have : (v18.toNat : ℤ) = v18 := Int.toNat_of_nonneg hv18_pos.le
    exact_mod_cast this
  have hs18Nat_eq : (OrdS18.toNat : ℝ) = (OrdS18 : ℝ) := by
    have : (OrdS18.toNat : ℤ) = OrdS18 := Int.toNat_of_nonneg S18_pos.le
    exact_mod_cast this
  have hv18R_pos : (0 : ℝ) < (v18 : ℝ) := by exact_mod_cast hv18_pos
  have haDenR_pos : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr haDen_pos
  have hbDenR_pos : (0 : ℝ) < (c.bDen : ℝ) := Nat.cast_pos.mpr hbDen_pos
  have hsiR_pos : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr hsi
  simp only [Bool.and_eq_true] at hscal
  rcases hscal with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hunitOk⟩, hfoldDelOk⟩, htreeChainOk⟩, htreeDelOk⟩, _⟩, htailOk⟩, hendOk⟩, hlGapOk⟩, hlCntOk⟩
  -- DP soundness
  have hgapDP := runGapDp18_sound hsi h2z hbins18
  have hcntDP := runCountDp18_sound (stepInv := c.stepInv) (cap := cap) hbins18
  -- Fold block definitions
  let blkLen : ℕ :=
    if c.ordFoldPrime = 0 then 0
    else if c.ordFoldPrime = 19 then 7
    else if c.ordFoldPrime = 47 then 14
    else 0
  let foldBlock := (ordFoldBlock c.stepInv c.ordFoldPrime).2
  let foldK : ℕ :=
    if c.ordFoldPrime = 0 then 1
    else ∏ p ∈ (foldBlock.map Prod.fst).toFinset.filter (fun p => ¬ p ∣ N), p
  have hfoldBlock_props := ordFoldBlock_props c.stepInv c.ordFoldPrime
  have hfoldK_ne : foldK ≠ 0 := by
    dsimp only [foldK]
    split_ifs
    · exact Nat.one_ne_zero
    · rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hp' := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
      rcases List.mem_map.mp hp' with ⟨q, hq, rfl⟩
      exact (hfoldBlock_props.1 q hq).1.ne_zero
  have hfoldK_card : c.ordFoldPrime ≠ 0 → foldK.primeFactors.card ≤ blkLen := by
    intro hne
    have hne_b : (c.ordFoldPrime == 0) = false := beq_false_of_ne hne
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hfoldDelOk
    have h19_or_47 : c.ordFoldPrime = 19 ∨ c.ordFoldPrime = 47 := by
      by_cases h19 : c.ordFoldPrime = 19
      · exact Or.inl h19
      · by_cases h47 : c.ordFoldPrime = 47
        · exact Or.inr h47
        · exfalso
          have : (if (c.ordFoldPrime == 0) = true then 0
            else if (c.ordFoldPrime == 19) = true then 7
            else if (c.ordFoldPrime == 47) = true then 14 else 0) = 0 := by
            simp [beq_false_of_ne hne, beq_false_of_ne h19, beq_false_of_ne h47]
          have hpos := hfoldDelOk.1
          lia
    have hsub : foldK.primeFactors ⊆ (foldBlock.map Prod.fst).toFinset := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hdvd : p ∣ ∏ q ∈ (foldBlock.map Prod.fst).toFinset.filter (fun q => ¬ q ∣ N), q := by
        simpa [foldK, hne] using hp.2.1
      rcases Prime.exists_mem_finset_dvd hp.1.prime hdvd with ⟨q, hq, hpq⟩
      have hq_mem := List.mem_toFinset.mp (Finset.mem_filter.mp hq).1
      rcases List.mem_map.mp hq_mem with ⟨r, hr, rfl⟩
      have heq : p = r.1 := (Nat.prime_dvd_prime_iff_eq hp.1 (hfoldBlock_props.1 r hr).1).mp hpq
      exact List.mem_toFinset.mpr (heq ▸ hq_mem)
    have hcard_le : foldK.primeFactors.card ≤ foldBlock.length :=
      (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
    rcases h19_or_47 with h19 | h47
    · have hblk7 : blkLen = 7 := by dsimp [blkLen]; simp [h19]
      rw [hblk7]; exact hcard_le.trans (hfoldBlock_props.2.2.1 h19)
    · have hblk14 : blkLen = 14 := by dsimp [blkLen]; simp [h47]
      rw [hblk14]; exact hcard_le.trans (hfoldBlock_props.2.2.2 h47)
  -- Mode constants equality helper
  have hmode_norm : ∀ m : WeightMode,
      ((match m with | .quad => (6, 1, 4) | .linear => (2, 1, 1) : ℕ × ℕ × ℕ).1 : ℝ) = modeNormConst m := by
    intro m; cases m <;> norm_num [modeNormConst]
  have hmode_max : ∀ m : WeightMode,
      ((match m with | .quad => (6, 1, 4) | .linear => (2, 1, 1) : ℕ × ℕ × ℕ).2.1 : ℝ) /
      ((match m with | .quad => (6, 1, 4) | .linear => (2, 1, 1) : ℕ × ℕ × ℕ).2.2 : ℝ) = modeWeightMax m := by
    intro m; cases m <;> norm_num [modeWeightMax]
  -- Assemble `PrimeGridHyp`
  refine ⟨
    { allPrimes := allPrimesOfBins c.stepInv c.zBin
      hSorted := allPrimesOfBins_sorted c.stepInv c.zBin
      hPrimes3 := fun _ hq => allPrimesOfBins_primes3 hq
      hPrimesLe := fun _ hq => allPrimesOfBins_le_exp hq
      hPrimeCost := fun _ hq => allPrimesOfBins_cost_le hq
      hNodup := allPrimesOfBins_nodup c.stepInv c.zBin
      hMaxCost := allPrimesOfBins_maxCost c.stepInv c.zBin
      hCover := allPrimesOfBins_cover hsi heven
      volReal := (v18 : ℝ) / (OrdS18 : ℝ)
      hVolPos := div_pos hv18R_pos S18_real_pos
      hVolLo := computeVolLo18_le_sieveVolume hsi heven hbins18
      hUnit := ?_
      foldBlockLen := blkLen
      foldCoprimeMod := foldK
      hFoldCoprimeNe := hfoldK_ne
      hFoldCoprimeCard := hfoldK_card
      hFoldDelUnit := ?_
      hTreeChainUnit := ?_
      hTreeDelUnit := ?_
      hTail := ?_
      hEndpoint := ?_
      hBinCount := ?_
      hBinMass1 := ?_
      hBinMass2 := ?_
      hLowerGap := ?_
      hLowerCount := ?_
      hPlainRow := ?_
      hFoldedGap := ?_
      treeOf := fun idx => (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree
      treePrime := fun i => oddPrimes52.getD i 3
      hPrunedNumPrimes := ?_
      hTreeEntry := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- `hUnit`
    have hu := checkRatExpNegLeSci_sound hunitOk
    have hexp : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -((c.aNum : ℝ) / (c.aDen : ℝ)) / 2 := by
      push_cast; field_simp [haDenR_pos.ne']
    cases hm : c.mode <;>
      (rw [hm] at hu; dsimp only at hu; simp only [modeNormConst];
       convert hu using 1; rw [hexp]; push_cast; rw [hs18Nat_eq, hvNat_eq];
       field_simp [hv18R_pos.ne', S18_real_pos.ne'])
  · -- `hFoldDelUnit`
    intro hne
    have hne_b : (c.ordFoldPrime == 0) = false := beq_false_of_ne hne
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hfoldDelOk
    have hf := checkRatExpNegLeSci_sound hfoldDelOk.2
    have hblk_eq : (if (c.ordFoldPrime == 19) = true then 7
        else if (c.ordFoldPrime == 47) = true then 14 else 0) = blkLen := by
      dsimp [blkLen]; by_cases h19 : c.ordFoldPrime = 19 <;> by_cases h47 : c.ordFoldPrime = 47 <;>
        simp [hne, h19, h47]
    cases hm : c.mode <;>
      (rw [hm] at hf; dsimp only at hf; rw [hblk_eq] at hf; simp only [modeWeightMax, modeNormConst];
       convert hf using 1; push_cast; rw [hs18Nat_eq, hvNat_eq];
       field_simp [hbDenR_pos.ne', hv18R_pos.ne', S18_real_pos.ne'])
  · -- `hTreeChainUnit`
    have htc := checkRatExpNegLeSci_sound htreeChainOk
    have hexp : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -((c.aNum : ℝ) / (c.aDen : ℝ)) / 2 := by
      push_cast; field_simp [haDenR_pos.ne']
    cases hm : c.mode <;>
      (rw [hm] at htc; dsimp only at htc; simp only [modeWeightMax];
       convert htc using 1; rw [hexp]; push_cast; field_simp [hbDenR_pos.ne'])
  · -- `hTreeDelUnit`
    have htd := checkRatExpNegLeSci_sound htreeDelOk
    cases hm : c.mode <;>
      (rw [hm] at htd; dsimp only at htd; simp only [modeWeightMax, modeNormConst];
       convert htd using 1; push_cast; rw [hs18Nat_eq, hvNat_eq];
       field_simp [hbDenR_pos.ne', hv18R_pos.ne', S18_real_pos.ne'])
  · -- `hTail`
    set cut := c.ordCap / 2
    by_cases hcut : cut ≥ 13 * c.stepInv
    · simp only [hcut, ↓reduceIte] at htailOk
      have hsc := (checkRatInvExpSubOneLeScale_sound htailOk).2
      have hX_gt1 : 1 < Real.exp ((cut : ℝ) / (c.stepInv : ℝ)) := by
        rw [Real.one_lt_exp_iff]
        have hpos : (0 : ℝ) < (cut : ℝ) := by exact_mod_cast (show 0 < cut by lia)
        exact div_pos hpos hsiR_pos
      have hsum := largePrimes_inv_sq_sum_le (N := N) hX_gt1
      have hcoef_eq : ((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * ((v18 : ℝ) / (OrdS18 : ℝ))) =
          ((c.bNum * OrdS18.toNat : ℕ) : ℝ) / ((2 * c.bDen * v18.toNat : ℕ) : ℝ) := by
        push_cast; rw [hs18Nat_eq, hvNat_eq]; field_simp [hbDenR_pos.ne', hv18R_pos.ne', S18_real_pos.ne']
      rw [hcoef_eq]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hsc
    · simp only [hcut, ↓reduceIte] at htailOk
      set jHi := 14 * c.stepInv
      set sqHead := sumBinSquareMass grid.bins (cut + 1) jHi
      have hsq_nn : 0 ≤ sqHead := by
        by_contra hlt; push Not at hlt
        have hb : bltInt sqHead 0 = true := by rw [bltInt_eq]; exact decide_eq_true hlt
        simp only [hb, ↓reduceIte, Bool.false_eq_true] at htailOk
      have hb_f : bltInt sqHead 0 = false := by rw [bltInt_eq]; exact decide_eq_false (not_lt.mpr hsq_nn)
      simp only [hb_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq,
        decide_eq_true_eq] at htailOk
      rcases htailOk with ⟨hremOk, hble⟩
      have hrem := (checkRatInvExpSubOneLeScale_sound hremOk).2
      have hcut_lt : cut < jHi := by lia
      have h14_gt1 : 1 < Real.exp ((14 : ℕ) / (1 : ℕ) : ℝ) := by
        rw [Real.one_lt_exp_iff]; norm_num
      have h14_eq : Real.exp ((jHi : ℝ) / (c.stepInv : ℝ)) = Real.exp ((14 : ℕ) / (1 : ℕ) : ℝ) := by
        apply congrArg Real.exp
        rw [show (jHi : ℝ) = 14 * (c.stepInv : ℝ) by dsimp [jHi]; push_cast; rfl]
        simp only [Nat.cast_ofNat, Nat.cast_one, div_one]
        field_simp [hsiR_pos.ne']
      -- Split `largePrimesReal N (exp(cut/stepInv))` at `exp(14)`
      have hsplit : largePrimesReal N (Real.exp ((cut : ℝ) / (c.stepInv : ℝ))) =
          mediumPrimesReal N (Real.exp ((cut : ℝ) / (c.stepInv : ℝ))) (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))) ∪
          largePrimesReal N (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))) := by
        ext q
        simp only [largePrimesReal, mediumPrimesReal, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        have hmono : Real.exp ((cut : ℝ) / (c.stepInv : ℝ)) ≤ Real.exp ((jHi : ℝ) / (c.stepInv : ℝ)) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hcut_lt.le) hsiR_pos.le)
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hle : (q : ℝ) ≤ Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))
          · exact Or.inl ⟨h1, h2, h3, h4, hle⟩
          · exact Or.inr ⟨h1, h2, h3, not_le.mp hle⟩
        · rintro (⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4⟩)
          · exact ⟨h1, h2, h3, h4⟩
          · exact ⟨h1, h2, h3, lt_of_le_of_lt hmono h4⟩
      have hdisj : Disjoint
          (mediumPrimesReal N (Real.exp ((cut : ℝ) / (c.stepInv : ℝ))) (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))))
          (largePrimesReal N (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ)))) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [mediumPrimesReal, largePrimesReal, Finset.mem_filter] at hq1 hq2
        linarith [hq1.2.2.2.2, hq2.2.2.2]
      rw [hsplit, Finset.sum_union hdisj]
      have hmed_bd : (∑ q ∈ mediumPrimesReal N (Real.exp ((cut : ℝ) / (c.stepInv : ℝ)))
          (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))), (1 : ℝ) / ((q : ℝ) ^ 2)) ≤ (sqHead : ℝ) / (SCALE : ℝ) := by
        have h1 := sumBinSquareMass_sound (grid := grid) (jStart := cut + 1) (jEnd := jHi)
          heven hgrid (by lia) (by lia) (hmaxBin14 (by lia)) hsq_nn
        simpa [hstep_eq, Nat.add_sub_cancel, sqHead] using h1
      have hlrg_bd : (∑ q ∈ largePrimesReal N (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))), (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
          ((8316 : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [h14_eq]
        exact (largePrimes_inv_sq_sum_le h14_gt1).trans (by simpa using hrem)
      have hsum_tot : (∑ q ∈ mediumPrimesReal N (Real.exp ((cut : ℝ) / (c.stepInv : ℝ)))
            (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))), (1 : ℝ) / ((q : ℝ) ^ 2)) +
          (∑ q ∈ largePrimesReal N (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))), (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
          ((sqHead + 8316 : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [Int.cast_add, add_div]; linarith
      have hbleR : (c.bNum : ℝ) * ((sqHead + 8316 : ℤ) : ℝ) * (OrdS18 : ℝ) ≤
          2 * (c.bDen : ℝ) * (v18 : ℝ) * (c.tailHi : ℝ) := by
        have hcast : (((c.bNum : ℤ) * (sqHead + 8316) * OrdS18 : ℤ) : ℝ) ≤
            ((2 * (c.bDen : ℤ) * v18 * c.tailHi : ℤ) : ℝ) := Int.cast_le.mpr hble
        push_cast at hcast ⊢; linarith
      have hcoef_nn : 0 ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * ((v18 : ℝ) / (OrdS18 : ℝ))) :=
        div_nonneg (div_nonneg (Nat.cast_nonneg _) hbDenR_pos.le) (mul_nonneg (by norm_num) (div_nonneg hv18R_pos.le S18_real_pos.le))
      have hden_pos : (0 : ℝ) < 2 * (c.bDen : ℝ) * (v18 : ℝ) * (SCALE : ℝ) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hbDenR_pos) hv18R_pos) SCALE_real_pos
      calc (((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * ((v18 : ℝ) / (OrdS18 : ℝ)))) * _
          ≤ (((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * ((v18 : ℝ) / (OrdS18 : ℝ)))) *
              (((sqHead + 8316 : ℤ) : ℝ) / (SCALE : ℝ)) := mul_le_mul_of_nonneg_left hsum_tot hcoef_nn
        _ ≤ (c.tailHi : ℝ) / (SCALE : ℝ) := by
          rw [show (((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * ((v18 : ℝ) / (OrdS18 : ℝ)))) *
              (((sqHead + 8316 : ℤ) : ℝ) / (SCALE : ℝ)) =
              ((c.bNum : ℝ) * ((sqHead + 8316 : ℤ) : ℝ) * (OrdS18 : ℝ)) /
              (2 * (c.bDen : ℝ) * (v18 : ℝ) * (SCALE : ℝ)) by
            field_simp [hbDenR_pos.ne', hv18R_pos.ne', S18_real_pos.ne', SCALE_real_pos.ne']]
          rw [div_le_div_iff₀ hden_pos SCALE_real_pos]
          nlinarith [SCALE_real_pos]
  · -- `hEndpoint`
    have he := (checkRatExpNegLeScale_sound hendOk).2
    have hexp : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -((c.aNum : ℝ) / (c.aDen : ℝ)) / 2 := by
      push_cast; field_simp [haDenR_pos.ne']
    cases hm : c.mode <;>
      (rw [hm] at he; dsimp only at he; simp only [modeWeightMax, modeNormConst];
       rw [hexp] at he;
       refine le_trans (le_of_eq ?_) he;
       congr 1; push_cast; rw [hs18Nat_eq, hvNat_eq];
       field_simp [haDenR_pos.ne', hv18R_pos.ne', S18_real_pos.ne']; ring)
  · -- `hBinCount`
    intro j box hj1 hj2 hget
    have hbv := hgrid.get_valid hj1 (hj2.trans hmaxBin) hget
    have hsub : primeBinSet N c.stepInv j ⊆ oddPrimesInBin (binLo grid.stepInv j) (binHi grid.stepInv j) := by
      intro q hq
      simp only [primeBinSet, Finset.mem_filter] at hq
      rw [mem_oddPrimesInBin_iff, hstep_eq]
      have hne2 : q ≠ 2 := fun h2q => hq.2.2.1 (h2q ▸ even_iff_two_dvd.mp heven)
      exact ⟨hq.2.2.2.1, hq.2.2.2.2, hq.2.1, by have := hq.2.1.two_le; lia⟩
    exact ⟨hbv.count_valid.1, le_trans (by exact_mod_cast Finset.card_le_card hsub) hbv.count_valid.2⟩
  · -- `hBinMass1`
    intro j box hj1 hj2 hget
    have hbv := hgrid.get_valid hj1 (hj2.trans hmaxBin) hget
    have hsub : primeBinSet N c.stepInv j ⊆ oddPrimesInBin (binLo grid.stepInv j) (binHi grid.stepInv j) := by
      intro q hq
      simp only [primeBinSet, Finset.mem_filter] at hq
      rw [mem_oddPrimesInBin_iff, hstep_eq]
      have hne2 : q ≠ 2 := fun h2q => hq.2.2.1 (h2q ▸ even_iff_two_dvd.mp heven)
      exact ⟨hq.2.2.2.1, hq.2.2.2.2, hq.2.1, by have := hq.2.1.two_le; lia⟩
    have hrew : (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient q : ℝ)) =
        ∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / ((q : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqP : q.Prime := (Finset.mem_filter.mp hq).2.1
      rw [Nat.totient_prime hqP, Nat.cast_sub hqP.one_le, Nat.cast_one]
    rw [hrew]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
      have hm := mem_oddPrimesInBin_iff.mp hq
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by lia)
      exact div_nonneg zero_le_one (by linarith)).trans hbv.mass_valid
  · -- `hBinMass2`
    intro j box hj1 hj2 hget
    have hbv := hgrid.get_valid hj1 (hj2.trans hmaxBin) hget
    have hsub : primeBinSet N c.stepInv j ⊆ oddPrimesInBin (binLo grid.stepInv j) (binHi grid.stepInv j) := by
      intro q hq
      simp only [primeBinSet, Finset.mem_filter] at hq
      rw [mem_oddPrimesInBin_iff, hstep_eq]
      have hne2 : q ≠ 2 := fun h2q => hq.2.2.1 (h2q ▸ even_iff_two_dvd.mp heven)
      exact ⟨hq.2.2.2.1, hq.2.2.2.2, hq.2.1, by have := hq.2.1.two_le; lia⟩
    have hrew : (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ 2) : ℝ)) =
        ∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqP : q.Prime := (Finset.mem_filter.mp hq).2.1
      rw [Nat.totient_prime_pow hqP (by decide : 0 < 2)]
      simp only [Nat.reduceSub, pow_one, Nat.cast_mul, Nat.cast_sub hqP.one_le, Nat.cast_one]
    rw [hrew]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
      have hm := mem_oddPrimesInBin_iff.mp hq
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by lia)
      exact div_nonneg zero_le_one (by nlinarith)).trans hbv.squareMass_valid
  · -- `hLowerGap`
    simp only [bleInt_eq, decide_eq_true_eq] at hlGapOk
    exact (hgapDP.2.2.2 c.lowerCap hloCap).2.trans (ceilDiv_S18_scale_le hlGapOk.2)
  · -- `hLowerCount`
    intro hlm0
    simp only [hlm0, beq_self_eq_true, ↓reduceIte] at hlCntOk
    exact SciHi18.memUpper_to_sciHi (hcntDP.2.2.2 c.lowerCap hloCap) hlCntOk
  · -- `hPlainRow`
    intro rowIdx dpId k gapHi countSci hget hdpId
    have hrow := checkDpTabForCfg_sound hdp hget hdpId
    have hk_le : k ≤ cap := by
      by_contra hgt; push Not at hgt
      have hge : (runGapDp18 bins18 c.zBin cap).1.length ≤ k := by rw [hgapDP.1]; lia
      rw [List.getD_eq_default _ _ hge] at hrow
      linarith [hrow.2.1]
    exact ⟨(hgapDP.2.2.1 k hk_le).2.trans (ceilDiv_S18_scale_le hrow.2.2.1),
      SciHi18.memUpper_to_sciHi (hcntDP.2.2.1 k hk_le) hrow.2.2.2⟩
  · -- `hFoldedGap`
    intro rowIdx dpId k md gapHi fCountSci fDegSci hget hdpId
    have hrow := checkDpTabForCfg_sound hdp hget hdpId
    have hk_le : k ≤ cap := by
      by_contra hgt; push Not at hgt
      have hge : (runGapDp18 bins18 c.zBin cap).1.length ≤ k := by rw [hgapDP.1]; lia
      rw [List.getD_eq_default _ _ hge] at hrow
      linarith [hrow.2.1]
    exact (hgapDP.2.2.1 k hk_le).2.trans (ceilDiv_S18_scale_le hrow.2.2.1)
  · -- `hPrunedNumPrimes`
    intro pPower j rowIdx md treeIdx totNoExtraHi tm huse hgetRow hgetTm
    have hpr := checkCellPrunedRows_sound hpruned huse
    unfold checkPrunedRowAt at hpr
    simp only [hgetRow, hgetTm] at hpr
    by_contra hne
    have hne_b : (tm.numPrimes != (allPrimesOfBins c.stepInv c.zBin).length) = true := by
      simp [hne]
    simp only [hne_b, ↓reduceIte, Bool.false_eq_true] at hpr
  · -- `hTreeEntry`
    intro treeIdx tm hgetTm _ hnp_eq
    have hlt := htreeBound treeIdx tm hgetTm
    obtain ⟨tm', hget', hchk⟩ := checkTreeMetaTab_get htreeTab hlt
    rw [hgetTm] at hget'; injection hget' with htm_eq; subst htm_eq
    have he := checkTreeMetaEntry_sound hchk
    have hgetD : treeEntries.getD treeIdx ⟨0, 0, .evenNode []⟩ = treeEntries[treeIdx] :=
      List.getD_eq_getElem _ _ hlt
    have hm52 : (allPrimesOfBins c.stepInv c.zBin).length ≤ 52 := hnp_eq ▸ he.2.2.1
    have hpig := allPrimesOfBins_eq_oddPrimes52 hsi hm52
    rw [hgetD]
    refine ⟨he.2.2.2.2.1, he.2.2.2.2.2.1, ?_, ?_, ?_, ?_, he.2.2.2.2.2.2.1⟩
    · intro i hi; exact oddPrimes52_getD_prime_ge3 (lt_of_lt_of_le hi he.2.2.1)
    · intro i hi; exact hpig.1 i (hnp_eq ▸ hi)
    · intro i hi j hj hne
      exact oddPrimes52_getD_inj (lt_of_lt_of_le hi he.2.2.1) (lt_of_lt_of_le hj he.2.2.1) hne
    · intro r hrP hrnd
      have hrOdd : Odd r := hrP.odd_of_ne_two fun h2 => hrnd (h2 ▸ even_iff_two_dvd.mp heven)
      simpa only [hnp_eq] using hpig.2 r hrP hrOdd

/-- **Constructive `OrdinaryBudget.PrimeGridHyp` Builder (`build_primeGridHyp`)**:
    builds the complete tightened `PrimeGridHyp` directly from `PrimeGridValid`,
    `PrimeBin18Valid`, `checkTreeMetaTab`, `checkDpTabForCfg`, `checkCellOrdScalars`, and
    `checkCellPrunedRows`, exposing all 6 data fields directly at the head constructor for
    instant `whnf` projection. -/
noncomputable def build_primeGridHyp
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {bins18 : ℕ → PrimeBin18} {treeEntries : List TreeCertEntry}
    {c : FiniteCellCert} {N maxBin cap : ℕ}
    {foldUpB0 foldUpD0 foldUpBP foldUpDP : List SciHi18}
    {hasFold hasPrim : Bool} {fCntLo18 fDegLo18 : SciHi18}
    (heven : Even N)
    (hstep_eq : grid.stepInv = c.stepInv)
    (hgrid : PrimeGridValid grid maxBin)
    (hmaxBin : max c.yBin (c.ordCap / 2) ≤ maxBin)
    (hmaxBin14 : c.ordCap / 2 < 13 * c.stepInv → 14 * c.stepInv ≤ maxBin)
    (h2z : 2 * c.zBin ≤ cap)
    (hloCap : c.lowerCap ≤ cap)
    (hbins18 : ∀ j, 1 ≤ j → j ≤ c.zBin → PrimeBin18Valid c.stepInv j (bins18 j))
    (htreeTab : checkTreeMetaTab treeEntries grids.treeMetaTab = true)
    (htreeBound : ∀ idx tm, grids.treeMetaTab.get idx = some tm → idx < treeEntries.length)
    (hdp : checkDpTabForCfg c.dpCfgId (runGapDp18 bins18 c.zBin cap).1 (runCountDp18 bins18 c.zBin cap).1
      foldUpB0 foldUpD0 foldUpBP foldUpDP true hasFold hasPrim dpTab = true)
    (hscal : checkCellOrdScalars grid bins18 c
      ((runGapDp18 bins18 c.zBin cap).2.getD c.lowerCap (-1))
      ((runCountDp18 bins18 c.zBin cap).2.getD c.lowerCap SciHi18.zero)
      fCntLo18 fDegLo18 = true)
    (hpruned : checkCellPrunedRows grids dpTab
      (fun idx => (computeTreeMoments18 (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2)
      c (allPrimesOfBins c.stepInv c.zBin).length = true) :
    PrimeGridHyp grids grid dpTab c N :=
  { allPrimes := allPrimesOfBins c.stepInv c.zBin
    hSorted := allPrimesOfBins_sorted c.stepInv c.zBin
    hPrimes3 := fun _ hq => allPrimesOfBins_primes3 hq
    hPrimesLe := fun _ hq => allPrimesOfBins_le_exp hq
    hPrimeCost := fun _ hq => allPrimesOfBins_cost_le hq
    hNodup := allPrimesOfBins_nodup c.stepInv c.zBin
    hMaxCost := allPrimesOfBins_maxCost c.stepInv c.zBin
    hCover := allPrimesOfBins_cover (hstep_eq ▸ hgrid.1) heven
    volReal := (computeVolLo18 bins18 c.zBin : ℝ) / (OrdS18 : ℝ)
    hVolPos := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hVolLo := computeVolLo18_le_sieveVolume (hstep_eq ▸ hgrid.1) heven hbins18
    hUnit := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    foldBlockLen := if c.ordFoldPrime = 0 then 0 else if c.ordFoldPrime = 19 then 7 else if c.ordFoldPrime = 47 then 14 else 0
    foldCoprimeMod := if c.ordFoldPrime = 0 then 1 else ∏ p ∈ (((ordFoldBlock c.stepInv c.ordFoldPrime).2).map Prod.fst).toFinset.filter (fun p => ¬ p ∣ N), p
    hFoldCoprimeNe := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hFoldCoprimeCard := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hFoldDelUnit := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hTreeChainUnit := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hTreeDelUnit := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hTail := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hEndpoint := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hBinCount := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hBinMass1 := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hBinMass2 := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hLowerGap := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hLowerCount := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hPlainRow := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hFoldedGap := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    treeOf := fun idx => (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree
    treePrime := fun i => oddPrimes52.getD i 3
    hPrunedNumPrimes := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hTreeEntry := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption }

end BuchstabSwitchingK2.FiniteSlabs
