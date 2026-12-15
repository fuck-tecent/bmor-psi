import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryArith.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertArith

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdinaryCertArith.lean#L1324
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

/-! ## Section 2: Stopping-Tree Exact Metadata Soundness (`treeGap18` & `computeTreeMoments18`) -/

/-- Exact suffix-product soundness of `computeTreeStops18`:
    for every `j < m ≤ 52`, the `j`-th entry of `computeTreeStops18 m` is nonnegative and
    upper-bounds `OrdS18 * g(j) / ∏_{k ∈ Ico j m} (1 - g(k))` where `g(k) = 1 / (p_k - 1)`. -/
theorem computeTreeStops18_sound {m : ℕ} (hm : m ≤ 52) :
    (computeTreeStops18 m).length = m ∧
    ∀ j < m,
      let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
      0 ≤ (computeTreeStops18 m).getD j 0 ∧
      g j / (∏ k ∈ Finset.Ico j m, (1 - g k)) ≤
        ((computeTreeStops18 m).getD j 0 : ℝ) / (OrdS18 : ℝ) := by
  let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
  have hgo : ∀ (r : ℕ) (sufNum sufDen : ℕ) (acc : List ℤ),
      r ≤ m →
      0 < sufNum → 0 < sufDen →
      (sufNum : ℝ) / (sufDen : ℝ) = ∏ k ∈ Finset.Ico r m, (1 - g k) →
      acc.length = m - r →
      (∀ t < m - r, 0 ≤ acc.getD t 0 ∧
        g (r + t) / (∏ k ∈ Finset.Ico (r + t) m, (1 - g k)) ≤ (acc.getD t 0 : ℝ) / (OrdS18 : ℝ)) →
      let res := computeTreeStops18.go (oddPrimes52.take r).reverse sufNum sufDen acc
      res.length = m ∧
      ∀ j < m, 0 ≤ res.getD j 0 ∧
        g j / (∏ k ∈ Finset.Ico j m, (1 - g k)) ≤ (res.getD j 0 : ℝ) / (OrdS18 : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro sufNum sufDen acc _ _ _ _ hlen hacc
      simp only [List.take_zero, List.reverse_nil, computeTreeStops18.go, Nat.sub_zero] at hlen hacc ⊢
      refine ⟨hlen, fun j hj => ?_⟩
      simpa using hacc j hj
    | succ r' ih =>
      intro sufNum sufDen acc hr hsn hsd hprod hlen hacc
      have hr'_lt52 : r' < 52 := by lia
      have hr'_ltL : r' < oddPrimes52.length := by rw [oddPrimes52_length]; exact hr'_lt52
      have htake : (oddPrimes52.take (r' + 1)).reverse =
          oddPrimes52.getD r' 3 :: (oddPrimes52.take r').reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem hr'_ltL, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.getD_eq_getElem _ _ hr'_ltL]
      rw [htake]
      unfold computeTreeStops18.go
      set p := oddPrimes52.getD r' 3
      have hp3 : 3 ≤ p := (oddPrimes52_getD_prime_ge3 hr'_lt52).2
      have hpR3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      set nNum := sufNum * (p - 2)
      set nDen := sufDen * (p - 1)
      have hnNum_pos : 0 < nNum := mul_pos hsn (by lia)
      have hnDen_pos : 0 < nDen := mul_pos hsd (by lia)
      have hprod' : (nNum : ℝ) / (nDen : ℝ) = ∏ k ∈ Finset.Ico r' m, (1 - g k) := by
        have hIco : Finset.Ico r' m = insert r' (Finset.Ico (r' + 1) m) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
        have hr'_not : r' ∉ Finset.Ico (r' + 1) m := by simp
        rw [hIco, Finset.prod_insert hr'_not, ← hprod]
        have h1mg : 1 - g r' = ((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
          have hp1 : 1 ≤ p := by lia
          have hp2 : 2 ≤ p := by lia
          change 1 - 1 / ((p : ℝ) - 1) = ((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)
          rw [Nat.cast_sub hp2, Nat.cast_sub hp1]; push_cast
          field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        rw [h1mg]; dsimp [nNum, nDen]; push_cast; ring
      set stopHi : ℤ := ceilDiv (OrdS18 * (nDen : ℤ)) ((((p - 1) * nNum : ℕ) : ℤ))
      have hden_pos : (0 : ℤ) < (((p - 1) * nNum : ℕ) : ℤ) := by
        exact_mod_cast mul_pos (by lia : 0 < p - 1) hnNum_pos
      have hstop_nn : 0 ≤ stopHi := by
        have h1 := self_le_ceilDiv_mul (OrdS18 * (nDen : ℤ)) hden_pos
        have hnum_nn : (0 : ℤ) ≤ OrdS18 * (nDen : ℤ) := mul_nonneg S18_pos.le (Int.natCast_nonneg nDen)
        nlinarith
      have hstop_bd : g r' / (∏ k ∈ Finset.Ico r' m, (1 - g k)) ≤ (stopHi : ℝ) / (OrdS18 : ℝ) := by
        rw [← hprod']
        have hdenR : (0 : ℝ) < (((p - 1) * nNum : ℕ) : ℝ) := by exact_mod_cast hden_pos
        have hcd : (OrdS18 : ℝ) * (nDen : ℝ) ≤ (stopHi : ℝ) * (((p - 1) * nNum : ℕ) : ℝ) := by
          have := self_le_ceilDiv_mul (OrdS18 * (nDen : ℤ)) hden_pos
          exact_mod_cast this
        have h1 : g r' / ((nNum : ℝ) / (nDen : ℝ)) = (nDen : ℝ) / (((p - 1) * nNum : ℕ) : ℝ) := by
          have hp1 : 1 ≤ p := by lia
          have hmulR : (((p - 1) * nNum : ℕ) : ℝ) = ((p : ℝ) - 1) * (nNum : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
          change (1 / ((p : ℝ) - 1)) / ((nNum : ℝ) / (nDen : ℝ)) = (nDen : ℝ) / (((p - 1) * nNum : ℕ) : ℝ)
          rw [hmulR]
          have hsnR : (nNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnNum_pos.ne'
          have hsdR : (nDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnDen_pos.ne'
          have hp1R : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hsnR, hsdR, hp1R]
        rw [h1, div_le_div_iff₀ hdenR S18_real_pos]
        linarith
      apply ih nNum nDen (stopHi :: acc) (by lia) hnNum_pos hnDen_pos hprod'
        (by simp [hlen]; lia)
      intro t ht
      cases t with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        exact ⟨hstop_nn, hstop_bd⟩
      | succ t' =>
        simp only [List.getD_cons_succ]
        have hidx : r' + (t' + 1) = (r' + 1) + t' := by lia
        rw [hidx]
        exact hacc t' (by lia)
  unfold computeTreeStops18
  exact hgo m 1 1 [] le_rfl one_pos one_pos (by simp) (by simp) (fun t ht => by simp at ht)

private theorem sumRejStops_sound (accIdxs : List ℕ) (limitIdx phi : ℕ) (hphi : 0 < phi)
    (stops : List ℤ) (m : ℕ) (hlim : limitIdx ≤ m) (hm : m ≤ 52)
    (hstops_len : stops.length = m)
    (hstops_bd : ∀ j < m,
      let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
      0 ≤ stops.getD j 0 ∧ g j / (∏ k ∈ Finset.Ico j m, (1 - g k)) ≤ (stops.getD j 0 : ℝ) / (OrdS18 : ℝ)) :
    let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
    0 ≤ sumRejStops accIdxs limitIdx phi 0 stops 0 ∧
    OddStoppingTree.localRejectedGap g m limitIdx accIdxs / (phi : ℝ) ≤
      (sumRejStops accIdxs limitIdx phi 0 stops 0 : ℝ) / (OrdS18 : ℝ) := by
  let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
  have hphiR : (0 : ℝ) < (phi : ℝ) := Nat.cast_pos.mpr hphi
  have hphiZ : (0 : ℤ) < (phi : ℤ) := Int.natCast_pos.mpr hphi
  have haux : ∀ (ss : List ℤ) (j : ℕ) (acc : ℤ),
      j + ss.length = m →
      (∀ t < ss.length, ss.getD t 0 = stops.getD (j + t) 0) →
      0 ≤ acc →
      0 ≤ sumRejStops accIdxs limitIdx phi j ss acc ∧
      ((acc : ℝ) / (OrdS18 : ℝ)) +
        (∑ i ∈ Finset.Ico j limitIdx,
          if !(accIdxs.contains i) then (g i / (∏ k ∈ Finset.Ico i m, (1 - g k))) / (phi : ℝ) else 0) ≤
        (sumRejStops accIdxs limitIdx phi j ss acc : ℝ) / (OrdS18 : ℝ) := by
    intro ss
    induction ss with
    | nil =>
      intro j acc hj _ hacc0
      simp only [List.length_nil, Nat.add_zero] at hj
      subst hj
      unfold sumRejStops
      have hemp : Finset.Ico j limitIdx = ∅ := Finset.Ico_eq_empty (by lia)
      rw [hemp, Finset.sum_empty, add_zero]
      exact ⟨hacc0, le_rfl⟩
    | cons s rest ih =>
      intro j acc hj hget hacc0
      unfold sumRejStops
      by_cases hjge : j ≥ limitIdx
      · simp only [hjge, ↓reduceIte]
        have hemp : Finset.Ico j limitIdx = ∅ := Finset.Ico_eq_empty (by lia)
        rw [hemp, Finset.sum_empty, add_zero]
        exact ⟨hacc0, le_rfl⟩
      · simp only [hjge, ↓reduceIte]
        have hjlt : j < m := by simp only [List.length_cons] at hj; lia
        have hs_eq : s = stops.getD j 0 := by simpa using hget 0 (Nat.succ_pos _)
        obtain ⟨hs_nn, hs_bd⟩ := hstops_bd j hjlt
        rw [← hs_eq] at hs_nn hs_bd
        have hIco : Finset.Ico j limitIdx = insert j (Finset.Ico (j + 1) limitIdx) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
        have hj_not : j ∉ Finset.Ico (j + 1) limitIdx := by simp
        rw [hIco, Finset.sum_insert hj_not]
        set acc' : ℤ := if accIdxs.contains j then acc else acc + ceilDiv s (phi : ℤ)
        have hcd_nn : 0 ≤ ceilDiv s (phi : ℤ) := by
          have h1 := self_le_ceilDiv_mul s hphiZ; nlinarith
        have hacc'_nn : 0 ≤ acc' := by dsimp [acc']; split_ifs <;> lia
        have ⟨hnn', hrec'⟩ := ih (j + 1) acc' (by simp only [List.length_cons] at hj; lia)
          (fun t ht => by
            have h1 := hget (t + 1) (Nat.succ_lt_succ ht)
            simp only [List.getD_cons_succ] at h1
            have hidx : j + (t + 1) = j + 1 + t := by lia
            rwa [hidx] at h1)
          hacc'_nn
        refine ⟨hnn', le_trans ?_ hrec'⟩
        have hstep : ((acc : ℝ) / (OrdS18 : ℝ)) +
            (if !(accIdxs.contains j) then (g j / (∏ k ∈ Finset.Ico j m, (1 - g k))) / (phi : ℝ) else 0) ≤
            (acc' : ℝ) / (OrdS18 : ℝ) := by
          dsimp [acc']
          cases accIdxs.contains j
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            have hcdR : (s : ℝ) / (phi : ℝ) ≤ (ceilDiv s (phi : ℤ) : ℝ) := by
              rw [div_le_iff₀ hphiR]; exact_mod_cast self_le_ceilDiv_mul s hphiZ
            have hdiv_le : (g j / (∏ k ∈ Finset.Ico j m, (1 - g k))) / (phi : ℝ) ≤
                (ceilDiv s (phi : ℤ) : ℝ) / (OrdS18 : ℝ) := by
              calc (g j / (∏ k ∈ Finset.Ico j m, (1 - g k))) / (phi : ℝ)
                  ≤ ((s : ℝ) / (OrdS18 : ℝ)) / (phi : ℝ) := div_le_div_of_nonneg_right hs_bd hphiR.le
                _ = ((s : ℝ) / (phi : ℝ)) / (OrdS18 : ℝ) := by ring
                _ ≤ (ceilDiv s (phi : ℤ) : ℝ) / (OrdS18 : ℝ) :=
                    div_le_div_of_nonneg_right hcdR S18_real_pos.le
            push_cast; rw [add_div]; linarith
          · simp
        linarith
  obtain ⟨hnn, hle⟩ := haux stops 0 0 (by simp [hstops_len]) (fun t _ => by simp) le_rfl
  refine ⟨hnn, ?_⟩
  unfold OddStoppingTree.localRejectedGap
  rw [Finset.sum_div]
  have hIco0 : Finset.Ico 0 limitIdx = Finset.range limitIdx := by ext i; simp
  rw [hIco0] at hle
  have hrew : (∑ i ∈ Finset.range limitIdx,
      (if !(accIdxs.contains i) then g i / (∏ k ∈ Finset.Ico i m, (1 - g k)) else 0) / (phi : ℝ)) =
      ∑ i ∈ Finset.range limitIdx,
        if !(accIdxs.contains i) then (g i / (∏ k ∈ Finset.Ico i m, (1 - g k))) / (phi : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hrew]
  simpa using hle

/-- **Stopping-Tree Gap Soundness (`treeGap18_sound`)**:
    for any `WellFormed m T` with `m ≤ 52`, `treeGap18 (computeTreeStops18 m) m 1 T / 10^18`
    upper-bounds `OddStoppingTree.normalizedTreeGap (i ↦ 1 / (p_i - 1)) m m T`! -/
theorem treeGap18_sound {m : ℕ} (hm : m ≤ 52) (T : OddStoppingTree)
    (hwf : OddStoppingTree.WellFormed m T) :
    let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
    0 ≤ treeGap18 (computeTreeStops18 m) m 1 T ∧
    OddStoppingTree.normalizedTreeGap g m m T ≤
      (treeGap18 (computeTreeStops18 m) m 1 T : ℝ) / (OrdS18 : ℝ) := by
  let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
  set stops := computeTreeStops18 m
  obtain ⟨hstops_len, hstops_bd⟩ := computeTreeStops18_sound hm
  have recAll :
      ∀ (T : OddStoppingTree) (limitIdx phi : ℕ), limitIdx ≤ m → 0 < phi →
        OddStoppingTree.checkWellFormed limitIdx T = true →
        0 ≤ treeGap18 stops limitIdx phi T ∧
        OddStoppingTree.normalizedTreeGap g m limitIdx T / (phi : ℝ) ≤
          (treeGap18 stops limitIdx phi T : ℝ) / (OrdS18 : ℝ) := by
    intro T
    refine OddStoppingTree.rec (motive_1 := fun T =>
        ∀ limitIdx phi : ℕ, limitIdx ≤ m → 0 < phi →
          OddStoppingTree.checkWellFormed limitIdx T = true →
          0 ≤ treeGap18 stops limitIdx phi T ∧
          OddStoppingTree.normalizedTreeGap g m limitIdx T / (phi : ℝ) ≤
            (treeGap18 stops limitIdx phi T : ℝ) / (OrdS18 : ℝ))
      (motive_2 := fun acc =>
        ∀ limitIdx phi : ℕ, limitIdx ≤ m → 0 < phi →
          OddStoppingTree.checkAccepted limitIdx acc = true →
          0 ≤ treeGapAcc18 stops phi acc ∧
          OddStoppingTree.gapAccepted g m acc / (phi : ℝ) ≤
            (treeGapAcc18 stops phi acc : ℝ) / (OrdS18 : ℝ))
      (motive_3 := fun pair =>
        ∀ limitIdx phi : ℕ, limitIdx ≤ m → 0 < phi →
          pair.1 < limitIdx → pair.2.length = pair.1 →
          OddStoppingTree.checkSubs 0 pair.2 = true →
          0 ≤ treeGapSubs18 stops (phi * (oddPrimes52.getD pair.1 3 - 1)) 0 pair.2 ∧
          (g pair.1 * OddStoppingTree.gapSubs g m 0 pair.2) / (phi : ℝ) ≤
            (treeGapSubs18 stops (phi * (oddPrimes52.getD pair.1 3 - 1)) 0 pair.2 : ℝ) / (OrdS18 : ℝ))
      (motive_4 := fun subs =>
        ∀ k phi : ℕ, k + subs.length ≤ m → 0 < phi →
          OddStoppingTree.checkSubs k subs = true →
          0 ≤ treeGapSubs18 stops phi k subs ∧
          OddStoppingTree.gapSubs g m k subs / (phi : ℝ) ≤
            (treeGapSubs18 stops phi k subs : ℝ) / (OrdS18 : ℝ))
      ?_ ?_ ?_ ?_ ?_ ?_ T
    · -- evenNode accepted
      intro acc ih limitIdx phi hlim hphi hchk
      simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hchk
      unfold treeGap18 OddStoppingTree.normalizedTreeGap
      obtain ⟨hloc_nn, hloc_bd⟩ := sumRejStops_sound (acc.map Prod.fst) limitIdx phi hphi stops m
        hlim hm hstops_len hstops_bd
      obtain ⟨hacc_nn, hacc_bd⟩ := ih limitIdx phi hlim hphi hchk.2
      refine ⟨add_nonneg hloc_nn hacc_nn, ?_⟩
      rw [add_div, Int.cast_add, add_div]; linarith
    · -- acc = []
      intro limitIdx phi _ _ _
      simp [treeGapAcc18, OddStoppingTree.gapAccepted]
    · -- acc = hd :: tl
      intro hd tl ih_hd ih_tl limitIdx phi hlim hphi hchk
      rcases hd with ⟨j, subs⟩
      simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hchk
      unfold treeGapAcc18 OddStoppingTree.gapAccepted
      obtain ⟨h1_nn, h1_bd⟩ := ih_hd limitIdx phi hlim hphi hchk.1.1.1 hchk.1.1.2 hchk.1.2
      obtain ⟨h2_nn, h2_bd⟩ := ih_tl limitIdx phi hlim hphi hchk.2
      refine ⟨add_nonneg h1_nn h2_nn, ?_⟩
      rw [add_div, Int.cast_add, add_div]; linarith
    · -- pair = (j, subs)
      intro j subs ih_subs limitIdx phi hlim hphi hj hlen hchk
      have hj52 : j < 52 := by lia
      have hpj3 : 3 ≤ oddPrimes52.getD j 3 := (oddPrimes52_getD_prime_ge3 hj52).2
      have hphi1_pos : 0 < phi * (oddPrimes52.getD j 3 - 1) := mul_pos hphi (by lia)
      obtain ⟨hnn, hbd⟩ := ih_subs 0 (phi * (oddPrimes52.getD j 3 - 1)) (by lia) hphi1_pos hchk
      refine ⟨hnn, ?_⟩
      have hrew : (g j * OddStoppingTree.gapSubs g m 0 subs) / (phi : ℝ) =
          OddStoppingTree.gapSubs g m 0 subs / ((phi * (oddPrimes52.getD j 3 - 1) : ℕ) : ℝ) := by
        have hp1 : 1 ≤ oddPrimes52.getD j 3 := by lia
        have hpne : (oddPrimes52.getD j 3 : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ (oddPrimes52.getD j 3 : ℝ) := by exact_mod_cast hpj3
          linarith
        have hphne : (phi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hphi.ne'
        dsimp [g]; rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
        field_simp [hpne, hphne]
      rw [hrew]; exact hbd
    · -- subs = []
      intro k phi _ _ _
      simp [treeGapSubs18, OddStoppingTree.gapSubs]
    · -- subs = sub :: rest
      intro sub rest ih_sub ih_rest k phi hkm hphi hchk
      simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hchk
      have hk52 : k < 52 := by simp only [List.length_cons] at hkm; lia
      have hpk3 : 3 ≤ oddPrimes52.getD k 3 := (oddPrimes52_getD_prime_ge3 hk52).2
      have hphi1_pos : 0 < phi * (oddPrimes52.getD k 3 - 1) := mul_pos hphi (by lia)
      unfold treeGapSubs18 OddStoppingTree.gapSubs
      obtain ⟨h1_nn, h1_bd⟩ := ih_sub k (phi * (oddPrimes52.getD k 3 - 1))
        (by simp only [List.length_cons] at hkm; lia) hphi1_pos hchk.1
      obtain ⟨h2_nn, h2_bd⟩ := ih_rest (k + 1) phi
        (by simp only [List.length_cons] at hkm; lia) hphi hchk.2
      refine ⟨add_nonneg h1_nn h2_nn, ?_⟩
      have hrew : (g k * OddStoppingTree.normalizedTreeGap g m k sub) / (phi : ℝ) =
          OddStoppingTree.normalizedTreeGap g m k sub / ((phi * (oddPrimes52.getD k 3 - 1) : ℕ) : ℝ) := by
        have hp1 : 1 ≤ oddPrimes52.getD k 3 := by lia
        have hpne : (oddPrimes52.getD k 3 : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ (oddPrimes52.getD k 3 : ℝ) := by exact_mod_cast hpk3
          linarith
        have hphne : (phi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hphi.ne'
        dsimp [g]; rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
        field_simp [hpne, hphne]
      rw [add_div, hrew, Int.cast_add, add_div]; linarith
  have ⟨hnn, hbd⟩ := recAll T m 1 le_rfl one_pos hwf
  rw [Nat.cast_one, div_one] at hbd
  exact ⟨hnn, hbd⟩

/-! ### Stopping-Tree Conductor Moments Soundness (`computeTreeMoments18_sound`) -/

/-- Exact bitmask encoding of a finite set of prime indices `u ⊆ Finset.range 52`. -/
def idxMask (u : Finset ℕ) : ℕ := ∑ i ∈ u, 2 ^ i

private lemma testBit_two_pow_add :
    ∀ (a m k : ℕ), m.testBit a = false →
      (2 ^ a + m).testBit k = (decide (a = k) || m.testBit k)
  | 0, m, k, hm => by
    have hev : m % 2 = 0 := by
      rw [Nat.testBit_zero] at hm; simp only [decide_eq_false_iff_not] at hm; lia
    cases k with
    | zero =>
      simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.true_or]
      have : (1 + m) % 2 = 1 := by lia
      simp [this]
    | succ k' =>
      simp only [pow_zero, Nat.testBit_succ, Nat.reduceEqDiff, decide_false, Bool.false_or]
      have hdiv : (1 + m) / 2 = m / 2 := by lia
      rw [hdiv]
  | a + 1, m, k, hm => by
    rw [Nat.testBit_succ] at hm
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
    cases k with
    | zero =>
      simp only [hpow, Nat.testBit_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        decide_false, Bool.false_or]
      have : (2 * 2 ^ a + m) % 2 = m % 2 := by lia
      rw [this]
    | succ k' =>
      simp only [hpow, Nat.testBit_succ, Nat.succ.injEq]
      have hdiv : (2 * 2 ^ a + m) / 2 = 2 ^ a + m / 2 := by lia
      rw [hdiv]
      exact testBit_two_pow_add a (m / 2) k' hm

/-- Bit-test characterization of `idxMask`. -/
theorem idxMask_testBit {u : Finset ℕ} (hu : ∀ i ∈ u, i < 52) (k : ℕ) :
    Nat.testBit (idxMask u) k = decide (k ∈ u) := by
  induction u using Finset.induction_on generalizing k with
  | empty => simp [idxMask]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, i < 52 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hmask : idxMask (insert a s) = 2 ^ a + idxMask s := by
      unfold idxMask; rw [Finset.sum_insert ha]
    have hbit0 : (idxMask s).testBit a = false := by
      rw [ih hs a]; simp [ha]
    rw [hmask, testBit_two_pow_add a (idxMask s) k hbit0, ih hs k]
    by_cases hka : k = a
    · subst hka; simp
    · simp [Finset.mem_insert, hka, Ne.symm hka]

theorem idxMask_lt_pow52 {u : Finset ℕ} (hu : ∀ i ∈ u, i < 52) : idxMask u < 2 ^ 52 := by
  have hsub : u ⊆ Finset.range 52 := fun i hi => Finset.mem_range.mpr (hu i hi)
  have hle : idxMask u ≤ ∑ i ∈ Finset.range 52, 2 ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hgeom : ∀ n : ℕ, (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; lia
  have h52 := hgeom 52
  lia

theorem idxMask_inj {u₁ u₂ : Finset ℕ} (hu₁ : ∀ i ∈ u₁, i < 52) (hu₂ : ∀ i ∈ u₂, i < 52)
    (heq : idxMask u₁ = idxMask u₂) : u₁ = u₂ := by
  ext k
  have hb := congrArg (fun n => Nat.testBit n k) heq
  rw [idxMask_testBit hu₁, idxMask_testBit hu₂] at hb
  simpa using hb

/-- Exact lookup in `CondTrie` keyed by LSB-first binary mask `mask : ℕ`. -/
def CondTrie.lookup : CondTrie → ℕ → Option (ℤ × ℤ × ℕ × ℕ)
  | .empty, _ => none
  | .node pres val logHi phi prim b0 b1, mask =>
    if mask == 0 then
      if pres then some (val, logHi, phi, prim) else none
    else if mask % 2 == 0 then b0.lookup (mask / 2)
    else b1.lookup (mask / 2)

/-- Adding a term at `mask < 2 ^ fuel` updates ONLY `lookup tr mask` and preserves all other masks! -/
theorem CondTrie.lookup_addTerm :
    ∀ (fuel mask : ℕ) (v lg : ℤ) (ph pr : ℕ) (tr : CondTrie) (q : ℕ),
      mask < 2 ^ fuel →
      (tr.addTerm fuel mask v lg ph pr).lookup q =
        if q = mask then
          match tr.lookup mask with
          | none => some (v, lg, ph, pr)
          | some (oldV, oldLg, oldPh, oldPr) => some (oldV + v, oldLg, oldPh, oldPr)
        else tr.lookup q
  | 0, mask, v, lg, ph, pr, tr, q, hlt => by
    have hm0 : mask = 0 := by simp at hlt; lia
    subst hm0
    cases tr with
    | empty =>
      by_cases hq : q = 0
      · subst hq; simp [addTerm, lookup]
      · simp [addTerm, lookup, beq_false_of_ne hq, hq]
    | node pres oldV oldLg oldPh oldPr b0 b1 =>
      by_cases hq : q = 0
      · subst hq; cases pres <;> simp [addTerm, lookup]
      · cases pres <;> simp [addTerm, lookup, beq_false_of_ne hq, hq]
  | fuel + 1, mask, v, lg, ph, pr, tr, q, hlt => by
    unfold addTerm
    by_cases hm0 : mask = 0
    · subst hm0
      simp only [beq_self_eq_true, ↓reduceIte]
      cases tr with
      | empty =>
        by_cases hq : q = 0
        · subst hq; simp [lookup]
        · simp [lookup, beq_false_of_ne hq, hq]
      | node pres oldV oldLg oldPh oldPr b0 b1 =>
        by_cases hq : q = 0
        · subst hq; cases pres <;> simp [lookup]
        · cases pres <;> simp [lookup, beq_false_of_ne hq, hq]
    · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte]
      have hhalf : mask / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        lia
      cases tr with
      | empty =>
        by_cases hbit : mask % 2 = 0
        · simp only [hbit, beq_self_eq_true, ↓reduceIte]
          by_cases hq0 : q = 0
          · subst hq0; simp [lookup, Ne.symm hm0]
          · simp only [lookup, beq_false_of_ne hq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hqb : q % 2 = 0
            · simp only [hqb, beq_self_eq_true, ↓reduceIte]
              rw [lookup_addTerm fuel (mask / 2) v lg ph pr .empty (q / 2) hhalf]
              have hiff : q / 2 = mask / 2 ↔ q = mask := by lia
              simp [hiff, lookup]
            · simp only [beq_false_of_ne hqb, Bool.false_eq_true, ↓reduceIte]
              have hne : q ≠ mask := by lia
              simp [hne]
        · simp only [beq_false_of_ne hbit, Bool.false_eq_true, ↓reduceIte]
          by_cases hq0 : q = 0
          · subst hq0; simp [lookup, Ne.symm hm0]
          · simp only [lookup, beq_false_of_ne hq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hqb : q % 2 = 0
            · simp only [hqb, beq_self_eq_true, ↓reduceIte]
              have hne : q ≠ mask := by lia
              simp [hne]
            · simp only [beq_false_of_ne hqb, Bool.false_eq_true, ↓reduceIte]
              rw [lookup_addTerm fuel (mask / 2) v lg ph pr .empty (q / 2) hhalf]
              have hiff : q / 2 = mask / 2 ↔ q = mask := by lia
              simp [hiff, lookup]
      | node pres oldV oldLg oldPh oldPr b0 b1 =>
        by_cases hbit : mask % 2 = 0
        · simp only [hbit, beq_self_eq_true, ↓reduceIte]
          by_cases hq0 : q = 0
          · subst hq0; simp [lookup, Ne.symm hm0]
          · simp only [lookup, beq_false_of_ne hq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hqb : q % 2 = 0
            · simp only [hqb, beq_self_eq_true, ↓reduceIte]
              rw [lookup_addTerm fuel (mask / 2) v lg ph pr b0 (q / 2) hhalf]
              have hiff : q / 2 = mask / 2 ↔ q = mask := by lia
              simp [hiff, beq_false_of_ne hm0, hbit]
            · simp only [beq_false_of_ne hqb, Bool.false_eq_true, ↓reduceIte]
              have hne : q ≠ mask := by lia
              simp [hne]
        · simp only [beq_false_of_ne hbit, Bool.false_eq_true, ↓reduceIte]
          by_cases hq0 : q = 0
          · subst hq0; simp [lookup, Ne.symm hm0]
          · simp only [lookup, beq_false_of_ne hq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hqb : q % 2 = 0
            · simp only [hqb, beq_self_eq_true, ↓reduceIte]
              have hne : q ≠ mask := by lia
              simp [hne]
            · simp only [beq_false_of_ne hqb, Bool.false_eq_true, ↓reduceIte]
              rw [lookup_addTerm fuel (mask / 2) v lg ph pr b1 (q / 2) hhalf]
              have hiff : q / 2 = mask / 2 ↔ q = mask := by lia
              simp [hiff, beq_false_of_ne hm0, beq_false_of_ne hbit]

/-- Exact finite-sum semantics of `CondTrie.foldMoments`: it sums the 4 moment contributions
    over EVERY mask `q` where `tr.lookup q = some (val, logHi, phi, prim)`! -/
private def condEntryContrib (nodeCount : ℤ) (e : ℤ × ℤ × ℕ × ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let up := max (-e.1) (e.1 + nodeCount)
  let w := ceilDiv (up * (e.2.2.2 : ℤ)) (e.2.2.1 : ℤ)
  (up, ceilDiv (up * e.2.1) OrdS18, w, ceilDiv (w * e.2.1) OrdS18)

private theorem condEntryContrib_nonneg {nodeCount : ℤ} (hnc : 0 ≤ nodeCount)
    {e : ℤ × ℤ × ℕ × ℕ} (hlg : 0 ≤ e.2.1) (hph : 0 < e.2.2.1) :
    0 ≤ (condEntryContrib nodeCount e).1 ∧
    0 ≤ (condEntryContrib nodeCount e).2.1 ∧
    0 ≤ (condEntryContrib nodeCount e).2.2.1 ∧
    0 ≤ (condEntryContrib nodeCount e).2.2.2 := by
  dsimp [condEntryContrib]
  have hup : 0 ≤ max (-e.1) (e.1 + nodeCount) := by
    rcases le_total 0 (-e.1) with h | h
    · exact h.trans (le_max_left _ _)
    · exact (by lia : 0 ≤ e.1 + nodeCount).trans (le_max_right _ _)
  have hw : 0 ≤ ceilDiv (max (-e.1) (e.1 + nodeCount) * (e.2.2.2 : ℤ)) (e.2.2.1 : ℤ) := by
    have h1 := self_le_ceilDiv_mul (max (-e.1) (e.1 + nodeCount) * (e.2.2.2 : ℤ))
      (Int.natCast_pos.mpr hph)
    nlinarith [Int.natCast_nonneg e.2.2.2]
  have h1 : 0 ≤ ceilDiv (max (-e.1) (e.1 + nodeCount) * e.2.1) OrdS18 := by
    have := self_le_ceilDiv_mul (max (-e.1) (e.1 + nodeCount) * e.2.1) S18_pos
    nlinarith [mul_nonneg hup hlg, S18_pos]
  have h2 : 0 ≤ ceilDiv (ceilDiv (max (-e.1) (e.1 + nodeCount) * (e.2.2.2 : ℤ)) (e.2.2.1 : ℤ) * e.2.1) OrdS18 := by
    have := self_le_ceilDiv_mul
      (ceilDiv (max (-e.1) (e.1 + nodeCount) * (e.2.2.2 : ℤ)) (e.2.2.1 : ℤ) * e.2.1) S18_pos
    nlinarith [mul_nonneg hw hlg, S18_pos]
  exact ⟨hup, h1, hw, h2⟩

/-- Depth of a `CondTrie` (bounds all present masks by `2 ^ depth`). -/
def CondTrie.depth : CondTrie → ℕ
  | .empty => 0
  | .node _ _ _ _ _ b0 b1 => 1 + max b0.depth b1.depth

theorem CondTrie.lookup_eq_none_of_ge_pow_depth :
    ∀ (tr : CondTrie) (q : ℕ), 2 ^ tr.depth ≤ q → tr.lookup q = none
  | .empty, _, _ => rfl
  | .node _ _ _ _ _ b0 b1, q, hge => by
    have hq_ne : q ≠ 0 := by
      have : 1 ≤ 2 ^ (1 + max b0.depth b1.depth) := Nat.one_le_two_pow
      simp only [depth] at hge; lia
    simp only [lookup, beq_false_of_ne hq_ne, Bool.false_eq_true, ↓reduceIte]
    have hhalf0 : 2 ^ b0.depth ≤ q / 2 := by
      have h1 : 2 ^ b0.depth ≤ 2 ^ max b0.depth b1.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ (1 + max b0.depth b1.depth) = 2 * 2 ^ max b0.depth b1.depth := by rw [pow_add, pow_one]
      simp only [depth] at hge; lia
    have hhalf1 : 2 ^ b1.depth ≤ q / 2 := by
      have h1 : 2 ^ b1.depth ≤ 2 ^ max b0.depth b1.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      have h2 : 2 ^ (1 + max b0.depth b1.depth) = 2 * 2 ^ max b0.depth b1.depth := by rw [pow_add, pow_one]
      simp only [depth] at hge; lia
    split_ifs
    · exact lookup_eq_none_of_ge_pow_depth b0 (q / 2) hhalf0
    · exact lookup_eq_none_of_ge_pow_depth b1 (q / 2) hhalf1

/-- Structural invariant preserved by `CondTrie.addTerm`: the zero-bit child `b0` never has a
    root entry (`pres = false` at `0`), because `addTerm` only descends into `b0` when `mask > 0`
    is even (`mask / 2 ≥ 1`). -/
def CondTrie.Valid : CondTrie → Prop
  | .empty => True
  | .node _ _ _ _ _ b0 b1 => b0.lookup 0 = none ∧ b0.Valid ∧ b1.Valid

theorem CondTrie.valid_empty : CondTrie.empty.Valid := trivial

theorem CondTrie.valid_addTerm :
    ∀ (fuel mask : ℕ) (v lg : ℤ) (ph pr : ℕ) (tr : CondTrie),
      mask < 2 ^ fuel → tr.Valid → (tr.addTerm fuel mask v lg ph pr).Valid
  | 0, mask, _, _, _, _, tr, hlt, hv => by
    have hm0 : mask = 0 := by simp at hlt; lia
    subst hm0
    cases tr with
    | empty => exact ⟨rfl, trivial, trivial⟩
    | node pres _ _ _ _ b0 b1 => cases pres <;> exact hv
  | fuel + 1, mask, v, lg, ph, pr, tr, hlt, hv => by
    unfold addTerm
    by_cases hm0 : mask = 0
    · subst hm0
      simp only [beq_self_eq_true, ↓reduceIte]
      cases tr with
      | empty => exact ⟨rfl, trivial, trivial⟩
      | node pres _ _ _ _ b0 b1 => cases pres <;> exact hv
    · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte]
      have hhalf : mask / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        lia
      cases tr with
      | empty =>
        by_cases hbit : mask % 2 = 0
        · simp only [hbit, beq_self_eq_true, ↓reduceIte]
          have hpos : 0 < mask / 2 := by lia
          have hlk0 : (CondTrie.empty.addTerm fuel (mask / 2) v lg ph pr).lookup 0 = none := by
            rw [lookup_addTerm fuel (mask / 2) v lg ph pr .empty 0 hhalf]
            simp [hpos.ne, lookup]
          exact ⟨hlk0, valid_addTerm fuel (mask / 2) v lg ph pr .empty hhalf trivial, trivial⟩
        · simp only [beq_false_of_ne hbit, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, trivial, valid_addTerm fuel (mask / 2) v lg ph pr .empty hhalf trivial⟩
      | node pres oldV oldLg oldPh oldPr b0 b1 =>
        rcases hv with ⟨hb0z, hb0v, hb1v⟩
        by_cases hbit : mask % 2 = 0
        · simp only [hbit, beq_self_eq_true, ↓reduceIte]
          have hpos : 0 < mask / 2 := by lia
          have hlk0 : (b0.addTerm fuel (mask / 2) v lg ph pr).lookup 0 = none := by
            rw [lookup_addTerm fuel (mask / 2) v lg ph pr b0 0 hhalf]
            simp [hpos.ne, hb0z]
          exact ⟨hlk0, valid_addTerm fuel (mask / 2) v lg ph pr b0 hhalf hb0v, hb1v⟩
        · simp only [beq_false_of_ne hbit, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hb0z, hb0v, valid_addTerm fuel (mask / 2) v lg ph pr b1 hhalf hb1v⟩

private lemma sum_range_two_mul (f : ℕ → ℤ) : ∀ K : ℕ,
    ∑ q ∈ Finset.range (2 * K), f q =
      (∑ k ∈ Finset.range K, f (2 * k)) + ∑ k ∈ Finset.range K, f (2 * k + 1)
  | 0 => by simp
  | K + 1 => by
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f K, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

theorem CondTrie.foldMoments_eq_sum (nodeCount : ℤ) :
    ∀ (tr : CondTrie) (acc : ℤ × ℤ × ℤ × ℤ) (N : ℕ),
      tr.Valid → 2 ^ tr.depth ≤ N →
      tr.foldMoments nodeCount acc =
        (acc.1 + ∑ q ∈ Finset.range N, (match tr.lookup q with | none => 0 | some e => (condEntryContrib nodeCount e).1),
         acc.2.1 + ∑ q ∈ Finset.range N, (match tr.lookup q with | none => 0 | some e => (condEntryContrib nodeCount e).2.1),
         acc.2.2.1 + ∑ q ∈ Finset.range N, (match tr.lookup q with | none => 0 | some e => (condEntryContrib nodeCount e).2.2.1),
         acc.2.2.2 + ∑ q ∈ Finset.range N, (match tr.lookup q with | none => 0 | some e => (condEntryContrib nodeCount e).2.2.2)) := by
  intro tr
  induction tr with
  | empty =>
    intro acc N _ _
    simp [foldMoments, lookup]
  | node pres val logHi phi prim b0 b1 ih0 ih1 =>
    intro acc N hval hN
    rcases hval with ⟨hb0z, hb0v, hb1v⟩
    have hsum_split : ∀ (f : Option (ℤ × ℤ × ℕ × ℕ) → ℤ), f none = 0 →
        (∑ q ∈ Finset.range N, f ((CondTrie.node pres val logHi phi prim b0 b1).lookup q)) =
        (if pres then f (some (val, logHi, phi, prim)) else 0) +
        (∑ k ∈ Finset.range (2 ^ b0.depth), f (b0.lookup k)) +
        (∑ k ∈ Finset.range (2 ^ b1.depth), f (b1.lookup k)) := by
      intro f hf0
      set M := max b0.depth b1.depth
      have hM_le : 2 ^ (1 + M) ≤ N := hN
      have htrim : ∑ q ∈ Finset.range N, f ((CondTrie.node pres val logHi phi prim b0 b1).lookup q) =
          ∑ q ∈ Finset.range (2 ^ (1 + M)), f ((CondTrie.node pres val logHi phi prim b0 b1).lookup q) := by
        symm
        refine Finset.sum_subset (Finset.range_mono hM_le) fun q _ hqM => ?_
        have hge : 2 ^ (CondTrie.node pres val logHi phi prim b0 b1).depth ≤ q := by
          simp only [Finset.mem_range, not_lt] at hqM; exact hqM
        rw [CondTrie.lookup_eq_none_of_ge_pow_depth _ q hge, hf0]
      rw [htrim, show 2 ^ (1 + M) = 2 * 2 ^ M by rw [pow_add, pow_one], sum_range_two_mul]
      have h2M_pos : 0 < 2 ^ M := Nat.one_le_two_pow
      have heven : ∑ k ∈ Finset.range (2 ^ M),
            f ((CondTrie.node pres val logHi phi prim b0 b1).lookup (2 * k)) =
          (if pres then f (some (val, logHi, phi, prim)) else 0) +
          ∑ k ∈ Finset.range (2 ^ M), f (b0.lookup k) := by
        have hsplit0 : Finset.range (2 ^ M) = insert 0 ((Finset.range (2 ^ M)).erase 0) :=
          (Finset.insert_erase (Finset.mem_range.mpr h2M_pos)).symm
        rw [hsplit0, Finset.sum_insert (Finset.notMem_erase 0 _),
          Finset.sum_insert (Finset.notMem_erase 0 _)]
        have h0_l : f ((CondTrie.node pres val logHi phi prim b0 b1).lookup (2 * 0)) =
            if pres then f (some (val, logHi, phi, prim)) else 0 := by
          cases pres <;> simp [lookup, hf0]
        have h0_r : f (b0.lookup 0) = 0 := by rw [hb0z, hf0]
        rw [h0_l, h0_r, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have h2k0 : 2 * k ≠ 0 := by lia
        have hmod : (2 * k) % 2 = 0 := by lia
        have hdiv : (2 * k) / 2 = k := by lia
        simp [lookup, beq_false_of_ne h2k0, hmod, hdiv]
      have hodd : ∑ k ∈ Finset.range (2 ^ M),
            f ((CondTrie.node pres val logHi phi prim b0 b1).lookup (2 * k + 1)) =
          ∑ k ∈ Finset.range (2 ^ M), f (b1.lookup k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1ne : 2 * k + 1 ≠ 0 := by lia
        have hdiv : (2 * k + 1) / 2 = k := by lia
        simp [lookup, beq_false_of_ne h1ne, hdiv]
      have htrim0 : ∑ k ∈ Finset.range (2 ^ M), f (b0.lookup k) =
          ∑ k ∈ Finset.range (2 ^ b0.depth), f (b0.lookup k) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)))
          fun k _ hk => by
            simp only [Finset.mem_range, not_lt] at hk
            rw [CondTrie.lookup_eq_none_of_ge_pow_depth b0 k hk, hf0]
      have htrim1 : ∑ k ∈ Finset.range (2 ^ M), f (b1.lookup k) =
          ∑ k ∈ Finset.range (2 ^ b1.depth), f (b1.lookup k) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
          fun k _ hk => by
            simp only [Finset.mem_range, not_lt] at hk
            rw [CondTrie.lookup_eq_none_of_ge_pow_depth b1 k hk, hf0]
      rw [heven, hodd, htrim0, htrim1]
    unfold foldMoments
    dsimp only
    set acc1 : ℤ × ℤ × ℤ × ℤ :=
      if pres then
        let up := max (-val) (val + nodeCount)
        let w := ceilDiv (up * (prim : ℤ)) (phi : ℤ)
        (acc.1 + up, acc.2.1 + ceilDiv (up * logHi) OrdS18, acc.2.2.1 + w, acc.2.2.2 + ceilDiv (w * logHi) OrdS18)
      else acc
    rw [ih0 acc1 (2 ^ b0.depth) hb0v le_rfl, ih1 _ (2 ^ b1.depth) hb1v le_rfl]
    have h1 := hsum_split (fun o => match o with | none => 0 | some e => (condEntryContrib nodeCount e).1) rfl
    have h2 := hsum_split (fun o => match o with | none => 0 | some e => (condEntryContrib nodeCount e).2.1) rfl
    have h3 := hsum_split (fun o => match o with | none => 0 | some e => (condEntryContrib nodeCount e).2.2.1) rfl
    have h4 := hsum_split (fun o => match o with | none => 0 | some e => (condEntryContrib nodeCount e).2.2.2) rfl
    rw [h1, h2, h3, h4]
    cases pres <;> simp only [acc1, condEntryContrib, Bool.false_eq_true, ↓reduceIte, zero_add, add_assoc]

/-! ### Exact Tree Node Enumeration & `visitTreeEven` Invariant -/

-- Exact signed list of `(sign, indexSubset)` pairs for every even (`+1`) and odd (`-1`) node of `T`,
-- with `cur` accumulating the prime indices along the path from the root.
mutual
def treeNodesEven (cur : Finset ℕ) : OddStoppingTree → List (ℤ × Finset ℕ)
  | .evenNode accepted => (1, cur) :: treeNodesAcc cur accepted

def treeNodesAcc (cur : Finset ℕ) : List (ℕ × List OddStoppingTree) → List (ℤ × Finset ℕ)
  | [] => []
  | (j, subs) :: rest =>
    let curOdd := insert j cur
    (-1, curOdd) :: (treeNodesSubs curOdd 0 subs ++ treeNodesAcc cur rest)

def treeNodesSubs (curOdd : Finset ℕ) (k : ℕ) : List OddStoppingTree → List (ℤ × Finset ℕ)
  | [] => []
  | sub :: rest =>
    treeNodesEven (insert k curOdd) sub ++ treeNodesSubs curOdd (k + 1) rest
end

/-- Prime-index totient `∏_{i ∈ u} (p_i - 1)` for `oddPrimes52`. -/
def idxPhi (u : Finset ℕ) : ℕ := ∏ i ∈ u, (oddPrimes52.getD i 3 - 1)

/-- Prime-index primitive count `∏_{i ∈ u} (p_i - 2)` for `oddPrimes52`. -/
def idxPrim (u : Finset ℕ) : ℕ := ∏ i ∈ u, (oddPrimes52.getD i 3 - 2)

/-- Prime-index certified log upper bound `∑_{i ∈ u} logOddPrimes52Hi18[i]`. -/
def idxLogHi18 (u : Finset ℕ) : ℤ := ∑ i ∈ u, logOddPrimes52Hi18.getD i 0

/-- Exact signed conductor coefficient `A_u(T) = ∑_{(s, c) ∈ treeNodesEven ∅ T, u ⊆ c} s / idxPhi(c)`. -/
noncomputable def treeCondCoeff (T : OddStoppingTree) (u : Finset ℕ) : ℝ :=
  ((treeNodesEven ∅ T).map fun sc =>
    if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum

/-- Divisor-record correspondence: a `DivRec` list `divs` represents `cur.powerset` exactly (no duplicates!). -/
def DivsExact (cur : Finset ℕ) (divs : List DivRec) : Prop :=
  divs.length = 2 ^ cur.card ∧
  (∀ u ⊆ cur, (idxMask u, idxPhi u, idxLogHi18 u, idxPrim u) ∈ divs) ∧
  (∀ rec ∈ divs, ∃ u ⊆ cur, rec = (idxMask u, idxPhi u, idxLogHi18 u, idxPrim u)) ∧
  (divs.map Prod.fst).Nodup

theorem divsExact_empty : DivsExact ∅ [(0, 1, 0, 1)] := by
  refine ⟨by simp, ?_, ?_, by simp⟩
  · intro u hu
    have : u = ∅ := Finset.subset_empty.mp hu
    subst this; simp [idxMask, idxPhi, idxPrim, idxLogHi18]
  · intro rec hr
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨∅, Finset.Subset.refl _, by simp [idxMask, idxPhi, idxPrim, idxLogHi18]⟩

theorem divsExact_extend {cur : Finset ℕ} {divs : List DivRec} {j : ℕ}
    (hcur : ∀ i ∈ cur, i < 52) (hj : j < 52) (hj_not : j ∉ cur)
    (hdiv : DivsExact cur divs) :
    DivsExact (insert j cur)
      (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs) := by
  rcases hdiv with ⟨hlen, hmem, hall, hnodup⟩
  have hcur_ins : ∀ i ∈ insert j cur, i < 52 := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hc
    · exact hj
    · exact hcur i hc
  have hpow2 : (Nat.pow 2 j : ℕ) = 2 ^ j := by
    clear hlen hmem hall hnodup hcur_ins hj hj_not hcur
    induction j with | zero => rfl | succ n _ => simp [pow_succ]
  unfold extendDivs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hlen, Finset.card_insert_of_notMem hj_not, pow_succ]; ring
  · intro u hu
    by_cases hju : j ∈ u
    · set u' := u.erase j
      have hu'_sub : u' ⊆ cur := fun i hi => by
        have h1 := Finset.mem_erase.mp hi
        rcases Finset.mem_insert.mp (hu h1.2) with rfl | hc
        · exact absurd rfl h1.1
        · exact hc
      have hj_not_u' : j ∉ u' := Finset.notMem_erase j u
      have hu_eq : insert j u' = u := Finset.insert_erase hju
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(idxMask u', idxPhi u', idxLogHi18 u', idxPrim u'),
        hmem u' hu'_sub, ?_⟩)
      rw [← hu_eq]
      simp only [idxMask, idxPhi, idxLogHi18, idxPrim, Finset.sum_insert hj_not_u',
        Finset.prod_insert hj_not_u', hpow2]
      refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    · have hu_sub : u ⊆ cur := fun i hi => by
        rcases Finset.mem_insert.mp (hu hi) with rfl | hc
        · exact absurd hi hju
        · exact hc
      exact List.mem_append_left _ (hmem u hu_sub)
  · intro rec hr
    rcases List.mem_append.mp hr with hr1 | hr2
    · rcases hall rec hr1 with ⟨u, hu, rfl⟩
      exact ⟨u, hu.trans (Finset.subset_insert j cur), rfl⟩
    · rcases List.mem_map.mp hr2 with ⟨rec0, hr0, rfl⟩
      rcases hall rec0 hr0 with ⟨u, hu, rfl⟩
      have hju : j ∉ u := fun h => hj_not (hu h)
      refine ⟨insert j u, Finset.insert_subset_insert j hu, ?_⟩
      simp only [idxMask, idxPhi, idxLogHi18, idxPrim, Finset.sum_insert hju,
        Finset.prod_insert hju, hpow2]
      refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · rw [List.map_append, List.map_map, List.nodup_append]
    refine ⟨hnodup, ?_, ?_⟩
    · have hfun : (Prod.fst ∘ fun x : DivRec =>
          (x.1 + Nat.pow 2 j, x.2.1 * (oddPrimes52.getD j 3 - 1),
           x.2.2.1 + logOddPrimes52Hi18.getD j 0, x.2.2.2 * (oddPrimes52.getD j 3 - 2))) =
          (fun m => m + Nat.pow 2 j) ∘ Prod.fst := rfl
      rw [hfun, ← List.map_map]
      exact hnodup.map (fun a b hab => by lia)
    · intro m1 hm1 m2 hm2 heq
      rcases List.mem_map.mp hm1 with ⟨r1, hr1, rfl⟩
      rcases List.mem_map.mp hm2 with ⟨r0, hr0, rfl⟩
      rcases hall r1 hr1 with ⟨u1, hu1, rfl⟩
      rcases hall r0 hr0 with ⟨u0, hu0, rfl⟩
      have h1_lt : ∀ i ∈ u1, i < 52 := fun i hi => hcur i (hu1 hi)
      have h0_lt : ∀ i ∈ insert j u0, i < 52 := fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | h
        · exact hj
        · exact hcur i (hu0 h)
      have hju0 : j ∉ u0 := fun h => hj_not (hu0 h)
      have hmask_eq : idxMask u1 = idxMask (insert j u0) := by
        simpa [idxMask, Finset.sum_insert hju0, hpow2, add_comm] using heq
      have hu_eq := idxMask_inj h1_lt h0_lt hmask_eq
      have : j ∈ u1 := hu_eq ▸ Finset.mem_insert_self j u0
      exact hj_not (hu1 this)

/-- Trie invariant for `visitTreeEven`: relates `CondTrie.lookup tr q` to the visited nodes list `vis`. -/
def TrieMatches (m : ℕ) (vis : List (ℤ × Finset ℕ)) (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie) : Prop :=
  cnt = vis.length ∧
  tr.Valid ∧
  (∀ sc ∈ vis, (sc.1 = 1 ∨ sc.1 = -1) ∧ (∀ i ∈ sc.2, i < m) ∧ idxLogHi18 sc.2 ≤ maxLog) ∧
  (∀ q, match tr.lookup q with
    | none => ∀ u ⊆ Finset.range m, idxMask u = q → ∀ sc ∈ vis, ¬ u ⊆ sc.2
    | some (val, lg, ph, pr) =>
      ∃ u ⊆ Finset.range m, idxMask u = q ∧ lg = idxLogHi18 u ∧ ph = idxPhi u ∧ pr = idxPrim u ∧
        (val : ℝ) ≤ (OrdS18 : ℝ) * (idxPhi u : ℝ) *
          ((vis.map fun sc => if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum) ∧
        (OrdS18 : ℝ) * (idxPhi u : ℝ) *
          ((vis.map fun sc => if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum) ≤
          (val : ℝ) + (vis.length : ℝ))

private theorem idxPhi_pos {u : Finset ℕ} (hu : ∀ i ∈ u, i < 52) : 0 < idxPhi u := by
  unfold idxPhi
  refine Finset.prod_pos fun i hi => ?_
  have h3 := (oddPrimes52_getD_prime_ge3 (hu i hi)).2; lia

private theorem emitDivs_sound {m : ℕ} (hm : m ≤ 52) {vis : List (ℤ × Finset ℕ)}
    {cnt : ℕ} {maxLog : ℤ} {tr : CondTrie} (hTM : TrieMatches m vis cnt maxLog tr)
    {sign : ℤ} (hsign : sign = 1 ∨ sign = -1)
    {cur : Finset ℕ} (hcur : ∀ i ∈ cur, i < m) {divs : List DivRec} (hdiv : DivsExact cur divs) :
    TrieMatches m ((sign, cur) :: vis) (cnt + 1) (max maxLog (idxLogHi18 cur))
      (emitDivs sign (idxPhi cur) divs tr) := by
  have hcur52 : ∀ i ∈ cur, i < 52 := fun i hi => lt_of_lt_of_le (hcur i hi) hm
  have hphiD_pos : 0 < idxPhi cur := idxPhi_pos hcur52
  have hphiD_Z : (0 : ℤ) < (idxPhi cur : ℤ) := Int.natCast_pos.mpr hphiD_pos
  have hphiD_R : (0 : ℝ) < (idxPhi cur : ℝ) := Nat.cast_pos.mpr hphiD_pos
  -- Fold invariant over any initial or final segment of `divs` (`Nodup` masks!)
  have hfold : ∀ (ds : List DivRec) (tr0 : CondTrie),
      (∀ rec ∈ ds, ∃ u ⊆ cur, rec = (idxMask u, idxPhi u, idxLogHi18 u, idxPrim u)) →
      (ds.map Prod.fst).Nodup →
      tr0.Valid →
      (ds.foldl (fun acc (r : DivRec) =>
        let v := (sign * OrdS18 * (r.2.1 : ℤ)) / (idxPhi cur : ℤ)
        CondTrie.addTerm 54 r.1 v r.2.2.1 r.2.1 r.2.2.2 acc) tr0).Valid ∧
      ∀ q, (ds.foldl (fun acc (r : DivRec) =>
        let v := (sign * OrdS18 * (r.2.1 : ℤ)) / (idxPhi cur : ℤ)
        CondTrie.addTerm 54 r.1 v r.2.2.1 r.2.1 r.2.2.2 acc) tr0).lookup q =
        match ds.find? (fun r => r.1 == q) with
        | none => tr0.lookup q
        | some r =>
          let v := (sign * OrdS18 * (r.2.1 : ℤ)) / (idxPhi cur : ℤ)
          match tr0.lookup q with
          | none => some (v, r.2.2.1, r.2.1, r.2.2.2)
          | some (oldV, oldLg, oldPh, oldPr) => some (oldV + v, oldLg, oldPh, oldPr) := by
    intro ds
    induction ds with
    | nil => intro tr0 _ _ hv0; exact ⟨hv0, fun _ => rfl⟩
    | cons r rest ih =>
      intro tr0 hall hnd hv0
      rcases hall r List.mem_cons_self with ⟨ur, hur, hr_eq⟩
      have hmask_lt : r.1 < 2 ^ 54 := by
        rw [hr_eq]
        have h1 := idxMask_lt_pow52 (fun i hi => hcur52 i (hur hi))
        have h2 : 2 ^ 52 < 2 ^ 54 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
        lia
      have hnd' : r.1 ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup :=
        List.nodup_cons.mp (by rw [List.map_cons] at hnd; exact hnd)
      set tr1 := CondTrie.addTerm 54 r.1 ((sign * OrdS18 * (r.2.1 : ℤ)) / (idxPhi cur : ℤ))
        r.2.2.1 r.2.1 r.2.2.2 tr0
      have hv1 : tr1.Valid := CondTrie.valid_addTerm 54 r.1 _ _ _ _ tr0 hmask_lt hv0
      obtain ⟨hv_end, hlk_end⟩ := ih tr1 (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hnd'.2 hv1
      refine ⟨hv_end, fun q => ?_⟩
      simp only [List.foldl_cons]
      rw [hlk_end q]
      by_cases hq : r.1 = q
      · subst hq
        have hnot_rest : rest.find? (fun x => x.1 == r.1) = none := by
          rw [List.find?_eq_none]
          intro x hx hbeq
          exact hnd'.1 (List.mem_map.mpr ⟨x, hx, beq_iff_eq.mp hbeq⟩)
        rw [List.find?_cons_of_pos (p := fun x : DivRec => x.1 == r.1) (beq_self_eq_true r.1), hnot_rest]
        rw [CondTrie.lookup_addTerm 54 r.1 _ _ _ _ tr0 r.1 hmask_lt]
        simp
      · have hne_b : (r.1 == q) = false := beq_false_of_ne hq
        rw [List.find?_cons_of_neg (p := fun x : DivRec => x.1 == q) (by simp [hne_b])]
        rw [CondTrie.lookup_addTerm 54 r.1 _ _ _ _ tr0 q hmask_lt]
        simp [Ne.symm hq]
  rcases hTM with ⟨hcnt, htrv, hvis, hlk⟩
  rcases hdiv with ⟨_, hmem, hall, hnd⟩
  obtain ⟨hv_new, hlk_new⟩ := hfold divs tr hall hnd htrv
  refine ⟨by simp [hcnt], hv_new, ?_, ?_⟩
  · intro sc hsc
    rcases List.mem_cons.mp hsc with rfl | htail
    · exact ⟨hsign, hcur, le_max_right _ _⟩
    · obtain ⟨hs, hi, hl⟩ := hvis sc htail
      exact ⟨hs, hi, hl.trans (le_max_left _ _)⟩
  · intro q
    unfold emitDivs
    rw [hlk_new q]
    cases hfind : divs.find? (fun r => r.1 == q) with
    | none =>
      have hnot_sub : ∀ u ⊆ cur, idxMask u ≠ q := by
        intro u hu heq
        have hmem_u := hmem u hu
        have hnone := List.find?_eq_none.mp hfind _ hmem_u
        simp [heq] at hnone
      specialize hlk q
      cases htrq : tr.lookup q with
      | none =>
        rw [htrq] at hlk
        intro u hum hmu sc hsc
        rcases List.mem_cons.mp hsc with rfl | htail
        · intro husub; exact hnot_sub u husub hmu
        · exact hlk u hum hmu sc htail
      | some e =>
        rcases e with ⟨val, lg, ph, pr⟩
        rw [htrq] at hlk
        rcases hlk with ⟨u, hum, hmu, rfl, rfl, rfl, hlo, hhi⟩
        have hnu : ¬ u ⊆ cur := fun hs => hnot_sub u hs hmu
        refine ⟨u, hum, hmu, rfl, rfl, rfl, ?_, ?_⟩
        · simp only [List.map_cons, hnu, ↓reduceIte, List.sum_cons, zero_add]; exact hlo
        · simp only [List.map_cons, hnu, ↓reduceIte, List.sum_cons, zero_add, List.length_cons]
          push_cast; linarith
    | some r =>
      have hr_mem : r ∈ divs := List.mem_of_find?_eq_some hfind
      have hr_eq_q : r.1 = q := beq_iff_eq.mp (List.find?_some (p := fun x : DivRec => x.1 == q) hfind)
      rcases hall r hr_mem with ⟨u, hu_sub, hr_def⟩
      have hu_m : u ⊆ Finset.range m := fun i hi => Finset.mem_range.mpr (hcur i (hu_sub hi))
      have hmu : idxMask u = q := by rw [← hr_eq_q, hr_def]
      set v : ℤ := (sign * OrdS18 * (idxPhi u : ℤ)) / (idxPhi cur : ℤ)
      have hv_bounds : (v : ℝ) ≤ (OrdS18 : ℝ) * (idxPhi u : ℝ) * ((sign : ℝ) / (idxPhi cur : ℝ)) ∧
          (OrdS18 : ℝ) * (idxPhi u : ℝ) * ((sign : ℝ) / (idxPhi cur : ℝ)) ≤ (v : ℝ) + 1 := by
        have h1 : (v : ℤ) * (idxPhi cur : ℤ) ≤ sign * OrdS18 * (idxPhi u : ℤ) :=
          ediv_mul_le_self _ hphiD_Z
        have h2 : sign * OrdS18 * (idxPhi u : ℤ) < (v + 1) * (idxPhi cur : ℤ) := by
          have hmod := Int.emod_lt_of_pos (sign * OrdS18 * (idxPhi u : ℤ)) hphiD_Z
          have hdm := Int.mul_ediv_add_emod (sign * OrdS18 * (idxPhi u : ℤ)) (idxPhi cur : ℤ)
          dsimp [v]; nlinarith
        have h1R : (v : ℝ) * (idxPhi cur : ℝ) ≤ (sign : ℝ) * (OrdS18 : ℝ) * (idxPhi u : ℝ) := by exact_mod_cast h1
        have h2R : (sign : ℝ) * (OrdS18 : ℝ) * (idxPhi u : ℝ) ≤ ((v : ℝ) + 1) * (idxPhi cur : ℝ) := by
          have : sign * OrdS18 * (idxPhi u : ℤ) ≤ (v + 1) * (idxPhi cur : ℤ) := le_of_lt h2
          exact_mod_cast this
        have hrew : (OrdS18 : ℝ) * (idxPhi u : ℝ) * ((sign : ℝ) / (idxPhi cur : ℝ)) =
            ((sign : ℝ) * (OrdS18 : ℝ) * (idxPhi u : ℝ)) / (idxPhi cur : ℝ) := by ring
        rw [hrew, le_div_iff₀ hphiD_R, div_le_iff₀ hphiD_R]
        exact ⟨h1R, h2R⟩
      have hterm_eq : (r.2.1 = idxPhi u ∧ r.2.2.1 = idxLogHi18 u ∧ r.2.2.2 = idxPrim u) := by
        rw [hr_def]; exact ⟨rfl, rfl, rfl⟩
      specialize hlk q
      cases htrq : tr.lookup q with
      | none =>
        rw [htrq] at hlk
        have hsum_tail : (vis.map fun sc => if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨sc, hsc, rfl⟩
          have hns := hlk u hu_m hmu sc hsc
          simp [hns]
        simp only [hterm_eq.1, hterm_eq.2.1, hterm_eq.2.2]
        refine ⟨u, hu_m, hmu, rfl, rfl, rfl, ?_, ?_⟩
        · simp only [List.map_cons, hu_sub, ↓reduceIte, List.sum_cons, hsum_tail, add_zero]
          exact hv_bounds.1
        · simp only [List.map_cons, hu_sub, ↓reduceIte, List.sum_cons, hsum_tail, add_zero, List.length_cons]
          push_cast; linarith [hv_bounds.2, Nat.cast_nonneg (α := ℝ) vis.length]
      | some e =>
        rcases e with ⟨oldV, oldLg, oldPh, oldPr⟩
        rw [htrq] at hlk
        rcases hlk with ⟨u', hu'_m, hmu', rfl, rfl, rfl, hlo, hhi⟩
        have hu_eq : u' = u := idxMask_inj
          (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hu'_m hi)) hm)
          (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hu_m hi)) hm)
          (hmu'.trans hmu.symm)
        subst hu_eq
        simp only [hterm_eq.1]
        refine ⟨u', hu_m, hmu, rfl, rfl, rfl, ?_, ?_⟩
        · simp only [List.map_cons, hu_sub, ↓reduceIte, List.sum_cons, mul_add]
          push_cast; linarith [hv_bounds.1]
        · simp only [List.map_cons, hu_sub, ↓reduceIte, List.sum_cons, mul_add, List.length_cons]
          push_cast; linarith [hv_bounds.2]

private theorem visitTreeEven_sound {m : ℕ} (hm : m ≤ 52) (T : OddStoppingTree)
    (hwf : OddStoppingTree.WellFormed m T) :
    let st := visitTreeEven [(0, 1, 0, 1)] 1 0 (0, 0, .empty) T
    TrieMatches m (treeNodesEven ∅ T).reverse st.1 st.2.1 st.2.2 := by
  -- Mutual structural induction via `OddStoppingTree.rec`!
  have hrec :
      ∀ (limitIdx : ℕ) (cur : Finset ℕ) (divs : List DivRec) (vis : List (ℤ × Finset ℕ))
        (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie),
        limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i ∧ i < m) →
        DivsExact cur divs →
        OddStoppingTree.checkWellFormed limitIdx T = true →
        TrieMatches m vis cnt maxLog tr →
        let st := visitTreeEven divs (idxPhi cur) (idxLogHi18 cur) (cnt, maxLog, tr) T
        TrieMatches m ((treeNodesEven cur T).reverse ++ vis) st.1 st.2.1 st.2.2 := by
    refine OddStoppingTree.rec
      (motive_1 := fun T =>
        ∀ (limitIdx : ℕ) (cur : Finset ℕ) (divs : List DivRec) (vis : List (ℤ × Finset ℕ))
          (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie),
          limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i ∧ i < m) →
          DivsExact cur divs →
          OddStoppingTree.checkWellFormed limitIdx T = true →
          TrieMatches m vis cnt maxLog tr →
          let st := visitTreeEven divs (idxPhi cur) (idxLogHi18 cur) (cnt, maxLog, tr) T
          TrieMatches m ((treeNodesEven cur T).reverse ++ vis) st.1 st.2.1 st.2.2)
      (motive_2 := fun acc =>
        ∀ (limitIdx : ℕ) (cur : Finset ℕ) (divs : List DivRec) (vis : List (ℤ × Finset ℕ))
          (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie),
          limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i ∧ i < m) →
          DivsExact cur divs →
          OddStoppingTree.checkAccepted limitIdx acc = true →
          TrieMatches m vis cnt maxLog tr →
          let st := visitTreeAcc divs (idxPhi cur) (idxLogHi18 cur) (cnt, maxLog, tr) acc
          TrieMatches m ((treeNodesAcc cur acc).reverse ++ vis) st.1 st.2.1 st.2.2)
      (motive_3 := fun pair =>
        ∀ (limitIdx : ℕ) (cur : Finset ℕ) (divs : List DivRec) (vis : List (ℤ × Finset ℕ))
          (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie),
          limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i ∧ i < m) →
          DivsExact cur divs →
          pair.1 < limitIdx → pair.2.length = pair.1 → OddStoppingTree.checkSubs 0 pair.2 = true →
          TrieMatches m vis cnt maxLog tr →
          let pj := oddPrimes52.getD pair.1 3
          let lpj := logOddPrimes52Hi18.getD pair.1 0
          let divsOdd := extendDivs pair.1 pj lpj divs
          let phiOdd := idxPhi cur * (pj - 1)
          let logOdd := idxLogHi18 cur + lpj
          let trOdd := emitDivs (-1) phiOdd divsOdd tr
          let st := visitTreeSubs divsOdd phiOdd logOdd 0 (cnt + 1, max maxLog logOdd, trOdd) pair.2
          TrieMatches m ((treeNodesSubs (insert pair.1 cur) 0 pair.2).reverse ++ (-1, insert pair.1 cur) :: vis)
            st.1 st.2.1 st.2.2)
      (motive_4 := fun subs =>
        ∀ (k : ℕ) (curOdd : Finset ℕ) (divsOdd : List DivRec) (vis : List (ℤ × Finset ℕ))
          (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie),
          k + subs.length ≤ m → (∀ i ∈ curOdd, k + subs.length ≤ i ∧ i < m) →
          DivsExact curOdd divsOdd →
          OddStoppingTree.checkSubs k subs = true →
          TrieMatches m vis cnt maxLog tr →
          let st := visitTreeSubs divsOdd (idxPhi curOdd) (idxLogHi18 curOdd) k (cnt, maxLog, tr) subs
          TrieMatches m ((treeNodesSubs curOdd k subs).reverse ++ vis) st.1 st.2.1 st.2.2)
      ?_ ?_ ?_ ?_ ?_ ?_ T
    · -- evenNode
      intro acc ih limitIdx cur divs vis cnt maxLog tr hlim hcur hdiv hchk hTM
      simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hchk
      unfold visitTreeEven treeNodesEven
      have hTM1 := emitDivs_sound hm hTM (Or.inl rfl) (fun i hi => (hcur i hi).2) hdiv
      have hTM2 := ih limitIdx cur divs ((1, cur) :: vis) (cnt + 1) (max maxLog (idxLogHi18 cur))
        (emitDivs 1 (idxPhi cur) divs tr) hlim hcur hdiv hchk.2 hTM1
      simpa [List.reverse_cons, List.append_assoc] using hTM2
    · -- acc = []
      intro limitIdx cur divs vis cnt maxLog tr _ _ _ _ hTM
      simpa [visitTreeAcc, treeNodesAcc] using hTM
    · -- acc = hd :: tl
      intro hd tl ih_hd ih_tl limitIdx cur divs vis cnt maxLog tr hlim hcur hdiv hchk hTM
      rcases hd with ⟨j, subs⟩
      simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hchk
      unfold visitTreeAcc treeNodesAcc
      have hTM1 := ih_hd limitIdx cur divs vis cnt maxLog tr hlim hcur hdiv hchk.1.1.1 hchk.1.1.2 hchk.1.2 hTM
      set st1 := visitTreeSubs (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs)
        (idxPhi cur * (oddPrimes52.getD j 3 - 1)) (idxLogHi18 cur + logOddPrimes52Hi18.getD j 0) 0
        (cnt + 1, max maxLog (idxLogHi18 cur + logOddPrimes52Hi18.getD j 0),
          emitDivs (-1) (idxPhi cur * (oddPrimes52.getD j 3 - 1))
            (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs) tr) subs
      have hTM2 := ih_tl limitIdx cur divs ((treeNodesSubs (insert j cur) 0 subs).reverse ++ (-1, insert j cur) :: vis)
        st1.1 st1.2.1 st1.2.2 hlim hcur hdiv hchk.2 hTM1
      simpa [st1, List.reverse_cons, List.reverse_append, List.append_assoc] using hTM2
    · -- pair = (j, subs)
      intro j subs ih_subs limitIdx cur divs vis cnt maxLog tr hlim hcur hdiv hj hlen hchk hTM
      have hj_not : j ∉ cur := fun h => by have := (hcur j h).1; lia
      have hj52 : j < 52 := by lia
      have hcur52 : ∀ i ∈ cur, i < 52 := fun i hi => lt_of_lt_of_le (hcur i hi).2 hm
      have hdivOdd := divsExact_extend hcur52 hj52 hj_not hdiv
      have hphiOdd : idxPhi (insert j cur) = idxPhi cur * (oddPrimes52.getD j 3 - 1) := by
        unfold idxPhi; rw [Finset.prod_insert hj_not, mul_comm]
      have hlogOdd : idxLogHi18 (insert j cur) = idxLogHi18 cur + logOddPrimes52Hi18.getD j 0 := by
        unfold idxLogHi18; rw [Finset.sum_insert hj_not, add_comm]
      have hcurOdd : ∀ i ∈ insert j cur, 0 + subs.length ≤ i ∧ i < m := fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hc
        · exact ⟨by lia, by lia⟩
        · have := hcur i hc; exact ⟨by lia, this.2⟩
      have hTM1 := emitDivs_sound hm hTM (Or.inr rfl) (fun i hi => (hcurOdd i hi).2) hdivOdd
      rw [hphiOdd, hlogOdd] at hTM1
      have hTM2 := ih_subs 0 (insert j cur)
        (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs)
        ((-1, insert j cur) :: vis) (cnt + 1) (max maxLog (idxLogHi18 cur + logOddPrimes52Hi18.getD j 0))
        (emitDivs (-1) (idxPhi cur * (oddPrimes52.getD j 3 - 1))
          (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs) tr)
        (by lia) hcurOdd hdivOdd hchk hTM1
      simpa [hphiOdd, hlogOdd] using hTM2
    · -- subs = []
      intro k curOdd divsOdd vis cnt maxLog tr _ _ _ _ hTM
      simpa [visitTreeSubs, treeNodesSubs] using hTM
    · -- subs = sub :: rest
      intro sub rest ih_sub ih_rest k curOdd divsOdd vis cnt maxLog tr hkm hcurOdd hdivOdd hchk hTM
      simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hchk
      simp only [List.length_cons] at hkm hcurOdd
      have hk_not : k ∉ curOdd := fun h => by have := (hcurOdd k h).1; lia
      have hk52 : k < 52 := by lia
      have hcurOdd52 : ∀ i ∈ curOdd, i < 52 := fun i hi => lt_of_lt_of_le (hcurOdd i hi).2 hm
      have hdivEven := divsExact_extend hcurOdd52 hk52 hk_not hdivOdd
      have hphiEven : idxPhi (insert k curOdd) = idxPhi curOdd * (oddPrimes52.getD k 3 - 1) := by
        unfold idxPhi; rw [Finset.prod_insert hk_not, mul_comm]
      have hlogEven : idxLogHi18 (insert k curOdd) = idxLogHi18 curOdd + logOddPrimes52Hi18.getD k 0 := by
        unfold idxLogHi18; rw [Finset.sum_insert hk_not, add_comm]
      have hcurEven : ∀ i ∈ insert k curOdd, k ≤ i ∧ i < m := fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hc
        · exact ⟨le_rfl, by lia⟩
        · have := hcurOdd i hc; exact ⟨by lia, this.2⟩
      unfold visitTreeSubs treeNodesSubs
      have hTM1 := ih_sub k (insert k curOdd)
        (extendDivs k (oddPrimes52.getD k 3) (logOddPrimes52Hi18.getD k 0) divsOdd)
        vis cnt maxLog tr (by lia) hcurEven hdivEven hchk.1 hTM
      rw [hphiEven, hlogEven] at hTM1
      set st1 := visitTreeEven (extendDivs k (oddPrimes52.getD k 3) (logOddPrimes52Hi18.getD k 0) divsOdd)
        (idxPhi curOdd * (oddPrimes52.getD k 3 - 1)) (idxLogHi18 curOdd + logOddPrimes52Hi18.getD k 0)
        (cnt, maxLog, tr) sub
      have hTM2 := ih_rest (k + 1) curOdd divsOdd ((treeNodesEven (insert k curOdd) sub).reverse ++ vis)
        st1.1 st1.2.1 st1.2.2 (by lia) (fun i hi => by have := hcurOdd i hi; exact ⟨by lia, this.2⟩)
        hdivOdd hchk.2 hTM1
      simpa [st1, List.reverse_append, List.append_assoc] using hTM2
  -- Instantiate at root (`limitIdx = m`, `cur = ∅`, `vis = []`)!
  have hTM0 : TrieMatches m [] 0 0 .empty := ⟨rfl, trivial, fun _ h => by simp at h, fun _ => by simp [CondTrie.lookup]⟩
  have hres := hrec m ∅ [(0, 1, 0, 1)] [] 0 0 .empty le_rfl (fun _ h => by simp at h) divsExact_empty hwf hTM0
  simpa [idxPhi, idxLogHi18] using hres

/-- Exact prime-set tree coefficient `c ↦ ∑_{(s, u) ∈ treeNodesEven ∅ T, u.image ps = c} s / φ(∏ p ∈ c, p)`
    matching `FoldedHead.upperConductorCoeff` & `fullConductorSum`! -/
noncomputable def treePrimeCoeff (T : OddStoppingTree) (c : Finset ℕ) : ℝ :=
  ((treeNodesEven ∅ T).map fun sc =>
    if sc.2.image (fun i => oddPrimes52.getD i 3) = c then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum

/-- **Stopping-Tree 4-Moment & `maxLog18` Soundness (`computeTreeMoments18_sound`)**:
    for any `WellFormed m T` (`m ≤ 52`), `computeTreeMoments18 T = (aM, lA, pM, lP, maxLog)`
    simultaneously upper-bounds all 4 `FoldedHead.fullConductorSum` moments over `E = {p_0, ..., p_{m-1}}`
    AND `∑_{i ∈ c} Real.log p_i ≤ maxLog / 10^18` for every node `c` of `T`! -/
theorem computeTreeMoments18_sound {m : ℕ} (hm : m ≤ 52) (T : OddStoppingTree)
    (hwf : OddStoppingTree.WellFormed m T) :
    let ps : ℕ → ℕ := fun i => oddPrimes52.getD i 3
    let E : Finset ℕ := (Finset.range m).image ps
    let res := computeTreeMoments18 T
    0 ≤ res.1 ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧ 0 ≤ res.2.2.2.1 ∧ 0 ≤ res.2.2.2.2 ∧
    fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E)
      (fun u => ∏ p ∈ u, ((p : ℝ) - 1)) E ≤ (res.1 : ℝ) / (OrdS18 : ℝ) ∧
    fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E)
      (fun u => (∏ p ∈ u, ((p : ℝ) - 1)) * ∑ p ∈ u, Real.log (p : ℝ)) E ≤ (res.2.1 : ℝ) / (OrdS18 : ℝ) ∧
    fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E)
      (fun u => ∏ p ∈ u, ((p : ℝ) - 2)) E ≤ (res.2.2.1 : ℝ) / (OrdS18 : ℝ) ∧
    fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E)
      (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * ∑ p ∈ u, Real.log (p : ℝ)) E ≤ (res.2.2.2.1 : ℝ) / (OrdS18 : ℝ) ∧
    (∀ sc ∈ treeNodesEven ∅ T, ∑ i ∈ sc.2, Real.log (ps i : ℝ) ≤ (res.2.2.2.2 : ℝ) / (OrdS18 : ℝ)) := by
  intro ps E
  have hTM := visitTreeEven_sound hm T hwf
  set st := visitTreeEven [(0, 1, 0, 1)] 1 0 (0, 0, .empty) T
  set cnt := st.1
  set maxLog := st.2.1
  set tr := st.2.2
  rcases hTM with ⟨hcnt, htrv, hvis, hlk⟩
  have hps_inj : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, ps i = ps j → i = j := by
    intro i hi j hj heq
    by_contra hne
    exact oddPrimes52_getD_inj (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)
      (lt_of_lt_of_le (Finset.mem_range.mp hj) hm) hne heq
  -- Match `upperConductorCoeff (treePrimeCoeff T) E (u.image ps)` with `treeCondCoeff T u`!
  have hcond_eq : ∀ u ⊆ Finset.range m,
      upperConductorCoeff (treePrimeCoeff T) E (u.image ps) = treeCondCoeff T u := by
    intro u hu
    unfold upperConductorCoeff treePrimeCoeff treeCondCoeff
    have hswap : ∀ l : List (ℤ × Finset ℕ),
        (∀ sc ∈ l, ∀ i ∈ sc.2, i < m) →
        (∑ c ∈ E.powerset, if u.image ps ⊆ c then
          (l.map fun sc => if sc.2.image ps = c then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum else 0) =
        (l.map fun sc => if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons sc rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hsplit : (∑ c ∈ E.powerset, if u.image ps ⊆ c then
            (if sc.2.image ps = c then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0) +
            (rest.map fun x => if x.2.image ps = c then (x.1 : ℝ) / (idxPhi x.2 : ℝ) else 0).sum else 0) =
          (∑ c ∈ E.powerset, if u.image ps ⊆ c then
            if sc.2.image ps = c then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0 else 0) +
          (∑ c ∈ E.powerset, if u.image ps ⊆ c then
            (rest.map fun x => if x.2.image ps = c then (x.1 : ℝ) / (idxPhi x.2 : ℝ) else 0).sum else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        rw [hsplit, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        congr 1
        have hsc_sub : sc.2.image ps ∈ E.powerset := by
          rw [Finset.mem_powerset]
          exact Finset.image_subset_image fun i hi => Finset.mem_range.mpr (hl sc List.mem_cons_self i hi)
        rw [Finset.sum_eq_single (sc.2.image ps)]
        · have hiff : u.image ps ⊆ sc.2.image ps ↔ u ⊆ sc.2 := by
            constructor
            · intro hsub i hi
              have hmem := hsub (Finset.mem_image_of_mem ps hi)
              rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
              have hj_eq := hps_inj j (Finset.mem_range.mpr (hl sc List.mem_cons_self j hj))
                i (hu hi) hjeq
              rwa [← hj_eq]
            · exact Finset.image_subset_image
          simp [hiff]
        · intro c _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hsc_sub hnot
    exact hswap (treeNodesEven ∅ T) (fun sc hsc => (hvis sc (List.mem_reverse.mpr hsc)).2.1)
  -- Express `computeTreeMoments18 T` via `CondTrie.foldMoments_eq_sum` at `N = max (2 ^ tr.depth) (2 ^ 52)`
  set N := max (2 ^ tr.depth) (2 ^ 52)
  have hfm := CondTrie.foldMoments_eq_sum (cnt : ℤ) tr (0, 0, 0, 0) N htrv (le_max_left _ _)
  unfold computeTreeMoments18
  dsimp only
  change 0 ≤ (tr.foldMoments (cnt : ℤ) (0, 0, 0, 0)).1 ∧
    0 ≤ (tr.foldMoments (cnt : ℤ) (0, 0, 0, 0)).2.1 ∧
    0 ≤ (tr.foldMoments (cnt : ℤ) (0, 0, 0, 0)).2.2.1 ∧
    0 ≤ (tr.foldMoments (cnt : ℤ) (0, 0, 0, 0)).2.2.2 ∧
    0 ≤ maxLog ∧ _
  rw [hfm]
  simp only [zero_add]
  -- Nonnegativity of every trie entry contribution
  have hentry_nn : ∀ q,
      0 ≤ (match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).1) ∧
      0 ≤ (match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.1) ∧
      0 ≤ (match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.2.1) ∧
      0 ≤ (match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.2.2) := by
    intro q
    specialize hlk q
    cases htrq : tr.lookup q with
    | none => simp
    | some e =>
      rw [htrq] at hlk
      rcases e with ⟨val, lg, ph, pr⟩
      rcases hlk with ⟨u, hum, _, rfl, rfl, rfl, _, _⟩
      have hu52 : ∀ i ∈ u, i < 52 := fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hum hi)) hm
      have hlg_nn : 0 ≤ idxLogHi18 u := Finset.sum_nonneg fun i hi => (log_oddPrimes52_le (hu52 i hi)).1.le
      exact condEntryContrib_nonneg (Int.natCast_nonneg cnt) hlg_nn (idxPhi_pos hu52)
  have hmaxLog_nn : 0 ≤ maxLog := by
    -- Root `(1, ∅)` is in `treeNodesEven ∅ T`, and `idxLogHi18 ∅ = 0 ≤ maxLog`!
    have hroot : (1, ∅) ∈ (treeNodesEven ∅ T).reverse := by
      cases T with | evenNode acc => simp [treeNodesEven]
    have hle := (hvis (1, ∅) hroot).2.2
    simpa [idxLogHi18] using hle
  -- Real helpers for `idxPhi`, `idxPrim`, `idxLogHi18` on `u ⊆ range m`
  have hphi_eq : ∀ u ⊆ Finset.range m, (idxPhi u : ℝ) = ∏ p ∈ u.image ps, ((p : ℝ) - 1) := by
    intro u hu
    unfold idxPhi
    rw [Nat.cast_prod, Finset.prod_image (fun a ha b hb h => hps_inj a (hu ha) b (hu hb) h)]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h3 := (oddPrimes52_getD_prime_ge3 (lt_of_lt_of_le (Finset.mem_range.mp (hu hi)) hm)).2
    rw [Nat.cast_sub (by lia), Nat.cast_one]
  have hprim_eq : ∀ u ⊆ Finset.range m, (idxPrim u : ℝ) = ∏ p ∈ u.image ps, ((p : ℝ) - 2) := by
    intro u hu
    unfold idxPrim
    rw [Nat.cast_prod, Finset.prod_image (fun a ha b hb h => hps_inj a (hu ha) b (hu hb) h)]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h3 := (oddPrimes52_getD_prime_ge3 (lt_of_lt_of_le (Finset.mem_range.mp (hu hi)) hm)).2
    rw [Nat.cast_sub (by lia)]; push_cast; rfl
  have hlog_le : ∀ u ⊆ Finset.range m,
      (∑ p ∈ u.image ps, Real.log (p : ℝ)) ≤ (idxLogHi18 u : ℝ) / (OrdS18 : ℝ) := by
    intro u hu
    unfold idxLogHi18
    rw [Finset.sum_image (fun a ha b hb h => hps_inj a (hu ha) b (hu hb) h),
      Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun i hi =>
      (log_oddPrimes52_le (lt_of_lt_of_le (Finset.mem_range.mp (hu hi)) hm)).2
  -- Generic bijection lemma: `fullConductorSum ... E = ∑ u ∈ (range m).powerset, F u`, bounded by `∑ q ∈ range N, G q`!
  have hfull_eq : ∀ w : Finset ℕ → ℝ,
      fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E) w E =
      ∑ u ∈ (Finset.range m).powerset, w (u.image ps) * |treeCondCoeff T u| := by
    intro w
    unfold fullConductorSum
    symm
    refine Finset.sum_nbij (fun u => u.image ps) ?_ ?_ ?_ ?_
    · intro u hu; exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hu))
    · intro u1 hu1 u2 hu2 heq
      dsimp only at heq
      ext i
      constructor
      · intro hi
        have hmem : ps i ∈ u2.image ps := heq ▸ Finset.mem_image_of_mem ps hi
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
        have := hps_inj j (Finset.mem_powerset.mp hu2 hj) i (Finset.mem_powerset.mp hu1 hi) hjeq
        rwa [← this]
      · intro hi
        have hmem : ps i ∈ u1.image ps := heq.symm ▸ Finset.mem_image_of_mem ps hi
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
        have := hps_inj j (Finset.mem_powerset.mp hu1 hj) i (Finset.mem_powerset.mp hu2 hi) hjeq
        rwa [← this]
    · intro c hc
      have hcE : c ⊆ E := Finset.mem_powerset.mp (Finset.mem_coe.mp hc)
      refine ⟨(Finset.range m).filter (fun i => ps i ∈ c),
        Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), ?_⟩
      ext p
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨_, hip⟩, rfl⟩; exact hip
      · intro hp
        rcases Finset.mem_image.mp (hcE hp) with ⟨i, hi, rfl⟩
        exact ⟨i, ⟨hi, hp⟩, rfl⟩
    · intro u hu
      rw [hcond_eq u (Finset.mem_powerset.mp hu)]
  -- Sum over `u ∈ (range m).powerset` ≤ sum over `q ∈ range N` via injective `idxMask`!
  have hsum_via_mask : ∀ (F : Finset ℕ → ℝ) (G : ℕ → ℤ),
      (∀ q, 0 ≤ G q) →
      (∀ u ⊆ Finset.range m, F u ≤ (G (idxMask u) : ℝ) / (OrdS18 : ℝ)) →
      (∑ u ∈ (Finset.range m).powerset, F u) ≤ ((∑ q ∈ Finset.range N, G q : ℤ) : ℝ) / (OrdS18 : ℝ) := by
    intro F G hGnn hFG
    rw [Int.cast_sum, Finset.sum_div]
    calc (∑ u ∈ (Finset.range m).powerset, F u)
        ≤ ∑ u ∈ (Finset.range m).powerset, (G (idxMask u) : ℝ) / (OrdS18 : ℝ) :=
          Finset.sum_le_sum fun u hu => hFG u (Finset.mem_powerset.mp hu)
      _ = ∑ q ∈ (Finset.range m).powerset.image idxMask, (G q : ℝ) / (OrdS18 : ℝ) := by
          symm
          refine Finset.sum_image fun u1 hu1 u2 hu2 heq =>
            idxMask_inj
              (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_powerset.mp hu1 hi)) hm)
              (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_powerset.mp hu2 hi)) hm) heq
      _ ≤ ∑ q ∈ Finset.range N, (G q : ℝ) / (OrdS18 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ =>
            div_nonneg (by exact_mod_cast hGnn q) S18_real_pos.le
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
          exact Finset.mem_range.mpr (lt_of_lt_of_le
            (idxMask_lt_pow52 (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_powerset.mp hu hi)) hm))
            (le_max_right _ _))
  -- Pointwise bound on `u ⊆ range m` for all 4 moments!
  have hpoint4 : ∀ u ⊆ Finset.range m,
      let q := idxMask u
      (∏ p ∈ u.image ps, ((p : ℝ) - 1)) * |treeCondCoeff T u| ≤
        ((match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).1 : ℤ) : ℝ) / (OrdS18 : ℝ) ∧
      ((∏ p ∈ u.image ps, ((p : ℝ) - 1)) * ∑ p ∈ u.image ps, Real.log (p : ℝ)) * |treeCondCoeff T u| ≤
        ((match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.1 : ℤ) : ℝ) / (OrdS18 : ℝ) ∧
      (∏ p ∈ u.image ps, ((p : ℝ) - 2)) * |treeCondCoeff T u| ≤
        ((match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.2.1 : ℤ) : ℝ) / (OrdS18 : ℝ) ∧
      ((∏ p ∈ u.image ps, ((p : ℝ) - 2)) * ∑ p ∈ u.image ps, Real.log (p : ℝ)) * |treeCondCoeff T u| ≤
        ((match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.2.2 : ℤ) : ℝ) / (OrdS18 : ℝ) := by
    intro u hu
    set q := idxMask u
    have hsum_rev : ((treeNodesEven ∅ T).reverse.map fun sc =>
          if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum = treeCondCoeff T u := by
      unfold treeCondCoeff; rw [List.map_reverse, List.sum_reverse]
    specialize hlk q
    cases htrq : tr.lookup q with
    | none =>
      rw [htrq] at hlk
      have hzero : treeCondCoeff T u = 0 := by
        rw [← hsum_rev]
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨sc, hsc, rfl⟩
        simp [hlk u hu rfl sc hsc]
      simp [hzero, htrq]
    | some e =>
      rw [htrq] at hlk
      rcases e with ⟨val, lg, ph, pr⟩
      rcases hlk with ⟨u', hu'_m, hmu', rfl, rfl, rfl, hlo, hhi⟩
      have hu_eq : u' = u := idxMask_inj
        (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hu'_m hi)) hm)
        (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hu hi)) hm) hmu'
      rcases hu_eq.symm with rfl
      rw [hsum_rev] at hlo hhi
      rw [← hcnt] at hhi
      have hu52 : ∀ i ∈ u, i < 52 := fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hu hi)) hm
      have hphi_pos : 0 < idxPhi u := idxPhi_pos hu52
      have hphi_Z : (0 : ℤ) < (idxPhi u : ℤ) := Int.natCast_pos.mpr hphi_pos
      have hphi_R : (0 : ℝ) < (idxPhi u : ℝ) := Nat.cast_pos.mpr hphi_pos
      set up : ℤ := max (-val) (val + (cnt : ℤ))
      set w : ℤ := ceilDiv (up * (idxPrim u : ℤ)) (idxPhi u : ℤ)
      have hup_bd : (idxPhi u : ℝ) * |treeCondCoeff T u| ≤ (up : ℝ) / (OrdS18 : ℝ) := by
        rw [le_div_iff₀ S18_real_pos]
        have habs : |(OrdS18 : ℝ) * (idxPhi u : ℝ) * treeCondCoeff T u| ≤ (up : ℝ) := by
          rw [abs_le]
          constructor
          · have h1 : (-val : ℤ) ≤ up := le_max_left _ _
            have h1R : -(val : ℝ) ≤ (up : ℝ) := by exact_mod_cast h1
            linarith
          · have h2 : val + (cnt : ℤ) ≤ up := le_max_right _ _
            have h2R : (val : ℝ) + (cnt : ℝ) ≤ (up : ℝ) := by exact_mod_cast h2
            linarith
        rw [abs_mul, abs_mul, abs_of_pos S18_real_pos, abs_of_pos hphi_R] at habs
        linarith
      have hup_nn : 0 ≤ (up : ℝ) := by
        have := mul_nonneg hphi_R.le (abs_nonneg (treeCondCoeff T u))
        have := le_trans this hup_bd
        exact (div_nonneg_iff.mp this).resolve_right (fun h => by linarith [S18_real_pos, h.2]) |>.1
      have hlog_nn : 0 ≤ ∑ p ∈ u.image ps, Real.log (p : ℝ) :=
        Finset.sum_nonneg fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
          exact Real.log_nonneg (by exact_mod_cast (oddPrimes52_getD_prime_ge3 (hu52 i hi)).1.one_lt.le)
      have hlog_bd := hlog_le u hu
      have hw_bd : (idxPrim u : ℝ) * |treeCondCoeff T u| ≤ (w : ℝ) / (OrdS18 : ℝ) := by
        have hcd : (up : ℝ) * (idxPrim u : ℝ) / (idxPhi u : ℝ) ≤ (w : ℝ) := by
          rw [div_le_iff₀ hphi_R]; exact_mod_cast self_le_ceilDiv_mul (up * (idxPrim u : ℤ)) hphi_Z
        have hrew : (idxPrim u : ℝ) * |treeCondCoeff T u| =
            ((idxPhi u : ℝ) * |treeCondCoeff T u|) * ((idxPrim u : ℝ) / (idxPhi u : ℝ)) := by
          field_simp [hphi_R.ne']
        rw [hrew]
        calc ((idxPhi u : ℝ) * |treeCondCoeff T u|) * ((idxPrim u : ℝ) / (idxPhi u : ℝ))
            ≤ ((up : ℝ) / (OrdS18 : ℝ)) * ((idxPrim u : ℝ) / (idxPhi u : ℝ)) :=
              mul_le_mul_of_nonneg_right hup_bd (div_nonneg (Nat.cast_nonneg _) hphi_R.le)
          _ = ((up : ℝ) * (idxPrim u : ℝ) / (idxPhi u : ℝ)) / (OrdS18 : ℝ) := by ring
          _ ≤ (w : ℝ) / (OrdS18 : ℝ) := div_le_div_of_nonneg_right hcd S18_real_pos.le
      have hw_nn : 0 ≤ (w : ℝ) := by
        have := le_trans (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hw_bd
        exact (div_nonneg_iff.mp this).resolve_right (fun h => by linarith [S18_real_pos, h.2]) |>.1
      have hcd_lA : ((up : ℝ) * (idxLogHi18 u : ℝ)) / (OrdS18 : ℝ) ≤ (ceilDiv (up * idxLogHi18 u) OrdS18 : ℝ) := by
        rw [div_le_iff₀ S18_real_pos]; exact_mod_cast self_le_ceilDiv_mul (up * idxLogHi18 u) S18_pos
      have hcd_lP : ((w : ℝ) * (idxLogHi18 u : ℝ)) / (OrdS18 : ℝ) ≤ (ceilDiv (w * idxLogHi18 u) OrdS18 : ℝ) := by
        rw [div_le_iff₀ S18_real_pos]; exact_mod_cast self_le_ceilDiv_mul (w * idxLogHi18 u) S18_pos
      simp only [htrq, condEntryContrib]
      rw [← hphi_eq u hu, ← hprim_eq u hu]
      refine ⟨hup_bd, ?_, hw_bd, ?_⟩
      · calc ((idxPhi u : ℝ) * ∑ p ∈ u.image ps, Real.log (p : ℝ)) * |treeCondCoeff T u|
            = ((idxPhi u : ℝ) * |treeCondCoeff T u|) * (∑ p ∈ u.image ps, Real.log (p : ℝ)) := by ring
          _ ≤ ((up : ℝ) / (OrdS18 : ℝ)) * ((idxLogHi18 u : ℝ) / (OrdS18 : ℝ)) :=
              mul_le_mul hup_bd hlog_bd hlog_nn (div_nonneg hup_nn S18_real_pos.le)
          _ = (((up : ℝ) * (idxLogHi18 u : ℝ)) / (OrdS18 : ℝ)) / (OrdS18 : ℝ) := by ring
          _ ≤ (ceilDiv (up * idxLogHi18 u) OrdS18 : ℝ) / (OrdS18 : ℝ) :=
              div_le_div_of_nonneg_right hcd_lA S18_real_pos.le
      · calc ((idxPrim u : ℝ) * ∑ p ∈ u.image ps, Real.log (p : ℝ)) * |treeCondCoeff T u|
            = ((idxPrim u : ℝ) * |treeCondCoeff T u|) * (∑ p ∈ u.image ps, Real.log (p : ℝ)) := by ring
          _ ≤ ((w : ℝ) / (OrdS18 : ℝ)) * ((idxLogHi18 u : ℝ) / (OrdS18 : ℝ)) :=
              mul_le_mul hw_bd hlog_bd hlog_nn (div_nonneg hw_nn S18_real_pos.le)
          _ = (((w : ℝ) * (idxLogHi18 u : ℝ)) / (OrdS18 : ℝ)) / (OrdS18 : ℝ) := by ring
          _ ≤ (ceilDiv (w * idxLogHi18 u) OrdS18 : ℝ) / (OrdS18 : ℝ) :=
              div_le_div_of_nonneg_right hcd_lP S18_real_pos.le
  refine ⟨Finset.sum_nonneg fun q _ => (hentry_nn q).1,
    Finset.sum_nonneg fun q _ => (hentry_nn q).2.1,
    Finset.sum_nonneg fun q _ => (hentry_nn q).2.2.1,
    Finset.sum_nonneg fun q _ => (hentry_nn q).2.2.2,
    hmaxLog_nn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfull_eq]
    exact hsum_via_mask _ _ (fun q => (hentry_nn q).1) (fun u hu => (hpoint4 u hu).1)
  · rw [hfull_eq]
    exact hsum_via_mask _ _ (fun q => (hentry_nn q).2.1) (fun u hu => (hpoint4 u hu).2.1)
  · rw [hfull_eq]
    exact hsum_via_mask _ _ (fun q => (hentry_nn q).2.2.1) (fun u hu => (hpoint4 u hu).2.2.1)
  · rw [hfull_eq]
    exact hsum_via_mask _ _ (fun q => (hentry_nn q).2.2.2) (fun u hu => (hpoint4 u hu).2.2.2)
  · intro sc hsc
    obtain ⟨_, hsci, hlog_le_max⟩ := hvis sc (List.mem_reverse.mpr hsc)
    have h1 : (∑ i ∈ sc.2, Real.log (ps i : ℝ)) ≤ (idxLogHi18 sc.2 : ℝ) / (OrdS18 : ℝ) := by
      unfold idxLogHi18; rw [Int.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun i hi => (log_oddPrimes52_le (lt_of_lt_of_le (hsci i hi) hm)).2
    have h2 : (idxLogHi18 sc.2 : ℝ) / (OrdS18 : ℝ) ≤ (maxLog : ℝ) / (OrdS18 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlog_le_max) S18_real_pos.le
    exact h1.trans h2

/-- Complete soundness of `checkTreeMetaEntry e tm = true`! -/
theorem checkTreeMetaEntry_sound {e : TreeCertEntry} {tm : TreeMetaEntry}
    (h : checkTreeMetaEntry e tm = true) :
    let ps : ℕ → ℕ := fun i => oddPrimes52.getD i 3
    let E : Finset ℕ := (Finset.range tm.numPrimes).image ps
    tm.numPrimes = e.numPrimes ∧
    tm.wCap = e.wCap ∧
    tm.numPrimes ≤ 52 ∧
    1 ≤ tm.wCap ∧
    OddStoppingTree.WellFormed tm.numPrimes e.tree ∧
    OddStoppingTree.treeExactMaxWeight tm.numPrimes e.tree ≤ tm.wCap ∧
    OddStoppingTree.normalizedTreeGap (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes e.tree ≤
      (tm.gapHi : ℝ) / (SCALE : ℝ) ∧
    SciHi.MemUpper
      (fullConductorSum (upperConductorCoeff (treePrimeCoeff e.tree) E)
        (fun u => ∏ p ∈ u, ((p : ℝ) - 1)) E) tm.absMass ∧
    SciHi.MemUpper
      (fullConductorSum (upperConductorCoeff (treePrimeCoeff e.tree) E)
        (fun u => (∏ p ∈ u, ((p : ℝ) - 1)) * ∑ p ∈ u, Real.log (p : ℝ)) E) tm.logAbs ∧
    SciHi.MemUpper
      (fullConductorSum (upperConductorCoeff (treePrimeCoeff e.tree) E)
        (fun u => ∏ p ∈ u, ((p : ℝ) - 2)) E) tm.primMass ∧
    SciHi.MemUpper
      (fullConductorSum (upperConductorCoeff (treePrimeCoeff e.tree) E)
        (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * ∑ p ∈ u, Real.log (p : ℝ)) E) tm.logPrim ∧
    (∀ sc ∈ treeNodesEven ∅ e.tree,
      ∑ i ∈ sc.2, Real.log (ps i : ℝ) ≤ ((computeTreeMoments18 e.tree).2.2.2.2 : ℝ) / (OrdS18 : ℝ)) := by
  unfold checkTreeMetaEntry checkTreeGapOnly at h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, bleInt_eq, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨hnp, hwcap, hm52, hw1, hwf, hmaxw, _, _, _, _, _, hgap, haM, hlA, hpM, hlP⟩
  have hwf' : OddStoppingTree.WellFormed tm.numPrimes e.tree := hnp ▸ hwf
  have hm52' : tm.numPrimes ≤ 52 := hnp ▸ hm52
  obtain ⟨_, hgap18⟩ := treeGap18_sound hm52' e.tree hwf'
  obtain ⟨h0a, h0la, h0p, h0lp, _, haM_bd, hlA_bd, hpM_bd, hlP_bd, hmaxL⟩ :=
    computeTreeMoments18_sound hm52' e.tree hwf'
  have hgap_scale : (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree : ℝ) / (OrdS18 : ℝ) ≤
      (tm.gapHi : ℝ) / (SCALE : ℝ) := by
    have hcd : (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree : ℝ) ≤
        (ceilDiv (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree) S18_TO_10 : ℝ) * (S18_TO_10 : ℝ) := by
      exact_mod_cast self_le_ceilDiv_mul _ S18_TO_10_pos
    have hgap' : ceilDiv (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree) S18_TO_10 ≤ tm.gapHi :=
      hnp ▸ hgap
    have hleR : (ceilDiv (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree) S18_TO_10 : ℝ) ≤
        (tm.gapHi : ℝ) := by exact_mod_cast hgap'
    have hmul : (OrdS18 : ℝ) = (SCALE : ℝ) * (S18_TO_10 : ℝ) := by exact_mod_cast S18_eq_SCALE_mul
    have hs10_pos : (0 : ℝ) < (S18_TO_10 : ℝ) := by exact_mod_cast S18_TO_10_pos
    have hstep := mul_le_mul_of_nonneg_right hleR hs10_pos.le
    rw [hmul, div_le_div_iff₀ (mul_pos SCALE_real_pos hs10_pos) SCALE_real_pos]
    have hfin : (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree : ℝ) ≤
        (tm.gapHi : ℝ) * (S18_TO_10 : ℝ) := hcd.trans hstep
    have hfin2 := mul_le_mul_of_nonneg_right hfin SCALE_real_pos.le
    linarith
  obtain ⟨hb_a, hv_a⟩ := leS18SciHi_sound haM h0a
  obtain ⟨hb_la, hv_la⟩ := leS18SciHi_sound hlA h0la
  obtain ⟨hb_p, hv_p⟩ := leS18SciHi_sound hpM h0p
  obtain ⟨hb_lp, hv_lp⟩ := leS18SciHi_sound hlP h0lp
  refine ⟨hnp, hwcap, hm52', by lia, hwf', by rw [hnp, hwcap]; exact hmaxw,
    hgap18.trans hgap_scale,
    ⟨hb_a, haM_bd.trans hv_a⟩, ⟨hb_la, hlA_bd.trans hv_la⟩,
    ⟨hb_p, hpM_bd.trans hv_p⟩, ⟨hb_lp, hlP_bd.trans hv_lp⟩, hmaxL⟩

theorem checkTreeMetaTab_get {entries : List TreeCertEntry} {tab : TreeMetaTab}
    (h : checkTreeMetaTab entries tab = true) {idx : ℕ} (hidx : idx < entries.length) :
    ∃ tm : TreeMetaEntry, tab.get idx = some tm ∧ checkTreeMetaEntry entries[idx] tm = true := by
  have haux : ∀ (base : ℕ) (es : List TreeCertEntry),
      checkTreeMetaAux tab base es = true →
      ∀ (k : ℕ) (hk : k < es.length),
        ∃ tm : TreeMetaEntry, tab.get (base + k) = some tm ∧ checkTreeMetaEntry es[k] tm = true := by
    intro base es
    induction es generalizing base with
    | nil => intro _ k hk; simp at hk
    | cons e rest ih =>
      intro hc k hk
      unfold checkTreeMetaAux at hc
      simp only [Bool.and_eq_true] at hc
      cases k with
      | zero =>
        cases hg : tab.get base with
        | none => simp [hg] at hc
        | some tm =>
          simp only [hg] at hc
          exact ⟨tm, by simp, hc.1⟩
      | succ k' =>
        have hrec := ih (base + 1) hc.2 k' (Nat.lt_of_succ_lt_succ hk)
        have hadd : base + 1 + k' = base + (k' + 1) := by lia
        rwa [hadd] at hrec
  simpa using haux 0 entries h idx hidx

end BuchstabSwitchingK2.FiniteSlabs


