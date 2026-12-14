import Conjectures.Erdos.P838.PosetShiftEntropy

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset.DenseTest

variable {α : Type*} {s : Finset α} {π u v : α → ℝ} {m : ℕ}
variable (D : DenseTest s π u v m)

private def probMove (M R : ℕ) (g : SlotGroup) (i j : α) : ℝ := D.retainedMass g M R i j / D.groupMass g i

private def shiftKernel (M R : ℕ) : ShiftWeights s := fun C i j =>
  let g := slotGroup s π u v m C i.val
  j.elim (1 - ∑ x ∈ s, D.probMove M R g i.val x) (D.probMove M R g i.val)

private theorem probMove_row_le (hu : Set.InjOn u (s : Set α)) (M R : ℕ) (g : SlotGroup) (i : ↥s) :
    ∑ j ∈ s, D.probMove M R g i.val j ≤ 1 := by
  unfold probMove
  rw [← Finset.sum_div]
  rcases (D.groupMass_nonneg g i.property).eq_or_lt with h | h
  · simp [← h]
  · exact (div_le_one h).2 (D.retainedMass_row_le hu g M R i.property)

private theorem shiftKernel_nonneg (hu : Set.InjOn u (s : Set α)) (M R : ℕ)
    (C : Finset α) (i : ↥s) (j : Option α) : 0 ≤ D.shiftKernel M R C i j := by
  cases j with
  | none => exact sub_nonneg.mpr (D.probMove_row_le hu M R _ i)
  | some j => exact div_nonneg (D.retainedMass_nonneg _ M R _ _) (D.groupMass_nonneg _ i.property)

private theorem shiftKernel_total (M R : ℕ) (C : Finset α) (i : ↥s) : ∑ j ∈ s.insertNone, D.shiftKernel M R C i j = 1 := by
  rw [Finset.sum_insertNone]
  unfold shiftKernel
  simp only [Option.elim]
  ring

private theorem probMove_cancel (hu : Set.InjOn u (s : Set α)) (M R : ℕ) (g : SlotGroup)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) : D.groupMass g i * D.probMove M R g i j = D.retainedMass g M R i j := by
  rcases (D.groupMass_nonneg g hi).eq_or_lt with h | h
  · have h' := (Finset.single_le_sum (s := s) (fun k _ => D.retainedMass_nonneg g M R i k) hj).trans
      (D.retainedMass_row_le hu g M R hi)
    rw [← h] at h'
    have h'' := le_antisymm h' (D.retainedMass_nonneg g M R i j)
    rw [← h, zero_mul, h'']
  · unfold probMove
    field_simp [h.ne']

private theorem group_decompose {H : ℕ}
    (hLabel : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H)
    (hRev : ∀ C ∈ chains s (reversal u v), C.card ≤ H) (F : SlotGroup → α → ℝ) :
    (∑ C ∈ D.shiftChains, D.labelChain C * ∑ i ∈ C, D.labelWeight i * F (slotGroup s π u v m C i) i) =
      ∑ g ∈ groups H, ∑ i ∈ s, D.groupMass g i * F g i := by
  have he : (∑ C ∈ D.shiftChains, D.labelChain C * ∑ i ∈ C, D.labelWeight i * F (slotGroup s π u v m C i) i) =
      ∑ C ∈ chains s (labelOrder s π u v m), D.labelChain C * ∑ i ∈ C, D.labelWeight i * F (slotGroup s π u v m C i) i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun C hC hn => ?_
    have hz : D.labelChain C = 0 := le_antisymm (le_of_not_gt fun hp => hn (Finset.mem_filter.mpr ⟨hC, hp⟩))
      (D.labelLaw.nonneg C hC)
    rw [hz, zero_mul]
  rw [he]
  unfold groupMass
  simp only [Finset.sum_mul]
  calc
    _ = ∑ C ∈ chains s (labelOrder s π u v m), ∑ i ∈ s,
        if i ∈ C then D.labelChain C * (D.labelWeight i * F (slotGroup s π u v m C i) i) else 0 := by
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [← Finset.sum_filter]
      have he : s.filter (fun i => i ∈ C) = C := Finset.filter_mem_eq_of_subset (mem_chains.mp hC).1
      rw [he, Finset.mul_sum]
    _ = ∑ C ∈ chains s (labelOrder s π u v m), ∑ i ∈ s, ∑ g ∈ groups H,
        (if i ∈ C ∧ slotGroup s π u v m C i = g then D.labelChain C * D.labelWeight i else 0) * F g i := by
      refine Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun i hi => ?_
      by_cases h : i ∈ C
      · have hgroup := slotGroup_mem hLabel hRev hC h
        simp only [h, true_and, ite_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left hgroup, ite_true, mul_assoc]
      · simp [h]
    _ = _ := by
      conv_lhs =>
        arg 2
        ext C
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g hg => Finset.sum_comm

private theorem shift_mean_kernel {H M R : ℕ}
    (hLabel : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H)
    (hRev : ∀ C ∈ chains s (reversal u v), C.card ≤ H)
    (hu : Set.InjOn u (s : Set α)) (F : α → ℝ) : D.shiftMean (D.shiftKernel M R) (D.shiftedTerm F) =
      ∑ g ∈ groups H, ∑ i ∈ s, ∑ j ∈ s, D.retainedMass g M R i j * F j := by
  have h := D.shiftMean_expectation (D.shiftKernel M R) (fun C _ i => D.shiftKernel_total M R C i) F
  rw [h]
  let f : SlotGroup → α → ℝ := fun g i => ∑ j ∈ s, D.probMove M R g i j * F j
  have he := D.group_decompose hLabel hRev f
  calc
    _ = ∑ C ∈ D.shiftChains, D.labelChain C * ∑ i ∈ C, D.labelWeight i * f (slotGroup s π u v m C i) i := by
      refine Finset.sum_congr rfl fun C hC => ?_
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hs := (mem_chains.mp (Finset.mem_filter.mp hC).1).1 hi
      simp only [dite_eq_left hs, f, shiftKernel, Option.elim]
    _ = _ := he
    _ = _ := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i hi => ?_
      unfold f
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_assoc, D.probMove_cancel hu M R g hi hj]

private theorem shift_mean_kernel_dom {H M R : ℕ}
    (hLabel : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H)
    (hRev : ∀ C ∈ chains s (reversal u v), C.card ≤ H)
    (hu : Set.InjOn u (s : Set α)) (F : α → ℝ) (hF : ∀ i ∈ s, 0 ≤ F i) :
    D.shiftMean (D.shiftKernel M R) (D.shiftedTerm F) ≤ ∑ i ∈ s, π i * F i := by
  rw [D.shift_mean_kernel hLabel hRev hu F]
  calc
    _ = ∑ j ∈ s, (∑ g ∈ groups H, ∑ i ∈ s, D.retainedMass g M R i j) * F j := by
      simp only [Finset.sum_mul]
      conv_lhs =>
        arg 2
        ext g
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hF j hj)
      rw [← D.sum_groupMass hLabel hRev hj]
      exact Finset.sum_le_sum fun g _ => D.retainedMass_col_le hu g M R hj

private theorem shiftAmount_upper {R H k : ℕ} (hm : 0 < m) (hR : 0 < R) (hk : k ≤ H) :
    shiftAmount (m * R ^ (H + 1)) R k ≤ 1 / ((m : ℝ) * R) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hpow : (R : ℝ)^k ≤ (R : ℝ)^H := pow_le_pow_right₀ hR₁ hk
  unfold shiftAmount
  push_cast
  refine (div_le_div_of_nonneg_right hpow (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp [hm'.ne', hR'.ne']

private theorem shift_mean_failure_bound {H R : ℕ} (hm : 0 < m) (hR : 0 < R)
    (hπ : IsLaw s π) (hu : Set.InjOn u (s : Set α)) (hv : Set.InjOn v (s : Set α))
    (hLabel : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H)
    (hRev : ∀ C ∈ chains s (reversal u v), C.card ≤ H) :
    D.shiftMean (D.shiftKernel (m * R ^ (H + 1)) R) D.shiftFailure ≤ 11 * (H : ℝ)^2 / R := by
  let M := m * R ^ (H + 1)
  have hM : 0 < M := Nat.mul_pos hm (Nat.pow_pos hR)
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [D.shiftMean_failure_eq _ (fun C _ i => D.shiftKernel_total M R C i), D.shift_mean_kernel hLabel hRev hu]
  simp only [mul_one]
  have ht : (∑ g ∈ groups H, ∑ i ∈ s, D.groupMass g i) = 1 := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl (fun i hi => D.sum_groupMass hLabel hRev hi)).trans hπ.total
  rw [← ht, ← Finset.sum_sub_distrib]
  have hpoint (g : SlotGroup) (hg : g ∈ groups H) :
      (∑ i ∈ s, D.groupMass g i) - (∑ i ∈ s, ∑ j ∈ s, D.retainedMass g M R i j) ≤ 11 / (R : ℝ) := by
    refine (D.group_loss_le hπ hu hv hm hM hR g).trans ?_
    have hk := (Finset.mem_Icc.mp (Finset.mem_product.mp hg).1).2
    have hd := shiftAmount_upper hm hR hk
    have hleft := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1 + 2 * (m : ℝ) by positivity)
    have hright : (1 + 2 * (m : ℝ)) * (1 / ((m : ℝ) * R)) ≤ 3 / (R : ℝ) := by
      field_simp [hm'.ne', hR'.ne']
      linarith
    change (1 + 2 * (m : ℝ)) * shiftAmount M R g.1 + 8 / (R : ℝ) ≤ _
    have he : shiftAmount M R g.1 = shiftAmount (m * R ^ (H + 1)) R g.1 := rfl
    rw [he]
    calc
      _ ≤ 3 / (R : ℝ) + 8 / (R : ℝ) := add_le_add (hleft.trans hright) le_rfl
      _ = _ := by ring
  calc
    _ ≤ ∑ g ∈ groups H, 11 / (R : ℝ) := Finset.sum_le_sum hpoint
    _ = _ := by
      simp [groups, Finset.card_product, Nat.card_Icc, Finset.sum_const, nsmul_eq_mul]
      ring

private theorem shift_kernel_good {H R : ℕ} (hm : 0 < m) (hR : 4 ≤ R)
    (hπ : IsLaw s π) (hu : Set.InjOn u (s : Set α)) (hv : Set.InjOn v (s : Set α))
    (hδ : ∀ i ∈ s, π i ≤ 1 / ((m * R ^ (H + 1) : ℕ) : ℝ))
    {C : Finset α} (hC : C ∈ D.shiftChains) {f : ShiftChoices s} (hf : f ∈ shiftChoices s)
    (h : 0 < D.shiftSampleWeight (D.shiftKernel (m * R ^ (H + 1)) R) C f)
    {i j : α} (hi : i ∈ kept C f) (hj : j ∈ kept C f) (hne : i ≠ j) :
    cellOrder ((shiftSample s f i).elim (0, 0) (cellAt s π u v (m * R ^ (H + 1))))
      ((shiftSample s f j).elim (0, 0) (cellAt s π u v (m * R ^ (H + 1)))) ∨
    cellOrder ((shiftSample s f j).elim (0, 0) (cellAt s π u v (m * R ^ (H + 1))))
      ((shiftSample s f i).elim (0, 0) (cellAt s π u v (m * R ^ (H + 1)))) := by
  let M := m * R ^ (H + 1)
  let d := shiftAmount M R
  let U := midrank s π u
  let V := midrank s π v
  let x : α → ℝ := fun k => (shiftSample s f k).elim 0 U
  let y : α → ℝ := fun k => (shiftSample s f k).elim 0 V
  let G := kept C f
  have hR' : 0 < R := by omega
  have hM : 0 < M := Nat.mul_pos hm (Nat.pow_pos hR')
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hR₄ : (4 : ℝ) ≤ R := by exact_mod_cast hR
  have hR₁ : (1 : ℝ) ≤ R := by linarith
  have hC' := (Finset.mem_filter.mp hC).1
  have hsub := (mem_chains.mp hC').1
  have hgsub : G ⊆ C := Finset.filter_subset _ _
  have post (k : α) (hk : k ∈ G) : ∃ l ∈ s, shiftSample s f k = some l ∧
      0 < D.retainedMass (slotGroup s π u v m C k) M R k l := by
    have hex := (Finset.mem_filter.mp hk).2
    let K : ↥s := ⟨k, hsub (hgsub hk)⟩
    have he : shiftSample s f k = f K := shiftSample_eq f K
    cases hl : f K with
    | none => simp [he, hl] at hex
    | some l =>
      have hgood := D.shiftSampleWeight_pos_arg (D.shiftKernel M R) h hC
        (fun i j _ => D.shiftKernel_nonneg hu M R C i j) hf K
      rw [hl] at hgood
      change 0 < D.retainedMass (slotGroup s π u v m C k) M R k l /
        D.groupMass (slotGroup s π u v m C k) k at hgood
      have hm := (Fintype.mem_piFinset.mp hf) K
      rw [hl] at hm
      have hnum := (div_pos_iff.mp hgood).elim And.left
        (fun hh => False.elim ((not_lt_of_ge (D.groupMass_nonneg _ K.property)) hh.2))
      exact ⟨l, Finset.some_mem_insertNone.mp hm, he.trans hl, hnum⟩
  have hpos (k : α) (hk : k ∈ G) : 0 ≤ x k ∧ 0 ≤ y k := by
    obtain ⟨l, hl, he, _⟩ := post k hk
    exact ⟨by simpa [x, U, he] using (midrank_pos_lt_one hπ u hl).1.le,
      by simpa [y, V, he] using (midrank_pos_lt_one hπ v hl).1.le⟩
  have hkeep (k : α) (hk : k ∈ G) : gridBin m (x k) = gridBin m (U k) ∧ gridBin m (y k) = gridBin m (V k) := by
    obtain ⟨l, hl, he, hq⟩ := post k hk
    have hold := (D.retainedMass_pos_props hq).2.2.1.1
    exact ⟨by simpa only [x, U, he, Option.elim, cellAt, cell] using (congrArg Prod.fst hold).symm,
      by simpa only [y, V, he, Option.elim, cellAt, cell] using (congrArg Prod.snd hold).symm⟩
  have hmove (k : α) (hk : k ∈ G) :
      (d (shiftRank C m U V k) - 1 / (M : ℝ) ≤ x k - U k ∧ x k - U k ≤ (R : ℝ) * d (shiftRank C m U V k) / 4) ∧
      (d (shiftRank C m U V k) - 1 / (M : ℝ) ≤ y k - V k ∧ y k - V k ≤ (R : ℝ) * d (shiftRank C m U V k) / 4) := by
    obtain ⟨l, hl, he, hq⟩ := post k hk
    have hmin := D.retainedMass_move_ge hπ hu hv hδ hq
    have hmax := (D.retainedMass_pos_props hq).2.2.1.2
    simp only [x, y, he, Option.elim]
    exact ⟨⟨hmin.1, hmax.1⟩, ⟨hmin.2, hmax.2⟩⟩
  have hinc (k l : ℕ) (hkl : k < l) : (R : ℝ) * d k ≤ d l := by
    have hpow : (R : ℝ)^(k + 1) ≤ (R : ℝ)^l := pow_le_pow_right₀ hR₁ (Nat.succ_le_iff.mpr hkl)
    unfold d shiftAmount
    rw [← mul_div_assoc, mul_comm (R : ℝ), ← pow_succ]
    exact div_le_div_of_nonneg_right hpow hMr.le
  have hsmall (k : α) (hk : k ∈ C) : 1 / (M : ℝ) ≤ 3 * d (shiftRank C m U V k) / 4 - 1 / (M : ℝ) := by
    have hp : (R : ℝ)^1 ≤ (R : ℝ)^(shiftRank C m U V k) := pow_le_pow_right₀ hR₁ (shiftRank_pos k)
    rw [pow_one] at hp
    have hdiv := div_le_div_of_nonneg_right (hR₄.trans hp) hMr.le
    change 4 / (M : ℝ) ≤ d (shiftRank C m U V k) at hdiv
    have hnon : 0 ≤ 1 / (M : ℝ) := by positivity
    have he : (4 : ℝ) / M = 4 * (1 / (M : ℝ)) := by ring
    rw [he] at hdiv
    linarith
  have huI (k : α) (hk : k ∈ G) : U k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(midrank_pos_lt_one hπ u (hsub (hgsub hk))).1.le, (midrank_pos_lt_one hπ u (hsub (hgsub hk))).2.le⟩
  have hrel (a : α) (ha : a ∈ G) (b : α) (hb : b ∈ G) (hab : labelOrder s π u v m a b) :
      cellOrder ((shiftSample s f a).elim (0, 0) (cellAt s π u v M))
        ((shiftSample s f b).elim (0, 0) (cellAt s π u v M)) := by
    have h' := shifted_pair hm (Nat.pow_pos hR') hinc hsmall (hgsub ha) (hgsub hb) hab
      (huI a ha) (huI b hb) ha hb hpos hkeep hmove
    obtain ⟨a', ha', hea, _⟩ := post a ha
    obtain ⟨b', hb', heb, _⟩ := post b hb
    change cellOrder (cell x y (gridBin M) (gridBin M) a) (cell x y (gridBin M) (gridBin M) b) at h'
    simpa only [cellAt, cell, x, y, U, V, hea, heb, Option.elim] using h'
  exact ((mem_chains.mp hC').2 (hgsub hi) (hgsub hj) hne).imp (hrel i hi j hj) (hrel j hj i hi)

theorem labelCost_le_finer {H R : ℕ} (hm : 0 < m) (hH : 0 < H) (hR : 4 ≤ R)
    (D' : DenseTest s π u v (m * R ^ (H + 1))) (hπ : IsLaw s π)
    (hu : Set.InjOn u (s : Set α)) (hv : Set.InjOn v (s : Set α))
    (hRev : ∀ C ∈ chains s (reversal u v), C.card ≤ H)
    (hδ : ∀ i ∈ s, π i ≤ 1 / ((m * R ^ (H + 1) : ℕ) : ℝ)) :
    D.labelCost ≤ D'.cellCost +
      2 * Real.sqrt (11 * (H : ℝ)^2 / R) + (11 * (H : ℝ)^2 / R) * (1 + Real.log (H : ℝ)) := by
  let M := m * R ^ (H + 1)
  let w := D.shiftKernel M R
  have hLabel : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H := labelOrder_height hπ hu hv hRev
  have hR' : 0 < R := by omega
  apply D.labelCost_le_shifted w D' hH hLabel
    (fun C _ i j _ => D.shiftKernel_nonneg hu M R C i j) (fun C _ i => D.shiftKernel_total M R C i)
    (fun _ hC _ hf h _ hi _ hj hne => D.shift_kernel_good hm hR hπ hu hv hδ hC hf h hi hj hne) ?_
    (D.shift_mean_failure_bound hm hR' hπ hu hv hLabel hRev)
  let f : α → ℝ := fun i => -Real.log (D'.cellWeight (cellAt s π u v M i))
  have hnon (i : α) (hi : i ∈ s) : 0 ≤ f i := by
    have hi' := cell_mem (m := M) (π := π) (u := u) (v := v) hi
    exact neg_nonneg.mpr (Real.log_nonpos (D'.cellLaw.feasible.pos _ hi').le (D'.cellLaw.feasible.le_one hi'))
  refine (D.shift_mean_kernel_dom hLabel hRev hu f hnon).trans_eq ?_
  unfold cellCost
  have hEq : @Finset.image α (ℕ × ℕ) (Classical.decEq _) (cellAt s π u v M) s = cellSet s π u v M := by
    unfold cellSet
    ext j
    simp
  rw [← hEq, cost_pushLaw]
  rfl

end Erdos838.Poset.DenseTest
