import Conjectures.Erdos.P838.PosetDiscrepancy

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset.DenseTest

variable {α : Type*} {s : Finset α} {π u v : α → ℝ} {m : ℕ}
variable (D : DenseTest s π u v m)

private abbrev Cell := ℕ × ℕ
private abbrev Cells (s : Finset α) (π u v : α → ℝ) (m : ℕ) := ↥(cellSet s π u v m)
private abbrev Representatives (s : Finset α) (π u v : α → ℝ) (m : ℕ) := Cells s π u v m → α

private def choices (c : Cells s π u v m) : Finset α := s.filter (fun i => cellAt s π u v m i = c.val)

private def representativeWeight (c : Cells s π u v m) (i : α) : ℝ :=
  π i / pushLaw s π (cellAt s π u v m) c.val

private theorem cellMass_pos (hπ : IsLaw s π) (c : Cells s π u v m) :
    0 < pushLaw s π (cellAt s π u v m) c.val := by
  have he : @Finset.image α Cell (Classical.decEq _) (cellAt s π u v m) s = cellSet s π u v m := by
    unfold cellSet
    ext j
    simp
  have he : @Finset.image α Cell (Classical.decEq _) (cellAt s π u v m) s = cellSet s π u v m := by
    unfold cellSet
    ext j
    simp
  have hp := hπ.project (cellAt s π u v m)
  rw [he] at hp
  exact hp.pos c.val c.property

private theorem sum_representativeWeight (hπ : IsLaw s π) (c : Cells s π u v m) :
    ∑ i ∈ choices c, representativeWeight c i = 1 := by
  unfold representativeWeight choices
  rw [← Finset.sum_div]
  have he : ∑ i ∈ s.filter (fun i => cellAt s π u v m i = c.val), π i =
      pushLaw s π (cellAt s π u v m) c.val := by
    unfold pushLaw
    congr 1
    ext x
    simp only [Finset.mem_filter]
  rw [he]
  exact div_self (cellMass_pos hπ c).ne'

private def representatives (s : Finset α) (π u v : α → ℝ) (m : ℕ) : Finset (Representatives s π u v m) :=
  Fintype.piFinset choices

private def repVal (g : Representatives s π u v m) (c : Cell) : Option α :=
  if hc : c ∈ cellSet s π u v m then some (g ⟨c, hc⟩) else none

private def repEval (f : α → ℝ) (g : Representatives s π u v m) (c : Cell) : ℝ := (repVal g c).elim 0 f

private theorem repEval_prop (f : α → ℝ) (g : Representatives s π u v m) (c : Cells s π u v m) :
    repEval f g c.val = f (g c) := by
  unfold repEval repVal
  rw [dite_eq_left c.property]
  rfl

private theorem rep_good {g : Representatives s π u v m} (hg : g ∈ representatives s π u v m)
    (c : Cells s π u v m) : g c ∈ s ∧ cellAt s π u v m (g c) = c.val :=
  Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hg) c)

private theorem rep_chain {g : Representatives s π u v m} (hg : g ∈ representatives s π u v m)
    {C : Finset Cell} (hC : C ∈ chains (cellSet s π u v m) cellOrder) :
    ∑ c ∈ C, repEval D.labelWeight g c ≤ 1 := by
  have hsub := (mem_chains.mp hC).1
  let G : C → α := fun c => g ⟨c.val, hsub c.property⟩
  have hinj : Function.Injective G := by
    intro a b hab
    apply Subtype.ext
    have h₁ := (rep_good hg ⟨a.val, hsub a.property⟩).2
    have h₂ := (rep_good hg ⟨b.val, hsub b.property⟩).2
    exact h₁.symm.trans ((congrArg (cellAt s π u v m) hab).trans h₂)
  have hmem : (C.attach.image G) ∈ chains s (labelOrder s π u v m) := by
    refine mem_chains.mpr ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact (rep_good hg ⟨j.val, hsub j.property⟩).1
    · intro i hi j hj hne
      change i ∈ C.attach.image G at hi
      change j ∈ C.attach.image G at hj
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
      have ha := rep_good hg ⟨a.val, hsub a.property⟩
      have hb := rep_good hg ⟨b.val, hsub b.property⟩
      have hx : a.val ≠ b.val := fun he => hne (congrArg G (Subtype.ext he))
      rcases (mem_chains.mp hC).2 a.property b.property hx with hab | hba
      · refine Or.inl (cellOrder_lifts_crossReversal (gridBin_monotone m) (gridBin_monotone m) ?_)
        change cellOrder (cellAt s π u v m (G a)) (cellAt s π u v m (G b))
        exact ha.2.symm ▸ hb.2.symm ▸ hab
      · refine Or.inr (cellOrder_lifts_crossReversal (gridBin_monotone m) (gridBin_monotone m) ?_)
        change cellOrder (cellAt s π u v m (G b)) (cellAt s π u v m (G a))
        exact ha.2.symm ▸ hb.2.symm ▸ hba
  have he : ∑ c ∈ C.attach, D.labelWeight (G c) = ∑ c ∈ C, repEval D.labelWeight g c := by
    conv_rhs => rw [← Finset.sum_attach C]
    exact Finset.sum_congr rfl fun (c : C) _ => (repEval_prop D.labelWeight g ⟨c.val, hsub c.property⟩).symm
  rw [← he, ← Finset.sum_image hinj.injOn]
  exact D.labelLaw.feasible.bound _ hmem

private theorem repPos {g : Representatives s π u v m} (hg : g ∈ representatives s π u v m)
    {c : Cell} (hc : c ∈ cellSet s π u v m) : 0 < repEval D.labelWeight g c := by
  rw [repEval_prop D.labelWeight g ⟨c, hc⟩]
  exact D.labelLaw.feasible.pos _ (rep_good hg ⟨c, hc⟩).1

private def couplingWeight (C : Finset Cell) (g : Representatives s π u v m) : ℝ :=
  D.cellChain C * productWeight representativeWeight g

private theorem rep_and_cell_mean (hπ : IsLaw s π) (f : Cell → α → ℝ) :
    (∑ C ∈ chains (cellSet s π u v m) cellOrder, ∑ g ∈ representatives s π u v m,
      D.couplingWeight C g * ∑ c ∈ C, D.cellWeight c * repEval (f c) g c) = ∑ i ∈ s, π i * f (cellAt s π u v m i) i := by
  calc
    _ = ∑ C ∈ chains (cellSet s π u v m) cellOrder, D.cellChain C * ∑ c ∈ C,
        D.cellWeight c * (∑ g ∈ representatives s π u v m, productWeight representativeWeight g * repEval (f c) g c) := by
      refine Finset.sum_congr rfl fun C _ => ?_
      unfold couplingWeight
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => ?_
      ring
    _ = ∑ c ∈ cellSet s π u v m, pushLaw s π (cellAt s π u v m) c *
        (∑ g ∈ representatives s π u v m, productWeight representativeWeight g * repEval (f c) g c) :=
      D.cellLaw.expected_chain_cost _
    _ = ∑ c ∈ cellSet s π u v m, ∑ i ∈ (s.filter fun i => cellAt s π u v m i = c), π i * f c i := by
      refine Finset.sum_congr rfl fun c hc => ?_
      let j : Cells s π u v m := ⟨c, hc⟩
      change pushLaw s π (cellAt s π u v m) j.val *
        (∑ g ∈ representatives s π u v m, productWeight representativeWeight g * repEval (f j.val) g j.val) = _
      have hw (i : Cells s π u v m) : ∑ a ∈ choices i, representativeWeight i a = 1 := sum_representativeWeight hπ i
      simp only [repEval_prop (f j.val) _ j, representatives]
      have heq := productWeight_marginal hw j (f j.val)
      rw [heq]
      rw [Finset.mul_sum]
      have hp := cellMass_pos hπ j
      have he : choices j = s.filter (fun i => cellAt s π u v m i = c) := by ext i; simp [choices, j]
      rw [he]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold representativeWeight
      field_simp [hp.ne']
      rfl
    _ = ∑ c ∈ cellSet s π u v m, ∑ i ∈ (s.filter fun i => cellAt s π u v m i = c),
        π i * f (cellAt s π u v m i) i := by
      refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun i hi => ?_
      exact congrArg (fun j => π i * f j i) (Finset.mem_filter.mp hi).2.symm
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => cell_mem hi) _

private def missWidth (cuts : Finset ℝ) (l r l' r' : ℝ) : ℝ :=
  ∑ k ∈ cutAtoms cuts, if cutValue cuts k ∈ Set.Ico l r ∧ cutValue cuts k ∉ Set.Ico l' r' then atomLength cuts k else 0

private theorem missWidth_le {cuts : Finset ℝ} {l r l' r' : ℝ}
    (hl : l ∈ cuts) (hr : r ∈ cuts) (hl' : l' ∈ cuts) (hr' : r' ∈ cuts) :
    missWidth cuts l r l' r' ≤ |l - l'| + |r - r'| := by
  have hm₁ : max l l' ∈ cuts := by
    rcases le_total l l' with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hm₂ : min r r' ∈ cuts := by
    rcases le_total r r' with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have h₁ := sum_atomLengths_interval hl hm₁ (le_max_left l l')
  have h₂ := sum_atomLengths_interval hm₂ hr (min_le_left r r')
  have hbound : missWidth cuts l r l' r' ≤ max l l' - l + (r - min r r') := by
    rw [← h₁, ← h₂]
    simp only [Finset.sum_filter, missWidth, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    let x := cutValue cuts k
    have hw := (atomLength_pos hk).le
    have hlocal (h : x ∈ Set.Ico l r ∧ x ∉ Set.Ico l' r') :
        x ∈ Set.Ico l (max l l') ∨ x ∈ Set.Ico (min r r') r := by
      rcases not_and_or.mp h.2 with hlt | hgt
      · exact Or.inl ⟨h.1.1, (lt_of_not_ge hlt).trans_le (le_max_right l l')⟩
      · exact Or.inr ⟨(min_le_right r r').trans (le_of_not_gt hgt), h.1.2⟩
    change (if x ∈ Set.Ico l r ∧ x ∉ Set.Ico l' r' then atomLength cuts k else 0) ≤
      (if x ∈ Set.Ico l (max l l') then atomLength cuts k else 0) +
      (if x ∈ Set.Ico (min r r') r then atomLength cuts k else 0)
    by_cases h : x ∈ Set.Ico l r ∧ x ∉ Set.Ico l' r'
    · rw [ite_eq_left h]
      rcases hlocal h with hx | hy
      · rw [ite_eq_left hx]
        split_ifs <;> linarith
      · rw [ite_eq_left hy]
        split_ifs <;> linarith
    · rw [ite_eq_right h]
      split_ifs <;> linarith
  have h₁' : max l l' - l ≤ |l - l'| := by
    rcases le_total l l' with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · rw [max_eq_left h, sub_self]
      exact abs_nonneg _
  have h₂' : r - min r r' ≤ |r - r'| := by
    rcases le_total r r' with h | h
    · rw [min_eq_left h, sub_self]
      exact abs_nonneg _
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  linarith

private def miss (c : Cell) (i : α) : ℝ :=
  missWidth D.cuts (D.cellLeft c) (D.cellLeft c + D.cellWeight c)
    (D.labelLeft i) (D.labelLeft i + D.labelWeight i)

private theorem correctionProb_eq :
    D.correctionProb = ∑ i ∈ s, π i * (D.miss (cellAt s π u v m i) i / D.cellWeight (cellAt s π u v m i)) := by
  have he (k : ℕ) (hk : k ∈ cutAtoms D.cuts) :
      1 - D.symbolDensity (cutValue D.cuts k) 0 =
        ∑ i ∈ s, if cutValue D.cuts k ∉ Set.Ico (D.labelLeft i) (D.labelLeft i + D.labelWeight i) then
          π i * D.cellDensity (cutValue D.cuts k) i else 0 := by
    rw [← D.uniform (D.atomLeft_mem hk), symbolDensity, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold symbol correctionSymbol
    by_cases hc : cutValue D.cuts k ∈ Set.Ico (D.labelLeft i) (D.labelLeft i + D.labelWeight i)
    · rw [ite_eq_left hc, ite_eq_left rfl, sub_self, ite_eq_right (not_not_intro hc)]
    · rw [ite_eq_right hc, ite_eq_right (endingRank_pos i).ne', ite_eq_left hc, sub_zero]
  unfold correctionProb
  rw [Finset.sum_congr rfl (fun k hk => congrArg (fun t => atomLength D.cuts k * t) (he k hk))]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold miss missWidth cellDensity
  dsimp only
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases h₁ : cutValue D.cuts k ∈ Set.Ico (D.labelLeft i) (D.labelLeft i + D.labelWeight i) <;>
    by_cases h₂ : cutValue D.cuts k ∈ Set.Ico (D.cellLeft (cellAt s π u v m i))
      (D.cellLeft (cellAt s π u v m i) + D.cellWeight (cellAt s π u v m i)) <;>
    simp only [h₁, h₂, not_true_eq_false, not_false_eq_true, and_true, and_false,
      ite_true, ite_false, mul_zero] <;> ring

private theorem expected_miss (hπ : IsLaw s π) :
    D.correctionProb = ∑ C ∈ chains (cellSet s π u v m) cellOrder,
        ∑ g ∈ representatives s π u v m, D.couplingWeight C g *
          ∑ c ∈ C, repEval (D.miss c) g c := by
  let f : Cell → α → ℝ := fun c i => D.miss c i / D.cellWeight c
  rw [D.correctionProb_eq, ← D.rep_and_cell_mean hπ f]
  refine Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun g hg => ?_
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  let j : Cells s π u v m := ⟨c, (mem_chains.mp hC).1 hc⟩
  rw [show c = j.val from rfl, repEval_prop, repEval_prop]
  unfold f
  field_simp [(D.cellLaw.feasible.pos _ j.property).ne']

private def sampleP (c : Option Cell) : ℝ := c.elim 0 D.cellWeight

private def sampleQ (C : Finset Cell) (g : Representatives s π u v m) (c : Option Cell) : ℝ :=
  c.elim (1 - ∑ j ∈ C, repEval D.labelWeight g j) (repEval D.labelWeight g)

private def tightChains : Finset (Finset Cell) :=
  (chains (cellSet s π u v m) cellOrder).filter (fun C => 0 < D.cellChain C)

private theorem sum_tightChains (f : Finset Cell → ℝ) :
    ∑ C ∈ D.tightChains, D.cellChain C * f C =
      ∑ C ∈ chains (cellSet s π u v m) cellOrder, D.cellChain C * f C := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun C hC hn => ?_
  have hn' : ¬ 0 < D.cellChain C := fun h => hn (Finset.mem_filter.mpr ⟨hC, h⟩)
  rw [le_antisymm (le_of_not_gt hn') (D.cellLaw.nonneg C hC), zero_mul]

private theorem sum_sampleP {C : Finset Cell} (hC : C ∈ D.tightChains) :
    ∑ z ∈ C.insertNone, D.sampleP z = 1 := by
  have h := Finset.mem_filter.mp hC
  rw [Finset.sum_insertNone]
  simpa only [sampleP, Option.elim, zero_add] using D.cellLaw.tight C h.1 h.2

private theorem sum_sampleQ (C : Finset Cell) (g : Representatives s π u v m) :
    ∑ z ∈ C.insertNone, D.sampleQ C g z = 1 := by
  rw [Finset.sum_insertNone]
  simp only [sampleQ, Option.elim]
  ring

private theorem sum_discrepancy_eq (C : Finset Cell) (g : Representatives s π u v m)
    (hC : C ∈ chains (cellSet s π u v m) cellOrder) (hg : g ∈ representatives s π u v m) :
    ∑ c ∈ C.insertNone, |D.sampleP c - D.sampleQ C g c| =
      (∑ c ∈ C, |D.cellWeight c - repEval D.labelWeight g c|) +
        (1 - ∑ c ∈ C, repEval D.labelWeight g c) := by
  rw [Finset.sum_insertNone]
  simp only [sampleP, sampleQ, Option.elim, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (D.rep_chain hg hC))]
  ring

private theorem miss_le_discrepancy {C : Finset Cell} {g : Representatives s π u v m}
    (hC : C ∈ D.tightChains) (hg : g ∈ representatives s π u v m) {H : ℕ} (hc : C.card ≤ H) :
    (∑ c ∈ C, repEval (D.miss c) g c) ≤
      2 * H * ∑ z ∈ C.insertNone, |D.sampleP z - D.sampleQ C g z| := by
  have hchain := (Finset.mem_filter.mp hC).1
  have hsub := (mem_chains.mp hchain).1
  let k : Cell → ℝ := fun c => c.1
  let a := D.cellWeight
  let b := repEval D.labelWeight g
  let l := D.cellLeft
  let r := repEval D.labelLeft g
  have hk : Set.InjOn k (C : Set Cell) := by
    intro c hc d hd he
    by_contra hn
    have he' : (c.1 : ℝ) = d.1 := he
    rcases (mem_chains.mp hchain).2 hc hd hn with h | h
    · exact (Nat.cast_lt.mpr h.1 : (c.1 : ℝ) < d.1).ne he'
    · exact (Nat.cast_lt.mpr h.1 : (d.1 : ℝ) < c.1).ne he'.symm
  have hp (c : Cell) (hc : c ∈ C) : 0 < a c := D.cellLaw.feasible.pos _ (hsub hc)
  have hq (c : Cell) (hc : c ∈ C) : 0 < b c := D.repPos hg (hsub hc)
  have hl (c : Cell) (hc : c ∈ C) : 0 ≤ l c ∧ l c + a c ≤ 1 := ⟨left_nonneg c, D.cell_right_le (hsub hc)⟩
  have hr (c : Cell) (hc : c ∈ C) : 0 ≤ r c ∧ r c + b c ≤ 1 := by
    let j : Cells s π u v m := ⟨c, hsub hc⟩
    change 0 ≤ repEval D.labelLeft g j.val ∧ repEval D.labelLeft g j.val + repEval D.labelWeight g j.val ≤ 1
    rw [repEval_prop, repEval_prop]
    exact ⟨left_nonneg _, D.label_right_le (rep_good hg j).1⟩
  have hord (c : Cell) (hc : c ∈ C) (d : Cell) (hd : d ∈ C) (hlt : k c < k d) : cellOrder c d := by
    rcases (mem_chains.mp hchain).2 hc hd (fun e => hlt.ne (congrArg k e)) with h | h
    · exact h
    · exact (lt_asymm hlt (Nat.cast_lt.mpr h.1)).elim
  have hlo (c : Cell) (hc : c ∈ C) (d : Cell) (hd : d ∈ C) (h : k c < k d) : l c + a c ≤ l d := by
    exact right_le_left (cellOrder_strict _) (hsub hc) (hsub hd) (hord c hc d hd h)
  have hro (c : Cell) (hc : c ∈ C) (d : Cell) (hd : d ∈ C) (h : k c < k d) : r c + b c ≤ r d := by
    let i : Cells s π u v m := ⟨c, hsub hc⟩
    let j : Cells s π u v m := ⟨d, hsub hd⟩
    change repEval D.labelLeft g i.val + repEval D.labelWeight g i.val ≤ repEval D.labelLeft g j.val
    rw [repEval_prop, repEval_prop, repEval_prop]
    have hi := rep_good hg i
    have hj := rep_good hg j
    apply right_le_left labelIrrefl hi.1 hj.1
    apply cellOrder_lifts_crossReversal (gridBin_monotone m) (gridBin_monotone m)
    change cellOrder (cellAt s π u v m (g i)) (cellAt s π u v m (g j))
    rw [hi.2, hj.2]
    exact hord c hc d hd h
  have ht := D.cellLaw.tight C hchain (Finset.mem_filter.mp hC).2
  let δ := ∑ z ∈ C.insertNone, |D.sampleP z - D.sampleQ C g z|
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb (c : Cell) (hc : c ∈ C) : repEval (D.miss c) g c ≤ 2 * δ := by
    obtain ⟨h₁, h₂⟩ := interval_discrepancy hk hp hq hl hr hlo hro ht hc
    have hδ' : δ = (∑ c ∈ C, |a c - b c|) + (1 - ∑ c ∈ C, b c) := D.sum_discrepancy_eq C g hchain hg
    let i : Cells s π u v m := ⟨c, hsub hc⟩
    have hi := rep_good hg i
    have hlc : l c ∈ D.cuts := Finset.mem_union_left _ (Finset.mem_union_right _ (intervalCuts_left_mem (hsub hc)))
    have hrc : l c + a c ∈ D.cuts := Finset.mem_union_left _ (Finset.mem_union_right _ (intervalCuts_right_mem (hsub hc)))
    have hli : D.labelLeft (g i) ∈ D.cuts := Finset.mem_union_right _ (intervalCuts_left_mem hi.1)
    have hri : D.labelLeft (g i) + D.labelWeight (g i) ∈ D.cuts :=
      Finset.mem_union_right _ (intervalCuts_right_mem hi.1)
    have he₁ : r c = D.labelLeft (g i) := repEval_prop _ g i
    have he₂ : b c = D.labelWeight (g i) := repEval_prop _ g i
    change repEval (D.miss c) g i.val ≤ 2 * δ
    rw [repEval_prop]
    have hmiss := missWidth_le hlc hrc hli hri
    change D.miss c (g i) ≤ _ at hmiss
    rw [← he₁, ← he₂] at hmiss
    linarith
  calc
    _ ≤ ∑ c ∈ C, 2 * δ := Finset.sum_le_sum hb
    _ = (2 * C.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * H : ℝ) * δ := by
      have hc' : (C.card : ℝ) ≤ H := by exact_mod_cast hc
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (by norm_num)) hδ

private abbrev Coupled (s : Finset α) (π u v : α → ℝ) (m : ℕ) :=
  Finset Cell × Representatives s π u v m

private def samples : Finset (Coupled s π u v m) := D.tightChains ×ˢ representatives s π u v m

private theorem sampleWeight_nonneg (hπ : IsLaw s π) {t : Coupled s π u v m} (ht : t ∈ D.samples) :
    0 ≤ D.couplingWeight t.1 t.2 := by
  obtain ⟨hC, hg⟩ := Finset.mem_product.mp ht
  unfold couplingWeight
  have hC' := Finset.mem_filter.mp hC
  refine mul_nonneg (D.cellLaw.nonneg _ hC'.1) (productWeight_nonneg ?_ hg)
  intro c i hi
  exact div_nonneg (hπ.pos i (Finset.mem_filter.mp hi).1).le (cellMass_pos hπ c).le

private theorem sampleP_nonneg {t : Coupled s π u v m} (ht : t ∈ D.samples) {c : Option Cell}
    (hc : c ∈ t.1.insertNone) : 0 ≤ D.sampleP c := by
  cases c with
  | none => exact le_rfl
  | some c => exact (D.cellLaw.feasible.pos c ((mem_chains.mp (Finset.mem_filter.mp (Finset.mem_product.mp ht).1).1).1
      (Finset.some_mem_insertNone.mp hc))).le

private theorem sampleQ_nonneg {t : Coupled s π u v m} (ht : t ∈ D.samples) {c : Option Cell}
    (hc : c ∈ t.1.insertNone) : 0 ≤ D.sampleQ t.1 t.2 c := by
  obtain ⟨hC, hg⟩ := Finset.mem_product.mp ht
  have hC' := (Finset.mem_filter.mp hC).1
  cases c with
  | none => exact sub_nonneg.mpr (D.rep_chain hg hC')
  | some c => exact (D.repPos hg ((mem_chains.mp hC').1 (Finset.some_mem_insertNone.mp hc))).le

private theorem sampleQ_pos {t : Coupled s π u v m} (ht : t ∈ D.samples) {c : Option Cell}
    (hc : c ∈ t.1.insertNone) (hp : 0 < D.sampleP c) : 0 < D.sampleQ t.1 t.2 c := by
  obtain ⟨hC, hg⟩ := Finset.mem_product.mp ht
  cases c with
  | none => exact (lt_irrefl (0 : ℝ) hp).elim
  | some c => exact D.repPos hg ((mem_chains.mp (Finset.mem_filter.mp hC).1).1 (Finset.some_mem_insertNone.mp hc))

private def sampleMean (f : Coupled s π u v m → ℝ) : ℝ :=
  ∑ t ∈ D.samples, D.couplingWeight t.1 t.2 * f t

private theorem sampleMean_split (f : Coupled s π u v m → ℝ) : D.sampleMean f =
    ∑ C ∈ chains (cellSet s π u v m) cellOrder, ∑ g ∈ representatives s π u v m, D.couplingWeight C g * f (C, g) := by
  unfold sampleMean samples couplingWeight
  rw [Finset.sum_product]
  simp only [mul_assoc, ← Finset.mul_sum]
  exact D.sum_tightChains _

private theorem sampleMean_cell (hπ : IsLaw s π) (f : Cell → ℝ) :
    D.sampleMean (fun t => ∑ c ∈ t.1, D.cellWeight c * f c) =
      ∑ c ∈ cellSet s π u v m, pushLaw s π (cellAt s π u v m) c * f c := by
  rw [D.sampleMean_split]
  convert D.cellLaw.expected_chain_cost f using 1
  refine Finset.sum_congr rfl fun C _ => ?_
  unfold couplingWeight representatives
  simp only [mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
  have hw (i : Cells s π u v m) : ∑ a ∈ choices i, representativeWeight i a = 1 := sum_representativeWeight hπ i
  rw [sum_productWeight hw, one_mul]

private theorem sampleMean_divergence (hπ : IsLaw s π) :
    D.sampleMean (fun t => divergence t.1.insertNone D.sampleP (D.sampleQ t.1 t.2)) = D.labelCost - D.cellCost := by
  let f₁ : Coupled s π u v m → ℝ := fun t => ∑ c ∈ t.1, D.cellWeight c * repEval (fun i => -Real.log (D.labelWeight i)) t.2 c
  let f₂ : Coupled s π u v m → ℝ := fun t => ∑ c ∈ t.1, D.cellWeight c * -Real.log (D.cellWeight c)
  have he : D.sampleMean (fun t => divergence t.1.insertNone D.sampleP (D.sampleQ t.1 t.2)) =
      D.sampleMean f₁ - D.sampleMean f₂ := by
    unfold sampleMean
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← mul_sub]
    congr 1
    obtain ⟨hC, hg⟩ := Finset.mem_product.mp ht
    have hsub := (mem_chains.mp (Finset.mem_filter.mp hC).1).1
    unfold divergence f₁ f₂
    dsimp only
    rw [Finset.sum_insertNone, ← Finset.sum_sub_distrib]
    simp only [sampleP, sampleQ, Option.elim, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun c hc => ?_
    let j : Cells s π u v m := ⟨c, hsub hc⟩
    have h₁ := D.cellLaw.feasible.pos c (hsub hc)
    have h₂ := D.repPos hg (hsub hc)
    have he₁ : repEval D.labelWeight t.2 c = D.labelWeight (t.2 j) := repEval_prop _ _ j
    have he₂ : repEval (fun i => -Real.log (D.labelWeight i)) t.2 c = -Real.log (D.labelWeight (t.2 j)) := repEval_prop _ _ j
    rw [Real.log_div h₁.ne' h₂.ne', he₁, he₂]
    ring
  rw [he, D.sampleMean_split f₁, D.sampleMean_cell hπ (fun c => -Real.log (D.cellWeight c))]
  exact congrArg (fun x => x - D.cellCost) (D.rep_and_cell_mean hπ (fun _ i => -Real.log (D.labelWeight i)))

private def sampleMax (C : Finset Cell) : Option Cell :=
  (Finset.exists_max_image C.insertNone D.sampleP Finset.insertNone_nonempty).choose

private theorem sampleMax_mem (C : Finset Cell) : D.sampleMax C ∈ C.insertNone :=
  (Finset.exists_max_image C.insertNone D.sampleP Finset.insertNone_nonempty).choose_spec.1

private theorem mean_complement_le (hπ : IsLaw s π) :
    D.sampleMean (fun t => 1 - D.sampleP (D.sampleMax t.1)) ≤ D.cellCost := by
  calc
    _ ≤ D.sampleMean (fun t => ∑ c ∈ t.1, D.cellWeight c * -Real.log (D.cellWeight c)) := by
      unfold sampleMean
      refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (D.sampleWeight_nonneg hπ ht)
      obtain ⟨hC, hg⟩ := Finset.mem_product.mp ht
      have hmax (c : Option Cell) (hc : c ∈ t.1.insertNone) : D.sampleP c ≤ D.sampleP (D.sampleMax t.1) :=
        (Finset.exists_max_image t.1.insertNone D.sampleP Finset.insertNone_nonempty).choose_spec.2 c hc
      have he := entropy_ge_one_sub_max (fun c hc => D.sampleP_nonneg ht hc) (D.sum_sampleP hC) hmax
      rw [Finset.sum_insertNone] at he
      simpa only [sampleP, Option.elim, zero_mul, zero_add] using he
    _ = _ := D.sampleMean_cell hπ _

theorem correctionProb_bound (hπ : IsLaw s π) {H : ℕ}
    (hh : ∀ C ∈ chains (cellSet s π u v m) cellOrder, C.card ≤ H) :
    D.correctionProb ≤ (2 * H : ℝ) *
      (4 * Real.sqrt (D.labelCost - D.cellCost) * Real.sqrt D.cellCost + 2 * (D.labelCost - D.cellCost)) := by
  have hb : D.correctionProb ≤ (2 * H : ℝ) * D.sampleMean
      (fun t => ∑ c ∈ t.1.insertNone, |D.sampleP c - D.sampleQ t.1 t.2 c|) := by
    have he : D.correctionProb = D.sampleMean (fun t => ∑ c ∈ t.1, repEval (D.miss c) t.2 c) := by
      rw [D.sampleMean_split, D.expected_miss hπ]
    rw [he]
    unfold sampleMean
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨hC, hg⟩ := Finset.mem_product.mp ht
    have h := mul_le_mul_of_nonneg_left (D.miss_le_discrepancy hC hg (hh _ (Finset.mem_filter.mp hC).1))
      (D.sampleWeight_nonneg hπ ht)
    convert h using 1
    ring
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hmean := mean_discrepancy_bound (T := D.samples) (w := fun t => D.couplingWeight t.1 t.2)
    (S := fun t => t.1.insertNone) (p := fun _ => D.sampleP) (q := fun t => D.sampleQ t.1 t.2)
    (j := fun t => D.sampleMax t.1) (fun _ ht => D.sampleWeight_nonneg hπ ht) (fun t _ => D.sampleMax_mem t.1)
    (fun _ ht _ hc => D.sampleP_nonneg ht hc) (fun _ ht _ hc => D.sampleQ_nonneg ht hc)
    (fun _ ht _ hc h => D.sampleQ_pos ht hc h) (fun _ ht => D.sum_sampleP (Finset.mem_product.mp ht).1)
    (fun t _ => D.sum_sampleQ t.1 t.2)
  change D.sampleMean _ ≤ 4 * Real.sqrt (D.sampleMean _) * Real.sqrt (D.sampleMean _) + 2 * D.sampleMean _ at hmean
  rw [D.sampleMean_divergence hπ] at hmean
  exact hmean.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (D.mean_complement_le hπ)) (by positivity)) le_rfl)

end Erdos838.Poset.DenseTest
