import Conjectures.Erdos.P838.PosetDense

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset.DenseTest

variable {α : Type*} {s : Finset α} {π u v : α → ℝ} {m : ℕ}

theorem cellCost_le_labelCost (D : DenseTest s π u v m) (hπ : IsLaw s π) : D.cellCost ≤ D.labelCost := by
  let f := cellAt s π u v m
  have hEq : @Finset.image α (ℕ × ℕ) (Classical.decEq _) f s = cellSet s π u v m := by
    unfold cellSet
    ext j
    simp [f]
  have h := D.cellLaw
  rw [← hEq] at h
  have hbound := cost_minimal_project f hπ D.labelLaw.feasible h
    (fun _ _ _ _ hij => cellOrder_lifts_crossReversal (gridBin_monotone m) (gridBin_monotone m) hij)
  rw [hEq] at hbound
  exact hbound

theorem cellCost_lower (D : DenseTest s π u v m) (hπ : IsLaw s π) (hm : 0 < m)
    (hu : Set.InjOn u (s : Set α)) (hv : Set.InjOn v (s : Set α)) {δ : ℝ} (hδ : ∀ i ∈ s, π i ≤ δ) :
    (comparableProb s (reversal u v) π - 2 * ((m : ℝ)⁻¹ + δ)) * Real.log 2 ≤ D.cellCost := by
  let u₁ := midrank s π u
  let v₁ := midrank s π v
  have huB : ∀ j, pushLaw s π (gridBin m ∘ u₁) j ≤ (m : ℝ)⁻¹ + δ := fun j =>
    pushLaw_midrank_bin_le hπ hu hδ (fun _ ht => ⟨(gridBin_bounds hm ht.1.le).1, (gridBin_bounds hm ht.1.le).2.le⟩) hm j
  have hvB : ∀ j, pushLaw s π (gridBin m ∘ v₁) j ≤ (m : ℝ)⁻¹ + δ := fun j =>
    pushLaw_midrank_bin_le hπ hv hδ (fun _ ht => ⟨(gridBin_bounds hm ht.1.le).1, (gridBin_bounds hm ht.1.le).2.le⟩) hm j
  have he : comparableProb s (reversal u₁ v₁) π = comparableProb s (reversal u v) π := by
    unfold comparableProb
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [reversal, u₁, v₁, midrank_lt_iff hπ hi hj hu, midrank_lt_iff hπ hj hi hu,
      midrank_lt_iff hπ hi hj hv, midrank_lt_iff hπ hj hi hv]
    split_ifs with hr
    · exact (ite_eq_left hr).symm
    · exact (ite_eq_right hr).symm
  have hcmp := comparableProb_cell_lower hπ (gridBin_monotone m) (gridBin_monotone m) huB hvB
  rw [he] at hcmp
  let f := cellAt s π u v m
  change comparableProb s (reversal u v) π - ((m : ℝ)⁻¹ + δ) - ((m : ℝ)⁻¹ + δ) ≤
    comparableProb (cellSet s π u v m) cellOrder (pushLaw s π f) at hcmp
  have hEq : @Finset.image α (ℕ × ℕ) (Classical.decEq _) f s = cellSet s π u v m := by
    unfold cellSet
    ext j
    simp [f]
  have hc := hπ.project f
  rw [hEq] at hc
  have hcell := comparableProb_mul_log_two_le_cost hc (cellOrder_strict _) D.cellLaw.feasible
  refine (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))).trans hcell
  linarith

theorem labelOrder_height (hπ : IsLaw s π) (hu : Set.InjOn u (s : Set α)) (hv : Set.InjOn v (s : Set α))
    {H : ℕ} (hh : ∀ C ∈ chains s (reversal u v), C.card ≤ H) :
    ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H := by
  intro C hC
  apply crossReversal_height (f := cellAt s π u v m) _ C hC
  intro T hT
  obtain ⟨hsub, hpair⟩ := mem_chains.mp hT
  apply hh T
  refine mem_chains.mpr ⟨hsub, ?_⟩
  intro i hi j hj hne
  have hi' := hsub hi
  have hj' := hsub hj
  simpa only [reversal, midrank_lt_iff hπ hi' hj' hu, midrank_lt_iff hπ hj' hi' hu,
    midrank_lt_iff hπ hi' hj' hv, midrank_lt_iff hπ hj' hi' hv] using hpair hi hj hne

theorem symbol_le (D : DenseTest s π u v m) {H : ℕ}
    (hh : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H) (y : ℝ) {i : α} (hi : i ∈ s) : D.symbol y i ≤ H :=
  correctionSymbol_le_height labelIrrefl hh D.labelLeft D.labelWeight y hi

theorem cuts_bounds (D : DenseTest s π u v m) : ∀ t ∈ D.cuts, 0 ≤ t ∧ t ≤ 1 :=
  observationCuts_bounds
    (fun c hc => ⟨left_nonneg c, le_add_of_nonneg_right (D.cellLaw.feasible.pos c hc).le, D.cell_right_le hc⟩)
    (fun i hi => ⟨left_nonneg i, le_add_of_nonneg_right (D.labelLaw.feasible.pos i hi).le, D.label_right_le hi⟩)

theorem atomLeft_mem (D : DenseTest s π u v m) {k : ℕ} (hk : k ∈ cutAtoms D.cuts) :
    cutValue D.cuts k ∈ Set.Ico (0 : ℝ) 1 := by
  have h : k < D.cuts.card - 1 := Finset.mem_range.mp hk
  exact ⟨(D.cuts_bounds _ (cutValue_mem (by omega))).1,
    ((cutValue_lt_iff (by omega) (by omega)).mpr (Nat.lt_succ_self k)).trans_le
      ((D.cuts_bounds _ (cutValue_mem (by omega))).2)⟩

theorem sum_atomLength (D : DenseTest s π u v m) : ∑ k ∈ cutAtoms D.cuts, atomLength D.cuts k = 1 := by
  have h₀ : 0 ∈ D.cuts := by unfold cuts observationCuts; simp
  have h₁ : 1 ∈ D.cuts := by unfold cuts observationCuts; simp
  simpa only [sub_zero] using sum_atomLengths h₀ h₁ D.cuts_bounds

theorem sum_cellDensity (D : DenseTest s π u v m) {i : α} (hi : i ∈ s) :
    ∑ k ∈ cutAtoms D.cuts, atomLength D.cuts k * D.cellDensity (cutValue D.cuts k) i = 1 := by
  let c := cellAt s π u v m i
  have hc : c ∈ cellSet s π u v m := cell_mem hi
  have hl : D.cellLeft c ∈ D.cuts :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (intervalCuts_left_mem hc))
  have hr : D.cellLeft c + D.cellWeight c ∈ D.cuts :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (intervalCuts_right_mem hc))
  have hpos := D.cellLaw.feasible.pos c hc
  simp only [cellDensity, mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul]
  change (∑ k ∈ (cutAtoms D.cuts).filter (fun k => cutValue D.cuts k ∈
    Set.Ico (D.cellLeft c) (D.cellLeft c + D.cellWeight c)), atomLength D.cuts k) * (D.cellWeight c)⁻¹ = 1
  rw [sum_atomLengths_interval hl hr (le_add_of_nonneg_right hpos.le), add_sub_cancel_left, mul_inv_cancel₀ hpos.ne']

theorem cellDensity_nonneg (D : DenseTest s π u v m) (y : ℝ) {i : α} (hi : i ∈ s) : 0 ≤ D.cellDensity y i := by
  unfold cellDensity
  dsimp only
  split_ifs
  · exact inv_nonneg.mpr (D.cellLaw.feasible.pos _ (cell_mem hi)).le
  · exact le_rfl

theorem symbolDensity_nonneg (D : DenseTest s π u v m) (hπ : IsLaw s π) (y : ℝ) (e : ℕ) :
    0 ≤ D.symbolDensity y e := by
  refine Finset.sum_nonneg fun i hi => ?_
  split_ifs
  · exact mul_nonneg (hπ.pos i hi).le (D.cellDensity_nonneg y hi)
  · exact le_rfl

theorem sum_symbolDensity (D : DenseTest s π u v m) {H : ℕ}
    (hh : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∑ e ∈ Finset.range (H + 1), D.symbolDensity y e = 1 := by
  unfold symbolDensity
  rw [Finset.sum_comm, ← D.uniform hy]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (D.symbol_le hh y hi)))

def correctionProb (D : DenseTest s π u v m) : ℝ :=
  ∑ k ∈ cutAtoms D.cuts, atomLength D.cuts k * (1 - D.symbolDensity (cutValue D.cuts k) 0)

theorem supplementEntropy_le (D : DenseTest s π u v m) (hπ : IsLaw s π) {H : ℕ} (hH : 0 < H)
    (hh : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H) : D.supplementEntropy H ≤
      Real.negMulLog D.correctionProb + Real.negMulLog (1 - D.correctionProb) + D.correctionProb * Real.log (H : ℝ) := by
  let A := cutAtoms D.cuts
  let w := atomLength D.cuts
  let r := fun k => 1 - D.symbolDensity (cutValue D.cuts k) 0
  have hB : ∀ k ∈ A, r k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    have htotal := D.sum_symbolDensity hh (D.atomLeft_mem hk)
    have hpos := D.symbolDensity_nonneg hπ (cutValue D.cuts k)
    have h₀ : 0 ∈ Finset.range (H + 1) := by simp
    have hle := Finset.single_le_sum (fun e _ => hpos e) h₀
    rw [htotal] at hle
    exact ⟨sub_nonneg.mpr hle, sub_le_self _ (hpos 0)⟩
  have hpoint (k : ℕ) (hk : k ∈ A) := entropy_of_distinguished
    (s := Finset.range (H + 1)) (fun e _ => D.symbolDensity_nonneg hπ (cutValue D.cuts k) e)
    (D.sum_symbolDensity hh (D.atomLeft_mem hk)) (by simp : 0 ∈ Finset.range (H + 1)) hH
    (by simp [Finset.card_erase_of_mem])
  refine (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (atomLength_pos hk).le).trans
    (mean_binary_entropy_le (fun k hk => (atomLength_pos hk).le) D.sum_atomLength hB (Real.log (H : ℝ)))
  have heq : 1 - r k = D.symbolDensity (cutValue D.cuts k) 0 := by simp [r]
  rw [heq]
  linarith [hpoint k hk]

end Erdos838.Poset.DenseTest
