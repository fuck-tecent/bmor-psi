import Conjectures.Erdos.P838.PosetShiftKernel

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset.DenseTest

variable {α : Type*} {s : Finset α} {π u v : α → ℝ} {m M : ℕ}
variable (D : DenseTest s π u v m)

abbrev ShiftChoices (s : Finset α) := (↥s) → Option α

def shiftChoices (s : Finset α) : Finset (ShiftChoices s) := Fintype.piFinset (fun _ : ↥s => s.insertNone)

abbrev ShiftWeights (s : Finset α) := Finset α → (↥s) → Option α → ℝ

variable (w : ShiftWeights s)

def shiftChains : Finset (Finset α) := (chains s (labelOrder s π u v m)).filter (fun C => 0 < D.labelChain C)

def shiftSample (s : Finset α) (f : ShiftChoices s) (i : α) : Option α :=
  if hi : i ∈ s then f ⟨i, hi⟩ else none

theorem shiftSample_eq (f : ShiftChoices s) (i : ↥s) : shiftSample s f i.val = f i := dite_eq_left i.property

def shiftSampleWeight (C : Finset α) (f : ShiftChoices s) : ℝ := D.labelChain C * productWeight (w C) f

def shiftMean (F : Finset α × ShiftChoices s → ℝ) : ℝ :=
  ∑ r ∈ D.shiftChains ×ˢ shiftChoices s, D.shiftSampleWeight w r.1 r.2 * F r

theorem shiftMean_zero_extend (F : Finset α × ShiftChoices s → ℝ) : D.shiftMean w F =
    ∑ C ∈ chains s (labelOrder s π u v m), ∑ f ∈ shiftChoices s, D.shiftSampleWeight w C f * F (C, f) := by
  unfold shiftMean
  rw [Finset.sum_product]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun C hC hn => ?_
  have hz : D.labelChain C = 0 := le_antisymm (le_of_not_gt fun hh => hn (Finset.mem_filter.mpr ⟨hC, hh⟩))
    (D.labelLaw.nonneg C hC)
  simp [shiftSampleWeight, hz]

theorem shiftMean_total (hw : ∀ C ∈ D.shiftChains, ∀ i : ↥s, ∑ j ∈ s.insertNone, w C i j = 1) :
    D.shiftMean w (fun _ => 1) = 1 := by
  unfold shiftMean
  rw [Finset.sum_product]
  simp only [mul_one, shiftSampleWeight, ← Finset.mul_sum, shiftChoices]
  rw [Finset.sum_congr rfl (fun C hC => by rw [sum_productWeight (hw C hC), mul_one])]
  calc
    _ = ∑ C ∈ chains s (labelOrder s π u v m), D.labelChain C := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun C hc hn => ?_
      exact le_antisymm (le_of_not_gt fun hp => hn (Finset.mem_filter.mpr ⟨hc, hp⟩)) (D.labelLaw.nonneg C hc)
    _ = 1 := D.labelLaw.total

theorem shiftSampleWeight_nonneg (hw : ∀ C ∈ D.shiftChains, ∀ i : ↥s, ∀ j ∈ s.insertNone, 0 ≤ w C i j)
    {C : Finset α} (hC : C ∈ D.shiftChains) {f : ShiftChoices s} (hf : f ∈ shiftChoices s) :
    0 ≤ D.shiftSampleWeight w C f := by
  refine mul_nonneg (Finset.mem_filter.mp hC).2.le ?_
  exact productWeight_nonneg (hw C hC) hf

theorem shiftSampleWeight_pos_arg {C : Finset α} {f : ShiftChoices s}
    (h : 0 < D.shiftSampleWeight w C f) (_hC : C ∈ D.shiftChains)
    (hw : ∀ i : ↥s, ∀ j ∈ s.insertNone, 0 ≤ w C i j)
    (hf : f ∈ shiftChoices s) (i : ↥s) : 0 < w C i (f i) := by
  have hf' := Fintype.mem_piFinset.mp hf
  have hn := hw i (f i) (hf' i)
  by_contra hp
  have hz : w C i (f i) = 0 := le_antisymm (le_of_not_gt hp) hn
  have hprod := Finset.prod_eq_zero (f := fun x : ↥s => w C x (f x)) (Finset.mem_univ i) hz
  unfold shiftSampleWeight productWeight at h
  rw [hprod, mul_zero] at h
  exact (lt_irrefl 0) h

theorem shiftMean_labelCost (hw : ∀ C ∈ D.shiftChains, ∀ i : ↥s, ∑ j ∈ s.insertNone, w C i j = 1) :
    D.shiftMean w (fun r => ∑ i ∈ r.1, D.labelWeight i * -Real.log (D.labelWeight i)) = D.labelCost := by
  unfold shiftMean
  rw [Finset.sum_product]
  simp only [shiftSampleWeight, mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, shiftChoices]
  have he (C : Finset α) (hC : C ∈ D.shiftChains) :
      (∑ f ∈ Fintype.piFinset (fun _ : ↥s => s.insertNone), productWeight (w C) f) = 1 := sum_productWeight (hw C hC)
  rw [Finset.sum_congr rfl (fun C hC => by rw [he C hC, one_mul])]
  calc
    _ = ∑ C ∈ chains s (labelOrder s π u v m), D.labelChain C * ∑ i ∈ C, D.labelWeight i * -Real.log (D.labelWeight i) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun C hc hn => ?_
      have hq := le_antisymm (le_of_not_gt fun hp => hn (Finset.mem_filter.mpr ⟨hc, hp⟩)) (D.labelLaw.nonneg C hc)
      rw [hq, zero_mul]
    _ = D.labelCost := D.labelLaw.expected_chain_entropy

def kept (C : Finset α) (f : ShiftChoices s) : Finset α := C.filter (fun i => (shiftSample s f i).isSome)

def shiftFailure (r : Finset α × ShiftChoices s) : ℝ := 1 - ∑ i ∈ kept r.1 r.2, D.labelWeight i

theorem shiftFailure_bounds {r : Finset α × ShiftChoices s} (hr : r ∈ D.shiftChains ×ˢ shiftChoices s) :
    D.shiftFailure r ∈ Set.Icc (0 : ℝ) 1 := by
  have Cc := (Finset.mem_filter.mp (Finset.mem_product.mp hr).1).1
  have hsub : kept r.1 r.2 ⊆ r.1 := Finset.filter_subset _ _
  have hpos (i : α) (hi : i ∈ r.1) : 0 ≤ D.labelWeight i :=
    (D.labelLaw.feasible.pos _ ((mem_chains.mp Cc).1 hi)).le
  exact ⟨sub_nonneg.mpr ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hpos i hi)).trans
    (D.labelLaw.feasible.bound _ Cc)), sub_le_self _ (Finset.sum_nonneg fun i hi => hpos i (hsub hi))⟩

def shiftedTerm (F : α → ℝ) (r : Finset α × ShiftChoices s) : ℝ :=
  ∑ i ∈ r.1, D.labelWeight i * (shiftSample s r.2 i).elim 0 F

theorem shiftedTerm_eq_kept (F : α → ℝ) (r : Finset α × ShiftChoices s) :
    D.shiftedTerm F r = ∑ i ∈ kept r.1 r.2, D.labelWeight i * (shiftSample s r.2 i).elim 0 F := by
  unfold shiftedTerm
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn => ?_
  cases h : shiftSample s r.2 i with
  | none => simp
  | some j => exact (hn (Finset.mem_filter.mpr ⟨hi, by simp [h]⟩)).elim

theorem shiftFailure_eq {r : Finset α × ShiftChoices s} (_hr : r ∈ D.shiftChains ×ˢ shiftChoices s) :
    D.shiftFailure r = 1 - D.shiftedTerm (fun _ => 1) r := by
  unfold shiftFailure
  rw [D.shiftedTerm_eq_kept]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hx := (Finset.mem_filter.mp hi).2
  cases h : shiftSample s r.2 i with
  | none => simp [h] at hx
  | some j => simp

theorem shiftMean_expectation (hw : ∀ C ∈ D.shiftChains, ∀ i : ↥s, ∑ j ∈ s.insertNone, w C i j = 1)
    (F : α → ℝ) : D.shiftMean w (D.shiftedTerm F) =
      ∑ C ∈ D.shiftChains, D.labelChain C * ∑ i ∈ C, D.labelWeight i *
        ∑ j ∈ s, (if hi : i ∈ s then w C ⟨i, hi⟩ (some j) else 0) * F j := by
  unfold shiftMean
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hs := (mem_chains.mp (Finset.mem_filter.mp hC).1).1
  unfold shiftSampleWeight shiftedTerm
  simp only [mul_assoc, ← Finset.mul_sum]
  apply congrArg (fun x => D.labelChain C * x)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he₀ : (∑ f ∈ shiftChoices s, productWeight (w C) f * (D.labelWeight i * (shiftSample s f i).elim 0 F)) =
      D.labelWeight i * (∑ f ∈ shiftChoices s, productWeight (w C) f * (shiftSample s f i).elim 0 F) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [he₀, ← Finset.mul_sum]
  apply congrArg (fun x => D.labelWeight i * x)
  let I : ↥s := ⟨i, hs hi⟩
  have he (f : ShiftChoices s) : shiftSample s f i = f I := shiftSample_eq f I
  simp only [he, shiftChoices, dite_eq_left (hs hi)]
  rw [productWeight_marginal (hw C hC) I (fun j => j.elim 0 F), Finset.sum_insertNone]
  simp only [Option.elim, mul_zero, zero_add]
  rfl

theorem shiftMean_failure_eq (hw : ∀ C ∈ D.shiftChains, ∀ i : ↥s, ∑ j ∈ s.insertNone, w C i j = 1) :
    D.shiftMean w D.shiftFailure = 1 - D.shiftMean w (D.shiftedTerm (fun _ => 1)) := by
  have he : ∑ r ∈ D.shiftChains ×ˢ shiftChoices s, D.shiftSampleWeight w r.1 r.2 = 1 := by
    simpa only [shiftMean, mul_one] using D.shiftMean_total w hw
  unfold shiftMean
  calc
    _ = (∑ r ∈ D.shiftChains ×ˢ shiftChoices s, D.shiftSampleWeight w r.1 r.2) -
        (∑ r ∈ D.shiftChains ×ˢ shiftChoices s, D.shiftSampleWeight w r.1 r.2 * D.shiftedTerm (fun _ => 1) r) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t ht => by rw [D.shiftFailure_eq ht, mul_sub, mul_one]
    _ = _ := by rw [he]

private theorem shiftSample_mem {f : ShiftChoices s} (hf : f ∈ shiftChoices s) {i j : α} (hi : i ∈ s)
    (hj : shiftSample s f i = some j) : j ∈ s := by
  let I : ↥s := ⟨i, hi⟩
  have he : f I = some j := (shiftSample_eq f I).symm.trans hj
  have hm := (Fintype.mem_piFinset.mp hf) I
  rw [he] at hm
  exact Finset.some_mem_insertNone.mp hm

theorem labelCost_le_shifted (D' : DenseTest s π u v M) {H : ℕ} (hH : 0 < H)
    (hh : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H)
    (hw₀ : ∀ C ∈ D.shiftChains, ∀ i : ↥s, ∀ j ∈ s.insertNone, 0 ≤ w C i j)
    (hw₁ : ∀ C ∈ D.shiftChains, ∀ i : ↥s, ∑ j ∈ s.insertNone, w C i j = 1)
    (hgood : ∀ C ∈ D.shiftChains, ∀ f ∈ shiftChoices s, 0 < D.shiftSampleWeight w C f →
      ∀ i ∈ kept C f, ∀ j ∈ kept C f, i ≠ j →
        cellOrder ((shiftSample s f i).elim (0, 0) (cellAt s π u v M)) ((shiftSample s f j).elim (0, 0) (cellAt s π u v M)) ∨
        cellOrder ((shiftSample s f j).elim (0, 0) (cellAt s π u v M)) ((shiftSample s f i).elim (0, 0) (cellAt s π u v M)))
    (hdom : D.shiftMean w (D.shiftedTerm (fun j => -Real.log (D'.cellWeight (cellAt s π u v M j)))) ≤ D'.cellCost)
    {ε : ℝ} (hε : D.shiftMean w D.shiftFailure ≤ ε) :
    D.labelCost ≤ D'.cellCost + 2 * Real.sqrt ε + ε * (1 + Real.log (H : ℝ)) := by
  let T := D.shiftChains ×ˢ shiftChoices s
  let W : Finset α × ShiftChoices s → ℝ := fun r => D.shiftSampleWeight w r.1 r.2
  let F : α → ℝ := fun j => -Real.log (D'.cellWeight (cellAt s π u v M j))
  have hlog : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH)
  have hW (r : Finset α × ShiftChoices s) (hr : r ∈ T) : 0 ≤ W r := by
    obtain ⟨hC, hf⟩ := Finset.mem_product.mp hr
    exact D.shiftSampleWeight_nonneg w hw₀ hC hf
  have point (r : Finset α × ShiftChoices s) (hr : r ∈ T) :
      W r * (∑ i ∈ r.1, D.labelWeight i * -Real.log (D.labelWeight i)) ≤
        W r * (D.shiftedTerm F r + (Real.negMulLog (D.shiftFailure r) +
          Real.negMulLog (1 - D.shiftFailure r) + D.shiftFailure r * Real.log (H : ℝ))) := by
    rcases (hW r hr).eq_or_lt with h | h
    · simp [← h]
    obtain ⟨hC, hf⟩ := Finset.mem_product.mp hr
    have hC' := (Finset.mem_filter.mp hC).1
    have hsub := (mem_chains.mp hC').1
    let G := kept r.1 r.2
    let f : α → ℕ × ℕ := fun i => (shiftSample s r.2 i).elim (0, 0) (cellAt s π u v M)
    have hG : G ⊆ r.1 := Finset.filter_subset _ _
    have hmem (i : α) (hi : i ∈ G) : f i ∈ cellSet s π u v M := by
      have hx := (Finset.mem_filter.mp hi).2
      cases hgi : shiftSample s r.2 i with
      | none => simp [hgi] at hx
      | some j => simpa [f, hgi] using cell_mem (m := M) (shiftSample_mem hf (hsub (hG hi)) hgi)
    have hinj : Set.InjOn f (G : Set α) := by
      intro i hi j hj he
      by_contra hn
      have h' := hgood _ hC _ hf h i hi j hj hn
      exact (h'.elim (fun hi' => lt_irrefl _ ((congrArg Prod.fst he) ▸ hi'.1))
        (fun hj' => lt_irrefl _ ((congrArg Prod.fst he) ▸ hj'.1)))
    have hchain : G.image f ∈ chains (cellSet s π u v M) cellOrder := by
      refine mem_chains.mpr ⟨?_, ?_⟩
      · intro c hc
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
        exact hmem i hi
      · intro i hi j hj hn
        change i ∈ G.image f at hi
        change j ∈ G.image f at hj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
        exact hgood _ hC _ hf h a ha b hb (fun he => hn (congrArg f he))
    have hb := D'.cellLaw.feasible.bound _ hchain
    rw [Finset.sum_image hinj] at hb
    have he := entropy_le_partial_cross_entropy
      (fun i hi => D.labelLaw.feasible.pos i (hsub hi)) (D.labelLaw.tight r.1 hC' (Finset.mem_filter.mp hC).2)
      hG (fun i hi => D'.cellLaw.feasible.pos (f i) (hmem i hi)) hb hH (hh _ hC')
    have he' : (∑ i ∈ G, D.labelWeight i * -Real.log (D'.cellWeight (f i))) = D.shiftedTerm F r := by
      rw [D.shiftedTerm_eq_kept]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hx := (Finset.mem_filter.mp hi).2
      cases hgi : shiftSample s r.2 i with
      | none => simp [hgi] at hx
      | some j => simp [F, f, hgi]
    rw [he'] at he
    have hd : 1 - D.shiftFailure r = ∑ i ∈ G, D.labelWeight i := by unfold shiftFailure G; ring
    apply mul_le_mul_of_nonneg_left _ h.le
    rw [hd]
    change _ ≤ D.shiftedTerm F r + (Real.negMulLog (1 - ∑ i ∈ G, D.labelWeight i) +
      Real.negMulLog (∑ i ∈ G, D.labelWeight i) + (1 - ∑ i ∈ G, D.labelWeight i) * Real.log (H : ℝ))
    linarith
  let e := D.shiftMean w D.shiftFailure
  have he : e ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun r hr => mul_nonneg (hW r hr) (D.shiftFailure_bounds hr).1, ?_⟩
    show D.shiftMean w D.shiftFailure ≤ 1
    rw [← D.shiftMean_total w hw₁]
    exact Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (D.shiftFailure_bounds hr).2 (hW r hr)
  have hwt : ∑ r ∈ T, W r = 1 := by simpa only [shiftMean, mul_one] using D.shiftMean_total w hw₁
  have hE := mean_binary_entropy_le (s := T) hW hwt
    (fun _ hr => D.shiftFailure_bounds hr) (Real.log (H : ℝ))
  have hs := Finset.sum_le_sum (s := T) point
  change D.shiftMean w (fun r => ∑ i ∈ r.1, D.labelWeight i * -Real.log (D.labelWeight i)) ≤ _ at hs
  rw [D.shiftMean_labelCost w hw₁] at hs
  simp only [mul_add, Finset.sum_add_distrib] at hs
  simp only [mul_add, Finset.sum_add_distrib] at hE
  change _ ≤ Real.negMulLog e + Real.negMulLog (1 - e) + e * Real.log (H : ℝ) at hE
  have hB := binary_entropy_le_sqrt he (Real.log (H : ℝ))
  have hbound (f : ℝ) (hf : 0 ≤ f) := mul_le_mul_of_nonneg_right hε hf
  have hh' := Real.sqrt_le_sqrt hε
  change e ≤ ε at hε
  change (∑ r ∈ T, W r * D.shiftedTerm F r) ≤ D'.cellCost at hdom
  nlinarith only [hs, hE, hB, hdom, hh', hbound (1 + Real.log (H : ℝ)) (by positivity)]

end Erdos838.Poset.DenseTest
