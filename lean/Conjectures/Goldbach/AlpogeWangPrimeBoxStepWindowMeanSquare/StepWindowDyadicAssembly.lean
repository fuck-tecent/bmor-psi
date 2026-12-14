import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowDyadicCells

open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace StepWindowDyadicAssembly

open StepWindowDyadicCells

set_option maxHeartbeats 1500000 in
def cellLower {ι : Type*} (z : ℝ) (l : ι → ℝ) (c : ι → ℕ) (i : ι) : ℝ :=
  max (z*2^(c i)) (l i)

set_option maxHeartbeats 1500000 in
def cellUpper {ι : Type*} (z : ℝ) (u : ι → ℝ) (c : ι → ℕ) (i : ι) : ℝ :=
  min (z*2^(c i+1)) (u i)

set_option maxHeartbeats 1500000 in
def cells {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z X : ℝ) (l u : ι → ℝ) : Finset (ι → ℕ) :=
  (prefixCells z X).filter (fun c => ∀ i, cellLower z l c i ≤ cellUpper z u c i)

set_option maxHeartbeats 1500000 in
theorem mem_cells {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z X : ℝ} {l u : ι → ℝ} {c : ι → ℕ} :
    c ∈ cells z X l u ↔ c ∈ prefixCells z X ∧
      ∀ i, cellLower z l c i ≤ cellUpper z u c i := Finset.mem_filter

set_option maxHeartbeats 1500000 in
theorem mem_cell_iff {ι : Type*} (z : ℝ) (l u : ι → ℝ) (c : ι → ℕ) (i : ι) (x : ℝ) :
    x ∈ Ico (cellLower z l c i) (cellUpper z u c i) ↔ x ∈ shell z (c i) ∧ x ∈ Ico (l i) (u i) := by
  unfold cellLower cellUpper shell
  simp only [Set.mem_Ico, max_le_iff, lt_min_iff]
  tauto

set_option maxHeartbeats 1500000 in
private theorem anchor_one {ι : Type*} (z : ℝ) (hz : 1 ≤ z) (c : ι → ℕ) (i : ι) :
    1 ≤ z*2^(c i) := by exact one_le_mul_of_one_le_of_one_le hz (one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1500000 in
theorem cell_params {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z X : ℝ) (l u : ι → ℝ) (c : ι → ℕ) (hz : 1 ≤ z) (hc : c ∈ cells z X l u) :
    (∀ i, z ≤ z*2^(c i) ∧ z*2^(c i) ≤ X ∧ z*2^(c i) ≤ cellLower z l c i ∧
       cellLower z l c i ≤ cellUpper z u c i ∧ cellUpper z u c i ≤ 2*(z*2^(c i))) ∧
    (∏ i, z*2^(c i)) ≤ X := by
  have hh := Finset.mem_filter.mp hc
  have hprod := (Finset.mem_filter.mp hh.1).2
  refine ⟨fun i => ⟨?_,?_,le_max_left _ _,hh.2 i,?_⟩,hprod⟩
  · exact le_mul_of_one_le_right (zero_le_one.trans hz) (one_le_pow₀ (by norm_num))
  · apply le_trans ?_ hprod
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hb : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, z*2^(c j) := by
      rw [show (1 : ℝ) = ∏ _j ∈ (Finset.univ : Finset ι).erase i, (1 : ℝ) by simp]
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => anchor_one z hz c j)
    exact le_mul_of_one_le_left ((anchor_one z hz c i).trans' zero_le_one) hb
  · have hh := min_le_left (z*2^(c i+1)) (u i)
    exact hh.trans_eq (by rw [pow_succ]; ring)

set_option maxHeartbeats 1500000 in
def rawBox {ι : Type*} [Fintype ι] (z : ℝ) (l u : ι → ℝ) (x : ℝ) : Set (ι → ℝ) :=
  {p | (∀ i, z ≤ p i ∧ p i ∈ Ico (l i) (u i)) ∧ (∏ i, p i) ≤ x}

set_option maxHeartbeats 1500000 in
def cellBox {ι : Type*} [Fintype ι] (z : ℝ) (l u : ι → ℝ) (x : ℝ)
    (c : ι → ℕ) : Set (ι → ℝ) :=
  {p | (∀ i, p i ∈ Ico (cellLower z l c i) (cellUpper z u c i)) ∧ (∏ i, p i) ≤ x}

set_option maxHeartbeats 1500000 in
theorem partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z X : ℝ) (l u : ι → ℝ) (x : ℝ) (hz : 1 ≤ z) (hx : x ≤ X) :
    rawBox z l u x = ⋃ c ∈ cells z X l u, cellBox z l u x c := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨c,hc,_⟩ := prefixCells_exact z X p hz (fun i => (hp.1 i).1) (hp.2.trans hx)
    have hi (i : ι) : p i ∈ Ico (cellLower z l c i) (cellUpper z u c i) :=
      (mem_cell_iff ..).mpr ⟨hc.2 i,(hp.1 i).2⟩
    exact Set.mem_iUnion₂.mpr ⟨c,Finset.mem_filter.mpr ⟨hc.1, fun i => (hi i).1.trans (hi i).2.le⟩,
      ⟨hi,hp.2⟩⟩
  · intro hp
    obtain ⟨c,hc,hp⟩ := Set.mem_iUnion₂.mp hp
    have hp' (i : ι) := (mem_cell_iff z l u c i (p i)).mp (hp.1 i)
    exact ⟨fun i => ⟨(le_mul_of_one_le_right (zero_le_one.trans hz) (one_le_pow₀ (by norm_num))).trans
      (hp' i).1.1,(hp' i).2⟩, hp.2⟩

set_option maxHeartbeats 1500000 in
theorem cells_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z X : ℝ) (l u : ι → ℝ) (x : ℝ) (hz : 0 < z) :
    Set.Pairwise ((cells z X l u : Finset (ι → ℕ)) : Set (ι → ℕ)) (fun c c' => Disjoint (cellBox z l u x c) (cellBox z l u x c')) := by
  intro c _ c' _ hne
  refine Set.disjoint_left.mpr fun p hp hp' => hne ?_
  funext i
  exact shell_unique z hz ((mem_cell_iff z l u c i (p i)).mp (hp.1 i)).1
    ((mem_cell_iff z l u c' i (p i)).mp (hp'.1 i)).1

set_option maxHeartbeats 1500000 in
theorem cellBox_measurable {ι : Type*} [Fintype ι] (z : ℝ) (l u : ι → ℝ)
    (x : ℝ) (c : ι → ℕ) : MeasurableSet (cellBox z l u x c) := by
  have he : cellBox z l u x c =
      (Set.univ.pi fun i => Ico (cellLower z l c i) (cellUpper z u c i)) ∩
        ((fun p : ι → ℝ => ∏ i, p i) ⁻¹' Iic x) := by
    ext p
    exact and_congr Set.mem_univ_pi.symm Iff.rfl
  rw [he]
  exact (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).inter
    (measurableSet_Iic.preimage (by fun_prop))

set_option maxHeartbeats 1500000 in
theorem partition_integrals {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z X : ℝ) (l u : ι → ℝ) (x : ℝ) (hz : 1 ≤ z) (hx : x ≤ X)
    (f : (ι → ℝ) → ℂ) (hf : IntegrableOn f (rawBox z l u x)) :
    (∫ p in rawBox z l u x, f p) =
      ∑ c ∈ cells z X l u, ∫ p in cellBox z l u x c, f p := by
  have he := partition z X l u x hz hx
  rw [he]
  apply integral_biUnion_finset _ (fun c _ => cellBox_measurable z l u x c)
    (cells_disjoint z X l u x (zero_lt_one.trans_le hz))
  intro c hc
  apply hf.mono_set
  rw [he]
  exact fun p hp => Set.mem_iUnion₂.mpr ⟨c,hc,hp⟩

set_option maxHeartbeats 1500000 in
private theorem cells_sub_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z X : ℝ) (l u : ι → ℝ) : cells z X l u ⊆ prefixCells z X :=
  Finset.filter_subset _ _

set_option maxHeartbeats 1500000 in
theorem count_bound {k : ℕ} (z X : ℝ) (l u : Fin k → ℝ) :
    (cells z X l u).card ≤ (index z X + 1)^k := by
  refine (Finset.card_le_card (cells_sub_prefix z X l u)).trans ?_
  unfold prefixCells
  apply (Finset.card_filter_le _ _).trans
  rw [Fintype.card_piFinset]
  simp

set_option maxHeartbeats 1500000 in
theorem log_index_bound {z X : ℝ} (hz : 1 ≤ z) (hX : z ≤ X) :
    (index z X : ℝ) ≤ Real.log X / Real.log 2 := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hq : 1 ≤ X/z := (le_div_iff₀ hz0).mpr (by simpa)
  unfold index
  refine (Nat.floor_le (div_nonneg (Real.log_nonneg hq) hl.le)).trans ?_
  exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le hq)
    (div_le_self (hz0.trans_le hX).le hz)) hl.le

set_option maxHeartbeats 1500000 in
theorem logarithmic_box_iff {X p l u : ℝ} (hX : 1 < X) (hp : 0 < p) :
    Real.log p/Real.log X ∈ Ico l u ↔
      p ∈ Ico (Real.exp (l*Real.log X)) (Real.exp (u*Real.log X)) := by
  have hh : 0 < Real.log X := Real.log_pos hX
  simp only [Set.mem_Ico, le_div_iff₀ hh, div_lt_iff₀ hh,
    ← Real.le_log_iff_exp_le hp, ← Real.log_lt_iff_lt_exp hp]

end StepWindowDyadicAssembly
end
