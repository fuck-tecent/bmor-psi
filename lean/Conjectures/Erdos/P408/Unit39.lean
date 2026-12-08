import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
open scoped Matrix
variable {K: ℕ}
def freeRootModel (d: Data K) (Y d₀ u v r: ℝ): PosModel where
  Pos := ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)
  det z z' := z.1.1 * z'.1.2 - z.1.2 * z'.1.1
  FirstDvd _ _ := True
  ratio z := tau r (complement z.1) / tau r z.1
def dampDefect (q: ℝ) (N j: ℕ): ℝ := if j = 0 ∨ j = N then 1 - Real.sqrt q else 1 - q
def pathWeight (A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) {N: ℕ}
    (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d) : ℂ :=
  ∏ j : Fin N, (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ (path j.castSucc) (path j.succ)
def activeSet {M: PosModel} {x: ℝ} {d: Data K} {N: ℕ} (p: ℕ)
    (path : Fin (N + 1) → M.State x d) : Finset ℕ :=
  (univ.filter fun j : Fin (N + 1) => ∃ i h, (path j).1.2 i h = p).map Fin.valEmbedding
def pathLines {d: Data K} {Y d₀ u v r x: ℝ} {N: ℕ} (p: ℕ)
    (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d) (j : ℕ) : ℕ :=
  if h : j < N + 1 then lineOf p (path ⟨j, h⟩).1.1.1 else 0
def lineFactor {d: Data K} {Y d₀ u v r x: ℝ} {N: ℕ} (q: ℝ) (p: ℕ)
    (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d) (l : ℕ) : ℝ :=
  (∏ j ∈ activeSet p path, if l = pathLines p path j then 1 else 0) *
    ∏ j ∈ (range (N + 1)).filter (· ∉ activeSet p path),
      (1 - dampDefect q N j * if l = pathLines p path j then 1 else 0)
theorem primeFactor_eq_sum_lineFactor {d: Data K} {Y d₀ u v r x: ℝ} {N: ℕ} (q: ℝ) (p: ℕ)
    (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d) :
    primeFactor p N (pathLines p path) (dampDefect q N) (activeSet p path) =
      ((p : ℝ) + 1)⁻¹ * ∑ l ∈ range (p + 1), lineFactor q p path l :=
  rfl
section Root
variable {d: Data K} {Y d₀ u v r x: ℝ}
def RootValid (ℓ: ℕ → ℕ) (s: (freeRootModel d Y d₀ u v r).State x d): Prop :=
  ∀ i h, lineOf (s.1.2 i h) s.1.1.1 = ℓ (s.1.2 i h)
def toFree (ℓ: ℕ → ℕ) (s: (rootModel d Y d₀ u v r ℓ).State x d) :
    (freeRootModel d Y d₀ u v r).State x d :=
  ⟨s.1, by
    classical
    exact mem_filter.2 ⟨(mem_filter.1 s.2).1, fun _ _ => trivial⟩⟩
theorem toFree_injective (ℓ: ℕ → ℕ) :
    Function.Injective (toFree (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x) ℓ) :=
  fun _ _ h => Subtype.ext (Subtype.mk.inj h)
theorem mem_range_toFree_iff (ℓ: ℕ → ℕ) (s: (freeRootModel d Y d₀ u v r).State x d) :
    s ∈ Set.range (toFree ℓ) ↔ RootValid ℓ s := by
  classical
  constructor
  · rintro ⟨s, rfl⟩
    exact (mem_filter.1 s.2).2
  · intro hs
    exact ⟨⟨s.1, mem_filter.2 ⟨(mem_filter.1 s.2).1, hs⟩⟩, rfl⟩
open scoped Classical in
def validInd (ℓ: ℕ → ℕ) (s: (freeRootModel d Y d₀ u v r).State x d): ℂ :=
  if RootValid ℓ s then 1 else 0
open scoped Classical in
def lineWeight (q: ℝ) (ℓ: ℕ → ℕ) (s: (freeRootModel d Y d₀ u v r).State x d): ℂ :=
  if RootValid ℓ s then
    ((q ^ ((((rootModel d Y d₀ u v r ℓ).bandCount x d s.1.1 : ℝ) - K * (padCount x + 1)) / 2) :
      ℝ) : ℂ)
  else 0
theorem toFree_val (ℓ: ℕ → ℕ) (s: (rootModel d Y d₀ u v r ℓ).State x d) :
    (toFree ℓ s).1 = s.1 :=
  rfl
theorem freeRootModel_det (z z' : (freeRootModel d Y d₀ u v r).Pos) :
    (freeRootModel d Y d₀ u v r).det z z' = z.1.1 * z'.1.2 - z.1.2 * z'.1.1 :=
  rfl
theorem rootValid_toFree (ℓ: ℕ → ℕ) (s: (rootModel d Y d₀ u v r ℓ).State x d) :
    RootValid ℓ (toFree ℓ s) :=
  (mem_range_toFree_iff ℓ _).1 ⟨s, rfl⟩
theorem goodOp_toFree (ℓ: ℕ → ℕ) (s s' : (rootModel d Y d₀ u v r ℓ).State x d) :
    (rootModel d Y d₀ u v r ℓ).goodOp x d Y d₀ s s' =
      (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ (toFree ℓ s) (toFree ℓ s') := by
  simp only [PosModel.goodOp, Matrix.diagonal_apply, (toFree_injective ℓ).eq_iff]
  rfl
theorem symOp_toFree (ℓ: ℕ → ℕ) (s s' : (rootModel d Y d₀ u v r ℓ).State x d) :
    (rootModel d Y d₀ u v r ℓ).symOp x d s s' =
      (freeRootModel d Y d₀ u v r).symOp x d (toFree ℓ s) (toFree ℓ s') :=
  rfl
set_option maxHeartbeats 800000 in
theorem rowOp_toFree {q: ℝ} (hq: 0 < q) (A₀: ℝ) (ℓ: ℕ → ℕ)
    (s s' : (rootModel d Y d₀ u v r ℓ).State x d) :
    (rootModel d Y d₀ u v r ℓ).rowOp q A₀ x d Y d₀ s s' =
      (Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).rowOp 1 A₀ x d Y d₀ *
        Matrix.diagonal (lineWeight q ℓ) : Matrix _ _ ℂ) (toFree ℓ s) (toFree ℓ s') := by
  classical
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, PosModel.rowOp_eq_damp _ hq]
  simp only [lineWeight, rootValid_toFree, ite_true, toFree_val]
  simp only [PosModel.rowOp, one_rpow] <;> rfl
theorem rootValid_iff_of_perm (ℓ: ℕ → ℕ) {s s' : (freeRootModel d Y d₀ u v r).State x d}
    (hpos : s.1.1 = s'.1.1) (σ : Fin K → Equiv.Perm (Fin (padCount x + 1)))
    (hσ : ∀ i, s'.1.2 i = s.1.2 i ∘ σ i) : RootValid ℓ s' ↔ RootValid ℓ s := by
  simp only [RootValid, ← hpos, hσ, Function.comp_apply]
  exact ⟨fun h i k => by simpa using h i ((σ i).symm k), fun h i k => h i (σ i k)⟩
theorem symOp_mul_lineWeight (q: ℝ) (ℓ: ℕ → ℕ) :
    (freeRootModel d Y d₀ u v r).symOp x d * Matrix.diagonal (lineWeight q ℓ) =
      Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).symOp x d := by
  classical
  ext s s'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : s.1.1 = s'.1.1 ∧
      ∃ σ : Fin K → Equiv.Perm (Fin (padCount x + 1)), ∀ i, s'.1.2 i = s.1.2 i ∘ σ i
  · obtain ⟨hpos, σ, hσ⟩ := h
    have hw : lineWeight q ℓ s' = lineWeight q ℓ s := by
      simp only [lineWeight, rootValid_iff_of_perm ℓ hpos σ hσ, ← hpos]
    rw [hw, mul_comm]
  · simp only [PosModel.symOp, h, ite_false, zero_mul, mul_zero]
theorem goodOp_mul_lineWeight (q: ℝ) (ℓ: ℕ → ℕ) :
    (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ * Matrix.diagonal (lineWeight q ℓ) =
      Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ := by
  simp only [PosModel.goodOp, Matrix.diagonal_mul_diagonal, mul_comm]
theorem validInd_mul_lineWeight (q: ℝ) (ℓ: ℕ → ℕ) :
    Matrix.diagonal (validInd (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x) ℓ) * Matrix.diagonal (lineWeight q ℓ) = Matrix.diagonal (lineWeight q ℓ) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  simp only [validInd, lineWeight]
  split_ifs <;> simp
theorem lineWeight_mul_validInd (q: ℝ) (ℓ: ℕ → ℕ) :
    Matrix.diagonal (lineWeight q ℓ) * Matrix.diagonal (validInd (d := d) (Y := Y) (d₀ := d₀)
      (u := u) (v := v) (r := r) (x := x) ℓ) = Matrix.diagonal (lineWeight q ℓ) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  simp only [validInd, lineWeight]
  split_ifs <;> simp
theorem rootModel_edgeOp_eq {q: ℝ} (hq: 0 < q) (A₀: ℝ) (ℓ: ℕ → ℕ)
    (s s' : (rootModel d Y d₀ u v r ℓ).State x d) :
    (rootModel d Y d₀ u v r ℓ).edgeOp q A₀ x d Y d₀ s s' =
      (Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ *
        Matrix.diagonal (lineWeight q ℓ) : Matrix _ _ ℂ) (toFree ℓ s) (toFree ℓ s') := by
  have hv : ∀ s : (rootModel d Y d₀ u v r ℓ).State x d, validInd ℓ (toFree ℓ s) = 1 := fun s => by
    rw [validInd, ite_eq_left (rootValid_toFree ℓ s)]
  have hv₀ : ∀ k ∉ Set.range (toFree (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x) ℓ), validInd ℓ k = 0 := fun k hk => by
    rw [validInd, ite_eq_right (mt (mem_range_toFree_iff ℓ k).2 hk)]
  have hι := toFree_injective (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
    (x := x) ℓ
  have h₁ := mul_apply_eq_restrict hι hv hv₀ (goodOp_toFree ℓ) (symOp_toFree ℓ)
  have h₂ := mul_apply_eq_restrict hι hv hv₀ h₁ (rowOp_toFree hq A₀ ℓ)
  have h₃ := mul_apply_eq_restrict hι hv hv₀ h₂ (symOp_toFree ℓ)
  have h₄ := mul_apply_eq_restrict hι hv hv₀ h₃ (goodOp_toFree ℓ)
  rw [PosModel.edgeOp, h₄, edge_restrict_eq (goodOp_mul_lineWeight q ℓ)
    (symOp_mul_lineWeight q ℓ) (validInd_mul_lineWeight q ℓ) (lineWeight_mul_validInd q ℓ)]
  rfl
def inactiveHits (ℓ: ℕ → ℕ) (s: (freeRootModel d Y d₀ u v r).State x d): ℕ :=
  (((bandPrimes x d).filter fun p => ¬∃ i h, s.1.2 i h = p).filter
    fun p => ℓ p = lineOf p s.1.1.1).card
theorem card_filter_listed (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (s : (freeRootModel d Y d₀ u v r).State x d) :
    ((bandPrimes x d).filter fun p => ∃ i h, s.1.2 i h = p).card = K * (padCount x + 1) := by
  classical
  have hs := (freeRootModel d Y d₀ u v r).mem_lists s
  have hunion : ((bandPrimes x d).filter fun p => ∃ i h, s.1.2 i h = p) =
      univ.biUnion fun i => univ.image (s.1.2 i) := by
    ext p
    simp only [bandPrimes, mem_filter, mem_biUnion, mem_univ, true_and, mem_image]
    exact ⟨fun h => h.2, fun ⟨i, h, hp⟩ => ⟨⟨i, hp ▸ mem_band_of_mem_lists hs i h⟩, i, h, hp⟩⟩
  rw [hunion, card_biUnion fun i _ j _ hij => (hdisj i j hij).mono
    (image_subset_iff.2 fun h _ => mem_band_of_mem_lists hs i h)
    (image_subset_iff.2 fun h _ => mem_band_of_mem_lists hs j h)]
  simp only [card_image_of_injective _ (injective_of_mem_lists hs _), card_univ,
    Fintype.card_fin, sum_const, smul_eq_mul]
theorem bandCount_eq (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (ℓ : ℕ → ℕ) {s : (freeRootModel d Y d₀ u v r).State x d} (hs : RootValid ℓ s) :
    (rootModel d Y d₀ u v r ℓ).bandCount x d s.1.1 = inactiveHits ℓ s + K * (padCount x + 1) := by
  classical
  have hω : (rootModel d Y d₀ u v r ℓ).bandCount x d s.1.1 =
      ((bandPrimes x d).filter fun p => ℓ p = lineOf p s.1.1.1).card := by
    simp only [PosModel.bandCount]
    rw [bandPrimes, filter_biUnion, card_biUnion fun i _ j _ hij =>
      (hdisj i j hij).mono (filter_subset _ _) (filter_subset _ _)]
    refine sum_congr rfl fun i _ => congrArg card (filter_congr fun p _ => ?_)
    exact eq_comm
  have hlisted : (((bandPrimes x d).filter fun p => ℓ p = lineOf p s.1.1.1).filter
      fun p => ∃ i h, s.1.2 i h = p) = (bandPrimes x d).filter fun p => ∃ i h, s.1.2 i h = p := by
    rw [filter_comm]
    refine filter_true_of_mem fun p hp => ?_
    obtain ⟨i, h, rfl⟩ := (mem_filter.1 hp).2
    exact (hs i h).symm
  rw [hω, ← card_filter_add_card_filter_not (fun p => ∃ i h, s.1.2 i h = p), hlisted,
    card_filter_listed hdisj s, inactiveHits, filter_comm, add_comm]
theorem lineWeight_of_valid {q: ℝ} (hq: 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) (ℓ : ℕ → ℕ)
    {s : (freeRootModel d Y d₀ u v r).State x d} (hs : RootValid ℓ s) :
    lineWeight q ℓ s = ((Real.sqrt q ^ inactiveHits ℓ s : ℝ) : ℂ) := by
  rw [lineWeight, ite_eq_left hs, bandCount_eq hdisj ℓ hs]
  push_cast
  rw [show ((inactiveHits ℓ s : ℝ) + K * (padCount x + 1) - K * (padCount x + 1)) / 2 =
    (1 / 2 : ℝ) * inactiveHits ℓ s by ring, rpow_mul hq.le, ← sqrt_eq_rpow, rpow_natCast]
  norm_cast
open scoped Classical in
theorem prod_visit_eq (ℓ: ℕ → ℕ) (s: (freeRootModel d Y d₀ u v r).State x d)
    {A : ℕ → Prop} [DecidablePred A] (hA : ∀ p, A p ↔ ∃ i h, s.1.2 i h = p) {L : ℕ → ℕ}
    (hL : ∀ p, L p = lineOf p s.1.1.1) {η Q : ℝ} (hη : η = 1 - Q) :
    ∏ p ∈ bandPrimes x d, (if A p then (if ℓ p = L p then (1 : ℝ) else 0)
      else 1 - η * if ℓ p = L p then 1 else 0) =
      if RootValid ℓ s then Q ^ inactiveHits ℓ s else 0 := by
  classical
  have hvisit : ∀ p, (if A p then (if ℓ p = L p then (1 : ℝ) else 0)
      else 1 - η * if ℓ p = L p then 1 else 0) =
      if ∃ i h, s.1.2 i h = p then (if ℓ p = lineOf p s.1.1.1 then 1 else 0)
      else if ℓ p = lineOf p s.1.1.1 then Q else 1 := fun p => by
    rw [hL, hη]
    by_cases hp : A p
    · rw [ite_eq_left hp, ite_eq_left ((hA p).1 hp)]
    · rw [ite_eq_right hp, ite_eq_right (mt (hA p).2 hp)]
      split_ifs <;> ring
  unfold inactiveHits
  simp only [hvisit]
  rw [prod_ite, prod_boole, prod_ite, prod_const, prod_const_one, mul_one, boole_mul]
  refine if_congr ⟨fun h i k => ?_, fun h p hp => ?_⟩ rfl rfl
  · refine (h _ (mem_filter.2 ⟨?_, i, k, rfl⟩)).symm
    exact mem_biUnion.2 ⟨i, mem_univ _,
      mem_band_of_mem_lists ((freeRootModel d Y d₀ u v r).mem_lists s) i k⟩
  · obtain ⟨i, k, rfl⟩ := (mem_filter.1 hp).2
    exact (h i k).symm
theorem mem_activeSet {M: PosModel} {N: ℕ} (p: ℕ) (path: Fin (N + 1) → M.State x d)
    (j : Fin (N + 1)) : (j : ℕ) ∈ activeSet p path ↔ ∃ i h, (path j).1.2 i h = p := by
  simp [activeSet, Fin.val_inj]
theorem activeSet_subset {M: PosModel} {N: ℕ} (p: ℕ) (path: Fin (N + 1) → M.State x d) :
    activeSet p path ⊆ range (N + 1) := by
  intro j hj
  obtain ⟨j, -, rfl⟩ := mem_map.1 hj
  exact mem_range.2 j.2
theorem pathLines_val {N: ℕ} (p: ℕ) (path: Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d)
    (j : Fin (N + 1)) : pathLines p path j = lineOf p (path j).1.1.1 := by
  simp [pathLines, j.isLt]
theorem lineFactor_eq_prod {N: ℕ} (q: ℝ) (p: ℕ)
    (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d) (l : ℕ) :
    lineFactor q p path l = ∏ j ∈ range (N + 1), if j ∈ activeSet p path then
      (if l = pathLines p path j then 1 else 0)
      else 1 - dampDefect q N j * if l = pathLines p path j then 1 else 0 := by
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.2 (activeSet_subset p path), lineFactor]
theorem prod_lineWeight_eq {q: ℝ} (hq: 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) {N : ℕ} (hN : 0 < N)
    (ℓ : ℕ → ℕ) (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d) :
    ∏ j : Fin N, lineWeight q ℓ (path j.castSucc) * lineWeight q ℓ (path j.succ) =
      ((∏ p ∈ bandPrimes x d, lineFactor q p path (ℓ p) : ℝ) : ℂ) := by
  have hends : ∏ j : Fin N, lineWeight q ℓ (path j.castSucc) * lineWeight q ℓ (path j.succ) =
      ∏ j : Fin (N + 1), (if j ≠ Fin.last N then lineWeight q ℓ (path j) else 1) *
        (if j ≠ 0 then lineWeight q ℓ (path j) else 1) := by
    rw [prod_mul_distrib, prod_mul_distrib]
    congr 1
    · rw [Fin.prod_univ_castSucc]
      simp [(Fin.castSucc_lt_last _).ne]
    · rw [Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero]
  rw [hends]
  simp only [lineFactor_eq_prod]
  rw [prod_comm, prod_range, Complex.ofReal_prod]
  refine prod_congr rfl fun j _ => ?_
  have hη : dampDefect q N j = 1 - if (j : ℕ) = 0 ∨ (j : ℕ) = N then Real.sqrt q else q := by
    unfold dampDefect
    split_ifs <;> ring
  rw [prod_visit_eq ℓ (path j) (fun p => mem_activeSet p path j) (fun p => pathLines_val p path j)
    hη]
  have hlast : Fin.last N ≠ 0 := Fin.ext_iff.not.2 (by simp; omega)
  by_cases hs : RootValid ℓ (path j)
  · rw [lineWeight_of_valid hq hdisj ℓ hs, ite_eq_left hs]
    by_cases h0 : j = 0
    · simp [h0, hlast.symm]
    by_cases hl : j = Fin.last N
    · simp [hl, hlast]
    have hint : ¬((j : ℕ) = 0 ∨ (j : ℕ) = N) := by
      rintro (h | h)
      · exact h0 (Fin.ext h)
      · exact hl (Fin.ext h)
    rw [ite_eq_left hl, ite_eq_left h0, ite_eq_right hint, ← Complex.ofReal_mul, ← mul_pow,
      Real.mul_self_sqrt hq.le]
  · rw [lineWeight, ite_eq_right hs, ite_eq_right hs]
    by_cases hj : j = 0
    · simp [hj, hlast.symm]
    · simp [hj]
theorem star_lineWeight (q: ℝ) (ℓ: ℕ → ℕ) :
    star (lineWeight (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r) (x := x) q ℓ) =
      lineWeight q ℓ := by
  funext s
  rw [Pi.star_apply, lineWeight]
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _
theorem conjTranspose_lineEdge (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (q A₀ : ℝ) (ℓ : ℕ → ℕ) :
    (Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ *
      Matrix.diagonal (lineWeight q ℓ))ᴴ =
      Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ *
        Matrix.diagonal (lineWeight q ℓ) := by
  have hdet : ∀ P Q, (freeRootModel d Y d₀ u v r).det Q P =
      -(freeRootModel d Y d₀ u v r).det P Q := fun P Q => by
    rw [freeRootModel_det, freeRootModel_det]
    ring
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
    star_lineWeight, PosModel.conjTranspose_edgeOp _ hdet hdisj, mul_assoc]
end Root
theorem rootMoment_eq_sum_lineFactor {q A₀ x: ℝ} (hq: 0 < q) {d: Data K} {Y d₀ u v r: ℝ}
    (hR : 0 < momentPower x) (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (ℓ : ℕ → ℕ) :
    rootMoment q A₀ x d Y d₀ u v r ℓ =
      (stateMass x d : ℂ) *
        ∑ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
          (if (path 0).1.1.1 = (1, 0) ∧ (path (Fin.last _)).1.1.1 = (1, 0) then (1 : ℂ) else 0) *
            pathWeight A₀ x d Y d₀ u v r path *
            ∏ p ∈ bandPrimes x d, (lineFactor q p path (ℓ p) : ℂ) := by
  set B : Matrix _ _ ℂ := Matrix.diagonal (lineWeight q ℓ) *
    (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ * Matrix.diagonal (lineWeight q ℓ) with hB
  have hι := toFree_injective (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
    (x := x) ℓ
  have hA := rootModel_edgeOp_eq (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
    (x := x) hq A₀ ℓ
  have hAH : ((rootModel d Y d₀ u v r ℓ).edgeOp q A₀ x d Y d₀)ᴴ =
      (rootModel d Y d₀ u v r ℓ).edgeOp q A₀ x d Y d₀ := by
    ext s s'
    rw [Matrix.conjTranspose_apply, hA, hA, ← Matrix.conjTranspose_apply B,
      conjTranspose_lineEdge hdisj]
  have hw₀ : ∀ k ∉ Set.range (toFree (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x) ℓ), lineWeight q ℓ k = 0 := fun k hk => by
    rw [lineWeight, ite_eq_right (mt (mem_range_toFree_iff ℓ k).2 hk)]
  have hrow : ∀ k ∉ Set.range (toFree ℓ), ∀ j, B k j = 0 := fun k hk j => by
    rw [hB, Matrix.mul_diagonal, Matrix.diagonal_mul, hw₀ k hk, zero_mul, zero_mul]
  have hcol : ∀ k ∉ Set.range (toFree ℓ), ∀ i, B i k = 0 := fun k hk i => by
    rw [hB, Matrix.mul_diagonal, hw₀ k hk, mul_zero]
  have hpath : ∀ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
      ∏ j : Fin (2 * momentPower x), B (path j.castSucc) (path j.succ) =
        pathWeight A₀ x d Y d₀ u v r path *
          ∏ p ∈ bandPrimes x d, (lineFactor q p path (ℓ p) : ℂ) := fun path => by
    rw [← Complex.ofReal_prod, ← prod_lineWeight_eq hq hdisj (by omega) ℓ path, pathWeight,
      ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [hB, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  by_cases h₀ : ((1 : ℤ), (0 : ℤ)) ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r
  · simp only [rootMoment, h₀, ↓reduceDIte]
    simp only [PosModel.moment]
    rw [hAH, ← sq, ← pow_mul]
    congr 1
    set g : (freeRootModel d Y d₀ u v r).State x d → (freeRootModel d Y d₀ u v r).State x d → ℂ :=
      fun b b' => if b.1.1.1 = (1, 0) ∧ b'.1.1.1 = (1, 0) then 1 else 0
    have hpaths : ∑ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
        (if (path 0).1.1.1 = (1, 0) ∧ (path (Fin.last _)).1.1.1 = (1, 0) then (1 : ℂ) else 0) *
          pathWeight A₀ x d Y d₀ u v r path *
          ∏ p ∈ bandPrimes x d, (lineFactor q p path (ℓ p) : ℂ) =
        ∑ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
          g (path 0) (path (Fin.last _)) *
            ∏ j : Fin (2 * momentPower x), B (path j.castSucc) (path j.succ) :=
      sum_congr rfl fun path _ => by rw [mul_assoc, hpath]
    rw [hpaths, ← sum_mul_pow_apply B _ g,
      ← sum_mul_pow_apply_eq_restrict hι hA hrow hcol (by omega) g]
    refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
    change _ = (if s.1.1.1 = (1, 0) ∧ s'.1.1.1 = (1, 0) then (1 : ℂ) else 0) * _
    by_cases h : s.1.1.1 = (1, 0) ∧ s'.1.1.1 = (1, 0)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Subtype.ext h.1, Subtype.ext h.2⟩),
        ite_eq_left h, one_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨congrArg Subtype.val h'.1,
        congrArg Subtype.val h'.2⟩), ite_eq_right h, zero_mul]
  ·
    simp only [rootMoment, h₀, ↓reduceDIte]
    rw [sum_eq_zero fun path _ => ?_, mul_zero]
    rw [ite_eq_right fun h : (path 0).1.1.1 = (1, 0) ∧ _ => h₀ (h.1 ▸ (path 0).1.1.2), zero_mul,
      zero_mul]
theorem lineAverage_rootMoment_eq {q A₀ x: ℝ} (hq: 0 < q) {d: Data K} {Y d₀ u v r: ℝ}
    (hR : 0 < momentPower x) (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) :
    lineAverage x d (rootMoment q A₀ x d Y d₀ u v r) =
      (stateMass x d : ℂ) *
        ∑ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
          (if (path 0).1.1.1 = (1, 0) ∧ (path (Fin.last _)).1.1.1 = (1, 0) then (1 : ℂ) else 0) *
            pathWeight A₀ x d Y d₀ u v r path *
            ∏ p ∈ bandPrimes x d,
              (primeFactor p (2 * momentPower x) (pathLines p path)
                (dampDefect q (2 * momentPower x)) (activeSet p path) : ℂ) := by
  have hprime : ∀ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
      ∏ p ∈ bandPrimes x d, (primeFactor p (2 * momentPower x) (pathLines p path)
        (dampDefect q (2 * momentPower x)) (activeSet p path) : ℂ) =
      lineAverage x d fun ℓ => ∏ p ∈ bandPrimes x d, (lineFactor q p path (ℓ p) : ℂ) :=
    fun path => by
      rw [lineAverage_prod x d fun p l => (lineFactor q p path l : ℂ)]
      refine prod_congr rfl fun p _ => ?_
      rw [primeFactor_eq_sum_lineFactor]
      push_cast
      rfl
  rw [funext (rootMoment_eq_sum_lineFactor (A₀ := A₀) (d := d) (Y := Y) (d₀ := d₀) (u := u)
    (v := v) (r := r) hq hR hdisj)]
  simp only [hprime, lineAverage, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Erdos408.OneSided
end
end

section
namespace Erdos408.OneSided
open Finset
variable {ι κ γ: Type*} [Fintype ι] [Fintype κ]
noncomputable def wnormSq (μ : ι → ℝ) (f : ι → ℂ) : ℝ := ∑ i, μ i * ‖f i‖ ^ 2
def NormLe (μ: ι → ℝ) (ν: κ → ℝ) (T: (κ → ℂ) → ι → ℂ) (c: ℝ): Prop :=
  ∀ f, wnormSq μ (T f) ≤ c ^ 2 * wnormSq ν f
def choiceOp (cs: Finset γ) (a: ι → γ → ℂ) (out: ι → γ → κ) (f: κ → ℂ): ι → ℂ :=
  fun i => ∑ c ∈ cs, a i c * f (out i c)
theorem NormLe.comp {ρ: Type*} [Fintype ρ] {μ: ι → ℝ} {ν: κ → ℝ} {σ: ρ → ℝ}
    {S : (κ → ℂ) → ι → ℂ} {T : (ρ → ℂ) → κ → ℂ} {a b : ℝ} (hS : NormLe μ ν S a)
    (hT : NormLe ν σ T b) : NormLe μ σ (S ∘ T) (a * b) := fun f => by
  calc wnormSq μ (S (T f)) ≤ a ^ 2 * wnormSq ν (T f) := hS _
    _ ≤ a ^ 2 * (b ^ 2 * wnormSq σ f) := by gcongr; exact hT f
    _ = (a * b) ^ 2 * wnormSq σ f := by ring
theorem normLe_choiceOp [DecidableEq κ] {cs: Finset γ} {a: ι → γ → ℂ} {out: ι → γ → κ} {μ: ι → ℝ}
    {ν : κ → ℝ} {h : ι → ℝ} {h' : κ → ℝ} {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hμ : ∀ i, 0 ≤ μ i) (hh' : ∀ j, 0 < h' j)
    (hrow : ∀ i, ∑ c ∈ cs, ‖a i c‖ * h' (out i c) ≤ R * h i)
    (hcol : ∀ j, ∑ i, ∑ c ∈ cs with out i c = j, μ i * ‖a i c‖ * h i ≤ C * (ν j * h' j)) :
    NormLe μ ν (choiceOp cs a out) (Real.sqrt (R * C)) := by
  intro f
  rw [Real.sq_sqrt (mul_nonneg hR hC)]
  have hpt : ∀ i, ‖choiceOp cs a out f i‖ ^ 2 ≤
      R * h i * ∑ c ∈ cs, ‖a i c‖ * ‖f (out i c)‖ ^ 2 / h' (out i c) := by
    intro i
    have h1 : ‖choiceOp cs a out f i‖ ≤ ∑ c ∈ cs, ‖a i c‖ * ‖f (out i c)‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      exact sum_congr rfl fun c _ => norm_mul _ _
    have h2 : (∑ c ∈ cs, ‖a i c‖ * ‖f (out i c)‖) ^ 2 ≤
        (∑ c ∈ cs, ‖a i c‖ * h' (out i c)) *
          ∑ c ∈ cs, ‖a i c‖ * ‖f (out i c)‖ ^ 2 / h' (out i c) := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun c _ => ?_) (fun c _ => ?_)
        (fun c _ => ?_)
      · exact mul_nonneg (norm_nonneg _) (hh' _).le
      · exact div_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (hh' _).le
      · rw [show ‖a i c‖ * h' (out i c) * (‖a i c‖ * ‖f (out i c)‖ ^ 2 / h' (out i c)) =
            (‖a i c‖ * ‖f (out i c)‖) ^ 2 by field_simp [(hh' (out i c)).ne']]
    have h3 : 0 ≤ ∑ c ∈ cs, ‖a i c‖ * ‖f (out i c)‖ ^ 2 / h' (out i c) :=
      sum_nonneg fun c _ => div_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (hh' _).le
    calc ‖choiceOp cs a out f i‖ ^ 2 ≤ (∑ c ∈ cs, ‖a i c‖ * ‖f (out i c)‖) ^ 2 := by
          gcongr
      _ ≤ _ := h2
      _ ≤ R * h i * ∑ c ∈ cs, ‖a i c‖ * ‖f (out i c)‖ ^ 2 / h' (out i c) := by
          gcongr; exact hrow i
  calc wnormSq μ (choiceOp cs a out f)
      ≤ ∑ i, μ i * (R * h i * ∑ c ∈ cs, ‖a i c‖ * ‖f (out i c)‖ ^ 2 / h' (out i c)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hμ i)
    _ = R * ∑ i, ∑ c ∈ cs, μ i * ‖a i c‖ * h i * (‖f (out i c)‖ ^ 2 / h' (out i c)) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun c _ => ?_
        ring
    _ = R * ∑ j, ‖f j‖ ^ 2 / h' j *
          ∑ i, ∑ c ∈ cs with out i c = j, μ i * ‖a i c‖ * h i := by
        congr 1
        simp_rw [Finset.mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_fiberwise cs (out i)
          (fun c => μ i * ‖a i c‖ * h i * (‖f (out i c)‖ ^ 2 / h' (out i c)))]
        refine sum_congr rfl fun j _ => sum_congr rfl fun c hc => ?_
        rw [(mem_filter.1 hc).2]
        ring
    _ ≤ R * ∑ j, ‖f j‖ ^ 2 / h' j * (C * (ν j * h' j)) := by
        gcongr with j
        · exact div_nonneg (sq_nonneg _) (hh' j).le
        · exact hcol j
    _ = R * C * wnormSq ν f := by
        rw [wnormSq, mul_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        field_simp [(hh' j).ne']
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset
variable {X: Type*} [Fintype X] [DecidableEq X]
def memSize (S: X → ℕ): ℕ := ∑ x, S x
def memStates (B: ℕ): Finset (X → ℕ) :=
  (Fintype.piFinset fun _ => range (B + 1)).filter fun S => memSize S ≤ B
omit [DecidableEq X] in
theorem le_memSize (S: X → ℕ) (x: X): S x ≤ memSize S :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
theorem mem_memStates {B: ℕ} {S: X → ℕ}: S ∈ memStates B ↔ memSize S ≤ B := by
  simp only [memStates, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h x
  have := le_memSize S x
  omega
abbrev MemState (X: Type*) [Fintype X] [DecidableEq X] (B: ℕ) := ↥(memStates (X := X) B)
noncomputable def memWeight (ν : X → ℝ) (S : X → ℕ) : ℝ := ∏ x, ν x ^ S x / (S x).factorial
omit [DecidableEq X] in
theorem memWeight_nonneg {ν: X → ℝ} (hν: ∀ x, 0 ≤ ν x) (S: X → ℕ): 0 ≤ memWeight ν S :=
  prod_nonneg fun x _ => div_nonneg (pow_nonneg (hν x) _) (Nat.cast_nonneg _)
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset
variable {X: Type*} [Fintype X] [DecidableEq X]
def multBox (B: ℕ): Finset (X → ℕ) := Fintype.piFinset fun _ => range (B + 1)
theorem sum_multBox_prod (B: ℕ) (G: X → ℕ → ℕ → ℝ) :
    ∑ c ∈ multBox B ×ˢ multBox B, ∏ x, G x (c.1 x) (c.2 x) =
      ∏ x, ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1), G x d n := by
  rw [sum_product]
  have h₁ : ∀ D : X → ℕ, ∑ N ∈ multBox B, ∏ x, G x (D x) (N x) =
      ∏ x, ∑ n ∈ range (B + 1), G x (D x) n := fun D =>
    (prod_univ_sum (fun _ => range (B + 1)) fun x n => G x (D x) n).symm
  simp_rw [h₁]
  exact (prod_univ_sum (fun _ => range (B + 1)) fun x d => ∑ n ∈ range (B + 1), G x d n).symm
omit [Fintype X] [DecidableEq X] in
theorem sum_binom_exp_le {B s: ℕ} {a b e: ℝ} (P: Prop) [Decidable P] (ha: 0 ≤ a)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hab : a + b ≤ 1) (hs : s ≤ B) (hP : ¬P → s = 0) :
    ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1),
        (if d ≤ s ∧ (P ∨ n = 0) then
          s.choose d * a ^ d * b ^ (s - d) * (e ^ n / n.factorial) else 0) ≤
      if P then Real.exp e else 1 := by
  by_cases hP' : P
  · simp only [hP', true_or, and_true, ite_true]
    have h₁ : ∀ d ∈ range (B + 1), ∑ n ∈ range (B + 1),
        (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) * (e ^ n / n.factorial) else 0) =
        (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) else 0) *
          ∑ n ∈ range (B + 1), e ^ n / n.factorial := by
      intro d _
      split_ifs <;> simp [mul_sum]
    rw [sum_congr rfl h₁, ← sum_mul]
    have h₂ : ∑ d ∈ range (B + 1), (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) else 0) =
        (a + b) ^ s := by
      rw [← sum_filter, add_pow]
      have : (range (B + 1)).filter (· ≤ s) = range (s + 1) := by
        ext d; simp only [mem_filter, mem_range]; omega
      rw [this]
      exact sum_congr rfl fun d _ => by ring
    rw [h₂]
    calc (a + b) ^ s * ∑ n ∈ range (B + 1), e ^ n / n.factorial
        ≤ 1 * Real.exp e :=
          mul_le_mul (pow_le_one₀ (add_nonneg ha hb) hab) (Real.sum_le_exp_of_nonneg he _)
            (sum_nonneg fun n _ => div_nonneg (pow_nonneg he _) (Nat.cast_nonneg _)) zero_le_one
      _ = Real.exp e := one_mul _
  · have hs0 := hP hP'
    subst hs0
    simp only [hP', false_or, nonpos_iff_eq_zero, ite_false]
    rw [sum_eq_single 0, sum_eq_single 0]
    · simp
    · intro n _ hn; simp [hn]
    · intro h; simp at h
    · intro d _ hd
      exact sum_eq_zero fun n _ => ite_eq_right fun h => hd h.1
    · intro h; simp at h
section Ghost
variable (hit: X → Prop) [DecidablePred hit]
def hitPart (S: X → ℕ) (x: X): ℕ := if hit x then S x else 0
def GhostValid (B: ℕ) (S: X → ℕ) (c: (X → ℕ) × (X → ℕ)): Prop :=
  (∀ x, c.1 x ≤ hitPart hit S x) ∧ (∀ x, ¬ hit x → c.2 x = 0) ∧
    memSize (fun x => S x - c.1 x + c.2 x) ≤ B
instance (B : ℕ) (S : X → ℕ) (c : (X → ℕ) × (X → ℕ)) : Decidable (GhostValid hit B S c) := by
  unfold GhostValid; infer_instance
variable (ν: X → ℝ) (del surv: ℝ) (cre: X → ℝ)
noncomputable def ghostFactor (x : X) (h d n : ℕ) : ℝ :=
  h.choose d * del ^ d * surv ^ (h - d) * (cre x * ν x) ^ n / n.factorial
noncomputable def ghostCoef (B : ℕ) (S : MemState X B) (c : (X → ℕ) × (X → ℕ)) : ℂ :=
  if GhostValid hit B S.1 c then
    ((∏ x, ghostFactor ν del surv cre x (hitPart hit S.1 x) (c.1 x) (c.2 x) : ℝ) : ℂ)
  else 0
def ghostOut (B: ℕ) (S: MemState X B) (c: (X → ℕ) × (X → ℕ)): MemState X B :=
  if hc : GhostValid hit B S.1 c then
    ⟨fun x => S.1 x - c.1 x + c.2 x, mem_memStates.2 hc.2.2⟩
  else S
noncomputable def ghostOp (B : ℕ) : (MemState X B → ℂ) → MemState X B → ℂ :=
  choiceOp (multBox B ×ˢ multBox B) (ghostCoef hit ν del surv cre B) (ghostOut hit B)
variable {hit ν del surv cre}
omit [Fintype X] [DecidableEq X] in
theorem abs_ghostFactor (hν: ∀ x, 0 ≤ ν x) (hsurv: 0 ≤ surv) (x: X) (h d n: ℕ) :
    |ghostFactor ν del surv cre x h d n| =
      h.choose d * |del| ^ d * surv ^ (h - d) * (|cre x| * ν x) ^ n / n.factorial := by
  simp only [ghostFactor, abs_div, abs_mul, abs_pow, Nat.abs_cast, abs_of_nonneg hsurv,
    abs_of_nonneg (hν x)]
theorem norm_ghostCoef (hν: ∀ x, 0 ≤ ν x) (hsurv: 0 ≤ surv) {B: ℕ} (S: MemState X B)
    {c : (X → ℕ) × (X → ℕ)} (hc : GhostValid hit B S.1 c) :
    ‖ghostCoef hit ν del surv cre B S c‖ = ∏ x, (hitPart hit S.1 x).choose (c.1 x) *
      |del| ^ c.1 x * surv ^ (hitPart hit S.1 x - c.1 x) * (|cre x| * ν x) ^ c.2 x /
        (c.2 x).factorial := by
  rw [ghostCoef, ite_eq_left hc, Complex.norm_real, Real.norm_eq_abs, abs_prod]
  exact prod_congr rfl fun x _ => abs_ghostFactor hν hsurv x _ _ _
theorem ghost_row (hν: ∀ x, 0 ≤ ν x) (hsurv: 0 ≤ surv) {v₀: ℝ} (hv₀: 0 < v₀)
    (hdel : surv + |del| / v₀ ≤ 1) {B : ℕ} (S : MemState X B) :
    ∑ c ∈ multBox B ×ˢ multBox B,
        ‖ghostCoef hit ν del surv cre B S c‖ * v₀ ^ memSize (ghostOut hit B S c).1 ≤
      Real.exp (v₀ * ∑ x with hit x, |cre x| * ν x) * v₀ ^ memSize S.1 := by
  set G : X → ℕ → ℕ → ℝ := fun x d n =>
    if d ≤ hitPart hit S.1 x ∧ (hit x ∨ n = 0) then
      (hitPart hit S.1 x).choose d * (|del| / v₀) ^ d * surv ^ (hitPart hit S.1 x - d) *
        ((|cre x| * ν x * v₀) ^ n / n.factorial)
    else 0 with hG
  have hG0 : ∀ x d n, 0 ≤ G x d n := by
    intro x d n
    simp only [hG]
    split_ifs
    · have := hν x
      positivity
    · exact le_rfl
  have hterm : ∀ c ∈ multBox B ×ˢ multBox B,
      ‖ghostCoef hit ν del surv cre B S c‖ * v₀ ^ memSize (ghostOut hit B S c).1 ≤
        v₀ ^ memSize S.1 * ∏ x, G x (c.1 x) (c.2 x) := by
    intro c _
    by_cases hc : GhostValid hit B S.1 c
    · rw [norm_ghostCoef hν hsurv S hc, ghostOut, dite_eq_left hc]
      simp only [memSize]
      rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib,
        ← prod_mul_distrib]
      refine le_of_eq (prod_congr rfl fun x _ => ?_)
      have hd := hc.1 x
      have hn : hit x ∨ c.2 x = 0 := by
        by_cases hx : hit x
        · exact Or.inl hx
        · exact Or.inr (hc.2.1 x hx)
      have hhs : hitPart hit S.1 x ≤ S.1 x := by
        unfold hitPart; split_ifs <;> omega
      rw [hG]
      dsimp only
      rw [ite_eq_left ⟨hd, hn⟩]
      obtain ⟨r, hr⟩ : ∃ r, S.1 x = r + c.1 x := ⟨S.1 x - c.1 x, by omega⟩
      rw [hr, show r + c.1 x - c.1 x + c.2 x = r + c.2 x by omega, pow_add, pow_add]
      have hv : v₀ ≠ 0 := hv₀.ne'
      simp only [div_pow, mul_pow]
      field_simp
    · rw [ghostCoef, ite_eq_right hc, norm_zero, zero_mul]
      exact mul_nonneg (pow_nonneg hv₀.le _) (prod_nonneg fun x _ => hG0 x _ _)
  have hfac : ∀ x, ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1), G x d n ≤
      if hit x then Real.exp (|cre x| * ν x * v₀) else 1 := by
    intro x
    have hhB : hitPart hit S.1 x ≤ B := by
      have := mem_memStates.1 S.2
      have := le_memSize S.1 x
      unfold hitPart; split_ifs <;> omega
    refine sum_binom_exp_le (hit x) (div_nonneg (abs_nonneg _) hv₀.le) hsurv
      (by have := hν x; positivity) (by linarith) hhB fun hx => ?_
    simp [hitPart, hx]
  calc ∑ c ∈ multBox B ×ˢ multBox B,
        ‖ghostCoef hit ν del surv cre B S c‖ * v₀ ^ memSize (ghostOut hit B S c).1
      ≤ ∑ c ∈ multBox B ×ˢ multBox B, v₀ ^ memSize S.1 * ∏ x, G x (c.1 x) (c.2 x) :=
        sum_le_sum hterm
    _ = v₀ ^ memSize S.1 * ∏ x, ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1), G x d n := by
        rw [← mul_sum, sum_multBox_prod]
    _ ≤ v₀ ^ memSize S.1 * ∏ x, (if hit x then Real.exp (|cre x| * ν x * v₀) else 1) :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀
          (fun x _ => sum_nonneg fun d _ => sum_nonneg fun n _ => hG0 x d n)
          (fun x _ => hfac x)) (pow_nonneg hv₀.le _)
    _ = Real.exp (v₀ * ∑ x with hit x, |cre x| * ν x) * v₀ ^ memSize S.1 := by
        rw [prod_ite, prod_const_one, mul_one, ← Real.exp_sum, mul_sum, mul_comm]
        congr 2
        exact sum_congr rfl fun x _ => by ring
omit [Fintype X] [DecidableEq X] in
theorem choose_cast_eq (r d: ℕ) :
    (((r + d).choose d : ℕ) : ℝ) = ((r + d).factorial : ℝ) / (r.factorial * d.factorial) := by
  rw [eq_div_iff (by positivity), ← Nat.add_choose_mul_factorial_mul_factorial r d]
  push_cast
  ring
theorem ghost_col (hν: ∀ x, 0 ≤ ν x) (hsurv: 0 ≤ surv) {v₀: ℝ} (hv₀: 0 < v₀)
    (hcre : ∀ x, surv + |cre x| / v₀ ≤ 1) {B : ℕ} (T : MemState X B) :
    ∑ S : MemState X B, ∑ c ∈ multBox B ×ˢ multBox B with ghostOut hit B S c = T,
        memWeight ν S.1 * ‖ghostCoef hit ν del surv cre B S c‖ * v₀ ^ memSize S.1 ≤
      Real.exp (v₀ * |del| * ∑ x with hit x, ν x) * (memWeight ν T.1 * v₀ ^ memSize T.1) := by
  have hv : v₀ ≠ 0 := hv₀.ne'
  set G' : X → ℕ → ℕ → ℝ := fun x d n =>
    if n ≤ hitPart hit T.1 x ∧ (hit x ∨ d = 0) then
      (hitPart hit T.1 x).choose n * (|cre x| / v₀) ^ n * surv ^ (hitPart hit T.1 x - n) *
        ((|del| * ν x * v₀) ^ d / d.factorial)
    else 0 with hG'
  have hG'0 : ∀ x d n, 0 ≤ G' x d n := by
    intro x d n
    simp only [hG']
    split_ifs
    · have := hν x
      positivity
    · exact le_rfl
  set V : (X → ℕ) × (X → ℕ) → ℝ := fun c =>
    memWeight ν T.1 * v₀ ^ memSize T.1 * ∏ x, G' x (c.1 x) (c.2 x) with hV
  have hV0 : ∀ c, 0 ≤ V c := fun c =>
    mul_nonneg (mul_nonneg (memWeight_nonneg hν _) (pow_nonneg hv₀.le _))
      (prod_nonneg fun x _ => hG'0 x _ _)
  have hout : ∀ (S : MemState X B) (c : (X → ℕ) × (X → ℕ)), GhostValid hit B S.1 c →
      ghostOut hit B S c = T → ∀ x, T.1 x = S.1 x - c.1 x + c.2 x := by
    intro S c hc hST x
    rw [← hST, ghostOut, dite_eq_left hc]
  have hdS : ∀ (S : MemState X B) (c : (X → ℕ) × (X → ℕ)), GhostValid hit B S.1 c →
      ∀ x, c.1 x ≤ S.1 x := by
    intro S c hc x
    have := hc.1 x
    unfold hitPart at this
    split_ifs at this <;> omega
  have hval : ∀ (S : MemState X B) (c : (X → ℕ) × (X → ℕ)), GhostValid hit B S.1 c →
      ghostOut hit B S c = T →
      memWeight ν S.1 * ‖ghostCoef hit ν del surv cre B S c‖ * v₀ ^ memSize S.1 = V c := by
    intro S c hc hST
    rw [norm_ghostCoef hν hsurv S hc, hV]
    simp only [memWeight, memSize]
    rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib,
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    have hT := hout S c hc hST x
    have hd := hdS S c hc x
    rw [hG']
    dsimp only
    by_cases hx : hit x
    · simp only [hitPart, hx, ite_true] at hT ⊢
      rw [ite_eq_left ⟨by omega, Or.inl trivial⟩]
      obtain ⟨r, hr⟩ : ∃ r, S.1 x = r + c.1 x := ⟨S.1 x - c.1 x, by omega⟩
      have hTr : T.1 x = r + c.2 x := by omega
      rw [hr, hTr, show r + c.1 x - c.1 x = r by omega, show r + c.2 x - c.2 x = r by omega,
        choose_cast_eq, choose_cast_eq, pow_add, pow_add, pow_add, pow_add]
      simp only [div_pow, mul_pow]
      field_simp
    · have hd0 : c.1 x = 0 := by
        have := hc.1 x
        simp only [hitPart, hx, ite_false] at this
        omega
      have hn0 : c.2 x = 0 := hc.2.1 x hx
      simp only [hitPart, hx, ite_false] at hT ⊢
      rw [ite_eq_left ⟨by omega, Or.inr hd0⟩, hT, hd0, hn0]
      simp
  have hchoice : ∀ c ∈ multBox B ×ˢ multBox B,
      ∑ S ∈ univ.filter (fun S : MemState X B => ghostOut hit B S c = T),
        memWeight ν S.1 * ‖ghostCoef hit ν del surv cre B S c‖ * v₀ ^ memSize S.1 ≤ V c := by
    intro c _
    rw [← sum_filter_of_ne (p := fun S : MemState X B => GhostValid hit B S.1 c)]
    · refine (sum_le_card_nsmul _ _ (V c) fun S hS => ?_).trans ?_
      · simp only [mem_filter] at hS
        exact (hval S c hS.2 hS.1.2).le
      · have hcard : ((univ.filter fun S : MemState X B => ghostOut hit B S c = T).filter
            fun S => GhostValid hit B S.1 c).card ≤ 1 := by
          refine card_le_one.2 fun S hS S' hS' => ?_
          simp only [mem_filter] at hS hS'
          refine Subtype.ext (funext fun x => ?_)
          have h₁ := hout S c hS.2 hS.1.2 x
          have h₂ := hout S' c hS'.2 hS'.1.2 x
          have h₃ := hdS S c hS.2 x
          have h₄ := hdS S' c hS'.2 x
          omega
        calc _ • V c ≤ 1 • V c := nsmul_le_nsmul_left (hV0 c) hcard
          _ = V c := one_nsmul _
    · intro S _ hne
      by_contra hc
      rw [ghostCoef, ite_eq_right hc, norm_zero, mul_zero, zero_mul] at hne
      exact hne rfl
  have hfac : ∀ x, ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1), G' x d n ≤
      if hit x then Real.exp (|del| * ν x * v₀) else 1 := by
    intro x
    have hhB : hitPart hit T.1 x ≤ B := by
      have := mem_memStates.1 T.2
      have := le_memSize T.1 x
      unfold hitPart; split_ifs <;> omega
    rw [sum_comm]
    refine sum_binom_exp_le (hit x) (div_nonneg (abs_nonneg _) hv₀.le) hsurv
      (by have := hν x; positivity) (by linarith [hcre x]) hhB fun hx => ?_
    simp [hitPart, hx]
  calc ∑ S : MemState X B, ∑ c ∈ multBox B ×ˢ multBox B with ghostOut hit B S c = T,
        memWeight ν S.1 * ‖ghostCoef hit ν del surv cre B S c‖ * v₀ ^ memSize S.1
      = ∑ c ∈ multBox B ×ˢ multBox B,
          ∑ S ∈ univ.filter (fun S : MemState X B => ghostOut hit B S c = T),
            memWeight ν S.1 * ‖ghostCoef hit ν del surv cre B S c‖ * v₀ ^ memSize S.1 :=
        sum_comm' fun S c => by simp only [mem_filter, mem_univ, true_and, and_comm]
    _ ≤ ∑ c ∈ multBox B ×ˢ multBox B, V c := sum_le_sum hchoice
    _ = memWeight ν T.1 * v₀ ^ memSize T.1 *
          ∏ x, ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1), G' x d n := by
        rw [hV, ← mul_sum, sum_multBox_prod]
    _ ≤ memWeight ν T.1 * v₀ ^ memSize T.1 *
          ∏ x, (if hit x then Real.exp (|del| * ν x * v₀) else 1) :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀
          (fun x _ => sum_nonneg fun d _ => sum_nonneg fun n _ => hG'0 x d n)
          (fun x _ => hfac x)) (mul_nonneg (memWeight_nonneg hν _) (pow_nonneg hv₀.le _))
    _ = Real.exp (v₀ * |del| * ∑ x with hit x, ν x) * (memWeight ν T.1 * v₀ ^ memSize T.1) := by
        rw [prod_ite, prod_const_one, mul_one, ← Real.exp_sum, mul_sum, mul_comm]
        congr 2
        exact sum_congr rfl fun x _ => by ring
end Ghost
end Erdos408.OneSided
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {α: Type*} [Fintype α] [DecidableEq α]
def BirthsDistinct (β: α → Option ℕ): Prop :=
  ∀ a a' p, β a = some p → β a' = some p → a = a'
def BlockRealized (β: α → Option ℕ) (C: Finset α): Prop :=
  ∃ p, ∀ a ∈ C, β a = some p
open scoped Classical in
def blockSystems (α: Type*) [Fintype α] [DecidableEq α]: Finset (Finset (Finset α)) :=
  univ.filter fun 𝒞 => (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ ∀ C ∈ 𝒞, 2 ≤ #C
def blockRank (𝒞: Finset (Finset α)): ℕ := ∑ C ∈ 𝒞, (#C - 1)
def blockCoef (𝒞: Finset (Finset α)): ℤ := ∏ C ∈ 𝒞, (-1) ^ (#C - 1) * (#C - 1).factorial
open scoped Classical in
private def blockSystemsIn (S: Finset α): Finset (Finset (Finset α)) :=
  (blockSystems α).filter fun 𝒞 => ∀ C ∈ 𝒞, C ⊆ S
private theorem mem_blockSystemsIn {S: Finset α} {𝒞: Finset (Finset α)} :
    𝒞 ∈ blockSystemsIn S ↔
      (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ ∀ C ∈ 𝒞, 2 ≤ #C ∧ C ⊆ S := by
  simp only [blockSystemsIn, blockSystems, mem_filter, mem_univ, true_and, and_assoc]
  constructor
  · rintro ⟨hd, h2, hS⟩
    exact ⟨hd, fun C hC => ⟨h2 C hC, hS C hC⟩⟩
  · rintro ⟨hd, h⟩
    exact ⟨hd, fun C hC => (h C hC).1, fun C hC => (h C hC).2⟩
private theorem blockSystemsIn_univ: blockSystemsIn (univ: Finset α) = blockSystems α :=
  filter_true_of_mem fun _ _ C _ => subset_univ C
private theorem blockSystemsIn_empty: blockSystemsIn (∅ : Finset α) = {∅} := by
  ext 𝒞
  rw [mem_blockSystemsIn, mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    refine eq_empty_of_forall_notMem fun C hC => ?_
    have h2 := (h C hC).1
    rw [subset_empty.1 (h C hC).2, card_empty] at h2
    omega
  · rintro rfl
    simp
private theorem insert_notMem_of_mem_blockSystemsIn {a: α} {T B B' : Finset α}
    {𝒞 : Finset (Finset α)} (ha : a ∉ T) (h𝒞 : 𝒞 ∈ blockSystemsIn (T \ B)) :
    insert a B' ∉ 𝒞 := fun h =>
  ha (mem_sdiff.1 (((mem_blockSystemsIn.1 h𝒞).2 _ h).2 (mem_insert_self a B'))).1
private theorem sum_blockSystemsIn_insert {M: Type*} [AddCommMonoid M] {a: α} {T: Finset α}
    (ha : a ∉ T) (Φ : Finset (Finset α) → M) :
    ∑ 𝒞 ∈ blockSystemsIn (insert a T), Φ 𝒞 =
      ∑ 𝒞 ∈ blockSystemsIn T, Φ 𝒞 +
        ∑ B ∈ T.powerset.filter (·.Nonempty),
          ∑ 𝒞 ∈ blockSystemsIn (T \ B), Φ (insert (insert a B) 𝒞) := by
  rw [← sum_filter_not_add_sum_filter _ fun 𝒞 => ∃ C ∈ 𝒞, a ∈ C]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext 𝒞
    simp only [mem_filter, mem_blockSystemsIn, not_exists, not_and]
    constructor
    · rintro ⟨⟨hd, h⟩, haC⟩
      exact ⟨hd, fun C hC =>
        ⟨(h C hC).1, (subset_insert_iff_of_notMem (haC C hC)).1 (h C hC).2⟩⟩
    · rintro ⟨hd, h⟩
      exact ⟨⟨hd, fun C hC => ⟨(h C hC).1, (h C hC).2.trans (subset_insert a T)⟩⟩,
        fun C hC haC => ha ((h C hC).2 haC)⟩
  · rw [sum_sigma']
    symm
    refine sum_bij (fun x _ => insert (insert a x.1) x.2) ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨B, 𝒞⟩ hx
      simp only [mem_sigma, mem_filter, mem_powerset] at hx
      obtain ⟨⟨hBT, hB⟩, h𝒞⟩ := hx
      obtain ⟨hd, h⟩ := mem_blockSystemsIn.1 h𝒞
      have haB : a ∉ B := fun h => ha (hBT h)
      refine mem_filter.2 ⟨mem_blockSystemsIn.2 ⟨?_, ?_⟩,
        insert a B, mem_insert_self _ _, mem_insert_self _ _⟩
      · rw [coe_insert]
        refine hd.insert fun C hC _ => ?_
        have hCT := (h C hC).2
        show Disjoint (insert a B) C
        exact disjoint_insert_left.2
          ⟨fun h => ha (mem_sdiff.1 (hCT h)).1, disjoint_sdiff.mono_right hCT⟩
      · refine (forall_mem_insert _ _ _).2 ⟨⟨?_, insert_subset_insert a hBT⟩, fun C hC =>
          ⟨(h C hC).1, (h C hC).2.trans (sdiff_subset.trans (subset_insert a T))⟩⟩
        rw [card_insert_of_notMem haB]
        have := hB.card_pos
        omega
    · rintro ⟨B₁, 𝒞₁⟩ hx₁ ⟨B₂, 𝒞₂⟩ hx₂ h
      dsimp only at h
      simp only [mem_sigma, mem_filter, mem_powerset] at hx₁ hx₂
      have h𝒞₁ := insert_notMem_of_mem_blockSystemsIn (B' := B₁) ha hx₁.2
      have h𝒞₂ := insert_notMem_of_mem_blockSystemsIn (B' := B₂) ha hx₂.2
      have hB : insert a B₁ = insert a B₂ := by
        have h₁ := mem_insert_self (insert a B₁) 𝒞₁
        rw [h, mem_insert] at h₁
        exact h₁.resolve_right (insert_notMem_of_mem_blockSystemsIn ha hx₂.2)
      obtain rfl : B₁ = B₂ :=
        calc B₁ = (insert a B₁).erase a := (erase_insert fun h => ha (hx₁.1.1 h)).symm
          _ = (insert a B₂).erase a := by rw [hB]
          _ = B₂ := erase_insert fun h => ha (hx₂.1.1 h)
      obtain rfl : 𝒞₁ = 𝒞₂ :=
        calc 𝒞₁ = (insert (insert a B₁) 𝒞₁).erase (insert a B₁) := (erase_insert h𝒞₁).symm
          _ = (insert (insert a B₁) 𝒞₂).erase (insert a B₁) := by rw [h]
          _ = 𝒞₂ := erase_insert h𝒞₂
      rfl
    · intro 𝒞 h𝒞
      obtain ⟨h𝒞S, C, hC, haC⟩ := mem_filter.1 h𝒞
      obtain ⟨hd, h⟩ := mem_blockSystemsIn.1 h𝒞S
      refine ⟨⟨C.erase a, 𝒞.erase C⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_filter, mem_powerset]
        refine ⟨⟨subset_insert_iff.1 (h C hC).2, ?_⟩, mem_blockSystemsIn.2
          ⟨hd.subset (coe_subset.2 (erase_subset C 𝒞)), fun C' hC' => ?_⟩⟩
        · rw [← card_pos, card_erase_of_mem haC]
          have := (h C hC).1
          omega
        · obtain ⟨hne, hC'⟩ := mem_erase.1 hC'
          have hdisj : Disjoint C' C := hd hC' hC hne
          refine ⟨(h C' hC').1, subset_sdiff.2 ⟨?_, hdisj.mono_right (erase_subset a C)⟩⟩
          exact (subset_insert_iff_of_notMem (disjoint_right.1 hdisj haC)).1 (h C' hC').2
      · dsimp only
        rw [insert_erase haC, insert_erase hC]
private def DistinctOn (β: α → Option ℕ) (S: Finset α): Prop :=
  ∀ a ∈ S, ∀ a' ∈ S, ∀ p, β a = some p → β a' = some p → a = a'
omit [Fintype α] [DecidableEq α] in
private theorem DistinctOn.mono {β: α → Option ℕ} {S S' : Finset α} (h: DistinctOn β S)
    (hS : S' ⊆ S) : DistinctOn β S' :=
  fun a ha a' ha' p hp hp' => h a (hS ha) a' (hS ha') p hp hp'
omit [Fintype α] in
private theorem distinctOn_sdiff_iff {β: α → Option ℕ} {T P B: Finset α} {p: ℕ}
    (hP : P = T.filter (β · = some p)) (hB : B ⊆ P) :
    DistinctOn β (T \ B) ↔ DistinctOn β (T \ P) ∧ #(P \ B) ≤ 1 := by
  subst hP
  constructor
  · intro h
    refine ⟨h.mono (sdiff_subset_sdiff subset_rfl hB), card_le_one.2 fun x hx x' hx' => ?_⟩
    simp only [mem_sdiff, mem_filter] at hx hx'
    exact h x (mem_sdiff.2 ⟨hx.1.1, hx.2⟩) x' (mem_sdiff.2 ⟨hx'.1.1, hx'.2⟩) p hx.1.2 hx'.1.2
  · rintro ⟨hd, hc⟩ x hx x' hx' q hq hq'
    simp only [mem_sdiff] at hx hx'
    by_cases hxp : β x = some p
    · have hqp : q = p := Option.some_inj.1 (hq.symm.trans hxp)
      rw [hqp] at hq hq'
      exact card_le_one.1 hc x (mem_sdiff.2 ⟨mem_filter.2 ⟨hx.1, hq⟩, hx.2⟩)
        x' (mem_sdiff.2 ⟨mem_filter.2 ⟨hx'.1, hq'⟩, hx'.2⟩)
    · have hx'p : β x' ≠ some p := fun h => hxp (hq.trans (hq'.symm.trans h))
      exact hd x (mem_sdiff.2 ⟨hx.1, fun h => hxp (mem_filter.1 h).2⟩)
        x' (mem_sdiff.2 ⟨hx'.1, fun h => hx'p (mem_filter.1 h).2⟩) q hq hq'
omit [Fintype α] in
private theorem distinctOn_insert_iff {β: α → Option ℕ} {a: α} {T P: Finset α} {p: ℕ}
    (hβ : β a = some p) (ha : a ∉ T) (hP : P = T.filter (β · = some p)) :
    DistinctOn β (insert a T) ↔ DistinctOn β (T \ P) ∧ #P = 0 := by
  subst hP
  constructor
  · intro h
    refine ⟨h.mono (sdiff_subset.trans (subset_insert a T)), card_eq_zero.2 ?_⟩
    refine filter_eq_empty_iff.2 fun x hx hxp => ?_
    exact ha (h x (mem_insert_of_mem hx) a (mem_insert_self a T) p hxp hβ ▸ hx)
  · rintro ⟨hd, hc⟩
    have hT : ∀ x ∈ T, β x ≠ some p := fun x hx => filter_eq_empty_iff.1 (card_eq_zero.1 hc) hx
    rw [card_eq_zero.1 hc, sdiff_empty] at hd
    intro x hx x' hx' q hq hq'
    rcases mem_insert.1 hx with rfl | hxT <;> rcases mem_insert.1 hx' with rfl | hxT'
    · rfl
    · exact absurd (hq'.trans (hq.symm.trans hβ)) (hT x' hxT')
    · exact absurd (hq.trans (hq'.symm.trans hβ)) (hT x hxT)
    · exact hd x hxT x' hxT' q hq hq'
omit [Fintype α] [DecidableEq α] in
private theorem indicator_card_eq_zero (P: Finset α) :
    (if #P = 0 then 1 else 0 : ℤ) = (if #P ≤ 1 then 1 else 0) +
      ∑ B ∈ P.powerset.filter (·.Nonempty),
        (-1) ^ #B * ((#B).factorial : ℤ) * if #P - #B ≤ 1 then 1 else 0 := by
  rw [sum_filter]
  simp_rw [← card_pos]
  have h := sum_powerset_apply_card (x := P) fun k =>
    if 0 < k then (-1) ^ k * (k.factorial : ℤ) * (if #P - k ≤ 1 then 1 else 0) else 0
  rw [h]
  generalize #P = m
  match m with
  | 0 => simp
  | 1 => simp [sum_range_succ]
  | j + 2 =>
    rw [sum_range_succ, sum_range_succ, sum_eq_zero fun k hk => ?_]
    · have h₁ : (j + 2).choose (j + 1) = j + 2 := Nat.choose_succ_self_right (j + 1)
      have h₂ : j + 2 - (j + 1) = 1 := by omega
      have h₃ : ((j + 2).factorial : ℤ) = (j + 2) * (j + 1).factorial := by
        push_cast [Nat.factorial_succ]
        ring
      simp only [h₁, h₂, h₃, Nat.choose_self, Nat.sub_self, nsmul_eq_mul]
      simp
      ring
    · have : ¬j + 2 - k ≤ 1 := by
        have := mem_range.1 hk
        omega
      simp [this]
open scoped Classical in
private def blockWeight (β: α → Option ℕ) (C: Finset α): ℤ :=
  (-1) ^ (#C - 1) * (#C - 1).factorial * if BlockRealized β C then 1 else 0
omit [Fintype α] in
open scoped Classical in
private theorem distinctOn_insert_indicator (β: α → Option ℕ) {a: α} {T: Finset α}
    (ha : a ∉ T) :
    (if DistinctOn β (insert a T) then 1 else 0 : ℤ) =
      (if DistinctOn β T then 1 else 0) +
        ∑ B ∈ T.powerset.filter (·.Nonempty),
          blockWeight β (insert a B) * if DistinctOn β (T \ B) then 1 else 0 := by
  cases hβ : β a with
  | none =>
    have hw : ∀ B, blockWeight β (insert a B) = 0 := fun B => by
      have : ¬BlockRealized β (insert a B) := fun ⟨p, hp⟩ => by
        have := hp a (mem_insert_self a B)
        rw [hβ] at this
        cases this
      simp only [blockWeight, this, ↓reduceIte, mul_zero]
    have hD : DistinctOn β (insert a T) ↔ DistinctOn β T := by
      refine ⟨fun h => h.mono (subset_insert a T), fun h x hx x' hx' p hp hp' => ?_⟩
      rcases mem_insert.1 hx with rfl | hxT
      · rw [hβ] at hp
        cases hp
      rcases mem_insert.1 hx' with rfl | hxT'
      · rw [hβ] at hp'
        cases hp'
      exact h x hxT x' hxT' p hp hp'
    simp only [hD, hw, zero_mul, sum_const_zero, add_zero]
  | some p =>
    obtain ⟨P, hP⟩ : ∃ P, P = T.filter (β · = some p) := ⟨_, rfl⟩
    have hPT : P ⊆ T := hP ▸ filter_subset _ _
    have hw : ∀ B ⊆ T, blockWeight β (insert a B) =
        (-1) ^ #B * ((#B).factorial : ℤ) * if B ⊆ P then 1 else 0 := fun B hB => by
      have hR : BlockRealized β (insert a B) ↔ B ⊆ P := by
        subst hP
        constructor
        · rintro ⟨q, hq⟩ x hx
          have hqp : q = p := by
            have := hq a (mem_insert_self a B)
            rw [hβ] at this
            exact (Option.some_inj.1 this).symm
          exact mem_filter.2 ⟨hB hx, hqp ▸ hq x (mem_insert_of_mem hx)⟩
        · intro h
          exact ⟨p, (forall_mem_insert _ _ _).2 ⟨hβ, fun x hx => (mem_filter.1 (h hx)).2⟩⟩
      rw [blockWeight, card_insert_of_notMem fun h => ha (hB h), Nat.add_sub_cancel]
      by_cases h : B ⊆ P <;> simp [h, hR]
    have hsub : P.powerset.filter (·.Nonempty) ⊆ T.powerset.filter (·.Nonempty) :=
      filter_subset_filter _ (powerset_mono.2 hPT)
    have hzero : ∀ B ∈ T.powerset.filter (·.Nonempty), B ∉ P.powerset.filter (·.Nonempty) →
        blockWeight β (insert a B) * (if DistinctOn β (T \ B) then 1 else 0) = 0 := by
      intro B hB hB'
      simp only [mem_filter, mem_powerset] at hB hB'
      have : ¬B ⊆ P := fun h => hB' ⟨h, hB.2⟩
      rw [hw B hB.1]
      simp [this]
    rw [← sum_subset hsub hzero]
    have hT := distinctOn_sdiff_iff hP (empty_subset _)
    rw [sdiff_empty, sdiff_empty] at hT
    by_cases hd : DistinctOn β (T \ P)
    · have hB : ∀ B ∈ P.powerset.filter (·.Nonempty),
          blockWeight β (insert a B) * (if DistinctOn β (T \ B) then 1 else 0) =
            (-1) ^ #B * ((#B).factorial : ℤ) * if #P - #B ≤ 1 then 1 else 0 := by
        intro B hB
        have hBP : B ⊆ P := mem_powerset.1 (mem_filter.1 hB).1
        rw [hw B (hBP.trans hPT), distinctOn_sdiff_iff hP hBP, card_sdiff_of_subset hBP]
        simp [hBP, hd]
      rw [distinctOn_insert_iff hβ ha hP, hT, sum_congr rfl hB]
      simp only [hd, true_and]
      exact indicator_card_eq_zero P
    · have hB : ∀ B ∈ P.powerset.filter (·.Nonempty),
          blockWeight β (insert a B) * (if DistinctOn β (T \ B) then 1 else 0) = 0 := by
        intro B hB
        rw [distinctOn_sdiff_iff hP (mem_powerset.1 (mem_filter.1 hB).1)]
        simp [hd]
      rw [distinctOn_insert_iff hβ ha hP, hT, sum_congr rfl hB]
      simp [hd]
open scoped Classical in
private theorem distinctOn_indicator_eq (β: α → Option ℕ) (S: Finset α) :
    (if DistinctOn β S then 1 else 0 : ℤ) =
      ∑ 𝒞 ∈ blockSystemsIn S, ∏ C ∈ 𝒞, blockWeight β C := by
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain rfl | ⟨a, haS⟩ := S.eq_empty_or_nonempty
    · rw [blockSystemsIn_empty, sum_singleton, prod_empty]
      simp [DistinctOn]
    obtain ⟨T, ha, rfl⟩ : ∃ T, a ∉ T ∧ insert a T = S :=
      ⟨S.erase a, notMem_erase a S, insert_erase haS⟩
    rw [sum_blockSystemsIn_insert ha, distinctOn_insert_indicator β ha, ih T (ssubset_insert ha)]
    congr 1
    refine sum_congr rfl fun B _ => ?_
    rw [ih _ (sdiff_subset.trans_ssubset (ssubset_insert ha)), mul_sum]
    refine sum_congr rfl fun 𝒞 h𝒞 => ?_
    rw [prod_insert (insert_notMem_of_mem_blockSystemsIn ha h𝒞)]
private def rankMass (r: ℕ) (S: Finset α): ℕ :=
  ∑ 𝒞 ∈ blockSystemsIn S, if blockRank 𝒞 = r then ∏ C ∈ 𝒞, (#C - 1).factorial else 0
private theorem rank_step_le (n r: ℕ) :
    n ^ (2 * r) + ∑ k ∈ range (n + 1), n.choose k •
        (if 0 < k ∧ k ≤ r then k.factorial * n ^ (2 * (r - k)) else 0) ≤
      (n + 1) ^ (2 * r) := by
  calc n ^ (2 * r) + ∑ k ∈ range (n + 1), n.choose k •
          (if 0 < k ∧ k ≤ r then k.factorial * n ^ (2 * (r - k)) else 0)
      ≤ n ^ (2 * r) + ∑ k ∈ range (n + 1), if 0 < k ∧ k ≤ r then n ^ (2 * r - k) else 0 := by
        gcongr with k
        split_ifs with hk
        · rw [nsmul_eq_mul, Nat.cast_id, ← mul_assoc, mul_comm (n.choose k),
            ← Nat.descFactorial_eq_factorial_mul_choose]
          calc n.descFactorial k * n ^ (2 * (r - k)) ≤ n ^ k * n ^ (2 * (r - k)) :=
                Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow n k)
            _ = n ^ (2 * r - k) := by
                rw [← pow_add]
                congr 1
                omega
        · simp
    _ ≤ n ^ (2 * r) + ∑ k ∈ range (r + 1), if 0 < k ∧ k ≤ r then n ^ (2 * r - k) else 0 := by
        refine Nat.add_le_add_left ?_ _
        rw [← sum_filter_of_ne (p := (· ≤ r)) fun k _ hk => ?_]
        · exact sum_le_sum_of_subset fun k hk => mem_range.2 (by
            have := (mem_filter.1 hk).2
            omega)
        · by_contra h
          simp_all
    _ = ∑ k ∈ range (r + 1), n ^ (2 * r - k) := by
        rw [sum_range_succ' _ r, sum_range_succ' _ r]
        simp only [lt_self_iff_false, false_and, ↓reduceIte, add_zero, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        have : 0 < k + 1 ∧ k + 1 ≤ r := ⟨k.succ_pos, mem_range.1 hk⟩
        simp only [this, and_self, ↓reduceIte]
    _ ≤ ∑ k ∈ range (r + 1), n ^ (2 * r - k) * (2 * r).choose k :=
        sum_le_sum fun k hk =>
          Nat.le_mul_of_pos_right _ (Nat.choose_pos (by have := mem_range.1 hk; omega))
    _ ≤ ∑ k ∈ range (2 * r + 1), n ^ (2 * r - k) * (2 * r).choose k :=
        sum_le_sum_of_subset (range_subset_range.2 (by omega))
    _ = (n + 1) ^ (2 * r) := by
        rw [add_comm n 1, add_pow]
        simp only [one_pow, one_mul, Nat.cast_id]
private theorem rankMass_le (r: ℕ) (S: Finset α): rankMass r S ≤ #S ^ (2 * r) := by
  induction S using Finset.strongInduction generalizing r with
  | H S ih =>
    obtain rfl | ⟨a, haS⟩ := S.eq_empty_or_nonempty
    · rw [rankMass, blockSystemsIn_empty, sum_singleton, card_empty]
      rcases r with _ | r <;> simp [blockRank]
    obtain ⟨T, ha, rfl⟩ : ∃ T, a ∉ T ∧ insert a T = S :=
      ⟨S.erase a, notMem_erase a S, insert_erase haS⟩
    have hB : ∀ B ∈ T.powerset.filter (·.Nonempty),
        ∑ 𝒞 ∈ blockSystemsIn (T \ B), (if blockRank (insert (insert a B) 𝒞) = r then
            ∏ C ∈ insert (insert a B) 𝒞, (#C - 1).factorial else 0) ≤
          if 0 < #B ∧ #B ≤ r then (#B).factorial * #T ^ (2 * (r - #B)) else 0 := by
      intro B hB
      obtain ⟨hBT, hBne⟩ := mem_filter.1 hB
      have haB : a ∉ B := fun h => ha (mem_powerset.1 hBT h)
      have hcard : #(insert a B) - 1 = #B := by
        rw [card_insert_of_notMem haB, Nat.add_sub_cancel]
      have h𝒞 : ∀ 𝒞 ∈ blockSystemsIn (T \ B),
          (if blockRank (insert (insert a B) 𝒞) = r then
            ∏ C ∈ insert (insert a B) 𝒞, (#C - 1).factorial else 0) =
          (#B).factorial *
            if blockRank 𝒞 = r - #B ∧ #B ≤ r then ∏ C ∈ 𝒞, (#C - 1).factorial else 0 := by
        intro 𝒞 h𝒞
        have hX := insert_notMem_of_mem_blockSystemsIn (B' := B) ha h𝒞
        rw [blockRank, blockRank, sum_insert hX, prod_insert hX, hcard, mul_ite, mul_zero]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [sum_congr rfl h𝒞, ← mul_sum]
      by_cases hr : #B ≤ r
      · have h0 : 0 < #B ∧ #B ≤ r := ⟨hBne.card_pos, hr⟩
        simp only [hr, and_true, h0, and_self, ↓reduceIte]
        gcongr
        exact (ih _ (sdiff_subset.trans_ssubset (ssubset_insert ha)) (r - #B)).trans
          (Nat.pow_le_pow_left (card_le_card sdiff_subset) _)
      · simp [hr]
    rw [rankMass, sum_blockSystemsIn_insert ha, card_insert_of_notMem ha]
    calc _ ≤ #T ^ (2 * r) + ∑ B ∈ T.powerset.filter (·.Nonempty),
            (if 0 < #B ∧ #B ≤ r then (#B).factorial * #T ^ (2 * (r - #B)) else 0) := add_le_add (ih T (ssubset_insert ha) r) (sum_le_sum hB)
      _ ≤ #T ^ (2 * r) + ∑ B ∈ T.powerset,
            (if 0 < #B ∧ #B ≤ r then (#B).factorial * #T ^ (2 * (r - #B)) else 0) := by
          gcongr
          exact filter_subset _ _
      _ = #T ^ (2 * r) + ∑ k ∈ range (#T + 1), (#T).choose k •
            (if 0 < k ∧ k ≤ r then k.factorial * #T ^ (2 * (r - k)) else 0) := by
          rw [sum_powerset_apply_card
            (fun k => if 0 < k ∧ k ≤ r then k.factorial * #T ^ (2 * (r - k)) else 0)]
      _ ≤ (#T + 1) ^ (2 * r) := rank_step_le _ r
open scoped Classical in
theorem birthsDistinct_indicator_eq (β: α → Option ℕ) :
    (if BirthsDistinct β then 1 else 0 : ℤ) =
      ∑ 𝒞 ∈ blockSystems α, blockCoef 𝒞 * ∏ C ∈ 𝒞, if BlockRealized β C then 1 else 0 := by
  have h := distinctOn_indicator_eq β univ
  have hD : DistinctOn β univ ↔ BirthsDistinct β := by
    simp [DistinctOn, BirthsDistinct]
  rw [blockSystemsIn_univ, hD] at h
  rw [h]
  refine sum_congr rfl fun 𝒞 _ => ?_
  rw [blockCoef, ← prod_mul_distrib]
  rfl
theorem sum_abs_blockCoef_le (r: ℕ) :
    ∑ 𝒞 ∈ (blockSystems α).filter (fun 𝒞 => blockRank 𝒞 = r), |blockCoef 𝒞| ≤
      (Fintype.card α : ℤ) ^ (2 * r) := by
  have h := rankMass_le r (univ : Finset α)
  rw [rankMass, blockSystemsIn_univ, ← sum_filter, card_univ] at h
  calc ∑ 𝒞 ∈ (blockSystems α).filter (fun 𝒞 => blockRank 𝒞 = r), |blockCoef 𝒞|
      = ((∑ 𝒞 ∈ (blockSystems α).filter (fun 𝒞 => blockRank 𝒞 = r),
          ∏ C ∈ 𝒞, (#C - 1).factorial : ℕ) : ℤ) := by
        push_cast
        refine sum_congr rfl fun 𝒞 _ => ?_
        rw [blockCoef, abs_prod]
        refine prod_congr rfl fun C _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    _ ≤ (Fintype.card α : ℤ) ^ (2 * r) := by exact_mod_cast h
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
section Chain
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
def particles: Finset (ℕ × ℕ) :=
  (bandPrimes x d).biUnion fun p => (range (p + 1)).image fun ℓ => (p, ℓ)
abbrev Particle := ↥(particles x d)
def primeMass (p: ℕ): ℝ :=
  ∑ i, if p ∈ band x (d.a i) then harmonicMass (band x (d.a i)) else 0
def baseline (N p: ℕ): ℝ := 1 - ((p: ℝ) + 1)⁻¹ * ∑ j ∈ range (N + 1), dampDefect q N j
def primeWeight (N p: ℕ): ℝ := 1 / (primeMass x d p * ((p: ℝ) + 1) * baseline q N p)
def pendingWeight: ℝ := q ^ (1 / 8: ℝ)
def memCap: ℕ := (bandPrimes x d).card
abbrev ChainState :=
  ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) × ↥(lists x d (padCount x)) ×
    MemState (Particle x d) B
def chainMeasure (N: ℕ) (s: ChainState x d Y d₀ u v r B): ℝ :=
  (∏ i, ∏ h, primeWeight q x d N (s.2.1.1 i h)) *
    memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) s.2.2.1
def pendingHits (z: ℤ × ℤ) (S: Particle x d → ℕ): ℕ :=
  ∑ xp, if lineOf xp.1.1 z = xp.1.2 then S xp else 0
def HitsAt (z: ℤ × ℤ) (xp: Particle x d): Prop := lineOf xp.1.1 z = xp.1.2
instance (z : ℤ × ℤ) : DecidablePred (HitsAt x d z) := fun _ => inferInstanceAs (Decidable (_ = _))
open scoped Classical in
def chainGhostCoef (N j: ℕ) (s: ChainState x d Y d₀ u v r B)
    (c : (Particle x d → ℕ) × (Particle x d → ℕ)) : ℂ :=
  ghostCoef (HitsAt x d s.1.1) (fun xp : Particle x d => primeWeight q x d N xp.1.1)
      (-dampDefect q N j / pendingWeight q) ((1 - dampDefect q N j) / pendingWeight q ^ 2)
    (fun xp : Particle x d => -dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q)
    B s.2.2 c
def chainGhostOut (s: ChainState x d Y d₀ u v r B)
    (c : (Particle x d → ℕ) × (Particle x d → ℕ)) : ChainState x d Y d₀ u v r B :=
  (s.1, s.2.1, ghostOut (HitsAt x d s.1.1) B s.2.2 c)
def chainGhost (N j: ℕ) :
    (ChainState x d Y d₀ u v r B → ℂ) → ChainState x d Y d₀ u v r B → ℂ :=
  choiceOp (multBox B ×ˢ multBox B) (chainGhostCoef q x d Y d₀ u v r B N j)
    (chainGhostOut x d Y d₀ u v r B)
abbrev EdgeChoice :=
  (Fin K → Equiv.Perm (Fin (padCount x + 1))) × Finset (Fin K) ×
    ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) × (Fin K → ℕ × Bool) ×
    (Fin K → Equiv.Perm (Fin (padCount x + 1)))
def edgeChoices: Finset (EdgeChoice x d Y d₀ u v r) :=
  univ ×ˢ univ ×ˢ univ ×ˢ (Fintype.piFinset fun i => band x (d.a i) ×ˢ univ) ×ˢ univ
section Edge
variable {x d Y d₀ u v r B}
def edgeSrc (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    Lists K (padCount x) := fun i h => s.2.1.1 i (c.1 i h)
def edgeTgt (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    Lists K (padCount x) := fun i h =>
  let h' := c.2.2.2.2 i h
  if h' = Fin.last _ then (c.2.2.2.1 i).1 else edgeSrc s c i h'
def edgePromoted (c: EdgeChoice x d Y d₀ u v r) (i: Fin K): ℕ × ℕ :=
  ((c.2.2.2.1 i).1, lineOf (c.2.2.2.1 i).1 c.2.2.1.1)
def edgeStored (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) (i: Fin K) :
    ℕ × ℕ :=
  (edgeSrc s c i (Fin.last _), lineOf (edgeSrc s c i (Fin.last _)) s.1.1)
open scoped Classical in
def edgeMem (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    Particle x d → ℕ := fun xp =>
  s.2.2.1 xp - (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card +
    (c.2.1.filter fun i => edgeStored s c i = xp.1).card
def edgeFresh (c: EdgeChoice x d Y d₀ u v r): Finset ℕ :=
  (univ.filter fun i => (c.2.2.2.1 i).2 = false).image fun i => (c.2.2.2.1 i).1
def edgePad (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℕ :=
  ∏ i, ∏ h : Fin (padCount x), edgeSrc s c i h.castSucc
def edgeDet (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℤ :=
  s.1.1.1 * c.2.2.1.1.2 - s.1.1.2 * c.2.2.1.1.1
end Edge
def EdgeValid (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): Prop :=
  edgeTgt s c ∈ lists x d (padCount x) ∧
    (∀ i i' h, (c.2.2.2.1 i).1 ≠ s.2.1.1 i' h) ∧
    d₀ ≤ (edgePad s c : ℝ) ∧ (edgePad s c : ℝ) < 2 * d₀ ∧ (edgePad s c : ℤ) ∣ edgeDet s c ∧
    (GoodFirst Y d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 ∧
      GoodSecond x d d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1) ∧
    (GoodFirst Y d₀ (tau r (complement c.2.2.1.1) / tau r c.2.2.1.1) (edgeTgt s c) ∧
      GoodSecond x d d₀ (tau r (complement c.2.2.1.1) / tau r c.2.2.1.1) (edgeTgt s c)) ∧
    (∀ i, (c.2.2.2.1 i).2 = true → ∃ xp : Particle x d, xp.1 = edgePromoted c i ∧
      1 ≤ s.2.2.1 xp) ∧
    (∀ i ∈ c.2.1, edgeStored s c i ∈ particles x d) ∧
    edgeMem s c ∈ memStates B
open scoped Classical in
def chainEdgeCoef (N: ℕ) (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℂ :=
  if EdgeValid x d Y d₀ u v r B s c then
    let D := edgePad s c
    let b := ∏ i, edgeSrc s c i (Fin.last _)
    let a := ∏ i, (c.2.2.2.1 i).1
    let t := edgeDet s c / D
    (((((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
        pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
        pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
        (∏ i, if (c.2.2.2.1 i).2 then
          (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) /
            primeMass x d (c.2.2.2.1 i).1
        else primeWeight q x d N (c.2.2.2.1 i).1) *
        (d₀ / D) * dyadicBump (b / Y) * dyadicBump (a / Y) * plateau (t / Y) : ℝ) : ℂ) *
      ((if t = (b : ℤ) - a then 1 else 0) - arcIntegral A₀ x Y (t - b + a))
  else 0
open scoped Classical in
def chainEdgeOut (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    ChainState x d Y d₀ u v r B :=
  if h : EdgeValid x d Y d₀ u v r B s c then
    (c.2.2.1, ⟨edgeTgt s c, h.1⟩, ⟨edgeMem s c, h.2.2.2.2.2.2.2.2.2⟩)
  else s
def chainEdge (N: ℕ) :
    (ChainState x d Y d₀ u v r B → ℂ) → ChainState x d Y d₀ u v r B → ℂ :=
  choiceOp (edgeChoices x d Y d₀ u v r) (chainEdgeCoef q A₀ x d Y d₀ u v r B N)
    (chainEdgeOut x d Y d₀ u v r B)
def chainProduct (N: ℕ) (f: ChainState x d Y d₀ u v r B → ℂ) :
    ChainState x d Y d₀ u v r B → ℂ :=
  (List.range N).foldr
    (fun j g => chainGhost q x d Y d₀ u v r B N j (chainEdge q A₀ x d Y d₀ u v r B N g))
    (chainGhost q x d Y d₀ u v r B N N f)
open scoped Classical in
def chainInit (s: ChainState x d Y d₀ u v r B): ℂ :=
  if s.1.1 = (1, 0) ∧ memSize s.2.2.1 = 0 then 1 else 0
abbrev GhostChoice := (Particle x d → ℕ) × (Particle x d → ℕ)
abbrev History (N: ℕ) := (Fin (N + 1) → GhostChoice x d) × (Fin N → EdgeChoice x d Y d₀ u v r)
def histories (N: ℕ): Finset (History x d Y d₀ u v r N) :=
  Fintype.piFinset (fun _ => multBox B ×ˢ multBox B) ×ˢ
    Fintype.piFinset fun _ => edgeChoices x d Y d₀ u v r
variable {x d Y d₀ u v r B} in
def chainVisit {N: ℕ} (s: ChainState x d Y d₀ u v r B) (h: History x d Y d₀ u v r N) :
    Fin (N + 1) → ChainState x d Y d₀ u v r B :=
  Fin.induction s fun j t =>
    chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B t (h.1 j.castSucc)) (h.2 j)
variable {x d Y d₀ u v r B} in
def chainEnd {N: ℕ} (s: ChainState x d Y d₀ u v r B) (h: History x d Y d₀ u v r N) :
    ChainState x d Y d₀ u v r B :=
  chainGhostOut x d Y d₀ u v r B (chainVisit s h (Fin.last N)) (h.1 (Fin.last N))
variable {x d Y d₀ u v r B} in
def chainWeight {N: ℕ} (s: ChainState x d Y d₀ u v r B) (h: History x d Y d₀ u v r N): ℂ :=
  (∏ j : Fin (N + 1), chainGhostCoef q x d Y d₀ u v r B N j (chainVisit s h j) (h.1 j)) *
    ∏ j : Fin N, chainEdgeCoef q A₀ x d Y d₀ u v r B N
      (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) (h.1 j.castSucc)) (h.2 j)
variable {x d Y d₀ u v r B} in
private def shiftWeight (M a: ℕ) {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (h : History x d Y d₀ u v r N) : ℂ :=
  (∏ j : Fin (N + 1), chainGhostCoef q x d Y d₀ u v r B M (j + a) (chainVisit s h j) (h.1 j)) *
    ∏ j : Fin N, chainEdgeCoef q A₀ x d Y d₀ u v r B M
      (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) (h.1 j.castSucc)) (h.2 j)
variable {x d Y d₀ u v r B} in
private theorem chainVisit_cons_succ {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d) (e : EdgeChoice x d Y d₀ u v r) (h : History x d Y d₀ u v r N)
    (j : Fin (N + 1)) :
    chainVisit (N := N + 1) s (Fin.cons c h.1, Fin.cons e h.2) j.succ =
      chainVisit (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    simp only [chainVisit] at ih ⊢
    rw [Fin.induction_succ, Fin.induction_succ, ← Fin.succ_castSucc, ih]
    simp
variable {x d Y d₀ u v r B} in
private theorem chainEnd_cons {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d) (e : EdgeChoice x d Y d₀ u v r) (h : History x d Y d₀ u v r N) :
    chainEnd (N := N + 1) s (Fin.cons c h.1, Fin.cons e h.2) =
      chainEnd (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h := by
  rw [chainEnd, ← Fin.succ_last, chainVisit_cons_succ]
  rfl
variable {x d Y d₀ u v r B} in
private theorem sum_histories_zero (F: History x d Y d₀ u v r 0 → ℂ) :
    ∑ h ∈ histories x d Y d₀ u v r B 0, F h =
      ∑ c ∈ multBox B ×ˢ multBox B, F (fun _ => c, Fin.elim0) := by
  refine sum_nbij' (fun h => h.1 0) (fun c => (fun _ => c, Fin.elim0)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [histories, mem_product, Fintype.mem_piFinset] at hh ⊢
    exact hh.1 0
  · intro c hc
    simp only [histories, mem_product, Fintype.mem_piFinset] at hc ⊢
    exact ⟨fun _ => hc, fun i => i.elim0⟩
  · intro h _
    exact Prod.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]) (Subsingleton.elim _ _)
  · intro c _
    rfl
  · intro h _
    congr 1
    exact Prod.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]) (Subsingleton.elim _ _)
variable {x d Y d₀ u v r B} in
private theorem sum_histories_succ {N: ℕ} (F: History x d Y d₀ u v r (N + 1) → ℂ) :
    ∑ h ∈ histories x d Y d₀ u v r B (N + 1), F h =
      ∑ c ∈ multBox B ×ˢ multBox B, ∑ e ∈ edgeChoices x d Y d₀ u v r,
        ∑ h ∈ histories x d Y d₀ u v r B N, F (Fin.cons c h.1, Fin.cons e h.2) := by
  simp only [← sum_product']
  refine sum_nbij' (fun h => (h.1 0, h.2 0, Fin.tail h.1, Fin.tail h.2))
    (fun t => (Fin.cons t.1 t.2.2.1, Fin.cons t.2.1 t.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [histories, mem_product, Fintype.mem_piFinset] at hh ⊢
    exact ⟨hh.1 0, hh.2 0, fun i => hh.1 _, fun i => hh.2 _⟩
  · intro t ht
    simp only [histories, mem_product, Fintype.mem_piFinset] at ht ⊢
    exact ⟨fun i => Fin.cases ht.1 ht.2.2.1 i, fun i => Fin.cases ht.2.1 ht.2.2.2 i⟩
  · intro h _
    simp
  · intro t _
    simp
  · intro h _
    simp
abbrev BirthAddr (N: ℕ) :=
  (Fin K × Fin (padCount x + 1)) ⊕ (Fin N × Fin K) ⊕ (Fin (N + 1) × Fin B)
def batchPrimes (n: Particle x d → ℕ): List ℕ :=
  (∑ xp : Particle x d, Multiset.replicate (n xp) xp.1.1).sort (· ≤ ·)
variable {x d Y d₀ u v r B} in
def births {N: ℕ} (s: ChainState x d Y d₀ u v r B) (h: History x d Y d₀ u v r N) :
    BirthAddr (K := K) x B N → Option ℕ
  | .inl (i, k) => some (s.2.1.1 i k)
  | .inr (.inl (j, i)) => if (h.2 j).2.2.2.1 i |>.2 then none else some ((h.2 j).2.2.2.1 i).1
  | .inr (.inr (j, k)) => (batchPrimes x d (h.1 j).2)[k.1]?
open scoped Classical in
def distinctSum (N: ℕ): ℂ :=
  ∑ s, (chainMeasure q x d Y d₀ u v r B N s : ℂ) * chainInit x d Y d₀ u v r B s *
    ∑ h ∈ (histories x d Y d₀ u v r B N).filter (fun h => BirthsDistinct (births s h)),
      chainWeight q A₀ s h * chainInit x d Y d₀ u v r B (chainEnd s h)
end Chain
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
section Births
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
def optBirth: Option ℕ → Multiset ℕ
  | none => 0
  | some p => {p}
theorem birthsDistinct_iff_nodup {α: Type*} [Fintype α] (β: α → Option ℕ) :
    BirthsDistinct β ↔ (∑ a, optBirth (β a)).Nodup := by
  classical
  have hcount : ∀ p, Multiset.count p (∑ a, optBirth (β a)) = #{a | β a = some p} := by
    intro p
    rw [Multiset.count_sum', card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    cases h : β a with
    | none => simp [optBirth]
    | some p' =>
      by_cases hp : p' = p
      · simp [optBirth, hp]
      · simp [optBirth, hp, Ne.symm hp]
  rw [Multiset.nodup_iff_count_le_one]
  simp only [hcount, card_le_one, mem_filter, mem_univ, true_and, BirthsDistinct]
  exact ⟨fun h p a ha a' ha' => h a a' p ha ha', fun h a a' p ha ha' => h p a ha a' ha'⟩
variable {x d}
def batchBirths (n: Particle x d → ℕ): Multiset ℕ :=
  ∑ xp : Particle x d, Multiset.replicate (n xp) xp.1.1
variable {Y d₀ u v r}
def freshBirths (c: EdgeChoice x d Y d₀ u v r): Multiset ℕ :=
  ∑ i, if (c.2.2.2.1 i).2 then 0 else {(c.2.2.2.1 i).1}
def initBirths {J: ℕ} (act: Lists K J): Multiset ℕ := ∑ i, ∑ k, {act i k}
def newBirths {N: ℕ} (h: History x d Y d₀ u v r N): Multiset ℕ :=
  ∑ j, batchBirths (h.1 j).2 + ∑ j, freshBirths (h.2 j)
theorem coe_batchPrimes (n: Particle x d → ℕ): (batchPrimes x d n: Multiset ℕ) = batchBirths n :=
  Multiset.sort_eq _ _
theorem length_batchPrimes (n: Particle x d → ℕ) :
    (batchPrimes x d n).length = ∑ xp, n xp := by
  rw [← Multiset.coe_card, coe_batchPrimes, batchBirths, Multiset.card_sum]
  simp
theorem sum_optBirth_getElem? (l: List ℕ) (hl: l.length ≤ B) :
    ∑ k : Fin B, optBirth l[k.1]? = (l : Multiset ℕ) := by
  induction l generalizing B with
  | nil => simp [optBirth]
  | cons a l ih =>
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by simp at hl; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ]
    rw [ih B (by simpa using hl)]
    simp [optBirth]
theorem birthsDistinct_iff {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (h : History x d Y d₀ u v r N) (hb : ∀ j, (batchPrimes x d (h.1 j).2).length ≤ B) :
    BirthsDistinct (births s h) ↔ (initBirths s.2.1.1 + newBirths h).Nodup := by
  rw [birthsDistinct_iff_nodup]
  have hsum : ∑ a, optBirth (births s h a) = initBirths s.2.1.1 + newBirths h := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, births, newBirths, initBirths,
      freshBirths]
    congr 1
    rw [add_comm]
    congr 1
    · exact sum_congr rfl fun j _ => by
        rw [sum_optBirth_getElem? B _ (hb j), coe_batchPrimes]
    · refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
  rw [hsum]
theorem length_batchPrimes_le {N: ℕ} {s: ChainState x d Y d₀ u v r B}
    {h : History x d Y d₀ u v r N} (hw : chainWeight q A₀ s h ≠ 0) (j : Fin (N + 1)) :
    (batchPrimes x d (h.1 j).2).length ≤ B := by
  classical
  have hg : chainGhostCoef q x d Y d₀ u v r B N j (chainVisit s h j) (h.1 j) ≠ 0 :=
    fun h0 => hw (by rw [chainWeight, prod_eq_zero (mem_univ j) h0, zero_mul])
  have hv : GhostValid (HitsAt x d (chainVisit s h j).1.1) B (chainVisit s h j).2.2.1 (h.1 j) := by
    by_contra hv
    exact hg (by rw [chainGhostCoef, ghostCoef, ite_eq_right hv])
  rw [length_batchPrimes]
  refine le_trans (sum_le_sum fun xp _ => ?_) hv.2.2
  exact Nat.le_add_left _ _
variable (Y d₀ u v r) in
open scoped Classical in
def distinctFold (N: ℕ): ℕ → ℕ → ChainState x d Y d₀ u v r B → Multiset ℕ → ℂ
  | 0, t, s, Bn => ∑ g ∈ multBox B ×ˢ multBox B,
      chainGhostCoef q x d Y d₀ u v r B N t s g * (if (Bn + batchBirths g.2).Nodup then 1 else 0) *
        chainInit x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s g)
  | n + 1, t, s, Bn => ∑ g ∈ multBox B ×ˢ multBox B, ∑ c ∈ edgeChoices x d Y d₀ u v r,
      chainGhostCoef q x d Y d₀ u v r B N t s g *
        chainEdgeCoef q A₀ x d Y d₀ u v r B N (chainGhostOut x d Y d₀ u v r B s g) c *
        (if (Bn + batchBirths g.2 + freshBirths c).Nodup then 1 else 0) *
        distinctFold N n (t + 1)
          (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s g) c)
          (Bn + batchBirths g.2 + freshBirths c)
def offsetWeight (M t: ℕ) {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (h : History x d Y d₀ u v r N) : ℂ :=
  (∏ j : Fin (N + 1), chainGhostCoef q x d Y d₀ u v r B M (j + t) (chainVisit s h j) (h.1 j)) *
    ∏ j : Fin N, chainEdgeCoef q A₀ x d Y d₀ u v r B M
      (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) (h.1 j.castSucc)) (h.2 j)
private theorem births_chainVisit_cons_succ {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d) (e : EdgeChoice x d Y d₀ u v r) (h : History x d Y d₀ u v r N)
    (j : Fin (N + 1)) :
    chainVisit (N := N + 1) s (Fin.cons c h.1, Fin.cons e h.2) j.succ =
      chainVisit (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    simp only [chainVisit] at ih ⊢
    rw [Fin.induction_succ, Fin.induction_succ, ← Fin.succ_castSucc, ih]
    simp
private theorem births_chainEnd_cons {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d) (e : EdgeChoice x d Y d₀ u v r) (h : History x d Y d₀ u v r N) :
    chainEnd (N := N + 1) s (Fin.cons c h.1, Fin.cons e h.2) =
      chainEnd (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h := by
  rw [chainEnd, ← Fin.succ_last, births_chainVisit_cons_succ]
  rfl
private theorem births_sum_histories_zero (F: History x d Y d₀ u v r 0 → ℂ) :
    ∑ h ∈ histories x d Y d₀ u v r B 0, F h =
      ∑ c ∈ multBox B ×ˢ multBox B, F (fun _ => c, Fin.elim0) := by
  refine sum_nbij' (fun h => h.1 0) (fun c => (fun _ => c, Fin.elim0)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [histories, mem_product, Fintype.mem_piFinset] at hh ⊢
    exact hh.1 0
  · intro c hc
    simp only [histories, mem_product, Fintype.mem_piFinset] at hc ⊢
    exact ⟨fun _ => hc, fun i => i.elim0⟩
  · intro h _
    exact Prod.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]) (Subsingleton.elim _ _)
  · intro c _
    rfl
  · intro h _
    congr 1
    exact Prod.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]) (Subsingleton.elim _ _)
private theorem births_sum_histories_succ {N: ℕ} (F: History x d Y d₀ u v r (N + 1) → ℂ) :
    ∑ h ∈ histories x d Y d₀ u v r B (N + 1), F h =
      ∑ c ∈ multBox B ×ˢ multBox B, ∑ e ∈ edgeChoices x d Y d₀ u v r,
        ∑ h ∈ histories x d Y d₀ u v r B N, F (Fin.cons c h.1, Fin.cons e h.2) := by
  simp only [← sum_product']
  refine sum_nbij' (fun h => (h.1 0, h.2 0, Fin.tail h.1, Fin.tail h.2))
    (fun t => (Fin.cons t.1 t.2.2.1, Fin.cons t.2.1 t.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [histories, mem_product, Fintype.mem_piFinset] at hh ⊢
    exact ⟨hh.1 0, hh.2 0, fun i => hh.1 _, fun i => hh.2 _⟩
  · intro t ht
    simp only [histories, mem_product, Fintype.mem_piFinset] at ht ⊢
    exact ⟨fun i => Fin.cases ht.1 ht.2.2.1 i, fun i => Fin.cases ht.2.1 ht.2.2.2 i⟩
  · intro h _
    simp
  · intro t _
    simp
  · intro h _
    simp
open scoped Classical in
theorem distinctFold_eq_sum (N: ℕ) :
    ∀ (n t : ℕ) (s : ChainState x d Y d₀ u v r B) (Bn : Multiset ℕ),
      distinctFold q A₀ Y d₀ u v r B N n t s Bn =
        ∑ h ∈ histories x d Y d₀ u v r B n, offsetWeight q A₀ B N t s h *
          (if (Bn + newBirths h).Nodup then 1 else 0) *
          chainInit x d Y d₀ u v r B (chainEnd s h) := by
  intro n
  induction n with
  | zero =>
    intro t s Bn
    rw [births_sum_histories_zero]
    simp only [distinctFold, offsetWeight, newBirths, Fin.prod_univ_succ, Fin.prod_univ_zero,
      mul_one, Fin.val_zero, zero_add, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  | succ n ih =>
    intro t s Bn
    rw [births_sum_histories_succ]
    simp only [distinctFold, ih, mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => sum_congr rfl fun h _ => ?_
    have h0 : chainVisit (N := n + 1) s (Fin.cons c h.1, Fin.cons e h.2) 0 = s := rfl
    have hw : offsetWeight q A₀ B N t s (N := n + 1) (Fin.cons c h.1, Fin.cons e h.2) =
        chainGhostCoef q x d Y d₀ u v r B N t s c *
          chainEdgeCoef q A₀ x d Y d₀ u v r B N (chainGhostOut x d Y d₀ u v r B s c) e *
          offsetWeight q A₀ B N (t + 1)
            (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h := by
      simp only [offsetWeight, Fin.prod_univ_succ (n := n + 1), Fin.prod_univ_succ (n := n),
        births_chainVisit_cons_succ, Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.val_zero,
        ← Fin.succ_castSucc, Fin.castSucc_zero, h0, zero_add]
      simp only [add_assoc, add_comm 1 t]
      ring
    have hb : newBirths (N := n + 1) (Fin.cons c h.1, Fin.cons e h.2) =
        batchBirths c.2 + freshBirths e + newBirths h := by
      simp only [newBirths, Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n),
        Fin.cons_zero, Fin.cons_succ]
      abel
    rw [hw, hb, births_chainEnd_cons, ← add_assoc Bn, ← add_assoc Bn]
    by_cases hnd : (Bn + batchBirths c.2 + freshBirths e + newBirths h).Nodup
    · rw [ite_eq_left hnd, ite_eq_left (Multiset.nodup_add.1 hnd).1]
      ring
    · rw [ite_eq_right hnd]
      split_ifs <;> ring
open scoped Classical in
theorem distinctSum_eq_sum_distinctFold (N: ℕ) :
    distinctSum q A₀ x d Y d₀ u v r B N =
      ∑ s, (chainMeasure q x d Y d₀ u v r B N s : ℂ) * chainInit x d Y d₀ u v r B s *
        distinctFold q A₀ Y d₀ u v r B N N 0 s (initBirths s.2.1.1) := by
  rw [distinctSum]
  refine sum_congr rfl fun s _ => ?_
  rw [distinctFold_eq_sum, sum_filter]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  have hw : offsetWeight q A₀ B N 0 s h = chainWeight q A₀ s h := by
    simp [offsetWeight, chainWeight]
  rw [hw]
  by_cases h0 : chainWeight q A₀ s h = 0
  · simp [h0]
  · rw [birthsDistinct_iff B s h (length_batchPrimes_le q A₀ B h0)]
    split_ifs <;> simp
end Births
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
open scoped Matrix
variable {K: ℕ}
section Free
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
abbrev FreeState := (freeRootModel d Y d₀ u v r).State x d
abbrev FreeChoice :=
  (Fin K → Equiv.Perm (Fin (padCount x + 1))) × ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) ×
    (Fin K → ℕ) × (Fin K → Equiv.Perm (Fin (padCount x + 1)))
def freeChoices: Finset (FreeChoice x d Y d₀ u v r) :=
  univ ×ˢ univ ×ˢ Fintype.piFinset (fun i => band x (d.a i)) ×ˢ univ
variable {x d Y d₀ u v r B}
def toEdge (c: FreeChoice x d Y d₀ u v r) (St: Finset (Fin K)) (fl: Fin K → Bool) :
    EdgeChoice x d Y d₀ u v r :=
  (c.1, St, c.2.1, fun i => (c.2.2.1 i, fl i), c.2.2.2)
abbrev toEdge₀ (c: FreeChoice x d Y d₀ u v r): EdgeChoice x d Y d₀ u v r :=
  toEdge c ∅ fun _ => false
def chainFree (s: ChainState x d Y d₀ u v r B): FreeState x d Y d₀ u v r :=
  ⟨(s.1, s.2.1.1), by
    classical
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, s.2.1.2⟩, fun _ _ => trivial⟩⟩
variable (x d Y d₀ u v r B) in
def FreeValid (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): Prop :=
  edgeTgt s c ∈ lists x d (padCount x) ∧
    (∀ i i' h, (c.2.2.2.1 i).1 ≠ s.2.1.1 i' h) ∧
    d₀ ≤ (edgePad s c : ℝ) ∧ (edgePad s c : ℝ) < 2 * d₀ ∧ (edgePad s c : ℤ) ∣ edgeDet s c ∧
    (GoodFirst Y d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 ∧
      GoodSecond x d d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1) ∧
    (GoodFirst Y d₀ (tau r (complement c.2.2.1.1) / tau r c.2.2.1.1) (edgeTgt s c) ∧
      GoodSecond x d d₀ (tau r (complement c.2.2.1.1) / tau r c.2.2.1.1) (edgeTgt s c))
variable (x d Y d₀ u v r B) in
def MemValid (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): Prop :=
  (∀ i, (c.2.2.2.1 i).2 = true → ∃ xp : Particle x d, xp.1 = edgePromoted c i ∧
      1 ≤ s.2.2.1 xp) ∧
    (∀ i ∈ c.2.1, edgeStored s c i ∈ particles x d) ∧
    edgeMem s c ∈ memStates B
theorem edgeValid_iff (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    EdgeValid x d Y d₀ u v r B s c ↔
      FreeValid x d Y d₀ u v r B s c ∧ MemValid x d Y d₀ u v r B s c := by
  simp only [EdgeValid, FreeValid, MemValid, and_assoc]
theorem freeValid_toEdge (s: ChainState x d Y d₀ u v r B) (c: FreeChoice x d Y d₀ u v r)
    (St : Finset (Fin K)) (fl : Fin K → Bool) :
    FreeValid x d Y d₀ u v r B s (toEdge c St fl) ↔ FreeValid x d Y d₀ u v r B s (toEdge₀ c) :=
  Iff.rfl
theorem freeValid_congr {s s' : ChainState x d Y d₀ u v r B} (h₁: s'.1 = s.1) (h₂: s'.2.1 = s.2.1)
    (c : EdgeChoice x d Y d₀ u v r) :
    FreeValid x d Y d₀ u v r B s' c ↔ FreeValid x d Y d₀ u v r B s c := by
  have ht : edgeTgt s' c = edgeTgt s c := by
    unfold edgeTgt edgeSrc
    rw [h₂]
  simp only [FreeValid, ht, edgeSrc, edgePad, edgeDet, h₁, h₂]
def freeKernel (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℂ :=
  ((d₀ / edgePad s c * dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y) *
      dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y) *
      plateau ((edgeDet s c / edgePad s c : ℤ) / Y) : ℝ) : ℂ) *
    ((if edgeDet s c / edgePad s c = ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) : ℤ) -
        (∏ i, (c.2.2.2.1 i).1 : ℕ) then 1 else 0) -
      arcIntegral A₀ x Y (edgeDet s c / edgePad s c -
        (∏ i, edgeSrc s c i (Fin.last _) : ℕ) + (∏ i, (c.2.2.2.1 i).1 : ℕ)))
open scoped Classical in
def freeCoef (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℂ :=
  if FreeValid x d Y d₀ u v r B s c then
    (((((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 * (d.bandMass x)⁻¹ : ℝ) : ℂ) *
      freeKernel A₀ s c
  else 0
theorem freeCoef_congr {s s' : ChainState x d Y d₀ u v r B} (h₁: s'.1 = s.1) (h₂: s'.2.1 = s.2.1)
    (c : EdgeChoice x d Y d₀ u v r) : freeCoef A₀ s' c = freeCoef A₀ s c := by
  obtain ⟨z, a, m⟩ := s
  obtain ⟨z', a', m'⟩ := s'
  simp only at h₁ h₂
  subst h₁ h₂
  rfl
open scoped Classical in
def freeOut (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    FreeState x d Y d₀ u v r :=
  if h : FreeValid x d Y d₀ u v r B s c then
    ⟨(c.2.2.1, edgeTgt s c), by
      classical
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, h.1⟩, fun _ _ => trivial⟩⟩
  else chainFree s
def permFree (a: FreeState x d Y d₀ u v r) (σ: Fin K → Equiv.Perm (Fin (padCount x + 1))) :
    FreeState x d Y d₀ u v r :=
  ⟨(a.1.1, fun i => a.1.2 i ∘ σ i), by
    classical
    have ha := (freeRootModel d Y d₀ u v r).mem_lists a
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨?_, fun i => ?_⟩⟩,
      fun _ _ => trivial⟩
    · simp only [Fintype.mem_piFinset, Function.comp_apply]
      exact fun i h => mem_band_of_mem_lists ha i _
    · exact (injective_of_mem_lists ha i).comp (σ i).injective⟩
theorem sum_freeSymOp_mul (a: FreeState x d Y d₀ u v r) (H: FreeState x d Y d₀ u v r → ℂ) :
    ∑ b, (freeRootModel d Y d₀ u v r).symOp x d a b * H b =
      (((padCount x + 1).factorial ^ K : ℕ) : ℂ)⁻¹ * ∑ σ, H (permFree a σ) := by
  classical
  have ha := (freeRootModel d Y d₀ u v r).mem_lists a
  have hinj : Function.Injective (permFree a) := by
    intro σ σ' h
    funext i
    have h' := congrArg (fun b : FreeState x d Y d₀ u v r => b.1.2 i) h
    exact Equiv.ext fun k => injective_of_mem_lists ha i (congrFun h' k)
  have himage : univ.filter (fun b : FreeState x d Y d₀ u v r => a.1.1 = b.1.1 ∧
      ∃ σ : Fin K → Equiv.Perm (Fin (padCount x + 1)), ∀ i, b.1.2 i = a.1.2 i ∘ σ i) =
      univ.image (permFree a) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hz, σ, hσ⟩
      exact ⟨σ, Subtype.ext (Prod.ext hz (funext fun i => (hσ i).symm))⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨rfl, σ, fun i => rfl⟩
  simp only [PosModel.symOp, ite_mul, zero_mul]
  rw [← sum_filter, himage, sum_image fun σ _ σ' _ h => hinj h, mul_sum]
def replaceLast {J: ℕ} (p: Lists K J) (lab: Fin K → ℕ): Lists K J :=
  fun i h => if h = Fin.last _ then lab i else p i h
def mkFree (z: ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) (l: Lists K (padCount x))
    (hl : l ∈ lists x d (padCount x)) : FreeState x d Y d₀ u v r :=
  ⟨(z, l), by
    classical
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, hl⟩, fun _ _ => trivial⟩⟩
theorem sum_rowOp_mul (A₀: ℝ) (m: FreeState x d Y d₀ u v r)
    (H : FreeState x d Y d₀ u v r → ℂ) :
    ∑ k, (freeRootModel d Y d₀ u v r).rowOp 1 A₀ x d Y d₀ m k * H k =
      ∑ z', ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i)),
        if h : replaceLast m.1.2 lab ∈ lists x d (padCount x) then
          (freeRootModel d Y d₀ u v r).rowOp 1 A₀ x d Y d₀ m (mkFree z' _ h) *
            H (mkFree z' _ h)
        else 0 := by
  classical
  have hpad : ∀ k, (freeRootModel d Y d₀ u v r).rowOp 1 A₀ x d Y d₀ m k ≠ 0 →
      replaceLast m.1.2 (fun i => k.1.2 i (Fin.last _)) = k.1.2 := by
    intro k hk
    have hc : ∀ i (h : Fin (padCount x)), k.1.2 i h.castSucc = m.1.2 i h.castSucc := by
      by_contra hc
      exact hk (by simp only [PosModel.rowOp, hc, false_and, ite_false])
    funext i h
    induction h using Fin.lastCases with
    | last => simp [replaceLast]
    | cast h => simp [replaceLast, (Fin.castSucc_lt_last h).ne, hc i h]
  rw [← sum_product']
  refine sum_bij_ne_zero (fun k _ _ => (k.1.1, fun i => k.1.2 i (Fin.last _))) ?_ ?_ ?_ ?_
  · intro k _ _
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨mem_univ _, fun i =>
      mem_band_of_mem_lists ((freeRootModel d Y d₀ u v r).mem_lists k) i _⟩
  · intro k _ hk k' _ hk' h
    have hz := congrArg Prod.fst h
    have hl := congrArg Prod.snd h
    simp only at hz hl
    refine Subtype.ext (Prod.ext hz ?_)
    rw [← hpad k (left_ne_zero_of_mul hk), ← hpad k' (left_ne_zero_of_mul hk'), hl]
  · rintro ⟨z', lab⟩ _ hne
    by_cases h : replaceLast m.1.2 lab ∈ lists x d (padCount x)
    · refine ⟨mkFree z' _ h, mem_univ _, ?_, ?_⟩
      · simpa only [dite_eq_left h] using hne
      · simp [mkFree, replaceLast]
    · exact absurd (dite_eq_right h) hne
  · intro k _ hk
    have hk' := hpad k (left_ne_zero_of_mul hk)
    have hl : replaceLast m.1.2 (fun i => k.1.2 i (Fin.last _)) ∈ lists x d (padCount x) := by
      rw [hk']
      exact (freeRootModel d Y d₀ u v r).mem_lists k
    simp only [dite_eq_left hl]
    congr 2 <;> exact Subtype.ext (Prod.ext rfl hk'.symm)
theorem comp_perm_mem_lists_iff {J: ℕ} (l: Lists K J) (σ: Fin K → Equiv.Perm (Fin (J + 1))) :
    (fun i => l i ∘ σ i) ∈ lists x d J ↔ l ∈ lists x d J := by
  classical
  simp only [lists, mem_filter, Fintype.mem_piFinset, Function.comp_apply]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i h => by simpa using h₁ i ((σ i).symm h), fun i => ?_⟩
    have := (h₂ i).comp (σ i).symm.injective
    simpa [Function.comp_def] using this
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i h => h₁ i _, fun i => (h₂ i).comp (σ i).injective⟩
theorem sum_diagonal_sandwich_mul {ι: Type*} [Fintype ι] [DecidableEq ι] (g: ι → ℂ)
    (S T : Matrix ι ι ℂ) (F : ι → ℂ) (a : ι) :
    ∑ b, (Matrix.diagonal g * S * T * S * Matrix.diagonal g) a b * F b =
      g a * ∑ m, S a m * ∑ k, T m k * ∑ b, S k b * (g b * F b) := by
  have hD : Matrix.diagonal g *ᵥ F = fun b => g b * F b :=
    funext fun b => Matrix.mulVec_diagonal g F b
  change ((Matrix.diagonal g * S * T * S * Matrix.diagonal g) *ᵥ F) a = _
  rw [← Matrix.mulVec_mulVec, hD, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rfl
open scoped Classical in
theorem goodOp_apply (a b: FreeState x d Y d₀ u v r) :
    (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ a b =
      if a = b then (if GoodFirst Y d₀ (tau r (complement a.1.1.1) / tau r a.1.1.1) a.1.2 ∧
        GoodSecond x d d₀ (tau r (complement a.1.1.1) / tau r a.1.1.1) a.1.2 then 1 else 0)
      else 0 := by
  classical
  simp only [PosModel.goodOp, Matrix.diagonal_apply]
  rfl
theorem sum_edgeOp_mul_eq (s: ChainState x d Y d₀ u v r B) (F: FreeState x d Y d₀ u v r → ℂ) :
    ∑ s', (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ (chainFree s) s' * F s' =
      ∑ c ∈ freeChoices x d Y d₀ u v r, freeCoef A₀ s (toEdge₀ c) * F (freeOut s (toEdge₀ c)) := by
  classical
  set g : FreeState x d Y d₀ u v r → ℂ := fun b =>
    if GoodFirst Y d₀ (tau r (complement b.1.1.1) / tau r b.1.1.1) b.1.2 ∧
      GoodSecond x d d₀ (tau r (complement b.1.1.1) / tau r b.1.1.1) b.1.2 then 1 else 0 with hg
  have hG : (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ = Matrix.diagonal g := by
    ext b b'
    rw [goodOp_apply, Matrix.diagonal_apply]
  have hexp := sum_diagonal_sandwich_mul g ((freeRootModel d Y d₀ u v r).symOp x d)
    ((freeRootModel d Y d₀ u v r).rowOp 1 A₀ x d Y d₀) F (chainFree s)
  rw [← hG] at hexp
  rw [PosModel.edgeOp, hexp, sum_freeSymOp_mul (chainFree s)]
  simp only [sum_freeSymOp_mul, sum_rowOp_mul]
  simp only [freeChoices, sum_product, mul_sum]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun z' _ => sum_congr rfl fun lab _ => ?_
  by_cases hl : replaceLast (permFree (chainFree s) σ).1.2 lab ∈ lists x d (padCount x)
  · rw [dite_eq_left hl]
    simp only [mul_sum]
    refine sum_congr rfl fun σ' _ => ?_
    set ec := toEdge₀ (σ, z', lab, σ')
    have htgt : edgeTgt s ec = fun i => replaceLast (permFree (chainFree s) σ).1.2 lab i ∘ σ' i :=
      rfl
    have htgt_mem : edgeTgt s ec ∈ lists x d (padCount x) := by
      rw [htgt, comp_perm_mem_lists_iff]
      exact hl
    have hban : (∀ i i' h, (ec.2.2.2.1 i).1 ≠ s.2.1.1 i' h) ↔
        ∀ i i' (h : Fin (padCount x + 1)),
          (mkFree z' _ hl).1.2 i (Fin.last _) ≠ (permFree (chainFree s) σ).1.2 i' h := by
      have hlast : ∀ i, (mkFree z' _ hl).1.2 i (Fin.last _) = (ec.2.2.2.1 i).1 := fun i => by
        simp [mkFree, replaceLast, ec, toEdge]
      simp only [hlast]
      exact ⟨fun h i i' k => h i i' _, fun h i i' k => by
        simpa [permFree, chainFree] using h i i' ((σ i').symm k)⟩
    have hperm : permFree (mkFree z' _ hl) σ' = mkFree z' (edgeTgt s ec) htgt_mem := rfl
    have hrow : (freeRootModel d Y d₀ u v r).rowOp 1 A₀ x d Y d₀ (permFree (chainFree s) σ)
        (mkFree z' _ hl) =
          if (∀ i i' h, (ec.2.2.2.1 i).1 ≠ s.2.1.1 i' h) ∧ d₀ ≤ (edgePad s ec : ℝ) ∧
            (edgePad s ec : ℝ) < 2 * d₀ ∧ (edgePad s ec : ℤ) ∣ edgeDet s ec then
            (((d.bandMass x)⁻¹ : ℝ) : ℂ) * freeKernel A₀ s ec
          else 0 := by
      have hpad : ∀ i (h : Fin (padCount x)), (mkFree z' _ hl).1.2 i h.castSucc =
          (permFree (chainFree s) σ).1.2 i h.castSucc := fun i h => by
        simp [mkFree, replaceLast, (Fin.castSucc_lt_last h).ne]
      have hlast : lastProd (mkFree z' _ hl).1.2 = ∏ i, (ec.2.2.2.1 i).1 := by
        simp [lastProd, mkFree, replaceLast, ec, toEdge]
      have hD : padProd (permFree (chainFree s) σ).1.2 = edgePad s ec := rfl
      have hb : lastProd (permFree (chainFree s) σ).1.2 = ∏ i, edgeSrc s ec i (Fin.last _) := rfl
      have hdet : (freeRootModel d Y d₀ u v r).det (permFree (chainFree s) σ).1.1
          (mkFree z' _ hl).1.1 = edgeDet s ec := rfl
      simp only [PosModel.rowOp, hpad, implies_true, true_and, ← hban, hD, hb, hlast, hdet,
        one_rpow, mul_one, freeKernel]
      by_cases hc : (∀ i i' h, (ec.2.2.2.1 i).1 ≠ s.2.1.1 i' h) ∧ d₀ ≤ (edgePad s ec : ℝ) ∧
          (edgePad s ec : ℝ) < 2 * d₀ ∧ (edgePad s ec : ℤ) ∣ edgeDet s ec
      · rw [ite_eq_left hc, ite_eq_left hc]
        push_cast
        ring
      · rw [ite_eq_right hc, ite_eq_right hc]
    have hgs : g (chainFree s) = if GoodFirst Y d₀ (tau r (complement s.1.1) / tau r s.1.1)
        s.2.1.1 ∧ GoodSecond x d d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 then 1
        else 0 := rfl
    have hgt : g (mkFree z' (edgeTgt s ec) htgt_mem) = if GoodFirst Y d₀
        (tau r (complement z'.1) / tau r z'.1) (edgeTgt s ec) ∧ GoodSecond x d d₀
        (tau r (complement z'.1) / tau r z'.1) (edgeTgt s ec) then 1 else 0 := rfl
    rw [hperm, hrow, hgs, hgt, freeCoef]
    by_cases hv : FreeValid x d Y d₀ u v r B s ec
    · have hout : freeOut s ec = mkFree z' (edgeTgt s ec) htgt_mem := by
        rw [freeOut, dite_eq_left hv]
        rfl
      obtain ⟨-, hb, hd₁, hd₂, hdvd, hga, hgt⟩ := hv
      have hc : (∀ i i' h, (ec.2.2.2.1 i).1 ≠ s.2.1.1 i' h) ∧ d₀ ≤ (edgePad s ec : ℝ) ∧
          (edgePad s ec : ℝ) < 2 * d₀ ∧ (edgePad s ec : ℤ) ∣ edgeDet s ec := ⟨hb, hd₁, hd₂, hdvd⟩
      have hv : FreeValid x d Y d₀ u v r B s ec := ⟨htgt_mem, hb, hd₁, hd₂, hdvd, hga, hgt⟩
      have e₁ : (if GoodFirst Y d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 ∧
          GoodSecond x d d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 then (1 : ℂ)
          else 0) = 1 := ite_eq_left hga
      have e₂ : (if GoodFirst Y d₀ (tau r (complement z'.1) / tau r z'.1) (edgeTgt s ec) ∧
          GoodSecond x d d₀ (tau r (complement z'.1) / tau r z'.1) (edgeTgt s ec) then (1 : ℂ)
          else 0) = 1 := ite_eq_left hgt
      rw [e₁, e₂, ite_eq_left hc, ite_eq_left hv, hout]
      push_cast
      ring
    · rw [ite_eq_right hv, zero_mul]
      by_cases hga : GoodFirst Y d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 ∧
          GoodSecond x d d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1
      swap
      · simp only [hga, ite_false, zero_mul]
      by_cases hgt : GoodFirst Y d₀ (tau r (complement z'.1) / tau r z'.1) (edgeTgt s ec) ∧
          GoodSecond x d d₀ (tau r (complement z'.1) / tau r z'.1) (edgeTgt s ec)
      swap
      · simp only [hgt, ite_false, zero_mul, mul_zero]
      have hc : ¬((∀ i i' h, (ec.2.2.2.1 i).1 ≠ s.2.1.1 i' h) ∧ d₀ ≤ (edgePad s ec : ℝ) ∧
          (edgePad s ec : ℝ) < 2 * d₀ ∧ (edgePad s ec : ℤ) ∣ edgeDet s ec) := fun h =>
        hv ⟨htgt_mem, h.1, h.2.1, h.2.2.1, h.2.2.2, hga, hgt⟩
      simp only [hc, ite_false, zero_mul, mul_zero]
  · rw [dite_eq_right hl, mul_zero, mul_zero]
    refine (sum_eq_zero fun σ' _ => ?_).symm
    have hv : ¬FreeValid x d Y d₀ u v r B s (toEdge₀ (σ, z', lab, σ')) := fun hv => hl (by
      have := hv.1
      rwa [show edgeTgt s (toEdge₀ (σ, z', lab, σ')) =
        fun i => replaceLast (permFree (chainFree s) σ).1.2 lab i ∘ σ' i from rfl,
        comp_perm_mem_lists_iff] at this)
    rw [freeCoef, ite_eq_right hv, zero_mul]
theorem primeMass_eq (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {i : Fin K} {p : ℕ} (hp : p ∈ band x (d.a i)) :
    primeMass x d p = harmonicMass (band x (d.a i)) := by
  rw [primeMass, sum_eq_single i, ite_eq_left hp]
  · intro j _ hji
    exact ite_eq_right fun hpj => disjoint_left.1 (hdisj j i hji) hpj hp
  · exact fun h => absurd (mem_univ i) h
variable (x d) in
def memLabelWeight (N: ℕ) (S: Particle x d → ℕ) (c: EdgeChoice x d Y d₀ u v r) (i: Fin K): ℝ :=
  if (c.2.2.2.1 i).2 then
    ∑ xp : Particle x d, if xp.1 = edgePromoted c i then (S xp : ℝ) else 0
  else (((c.2.2.2.1 i).1 + 1 : ℝ) * baseline q N (c.2.2.2.1 i).1)⁻¹
open scoped Classical in
def memEdgeCoef (N: ℕ) (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℝ :=
  if MemValid x d Y d₀ u v r B s c then
    pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
      pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
      ∏ i, memLabelWeight q x d N s.2.2.1 c i
  else 0
theorem chainEdgeCoef_eq_mul (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (N : ℕ) (s : ChainState x d Y d₀ u v r B)
    (c : FreeChoice x d Y d₀ u v r) (hc : c ∈ freeChoices x d Y d₀ u v r)
    (St : Finset (Fin K)) (fl : Fin K → Bool) :
    chainEdgeCoef q A₀ x d Y d₀ u v r B N s (toEdge c St fl) =
      freeCoef A₀ s (toEdge₀ c) * (memEdgeCoef q N s (toEdge c St fl) : ℂ) := by
  classical
  have hlab : ∀ i, c.2.2.1 i ∈ band x (d.a i) := by
    simp only [freeChoices, mem_product, Fintype.mem_piFinset] at hc
    exact hc.2.2.1
  have hw : ∀ i, (if (c.2.2.1 i, fl i).2 then
      (∑ xp : Particle x d, if xp.1 = edgePromoted (toEdge c St fl) i then (s.2.2.1 xp : ℝ)
        else 0) / primeMass x d (c.2.2.1 i)
      else primeWeight q x d N (c.2.2.1 i)) =
      memLabelWeight q x d N s.2.2.1 (toEdge c St fl) i * (harmonicMass (band x (d.a i)))⁻¹ := by
    intro i
    by_cases hfl : fl i = true
    · simp only [memLabelWeight, toEdge, hfl, ite_true, primeMass_eq hdisj (hlab i), div_eq_mul_inv]
    · simp only [memLabelWeight, toEdge, hfl, ite_false, Bool.false_eq_true, primeWeight,
        primeMass_eq hdisj (hlab i), one_div, mul_inv]
      ring
  have hV' : (d.bandMass x)⁻¹ = ∏ i, (harmonicMass (band x (d.a i)))⁻¹ := by
    rw [Data.bandMass, prod_inv_distrib]
  rw [chainEdgeCoef, freeCoef, memEdgeCoef]
  by_cases hf : FreeValid x d Y d₀ u v r B s (toEdge₀ c)
  · by_cases hm : MemValid x d Y d₀ u v r B s (toEdge c St fl)
    · rw [ite_eq_left ((edgeValid_iff s (toEdge c St fl)).2 ⟨hf, hm⟩), ite_eq_left hf,
        ite_eq_left hm]
      have hprod : (∏ i, if ((toEdge c St fl).2.2.2.1 i).2 then
          (∑ xp : Particle x d, if xp.1 = edgePromoted (toEdge c St fl) i then (s.2.2.1 xp : ℝ)
            else 0) / primeMass x d ((toEdge c St fl).2.2.2.1 i).1
          else primeWeight q x d N ((toEdge c St fl).2.2.2.1 i).1) =
          (∏ i, memLabelWeight q x d N s.2.2.1 (toEdge c St fl) i) * (d.bandMass x)⁻¹ := by
        rw [hV', ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => hw i
      have hk : freeKernel A₀ s (toEdge₀ c) = freeKernel A₀ s (toEdge c St fl) := rfl
      dsimp only
      rw [hprod, hk]
      simp only [freeKernel]
      push_cast
      ring
    · rw [ite_eq_right fun h => hm ((edgeValid_iff s (toEdge c St fl)).1 h).2, ite_eq_right hm]
      simp
  · rw [ite_eq_right fun h => hf ((edgeValid_iff s (toEdge c St fl)).1 h).1, ite_eq_right hf,
      zero_mul]
theorem freeOut_congr {s s' : ChainState x d Y d₀ u v r B} (h₁: s'.1 = s.1) (h₂: s'.2.1 = s.2.1)
    (c : EdgeChoice x d Y d₀ u v r) : freeOut s' c = freeOut s c := by
  obtain ⟨z, a, m⟩ := s
  obtain ⟨z', a', m'⟩ := s'
  simp only at h₁ h₂
  subst h₁ h₂
  rfl
theorem chainFree_chainEdgeOut (s: ChainState x d Y d₀ u v r B) (c: FreeChoice x d Y d₀ u v r)
    (St : Finset (Fin K)) (fl : Fin K → Bool)
    (h : EdgeValid x d Y d₀ u v r B s (toEdge c St fl)) :
    chainFree (chainEdgeOut x d Y d₀ u v r B s (toEdge c St fl)) = freeOut s (toEdge₀ c) := by
  have hf : FreeValid x d Y d₀ u v r B s (toEdge₀ c) := ((edgeValid_iff s _).1 h).1
  simp only [chainEdgeOut, freeOut, dite_eq_left h, dite_eq_left hf]
  rfl
theorem lineOf_eq_of_dvd_det {p: ℕ} (hp: p.Prime) {z z' : ℤ × ℤ} (hz: Int.gcd z.1 z.2 = 1)
    (hz' : Int.gcd z'.1 z'.2 = 1) (hdvd : (p : ℤ) ∣ z.1 * z'.2 - z.2 * z'.1) :
    lineOf p z = lineOf p z' := by
  have : Fact p.Prime := ⟨hp⟩
  have hne {w : ℤ × ℤ} (h : Int.gcd w.1 w.2 = 1) : ¬((w.1 : ZMod p) = 0 ∧ (w.2 : ZMod p) = 0) := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.2 h
    have h' := congrArg (Int.cast : ℤ → ZMod p) hab
    push_cast at h'
    rw [h₁, h₂] at h'
    simp at h'
  have hval (w : ZMod p) : w.val ≠ p := (ZMod.val_lt w).ne
  have hd : (z.1 : ZMod p) * z'.2 - z.2 * z'.1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
    push_cast at this
    exact this
  simp only [lineOf]
  by_cases h₁ : (z.1 : ZMod p) = 0 <;> by_cases h₁' : (z'.1 : ZMod p) = 0
  · simp [h₁, h₁']
  ·
    have h₂ : (z.2 : ZMod p) ≠ 0 := fun h => hne hz ⟨h₁, h⟩
    rw [h₁, zero_mul, zero_sub, neg_eq_zero] at hd
    exact absurd ((mul_eq_zero.1 hd).resolve_left h₂) h₁'
  · have h₂' : (z'.2 : ZMod p) ≠ 0 := fun h => hne hz' ⟨h₁', h⟩
    rw [h₁', mul_zero, sub_zero] at hd
    exact absurd ((mul_eq_zero.1 hd).resolve_right h₂') h₁
  · simp only [h₁, h₁', ite_false]
    congr 1
    field_simp
    linear_combination -hd
theorem mem_edgeTgt_iff (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r)
    (p : ℕ) : (∃ i h, edgeTgt s c i h = p) ↔
      (∃ i, ∃ h : Fin (padCount x), edgeSrc s c i h.castSucc = p) ∨ ∃ i, (c.2.2.2.1 i).1 = p := by
  constructor
  · rintro ⟨i, h, rfl⟩
    simp only [edgeTgt]
    induction hk : c.2.2.2.2 i h using Fin.lastCases with
    | last => exact Or.inr ⟨i, by simp⟩
    | cast k => exact Or.inl ⟨i, k, by simp [(Fin.castSucc_lt_last k).ne]⟩
  · rintro (⟨i, k, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨i, (c.2.2.2.2 i).symm k.castSucc, ?_⟩
      simp [edgeTgt, (Fin.castSucc_lt_last k).ne]
    · refine ⟨i, (c.2.2.2.2 i).symm (Fin.last _), ?_⟩
      simp [edgeTgt]
section Admissible
variable {s: ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
  (hv : FreeValid x d Y d₀ u v r B s c)
include hv
theorem lineOf_eq_of_stay {p: ℕ} (hp: p.Prime) (h₁: ∃ i h, s.2.1.1 i h = p)
    (h₂ : ∃ i h, edgeTgt s c i h = p) : lineOf p s.1.1 = lineOf p c.2.2.1.1 := by
  rcases (mem_edgeTgt_iff s c p).1 h₂ with ⟨i, k, hk⟩ | ⟨i, hi⟩
  ·
    have hD : (p : ℤ) ∣ (edgePad s c : ℤ) := by
      refine Int.natCast_dvd_natCast.2 ?_
      rw [edgePad, ← hk]
      exact (dvd_prod_of_mem (fun k => edgeSrc s c i k.castSucc) (mem_univ k)).trans
        (dvd_prod_of_mem (fun i => ∏ k : Fin (padCount x), edgeSrc s c i k.castSucc)
          (mem_univ i))
    have hz := (mem_filter.1 s.1.2).2.1
    have hz' := (mem_filter.1 c.2.2.1.2).2.1
    exact lineOf_eq_of_dvd_det hp hz hz' (hD.trans hv.2.2.2.2.1)
  · obtain ⟨i', h', hp'⟩ := h₁
    exact absurd (hi.trans hp'.symm) (hv.2.1 i i' h')
theorem leave_iff (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) (p: ℕ) :
    ((∃ i h, s.2.1.1 i h = p) ∧ ¬∃ i h, edgeTgt s c i h = p) ↔
      ∃ i, edgeSrc s c i (Fin.last _) = p := by
  have hs := s.2.1.2
  constructor
  · rintro ⟨⟨i, h, rfl⟩, hn⟩
    refine ⟨i, ?_⟩
    induction hk : (c.1 i).symm h using Fin.lastCases with
    | last =>
      simp only [edgeSrc, ← hk, Equiv.apply_symm_apply]
    | cast k =>
      refine absurd ((mem_edgeTgt_iff s c _).2 (Or.inl ⟨i, k, ?_⟩)) hn
      simp only [edgeSrc, ← hk, Equiv.apply_symm_apply]
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, _, rfl⟩, fun h => ?_⟩
    rcases (mem_edgeTgt_iff s c _).1 h with ⟨i', k, hk⟩ | ⟨i', hi'⟩
    ·
      have h₁ : edgeSrc s c i' k.castSucc ∈ band x (d.a i') := mem_band_of_mem_lists hs i' _
      rw [hk] at h₁
      have hii : i' = i := by
        by_contra hne
        exact disjoint_left.1 (hdisj i' i hne) h₁ (mem_band_of_mem_lists hs i _)
      subst hii
      have := (c.1 i').injective (injective_of_mem_lists hs i' hk)
      exact (Fin.castSucc_lt_last k).ne this
    · exact hv.2.1 i' i _ hi'
theorem enter_iff (p: ℕ) :
    ((¬∃ i h, s.2.1.1 i h = p) ∧ ∃ i h, edgeTgt s c i h = p) ↔ ∃ i, (c.2.2.2.1 i).1 = p := by
  constructor
  · rintro ⟨hn, h⟩
    rcases (mem_edgeTgt_iff s c p).1 h with ⟨i, k, hk⟩ | hi
    · exact absurd ⟨i, _, hk⟩ hn
    · exact hi
  · rintro ⟨i, rfl⟩
    exact ⟨fun ⟨i', h', hp⟩ => hv.2.1 i i' h' hp.symm, (mem_edgeTgt_iff s c _).2 (Or.inr ⟨i, rfl⟩)⟩
end Admissible
end Free
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
inductive Status
  | active
  | pending (ℓ : ℕ)
  | dead
  | unborn
  deriving DecidableEq
section Lifespan
variable (p N: ℕ) (L: ℕ → ℕ) (η' : ℕ → ℝ) (A: Finset ℕ) (c: ℝ)
def lifeStep (j ℓ: ℕ): ℝ :=
  if j ∈ A then (if ℓ = L j then 1 else 0) else 1 - η' j * if ℓ = L j then 1 else 0
def lifeTail (t ℓ: ℕ): ℝ := ∏ j ∈ Ico t (N + 1), lifeStep L η' A j ℓ
def lifeQuiet (t: ℕ): ℝ := if ∀ j ∈ A, j < t then 1 else 0
def lifeValue (t: ℕ): Status → ℝ
  | .active => lifeTail N L η' A t (L t)
  | .pending ℓ => lifeTail N L η' A t ℓ - lifeQuiet A t
  | .dead => lifeQuiet A t
  | .unborn => c * (∑ ℓ ∈ range (p + 1), lifeTail N L η' A t ℓ -
      lifeQuiet A t * ∑ j ∈ range t, η' j)
def postValue (t: ℕ): Status → ℝ
  | .active => lifeTail N L η' A (t + 1) (L t)
  | .pending ℓ => lifeTail N L η' A (t + 1) ℓ - lifeQuiet A (t + 1)
  | .dead => lifeQuiet A (t + 1)
  | .unborn => if t + 1 ∈ A then c * lifeTail N L η' A (t + 1) (L (t + 1))
      else lifeValue p N L η' A c (t + 1) .unborn
variable {p N L η' A c} {t: ℕ}
theorem lifeTail_eq_mul (ht: t ≤ N) (ℓ: ℕ) :
    lifeTail N L η' A t ℓ = lifeStep L η' A t ℓ * lifeTail N L η' A (t + 1) ℓ := by
  rw [lifeTail, lifeTail, prod_eq_prod_Ico_succ_bot (by omega)]
theorem lifeTail_of_lt (ht: N < t) (ℓ: ℕ): lifeTail N L η' A t ℓ = 1 := by
  rw [lifeTail, Ico_eq_empty (by omega), prod_empty]
theorem lifeQuiet_succ (ht: t ∉ A): lifeQuiet A t = lifeQuiet A (t + 1) := by
  unfold lifeQuiet
  refine if_congr ⟨fun h j hj => (h j hj).trans (Nat.lt_succ_self t), fun h j hj => ?_⟩ rfl rfl
  have := h j hj
  have hne : j ≠ t := fun hjt => ht (hjt ▸ hj)
  omega
theorem lifeQuiet_of_mem (ht: t ∈ A): lifeQuiet A t = 0 :=
  ite_eq_right fun h => absurd (h t ht) (lt_irrefl t)
theorem lifeQuiet_of_lt (hA: A ⊆ range (N + 1)) (ht: N < t): lifeQuiet A t = 1 :=
  ite_eq_left fun _ hj => (mem_range.1 (hA hj)).trans_le ht
theorem sum_lifeTail_of_mem (hL: ∀ j ≤ N, L j ≤ p) (ht: t ∈ A) (htN: t ≤ N) :
    ∑ ℓ ∈ range (p + 1), lifeTail N L η' A t ℓ = lifeTail N L η' A t (L t) := by
  simp only [lifeTail_eq_mul htN, lifeStep, ht, ite_true, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq', ite_eq_left (mem_range.2 (Nat.lt_succ_of_le (hL t htN)))]
theorem lifeValue_active (ht: t ∈ A) (htN: t ≤ N) :
    lifeValue p N L η' A c t .active = postValue p N L η' A c t .active := by
  simp only [lifeValue, postValue, lifeTail_eq_mul htN, lifeStep, ht, ite_true, one_mul]
theorem lifeValue_dead (ht: t ∉ A) :
    lifeValue p N L η' A c t .dead = postValue p N L η' A c t .dead :=
  lifeQuiet_succ ht
theorem lifeValue_pending_hit (ht: t ∉ A) (htN: t ≤ N) :
    lifeValue p N L η' A c t (.pending (L t)) =
      (1 - η' t) * postValue p N L η' A c t (.pending (L t)) +
        -η' t * postValue p N L η' A c t .dead := by
  simp only [lifeValue, postValue, lifeTail_eq_mul htN, lifeStep, ht, ite_false, ite_true,
    mul_one, lifeQuiet_succ ht]
  ring
theorem lifeValue_pending_miss {ℓ: ℕ} (ht: t ∉ A) (htN: t ≤ N) (hℓ: ℓ ≠ L t) :
    lifeValue p N L η' A c t (.pending ℓ) = postValue p N L η' A c t (.pending ℓ) := by
  simp only [lifeValue, postValue, lifeTail_eq_mul htN, lifeStep, ht, hℓ, ite_false, mul_zero,
    sub_zero, one_mul, lifeQuiet_succ ht]
theorem lifeValue_unborn (hL: ∀ j ≤ N, L j ≤ p) (hA: A ⊆ range (N + 1)) (ht: t ∉ A)
    (htN : t ≤ N) :
    lifeValue p N L η' A c t .unborn =
      postValue p N L η' A c t .unborn +
        -η' t * c * postValue p N L η' A c t (.pending (L t)) := by
  have hsum : ∑ ℓ ∈ range (p + 1), lifeTail N L η' A t ℓ =
      ∑ ℓ ∈ range (p + 1), lifeTail N L η' A (t + 1) ℓ -
        η' t * lifeTail N L η' A (t + 1) (L t) := by
    simp only [lifeTail_eq_mul htN, lifeStep, ht, ite_false, sub_mul, one_mul, sum_sub_distrib]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [sum_ite_eq', ite_eq_left (mem_range.2 (Nat.lt_succ_of_le (hL t htN)))]
  simp only [lifeValue, postValue, hsum, lifeQuiet_succ ht]
  by_cases h₁ : t + 1 ∈ A
  ·
    have hN : t + 1 ≤ N := Nat.lt_succ_iff.1 (mem_range.1 (hA h₁))
    rw [ite_eq_left h₁, lifeQuiet_of_mem h₁, sum_lifeTail_of_mem hL h₁ hN]
    ring
  · rw [ite_eq_right h₁]
    simp only [sum_range_succ]
    ring
theorem postValue_leave :
    postValue p N L η' A c t .active =
      lifeValue p N L η' A c (t + 1) (.pending (L t)) + lifeValue p N L η' A c (t + 1) .dead := by
  simp only [postValue, lifeValue]
  ring
theorem postValue_stay (hline: L (t + 1) = L t) :
    postValue p N L η' A c t .active = lifeValue p N L η' A c (t + 1) .active := by
  simp only [postValue, lifeValue, hline]
theorem postValue_enter_unborn (h₁: t + 1 ∈ A) :
    postValue p N L η' A c t .unborn = c * lifeValue p N L η' A c (t + 1) .active := by
  simp only [postValue, lifeValue, h₁, ite_true]
theorem postValue_enter_pending (h₁: t + 1 ∈ A) (hN: t + 1 ≤ N) (ℓ: ℕ) :
    postValue p N L η' A c t (.pending ℓ) =
      (if ℓ = L (t + 1) then 1 else 0) * lifeValue p N L η' A c (t + 1) .active := by
  simp only [postValue, lifeValue, lifeQuiet_of_mem h₁, sub_zero]
  rw [lifeTail_eq_mul hN, lifeTail_eq_mul hN]
  simp only [lifeStep, h₁, ite_true]
  split_ifs with h <;> simp [h]
theorem postValue_enter_dead (h₁: t + 1 ∈ A): postValue p N L η' A c t .dead = 0 :=
  lifeQuiet_of_mem h₁
theorem postValue_idle (h₁: t + 1 ∉ A) (st: Status) (hst: st ≠ .active) :
    postValue p N L η' A c t st = lifeValue p N L η' A c (t + 1) st := by
  cases st with
  | active => exact absurd rfl hst
  | pending ℓ => rfl
  | dead => rfl
  | unborn => simp only [postValue, h₁, ite_false]
theorem postValue_last (hA: A ⊆ range (N + 1))
    (hc : c * ((p : ℝ) + 1 - ∑ j ∈ range (N + 1), η' j) = 1) (st : Status) :
    postValue p N L η' A c N st = match st with
      | .pending _ => 0
      | _ => 1 := by
  have hN : N + 1 ∉ A := fun h => by simpa using hA h
  have hq : lifeQuiet A (N + 1) = 1 := lifeQuiet_of_lt hA (Nat.lt_succ_self N)
  cases st with
  | active => exact lifeTail_of_lt (Nat.lt_succ_self N) _
  | pending ℓ => simp only [postValue, lifeTail_of_lt (Nat.lt_succ_self N), hq, sub_self]
  | dead => exact hq
  | unborn =>
    simp only [postValue, hN, ite_false, lifeValue, lifeTail_of_lt (Nat.lt_succ_self N), hq,
      sum_const, card_range, nsmul_eq_mul, mul_one, one_mul]
    rw [← hc]
    push_cast
    ring
theorem lifeValue_zero_unborn :
    lifeValue p N L η' A c 0 .unborn = c * ∑ ℓ ∈ range (p + 1), lifeTail N L η' A 0 ℓ := by
  simp only [lifeValue, range_zero, sum_empty, mul_zero, sub_zero]
theorem lifeValue_zero_active (hL: ∀ j ≤ N, L j ≤ p) (h₀: 0 ∈ A) :
    lifeValue p N L η' A c 0 .active = ∑ ℓ ∈ range (p + 1), lifeTail N L η' A 0 ℓ :=
  (sum_lifeTail_of_mem hL h₀ (Nat.zero_le N)).symm
end Lifespan
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
section Status
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
variable {x d}
open scoped Classical in
def statusOf {J: ℕ} (act: Lists K J) (S: Particle x d → ℕ) (Bn: Multiset ℕ) (p: ℕ) :
    Status :=
  if ∃ i h, act i h = p then .active
  else if h : ∃ xp : Particle x d, xp.1.1 = p ∧ S xp ≠ 0 then .pending (Classical.choose h).1.2
  else if p ∈ Bn then .dead else .unborn
structure Consistent {J : ℕ} (act : Lists K J) (S : Particle x d → ℕ) (Bn : Multiset ℕ) :
    Prop where
  nodup : Bn.Nodup
  act_mem : ∀ i h, act i h ∈ Bn
  le_one : ∀ xp, S xp ≤ 1
  pend_mem : ∀ xp, S xp ≠ 0 → xp.1.1 ∈ Bn
  pend_inactive : ∀ xp, S xp ≠ 0 → ¬∃ i h, act i h = xp.1.1
  pend_unique : ∀ xp xp', S xp ≠ 0 → S xp' ≠ 0 → xp.1.1 = xp'.1.1 → xp = xp'
variable {J: ℕ} {act: Lists K J} {S: Particle x d → ℕ} {Bn: Multiset ℕ}
theorem statusOf_eq_active_iff (p: ℕ) :
    statusOf act S Bn p = .active ↔ ∃ i h, act i h = p := by
  classical
  unfold statusOf
  by_cases h₁ : ∃ i h, act i h = p
  · simp [h₁]
  · simp only [h₁, ite_false]
    split_ifs <;> simp
theorem statusOf_of_pend (hS: Consistent act S Bn) {xp: Particle x d} (hxp: S xp ≠ 0) :
    statusOf act S Bn xp.1.1 = .pending xp.1.2 := by
  classical
  have h : ∃ xp' : Particle x d, xp'.1.1 = xp.1.1 ∧ S xp' ≠ 0 := ⟨xp, rfl, hxp⟩
  rw [statusOf, ite_eq_right (hS.pend_inactive xp hxp), dite_eq_left h]
  have hs := Classical.choose_spec h
  rw [hS.pend_unique _ _ hs.2 hxp hs.1]
theorem statusOf_of_none {p: ℕ} (h₁: ¬∃ i h, act i h = p)
    (h₂ : ∀ xp : Particle x d, xp.1.1 = p → S xp = 0) :
    statusOf act S Bn p = if p ∈ Bn then .dead else .unborn := by
  classical
  have h : ¬∃ xp : Particle x d, xp.1.1 = p ∧ S xp ≠ 0 := fun ⟨xp, hp, hxp⟩ => hxp (h₂ xp hp)
  rw [statusOf, ite_eq_right h₁, dite_eq_right h]
theorem mem_of_statusOf_eq_dead {p: ℕ} (h: statusOf act S Bn p = .dead): p ∈ Bn := by
  classical
  unfold statusOf at h
  split_ifs at h with h₁ h₂ h₃
  exact h₃
theorem notMem_of_statusOf_eq_unborn {p: ℕ} (h: statusOf act S Bn p = .unborn): p ∉ Bn := by
  classical
  unfold statusOf at h
  split_ifs at h with h₁ h₂ h₃
  exact h₃
theorem eq_zero_of_statusOf {p: ℕ} (hS: Consistent act S Bn)
    (h : ∀ ℓ, statusOf act S Bn p ≠ .pending ℓ)
    {xp : Particle x d} (hxp : xp.1.1 = p) : S xp = 0 := by
  by_contra h0
  exact h _ (hxp ▸ statusOf_of_pend hS h0)
theorem exists_of_statusOf_eq_pending {p ℓ: ℕ} (h: statusOf act S Bn p = .pending ℓ) :
    ∃ xp : Particle x d, xp.1 = (p, ℓ) ∧ S xp ≠ 0 := by
  classical
  unfold statusOf at h
  split_ifs at h with h₁ h₂
  · cases h
    obtain ⟨hp, hS⟩ := Classical.choose_spec h₂
    exact ⟨_, Prod.ext hp rfl, hS⟩
theorem statusOf_ne_pending_iff {p: ℕ} :
    (∀ ℓ, statusOf act S Bn p ≠ .pending ℓ) ↔ ∀ xp : Particle x d, xp.1.1 = p → S xp = 0 ∨
      ∃ i h, act i h = p := by
  classical
  constructor
  · intro h xp hp
    by_contra hc
    obtain ⟨hc₁, hc₂⟩ := not_or.1 hc
    have hs : statusOf act S Bn p = .pending (Classical.choose
        (⟨xp, hp, hc₁⟩ : ∃ xp : Particle x d, xp.1.1 = p ∧ S xp ≠ 0)).1.2 := by
      rw [statusOf, ite_eq_right hc₂, dite_eq_left]
    exact h _ hs
  · intro h ℓ hs
    obtain ⟨xp, hxp, hS⟩ := exists_of_statusOf_eq_pending hs
    have hp : xp.1.1 = p := congrArg Prod.fst hxp
    rcases h xp hp with h0 | ha
    · exact hS h0
    · unfold statusOf at hs
      rw [ite_eq_left ha] at hs
      cases hs
theorem statusOf_congr {J' : ℕ} {act' : Lists K J'} {S' : Particle x d → ℕ} {Bn' : Multiset ℕ}
    (hS : Consistent act S Bn) (hS' : Consistent act' S' Bn') {p : ℕ}
    (ha : (∃ i h, act i h = p) ↔ ∃ i h, act' i h = p)
    (hm : ∀ xp : Particle x d, xp.1.1 = p → S xp = S' xp) (hB : p ∈ Bn ↔ p ∈ Bn') :
    statusOf act S Bn p = statusOf act' S' Bn' p := by
  by_cases h₁ : ∃ i h, act i h = p
  · rw [(statusOf_eq_active_iff p).2 h₁, (statusOf_eq_active_iff p).2 (ha.1 h₁)]
  by_cases h₂ : ∃ xp : Particle x d, xp.1.1 = p ∧ S xp ≠ 0
  · obtain ⟨xp, rfl, hxp⟩ := h₂
    rw [statusOf_of_pend hS hxp, statusOf_of_pend hS' ((hm xp rfl) ▸ hxp)]
  · push Not at h₂
    rw [statusOf_of_none h₁ h₂, statusOf_of_none (fun h => h₁ (ha.2 h))
      fun xp hxp => (hm xp hxp) ▸ h₂ xp hxp]
    simp only [hB]
theorem mem_particles {p ℓ: ℕ}: (p, ℓ) ∈ particles x d ↔ p ∈ bandPrimes x d ∧ ℓ ≤ p := by
  simp only [particles, mem_biUnion, mem_image, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨p', hp', ℓ', hℓ', rfl, rfl⟩
    exact ⟨hp', Nat.lt_succ_iff.1 hℓ'⟩
  · rintro ⟨hp, hℓ⟩
    exact ⟨p, hp, ℓ, Nat.lt_succ_iff.2 hℓ, rfl, rfl⟩
theorem lineOf_le {p: ℕ} (hp: 0 < p) (z: ℤ × ℤ): lineOf p z ≤ p := by
  have : NeZero p := ⟨hp.ne'⟩
  unfold lineOf
  split_ifs
  · exact le_rfl
  · exact (ZMod.val_lt _).le
theorem prime_of_mem_bandPrimes {p: ℕ} (hp: p ∈ bandPrimes x d): p.Prime := by
  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
  exact (mem_filter.1 hpi).2
theorem memSize_le_card (hS: Consistent act S Bn): memSize S ≤ (bandPrimes x d).card := by
  classical
  have h₁ : memSize S = (univ.filter fun xp : Particle x d => S xp ≠ 0).card := by
    rw [memSize, card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun xp _ => ?_
    have := hS.le_one xp
    split_ifs with h <;> omega
  rw [h₁]
  refine card_le_card_of_injOn (fun xp => xp.1.1) (fun xp _ => ?_) fun xp hxp xp' hxp' h =>
    hS.pend_unique xp xp' (mem_filter.1 hxp).2 (mem_filter.1 hxp').2 h
  exact (mem_particles.1 (show (xp.1.1, xp.1.2) ∈ particles x d from xp.2)).1
theorem prod_particles_ite (g: ℕ → ℕ) (hg: ∀ p ∈ bandPrimes x d, g p ≤ p) (F: ℕ → ℝ) :
    ∏ xp : Particle x d, (if xp.1.2 = g xp.1.1 then F xp.1.1 else 1) =
      ∏ p ∈ bandPrimes x d, F p := by
  classical
  rw [prod_coe_sort (particles x d) (fun y : ℕ × ℕ => if y.2 = g y.1 then F y.1 else 1),
    particles, prod_biUnion]
  · refine prod_congr rfl fun p hp => ?_
    rw [prod_image fun a _ b _ h => (Prod.mk.inj h).2]
    simp only
    rw [prod_ite_eq', ite_eq_left (mem_range.2 (Nat.lt_succ_of_le (hg p hp)))]
  · intro p _ p' _ hpp'
    simp only [Function.onFun]
    refine disjoint_left.2 fun y hy hy' => hpp' ?_
    obtain ⟨_, _, rfl⟩ := mem_image.1 hy
    obtain ⟨_, _, h⟩ := mem_image.1 hy'
    exact (congrArg Prod.fst h).symm
def birthConst (N p: ℕ): ℝ := (((p: ℝ) + 1) * baseline q N p)⁻¹
variable {Y d₀ u v r}
def primeLife (N: ℕ) (π: Fin (N + 1) → FreeState x d Y d₀ u v r) (p t: ℕ) (st: Status): ℝ :=
  lifeValue p N (pathLines p π) (dampDefect q N) (activeSet p π) (birthConst q N p) t st
def primePost (N: ℕ) (π: Fin (N + 1) → FreeState x d Y d₀ u v r) (p t: ℕ) (st: Status): ℝ :=
  postValue p N (pathLines p π) (dampDefect q N) (activeSet p π) (birthConst q N p) t st
def lifeProd (N: ℕ) (π: Fin (N + 1) → FreeState x d Y d₀ u v r) (t: ℕ) {J: ℕ}
    (act : Lists K J) (S : Particle x d → ℕ) (Bn : Multiset ℕ) : ℝ :=
  ∏ p ∈ bandPrimes x d, primeLife q N π p t (statusOf act S Bn p)
def postProd (N: ℕ) (π: Fin (N + 1) → FreeState x d Y d₀ u v r) (t: ℕ) {J: ℕ}
    (act : Lists K J) (S : Particle x d → ℕ) (Bn : Multiset ℕ) : ℝ :=
  ∏ p ∈ bandPrimes x d, primePost q N π p t (statusOf act S Bn p)
theorem pathLines_le {N: ℕ} (π: Fin (N + 1) → FreeState x d Y d₀ u v r) {p: ℕ} (hp: 0 < p)
    (j : ℕ) : pathLines p π j ≤ p := by
  unfold pathLines
  split_ifs
  · exact lineOf_le hp _
  · exact Nat.zero_le _
end Status
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
def rootLines (P₀: ℕ × ℕ) (p: ℕ): ℕ :=
  lineOf p ((rootC P₀.1 P₀.2 : ℤ), -(P₀.1 : ℤ))
namespace Reindex
open RootResidue
def rootMap (P₀: ℕ × ℕ) (z: ℤ × ℤ): ℤ × ℤ :=
  (P₀.1 * z.1 + rootC P₀.1 P₀.2 * z.2, P₀.2 * z.1 + rootD P₀.1 P₀.2 * z.2)
def rootMapInv (P₀: ℕ × ℕ) (w: ℤ × ℤ): ℤ × ℤ :=
  (rootD P₀.1 P₀.2 * w.1 - rootC P₀.1 P₀.2 * w.2, -(P₀.2 : ℤ) * w.1 + P₀.1 * w.2)
variable {P₀: ℕ × ℕ}
theorem root_det (hu: 0 < P₀.1) (hco: P₀.1.Coprime P₀.2) :
    (P₀.1 : ℤ) * rootD P₀.1 P₀.2 - P₀.2 * rootC P₀.1 P₀.2 = 1 := by
  have h : ((P₀.1 * rootD P₀.1 P₀.2 : ℕ) : ℤ) = (1 + P₀.2 * rootC P₀.1 P₀.2 : ℕ) := by
    rw [mul_rootD hu hco]
  push_cast at h
  linarith
theorem rootMapInv_rootMap (hu: 0 < P₀.1) (hco: P₀.1.Coprime P₀.2) (z: ℤ × ℤ) :
    rootMapInv P₀ (rootMap P₀ z) = z := by
  have h := root_det hu hco
  refine Prod.ext ?_ ?_ <;> simp only [rootMapInv, rootMap]
  · linear_combination z.1 * h
  · linear_combination z.2 * h
theorem rootMap_rootMapInv (hu: 0 < P₀.1) (hco: P₀.1.Coprime P₀.2) (w: ℤ × ℤ) :
    rootMap P₀ (rootMapInv P₀ w) = w := by
  have h := root_det hu hco
  refine Prod.ext ?_ ?_ <;> simp only [rootMapInv, rootMap]
  · linear_combination w.1 * h
  · linear_combination w.2 * h
theorem isCoprime_rootMap (hu: 0 < P₀.1) (hco: P₀.1.Coprime P₀.2) {z: ℤ × ℤ}
    (hz : IsCoprime z.1 z.2) : IsCoprime (rootMap P₀ z).1 (rootMap P₀ z).2 := by
  obtain ⟨x, y, h⟩ := hz
  refine ⟨x * rootD P₀.1 P₀.2 - y * P₀.2, -x * rootC P₀.1 P₀.2 + y * P₀.1, ?_⟩
  simp only [rootMap]
  linear_combination h + (x * z.1 + y * z.2) * root_det hu hco
theorem isCoprime_rootMapInv (hu: 0 < P₀.1) (hco: P₀.1.Coprime P₀.2) {w: ℤ × ℤ}
    (hw : IsCoprime w.1 w.2) : IsCoprime (rootMapInv P₀ w).1 (rootMapInv P₀ w).2 := by
  obtain ⟨x, y, h⟩ := hw
  refine ⟨x * P₀.1 + y * P₀.2, x * rootC P₀.1 P₀.2 + y * rootD P₀.1 P₀.2, ?_⟩
  simp only [rootMapInv]
  linear_combination h + (x * w.1 + y * w.2) * root_det hu hco
end Reindex
end Erdos408.OneSided
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
