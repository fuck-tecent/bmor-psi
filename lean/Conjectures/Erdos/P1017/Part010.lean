import Conjectures.Erdos.P1017.Part009
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CountableClassEdits
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def truncatedClassLabels (t : Ω → ℕ × ℕ) (N : ℕ) (x : Ω) : ℕ × ℕ :=
  if (t x).1 ≤ N then t x else (0, 0)
theorem measurable_truncatedClassLabels (t : Ω → ℕ × ℕ) (ht : Measurable t) (N : ℕ) :
    Measurable (truncatedClassLabels t N) :=
  ht.ite (measurableSet_le ht.fst measurable_const) measurable_const
open scoped Classical in
def classReplacementColor (t : Ω → ℕ × ℕ) (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1)
    (z : ((Ω × Ω) × CappedColor)) : CappedColor :=
  if 0 < (t z.1.1).1 ∧ (t z.1.1).1 = (t z.1.2).1 then
    if (t z.1.1).2 = (t z.1.2).2 then CappedColor.absent else CappedColor.present m hm
  else z.2
theorem measurable_classReplacementColor (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1) : Measurable (classReplacementColor t m hm) := by
  classical
  have hfirst : Measurable (fun z : ((Ω × Ω) × CappedColor) => t z.1.1) :=
    ht.comp (measurable_fst.comp measurable_fst)
  have hsecond : Measurable (fun z : ((Ω × Ω) × CappedColor) => t z.1.2) :=
    ht.comp (measurable_snd.comp measurable_fst)
  exact (measurable_const.ite (measurableSet_eq_fun hfirst.snd hsecond.snd)
    measurable_const).ite
      ((measurableSet_lt measurable_const hfirst.fst).inter
        (measurableSet_eq_fun hfirst.fst hsecond.fst)) measurable_snd
omit [MeasurableSpace Ω] in
theorem classReplacementColor_symm (t : Ω → ℕ × ℕ) (m : ℝ)
    (hm : m ∈ Set.Icc (-3 : ℝ) 1) (p : Ω × Ω) (c : CappedColor) :
    classReplacementColor t m hm (p.swap, c) = classReplacementColor t m hm (p, c) := by
  classical
  by_cases h : 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1
  · have hswap : 0 < (t p.2).1 ∧ (t p.2).1 = (t p.1).1 :=
      ⟨h.2 ▸ h.1, h.2.symm⟩
    simp only [classReplacementColor, Prod.fst_swap, Prod.snd_swap,
      ite_eq_left h, ite_eq_left hswap]
    exact if_congr eq_comm rfl rfl
  · have hswap : ¬(0 < (t p.2).1 ∧ (t p.2).1 = (t p.1).1) := by
      rintro ⟨ha, heq⟩
      exact h ⟨heq ▸ ha, heq.symm⟩
    simp only [classReplacementColor, Prod.fst_swap, Prod.snd_swap,
      ite_eq_right h, ite_eq_right hswap]
def countableClassEdit (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1) : Model Ω μ :=
  W.edit (classReplacementColor t m hm) (measurable_classReplacementColor t ht m hm)
    (Filter.Eventually.of_forall fun p c => classReplacementColor_symm t m hm p c)
def prefixClassEdit (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1) (N : ℕ) : Model Ω μ :=
  countableClassEdit W (truncatedClassLabels t N) (measurable_truncatedClassLabels t ht N) m hm
theorem prefixClassEdit_kernel_eq (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1) (N : ℕ) (p : Ω × Ω)
    (hfirst : (t p.1).1 ≤ N) (hsecond : (t p.2).1 ≤ N) :
    (prefixClassEdit W t ht m hm N).kernel p = (countableClassEdit W t ht m hm).kernel p := by
  change W.editKernel (classReplacementColor (truncatedClassLabels t N) m hm) p =
    W.editKernel (classReplacementColor t m hm) p
  rw [DecoratedKernel.editKernel_apply _ _ (measurable_classReplacementColor
      (truncatedClassLabels t N) (measurable_truncatedClassLabels t ht N) m hm),
    DecoratedKernel.editKernel_apply _ _ (measurable_classReplacementColor t ht m hm)]
  apply congrArg (Measure.map · (W.kernel p))
  funext c
  simp only [classReplacementColor, truncatedClassLabels,
    ite_eq_left hfirst, ite_eq_left hsecond]
theorem cliqueLaw_prefixClassEdit_eq (W : Model Ω μ) (t : Ω → ℕ × ℕ)
    (ht : Measurable t) (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1)
    {n : ℕ} (x : Fin n → Ω) (N : ℕ) (hN : ∀ i, (t (x i)).1 ≤ N) :
    cliqueLaw (prefixClassEdit W t ht m hm N) x =
      cliqueLaw (countableClassEdit W t ht m hm) x := by
  unfold cliqueLaw DecoratedKernel.sampleLaw
  congr 1
  funext e
  exact prefixClassEdit_kernel_eq W t ht m hm N _ (hN e.val.1) (hN e.val.2)
theorem fullFeasible_countableClassEdit (W : Model Ω μ) (t : Ω → ℕ × ℕ)
    (ht : Measurable t) (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1)
    (hprefix : ∀ N, FullFeasible (prefixClassEdit W t ht m hm N)) :
    FullFeasible (countableClassEdit W t ht m hm) := by
  intro r n hn hnr
  have htests : ∀ N, ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ᵐ c ∂cliqueLaw (prefixClassEdit W t ht m hm N) x, violation c = 0 :=
    fun N => hprefix N r n hn hnr
  filter_upwards [ae_all_iff.mpr htests] with x hx
  let N := Finset.univ.sup (fun i : Fin n => (t (x i)).1)
  have hN (i : Fin n) : (t (x i)).1 ≤ N := by
    exact Finset.le_sup (f := fun j : Fin n => (t (x j)).1) (Finset.mem_univ i)
  rw [← cliqueLaw_prefixClassEdit_eq W t ht m hm x N hN]
  exact hx N
end Erdos1017.CappedModel
end
end
-- CountableZeroClassEncoding
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
theorem exists_measurable_countableClassLabels_encoding
    {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i))
    (hdisj : Pairwise (fun i j => Disjoint (s i) (s j)))
    (k : ι → ℕ) (L : ∀ i, Ω → Fin (k i))
    (hL : ∀ i, Measurable (L i)) :
    ∃ e : ι ↪ ℕ, ∃ t : Ω → ℕ × ℕ, Measurable t ∧
      (∀ i x, x ∈ s i → t x = (e i + 1, (L i x).val)) ∧
      (∀ x, (∀ i, x ∉ s i) → t x = (0, 0)) := by
  classical
  let e : ι ↪ ℕ := (nonempty_embedding_nat ι).some
  let U : Set Ω := ⋃ i, s i
  have hU : MeasurableSet U := MeasurableSet.iUnion hs
  let T : Option ι → Set Ω
    | none => Uᶜ
    | some i => s i
  let g : Option ι → Ω → ℕ × ℕ
    | none => fun _ => (0, 0)
    | some i => fun x => (e i + 1, (L i x).val)
  have hT (i : Option ι) : MeasurableSet (T i) := by
    cases i with
    | none => exact hU.compl
    | some i => exact hs i
  have hg (i : Option ι) : Measurable (g i) := by
    cases i with
    | none => exact measurable_const
    | some i =>
        change Measurable (fun x : Ω => (e i + 1, (L i x).val))
        fun_prop
  have hTd : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    cases i with
    | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some j =>
            apply disjoint_left.mpr
            intro x hx hj
            exact hx (mem_iUnion.mpr ⟨j, hj⟩)
    | some i =>
        cases j with
        | none =>
            apply disjoint_left.mpr
            intro x hi hx
            exact hx (mem_iUnion.mpr ⟨i, hi⟩)
        | some j =>
            have hij' : i ≠ j := by simpa using hij
            exact hdisj hij'
  have hagree : Pairwise (fun i j => EqOn (g i) (g j) (T i ∩ T j)) := by
    intro i j hij x hx
    exact ((disjoint_left.mp (hTd hij)) hx.1 hx.2).elim
  obtain ⟨t, ht, htag⟩ := exists_measurable_piecewise T hT g hg hagree
  refine ⟨e, t, ht, ?_, ?_⟩
  · intro i x hx
    exact htag (some i) hx
  · intro x hx
    have hnot : x ∈ T none := by
      intro hUmem
      obtain ⟨i, hi⟩ := mem_iUnion.mp hUmem
      exact hx i hi
    exact htag none hnot
theorem countableClassLabels_encoding_index_eq_iff
    {ι Ω : Type*} [MeasurableSpace Ω]
    (s : ι → Set Ω) {k : ι → ℕ}
    (L : ∀ i, Ω → Fin (k i)) (e : ι ↪ ℕ) (t : Ω → ℕ × ℕ)
    (htag : ∀ i x, x ∈ s i → t x = (e i + 1, (L i x).val))
    (houtside : ∀ x, (∀ i, x ∉ s i) → t x = (0, 0))
    (i : ι) (x : Ω) :
    (t x).1 = e i + 1 ↔ x ∈ s i := by
  constructor
  · intro heq
    by_contra hni
    by_cases hex : ∃ j, x ∈ s j
    · obtain ⟨j, hj⟩ := hex
      have hjtag := htag j x hj
      rw [hjtag] at heq
      have hji : j = i := e.injective (by omega)
      exact hni (hji ▸ hj)
    · have hnot : ∀ j, x ∉ s j := by
        intro j hj
        exact hex ⟨j, hj⟩
      rw [houtside x hnot] at heq
      omega
  · intro hi
    rw [htag i x hi]
theorem countableClassLabels_encoding_cell_eq
    {ι Ω : Type*} [MeasurableSpace Ω]
    {s : ι → Set Ω} {k : ι → ℕ}
    (L : ∀ i, Ω → Fin (k i)) (e : ι ↪ ℕ) (t : Ω → ℕ × ℕ)
    (htag : ∀ i x, x ∈ s i → t x = (e i + 1, (L i x).val))
    (i : ι) (j : Fin (k i)) :
    {x : Ω | x ∈ s i ∧ t x = (e i + 1, j.val)} =
      s i ∩ (L i) ⁻¹' {j} := by
  ext x
  constructor
  · rintro ⟨hx, htx⟩
    have hval : (L i x).val = j.val := by
      rw [htag i x hx] at htx
      exact congrArg Prod.snd htx
    exact ⟨hx, Fin.ext hval⟩
  · rintro ⟨hx, hj⟩
    exact ⟨hx, by rw [htag i x hx, hj]⟩
theorem countableClassLabels_encoding_cell_mass
    {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : ι → Set Ω} {k : ι → ℕ}
    (L : ∀ i, Ω → Fin (k i)) (e : ι ↪ ℕ) (t : Ω → ℕ × ℕ)
    (htag : ∀ i x, x ∈ s i → t x = (e i + 1, (L i x).val))
    (i : ι) (j : Fin (k i)) :
    μ.real {x : Ω | x ∈ s i ∧ t x = (e i + 1, j.val)} =
      μ.real (s i ∩ (L i) ⁻¹' {j}) := by
  rw [countableClassLabels_encoding_cell_eq L e t htag i j]
end Erdos1017.CappedModel
end
end
-- Multipartite
section
noncomputable section
namespace Erdos1017.Multipartite
open scoped BigOperators
open Selector (bit)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Selection (ι : Type*) := ι → Bool
def Nontrivial (X : Selection ι) : Prop := ∃ i j, i ≠ j ∧ X i = true ∧ X j = true
def PrimalFeasible (a : ι → ℝ) (w : Selection ι → ℝ) : Prop :=
  (∀ X, 0 ≤ w X) ∧ (∀ X, ¬Nontrivial X → w X = 0) ∧
    ∀ i j, i ≠ j → ∑ X, w X * (bit (X i) * bit (X j)) = a i * a j
def cost (w : Selection ι → ℝ) : ℝ := ∑ X, w X
def value (a : ι → ℝ) : ℝ := sInf {c | ∃ w, PrimalFeasible a w ∧ cost w = c}
theorem cost_nonneg (a : ι → ℝ) (w : Selection ι → ℝ) (hw : PrimalFeasible a w) :
    0 ≤ cost w := Finset.sum_nonneg (fun X _ => hw.1 X)
theorem value_le_cost (a : ι → ℝ) (w : Selection ι → ℝ) (hw : PrimalFeasible a w) :
    value a ≤ cost w := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨v, hv, rfl⟩
    exact cost_nonneg a v hv
  · exact ⟨w, hw, rfl⟩
theorem value_eq_of_optimal (a : ι → ℝ) (w : Selection ι → ℝ)
    (hw : PrimalFeasible a w) (hmin : ∀ v, PrimalFeasible a v → cost w ≤ cost v) :
    value a = cost w := by
  apply le_antisymm (value_le_cost a w hw)
  refine le_csInf (s := {c | ∃ v, PrimalFeasible a v ∧ cost v = c}) ⟨cost w, w, hw, rfl⟩ ?_
  rintro c ⟨v, hv, rfl⟩
  exact hmin v hv
theorem scale_feasible (a : ι → ℝ) (w : Selection ι → ℝ)
    (hw : PrimalFeasible a w) (t : ℝ) :
    PrimalFeasible (fun i => t * a i) (fun X => t ^ 2 * w X) := by
  refine ⟨fun X => mul_nonneg (sq_nonneg t) (hw.1 X), ?_, ?_⟩
  · intro X hX
    simp only [hw.2.1 X hX, mul_zero]
  · intro i j hij
    simp_rw [mul_assoc, ← Finset.mul_sum, hw.2.2 i j hij]
    ring
theorem scale_cost (w : Selection ι → ℝ) (t : ℝ) :
    cost (fun X => t ^ 2 * w X) = t ^ 2 * cost w := by
  simp [cost, Finset.mul_sum]
structure Dual (ι : Type*) where
  beta : ι → ι → ℝ
  beta_symm : ∀ i j, beta i j = beta j i
  beta_diag : ∀ i, beta i i = 0
def objective (a : ι → ℝ) (D : Dual ι) : ℝ :=
  (∑ i, ∑ j, D.beta i j * (a i * a j)) / 2
def charge (D : Dual ι) (X : Selection ι) : ℝ := objective (fun i => bit (X i)) D
def DualFeasible (D : Dual ι) : Prop := ∀ X, charge D X ≤ 1
theorem primal_dual_identity (a : ι → ℝ) (w : Selection ι → ℝ)
    (hw : PrimalFeasible a w) (D : Dual ι) :
    (∑ X, w X * charge D X) = objective a D := by
  have hpair (i j : ι) :
      (∑ X, w X * (D.beta i j * (bit (X i) * bit (X j)))) = D.beta i j * (a i * a j) := by
    by_cases hij : i = j
    · subst j
      simp [D.beta_diag]
    · simp_rw [mul_left_comm (w _) (D.beta i j), ← Finset.mul_sum]
      rw [hw.2.2 i j hij]
  unfold charge objective
  simp only [mul_div, Finset.mul_sum, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => hpair i j)
theorem weak_duality (a : ι → ℝ) (w : Selection ι → ℝ) (D : Dual ι)
    (hw : PrimalFeasible a w) (hD : DualFeasible D) : objective a D ≤ cost w := by
  rw [← primal_dual_identity a w hw D]
  apply Finset.sum_le_sum
  intro X _
  simpa using mul_le_mul_of_nonneg_left (hD X) (hw.1 X)
theorem objective_le_value (a : ι → ℝ) (D : Dual ι) (hD : DualFeasible D)
    (hfeasible : ∃ w, PrimalFeasible a w) : objective a D ≤ value a := by
  obtain ⟨w, hw⟩ := hfeasible
  refine le_csInf (s := {c | ∃ v, PrimalFeasible a v ∧ cost v = c}) ⟨cost w, w, hw, rfl⟩ ?_
  rintro c ⟨v, hv, rfl⟩
  exact weak_duality a v D hv hD
omit [DecidableEq ι] in
theorem scale_objective (a : ι → ℝ) (D : Dual ι) (t : ℝ) :
    objective (fun i => t * a i) D = t ^ 2 * objective a D := by
  unfold objective
  have hterm (i j : ι) : D.beta i j * (t * a i * (t * a j)) =
      t ^ 2 * (D.beta i j * (a i * a j)) := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring
def anchorMasses {m : ℕ} (p : Fin m → ℝ) : Option (Fin m) → ℝ := Option.elim' 1 p
def anchorWeight {m : ℕ} (w : Selector.Selection m → ℝ)
    (X : Selection (Option (Fin m))) : ℝ :=
  if X none then w (fun i => X (some i)) else 0
theorem anchor_sum {m : ℕ} (w : Selector.Selection m → ℝ)
    (h : Selection (Option (Fin m)) → ℝ) :
    (∑ X, anchorWeight w X * h X) =
      ∑ X, w X * h (Option.elim' true X) := by
  rw [← (Equiv.piOptionEquivProd (β := fun _ : Option (Fin m) => Bool)).symm.sum_comp]
  simp [Fintype.sum_prod_type, anchorWeight, Equiv.piOptionEquivProd_symm_apply]
  apply Finset.sum_congr rfl
  intro X _
  have heq : Equiv.piOptionEquivProd.symm (true, X) = Option.elim' true X := by
    funext i
    cases i <;> rfl
  rw [heq]
theorem anchor_cost {m : ℕ} (w : Selector.Selection m → ℝ) :
    cost (anchorWeight w) = Selector.cost w := by
  simpa [cost, Selector.cost] using anchor_sum w (fun _ => 1)
theorem anchor_feasible {m : ℕ} (p : Fin m → ℝ) (w : Selector.Selection m → ℝ)
    (hw : Selector.PrimalFeasible p w) : PrimalFeasible (anchorMasses p) (anchorWeight w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    unfold anchorWeight
    split_ifs
    · exact hw.1 _
    · exact le_rfl
  · intro X hX
    unfold anchorWeight
    split_ifs with h
    · have hempty : (fun i => X (some i)) = (fun _ => false) := by
        funext i
        cases hi : X (some i)
        · rfl
        · exact False.elim (hX ⟨none, some i, by simp, h, hi⟩)
      rw [hempty]
      exact hw.2.1
    · rfl
  · intro i j hij
    rw [anchor_sum]
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j =>
        change (∑ X, w X * (1 * bit (X j))) = 1 * p j
        simpa only [one_mul] using hw.2.2.1 j
    | some i =>
      cases j with
      | none =>
        change (∑ X, w X * (bit (X i) * 1)) = p i * 1
        simpa only [mul_one] using hw.2.2.1 i
      | some j =>
        simpa [anchorMasses, Option.elim'] using hw.2.2.2 i j (fun h => hij (congrArg some h))
def anchorDual {m : ℕ} (D : Selector.Dual m) : Dual (Option (Fin m)) where
  beta i j := match i, j with
    | none, none => 0
    | none, some j => D.alpha j
    | some i, none => D.alpha i
    | some i, some j => D.beta i j
  beta_symm i j := by cases i <;> cases j <;> simp [D.beta_symm]
  beta_diag i := by cases i <;> simp [D.beta_diag]
theorem anchor_objective {m : ℕ} (p : Fin m → ℝ) (D : Selector.Dual m) :
    objective (anchorMasses p) (anchorDual D) = Selector.objective p D := by
  simp [objective, anchorMasses, anchorDual, Selector.objective, Option.elim',
    Fintype.sum_option, Finset.sum_add_distrib]
  ring
theorem anchor_charge {m : ℕ} (D : Selector.Dual m)
    (X : Selection (Option (Fin m))) :
    charge (anchorDual D) X =
      bit (X none) * (∑ i, D.alpha i * bit (X (some i))) +
        (∑ i, ∑ j, D.beta i j * (bit (X (some i)) * bit (X (some j)))) / 2 := by
  simp only [charge, objective, anchorDual, Fintype.sum_option, zero_mul, zero_add,
    Finset.sum_add_distrib]
  have hleft : (∑ i, D.alpha i * (bit (X none) * bit (X (some i)))) =
      bit (X none) * ∑ i, D.alpha i * bit (X (some i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright : (∑ i, D.alpha i * (bit (X (some i)) * bit (X none))) =
      bit (X none) * ∑ i, D.alpha i * bit (X (some i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hleft, hright]
  ring
theorem anchor_dual_feasible {m : ℕ} (D : Selector.Dual m)
    (hD : Selector.DualFeasible D) (hbeta : ∀ i j, D.beta i j ≤ 0) :
    DualFeasible (anchorDual D) := by
  intro X
  rw [anchor_charge]
  cases h : X none
  · simp only [show bit false = 0 from rfl, zero_mul, zero_add]
    have hpair : (∑ i, ∑ j, D.beta i j * (bit (X (some i)) * bit (X (some j)))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      apply Finset.sum_nonpos
      intro j _
      apply mul_nonpos_of_nonpos_of_nonneg (hbeta i j)
      exact mul_nonneg (by cases X (some i) <;> norm_num [bit])
        (by cases X (some j) <;> norm_num [bit])
    linarith
  · simpa [bit, h, Selector.quadratic, Selector.objective] using hD (fun i => X (some i))
end Erdos1017.Multipartite
end
end
-- PhysicalPrimalDuality
section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
abbrev PairIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≠ ij.2}
def orderOccupation (n : ℕ) (μ : Measure (Fin n → V)) : Measure (V × V) :=
  ∑ ij : PairIndex n, μ.map (fun v => (v ij.val.1, v ij.val.2))
abbrev Laws (V : Type*) [MeasurableSpace V] := ∀ n : ℕ, Measure (Fin n → V)
def occupation (μ : Laws V) : Measure (V × V) :=
  Measure.sum (fun n => orderOccupation n (μ n))
def cost (μ : Laws V) : ℝ := ∑' n, (μ n).real Set.univ
def charge (Y : V × V → ℝ) {n : ℕ} (v : Fin n → V) : ℝ :=
  (∑ ij : PairIndex n, Y (v ij.val.1, v ij.val.2)) / 2
def Feasible (A : V → V → Prop) (demand : Measure (V × V)) (μ : Laws V) : Prop :=
  μ 0 = 0 ∧ μ 1 = 0 ∧
    (∀ n, ∀ᵐ v ∂μ n, ∀ i j, i ≠ j → A (v i) (v j)) ∧
    occupation μ = demand
private theorem pair_measurable {n : ℕ} (ij : PairIndex n) :
    Measurable (fun v : Fin n → V => (v ij.val.1, v ij.val.2)) :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)
theorem pair_le_orderOccupation (n : ℕ) (μ : Measure (Fin n → V)) (ij : PairIndex n) :
    μ.map (fun v => (v ij.val.1, v ij.val.2)) ≤ orderOccupation n μ := by
  classical
  unfold orderOccupation
  exact Finset.single_le_sum
    (f := fun kl : PairIndex n => μ.map (fun v : Fin n → V => (v kl.val.1, v kl.val.2)))
    (fun _ _ => by intro s; exact bot_le) (Finset.mem_univ ij)
theorem ae_all_pairs_of_balance (μ : Laws V) (demand : Measure (V × V))
    (hbalance : occupation μ = demand) (P : V × V → Prop)
    (hP : ∀ᵐ z ∂demand, P z) (n : ℕ) :
    ∀ᵐ v ∂μ n, ∀ i j, i ≠ j → P (v i, v j) := by
  have htotal : ∀ᵐ z ∂occupation μ, P z := hbalance.symm ▸ hP
  have horder : orderOccupation n (μ n) ≤ occupation μ :=
    Measure.le_sum (fun n => orderOccupation n (μ n)) n
  have hpair (ij : PairIndex n) : ∀ᵐ v ∂μ n, P (v ij.val.1, v ij.val.2) := by
    apply ae_of_ae_map (pair_measurable ij).aemeasurable
    exact (ae_mono ((pair_le_orderOccupation n (μ n) ij).trans horder)) htotal
  simp only [ae_all_iff]
  intro i j hij
  exact hpair ⟨(i, j), hij⟩
theorem integral_charge (n : ℕ) (μ : Measure (Fin n → V)) (Y : V × V → ℝ)
    (hY : Integrable Y (orderOccupation n μ)) :
    Integrable (charge Y) μ ∧
      (∫ v, charge Y v ∂μ) = (∫ z, Y z ∂orderOccupation n μ) / 2 := by
  classical
  have hi (ij : PairIndex n) :
      Integrable Y (μ.map (fun v => (v ij.val.1, v ij.val.2))) := by
    exact hY.mono_measure (pair_le_orderOccupation n μ ij)
  have hc (ij : PairIndex n) :
      Integrable (fun v => Y (v ij.val.1, v ij.val.2)) μ :=
    (integrable_map_measure (hi ij).aestronglyMeasurable
      (pair_measurable ij).aemeasurable).mp (hi ij)
  refine ⟨(integrable_finsetSum _ (fun ij _ => hc ij)).div_const 2, ?_⟩
  simp only [charge, integral_div]
  rw [integral_finsetSum _ (fun ij _ => hc ij)]
  congr 1
  rw [orderOccupation, integral_finsetSum_measure (fun ij _ => hi ij)]
  apply Finset.sum_congr rfl
  intro ij _
  exact (integral_map (pair_measurable ij).aemeasurable (hi ij).aestronglyMeasurable).symm
theorem summable_mass_of_balance (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (demand : Measure (V × V)) [IsFiniteMeasure demand]
    (hzero : μ 0 = 0) (hone : μ 1 = 0) (hbalance : occupation μ = demand) :
    Summable (fun n => (μ n).real Set.univ) := by
  have htotal : Integrable (fun _ : V × V => (1 : ℝ))
      (Measure.sum (fun n => orderOccupation n (μ n))) := by
    change Integrable _ (occupation μ)
    rw [hbalance]
    exact integrable_const 1
  have hs : Summable (fun n => (orderOccupation n (μ n)).real Set.univ) := by
    simpa using htotal.summable_integral
  apply Summable.of_nonneg_of_le (fun n => ENNReal.toReal_nonneg) _ hs
  intro n
  cases n with
  | zero => simp [hzero]
  | succ n =>
    cases n with
    | zero => simp [hone]
    | succ n =>
      let ij : PairIndex (n + 1 + 1) := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by
        intro h
        have := congrArg Fin.val h
        simp at this⟩
      have hle := pair_le_orderOccupation (n + 1 + 1) (μ (n + 1 + 1)) ij Set.univ
      have hmass : μ (n + 1 + 1) Set.univ ≤
          orderOccupation (n + 1 + 1) (μ (n + 1 + 1)) Set.univ := by
        simpa [Measure.map_apply (pair_measurable ij) MeasurableSet.univ] using hle
      have hfinite : orderOccupation (n + 1 + 1) (μ (n + 1 + 1)) Set.univ ≠ ∞ := by
        apply ne_of_lt
        apply lt_of_le_of_lt (Measure.le_sum (fun n => orderOccupation n (μ n)) _ Set.univ)
        change occupation μ Set.univ < ∞
        rw [hbalance]
        exact measure_lt_top _ _
      exact ENNReal.toReal_mono hfinite hmass
theorem weak_duality (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (Y : V × V → ℝ) (demand : Measure (V × V))
    (hbalance : occupation μ = demand) (hY : Integrable Y demand)
    (hcost : Summable (fun n => (μ n).real Set.univ))
    (hfeasible : ∀ n, ∀ᵐ v ∂μ n, charge Y v ≤ 1) :
    (∫ z, Y z ∂demand) / 2 ≤ cost μ := by
  have htotal : Integrable Y (Measure.sum (fun n => orderOccupation n (μ n))) := by
    change Integrable Y (occupation μ)
    rw [hbalance]
    exact hY
  have hi (n : ℕ) : Integrable Y (orderOccupation n (μ n)) :=
    htotal.mono_measure (Measure.le_sum (fun n => orderOccupation n (μ n)) n)
  have heq (n : ℕ) := integral_charge n (μ n) Y (hi n)
  have hs : Summable (fun n => (∫ z, Y z ∂orderOccupation n (μ n)) / 2) :=
    (hasSum_integral_measure htotal).summable.div_const 2
  have hle (n : ℕ) : (∫ z, Y z ∂orderOccupation n (μ n)) / 2 ≤
      (μ n).real Set.univ := by
    rw [← (heq n).2]
    simpa using integral_mono_ae (heq n).1 (integrable_const (1 : ℝ)) (hfeasible n)
  calc
    (∫ z, Y z ∂demand) / 2 =
        ∑' n, (∫ z, Y z ∂orderOccupation n (μ n)) / 2 := by
      rw [← hbalance, occupation, integral_sum_measure htotal, tsum_div_const]
    _ ≤ cost μ := hs.tsum_le_tsum hle hcost
theorem weak_duality_of_pairwise_tests (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (A : V → V → Prop) (Y : V × V → ℝ) (demand : Measure (V × V))
    [IsFiniteMeasure demand] (hμ : Feasible A demand μ) (hY : Integrable Y demand)
    (P : V × V → Prop) (hP : ∀ᵐ z ∂demand, P z)
    (htest : ∀ n (v : Fin n → V),
      (∀ i j, i ≠ j → A (v i) (v j)) →
      (∀ i j, i ≠ j → P (v i, v j)) → charge Y v ≤ 1) :
    (∫ z, Y z ∂demand) / 2 ≤ cost μ := by
  apply weak_duality μ Y demand hμ.2.2.2 hY
    (summable_mass_of_balance μ demand hμ.1 hμ.2.1 hμ.2.2.2)
  intro n
  filter_upwards [hμ.2.2.1 n, ae_all_pairs_of_balance μ demand hμ.2.2.2 P hP n] with v hv hPv
  exact htest n v hv hPv
theorem weak_duality_of_clique_tests (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (A : V → V → Prop) (Y : V × V → ℝ) (demand : Measure (V × V))
    [IsFiniteMeasure demand] (hμ : Feasible A demand μ) (hY : Integrable Y demand)
    (htest : ∀ n (v : Fin n → V),
      (∀ i j, i ≠ j → A (v i) (v j)) → charge Y v ≤ 1) :
    (∫ z, Y z ∂demand) / 2 ≤ cost μ := by
  exact weak_duality_of_pairwise_tests μ A Y demand hμ hY (fun _ => True)
    (Filter.Eventually.of_forall fun _ => trivial) (fun n v hv _ => htest n v hv)
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalPrimalAssembly
section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
def singleOrder (k : ℕ) (ρ : Measure (Fin k → V)) : Laws V :=
  fun n => if h : k = n then h ▸ ρ else 0
@[simp] theorem singleOrder_self (k : ℕ) (ρ : Measure (Fin k → V)) :
    singleOrder k ρ k = ρ := by simp [singleOrder]
@[simp] theorem singleOrder_ne (k n : ℕ) (ρ : Measure (Fin k → V)) (h : k ≠ n) :
    singleOrder k ρ n = 0 := by simp [singleOrder, h]
@[simp] theorem orderOccupation_zero (n : ℕ) :
    orderOccupation n (0 : Measure (Fin n → V)) = 0 := by
  simp [orderOccupation]
theorem occupation_singleOrder (k : ℕ) (ρ : Measure (Fin k → V)) :
    occupation (singleOrder k ρ) = orderOccupation k ρ := by
  have h (n : ℕ) : orderOccupation n (singleOrder k ρ n) =
      if n = k then orderOccupation k ρ else 0 := by
    by_cases hn : n = k
    · subst n
      simp
    · simp [singleOrder_ne k n ρ (Ne.symm hn), hn]
  unfold occupation
  simp_rw [h]
  ext s hs
  simp [Measure.sum_apply _ hs, apply_ite, ite_apply]
theorem cost_singleOrder (k : ℕ) (ρ : Measure (Fin k → V)) :
    cost (singleOrder k ρ) = ρ.real Set.univ := by
  unfold cost
  rw [tsum_eq_single k]
  · simp
  · intro n hn
    simp [singleOrder_ne k n ρ (Ne.symm hn)]
theorem orderOccupation_add (n : ℕ) (μ ν : Measure (Fin n → V)) :
    orderOccupation n (μ + ν) = orderOccupation n μ + orderOccupation n ν := by
  classical
  unfold orderOccupation
  simp_rw [Measure.map_add _ _
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _))]
  exact Finset.sum_add_distrib
theorem occupation_add (μ ν : Laws V) :
    occupation (fun n => μ n + ν n) = occupation μ + occupation ν := by
  simp only [occupation, orderOccupation_add, ← Measure.sum_add_sum]
theorem orderOccupation_eq_sum (n : ℕ) (ρ : Measure (Fin n → V)) :
    orderOccupation n ρ = ∑ i, ∑ j, if i ≠ j then
      ρ.map (fun v => (v i, v j)) else 0 := by
  classical
  unfold orderOccupation
  rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
    if ij.1 ≠ ij.2 then ρ.map (fun v => (v ij.1, v ij.2)) else 0), ← Finset.sum_filter]
  exact (Finset.sum_subtype (p := fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
    (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2))
    (by simp) (fun ij => ρ.map (fun v => (v ij.1, v ij.2)))).symm
theorem orderOccupation_finsetSum {I : Type*} (s : Finset I) (n : ℕ)
    (μ : I → Measure (Fin n → V)) :
    orderOccupation n (∑ i ∈ s, μ i) = ∑ i ∈ s, orderOccupation n (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, orderOccupation_add, ih]
theorem occupation_sum {I : Type*} [Fintype I] (μ : I → Laws V) :
    occupation (fun n => ∑ i, μ i n) = ∑ i, occupation (μ i) := by
  unfold occupation
  simp_rw [orderOccupation_finsetSum, ← Measure.sum_fintype]
  exact Measure.sum_comm _
def assemble {I : Type*} [Fintype I] (k : I → ℕ)
    (ρ : ∀ i, Measure (Fin (k i) → V)) : Laws V :=
  fun n => ∑ i, singleOrder (k i) (ρ i) n
theorem occupation_assemble {I : Type*} [Fintype I] (k : I → ℕ)
    (ρ : ∀ i, Measure (Fin (k i) → V)) :
    occupation (assemble k ρ) = ∑ i, orderOccupation (k i) (ρ i) := by
  unfold assemble
  rw [occupation_sum]
  simp_rw [occupation_singleOrder]
theorem singleOrder_finite (k n : ℕ) (ρ : Measure (Fin k → V)) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (singleOrder k ρ n) := by
  by_cases h : k = n
  · subst n
    simpa using (inferInstance : IsFiniteMeasure ρ)
  · rw [singleOrder_ne k n ρ h]
    infer_instance
theorem assemble_finite {I : Type*} [Fintype I] (k : I → ℕ)
    (ρ : ∀ i, Measure (Fin (k i) → V)) [∀ i, IsFiniteMeasure (ρ i)] (n : ℕ) :
    IsFiniteMeasure (assemble k ρ n) := by
  have (i : I) : IsFiniteMeasure (singleOrder (k i) (ρ i) n) := singleOrder_finite _ _ _
  unfold assemble
  infer_instance
theorem cost_assemble {I : Type*} [Fintype I] (k : I → ℕ)
    (ρ : ∀ i, Measure (Fin (k i) → V)) [∀ i, IsFiniteMeasure (ρ i)] :
    cost (assemble k ρ) = ∑ i, (ρ i).real Set.univ := by
  classical
  have hf (i : I) (n : ℕ) : IsFiniteMeasure (singleOrder (k i) (ρ i) n) :=
    singleOrder_finite _ _ _
  have hr (n : ℕ) : (assemble k ρ n).real Set.univ =
      ∑ i, (singleOrder (k i) (ρ i) n).real Set.univ := by
    simp only [assemble, measureReal_def, Measure.finsetSum_apply]
    exact ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)
  have hs (i : I) : Summable (fun n => (singleOrder (k i) (ρ i) n).real Set.univ) := by
    apply summable_of_ne_finset_zero (s := {k i})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [singleOrder_ne (k i) n (ρ i) (Ne.symm hn)]
  unfold cost
  simp_rw [hr]
  rw [Summable.tsum_finsetSum (fun i _ => hs i)]
  exact Finset.sum_congr rfl (fun i _ => cost_singleOrder (k i) (ρ i))
@[simp] theorem singleOrder_zero (k n : ℕ) :
    singleOrder k (0 : Measure (Fin k → V)) n = 0 := by
  unfold singleOrder
  split_ifs with h
  · subst n
    rfl
  · rfl
theorem feasible_assemble {I : Type*} [Fintype I] (k : I → ℕ)
    (ρ : ∀ i, Measure (Fin (k i) → V)) (A : V → V → Prop) (demand : Measure (V × V))
    (hsmall : ∀ i, k i ≤ 1 → ρ i = 0)
    (hclique : ∀ i, ∀ᵐ v ∂ρ i, ∀ a b, a ≠ b → A (v a) (v b))
    (hbalance : (∑ i, orderOccupation (k i) (ρ i)) = demand) :
    Feasible A demand (assemble k ρ) := by
  classical
  have hzero (n : ℕ) (hn : n ≤ 1) : assemble k ρ n = 0 := by
    unfold assemble
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : k i = n
    · rw [hsmall i (h ▸ hn)]
      exact singleOrder_zero _ _
    · exact singleOrder_ne _ _ _ h
  refine ⟨hzero 0 (by decide), hzero 1 le_rfl, ?_, ?_⟩
  · intro n
    unfold assemble
    rw [← Measure.sum_fintype, Measure.ae_sum_iff]
    intro i
    by_cases h : k i = n
    · subst n
      simpa only [singleOrder_self] using hclique i
    · simp [singleOrder_ne _ _ _ h]
  · rw [occupation_assemble, hbalance]
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalRepairTuples
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
def edgeTuple (z : V × V) (i : Fin 2) : V := if i = 0 then z.1 else z.2
theorem edgeTuple_measurable : Measurable (edgeTuple (V := V)) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i = 0
  · simpa [edgeTuple, hi] using (measurable_fst : Measurable (Prod.fst : V × V → V))
  · simpa [edgeTuple, hi] using (measurable_snd : Measurable (Prod.snd : V × V → V))
def edgeLaw (ρ : Measure (V × V)) : Measure (Fin 2 → V) := ρ.map edgeTuple
theorem edgeLaw_mass (ρ : Measure (V × V)) :
    (edgeLaw ρ).real Set.univ = ρ.real Set.univ := by
  simp [edgeLaw, measureReal_def, Measure.map_apply edgeTuple_measurable]
theorem edgeLaw_occupation (ρ : Measure (V × V)) :
    orderOccupation 2 (edgeLaw ρ) = ρ + ρ.map Prod.swap := by
  rw [orderOccupation_eq_sum]
  simp only [Fin.sum_univ_two]
  norm_num only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.zero_ne_one,
    one_ne_zero, not_false_eq_true, zero_add, add_zero]
  have hmap (i j : Fin 2) : (edgeLaw ρ).map (fun v => (v i, v j)) =
      ρ.map (fun z => (edgeTuple z i, edgeTuple z j)) :=
    Measure.map_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) edgeTuple_measurable
  rw [hmap, hmap]
  simp [edgeTuple]
  rfl
theorem edgeLaw_clique (ρ : Measure (V × V)) (A : V → V → Prop)
    (hA : MeasurableSet {z : V × V | A z.1 z.2})
    (hsym : ∀ x y, A x y → A y x) (hρ : ∀ᵐ z ∂ρ, A z.1 z.2) :
    ∀ᵐ v ∂edgeLaw ρ, ∀ i j, i ≠ j → A (v i) (v j) := by
  apply (ae_map_iff edgeTuple_measurable.aemeasurable ?_).mpr
  · filter_upwards [hρ] with z hz
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [edgeTuple]
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => hA.preimage
        (show Measurable (fun v : Fin 2 → V => (v i, v j)) from
          (measurable_pi_apply i).prodMk (measurable_pi_apply j))
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalPairRepair
section
noncomputable section
namespace Erdos1017.PhysicalPrimal
open MeasureTheory
open scoped ENNReal
variable {V : Type*} [MeasurableSpace V]
def pairRepair (μ : Laws V) (ρ : Measure (V × V)) : Laws V :=
  fun n => μ n + singleOrder 2 (edgeLaw ((2 : ℝ≥0∞)⁻¹ • ρ)) n
theorem pairRepair_finite (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (ρ : Measure (V × V)) [IsFiniteMeasure ρ] (n : ℕ) :
    IsFiniteMeasure (pairRepair μ ρ n) := by
  have : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • ρ) := Measure.smul_finite _ (by norm_num)
  have : IsFiniteMeasure (edgeLaw ((2 : ℝ≥0∞)⁻¹ • ρ)) := Measure.isFiniteMeasure_map _ _
  have := singleOrder_finite 2 n (edgeLaw ((2 : ℝ≥0∞)⁻¹ • ρ))
  unfold pairRepair
  infer_instance
theorem occupation_pairRepair (μ : Laws V) (ρ : Measure (V × V))
    (hswap : ρ.map Prod.swap = ρ) :
    occupation (pairRepair μ ρ) = occupation μ + ρ := by
  unfold pairRepair
  rw [occupation_add, occupation_singleOrder, edgeLaw_occupation,
    Measure.map_smul _ measurable_swap.aemeasurable, hswap, ← add_smul]
  have hhalf : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [hhalf, one_smul]
theorem pairRepair_feasible (μ : Laws V) (A : V → V → Prop) (demand ρ : Measure (V × V))
    (hμ : Feasible A demand μ) (hA : MeasurableSet {z : V × V | A z.1 z.2})
    (hsym : ∀ x y, A x y → A y x) (hρ : ∀ᵐ z ∂ρ, A z.1 z.2)
    (hswap : ρ.map Prod.swap = ρ) :
    Feasible A (demand + ρ) (pairRepair μ ρ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pairRepair, hμ.1]
  · simp [pairRepair, hμ.2.1]
  · intro n
    apply ae_add_measure_iff.mpr
    refine ⟨hμ.2.2.1 n, ?_⟩
    by_cases hn : n = 2
    · subst n
      rw [singleOrder_self]
      exact edgeLaw_clique _ A hA hsym (Measure.ae_smul_measure hρ _)
    · rw [singleOrder_ne 2 n _ (Ne.symm hn)]
      simp
  · rw [occupation_pairRepair μ ρ hswap, hμ.2.2.2]
theorem cost_pairRepair (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (demand ρ : Measure (V × V)) [IsFiniteMeasure demand] [IsFiniteMeasure ρ]
    (hzero : μ 0 = 0) (hone : μ 1 = 0) (hbalance : occupation μ = demand) :
    cost (pairRepair μ ρ) = cost μ + ρ.real Set.univ / 2 := by
  have : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • ρ) := Measure.smul_finite _ (by norm_num)
  have : IsFiniteMeasure (edgeLaw ((2 : ℝ≥0∞)⁻¹ • ρ)) := Measure.isFiniteMeasure_map _ _
  have (n : ℕ) : IsFiniteMeasure (singleOrder 2 (edgeLaw ((2 : ℝ≥0∞)⁻¹ • ρ)) n) :=
    singleOrder_finite _ _ _
  have hs : Summable (fun n => (singleOrder 2 (edgeLaw ((2 : ℝ≥0∞)⁻¹ • ρ)) n).real Set.univ) := by
    apply summable_of_ne_finset_zero (s := {2})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [singleOrder_ne 2 n _ (Ne.symm hn)]
  change (∑' n, (μ n + singleOrder 2 (edgeLaw ((2 : ℝ≥0∞)⁻¹ • ρ)) n).real Set.univ) = _
  have hr (n : ℕ) : (μ n + singleOrder 2 (edgeLaw ((2 : ℝ≥0∞)⁻¹ • ρ)) n).real Set.univ =
      (μ n).real Set.univ + (singleOrder 2 (edgeLaw ((2 : ℝ≥0∞)⁻¹ • ρ)) n).real Set.univ :=
    measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)
  simp_rw [hr]
  rw [(summable_mass_of_balance μ demand hzero hone hbalance).tsum_add hs]
  change cost μ + cost (singleOrder 2 (edgeLaw ((2 : ℝ≥0∞)⁻¹ • ρ))) = _
  rw [cost_singleOrder, edgeLaw_mass]
  simp [measureReal_def, ENNReal.toReal_mul, div_eq_mul_inv, mul_comm]
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalLawMap
section
noncomputable section
namespace Erdos1017.PhysicalPrimal
open MeasureTheory
variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
def mapLaws (f : V → W) (μ : Laws V) : Laws W :=
  fun n => (μ n).map (fun v => f ∘ v)
theorem tupleMap_measurable {f : V → W} (hf : Measurable f) (n : ℕ) :
    Measurable (fun v : Fin n → V => f ∘ v) :=
  Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
theorem mapLaws_finite (f : V → W) (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)] (n : ℕ) :
    IsFiniteMeasure (mapLaws f μ n) := Measure.isFiniteMeasure_map _ _
theorem orderOccupation_map {f : V → W} (hf : Measurable f) (n : ℕ)
    (ρ : Measure (Fin n → V)) :
    orderOccupation n (ρ.map (fun v => f ∘ v)) = (orderOccupation n ρ).map (Prod.map f f) := by
  unfold orderOccupation
  rw [Measure.map_finset_sum (hf.prodMap hf).aemeasurable]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [Measure.map_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
      (tupleMap_measurable hf n), Measure.map_map (hf.prodMap hf)
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))]
  rfl
theorem occupation_mapLaws {f : V → W} (hf : Measurable f) (μ : Laws V) :
    occupation (mapLaws f μ) = (occupation μ).map (Prod.map f f) := by
  unfold occupation mapLaws
  simp_rw [orderOccupation_map hf]
  exact (Measure.map_sum (hf.prodMap hf).aemeasurable).symm
theorem cost_mapLaws {f : V → W} (hf : Measurable f) (μ : Laws V) :
    cost (mapLaws f μ) = cost μ := by
  unfold cost mapLaws
  congr 1
  funext n
  simp [measureReal_def, Measure.map_apply (tupleMap_measurable hf n)]
theorem mapLaws_feasible {f : V → W} (hf : Measurable f) (μ : Laws V)
    (A : V → V → Prop) (B : W → W → Prop) (demand : Measure (V × V))
    (hμ : Feasible A demand μ) (hB : MeasurableSet {z : W × W | B z.1 z.2})
    (hAB : ∀ x y, A x y → B (f x) (f y)) :
    Feasible B (demand.map (Prod.map f f)) (mapLaws f μ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mapLaws, hμ.1]
  · simp [mapLaws, hμ.2.1]
  · intro n
    apply (ae_map_iff (tupleMap_measurable hf n).aemeasurable ?_).mpr
    · filter_upwards [hμ.2.2.1 n] with v hv
      exact fun i j hij => hAB _ _ (hv i j hij)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => hB.preimage
          (show Measurable (fun v : Fin n → W => (v i, v j)) from
            (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  · rw [occupation_mapLaws hf, hμ.2.2.2]
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalGraphTail
section
noncomputable section
namespace Erdos1017.PhysicalPrimal
open MeasureTheory
variable {V : Type*} [MeasurableSpace V]
def graphDemand (η : Measure V) (E : Set (V × V)) : Measure (V × V) :=
  (η.prod η).restrict E
def tailDemand (η τ : Measure V) (E : Set (V × V)) : Measure (V × V) :=
  (η.prod τ + τ.prod η + τ.prod τ).restrict E
theorem graphDemand_add (η τ : Measure V) [SFinite η] [SFinite τ] (E : Set (V × V)) :
    graphDemand (η + τ) E = graphDemand η E + tailDemand η τ E := by
  unfold graphDemand tailDemand
  simp only [Measure.add_prod, Measure.prod_add, Measure.restrict_add]
  ac_rfl
theorem tailDemand_swap (η τ : Measure V) [SFinite η] [SFinite τ]
    (E : Set (V × V)) (hE : MeasurableSet E) (hsym : Prod.swap ⁻¹' E = E) :
    (tailDemand η τ E).map Prod.swap = tailDemand η τ E := by
  unfold tailDemand
  rw [← hsym, ← Measure.restrict_map measurable_swap hE]
  rw [Measure.map_add _ _ measurable_swap, Measure.map_add _ _ measurable_swap]
  simp only [Measure.prod_swap]
  congr 1
  · ac_rfl
  · exact hsym.symm
theorem tailDemand_supported (η τ : Measure V) (E : Set (V × V)) (hE : MeasurableSet E) :
    ∀ᵐ z ∂tailDemand η τ E, z ∈ E := ae_restrict_mem hE
theorem tailDemand_mass_bound (η τ : Measure V) [IsFiniteMeasure η] [IsFiniteMeasure τ]
    (E : Set (V × V)) :
    (tailDemand η τ E).real Set.univ / 2 ≤
      (η.real Set.univ + τ.real Set.univ) * τ.real Set.univ := by
  have hle : (tailDemand η τ E).real Set.univ ≤
      (η.prod τ + τ.prod η + τ.prod τ).real Set.univ := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact Measure.restrict_le_self _
  have hmass : (η.prod τ + τ.prod η + τ.prod τ).real Set.univ =
      2 * η.real Set.univ * τ.real Set.univ + (τ.real Set.univ) ^ 2 := by
    rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
    have hprod (μ ν : Measure V) [SFinite ν] : (μ.prod ν).real Set.univ = μ.real Set.univ * ν.real Set.univ := by
      simpa only [Set.univ_prod_univ] using measureReal_prod_prod (μ := μ) (ν := ν) Set.univ Set.univ
    rw [hprod, hprod, hprod]
    ring
  rw [hmass] at hle
  nlinarith [sq_nonneg (τ.real Set.univ)]
theorem pairRepair_graph (η τ : Measure V) [IsFiniteMeasure η] [IsFiniteMeasure τ]
    (E : Set (V × V)) (hE : MeasurableSet E) (hsym : Prod.swap ⁻¹' E = E)
    (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (hμ : Feasible (fun x y => (x, y) ∈ E) (graphDemand η E) μ) :
    Feasible (fun x y => (x, y) ∈ E) (graphDemand (η + τ) E)
        (pairRepair μ (tailDemand η τ E)) ∧
      cost (pairRepair μ (tailDemand η τ E)) ≤ cost μ +
        (η.real Set.univ + τ.real Set.univ) * τ.real Set.univ := by
  have : IsFiniteMeasure (graphDemand η E) := by unfold graphDemand; infer_instance
  have : IsFiniteMeasure (tailDemand η τ E) := by unfold tailDemand; infer_instance
  constructor
  · rw [graphDemand_add]
    apply pairRepair_feasible μ _ _ _ hμ hE
    · intro x y hxy
      change (x, y) ∈ Prod.swap ⁻¹' E
      rwa [hsym]
    · exact tailDemand_supported η τ E hE
    · exact tailDemand_swap η τ E hE hsym
  · rw [cost_pairRepair μ (graphDemand η E) (tailDemand η τ E)
      hμ.1 hμ.2.1 hμ.2.2.2]
    linarith [tailDemand_mass_bound η τ E]
end Erdos1017.PhysicalPrimal
end
end
-- SelectorSigns
section
noncomputable section
namespace Erdos1017.Selector
open scoped BigOperators
theorem update_expansion {m : ℕ} (p : Fin m → ℝ) (j k : Fin m) (t : ℝ) :
    Function.update p j t k = p k + if k = j then t - p j else 0 := by
  by_cases hk : k = j
  · subst k
    simp
  · simp [hk]
theorem objective_update {m : ℕ} (p : Fin m → ℝ) (D : Dual m) (j : Fin m) (t : ℝ) :
    objective (Function.update p j t) D = objective p D +
      (t - p j) * (D.alpha j + ∑ k, D.beta j k * p k) := by
  unfold objective
  simp_rw [update_expansion]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_irrel,
    Finset.mem_univ, ite_true, Finset.sum_const_zero, D.beta_diag]
  have hrow : (∑ k, D.beta j k * ((t - p j) * p k)) =
      (t - p j) * ∑ k, D.beta j k * p k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hcol : (∑ k, D.beta k j * (p k * (t - p j))) =
      (t - p j) * ∑ k, D.beta j k * p k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [D.beta_symm k j]
    ring
  rw [hrow, hcol]
  ring
def delete {m : ℕ} (D : Dual m) (j : Fin m) : Dual m where
  alpha k := if k = j then 0 else D.alpha k
  beta k l := if k = j ∨ l = j then 0 else D.beta k l
  beta_symm k l := by
    by_cases hk : k = j <;> by_cases hl : l = j <;> simp [hk, hl, D.beta_symm]
  beta_diag k := by simp [D.beta_diag]
theorem delete_objective {m : ℕ} (p : Fin m → ℝ) (D : Dual m) (j : Fin m) :
    objective p (delete D j) = objective (Function.update p j 0) D := by
  unfold objective delete
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = j <;> simp [hk, Function.update_of_ne]
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    by_cases hk : k = j <;> by_cases hl : l = j <;>
      simp [hk, hl, Function.update_of_ne]
theorem delete_feasible {m : ℕ} (D : Dual m) (hD : DualFeasible D) (j : Fin m) :
    DualFeasible (delete D j) := by
  intro X
  unfold quadratic
  rw [delete_objective]
  have heq : Function.update (fun k => bit (X k)) j 0 =
      fun k => bit (Function.update X j false k) := by
    funext k
    by_cases hk : k = j <;> simp [hk, bit, Function.update_of_ne]
  rw [heq]
  exact hD (Function.update X j false)
theorem optimal_marginal_nonneg {m : ℕ} (p : Fin m → ℝ) (D : Dual m)
    (hp : ∀ i, 0 < p i) (hD : DualOptimal p D) (j : Fin m) :
    0 ≤ D.alpha j + ∑ k, D.beta j k * p k := by
  have h := hD.2 (delete D j) (delete_feasible D hD.1 j)
  rw [delete_objective, objective_update] at h
  nlinarith [hp j]
def remainingRow {m : ℕ} (D : Dual m) (i j k : Fin m) : ℝ :=
  if k = i then 0 else D.beta j k
def identify {m : ℕ} (D : Dual m) (i j : Fin m) : Dual m where
  alpha k := (delete D j).alpha k + if k = i then D.alpha j + D.beta i j else 0
  beta k l := (delete D j).beta k l +
    (if k = i then remainingRow D i j l else 0) +
    (if l = i then remainingRow D i j k else 0)
  beta_symm k l := by rw [(delete D j).beta_symm]; ring
  beta_diag k := by
    by_cases hk : k = i <;> simp [hk, remainingRow, (delete D j).beta_diag]
theorem identify_objective {m : ℕ} (p : Fin m → ℝ) (D : Dual m) (i j : Fin m) :
    objective p (identify D i j) = objective p (delete D j) +
      (D.alpha j + D.beta i j) * p i + p i * ∑ k, remainingRow D i j k * p k := by
  unfold objective identify
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  have hrow : (∑ k, remainingRow D i j k * (p i * p k)) =
      p i * ∑ k, remainingRow D i j k * p k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hcol : (∑ k, remainingRow D i j k * (p k * p i)) =
      p i * ∑ k, remainingRow D i j k * p k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hrow, hcol]
  ring
theorem remainingRow_sum {m : ℕ} (p : Fin m → ℝ) (D : Dual m) (i j : Fin m) :
    (∑ k, D.beta j k * p k) = D.beta i j * p i +
      ∑ k, remainingRow D i j k * p k := by
  have hterm (k : Fin m) : D.beta j k * p k =
      (if k = i then D.beta j i * p i else 0) + remainingRow D i j k * p k := by
    by_cases hk : k = i <;> simp [hk, remainingRow]
  calc
    (∑ k, D.beta j k * p k) = ∑ k,
        ((if k = i then D.beta j i * p i else 0) + remainingRow D i j k * p k) :=
      Finset.sum_congr rfl (fun k _ => hterm k)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [D.beta_symm j i]
theorem identify_gain {m : ℕ} (p : Fin m → ℝ) (D : Dual m) (i j : Fin m) :
    objective p (identify D i j) - objective p D =
      (p i - p j) * (D.alpha j + ∑ k, remainingRow D i j k * p k) +
        D.beta i j * p i * (1 - p j) := by
  rw [identify_objective, delete_objective, objective_update, remainingRow_sum p D i j]
  ring
theorem identify_quadratic {m : ℕ} (D : Dual m) (i j : Fin m)
    (X : Selection m) : quadratic (identify D i j) X =
      quadratic D (Function.update X j (X i)) := by
  let p : Fin m → ℝ := fun k => bit (X k)
  have hupdate : (fun k => bit (Function.update X j (X i) k)) =
      Function.update p j (p i) := by
    funext k
    by_cases hk : k = j <;> simp [hk, p, Function.update_of_ne]
  have hp : p i * p i = p i := by dsimp [p]; cases X i <;> norm_num [bit]
  unfold quadratic
  rw [hupdate, objective_update]
  change objective p (identify D i j) = _
  have hgain := identify_gain p D i j
  rw [remainingRow_sum p D i j]
  nlinarith [congrArg (fun z => D.beta i j * z) hp]
theorem identify_feasible {m : ℕ} (D : Dual m) (hD : DualFeasible D)
    (i j : Fin m) : DualFeasible (identify D i j) := by
  intro X
  rw [identify_quadratic D i j]
  exact hD (Function.update X j (X i))
theorem identify_gain_pos {m : ℕ} (p : Fin m → ℝ) (D : Dual m) (i j : Fin m)
    (hi₀ : 0 < p i) (hi₁ : p i < 1) (hji : p j ≤ p i)
    (hbeta : 0 < D.beta i j)
    (hmarginal : 0 ≤ D.alpha j + ∑ k, D.beta j k * p k) :
    objective p D < objective p (identify D i j) := by
  rw [remainingRow_sum p D i j] at hmarginal
  have hproduct := mul_nonneg (sub_nonneg.mpr hji) hmarginal
  have hpositive := mul_pos (mul_pos hbeta hi₀) (sub_pos.mpr hi₁)
  have hgain := identify_gain p D i j
  nlinarith
theorem optimal_beta_nonpos {m : ℕ} (p : Fin m → ℝ) (D : Dual m)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hD : DualOptimal p D) :
    ∀ i j, D.beta i j ≤ 0 := by
  have hordered (i j : Fin m) (hji : p j ≤ p i) : D.beta i j ≤ 0 := by
    by_contra hbeta
    have hgain := identify_gain_pos p D i j (hp i).1 (hp i).2 hji
      (lt_of_not_ge hbeta) (optimal_marginal_nonneg p D (fun k => (hp k).1) hD j)
    have hopt := hD.2 (identify D i j) (identify_feasible D hD.1 i j)
    linarith
  intro i j
  rcases le_total (p j) (p i) with hji | hij
  · exact hordered i j hji
  · rw [D.beta_symm i j]
    exact hordered j i hij
theorem feasible_alpha_le_one {m : ℕ} (D : Dual m) (hD : DualFeasible D) (i : Fin m) :
    D.alpha i ≤ 1 := by
  have h := hD (fun k => decide (k = i))
  simpa [quadratic, objective, bit, mul_ite, ite_mul, D.beta_diag] using h
theorem interior_optimal_signs {m : ℕ} (p : Fin m → ℝ) (D : Dual m)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hD : DualOptimal p D) :
    (∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1) ∧ ∀ i j, D.beta i j ≤ 0 := by
  have hbeta := optimal_beta_nonpos p D hp hD
  refine ⟨?_, hbeta⟩
  intro i
  have hmarginal := optimal_marginal_nonneg p D (fun k => (hp k).1) hD i
  have hsum : (∑ k, D.beta i k * p k) ≤ 0 := by
    apply Finset.sum_nonpos
    intro k _
    exact mul_nonpos_of_nonpos_of_nonneg (hbeta i k) (hp k).1.le
  exact ⟨by linarith, feasible_alpha_le_one D hD.1 i⟩
def RelaxedPrimalFeasible {m : ℕ} (p : Fin m → ℝ) (w : Selection m → ℝ) : Prop :=
  (∀ X, 0 ≤ w X) ∧ w (fun _ => false) = 0 ∧
    (∀ i, p i ≤ ∑ X, w X * bit (X i)) ∧
    ∀ i j, i ≠ j → (∑ X, w X * (bit (X i) * bit (X j))) ≤ p i * p j
theorem weighted_quadratic_identity {m : ℕ} (w : Selection m → ℝ) (D : Dual m) :
    (∑ X, w X * quadratic D X) =
      (∑ i, D.alpha i * ∑ X, w X * bit (X i)) +
      (∑ i, ∑ j, D.beta i j * ∑ X, w X * (bit (X i) * bit (X j))) / 2 := by
  unfold quadratic objective
  simp only [mul_add, mul_div, Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro X _
    ring
  · rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro X _
    ring
theorem relaxed_weak_duality {m : ℕ} (p : Fin m → ℝ) (w : Selection m → ℝ)
    (D : Dual m) (hw : RelaxedPrimalFeasible p w) (hD : DualFeasible D)
    (halpha : ∀ i, 0 ≤ D.alpha i) (hbeta : ∀ i j, D.beta i j ≤ 0) :
    objective p D ≤ cost w := by
  have hfirst : (∑ i, D.alpha i * p i) ≤
      ∑ i, D.alpha i * ∑ X, w X * bit (X i) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hw.2.2.1 i) (halpha i)
  have hpair : (∑ i, ∑ j, D.beta i j * (p i * p j)) ≤
      ∑ i, ∑ j, D.beta i j * ∑ X, w X * (bit (X i) * bit (X j)) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j
      simp [D.beta_diag]
    · exact mul_le_mul_of_nonpos_left (hw.2.2.2 i j hij) (hbeta i j)
  have hcharge : objective p D ≤ ∑ X, w X * quadratic D X := by
    rw [weighted_quadratic_identity]
    unfold objective
    linarith
  apply hcharge.trans
  apply Finset.sum_le_sum
  intro X _
  simpa using mul_le_mul_of_nonneg_left (hD X) (hw.1 X)
end Erdos1017.Selector
end
end
-- CountExtension
section
noncomputable section
namespace Erdos1017.Selector
open scoped BigOperators
def repeatedCharge {m : ℕ} (D : Dual m) (n : Fin m → ℕ) : ℝ :=
  objective (fun i => (n i : ℝ)) D -
    ∑ i, D.alpha i * (n i : ℝ) * ((n i : ℝ) - 1) / 2
theorem repeatedCharge_update {m : ℕ} (D : Dual m) (n : Fin m → ℕ)
    (i : Fin m) (k : ℕ) :
    repeatedCharge D (Function.update n i k) = repeatedCharge D n +
      ((k : ℝ) - n i) * (D.alpha i + ∑ j, D.beta i j * n j) -
      D.alpha i * ((k : ℝ) * (k - 1) - (n i : ℝ) * (n i - 1)) / 2 := by
  have hcast : (fun j => ((Function.update n i k j : ℕ) : ℝ)) =
      Function.update (fun j => (n j : ℝ)) i (k : ℝ) := by
    funext j
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  have hsum : (∑ j, D.alpha j * (Function.update n i k j : ℝ) *
      ((Function.update n i k j : ℝ) - 1) / 2) =
      (∑ j, D.alpha j * (n j : ℝ) * ((n j : ℝ) - 1) / 2) +
      D.alpha i * ((k : ℝ) * (k - 1) - (n i : ℝ) * (n i - 1)) / 2 := by
    have hterm (j : Fin m) :
        D.alpha j * (Function.update n i k j : ℝ) *
            ((Function.update n i k j : ℝ) - 1) / 2 =
        D.alpha j * (n j : ℝ) * ((n j : ℝ) - 1) / 2 +
          if j = i then D.alpha i *
            ((k : ℝ) * (k - 1) - (n i : ℝ) * (n i - 1)) / 2 else 0 := by
      by_cases h : j = i
      · subst j
        simp only [Function.update_self, ↓reduceIte]
        ring
      · simp [h, Function.update_of_ne]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp
  unfold repeatedCharge
  rw [hcast, objective_update, hsum]
  ring
theorem repeatedCharge_two_le {m : ℕ} (D : Dual m) (n : Fin m → ℕ)
    (hbeta : ∀ i j, D.beta i j ≤ 0) (i : Fin m) (hi : n i = 2) :
    repeatedCharge D n ≤ repeatedCharge D (Function.update n i 1) := by
  have hrow : (∑ j, D.beta i j * (n j : ℝ)) ≤ 0 :=
    Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hbeta i j) (by positivity))
  rw [repeatedCharge_update, hi]
  norm_num
  linarith
theorem repeatedCharge_many_le {m : ℕ} (D : Dual m) (n : Fin m → ℕ)
    (halpha : ∀ i, 0 ≤ D.alpha i) (hbeta : ∀ i j, D.beta i j ≤ 0)
    (i : Fin m) (hi : 3 ≤ n i) :
    repeatedCharge D n ≤ repeatedCharge D (Function.update n i 0) := by
  have hrow : (∑ j, D.beta i j * (n j : ℝ)) ≤ 0 :=
    Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hbeta i j) (by positivity))
  have hn : (3 : ℝ) ≤ n i := by exact_mod_cast hi
  have hself := mul_nonneg (mul_nonneg (halpha i) (show 0 ≤ (n i : ℝ) by positivity))
    (sub_nonneg.mpr hn)
  have hcross := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n i : ℝ) by positivity) hrow
  rw [repeatedCharge_update]
  norm_num
  nlinarith
theorem repeatedCharge_le_one {m : ℕ} (D : Dual m) (hD : DualFeasible D)
    (halpha : ∀ i, 0 ≤ D.alpha i) (hbeta : ∀ i j, D.beta i j ≤ 0)
    (n : Fin m → ℕ) : repeatedCharge D n ≤ 1 := by
  suffices h : ∀ N : ℕ, ∀ n : Fin m → ℕ, (∑ i, n i) = N → repeatedCharge D n ≤ 1 by
    exact h _ n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro n hn
    by_cases hsmall : ∀ i, n i ≤ 1
    · let X : Selection m := fun i => decide (n i = 1)
      have hbit (i : Fin m) : bit (X i) = (n i : ℝ) := by
        have hi := hsmall i
        have hz : n i = 0 ∨ n i = 1 := by omega
        rcases hz with hz | hz <;> simp [X, bit, hz]
      have hself : (∑ i, D.alpha i * (n i : ℝ) * ((n i : ℝ) - 1) / 2) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hi := hsmall i
        have hz : n i = 0 ∨ n i = 1 := by omega
        rcases hz with hz | hz <;> simp [hz]
      have h := hD X
      simpa only [quadratic, hbit, repeatedCharge, hself, sub_zero] using h
    · push Not at hsmall
      obtain ⟨i, hi⟩ := hsmall
      have hreduce (k : ℕ) (hk : k < n i) :
          repeatedCharge D (Function.update n i k) ≤ 1 := by
        apply ih (∑ j, Function.update n i k j) ?_ _ rfl
        rw [← hn]
        apply Finset.sum_lt_sum
        · intro j _
          by_cases hj : j = i
          · subst j
            simpa using hk.le
          · simp [Function.update_of_ne hj]
        · exact ⟨i, Finset.mem_univ _, by simpa using hk⟩
      by_cases htwo : n i = 2
      · exact (repeatedCharge_two_le D n hbeta i htwo).trans (hreduce 1 (by omega))
      · exact (repeatedCharge_many_le D n halpha hbeta i (by omega)).trans
          (hreduce 0 (by omega))
end Erdos1017.Selector
end
end
-- SelectorValue
section
noncomputable section
namespace Erdos1017.Selector
open scoped BigOperators
def value {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  sInf {c | ∃ w, PrimalFeasible p w ∧ cost w = c}
theorem cost_nonneg {m : ℕ} (p : Fin m → ℝ) (w : Selection m → ℝ)
    (hw : PrimalFeasible p w) : 0 ≤ cost w := Finset.sum_nonneg (fun X _ => hw.1 X)
theorem value_le_cost {m : ℕ} (p : Fin m → ℝ) (w : Selection m → ℝ)
    (hw : PrimalFeasible p w) : value p ≤ cost w := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨v, hv, rfl⟩
    exact cost_nonneg p v hv
  · exact ⟨w, hw, rfl⟩
theorem value_nonneg {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : 0 ≤ value p := by
  refine le_csInf (s := {c | ∃ w, PrimalFeasible p w ∧ cost w = c})
    ⟨cost (selectorWeight p), selectorWeight p, bernoulli_selector_feasible p hp, rfl⟩ ?_
  rintro c ⟨w, hw, rfl⟩
  exact cost_nonneg p w hw
theorem value_le_one {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : value p ≤ 1 :=
  (value_le_cost p (selectorWeight p) (bernoulli_selector_feasible p hp)).trans
    (bernoulli_selector_cost_le_one p hp)
theorem objective_le_value {m : ℕ} (p : Fin m → ℝ) (D : Dual m)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hD : DualFeasible D) : objective p D ≤ value p := by
  refine le_csInf (s := {c | ∃ w, PrimalFeasible p w ∧ cost w = c})
    ⟨cost (selectorWeight p), selectorWeight p, bernoulli_selector_feasible p hp, rfl⟩ ?_
  rintro c ⟨w, hw, rfl⟩
  exact weak_duality p w D hw hD
theorem value_eq_cost {m : ℕ} (p : Fin m → ℝ) (w : Selection m → ℝ) (D : Dual m)
    (hw : PrimalFeasible p w) (hD : DualFeasible D) (heq : objective p D = cost w) :
    value p = cost w := by
  apply le_antisymm (value_le_cost p w hw)
  refine le_csInf (s := {c | ∃ v, PrimalFeasible p v ∧ cost v = c}) ⟨cost w, w, hw, rfl⟩ ?_
  rintro c ⟨v, hv, rfl⟩
  rw [← heq]
  exact weak_duality p v D hv hD
end Erdos1017.Selector
end
end
-- SelectorLinearProgram
section
noncomputable section
namespace Erdos1017.SelectorLinearProgram
open scoped BigOperators
open Selector
abbrev Pair (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}
abbrev Coordinate (m : ℕ) := Fin m ⊕ Pair m
abbrev Moments (m : ℕ) := Coordinate m → ℝ
abbrev NonemptySelection (m : ℕ) := {X : Selection m // X ≠ (fun _ => false)}
def target {m : ℕ} (p : Fin m → ℝ) : Moments m
  | .inl i => p i
  | .inr ij => p ij.val.1 * p ij.val.2
def column {m : ℕ} (X : Selection m) : Moments m := target (fun i => bit (X i))
def singleton {m : ℕ} (i : Fin m) : Selection m := fun k => decide (k = i)
def pairSelection {m : ℕ} (i j : Fin m) : Selection m := fun k => decide (k = i ∨ k = j)
theorem singleton_nonempty {m : ℕ} (i : Fin m) : singleton i ≠ (fun _ => false) := by
  intro h
  have := congrFun h i
  simp [singleton] at this
theorem pairSelection_nonempty {m : ℕ} (i j : Fin m) : pairSelection i j ≠ (fun _ => false) := by
  intro h
  have := congrFun h i
  simp [pairSelection] at this
theorem singleton_column {m : ℕ} (i : Fin m) :
    column (singleton i) = Pi.single (.inl i : Coordinate m) 1 := by
  funext c
  rcases c with k | ⟨⟨a, b⟩, hab⟩
  · simp [column, target, singleton, bit, Pi.single_apply]
  · have hne : a ≠ b := ne_of_lt hab
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp_all [column, target, singleton, bit]
theorem pair_column {m : ℕ} (ij : Pair m) :
    column (pairSelection ij.val.1 ij.val.2) =
      Pi.single (.inl ij.val.1 : Coordinate m) 1 + Pi.single (.inl ij.val.2 : Coordinate m) 1 +
        Pi.single (.inr ij : Coordinate m) 1 := by
  rcases ij with ⟨⟨i, j⟩, hij⟩
  funext c
  rcases c with k | ⟨⟨a, b⟩, hab⟩
  · have hne : i ≠ j := ne_of_lt hij
    by_cases hk : k = i <;> by_cases hk' : k = j <;>
      simp_all [column, target, pairSelection, bit]
  · have horder : (a = i ∨ a = j) ∧ (b = i ∨ b = j) ↔ a = i ∧ b = j := by
      constructor
      · rintro ⟨ha | ha, hb | hb⟩ <;> subst_vars <;> simp_all [lt_asymm]
      · tauto
    simp only [column, target, pairSelection, bit, Pi.add_apply, Pi.single_apply,
      Sum.inr.injEq, decide_eq_true_eq]
    by_cases heq : a = i ∧ b = j
    · rcases heq with ⟨rfl, rfl⟩
      simp
    · have hn := mt horder.mp heq
      by_cases ha : a = i ∨ a = j <;> by_cases hb : b = i ∨ b = j <;>
        simp_all [Subtype.ext_iff, Prod.ext_iff]
theorem columns_span (m : ℕ) :
    Submodule.span ℝ (Set.range (fun X : NonemptySelection m => column X.val)) = ⊤ := by
  apply top_unique
  intro v _
  have hbasis : ∀ c : Coordinate m,
      Pi.single c (1 : ℝ) ∈ Submodule.span ℝ (Set.range (fun X : NonemptySelection m => column X.val)) := by
    intro c
    rcases c with i | ij
    · rw [← singleton_column]
      exact Submodule.subset_span ⟨⟨singleton i, singleton_nonempty i⟩, rfl⟩
    · let S := Submodule.span ℝ (Set.range (fun X : NonemptySelection m => column X.val))
      have hpair : column (pairSelection ij.val.1 ij.val.2) ∈ S :=
        Submodule.subset_span ⟨⟨pairSelection ij.val.1 ij.val.2, pairSelection_nonempty _ _⟩, rfl⟩
      have hi : column (singleton ij.val.1) ∈ S :=
        Submodule.subset_span ⟨⟨singleton ij.val.1, singleton_nonempty _⟩, rfl⟩
      have hj : column (singleton ij.val.2) ∈ S :=
        Submodule.subset_span ⟨⟨singleton ij.val.2, singleton_nonempty _⟩, rfl⟩
      rw [singleton_column] at hi hj
      rw [pair_column] at hpair
      simpa only [add_sub_cancel_left] using
        Submodule.sub_mem _ hpair (Submodule.add_mem _ hi hj)
  have hv := (Pi.basisFun ℝ (Coordinate m)).sum_repr v
  rw [← hv]
  apply Submodule.sum_mem
  intro c _
  apply Submodule.smul_mem
  simpa only [Pi.basisFun_apply] using hbasis c
theorem sum_nonempty {m : ℕ} {V : Type*} [AddCommMonoid V]
    (f : Selection m → V) (hf : f (fun _ => false) = 0) :
    (∑ X : NonemptySelection m, f X.val) = ∑ X : Selection m, f X := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun X : Selection m => X ≠ (fun _ => false))
    (by simp) f, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hX : X = (fun _ => false)
  · simp [hX, hf]
  · simp [hX]
theorem bernoulli_vector_moment {m : ℕ} (p : Fin m → ℝ) :
    FinitePrimal.moment (fun X : NonemptySelection m => column X.val)
      (fun X => selectorWeight p X.val) = target p := by
  rw [FinitePrimal.moment, sum_nonempty (fun X => selectorWeight p X • column X)
    (by simp [selectorWeight])]
  funext c
  rcases c with i | ij
  · simpa [column, target, Finset.sum_apply] using selector_first_moment p i
  · simpa [column, target, Finset.sum_apply] using
      selector_pair_moment p ij.val.1 ij.val.2 (ne_of_lt ij.property)
theorem exists_linear_primal_dual {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) :
    ∃ w : NonemptySelection m → ℝ,
      FinitePrimal.Feasible (fun X : NonemptySelection m => column X.val) (target p) w ∧
      ∃ y : Moments m →L[ℝ] ℝ,
        (∀ X : NonemptySelection m, y (column X.val) ≤ 1) ∧
        y (target p) = FinitePrimal.cost w ∧
        ∀ v, FinitePrimal.Feasible (fun X : NonemptySelection m => column X.val) (target p) v →
          FinitePrimal.cost w ≤ FinitePrimal.cost v := by
  exact FiniteLinearProgram.exists_primal_dual _ _ (fun X => selectorWeight p X.val)
    (fun X => selectorWeight_pos p hp X.val X.property) (bernoulli_vector_moment p) (columns_span m)
def coordinateDual {m : ℕ} (c : Coordinate m → ℝ) : Dual m where
  alpha i := c (.inl i)
  beta i j := if hij : i < j then c (.inr ⟨(i, j), hij⟩)
    else if hji : j < i then c (.inr ⟨(j, i), hji⟩) else 0
  beta_symm i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt_of_gt hij]
    · rfl
    · simp [hji, not_lt_of_gt hji]
  beta_diag i := by simp
theorem symmetric_pair_sum {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2 * ∑ ij : Pair m, f ij.val.1 ij.val.2 := by
  classical
  have hsplit : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt_of_gt hij]
    · simp [hdiag]
    · simp [hji, not_lt_of_gt hji, hsymm]
  have hsum : (∑ i, ∑ j, f i j) =
      (∑ i, ∑ j, if i < j then f i j else 0) + (∑ i, ∑ j, if j < i then f j i else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => hsplit i j)
  have htri : (∑ i, ∑ j, if i < j then f i j else 0) = ∑ ij : Pair m, f ij.val.1 ij.val.2 := by
    rw [← Fintype.sum_prod_type (fun ij : Fin m × Fin m =>
      if ij.1 < ij.2 then f ij.1 ij.2 else 0), ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [htri] at hsum
  have hother : (∑ i, ∑ j, if j < i then f j i else 0) = ∑ ij : Pair m, f ij.val.1 ij.val.2 := by
    rw [Finset.sum_comm]
    exact htri
  rw [hother] at hsum
  linarith
theorem coordinateDual_objective {m : ℕ} (p : Fin m → ℝ) (c : Coordinate m → ℝ) :
    objective p (coordinateDual c) = ∑ k, c k * target p k := by
  unfold objective
  rw [symmetric_pair_sum (fun i j => (coordinateDual c).beta i j * (p i * p j))
    (by intro i j; rw [Dual.beta_symm]; ring) (by intro i; simp [Dual.beta_diag])]
  simp only [coordinateDual]
  rw [Fintype.sum_sum_type]
  simp only [target]
  congr 1
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply Finset.sum_congr rfl
  intro ij _
  simp [ij.property]
theorem functional_pairing {m : ℕ} (y : Moments m →L[ℝ] ℝ) (v : Moments m) :
    (∑ k, y (Pi.single k 1) * v k) = y v := by
  have h := congrArg y ((Pi.basisFun ℝ (Coordinate m)).sum_repr v)
  simpa only [map_sum, map_smul, Pi.basisFun_apply, Pi.basisFun_repr, smul_eq_mul,
    mul_comm] using h
def functionalDual {m : ℕ} (y : Moments m →L[ℝ] ℝ) : Dual m :=
  coordinateDual (fun k => y (Pi.single k 1))
theorem functionalDual_objective {m : ℕ} (y : Moments m →L[ℝ] ℝ) (p : Fin m → ℝ) :
    objective p (functionalDual y) = y (target p) := by
  rw [functionalDual, coordinateDual_objective, functional_pairing]
theorem functionalDual_quadratic {m : ℕ} (y : Moments m →L[ℝ] ℝ) (X : Selection m) :
    quadratic (functionalDual y) X = y (column X) := functionalDual_objective y _
theorem functionalDual_feasible {m : ℕ} (y : Moments m →L[ℝ] ℝ)
    (hy : ∀ X : NonemptySelection m, y (column X.val) ≤ 1) :
    DualFeasible (functionalDual y) := by
  intro X
  by_cases hX : X = (fun _ => false)
  · simp [hX, quadratic_empty]
  · rw [functionalDual_quadratic]
    exact hy ⟨X, hX⟩
def liftWeights {m : ℕ} (w : NonemptySelection m → ℝ) (X : Selection m) : ℝ :=
  if hX : X ≠ (fun _ => false) then w ⟨X, hX⟩ else 0
theorem liftWeights_cost {m : ℕ} (w : NonemptySelection m → ℝ) :
    cost (liftWeights w) = FinitePrimal.cost w := by
  rw [cost, ← sum_nonempty (liftWeights w) (by simp [liftWeights])]
  apply Finset.sum_congr rfl
  intro X _
  simp [liftWeights, X.property]
theorem liftWeights_feasible {m : ℕ} (p : Fin m → ℝ) (w : NonemptySelection m → ℝ)
    (hw : FinitePrimal.Feasible (fun X : NonemptySelection m => column X.val) (target p) w) :
    PrimalFeasible p (liftWeights w) := by
  have hmoment : (∑ X : Selection m, liftWeights w X • column X) = target p := by
    rw [← sum_nonempty (fun X => liftWeights w X • column X) (by simp [liftWeights])]
    calc
      _ = ∑ X : NonemptySelection m, w X • column X.val := by
        apply Finset.sum_congr rfl
        intro X _
        simp [liftWeights, X.property]
      _ = target p := hw.2
  refine ⟨?_, by simp [liftWeights], ?_, ?_⟩
  · intro X
    unfold liftWeights
    split_ifs with hX
    · exact hw.1 ⟨X, hX⟩
    · exact le_rfl
  · intro i
    have h := congrFun hmoment (.inl i)
    simpa [column, target, Finset.sum_apply] using h
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · have h := congrFun hmoment (.inr ⟨(i, j), hij⟩)
      simpa [column, target, Finset.sum_apply] using h
    · have h := congrFun hmoment (.inr ⟨(j, i), hji⟩)
      simpa [column, target, Finset.sum_apply, mul_comm] using h
theorem exists_primal_dual {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) :
    ∃ w : Selection m → ℝ, PrimalFeasible p w ∧
      ∃ D : Dual m, DualOptimal p D ∧ objective p D = cost w := by
  obtain ⟨w, hw, y, hy, hvalue, _⟩ := exists_linear_primal_dual p hp
  have hprimal := liftWeights_feasible p w hw
  have hdual := functionalDual_feasible y hy
  have heq : objective p (functionalDual y) = cost (liftWeights w) := by
    rw [functionalDual_objective, liftWeights_cost]
    exact hvalue
  refine ⟨liftWeights w, hprimal, functionalDual y, ⟨hdual, ?_⟩, heq⟩
  intro D hD
  rw [heq]
  exact Selector.weak_duality p _ D hprimal hD
theorem exists_optimal_dual {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) :
    ∃ D : Dual m, DualOptimal p D := by
  obtain ⟨_, _, D, hD, _⟩ := exists_primal_dual p hp
  exact ⟨D, hD⟩
end Erdos1017.SelectorLinearProgram
end
end
-- SelectorBoundary
section
noncomputable section
namespace Erdos1017.Selector
open scoped BigOperators
def insertDual {m : ℕ} (i : Fin (m + 1)) (D : Dual m) : Dual (m + 1) where
  alpha := i.insertNth 0 D.alpha
  beta := i.insertNth (fun _ => 0) (fun k => i.insertNth 0 (D.beta k))
  beta_symm k l := by
    induction k using i.succAboveCases <;> induction l using i.succAboveCases <;>
      simp [D.beta_symm]
  beta_diag k := by induction k using i.succAboveCases <;> simp [D.beta_diag]
theorem insertDual_objective {m : ℕ} (i : Fin (m + 1)) (D : Dual m)
    (p : Fin (m + 1) → ℝ) : objective p (insertDual i D) = objective (i.removeNth p) D := by
  unfold objective
  have hfirst : (∑ k, (insertDual i D).alpha k * p k) = ∑ k, D.alpha k * p (i.succAbove k) := by
    rw [Fin.sum_univ_succAbove _ i]
    simp [insertDual]
  have hpair : (∑ k, ∑ l, (insertDual i D).beta k l * (p k * p l)) =
      ∑ k, ∑ l, D.beta k l * (p (i.succAbove k) * p (i.succAbove l)) := by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [insertDual, Fin.insertNth_apply_same, zero_mul, Finset.sum_const_zero, zero_add,
      Fin.insertNth_apply_succAbove]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fin.sum_univ_succAbove _ i]
    simp
  rw [hfirst, hpair]
  rfl
theorem insertDual_feasible {m : ℕ} (i : Fin (m + 1)) (D : Dual m)
    (hD : DualFeasible D) : DualFeasible (insertDual i D) := by
  intro X
  unfold quadratic
  rw [insertDual_objective]
  exact hD (i.removeNth X)
def insertWeights {m : ℕ} (i : Fin (m + 1)) (w : Selection m → ℝ)
    (X : Selection (m + 1)) : ℝ := if X i then 0 else w (i.removeNth X)
theorem insertWeights_sum {m : ℕ} (i : Fin (m + 1)) (w : Selection m → ℝ)
    (f : Selection (m + 1) → ℝ) :
    (∑ X, insertWeights i w X * f X) = ∑ X, w X * f (i.insertNth false X) := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Bool) i).sum_comp]
  simp [Fin.insertNthEquiv, Fintype.sum_prod_type, insertWeights]
theorem insertWeights_cost {m : ℕ} (i : Fin (m + 1)) (w : Selection m → ℝ) :
    cost (insertWeights i w) = cost w := by
  simpa [cost] using insertWeights_sum i w (fun _ => 1)
theorem insertWeights_feasible {m : ℕ} (i : Fin (m + 1)) (p : Fin (m + 1) → ℝ)
    (hi : p i = 0) (w : Selection m → ℝ) (hw : PrimalFeasible (i.removeNth p) w) :
    PrimalFeasible p (insertWeights i w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    unfold insertWeights
    split_ifs
    · exact le_rfl
    · exact hw.1 _
  · simpa [insertWeights, Fin.removeNth_fun_const] using hw.2.1
  · intro k
    rw [insertWeights_sum]
    induction k using i.succAboveCases
    · simp [bit, hi]
    · simpa [Fin.removeNth] using hw.2.2.1 _
  · intro k l hkl
    rw [insertWeights_sum]
    induction k using i.succAboveCases <;> induction l using i.succAboveCases
    · exact (hkl rfl).elim
    · simp [bit, hi]
    · simp [bit, hi]
    · simpa [Fin.removeNth] using hw.2.2.2 _ _ (fun h => hkl (congrArg i.succAbove h))
def unitDual {m : ℕ} (i : Fin m) : Dual m where
  alpha k := if k = i then 1 else 0
  beta _ _ := 0
  beta_symm _ _ := rfl
  beta_diag _ := rfl
theorem unitDual_objective {m : ℕ} (p : Fin m → ℝ) (i : Fin m) :
    objective p (unitDual i) = p i := by simp [objective, unitDual, ite_mul]
theorem unitDual_feasible {m : ℕ} (i : Fin m) : DualFeasible (unitDual i) := by
  intro X
  unfold quadratic
  rw [unitDual_objective]
  cases X i <;> norm_num [bit]
theorem exists_signed_primal_dual {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ w : Selection m → ℝ, PrimalFeasible p w ∧
      ∃ D : Dual m, DualOptimal p D ∧ objective p D = cost w ∧
        (∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1) ∧ ∀ i j, D.beta i j ≤ 0 := by
  induction m with
  | zero =>
    have hp' : ∀ i, 0 < p i ∧ p i < 1 := fun i => Fin.elim0 i
    obtain ⟨w, hw, D, hD, heq⟩ := SelectorLinearProgram.exists_primal_dual p hp'
    exact ⟨w, hw, D, hD, heq, interior_optimal_signs p D hp' hD⟩
  | succ m ih =>
    by_cases hone : ∃ i, p i = 1
    · obtain ⟨i, hi⟩ := hone
      have hw := bernoulli_selector_feasible p hp
      have hcost : cost (selectorWeight p) = 1 := by
        apply le_antisymm (bernoulli_selector_cost_le_one p hp)
        simpa [unitDual_objective, hi] using weak_duality p (selectorWeight p)
          (unitDual i) hw (unitDual_feasible i)
      refine ⟨selectorWeight p, hw, unitDual i, ⟨unitDual_feasible i, ?_⟩, ?_, ?_, ?_⟩
      · intro D hD
        rw [unitDual_objective, hi]
        exact objective_le_one p D hp hD
      · rw [unitDual_objective, hi, hcost]
      · intro k
        simp only [unitDual]
        split_ifs <;> norm_num
      · intro k l
        exact le_rfl
    · by_cases hzero : ∃ i, p i = 0
      · obtain ⟨i, hi⟩ := hzero
        obtain ⟨w, hw, D, hD, heq, halpha, hbeta⟩ := ih (i.removeNth p)
          (fun k => hp (i.succAbove k))
        have hw' := insertWeights_feasible i p hi w hw
        have hD' := insertDual_feasible i D hD.1
        have heq' : objective p (insertDual i D) = cost (insertWeights i w) := by
          rw [insertDual_objective, insertWeights_cost]
          exact heq
        refine ⟨insertWeights i w, hw', insertDual i D, ⟨hD', ?_⟩, heq', ?_, ?_⟩
        · intro E hE
          rw [heq']
          exact weak_duality p _ E hw' hE
        · intro k
          induction k using i.succAboveCases
          · simp [insertDual]
          · simpa [insertDual] using halpha _
        · intro k l
          induction k using i.succAboveCases <;> induction l using i.succAboveCases
          · simp [insertDual]
          · simp [insertDual]
          · simp [insertDual]
          · simpa [insertDual] using hbeta _ _
      · have hp' : ∀ i, 0 < p i ∧ p i < 1 := by
          intro i
          exact ⟨lt_of_le_of_ne (hp i).1 (fun h => hzero ⟨i, h.symm⟩),
            lt_of_le_of_ne (hp i).2 (fun h => hone ⟨i, h⟩)⟩
        obtain ⟨w, hw, D, hD, heq⟩ := SelectorLinearProgram.exists_primal_dual p hp'
        exact ⟨w, hw, D, hD, heq, interior_optimal_signs p D hp' hD⟩
end Erdos1017.Selector
end
end
-- SelectorOptimalValue
section
namespace Erdos1017.Selector
theorem value_attained {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ w, PrimalFeasible p w ∧ cost w = value p ∧ ∃ D, DualOptimal p D ∧
      objective p D = value p ∧ (∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1) ∧
        ∀ i j, D.beta i j ≤ 0 := by
  obtain ⟨w, hw, D, hD, heq, halpha, hbeta⟩ := exists_signed_primal_dual p hp
  have hvalue := value_eq_cost p w D hw hD.1 heq
  exact ⟨w, hw, hvalue.symm, D, hD, heq.trans hvalue.symm, halpha, hbeta⟩
theorem value_le_relaxed_cost {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (w : Selection m → ℝ) (hw : RelaxedPrimalFeasible p w) : value p ≤ cost w := by
  obtain ⟨_, _, _, D, hD, heq, halpha, hbeta⟩ := value_attained p hp
  rw [← heq]
  exact relaxed_weak_duality p w D hw hD.1 (fun i => (halpha i).1) hbeta
end Erdos1017.Selector
end
-- SelectorClipping
section
noncomputable section
namespace Erdos1017.Selector
open scoped BigOperators
def addPair {m : ℕ} (D : Dual m) (i j : Fin m) (hij : i ≠ j) (δ : ℝ) : Dual m where
  alpha := D.alpha
  beta k l := D.beta k l + (if k = i ∧ l = j then δ else 0) +
    (if k = j ∧ l = i then δ else 0)
  beta_symm k l := by rw [D.beta_symm]; simp only [and_comm]; ring
  beta_diag k := by
    have h₁ : ¬(k = i ∧ k = j) := fun h => hij (h.1.symm.trans h.2)
    have h₂ : ¬(k = j ∧ k = i) := fun h => hij (h.2.symm.trans h.1)
    simp [h₁, h₂, D.beta_diag]
theorem addPair_objective {m : ℕ} (p : Fin m → ℝ) (D : Dual m)
    (i j : Fin m) (hij : i ≠ j) (δ : ℝ) :
    objective p (addPair D i j hij δ) = objective p D + δ * p i * p j := by
  unfold objective addPair
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring
theorem clipPair_feasible {m : ℕ} (D : Dual m) (hD : DualFeasible D)
    (hbeta : ∀ i j, D.beta i j ≤ 0) (i j : Fin m) (hij : i ≠ j) :
    DualFeasible (addPair D i j hij (-D.alpha i - D.beta i j)) := by
  intro X
  unfold quadratic
  rw [addPair_objective]
  by_cases hi : X i = true
  · by_cases hj : X j = true
    · have hdelete := hD (Function.update X i false)
      have hupdate : (fun k => bit (Function.update X i false k)) =
          Function.update (fun k => bit (X k)) i 0 := by
        funext k
        by_cases hk : k = i <;> simp [hk, bit, Function.update_of_ne]
      unfold quadratic at hdelete
      rw [hupdate, objective_update] at hdelete
      have hrow : (∑ k, D.beta i k * bit (X k)) ≤ D.beta i j := by
        have h : (∑ k, D.beta i k * bit (X k)) ≤
            ∑ k ∈ ({j} : Finset (Fin m)), D.beta i k * bit (X k) := by
          apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _)
          intro k _ _
          apply mul_nonpos_of_nonpos_of_nonneg (hbeta i k)
          cases X k <;> norm_num [bit]
        simpa [hj, bit] using h
      simp only [hi, hj, bit, ↓reduceIte] at *
      linarith
    · have hj' : X j = false := Bool.eq_false_iff.mpr hj
      simpa [hj', bit, quadratic] using hD X
  · have hi' : X i = false := Bool.eq_false_iff.mpr hi
    simpa [hi', bit, quadratic] using hD X
theorem optimal_pair_lower_bound {m : ℕ} (p : Fin m → ℝ) (D : Dual m)
    (hD : DualOptimal p D)
    (halpha : ∀ i, 0 ≤ D.alpha i) (hbeta : ∀ i j, D.beta i j ≤ 0)
    (i j : Fin m) (hi : 0 < p i) (hj : 0 < p j) : -D.alpha i ≤ D.beta i j := by
  by_cases hij : i = j
  · subst j
    simpa [D.beta_diag] using neg_nonpos.mpr (halpha i)
  · have h := hD.2 (addPair D i j hij (-D.alpha i - D.beta i j))
      (clipPair_feasible D hD.1 hbeta i j hij)
    rw [addPair_objective] at h
    have hprod := mul_pos hi hj
    nlinarith
def removeZeros {m : ℕ} (p : Fin m → ℝ) (D : Dual m) : Dual m where
  alpha i := if p i = 0 then 0 else D.alpha i
  beta i j := if p i = 0 ∨ p j = 0 then 0 else D.beta i j
  beta_symm i j := by simp only [or_comm, D.beta_symm i j]
  beta_diag i := by simp [D.beta_diag]
theorem removeZeros_objective {m : ℕ} (p : Fin m → ℝ) (D : Dual m)
    (q : Fin m → ℝ) :
    objective q (removeZeros p D) = objective (fun i => if p i = 0 then 0 else q i) D := by
  unfold objective removeZeros
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p i = 0 <;> simp [hi]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : p i = 0 <;> by_cases hj : p j = 0 <;> simp [hi, hj]
theorem removeZeros_feasible {m : ℕ} (p : Fin m → ℝ) (D : Dual m)
    (hD : DualFeasible D) : DualFeasible (removeZeros p D) := by
  intro X
  unfold quadratic
  rw [removeZeros_objective]
  convert hD (fun i => if p i = 0 then false else X i) using 1
  unfold quadratic
  congr 1
  funext i
  by_cases hi : p i = 0 <;> simp [hi, bit]
theorem removeZeros_at_target {m : ℕ} (p : Fin m → ℝ) (D : Dual m) :
    objective p (removeZeros p D) = objective p D := by
  rw [removeZeros_objective]
  congr 1
  funext i
  split_ifs with hi
  · exact hi.symm
  · rfl
theorem exists_bounded_optimal {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ D : Dual m, DualOptimal p D ∧ (∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1) ∧
      ∀ i j, -min (D.alpha i) (D.alpha j) ≤ D.beta i j ∧ D.beta i j ≤ 0 := by
  obtain ⟨w, hw, D, hD, heq, halpha, hbeta⟩ := exists_signed_primal_dual p hp
  refine ⟨removeZeros p D, ⟨removeZeros_feasible p D hD.1, ?_⟩, ?_, ?_⟩
  · intro E hE
    rw [removeZeros_at_target]
    exact hD.2 E hE
  · intro i
    by_cases hi : p i = 0 <;> simp [removeZeros, hi, halpha]
  · intro i j
    by_cases hi : p i = 0
    · simp only [removeZeros, hi, ↓reduceIte, true_or]
      have hjalpha : 0 ≤ if p j = 0 then 0 else D.alpha j := by
        split_ifs
        · exact le_rfl
        · exact (halpha j).1
      rw [min_eq_left hjalpha]
      norm_num
    · by_cases hj : p j = 0
      · simp only [removeZeros, hj, hi, ↓reduceIte, or_true]
        rw [min_eq_right (halpha i).1]
        norm_num
      · have hi' : 0 < p i := lt_of_le_of_ne (hp i).1 (Ne.symm hi)
        have hj' : 0 < p j := lt_of_le_of_ne (hp j).1 (Ne.symm hj)
        have h₁ := optimal_pair_lower_bound p D hD (fun k => (halpha k).1) hbeta i j hi' hj'
        have h₂ := optimal_pair_lower_bound p D hD (fun k => (halpha k).1) hbeta j i hj' hi'
        rw [D.beta_symm j i] at h₂
        simp only [removeZeros, hi, hj, ↓reduceIte, or_self]
        refine ⟨?_, hbeta i j⟩
        rcases le_total (D.alpha i) (D.alpha j) with h | h
        · simpa [min_eq_left h] using h₁
        · simpa [min_eq_right h] using h₂
theorem optimal_objective_eq_value {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (D : Dual m) (hD : DualOptimal p D) :
    objective p D = value p := by
  obtain ⟨w, hw, hwvalue, E, hE, hEvalue, hsigns⟩ := value_attained p hp
  rw [← hEvalue]
  exact le_antisymm (hE.2 D hD.1) (hD.2 E hE.1)
end Erdos1017.Selector
end
end
-- SelectorCollision
section
noncomputable section
namespace Erdos1017.Selector.Collision
open scoped BigOperators
variable {m : ℕ} {Ω : Type*} [Fintype Ω]
def support (N : Fin m → ℕ) : Selection m := fun i => decide (0 < N i)
theorem bit_support_le (N : Fin m → ℕ) (i : Fin m) : bit (support N i) ≤ (N i : ℝ) := by
  by_cases hi : N i = 0
  · simp [support, bit, hi]
  · have hpos : 0 < N i := Nat.pos_of_ne_zero hi
    have hreal : (1 : ℝ) ≤ N i := by exact_mod_cast hpos
    simpa [support, bit, hpos] using hreal
theorem bit_support_nonneg (N : Fin m → ℕ) (i : Fin m) : 0 ≤ bit (support N i) := by
  unfold support bit
  split_ifs <;> norm_num
theorem duplicate_bound (n : ℕ) :
    (n : ℝ) - bit (decide (0 < n)) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases n with _ | n
  · norm_num [bit]
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [Nat.zero_lt_succ, decide_true, bit, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    nlinarith [sq_nonneg (n : ℝ), show (n : ℝ) ≤ (n : ℝ) ^ 2 from by
      rcases n with _ | n
      · norm_num
      · have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        push_cast
        nlinarith]
def collapseWeight (μ : Ω → ℝ) (N : Ω → Fin m → ℕ) (X : Selection m) : ℝ :=
  if X = (fun _ => false) then 0 else ∑ ω, if support (N ω) = X then μ ω else 0
theorem collapseWeight_nonneg (μ : Ω → ℝ) (N : Ω → Fin m → ℕ)
    (hμ : ∀ ω, 0 ≤ μ ω) (X : Selection m) : 0 ≤ collapseWeight μ N X := by
  unfold collapseWeight
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp_all)
theorem collapseWeight_expectation (μ : Ω → ℝ) (N : Ω → Fin m → ℕ)
    (h : Selection m → ℝ) (hzero : h (fun _ => false) = 0) :
    (∑ X, collapseWeight μ N X * h X) = ∑ ω, μ ω * h (support (N ω)) := by
  have hterm (X : Selection m) : collapseWeight μ N X * h X =
      (∑ ω, if support (N ω) = X then μ ω else 0) * h X := by
    by_cases hX : X = (fun _ => false)
    · simp [collapseWeight, hX, hzero]
    · simp [collapseWeight, hX]
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp [ite_mul, Finset.sum_ite_eq]
theorem collapseWeight_cost_le (μ : Ω → ℝ) (N : Ω → Fin m → ℕ)
    (hμ : ∀ ω, 0 ≤ μ ω) : cost (collapseWeight μ N) ≤ ∑ ω, μ ω := by
  have hterm (X : Selection m) : collapseWeight μ N X ≤
      ∑ ω, if support (N ω) = X then μ ω else 0 := by
    unfold collapseWeight
    split_ifs
    · exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp_all)
    · exact le_rfl
  calc
    cost (collapseWeight μ N) ≤ ∑ X : Selection m, ∑ ω, if support (N ω) = X then μ ω else 0 :=
      Finset.sum_le_sum (fun X _ => hterm X)
    _ = ∑ ω, μ ω := by rw [Finset.sum_comm]; simp
def singletonWeight (δ : Fin m → ℝ) (X : Selection m) : ℝ :=
  ∑ i, if X = (fun k => decide (k = i)) then δ i else 0
theorem singletonWeight_expectation (δ : Fin m → ℝ) (h : Selection m → ℝ) :
    (∑ X, singletonWeight δ X * h X) = ∑ i, δ i * h (fun k => decide (k = i)) := by
  simp_rw [singletonWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]
theorem singletonWeight_first (δ : Fin m → ℝ) (i : Fin m) :
    (∑ X, singletonWeight δ X * bit (X i)) = δ i := by
  rw [singletonWeight_expectation]
  simp [bit, mul_ite]
theorem singletonWeight_pair (δ : Fin m → ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∑ X, singletonWeight δ X * (bit (X i) * bit (X j))) = 0 := by
  rw [singletonWeight_expectation]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i = k
  · subst k
    simp [bit, Ne.symm hij]
  · simp [bit, hik]
theorem singletonWeight_cost (δ : Fin m → ℝ) : cost (singletonWeight δ) = ∑ i, δ i := by
  have h := singletonWeight_expectation δ (fun _ => 1)
  simpa only [cost, mul_one] using h
theorem repair_count_law (p : Fin m → ℝ) (μ : Ω → ℝ) (N : Ω → Fin m → ℕ)
    (hμ : ∀ ω, 0 ≤ μ ω)
    (hfirst : ∀ i, ∑ ω, μ ω * (N ω i : ℝ) = p i)
    (hpair : ∀ i j, i ≠ j → ∑ ω, μ ω * ((N ω i : ℝ) * (N ω j : ℝ)) = p i * p j)
    (hdiag : ∀ i, ∑ ω, μ ω * ((N ω i : ℝ) * ((N ω i : ℝ) - 1)) = p i ^ 2) :
    ∃ w : Selection m → ℝ, RelaxedPrimalFeasible p w ∧
      cost w ≤ (∑ ω, μ ω) + (∑ i, p i ^ 2) / 2 := by
  let δ : Fin m → ℝ := fun i => p i - ∑ ω, μ ω * bit (support (N ω) i)
  have hδ : ∀ i, 0 ≤ δ i := by
    intro i
    apply sub_nonneg.mpr
    rw [← hfirst i]
    apply Finset.sum_le_sum
    intro ω _
    exact mul_le_mul_of_nonneg_left (bit_support_le (N ω) i) (hμ ω)
  let w : Selection m → ℝ := fun X => collapseWeight μ N X + singletonWeight δ X
  have hzero (i : Fin m) : (fun _ : Fin m => false) ≠ (fun k => decide (k = i)) := by
    intro h
    have hi := congrFun h i
    simp at hi
  refine ⟨w, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro X
    apply add_nonneg (collapseWeight_nonneg μ N hμ X)
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp_all)
  · simp [w, collapseWeight, singletonWeight, hzero]
  · intro i
    change p i ≤ ∑ X, (collapseWeight μ N X + singletonWeight δ X) * bit (X i)
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [collapseWeight_expectation μ N (fun X => bit (X i)) (by simp [bit]), singletonWeight_first]
    dsimp [δ]
    linarith
  · intro i j hij
    change (∑ X, (collapseWeight μ N X + singletonWeight δ X) * (bit (X i) * bit (X j))) ≤ p i * p j
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [singletonWeight_pair δ i j hij, add_zero,
      collapseWeight_expectation μ N (fun X => bit (X i) * bit (X j)) (by simp [bit]), ← hpair i j hij]
    apply Finset.sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (hμ ω)
    exact mul_le_mul (bit_support_le (N ω) i) (bit_support_le (N ω) j)
      (bit_support_nonneg (N ω) j) (Nat.cast_nonneg _)
  · have hδbound : ∀ i, δ i ≤ p i ^ 2 / 2 := by
      intro i
      calc
        δ i = ∑ ω, μ ω * ((N ω i : ℝ) - bit (support (N ω) i)) := by
          dsimp [δ]
          rw [← hfirst i]
          simp [mul_sub, Finset.sum_sub_distrib]
        _ ≤ ∑ ω, μ ω * ((N ω i : ℝ) * ((N ω i : ℝ) - 1) / 2) := by
          apply Finset.sum_le_sum
          intro ω _
          exact mul_le_mul_of_nonneg_left (duplicate_bound (N ω i)) (hμ ω)
        _ = p i ^ 2 / 2 := by simp_rw [mul_div, ← Finset.sum_div]; rw [hdiag i]
    have hsumδ : (∑ i, δ i) ≤ (∑ i, p i ^ 2) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum (fun i _ => hδbound i)
    change (∑ X : Selection m, (collapseWeight μ N X + singletonWeight δ X)) ≤ _
    rw [Finset.sum_add_distrib]
    change cost (collapseWeight μ N) + cost (singletonWeight δ) ≤ _
    rw [singletonWeight_cost]
    exact add_le_add (collapseWeight_cost_le μ N hμ) hsumδ
def wordWeight (q : Fin m → ℝ) {k : ℕ} (v : Fin k → Fin m) : ℝ := ∏ t, q (v t)
def wordCount {k : ℕ} (v : Fin k → Fin m) (i : Fin m) : ℕ :=
  ∑ t, if v t = i then 1 else 0
theorem wordCount_cast {k : ℕ} (v : Fin k → Fin m) (i : Fin m) :
    (wordCount v i : ℝ) = ∑ t, bit (decide (v t = i)) := by
  simp [wordCount, bit]
theorem word_product_expectation {k : ℕ} (q : Fin m → ℝ) (h : Fin k → Fin m → ℝ) :
    (∑ v : Fin k → Fin m, wordWeight q v * ∏ t, h t (v t)) =
      ∏ t, ∑ i, q i * h t i := by
  simp only [wordWeight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (t : Fin k) (i : Fin m) => q i * h t i)).symm
theorem word_moment {k : ℕ} (q : Fin m → ℝ) (hq : ∑ i, q i = 1)
    (S : Finset (Fin k)) (label : Fin k → Fin m) :
    (∑ v : Fin k → Fin m, wordWeight q v * ∏ t ∈ S, bit (decide (v t = label t))) =
      ∏ t ∈ S, q (label t) := by
  have h := word_product_expectation q (fun t i => if t ∈ S then bit (decide (i = label t)) else 1)
  have hfactor (t : Fin k) :
      (∑ i, q i * (if t ∈ S then bit (decide (i = label t)) else 1)) =
        if t ∈ S then q (label t) else 1 := by
    by_cases ht : t ∈ S <;> simp [ht, bit, mul_ite, hq]
  simp only [hfactor] at h
  simpa only [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const_one, mul_one] using h
theorem wordWeight_total {k : ℕ} (q : Fin m → ℝ) (hq : ∑ i, q i = 1) :
    ∑ v : Fin k → Fin m, wordWeight q v = 1 := by
  have h := word_product_expectation q (fun (_ : Fin k) _ => 1)
  simpa [hq] using h
theorem word_position_first {k : ℕ} (q : Fin m → ℝ) (hq : ∑ i, q i = 1)
    (t : Fin k) (i : Fin m) :
    (∑ v : Fin k → Fin m, wordWeight q v * bit (decide (v t = i))) = q i := by
  simpa using word_moment q hq {t} (fun _ => i)
theorem word_position_pair {k : ℕ} (q : Fin m → ℝ) (hq : ∑ i, q i = 1)
    (t u : Fin k) (htu : t ≠ u) (i j : Fin m) :
    (∑ v : Fin k → Fin m, wordWeight q v *
      (bit (decide (v t = i)) * bit (decide (v u = j)))) = q i * q j := by
  simpa [htu, Ne.symm htu] using word_moment q hq {t, u} (fun x => if x = t then i else j)
theorem word_first_moment {k : ℕ} (q : Fin m → ℝ) (hq : ∑ i, q i = 1) (i : Fin m) :
    (∑ v : Fin k → Fin m, wordWeight q v * (wordCount v i : ℝ)) = (k : ℝ) * q i := by
  simp_rw [wordCount_cast, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [word_position_first q hq]
  simp
theorem word_position_product {k : ℕ} (q : Fin m → ℝ) (hq : ∑ i, q i = 1)
    (t u : Fin k) (i j : Fin m) :
    (∑ v : Fin k → Fin m, wordWeight q v *
      (bit (decide (v t = i)) * bit (decide (v u = j)))) =
      q i * q j + if u = t then (if i = j then q i else 0) - q i * q j else 0 := by
  by_cases htu : u = t
  · subst u
    have hbits (v : Fin k → Fin m) :
        bit (decide (v t = i)) * bit (decide (v t = j)) =
          if i = j then bit (decide (v t = i)) else 0 := by
      by_cases hij : i = j
      · subst j
        by_cases hv : v t = i <;> simp [hv, bit]
      · by_cases hv : v t = i
        · simp [hv, hij, bit]
        · simp [hv, hij, bit]
    simp_rw [hbits]
    by_cases hij : i = j
    · simp only [hij, ite_true]
      rw [word_position_first q hq]
      ring
    · simp [hij]
  · rw [word_position_pair q hq t u (Ne.symm htu)]
    simp [htu]
theorem word_second_moment {k : ℕ} (q : Fin m → ℝ) (hq : ∑ i, q i = 1) (i j : Fin m) :
    (∑ v : Fin k → Fin m, wordWeight q v * ((wordCount v i : ℝ) * (wordCount v j : ℝ))) =
      (k : ℝ) * ((k : ℝ) - 1) * (q i * q j) + if i = j then (k : ℝ) * q i else 0 := by
  have hexpand (v : Fin k → Fin m) :
      wordWeight q v * ((wordCount v i : ℝ) * (wordCount v j : ℝ)) =
        ∑ t : Fin k, ∑ u : Fin k, wordWeight q v *
          (bit (decide (v t = i)) * bit (decide (v u = j))) := by
    rw [wordCount_cast, wordCount_cast]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hinner (t : Fin k) :
      (∑ v : Fin k → Fin m, ∑ u : Fin k, wordWeight q v *
        (bit (decide (v t = i)) * bit (decide (v u = j)))) =
      (k : ℝ) * (q i * q j) + (if i = j then q i else 0) - q i * q j := by
    rw [Finset.sum_comm]
    simp_rw [word_position_product q hq]
    simp [Finset.sum_add_distrib]
    ring
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] <;> ring
theorem word_pair_moment {k : ℕ} (q : Fin m → ℝ) (hq : ∑ i, q i = 1)
    (i j : Fin m) (hij : i ≠ j) :
    (∑ v : Fin k → Fin m, wordWeight q v * ((wordCount v i : ℝ) * (wordCount v j : ℝ))) =
      (k : ℝ) * ((k : ℝ) - 1) * (q i * q j) := by
  simpa only [hij, ite_false, add_zero] using word_second_moment q hq i j
theorem word_factorial_moment {k : ℕ} (q : Fin m → ℝ) (hq : ∑ i, q i = 1) (i : Fin m) :
    (∑ v : Fin k → Fin m, wordWeight q v * ((wordCount v i : ℝ) * ((wordCount v i : ℝ) - 1))) =
      (k : ℝ) * ((k : ℝ) - 1) * q i ^ 2 := by
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [word_second_moment q hq, word_first_moment q hq]
  simp only [ite_true]
  ring
def drawIndex (T : ℝ) : ℕ := max 1 ⌈T⌉₊
def collisionCurve (T : ℝ) : ℝ :=
  if T = 0 then 0 else
    let j : ℝ := drawIndex T
    (2 * j * T - T ^ 2) / (j * (j + 1))
def lowerCountMass (j : ℕ) (T : ℝ) : ℝ := T * ((j : ℝ) - T) / j
def upperCountMass (j : ℕ) (T : ℝ) : ℝ := T * (T - (j : ℝ) + 1) / ((j : ℝ) + 1)
theorem drawIndex_bounds {T : ℝ} (hT : 0 < T) :
    0 < drawIndex T ∧ (drawIndex T : ℝ) - 1 ≤ T ∧ T ≤ drawIndex T := by
  have hj : 1 ≤ ⌈T⌉₊ := Nat.one_le_ceil_iff.mpr hT
  have heq : drawIndex T = ⌈T⌉₊ := max_eq_right hj
  rw [heq]
  exact ⟨by omega, by linarith [Nat.ceil_lt_add_one hT.le], Nat.le_ceil T⟩
theorem countMass_nonneg {j : ℕ} {T : ℝ} (hj : 0 < j)
    (hT : 0 ≤ T) (hlo : (j : ℝ) - 1 ≤ T) (hhi : T ≤ j) :
    0 ≤ lowerCountMass j T ∧ 0 ≤ upperCountMass j T := by
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  unfold lowerCountMass upperCountMass
  constructor <;> apply div_nonneg
  · exact mul_nonneg hT (sub_nonneg.mpr hhi)
  · exact hj'.le
  · exact mul_nonneg hT (by linarith)
  · positivity
theorem countMass_total (j : ℕ) (hj : 0 < j) (T : ℝ) :
    lowerCountMass j T + upperCountMass j T =
      (2 * (j : ℝ) * T - T ^ 2) / ((j : ℝ) * ((j : ℝ) + 1)) := by
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  unfold lowerCountMass upperCountMass
  field_simp
  ring
theorem countMass_total_le_one (j : ℕ) (hj : 0 < j) (T : ℝ) :
    lowerCountMass j T + upperCountMass j T ≤ 1 := by
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  rw [countMass_total j hj T]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (T - (j : ℝ))]
theorem countMass_mean (j : ℕ) (hj : 0 < j) (T : ℝ) :
    lowerCountMass j T * (j : ℝ) + upperCountMass j T * ((j : ℝ) + 1) = T := by
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  unfold lowerCountMass upperCountMass
  field_simp
  ring
theorem countMass_factorial (j : ℕ) (hj : 0 < j) (T : ℝ) :
    lowerCountMass j T * ((j : ℝ) * ((j : ℝ) - 1)) +
      upperCountMass j T * (((j : ℝ) + 1) * (j : ℝ)) = T ^ 2 := by
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  unfold lowerCountMass upperCountMass
  field_simp
  ring
abbrev DrawWords (m j : ℕ) := (Fin j → Fin m) ⊕ (Fin (j + 1) → Fin m)
def mixtureWeight (q : Fin m → ℝ) (j : ℕ) (T : ℝ) : DrawWords m j → ℝ :=
  Sum.elim (fun v => lowerCountMass j T * wordWeight q v)
    (fun v => upperCountMass j T * wordWeight q v)
def mixtureCount (j : ℕ) : DrawWords m j → Fin m → ℕ := Sum.elim wordCount wordCount
theorem mixture_total (q : Fin m → ℝ) (hq : ∑ i, q i = 1) (j : ℕ) (T : ℝ) :
    (∑ ω, mixtureWeight q j T ω) = lowerCountMass j T + upperCountMass j T := by
  simp only [Fintype.sum_sum_type, mixtureWeight, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
  rw [wordWeight_total q hq, wordWeight_total q hq]
  ring
theorem mixture_first (q : Fin m → ℝ) (hq : ∑ i, q i = 1) (j : ℕ) (hj : 0 < j) (T : ℝ)
    (i : Fin m) :
    (∑ ω, mixtureWeight q j T ω * (mixtureCount j ω i : ℝ)) = T * q i := by
  simp only [Fintype.sum_sum_type, mixtureWeight, mixtureCount, Sum.elim_inl, Sum.elim_inr,
    mul_assoc, ← Finset.mul_sum]
  rw [word_first_moment q hq, word_first_moment q hq]
  push_cast
  have h := countMass_mean j hj T
  nlinarith [congrArg (fun x => x * q i) h]
theorem mixture_pair (q : Fin m → ℝ) (hq : ∑ i, q i = 1) (j : ℕ) (hj : 0 < j) (T : ℝ)
    (i l : Fin m) (hil : i ≠ l) :
    (∑ ω, mixtureWeight q j T ω * ((mixtureCount j ω i : ℝ) * (mixtureCount j ω l : ℝ))) =
      T ^ 2 * (q i * q l) := by
  simp only [Fintype.sum_sum_type, mixtureWeight, mixtureCount, Sum.elim_inl, Sum.elim_inr,
    mul_assoc, ← Finset.mul_sum]
  rw [word_pair_moment q hq i l hil, word_pair_moment q hq i l hil]
  push_cast
  have h := countMass_factorial j hj T
  nlinarith [congrArg (fun x => x * (q i * q l)) h]
theorem mixture_factorial (q : Fin m → ℝ) (hq : ∑ i, q i = 1) (j : ℕ) (hj : 0 < j) (T : ℝ)
    (i : Fin m) :
    (∑ ω, mixtureWeight q j T ω * ((mixtureCount j ω i : ℝ) * ((mixtureCount j ω i : ℝ) - 1))) =
      T ^ 2 * q i ^ 2 := by
  simp only [Fintype.sum_sum_type, mixtureWeight, mixtureCount, Sum.elim_inl, Sum.elim_inr,
    mul_assoc, ← Finset.mul_sum]
  rw [word_factorial_moment q hq, word_factorial_moment q hq]
  push_cast
  have h := countMass_factorial j hj T
  nlinarith [congrArg (fun x => x * q i ^ 2) h]
theorem exists_relaxed_collision_bound (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ w : Selection m → ℝ, RelaxedPrimalFeasible p w ∧
      cost w ≤ collisionCurve (∑ i, p i) + (∑ i, p i ^ 2) / 2 := by
  let T : ℝ := ∑ i, p i
  have hTnonneg : 0 ≤ T := Finset.sum_nonneg (fun i _ => hp i)
  by_cases hTzero : T = 0
  · have hpzero : ∀ i, p i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => hp i)).mp hTzero
      exact fun i => h i (Finset.mem_univ i)
    refine ⟨0, ?_, ?_⟩
    · simp [RelaxedPrimalFeasible, hpzero]
    · simp [cost, hpzero, collisionCurve]
  · have hT : 0 < T := lt_of_le_of_ne hTnonneg (Ne.symm hTzero)
    let j := drawIndex T
    have hj := drawIndex_bounds hT
    let q : Fin m → ℝ := fun i => p i / T
    have hq : ∑ i, q i = 1 := by
      dsimp [q]
      rw [← Finset.sum_div]
      exact div_self hTzero
    have hmass := countMass_nonneg hj.1 hT.le hj.2.1 hj.2.2
    have hμ : ∀ ω : DrawWords m j, 0 ≤ mixtureWeight q j T ω := by
      intro ω
      cases ω with
      | inl v =>
        apply mul_nonneg hmass.1
        exact Finset.prod_nonneg (fun t _ => div_nonneg (hp (v t)) hT.le)
      | inr v =>
        apply mul_nonneg hmass.2
        exact Finset.prod_nonneg (fun t _ => div_nonneg (hp (v t)) hT.le)
    have hfirst : ∀ i, ∑ ω : DrawWords m j,
        mixtureWeight q j T ω * (mixtureCount j ω i : ℝ) = p i := by
      intro i
      rw [mixture_first q hq j hj.1 T i]
      dsimp [q]
      field_simp
    have hpair : ∀ i l, i ≠ l → ∑ ω : DrawWords m j,
        mixtureWeight q j T ω * ((mixtureCount j ω i : ℝ) * (mixtureCount j ω l : ℝ)) = p i * p l := by
      intro i l hil
      rw [mixture_pair q hq j hj.1 T i l hil]
      dsimp [q]
      field_simp
    have hdiag : ∀ i, ∑ ω : DrawWords m j,
        mixtureWeight q j T ω * ((mixtureCount j ω i : ℝ) * ((mixtureCount j ω i : ℝ) - 1)) = p i ^ 2 := by
      intro i
      rw [mixture_factorial q hq j hj.1 T i]
      dsimp [q]
      field_simp
    obtain ⟨w, hw, hcost⟩ := repair_count_law p (mixtureWeight q j T) (mixtureCount j) hμ hfirst hpair hdiag
    refine ⟨w, hw, ?_⟩
    rw [mixture_total q hq j T, countMass_total j hj.1 T] at hcost
    change cost w ≤ collisionCurve T + (∑ i, p i ^ 2) / 2
    rw [collisionCurve, ite_eq_right hTzero]
    exact hcost
theorem value_le_collision_bound (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    value p ≤ min 1 (collisionCurve (∑ i, p i) + (∑ i, p i ^ 2) / 2) := by
  obtain ⟨w, hw, hcost⟩ := exists_relaxed_collision_bound p (fun i => (hp i).1)
  exact le_min (value_le_one p hp) ((value_le_relaxed_cost p hp w hw).trans hcost)
end Erdos1017.Selector.Collision
end
end
-- DustAveraging
section
noncomputable section
namespace Erdos1017.Selector
open scoped BigOperators
theorem objective_add {m : ℕ} (D : Dual m) (u v : Fin m → ℝ) :
    objective (fun i => u i + v i) D = objective u D + objective v D +
      ∑ i, ∑ j, D.beta i j * (u i * v j) := by
  unfold objective
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  have hcross : (∑ i, ∑ j, D.beta i j * (v i * u j)) =
      ∑ i, ∑ j, D.beta i j * (u i * v j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [D.beta_symm]
    ring
  rw [hcross]
  ring
theorem repeatedCharge_add {m : ℕ} (D : Dual m) (b n : Fin m → ℕ) :
    repeatedCharge D (fun i => b i + n i) = repeatedCharge D b + repeatedCharge D n +
      (∑ i, ∑ j, D.beta i j * ((b i : ℝ) * n j)) -
      ∑ i, D.alpha i * (b i : ℝ) * n i := by
  have hself (i : Fin m) :
      D.alpha i * ((b i : ℝ) + n i) * ((b i : ℝ) + n i - 1) / 2 =
      D.alpha i * (b i : ℝ) * ((b i : ℝ) - 1) / 2 +
      D.alpha i * (n i : ℝ) * ((n i : ℝ) - 1) / 2 +
      D.alpha i * (b i : ℝ) * n i := by ring
  unfold repeatedCharge
  simp only [Nat.cast_add, objective_add, hself, Finset.sum_add_distrib]
  ring
def dustLinear {m : ℕ} (D : Dual m) (q : Fin m → ℝ) : ℝ := ∑ i, D.alpha i * q i
def dustPenalty {m : ℕ} (D : Dual m) (q : Fin m → ℝ) : ℝ :=
  (∑ i, D.alpha i * q i ^ 2) - ∑ i, ∑ j, D.beta i j * (q i * q j)
theorem word_repeatedCharge_expectation {m k : ℕ} (D : Dual m) (q : Fin m → ℝ)
    (hq : ∑ i, q i = 1) :
    (∑ v : Fin k → Fin m, Collision.wordWeight q v * repeatedCharge D (Collision.wordCount v)) =
      (k : ℝ) * dustLinear D q - (k : ℝ) * (k - 1) * dustPenalty D q / 2 := by
  have hfirst (i : Fin m) :
      (∑ v : Fin k → Fin m, Collision.wordWeight q v *
        (D.alpha i * (Collision.wordCount v i : ℝ))) = D.alpha i * ((k : ℝ) * q i) := by
    simp_rw [mul_left_comm _ (D.alpha i), ← Finset.mul_sum]
    rw [Collision.word_first_moment q hq]
  have hpair (i j : Fin m) :
      (∑ v : Fin k → Fin m, Collision.wordWeight q v *
        (D.beta i j * ((Collision.wordCount v i : ℝ) * Collision.wordCount v j))) =
      D.beta i j * ((k : ℝ) * (k - 1) * q i * q j) := by
    by_cases hij : i = j
    · subst j
      simp [D.beta_diag]
    · simp_rw [mul_left_comm _ (D.beta i j), ← Finset.mul_sum]
      rw [Collision.word_pair_moment q hq i j hij]
      ring
  have hself (i : Fin m) :
      (∑ v : Fin k → Fin m, Collision.wordWeight q v *
        (D.alpha i * (Collision.wordCount v i : ℝ) * ((Collision.wordCount v i : ℝ) - 1) / 2)) =
      D.alpha i * ((k : ℝ) * (k - 1) * q i ^ 2) / 2 := by
    have hterm (v : Fin k → Fin m) : Collision.wordWeight q v *
        (D.alpha i * (Collision.wordCount v i : ℝ) * ((Collision.wordCount v i : ℝ) - 1) / 2) =
        D.alpha i / 2 * (Collision.wordWeight q v *
          ((Collision.wordCount v i : ℝ) * ((Collision.wordCount v i : ℝ) - 1))) := by ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Collision.word_factorial_moment q hq i]
    ring
  have hexpand (v : Fin k → Fin m) :
      Collision.wordWeight q v * repeatedCharge D (Collision.wordCount v) =
      (∑ i, Collision.wordWeight q v * (D.alpha i * (Collision.wordCount v i : ℝ))) +
      (∑ i, ∑ j, Collision.wordWeight q v *
        (D.beta i j * ((Collision.wordCount v i : ℝ) * Collision.wordCount v j))) / 2 -
      ∑ i, Collision.wordWeight q v *
        (D.alpha i * (Collision.wordCount v i : ℝ) * ((Collision.wordCount v i : ℝ) - 1) / 2) := by
    unfold repeatedCharge objective
    rw [mul_sub, mul_add, mul_div]
    simp only [Finset.mul_sum]
  have hlinear : (∑ v : Fin k → Fin m, ∑ i, Collision.wordWeight q v *
      (D.alpha i * (Collision.wordCount v i : ℝ))) =
      (k : ℝ) * dustLinear D q := by
    rw [Finset.sum_comm]
    simp_rw [hfirst]
    unfold dustLinear
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hpairs : (∑ v : Fin k → Fin m, ∑ i, ∑ j, Collision.wordWeight q v *
      (D.beta i j * ((Collision.wordCount v i : ℝ) * Collision.wordCount v j))) =
      (k : ℝ) * (k - 1) * ∑ i, ∑ j, D.beta i j * (q i * q j) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [hpair]
    ring
  have hselves : (∑ v : Fin k → Fin m, ∑ i, Collision.wordWeight q v *
      (D.alpha i * (Collision.wordCount v i : ℝ) * ((Collision.wordCount v i : ℝ) - 1) / 2)) =
      (k : ℝ) * (k - 1) * (∑ i, D.alpha i * q i ^ 2) / 2 := by
    rw [Finset.sum_comm]
    simp_rw [hself]
    simp only [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [hexpand]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    hlinear, hpairs, hselves]
  unfold dustPenalty
  ring
theorem word_addedCharge_expectation {m k : ℕ} (D : Dual m) (q : Fin m → ℝ)
    (hq : ∑ i, q i = 1) (b : Fin m → ℕ) :
    (∑ v : Fin k → Fin m, Collision.wordWeight q v *
      repeatedCharge D (fun i => b i + Collision.wordCount v i)) =
      repeatedCharge D b + (k : ℝ) * dustLinear D q +
        (k : ℝ) * (∑ i, ∑ j, D.beta i j * ((b i : ℝ) * q j)) -
        (k : ℝ) * (∑ i, D.alpha i * (b i : ℝ) * q i) -
        (k : ℝ) * (k - 1) * dustPenalty D q / 2 := by
  have hcross : (∑ v : Fin k → Fin m, Collision.wordWeight q v *
      (∑ i, ∑ j, D.beta i j * ((b i : ℝ) * Collision.wordCount v j))) =
      (k : ℝ) * ∑ i, ∑ j, D.beta i j * ((b i : ℝ) * q j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have ht (v : Fin k → Fin m) : Collision.wordWeight q v *
        (D.beta i j * ((b i : ℝ) * Collision.wordCount v j)) =
        (D.beta i j * (b i : ℝ)) * (Collision.wordWeight q v * (Collision.wordCount v j : ℝ)) := by ring
    simp_rw [ht, ← Finset.mul_sum]
    rw [Collision.word_first_moment q hq]
    ring
  have hself : (∑ v : Fin k → Fin m, Collision.wordWeight q v *
      (∑ i, D.alpha i * (b i : ℝ) * Collision.wordCount v i)) =
      (k : ℝ) * ∑ i, D.alpha i * (b i : ℝ) * q i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have ht (v : Fin k → Fin m) : Collision.wordWeight q v *
        (D.alpha i * (b i : ℝ) * Collision.wordCount v i) =
        (D.alpha i * (b i : ℝ)) * (Collision.wordWeight q v * (Collision.wordCount v i : ℝ)) := by ring
    simp_rw [ht, ← Finset.mul_sum]
    rw [Collision.word_first_moment q hq]
    ring
  simp_rw [repeatedCharge_add]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, Collision.wordWeight_total q hq, one_mul,
    word_repeatedCharge_expectation D q hq, hcross, hself]
  ring
theorem averaged_count_le_one {m : ℕ} (D : Dual m) (hD : DualFeasible D)
    (halpha : ∀ i, 0 ≤ D.alpha i) (hbeta : ∀ i j, D.beta i j ≤ 0)
    (q : Fin m → ℝ) (hq₀ : ∀ i, 0 ≤ q i) (hq : ∑ i, q i = 1)
    (b : Fin m → ℕ) (k : ℕ) :
    repeatedCharge D b + (k : ℝ) * dustLinear D q +
        (k : ℝ) * (∑ i, ∑ j, D.beta i j * ((b i : ℝ) * q j)) -
        (k : ℝ) * (∑ i, D.alpha i * (b i : ℝ) * q i) -
        (k : ℝ) * (k - 1) * dustPenalty D q / 2 ≤ 1 := by
  rw [← word_addedCharge_expectation D q hq b, ← Collision.wordWeight_total (k := k) q hq]
  apply Finset.sum_le_sum
  intro v _
  have hw : 0 ≤ Collision.wordWeight q v :=
    Finset.prod_nonneg (fun t _ => hq₀ (v t))
  simpa using mul_le_mul_of_nonneg_left
    (repeatedCharge_le_one D hD halpha hbeta (fun i => b i + Collision.wordCount v i)) hw
def averagedValue {m : ℕ} (D : Dual m) (p q : Fin m → ℝ) (s : ℝ) : ℝ :=
  objective p D + s * (dustLinear D q + ∑ i, ∑ j, D.beta i j * (p i * q j)) -
    s ^ 2 * dustPenalty D q / 2
theorem averaging_loss {m : ℕ} (D : Dual m) (p q : Fin m → ℝ) (s : ℝ) :
    objective (fun i => p i + s * q i) D - averagedValue D p q s =
      s ^ 2 * (∑ i, D.alpha i * q i ^ 2) / 2 := by
  rw [objective_add]
  have hscale : objective (fun i => s * q i) D =
      s * dustLinear D q + s ^ 2 * (∑ i, ∑ j, D.beta i j * (q i * q j)) / 2 := by
    unfold objective dustLinear
    simp only [Finset.mul_sum, Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => by ring)
    · apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun j _ => by ring)
  have hcross : (∑ i, ∑ j, D.beta i j * (p i * (s * q j))) =
      s * ∑ i, ∑ j, D.beta i j * (p i * q j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hscale, hcross]
  unfold averagedValue dustPenalty
  ring
theorem averaging_loss_bound {m : ℕ} (D : Dual m) (p q : Fin m → ℝ) (s η : ℝ)
    (halpha : ∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1)
    (hq₀ : ∀ i, 0 ≤ q i) (hqη : ∀ i, q i ≤ η) (hq : ∑ i, q i = 1) :
    0 ≤ objective (fun i => p i + s * q i) D - averagedValue D p q s ∧
      objective (fun i => p i + s * q i) D - averagedValue D p q s ≤ s ^ 2 * η / 2 := by
  rw [averaging_loss]
  have hnonneg : 0 ≤ ∑ i, D.alpha i * q i ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (halpha i).1 (sq_nonneg _))
  have hbound : (∑ i, D.alpha i * q i ^ 2) ≤ η := by
    calc
      (∑ i, D.alpha i * q i ^ 2) ≤ ∑ i, η * q i := by
        apply Finset.sum_le_sum
        intro i _
        calc
          D.alpha i * q i ^ 2 ≤ q i ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (halpha i).2
          _ ≤ η * q i := by nlinarith [mul_le_mul_of_nonneg_right (hqη i) (hq₀ i)]
      _ = η := by rw [← Finset.mul_sum, hq, mul_one]
  constructor
  · positivity
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (sq_nonneg s)) (by norm_num)
def uniformCellWeights {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ S then 1 / (S.card : ℝ) else 0
theorem uniformCellWeights_nonneg {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    0 ≤ uniformCellWeights S i := by
  unfold uniformCellWeights
  split_ifs <;> positivity
theorem uniformCellWeights_le {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    uniformCellWeights S i ≤ 1 / (S.card : ℝ) := by
  unfold uniformCellWeights
  split_ifs
  · exact le_rfl
  · positivity
theorem uniformCellWeights_total {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty) :
    ∑ i, uniformCellWeights S i = 1 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  simp [uniformCellWeights, hc]
theorem uniform_cells_averaging {m : ℕ} (D : Dual m) (hD : DualFeasible D)
    (halpha : ∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1) (hbeta : ∀ i j, D.beta i j ≤ 0)
    (S : Finset (Fin m)) (hS : S.Nonempty) (p : Fin m → ℝ) (s : ℝ) :
    (∀ (b : Fin m → ℕ), (∀ i ∈ S, b i = 0) → ∀ k : ℕ,
      repeatedCharge D b + (k : ℝ) * dustLinear D (uniformCellWeights S) +
        (k : ℝ) * (∑ i, ∑ j, D.beta i j * ((b i : ℝ) * uniformCellWeights S j)) -
        (k : ℝ) * (k - 1) * dustPenalty D (uniformCellWeights S) / 2 ≤ 1) ∧
    (0 ≤ objective (fun i => p i + s * uniformCellWeights S i) D -
      averagedValue D p (uniformCellWeights S) s) ∧
    (objective (fun i => p i + s * uniformCellWeights S i) D -
      averagedValue D p (uniformCellWeights S) s ≤ s ^ 2 / (2 * (S.card : ℝ))) := by
  have hq := uniformCellWeights_total S hS
  have hloss := averaging_loss_bound D p (uniformCellWeights S) s (1 / (S.card : ℝ))
    halpha (uniformCellWeights_nonneg S) (uniformCellWeights_le S) hq
  refine ⟨?_, hloss.1, ?_⟩
  · intro b hb k
    have hzero : (∑ i, D.alpha i * (b i : ℝ) * uniformCellWeights S i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ S
      · simp [hb i hi]
      · simp [uniformCellWeights, hi]
    have h := averaged_count_le_one D hD (fun i => (halpha i).1) hbeta
      (uniformCellWeights S) (uniformCellWeights_nonneg S) hq b k
    simpa only [hzero, mul_zero, sub_zero] using h
  · convert hloss.2 using 1; ring
theorem dustPenalty_pair_average {m : ℕ} (D : Dual m) (q : Fin m → ℝ) :
    dustPenalty D q = ∑ i, ∑ j,
      (if i = j then D.alpha i else -D.beta i j) * (q i * q j) := by
  have hterm (i j : Fin m) :
      (if i = j then D.alpha i else -D.beta i j) * (q i * q j) =
      -D.beta i j * (q i * q j) + if j = i then D.alpha i * q i ^ 2 else 0 := by
    by_cases hij : i = j
    · subst j
      simp [D.beta_diag, pow_two]
    · simp [hij, Ne.symm hij]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    neg_mul, Finset.sum_neg_distrib]
  unfold dustPenalty
  ring
theorem dust_coefficients_bounded {m : ℕ} (D : Dual m) (q : Fin m → ℝ)
    (halpha : ∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1)
    (hbeta : ∀ i j, -1 ≤ D.beta i j ∧ D.beta i j ≤ 0)
    (hq₀ : ∀ i, 0 ≤ q i) (hq : ∑ i, q i = 1) :
    (0 ≤ dustLinear D q ∧ dustLinear D q ≤ 1) ∧
      (0 ≤ dustPenalty D q ∧ dustPenalty D q ≤ 1) := by
  have hlinear₀ : 0 ≤ dustLinear D q :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (halpha i).1 (hq₀ i))
  have hlinear₁ : dustLinear D q ≤ 1 := by
    rw [dustLinear, ← hq]
    exact Finset.sum_le_sum (fun i _ => mul_le_of_le_one_left (hq₀ i) (halpha i).2)
  refine ⟨⟨hlinear₀, hlinear₁⟩, ?_⟩
  rw [dustPenalty_pair_average]
  have hcoeff (i j : Fin m) :
      0 ≤ (if i = j then D.alpha i else -D.beta i j) ∧
      (if i = j then D.alpha i else -D.beta i j) ≤ 1 := by
    split_ifs
    · exact halpha i
    · exact ⟨neg_nonneg.mpr (hbeta i j).2, by linarith [(hbeta i j).1]⟩
  constructor
  · exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (hcoeff i j).1 (mul_nonneg (hq₀ i) (hq₀ j))))
  · calc
      (∑ i, ∑ j, (if i = j then D.alpha i else -D.beta i j) * (q i * q j)) ≤
          ∑ i, ∑ j, q i * q j := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum (fun j _ =>
          mul_le_of_le_one_left (mul_nonneg (hq₀ i) (hq₀ j)) (hcoeff i j).2)
      _ = 1 := by simp_rw [← Finset.mul_sum, hq, mul_one]; exact hq
theorem exists_uniform_cell_witness {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty)
    (p : Fin m → ℝ) (s : ℝ)
    (hp : ∀ i, 0 ≤ p i + s * uniformCellWeights S i ∧
      p i + s * uniformCellWeights S i ≤ 1) :
    ∃ D : Dual m,
      (∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1) ∧
      (∀ i j, -min (D.alpha i) (D.alpha j) ≤ D.beta i j ∧ D.beta i j ≤ 0) ∧
      (∀ b : Fin m → ℕ, (∀ i ∈ S, b i = 0) → ∀ k : ℕ,
        repeatedCharge D b + (k : ℝ) * dustLinear D (uniformCellWeights S) +
          (k : ℝ) * (∑ i, ∑ j, D.beta i j * ((b i : ℝ) * uniformCellWeights S j)) -
          (k : ℝ) * (k - 1) * dustPenalty D (uniformCellWeights S) / 2 ≤ 1) ∧
      (0 ≤ dustLinear D (uniformCellWeights S) ∧ dustLinear D (uniformCellWeights S) ≤ 1) ∧
      (0 ≤ dustPenalty D (uniformCellWeights S) ∧ dustPenalty D (uniformCellWeights S) ≤ 1) ∧
      (0 ≤ value (fun i => p i + s * uniformCellWeights S i) -
        averagedValue D p (uniformCellWeights S) s) ∧
      (value (fun i => p i + s * uniformCellWeights S i) -
        averagedValue D p (uniformCellWeights S) s ≤ s ^ 2 / (2 * (S.card : ℝ))) := by
  obtain ⟨D, hD, halpha, hbeta⟩ := exists_bounded_optimal
    (fun i => p i + s * uniformCellWeights S i) hp
  have hb : ∀ i j, -1 ≤ D.beta i j ∧ D.beta i j ≤ 0 := by
    intro i j
    refine ⟨?_, (hbeta i j).2⟩
    have hmin : min (D.alpha i) (D.alpha j) ≤ 1 := (min_le_left _ _).trans (halpha i).2
    linarith [(hbeta i j).1]
  have havg := uniform_cells_averaging D hD.1 halpha (fun i j => (hbeta i j).2) S hS p s
  have hbox := dust_coefficients_bounded D (uniformCellWeights S) halpha hb
    (uniformCellWeights_nonneg S) (uniformCellWeights_total S hS)
  have hvalue := optimal_objective_eq_value (fun i => p i + s * uniformCellWeights S i) hp D hD
  rw [hvalue] at havg
  exact ⟨D, halpha, hbeta, havg.1, hbox.1, hbox.2, havg.2⟩
end Erdos1017.Selector
end
end
-- MultipartiteDust
section
noncomputable section
namespace Erdos1017.MultipartiteDust
open scoped BigOperators
open Set
abbrev Coordinate (m : ℕ) := Fin m ⊕ ((Fin m × Fin m) ⊕ (Fin m ⊕ Bool))
abbrev Coefficients (m : ℕ) := Coordinate m → ℝ
def head {m : ℕ} (D : Coefficients m) (i : Fin m) : ℝ := D (.inl i)
def pair {m : ℕ} (D : Coefficients m) (i j : Fin m) : ℝ := D (.inr (.inl (i, j)))
def incident {m : ℕ} (D : Coefficients m) (i : Fin m) : ℝ := D (.inr (.inr (.inl i)))
def linear {m : ℕ} (D : Coefficients m) : ℝ := D (.inr (.inr (.inr false)))
def penalty {m : ℕ} (D : Coefficients m) : ℝ := D (.inr (.inr (.inr true)))
def charge {m : ℕ} (D : Coefficients m) (X : Selector.Selection m) (k : ℕ) : ℝ :=
  (∑ i, head D i * Selector.bit (X i)) -
    (∑ i, ∑ j, pair D i j * (if i < j then 1 else 0) * Selector.bit (X i) * Selector.bit (X j)) +
    (k : ℝ) * (linear D - ∑ i, incident D i * Selector.bit (X i)) -
    penalty D * (k : ℝ) * ((k : ℝ) - 1) / 2
def feasible (m : ℕ) : Set (Coefficients m) :=
  Icc 0 1 ∩ {D | ∀ X k, charge D X k ≤ 1}
def objective {m : ℕ} (p : Fin m → ℝ) (s : ℝ) (D : Coefficients m) : ℝ :=
  (∑ i, head D i * p i) + linear D * s -
    (∑ i, ∑ j, pair D i j * (if i < j then 1 else 0) * p i * p j) -
    (∑ i, incident D i * p i * s) - penalty D * s ^ 2 / 2
theorem charge_continuous {m : ℕ} (X : Selector.Selection m) (k : ℕ) :
    Continuous (fun D : Coefficients m => charge D X k) := by
  unfold charge head pair incident linear penalty
  fun_prop
theorem objective_continuous {m : ℕ} (p : Fin m → ℝ) (s : ℝ) :
    Continuous (objective p s) := by
  unfold objective head pair incident linear penalty
  fun_prop
theorem feasible_isCompact (m : ℕ) : IsCompact (feasible m) := by
  apply isCompact_Icc.inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter (fun X => isClosed_iInter (fun k =>
    isClosed_le (charge_continuous X k) continuous_const))
theorem zero_mem_feasible (m : ℕ) : (0 : Coefficients m) ∈ feasible m := by
  constructor
  · constructor
    · exact le_rfl
    · intro i
      norm_num
  · intro X k
    simp [charge, head, pair, incident, linear, penalty]
theorem exists_optimal {m : ℕ} (p : Fin m → ℝ) (s : ℝ) :
    ∃ D ∈ feasible m, ∀ E ∈ feasible m, objective p s E ≤ objective p s D := by
  exact (feasible_isCompact m).exists_isMaxOn ⟨0, zero_mem_feasible m⟩
    (objective_continuous p s).continuousOn
def value {m : ℕ} (p : Fin m → ℝ) (s : ℝ) : ℝ :=
  sSup (objective p s '' feasible m)
theorem value_continuous (m : ℕ) :
    Continuous (fun z : (Fin m → ℝ) × ℝ => value z.1 z.2) := by
  apply (feasible_isCompact m).continuous_sSup
  unfold objective head pair incident linear penalty
  fun_prop
theorem exists_value_eq {m : ℕ} (p : Fin m → ℝ) (s : ℝ) :
    ∃ D ∈ feasible m, value p s = objective p s D := by
  obtain ⟨D, hD, heq, _⟩ := (feasible_isCompact m).exists_sSup_image_eq_and_ge
    ⟨0, zero_mem_feasible m⟩ (objective_continuous p s).continuousOn
  exact ⟨D, hD, heq⟩
end Erdos1017.MultipartiteDust
end
end
