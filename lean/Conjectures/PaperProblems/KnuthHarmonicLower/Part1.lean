import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Real

/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Han Wu.

The preference and algorithm definitions are adapted from Formal Conjectures.
Ported to the GoldBach task from the public Apache-2.0 repository
mimaowang/knuth-minimum-proposals commit f00b3fb59b8e13d7e2c57041714ca1a9ec58d154
(Palomar entry PALOMAR-2026-12-14-000077-v1), with the task statement bridge added.
-/



namespace StableMarriage

/-- Complete strict rankings on both sides of a market of size `n`.
Each permutation sends a candidate to a rank, with smaller ranks preferred. -/
structure Profile (n : ℕ) where
  /-- The rank that each man assigns to each woman. -/
  manRank : Fin n → Equiv.Perm (Fin n)
  /-- The rank that each woman assigns to each man. -/
  womanRank : Fin n → Equiv.Perm (Fin n)
  deriving Inhabited

/-- The number of proposals made by each applicant and the tentative holder
of each school seat after a sequence of proposals. -/
structure ProposalState (n : ℕ) where
  /-- Number of proposals already made by each man. -/
  next : Fin n → ℕ
  /-- Man whose proposal each woman currently holds. -/
  held : Fin n → Option (Fin n)

/-- One proposal, or no change if every man is matched or has exhausted his list. -/
def proposalStep {n : ℕ} (p : Profile n) (s : ProposalState n) : ProposalState n :=
  match (List.finRange n).find? (fun m ↦ s.next m < n ∧ ∀ w, s.held w ≠ some m) with
  | none => s
  | some m =>
    if h : s.next m < n then
      let w := (p.manRank m).symm ⟨s.next m, h⟩
      let accept := match s.held w with
        | none => true
        | some old => decide (p.womanRank w m < p.womanRank w old)
      ⟨Function.update s.next m (s.next m + 1),
        if accept then Function.update s.held w (some m) else s.held⟩
    else s

/-- The terminal state of men-proposing deferred acceptance, after $n^2$ possible proposals. -/
def deferredAcceptance {n : ℕ} (p : Profile n) : ProposalState n :=
  (proposalStep p)^[n * n] ⟨fun _ ↦ 0, fun _ ↦ none⟩

/-- The total number of proposals in men-proposing deferred acceptance. -/
def numProposals {n : ℕ} (p : Profile n) : ℕ :=
  ∑ m, (deferredAcceptance p).next m

end StableMarriage

namespace KnuthStableMarriage

/-- A fixed profile of women's rankings of men. -/
abbrev Priorities (n : ℕ) := Fin n → Equiv.Perm (Fin n)

/-- Expected number of proposals, averaging over the independent uniform rankings of all men. -/
noncomputable def expectedProposals {n : ℕ} (Q : Priorities n) : ℝ :=
  (∑ P : Priorities n, (StableMarriage.numProposals ⟨P, Q⟩ : ℝ)) /
    Fintype.card (Priorities n)

end KnuthStableMarriage

/- KnuthSigned -/
section KnuthSignedSource

open Finset Equiv Matrix
noncomputable section
open scoped Classical
namespace KnuthDA.Signed

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/- The matrix convention is transposed relative to the paper, so that the
   permutation chosen by det_apply' sends each student to the chosen row. -/
def revMat (h : ι → ι) (p : ι → Prop) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then 1 else if i = h j ∧ p j then t else 0

theorem revMat_nonneg (h : ι → ι) (p : ι → Prop) : 0 ≤ (revMat h p 1).det := by
  let f : ℝ → ℝ := fun t => (revMat h p t).det
  have hcont : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [revMat, Matrix.of_apply]
    split_ifs <;> first | exact continuous_const | exact continuous_id
  have zero : f 0 = 1 := by
    have hm : revMat h p 0 = 1 := by ext i j; simp [revMat, Matrix.one_apply]
    simp [f, hm]
  by_contra! hn
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' (zero_le_one : (0:ℝ) ≤ 1)
    hcont.continuousOn (show (0:ℝ) ∈ Set.Ioo (f 1) (f 0) from ⟨hn, by rw [zero]; exact zero_lt_one⟩)
  apply (show (revMat h p t).det ≠ 0 from ?_) he
  apply det_ne_zero_of_sum_col_lt_diag
  intro j
  rw [show revMat h p t j j = 1 by simp [revMat], norm_one]
  refine lt_of_le_of_lt ?_ ht.2
  by_cases hj : h j = j
  · rw [sum_eq_zero]
    · exact ht.1.le
    · intro i hi
      simp [revMat, (mem_erase.mp hi).1, hj]
  rw [sum_eq_single_of_mem (h j) (mem_erase.mpr ⟨hj,mem_univ _⟩)]
  · simp only [revMat, Matrix.of_apply, ite_eq_right hj]
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos ht.1, ht.1.le]
  · intro i hi hn'
    simp [revMat, (mem_erase.mp hi).1, hn']

variable (q : ι → ι → ℕ) (E : ι → ι → Prop)

def Prefix : Prop := ∀ w j k, q w j < q w k → E w k → E w j
def Eligible (μ : Perm ι) : Prop := ∀ w, E w (μ⁻¹ w)
def Rejects (μ : Perm ι) (j w : ι) : Prop := q w (μ⁻¹ w) < q w j

/-- In an old determinant term, student j receives w and the other school is b. -/
def Old (μ : Perm ι) (j w b : ι) : Prop :=
  (w = μ j ∧ Rejects q μ j b) ∨
  (b = μ j ∧ q w j < q w (μ⁻¹ w))

def Top (b : ι → ι) (j : ι) : Prop :=
  E (b j) j ∧ ∀ k, k ≠ j → b k = b j → q (b j) j < q (b j) k

def Back (ν : Perm ι) (b : ι → ι) (j w : ι) : Prop :=
  w = ν j ∨ (w = b j ∧ Top q E b j)

omit [Fintype ι] [DecidableEq ι] in
theorem recount (hp : Prefix q E) (μ ν : Perm ι) (b : ι → ι) :
    (Eligible E μ ∧ ∀ j, Old q μ j (ν j) (b j)) ↔
    (Eligible E ν ∧ (∀ j, Rejects q ν j (b j)) ∧ ∀ j, Back q E ν b j (μ j)) := by
  have inv (σ : Perm ι) (j : ι) : σ⁻¹ (σ j) = j := by simp
  have app (σ : Perm ι) (w : ι) : σ (σ⁻¹ w) = w := by simp
  constructor
  · rintro ⟨hel, ho⟩
    have change (w : ι) : ν⁻¹ w = μ⁻¹ w ∨ q w (ν⁻¹ w) < q w (μ⁻¹ w) := by
      have h := ho (ν⁻¹ w)
      rw [app] at h
      rcases h with ⟨he,_⟩ | ⟨_,hlt⟩
      · exact Or.inl (by rw [← inv μ (ν⁻¹ w), ← he])
      · exact Or.inr hlt
    refine ⟨fun w => ?_, fun j => ?_, fun j => ?_⟩
    · rcases change w with he | hl
      · rw [he]; exact hel w
      · exact hp _ _ _ hl (hel _)
    · unfold Rejects
      rcases ho j with ⟨_,hl⟩ | ⟨hb,hl⟩
      · unfold Rejects at hl
        rcases change (b j) with he | hle
        · rwa [he]
        · exact hle.trans hl
      · rw [hb]
        rcases change (μ j) with he | hle
        · rw [inv] at he
          have hw := app ν (μ j)
          rw [he] at hw
          rw [hw, inv] at hl
          exact (lt_irrefl _ hl).elim
        · rwa [inv] at hle
    · rcases ho j with ⟨he,_⟩ | ⟨hb,_⟩
      · exact Or.inl he.symm
      refine Or.inr ⟨hb.symm, ?_, fun k hk hbk => ?_⟩
      · have := hel (μ j)
        rw [inv] at this
        rwa [hb]
      · rcases ho k with ⟨_,hl⟩ | ⟨hh,_⟩
        · unfold Rejects at hl
          rw [hbk, hb, inv] at hl
          rwa [hb]
        · exact (hk (μ.injective (hh.symm.trans (hbk.trans hb)))).elim
  · rintro ⟨hel, hr, hback⟩
    have owner (w : ι) : w = ν (μ⁻¹ w) ∨ w = b (μ⁻¹ w) ∧ Top q E b (μ⁻¹ w) := by
      have := hback (μ⁻¹ w)
      rwa [app] at this
    constructor
    · intro w
      rcases owner w with he | ⟨he,ht⟩
      · have h := hel w
        rwa [show ν⁻¹ w = μ⁻¹ w from (congrArg (⇑(ν⁻¹)) he).trans (inv ν _)] at h
      · have h := ht.1
        rwa [← he] at h
    · intro j
      rcases hback j with hs | ⟨hb,_⟩
      · refine Or.inl ⟨hs.symm, ?_⟩
        unfold Rejects
        rcases owner (b j) with he | ⟨he, ht⟩
        · have h := hr j
          unfold Rejects at h
          rwa [show ν⁻¹ (b j) = μ⁻¹ (b j) from (congrArg (⇑(ν⁻¹)) he).trans (inv ν _)] at h
        · have hj : j ≠ μ⁻¹ (b j) := by
            intro heq
            have hh := (congrArg μ heq).trans (app μ (b j))
            have h := hr j
            unfold Rejects at h
            rw [← hh, hs, inv] at h
            exact lt_irrefl _ h
          exact (show q (b j) (μ⁻¹ (b j)) < q (b j) j by
            simpa only [← he] using ht.2 j hj he)
      · refine Or.inr ⟨hb.symm, ?_⟩
        rcases owner (ν j) with he | ⟨he,_⟩
        · have h := (congrArg μ (ν.injective he)).trans (app μ _)
          have hh := hr j
          unfold Rejects at hh
          rw [← hb, h, inv] at hh
          exact (lt_irrefl _ hh).elim
        · have h := hr (μ⁻¹ (ν j))
          unfold Rejects at h
          rwa [← he, inv] at h

def K (μ : Perm ι) : Matrix ι ι ℝ := Matrix.of fun i j =>
  ∑ w, if Old q μ j (μ i) w then (1:ℝ) else 0

def sgn (μ ν : Perm ι) : ℝ := ((Perm.sign (μ⁻¹ * ν) : ℤ) : ℝ)

lemma sgn_comm (μ ν : Perm ι) : sgn μ ν = sgn ν μ := by
  simp only [sgn, Perm.sign_mul, Perm.sign_inv, mul_comm]

lemma det_as_sum (μ : Perm ι) (A : Matrix ι ι ℝ) :
    A.det = ∑ ν : Perm ι, sgn μ ν * ∏ j, A (μ⁻¹ (ν j)) j := by
  rw [Matrix.det_apply', ← Equiv.sum_comp (Equiv.mulLeft μ⁻¹)
    (fun σ : Perm ι => ((Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i)]
  rfl

def term (μ ν : Perm ι) (b : ι → ι) : ℝ :=
  if Eligible E μ ∧ ∀ j, Old q μ j (ν j) (b j) then sgn μ ν else 0

lemma expand_K (μ : Perm ι) :
    (if Eligible E μ then (K q μ).det else 0) =
      ∑ ν : Perm ι, ∑ b : ι → ι, term q E μ ν b := by
  rw [det_as_sum μ]
  by_cases he : Eligible E μ
  · rw [ite_eq_left he]
    apply sum_congr rfl
    intro ν _
    simp only [K, Matrix.of_apply, show ∀ w, μ (μ⁻¹ w) = w from fun _ => by simp, Fintype.prod_sum,
      Fintype.prod_boole, mul_sum, term, he, true_and, mul_ite, mul_one, mul_zero]
  · simp [he,term]

omit [Fintype ι] in
lemma rev_entry (ν : Perm ι) (b : ι → ι) (j w : ι) :
    revMat (fun i => ν⁻¹ (b i)) (Top q E b) 1 (ν⁻¹ w) j =
      if Back q E ν b j w then 1 else 0 := by
  have e : ν⁻¹ w = j ↔ w = ν j := by
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  simp only [revMat, of_apply, e, Equiv.apply_eq_iff_eq, Back]
  split_ifs <;> simp_all

lemma expand_rev (hp : Prefix q E) (ν : Perm ι) (b : ι → ι) :
    (∑ μ : Perm ι, term q E μ ν b) =
      if Eligible E ν ∧ ∀ j, Rejects q ν j (b j)
      then (revMat (fun i => ν⁻¹ (b i)) (Top q E b) 1).det else 0 := by
  rw [det_as_sum ν]
  simp only [rev_entry, Fintype.prod_boole, term, recount q E hp, ← and_assoc]
  by_cases h : Eligible E ν ∧ ∀ j, Rejects q ν j (b j)
  · simp [h, mul_ite]
    apply sum_congr rfl
    intro μ _
    rw [sgn_comm μ ν]
  · simp [h]

theorem total_K_nonneg (hp : Prefix q E) :
    0 ≤ ∑ μ : Perm ι, if Eligible E μ then (K q μ).det else 0 := by
  simp_rw [expand_K]
  rw [sum_comm]
  apply sum_nonneg
  intro ν _
  rw [sum_comm]
  apply sum_nonneg
  intro b _
  rw [expand_rev q E hp]
  split_ifs
  · exact revMat_nonneg _ _
  · exact le_rfl


/-- Column j is either -e_j for a root, or e_j - e_k for parent k. -/
def col (k i j : ι) : ℝ :=
  if k = j then -(if i = j then 1 else 0)
  else (if i = j then 1 else 0) - (if i = k then 1 else 0)

def incidence (p : ι → ι) : Matrix ι ι ℝ := Matrix.of fun i j => col (p j) i j

def Stuck (p : ι → ι) (j : ι) : Prop :=
  ∃ s : Set ι, j ∈ s ∧ ∀ k ∈ s, p k ≠ k ∧ p k ∈ s

def Forest (p : ι → ι) : Prop := ∀ j, ¬ Stuck p j

omit [Fintype ι] [DecidableEq ι] in
lemma stuck_iff (p : ι → ι) (j : ι) : Stuck p j ↔ Stuck p (p j) := by
  constructor
  · rintro ⟨s,hj,hs⟩
    exact ⟨s,(hs _ hj).2,hs⟩
  · rintro ⟨s,hj,hs⟩
    refine ⟨insert j s,Set.mem_insert _ _,fun k hk => ?_⟩
    rcases Set.mem_insert_iff.mp hk with rfl | hk
    · exact ⟨fun he => (hs _ hj).1 (congrArg p he),Set.mem_insert_of_mem _ hj⟩
    · exact ⟨(hs _ hk).1,Set.mem_insert_of_mem _ (hs _ hk).2⟩

lemma det_incidence_zero (p : ι → ι) (hn : ¬ Forest p) : (incidence p).det = 0 := by
  unfold Forest at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  let v : ι → ℝ := fun i => if Stuck p i then 1 else 0
  rw [← det_transpose, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v,fun he => ?_,?_⟩
  · have h := congrFun he j
    simp [v,hj] at h
  ext k
  simp only [mulVec, dotProduct, transpose_apply, incidence, of_apply, col, Pi.zero_apply]
  by_cases hk : p k = k
  · have hn : ¬ Stuck p k := by
      rintro ⟨s,hs,h⟩
      exact (h _ hs).1 hk
    apply sum_eq_zero
    intro i _
    by_cases hi : i = k
    · subst i; simp [v,hn]
    · simp [hi,hk]
  · have hv : v k = v (p k) := by simp only [v, ← stuck_iff p k]
    simp [hk, sub_mul, ite_mul, sum_sub_distrib,hv]

def roots (p : ι → ι) : Finset ι := univ.filter fun j => p j = j

lemma det_incidence (p : ι → ι) :
    (incidence p).det = if Forest p then (-1:ℝ)^(roots p).card else 0 := by
  by_cases hf : Forest p
  · rw [ite_eq_left hf, Matrix.det_apply', sum_eq_single (1 : Perm ι)]
    · have e (i : ι) : incidence p i i = if p i = i then -1 else 1 := by
        by_cases hi : p i = i <;> simp [incidence, col, hi, Ne.symm]
      simp [e, ← prod_filter, roots]
    · intro σ _ hσ
      suffices ∃ i, incidence p (σ i) i = 0 by
        obtain ⟨i,hi⟩ := this
        rw [prod_eq_zero (f := fun j => incidence p (σ j) j) (mem_univ i) hi, mul_zero]
      by_contra! hn
      obtain ⟨j,hj⟩ : ∃ i, σ i ≠ i := by
        by_contra! h; exact hσ (Equiv.ext h)
      refine hf j ⟨{i | σ i ≠ i},hj,fun k hk => ?_⟩
      change σ k ≠ k at hk
      have he : σ k = p k := by
        by_contra he
        have := hn k
        by_cases hpk : p k = k <;> simp [incidence, col, hpk, hk, he] at this
      rw [← he]
      exact ⟨hk,fun h => hk (σ.injective h)⟩
    · simp
  · rw [ite_eq_right hf,det_incidence_zero p hf]

def allow (μ : Perm ι) (j k : ι) : Prop := k = j ∨ q (μ k) k < q (μ k) j

def A (μ : Perm ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ k, if allow q μ j k then col k i j else 0

def forestSum (μ : Perm ι) : ℝ :=
  ∑ p : ι → ι, if (∀ j, allow q μ j (p j)) ∧ Forest p
    then (-1:ℝ)^((roots p).card + 1) else 0

lemma det_sum_columns (a : ι → ι → ι → ℝ) :
    (Matrix.of fun i j => ∑ k, a k i j).det =
      ∑ p : ι → ι, (Matrix.of fun i j => a (p j) i j).det := by
  simp only [Matrix.det_apply', of_apply, Fintype.prod_sum, mul_sum]
  rw [sum_comm]

lemma det_A (μ : Perm ι) : -(A q μ).det = forestSum q μ := by
  unfold A forestSum
  rw [det_sum_columns (fun k i j => if allow q μ j k then col k i j else 0), ← sum_neg_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : ∀ j, allow q μ j (p j)
  · simp only [h,ite_true,implies_true,true_and,← show incidence p = Matrix.of (fun i j => col (p j) i j) from rfl,
      det_incidence]
    split_ifs <;> simp [pow_succ]
  · have h' := h
    push Not at h'
    obtain ⟨j,hj⟩ := h'
    rw [ite_eq_right (by simp [h]), Matrix.det_apply', sum_eq_zero, neg_zero]
    intro σ _
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ j) (by simp [hj])

lemma colsum_A (μ : Perm ι) (j : ι) : ∑ i, A q μ i j = -1 := by
  simp only [A, of_apply]
  rw [sum_comm, sum_eq_single j]
  · simp [allow,col]
  · intro k _ hk
    by_cases ha : allow q μ j k
    · simp [ha, col, hk, sum_sub_distrib]
    · simp [ha]
  · simp

def ones (ι : Type) : Matrix ι ι ℝ := Matrix.of fun _ _ => 1

lemma K_eq_A (hq : ∀ w, Function.Injective (q w)) (μ : Perm ι) :
    K q μ = A q μ + ones ι := by
  have hi (w : ι) : μ⁻¹ (μ w) = w := by simp
  ext i j
  simp only [K, A, ones, of_apply, Matrix.add_apply]
  by_cases hij : i = j
  · subst i
    rw [← Equiv.sum_comp μ (fun w => if Old q μ j (μ j) w then (1:ℝ) else 0)]
    rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add (univ : Finset ι)
      (fun k => if allow q μ j k then col k j j else 0) (mem_univ j)]
    simp only [Old, Rejects, hi, lt_self_iff_false, and_false, or_false, true_and,
      ite_false, allow, col, ite_true, add_zero]
    have h (k : ι) (hk : k ∈ univ.erase j) :
        (if q (μ k) k < q (μ k) j then (1:ℝ) else 0) =
        if k = j ∨ q (μ k) k < q (μ k) j then col k j j else 0 := by
      have hn := (mem_erase.mp hk).1
      simp [hn, hn.symm, col]
    have he := sum_congr rfl h
    simp only [col, ite_true] at he
    linarith
  · have ha : (∑ k, if allow q μ j k then col k i j else 0) =
        if q (μ i) i < q (μ i) j then -1 else 0 := by
      rw [sum_eq_single i]
      · simp [allow,hij,col]
      · intro k _ hk
        by_cases he : k = j <;> simp [col,he,hij, Ne.symm hk]
      · simp
    rw [ha]
    have hne : q (μ i) i ≠ q (μ i) j := fun he => hij (hq _ he)
    have hm : μ i ≠ μ j := fun he => hij (μ.injective he)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [Old, hm, hi, h, not_lt.mpr h.le]
    · simp [Old, hm, hi, h, not_lt.mpr h.le]

lemma det_factor (hq : ∀ w, Function.Injective (q w)) (μ : Perm ι) :
    (K q μ).det = ((Fintype.card ι:ℝ) - 1) * forestSum q μ := by
  let u : ι → ℝ := fun _ => -1
  let v : ι → ℝ := fun _ => 1
  let B := replicateCol Unit u * replicateRow Unit v
  have hB (i j : ι) : B i j = -1 := by simp [B, Matrix.mul_apply, u, v]
  have he : B * A q μ = ones ι := by
    ext i j
    simp [Matrix.mul_apply, hB, colsum_A, ones]
  have heq : K q μ = (1 + B) * A q μ := by
    rw [add_mul, one_mul, he, K_eq_A q hq]
  have hd : (1 + B).det = 1 - (Fintype.card ι : ℝ) := by
    unfold B
    rw [det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, v, u, sub_eq_add_neg]
  rw [heq, det_mul, hd, ← det_A]
  ring

/-- The signed count of all permissible forests, summed over all eligible
    assignments of schools, is nonnegative for arbitrary school priorities. -/
theorem signed_forests (hq : ∀ w, Function.Injective (q w)) (hp : Prefix q E)
    (hm : 2 ≤ Fintype.card ι) :
    0 ≤ ∑ μ : Perm ι, if Eligible E μ then forestSum q μ else 0 := by
  have h := total_K_nonneg q E hp
  simp_rw [det_factor q hq] at h
  have hm' : 0 < (Fintype.card ι:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast
    (show 1 < Fintype.card ι from hm))
  apply nonneg_of_mul_nonneg_right _ hm'
  rw [mul_sum]
  simpa only [mul_ite,mul_zero] using h


end KnuthDA.Signed
end

end KnuthSignedSource

/- KnuthGraph -/
section KnuthGraphSource

open Finset
noncomputable section
open scoped Classical
namespace KnuthDA.Graph

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {g : ι → ι → Prop} {S A B : Finset ι}

def Closed (g : ι → ι → Prop) (A : Finset ι) : Prop :=
  ∀ ⦃i j⦄, i ∈ A → g i j → j ∈ A

def DAG (g : ι → ι → Prop) (A : Finset ι) : Prop :=
  ∀ T : Finset ι, T ⊆ A → T.Nonempty → ∃ j ∈ T, ∀ i ∈ T, ¬ g i j

structure Terminal (g : ι → ι → Prop) (S A : Finset ι) : Prop where
  closed : Closed g A
  dag : DAG g A
  mark : ∀ j ∈ A, j ∈ S ↔ ∀ i ∈ A, ¬ g i j

omit [Fintype ι] [DecidableEq ι] in
lemma empty (g : ι → ι → Prop) (S : Finset ι) : Terminal g S ∅ := by
  constructor
  · simp [Closed]
  · simp [DAG]
  · simp

omit [Fintype ι] in
lemma dag_split (hc : Closed g B) (hb : DAG g B) (ha : DAG g (A \ B)) : DAG g A := by
  intro T hT ht
  by_cases h : (T \ B).Nonempty
  · obtain ⟨j,hj,hn⟩ := ha _ (sdiff_subset_sdiff hT (Subset.refl _)) h
    refine ⟨j,(mem_sdiff.mp hj).1,fun i hi he => ?_⟩
    exact hn i (mem_sdiff.mpr ⟨hi,fun h' => (mem_sdiff.mp hj).2 (hc h' he)⟩) he
  · exact hb _ (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)) ht

omit [Fintype ι] in
lemma Terminal.union (ha : Terminal g S A) (hb : Terminal g S B) :
    Terminal g S (A ∪ B) := by
  constructor
  · intro i j hi he
    exact mem_union.mpr ((mem_union.mp hi).imp (fun h => ha.closed h he) (fun h => hb.closed h he))
  · apply dag_split hb.closed hb.dag
    intro T hT ht
    apply ha.dag T _ ht
    intro i hi
    have h := mem_sdiff.mp (hT hi)
    exact (mem_union.mp h.1).resolve_right h.2
  · intro j hj
    constructor
    · intro hs i hi he
      rcases mem_union.mp hi with h | h
      · exact (ha.mark j (ha.closed h he)).mp hs i h he
      · exact (hb.mark j (hb.closed h he)).mp hs i h he
    · intro h
      rcases mem_union.mp hj with h' | h'
      · exact (ha.mark j h').mpr fun i hi => h i (mem_union_left _ hi)
      · exact (hb.mark j h').mpr fun i hi => h i (mem_union_right _ hi)

omit [Fintype ι] in
lemma Terminal.subset (ha : Terminal g S A) (hb : Closed g B) (h : S ∩ A ⊆ B) : A ⊆ B := by
  by_contra hn
  obtain ⟨j,hj,hj'⟩ := ha.dag (A \ B) sdiff_subset (sdiff_nonempty.mpr hn)
  obtain ⟨hja,hjb⟩ := mem_sdiff.mp hj
  apply hjb
  apply h
  refine mem_inter.mpr ⟨(ha.mark j hja).mpr ?_,hja⟩
  exact fun i hi hi' => hj' i (mem_sdiff.mpr ⟨hi,fun hh => hjb (hb hh hi')⟩) hi'

def biggest (g : ι → ι → Prop) (S : Finset ι) : Finset ι :=
  univ.biUnion fun A : Finset ι => if Terminal g S A then A else ∅

lemma biggest_ok (g : ι → ι → Prop) (S : Finset ι) : Terminal g S (biggest g S) := by
  unfold biggest
  induction (univ : Finset (Finset ι)) using Finset.induction_on with
  | empty => simpa using empty g S
  | @insert A r h ih =>
    rw [biUnion_insert]
    split_ifs with ha
    · exact ha.union ih
    · simpa

lemma sub_biggest (ha : Terminal g S A) : A ⊆ biggest g S := by
  intro j hj
  exact mem_biUnion.mpr ⟨A,mem_univ _,by simp [ha,hj]⟩

def reach (g : ι → ι → Prop) (X : Finset ι) : Finset ι :=
  univ.filter fun j => ∀ A : Finset ι, Closed g A → X ⊆ A → j ∈ A

lemma reach_spec (g : ι → ι → Prop) (X : Finset ι) (j : ι) :
    j ∈ reach g X ↔ ∀ A : Finset ι, Closed g A → X ⊆ A → j ∈ A := by
  simp [reach]

lemma closed_reach (g : ι → ι → Prop) (X : Finset ι) : Closed g (reach g X) := by
  intro i j hi h
  exact (reach_spec ..).mpr fun _ hc hs => hc ((reach_spec ..).mp hi _ hc hs) h

lemma reach_ok (ha : Terminal g S A) {X : Finset ι} (hx : X ⊆ S ∩ A) :
    Terminal g S (reach g X) ∧ S ∩ reach g X = X := by
  have hxa : X ⊆ A := hx.trans inter_subset_right
  have hra : reach g X ⊆ A := fun _ hj => (reach_spec ..).mp hj _ ha.closed hxa
  have inc : X ⊆ reach g X := fun _ hj => (reach_spec ..).mpr fun _ _ hs => hs hj
  have hsrc (j : ι) (hj : j ∈ reach g X) (hn : ∀ i ∈ reach g X, ¬ g i j) : j ∈ X := by
    by_contra hn'
    have hcl : Closed g ((reach g X).erase j) := by
      intro i k hi he
      have hi' := (mem_erase.mp hi).2
      exact mem_erase.mpr ⟨fun hk => hn i hi' (hk ▸ he), closed_reach g X hi' he⟩
    have he := (reach_spec ..).mp hj _ hcl (fun i hi =>
      mem_erase.mpr ⟨fun h => hn' (h ▸ hi),inc hi⟩)
    exact (mem_erase.mp he).1 rfl
  have f (j : ι) (hj : j ∈ reach g X) (hs : j ∈ S) (i : ι) (hi : i ∈ reach g X) :
      ¬g i j := (ha.mark j (hra hj)).mp hs i (hra hi)
  refine ⟨⟨closed_reach ..,fun T ht => ha.dag T (ht.trans hra), fun j hj =>
    ⟨f j hj, fun hn => (mem_inter.mp (hx (hsrc j hj hn))).1⟩⟩,?_⟩
  exact Subset.antisymm (fun j hj => hsrc j (mem_inter.mp hj).2
    (f j (mem_inter.mp hj).2 (mem_inter.mp hj).1))
    (fun j hj => mem_inter.mpr ⟨(mem_inter.mp (hx hj)).1,inc hj⟩)

def sTerm (g : ι → ι → Prop) (S A : Finset ι) : ℝ :=
  if Terminal g S A then (-1:ℝ)^((S ∩ A).card + 1) else 0

lemma term_total (g : ι → ι → Prop) (S : Finset ι) :
    ∑ A : Finset ι, sTerm g S A =
      if S ∩ biggest g S = ∅ then -1 else 0 := by
  let P := S ∩ biggest g S
  have h : (∑ X ∈ P.powerset, (-1:ℝ)^(X.card+1)) = if P = ∅ then -1 else 0 := by
    have e := Finset.prod_add (fun _ : ι => (-1:ℝ)) (fun _ => 1) P
    simp only [prod_const, one_pow, mul_one, neg_add_cancel] at e
    simp only [pow_succ, ← sum_mul, ← e]
    by_cases he : P = ∅
    · simp [he]
    · simp [he,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he))]
  refine Eq.trans ?_ h
  unfold sTerm
  rw [← sum_filter]
  refine sum_bij (fun A _ => S ∩ A) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A hA
    exact mem_powerset.mpr (inter_subset_inter (Subset.refl S)
      (sub_biggest (mem_filter.mp hA).2))
  · intro A hA B hB he
    have ha := (mem_filter.mp hA).2
    have hb := (mem_filter.mp hB).2
    exact Subset.antisymm (ha.subset hb.closed (he ▸ inter_subset_right : S ∩ A ⊆ B))
      (hb.subset ha.closed (he ▸ inter_subset_right : S ∩ B ⊆ A))
  · intro X hX
    obtain ⟨hx,he⟩ := reach_ok (biggest_ok g S) (mem_powerset.mp hX)
    exact ⟨reach g X,mem_filter.mpr ⟨mem_univ _,hx⟩,he⟩

def Sink (g : ι → ι → Prop) (i : ι) : Prop := ∀ j, ¬ g i j

omit [Fintype ι] [DecidableEq ι] in
lemma singleton_iff (g : ι → ι → Prop) (S : Finset ι) (i : ι) :
    Terminal g S {i} ↔ i ∈ S ∧ Sink g i := by
  constructor
  · intro h
    have hi : i ∈ ({i} : Finset ι) := mem_singleton_self _
    obtain ⟨j,hj,hn⟩ := h.dag _ (Subset.refl _) ⟨i,hi⟩
    obtain rfl := mem_singleton.mp hj
    exact ⟨(h.mark _ hi).mpr hn,fun k hk =>
      hn _ hi (by rwa [mem_singleton.mp (h.closed hi hk)] at hk)⟩
  · rintro ⟨hi,hs⟩
    constructor
    · intro j k hj hk
      obtain rfl := mem_singleton.mp hj
      exact (hs _ hk).elim
    · intro T ht he
      obtain ⟨j,hj⟩ := he
      refine ⟨j,hj,fun k hk => ?_⟩
      rw [mem_singleton.mp (ht hk)]
      exact hs _
    · simpa using (show i ∈ S ↔ ¬g i i from iff_of_true hi (hs i))

lemma term_singletons (g : ι → ι → Prop) (S : Finset ι) :
    (∑ A : Finset ι, if A.card = 1 then sTerm g S A else 0) =
    ∑ i ∈ S, if Sink g i then (1:ℝ) else 0 := by
  rw [← sum_filter]
  have eq : (univ.filter fun A : Finset ι => A.card = 1) =
      univ.image (fun i : ι => ({i} : Finset ι)) := by
    ext A
    simp [card_eq_one, eq_comm]
  rw [eq,sum_image (by intro i _ j _ h; simpa using h)]
  rw [← sum_filter_of_ne (s := (univ : Finset ι)) (p := fun i => i ∈ S)
    (f := fun i => sTerm g S {i}) (by intro i _ hi; by_contra h; simp [sTerm,singleton_iff,h] at hi)]
  have he : (univ.filter fun i => i ∈ S) = S := by ext; simp
  rw [he]
  apply sum_congr rfl
  intro i hi
  simp [sTerm, singleton_iff, hi]

theorem score_decomp (g : ι → ι → Prop) (S : Finset ι) :
    (if S = ∅ then (0:ℝ) else 1) - (∑ i ∈ S, if Sink g i then (1:ℝ) else 0) =
      (if S ≠ ∅ ∧ S ∩ biggest g S = ∅ then (1:ℝ) else 0) +
      ∑ A : Finset ι, if 2 ≤ A.card then sTerm g S A else 0 := by
  have h (A : Finset ι) : sTerm g S A = (if A = ∅ then (-1:ℝ) else 0) +
      (if A.card = 1 then sTerm g S A else 0) +
      (if 2 ≤ A.card then sTerm g S A else 0) := by
    by_cases he : A = ∅
    · simp [he, sTerm, empty]
    have hp := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
    split_ifs <;> first | omega | ring
  have e := sum_congr (rfl : (univ : Finset (Finset ι)) = univ) (fun A _ => h A)
  rw [term_total, sum_add_distrib, sum_add_distrib, term_singletons] at e
  simp only [sum_ite_eq', mem_univ, ite_true] at e
  by_cases he : S = ∅
  · simp [he] at e ⊢
    linarith
  · simp only [he, ite_false, ne_eq, not_false_eq_true, true_and]
    split_ifs at * <;> linarith


/-- A set consisting of vertices before the first junction on every path. -/
structure Thin (g : ι → ι → Prop) (A U : Finset ι) : Prop where
  sub : U ⊆ A
  back : ∀ ⦃j i⦄, j ∈ U → i ∈ A → g i j → i ∈ U
  uniq : ∀ ⦃j i k⦄, j ∈ U → i ∈ A → k ∈ A → g i j → g k j → i = k

def core (g : ι → ι → Prop) (A : Finset ι) : Finset ι :=
  univ.filter fun j => ∃ U, Thin g A U ∧ j ∈ U

lemma thin_sub {U : Finset ι} (h : Thin g A U) : U ⊆ core g A :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,U,h,hi⟩

lemma thin_core (g : ι → ι → Prop) (A : Finset ι) : Thin g A (core g A) := by
  constructor
  · intro i hi
    obtain ⟨U,hu,hi'⟩ := (mem_filter.mp hi).2
    exact hu.sub hi'
  · intro j i hj hi he
    obtain ⟨U,hu,hj'⟩ := (mem_filter.mp hj).2
    exact thin_sub hu (hu.back hj' hi he)
  · intro j i k hj hi hk he he'
    obtain ⟨U,hu,hj'⟩ := (mem_filter.mp hj).2
    exact hu.uniq hj' hi hk he he'

lemma core_add {j : ι} (hj : j ∈ A)
    (h1 : ∀ i ∈ A, g i j → i ∈ core g A)
    (h2 : ∀ i ∈ A, ∀ k ∈ A, g i j → g k j → i = k) : j ∈ core g A := by
  have t := thin_core g A
  suffices Thin g A (insert j (core g A)) from thin_sub this (mem_insert_self _ _)
  refine ⟨insert_subset hj t.sub, ?_, ?_⟩
  · intro k i hk hi he
    rcases mem_insert.mp hk with rfl | hh
    · exact mem_insert_of_mem (h1 i hi he)
    · exact mem_insert_of_mem (t.back hh hi he)
  · intro k i l hk hi hl he he'
    rcases mem_insert.mp hk with rfl | hh
    · exact h2 _ hi _ hl he he'
    · exact t.uniq hh hi hl he he'

lemma source_core (ha : Terminal g S A) : S ∩ A ⊆ core g A := by
  intro i hi
  obtain ⟨hs,hA⟩ := mem_inter.mp hi
  have h := (ha.mark _ hA).mp hs
  exact core_add hA (fun j hj he => (h j hj he).elim)
    (fun i hi _ _ he => (h i hi he).elim)

lemma large_core (ha : DAG g A) (hn : 2 ≤ A.card) : 2 ≤ (core g A).card := by
  by_cases h : A ⊆ core g A
  · exact hn.trans (card_le_card h)
  obtain ⟨j,hj,h0⟩ := ha _ sdiff_subset (sdiff_nonempty.mpr h)
  obtain ⟨hja,hjn⟩ := mem_sdiff.mp hj
  have hin (i : ι) (hi : i ∈ A) (he : g i j) : i ∈ core g A := by
    by_contra nh
    exact h0 _ (mem_sdiff.mpr ⟨hi,nh⟩) he
  by_contra! hsmall
  apply hjn
  refine core_add hja hin (fun i hi k hk he he' => ?_)
  exact card_le_one.mp (by omega : (core g A).card ≤ 1) i (hin _ hi he) k (hin _ hk he')


variable {U : Finset ι} {g' : ι → ι → Prop} {S' : Finset ι}

structure Rewire (g g' : ι → ι → Prop) (U : Finset ι) (σ : Equiv.Perm ι) : Prop where
  fix : ∀ i ∉ U, σ i = i
  out : ∀ j ∉ U, ∀ i, g' i j ↔ g (σ i) j
  into : ∀ j ∈ U, ∀ i ∉ U, g' i j ↔ g i j

variable {σ : Equiv.Perm ι}

omit [Fintype ι] in
lemma Rewire.mem (r : Rewire g g' U σ) (i : ι) : σ i ∈ U ↔ i ∈ U := by
  constructor
  · intro hi
    by_contra h
    rw [r.fix _ h] at hi
    exact h hi
  · intro hi
    by_contra h
    exact h (by rwa [σ.injective (r.fix _ h)])

omit [Fintype ι] in
lemma Rewire.memA (r : Rewire g g' U σ) (ha : U ⊆ A) (i : ι) :
    σ i ∈ A ↔ i ∈ A := by
  by_cases h : i ∈ U
  · exact iff_of_true (ha ((r.mem _).mpr h)) (ha h)
  · rw [r.fix i h]

omit [Fintype ι] in
lemma Rewire.thin (r : Rewire g g' U σ) (ht : Thin g A U)
    (hu : Thin g' U U) : Thin g' A U := by
  have back {j i} (hj : j ∈ U) (hi : i ∈ A) (he : g' i j) : i ∈ U := by
    by_contra hn
    exact hn (ht.back hj hi ((r.into j hj i hn).mp he))
  exact ⟨ht.sub, fun _ _ => back, fun _ _ _ hj hi hk he he' =>
    hu.uniq hj (back hj hi he) (back hj hk he') he he'⟩

lemma Rewire.core_eq (r : Rewire g g' U σ) (hc : core g A = U) (hu : Thin g' U U) :
    core g' A = U := by
  have ht : Thin g A U := hc ▸ thin_core g A
  have h' := r.thin ht hu
  have t := thin_core g' A
  have hh : Thin g A (U ∪ core g' A) := by
    refine ⟨union_subset ht.sub t.sub,?_,?_⟩
    · intro j i hj hi he
      by_cases h : j ∈ U
      · exact mem_union_left _ (ht.back h hi he)
      by_cases h1 : i ∈ U
      · exact mem_union_left _ h1
      have e := (r.out j h i).mpr (by rwa [r.fix _ h1])
      exact mem_union_right _ (t.back ((mem_union.mp hj).resolve_left h) hi e)
    · intro j i k hj hi hk he he'
      by_cases h : j ∈ U
      · exact ht.uniq h hi hk he he'
      obtain ⟨a,rfl⟩ := σ.surjective i
      obtain ⟨b,rfl⟩ := σ.surjective k
      exact congrArg σ (t.uniq ((mem_union.mp hj).resolve_left h)
        ((r.memA ht.sub _).mp hi) ((r.memA ht.sub _).mp hk)
        ((r.out j h _).mpr he) ((r.out j h _).mpr he'))
  have hi := thin_sub hh
  rw [hc] at hi
  exact Subset.antisymm (Subset.trans subset_union_right hi) (thin_sub h')

omit [Fintype ι] in
lemma Rewire.terminal (r : Rewire g g' U σ) (ht : Thin g A U)
    (ha : Terminal g S A) (hd : DAG g' U) (hu : Thin g' U U)
    (hs : ∀ j ∉ U, j ∈ S' ↔ j ∈ S)
    (hm : ∀ j ∈ U, j ∈ S' ↔ ∀ i ∈ U, ¬g' i j) : Terminal g' S' A := by
  have ht' := r.thin ht hu
  have cl : Closed g' A := by
    intro i j hi he
    by_cases hj : j ∈ U
    · exact ht.sub hj
    · exact ha.closed ((r.memA ht.sub _).mpr hi) ((r.out j hj i).mp he)
  constructor
  · exact cl
  · have cb : Closed g' (A \ U) := by
      intro i j hi he
      obtain ⟨hia,hiu⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨cl hia he,fun hj => hiu (ht'.back hj hia he)⟩
    apply dag_split cb
    · intro T hT hn
      obtain ⟨j,hj,h0⟩ := ha.dag T (hT.trans sdiff_subset) hn
      refine ⟨j,hj,fun i hi he => ?_⟩
      have hx := (r.out j (mem_sdiff.mp (hT hj)).2 i).mp he
      rw [r.fix i (mem_sdiff.mp (hT hi)).2] at hx
      exact h0 i hi hx
    · intro T hT
      apply hd T
      intro i hi
      obtain ⟨hia,hn⟩ := mem_sdiff.mp (hT hi)
      exact of_not_not fun h => hn (mem_sdiff.mpr ⟨hia,h⟩)
  · intro j hj
    by_cases huj : j ∈ U
    · rw [hm j huj]
      exact ⟨fun h i hi he => h i (ht'.back huj hi he) he,fun h i hi => h i (ht.sub hi)⟩
    · rw [hs j huj,ha.mark j hj]
      constructor
      · exact fun h i hi he => h _ ((r.memA ht.sub _).mpr hi) ((r.out _ huj _).mp he)
      · intro h i hi he
        obtain ⟨k,rfl⟩ := σ.surjective i
        exact h k ((r.memA ht.sub _).mp hi) ((r.out _ huj k).mpr he)

end KnuthDA.Graph
end

end KnuthGraphSource

/- KnuthRecords -/
section KnuthRecordsSource

open Finset Equiv
noncomputable section
open scoped Classical
namespace KnuthDA.Rec
open KnuthDA.Graph Signed

structure Data (ι : Type) where
  μ : Perm ι
  g : ι → ι → Prop
  S : Finset ι
  deriving Fintype

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A U : Finset ι} {r s : Data ι} {q : ι → ι → ℕ}

def Data.best (r : Data ι) (q : ι → ι → ℕ) (i j : ι) : Prop :=
  r.g i j ∧ ∀ k, r.g i k → q (r.μ i) j ≤ q (r.μ i) k

def Data.strict (r : Data ι) (q : ι → ι → ℕ) : Prop :=
  ∀ i j, r.g i j → q (r.μ i) i < q (r.μ i) j

structure Valid (q : ι → ι → ℕ) (r : Data ι) : Prop where
  strict : r.strict q
  dag : DAG (r.best q) univ

def Data.pre (r : Data ι) (j : ι) : Finset ι := univ.filter fun i => r.g i j

def Data.count (r : Data ι) (j : ι) : ℕ := (r.pre j).card + if j ∈ r.S then 1 else 0

def Part (q : ι → ι → ℕ) (A U : Finset ι) (r : Data ι) : Prop :=
  Valid q r ∧ Terminal r.g r.S A ∧ core r.g A = U

/-- The frozen data retain school names on the incoming edges to an outside
    student and student names on edges leaving an outside student. -/
def key (U : Finset ι) (r : Data ι) (i : ι) : Option (ι × Prop × (ι → Prop) × (ι → Prop)) :=
  if i ∈ U then none else some (r.μ i, i ∈ r.S, r.g i, fun w => r.g (r.μ⁻¹ w) i)

structure Frame (U : Finset ι) (r s : Data ι) : Prop where
  school : ∀ i ∉ U, s.μ i = r.μ i
  mark : ∀ i ∉ U, i ∈ s.S ↔ i ∈ r.S
  row : ∀ i ∉ U, ∀ j, s.g i j ↔ r.g i j
  col : ∀ j ∉ U, ∀ w, s.g (s.μ⁻¹ w) j ↔ r.g (r.μ⁻¹ w) j

omit [Fintype ι] in
lemma frame_iff : Frame U r s ↔ key U s = key U r := by
  constructor
  · intro h
    funext i
    by_cases hi : i ∈ U
    · simp [key,hi]
    simp only [key, ite_eq_right hi, h.school i hi, h.mark i hi]
    rw [show s.g i = r.g i from funext fun j => propext (h.row i hi j)]
    rw [show (fun w => s.g (s.μ⁻¹ w) i) = (fun w => r.g (r.μ⁻¹ w) i) from
      funext fun w => propext (h.col i hi w)]
  · intro h
    have e (i : ι) (hi : i ∉ U) := congrFun h i
    simp only [key] at e
    have d (i : ι) (hi : i ∉ U) := e i hi
    constructor
    · intro i hi
      have a := d i hi
      simp [hi] at a
      exact a.1
    · intro i hi
      have a := d i hi
      simp [hi] at a
      exact a.2.1
    · intro i hi j
      have a := d i hi
      simp [hi] at a
      rw [a.2.2.1]
    · intro i hi w
      have a := d i hi
      simp [hi] at a
      exact Iff.of_eq (congrFun a.2.2.2 w)

omit [Fintype ι] [DecidableEq ι] in
lemma Frame.wire (h : Frame U r s) :
    Rewire r.g s.g U (r.μ⁻¹ * s.μ) := by
  constructor
  · intro i hi; simp [Perm.mul_apply,h.school i hi]
  · intro j hj i
    simpa only [Perm.mul_apply, show s.μ⁻¹ (s.μ i) = i by simp] using h.col j hj (s.μ i)
  · exact fun j _ i hi => h.row i hi j

omit [DecidableEq ι] in
lemma valid_change (h : Frame U r s) (hu : U ⊆ A) (hr : Valid q r)
    (hs : s.strict q) (ht : Terminal s.g s.S A) : Valid q s := by
  refine ⟨hs, ?_⟩
  have c : Closed (s.best q) A := fun _ _ hi he => ht.closed hi he.1
  apply dag_split c
  · intro T hT hn
    obtain ⟨j,hj,h0⟩ := ht.dag _ hT hn
    exact ⟨j,hj,fun i hi he => h0 i hi he.1⟩
  · intro T hT hn
    obtain ⟨j,hj,h0⟩ := hr.dag _ (subset_univ T) hn
    refine ⟨j,hj,fun i hi he => h0 i hi ?_⟩
    have hiu : i ∉ U := fun e => (mem_sdiff.mp (hT hi)).2 (hu e)
    rw [Data.best, ← h.school _ hiu]
    exact ⟨(h.row i hiu _).mp he.1,fun k hk => he.2 k ((h.row i hiu _).mpr hk)⟩


lemma count_in (hr : Part q A U r) {j : ι} (hj : j ∈ U) :
    r.count j = ((r.pre j).filter fun i => i ∉ U).card + 1 := by
  have ht : Thin r.g A U := hr.2.2 ▸ thin_core r.g A
  have hm := hr.2.1.mark j (ht.sub hj)
  unfold Data.count
  by_cases h : j ∈ r.S
  · have he : (r.pre j).filter (fun i => i ∉ U) = r.pre j := by
      exact filter_true_of_mem fun i hi hi' => hm.mp h i (ht.sub hi') (mem_filter.mp hi).2
    rw [he,ite_eq_left h]
  · rw [ite_eq_right h,add_zero]
    have he := mt hm.mpr h
    push Not at he
    obtain ⟨i,hi,he⟩ := he
    have h1 := ht.back hj hi he
    have h2 : i ∈ r.pre j := mem_filter.mpr ⟨mem_univ _,he⟩
    have e : (r.pre j).filter (fun k => k ∉ U) = (r.pre j).erase i := by
      ext k
      rw [mem_filter,mem_erase]
      exact ⟨fun h => ⟨fun eq => h.2 (eq ▸ h1),h.1⟩, fun h => ⟨h.2,
        fun hk => h.1 (ht.uniq hj (ht.sub hk) hi (mem_filter.mp h.2).2 he)⟩⟩
    rw [e,card_erase_add_one h2]

lemma count_eq (hr : Part q A U r) (hs : Part q A U s) (h : Frame U r s) :
    s.count = r.count := by
  funext j
  by_cases hj : j ∈ U
  · rw [count_in hs hj, count_in hr hj]
    suffices (s.pre j).filter (fun i => i ∉ U) = (r.pre j).filter (fun i => i ∉ U) by rw [this]
    ext i
    by_cases hi : i ∈ U
    · simp [hi]
    · simp [Data.pre,hi,h.row _ hi]
  simp only [Data.count, h.mark _ hj]
  congr 1
  let σ := r.μ⁻¹ * s.μ
  apply card_bij (fun i _ => σ i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(h.wire.out _ hj _).mp (mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ he => σ.injective he
  · intro i hi
    obtain ⟨k,rfl⟩ := σ.surjective i
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,(h.wire.out _ hj _).mpr (mem_filter.mp hi).2⟩,rfl⟩

variable {σ : Perm ↥U} {p : ↥U → ↥U}

structure Fits (U : Finset ι) (r s : Data ι) (σ : Perm ↥U) (p : ↥U → ↥U) : Prop where
  frame : Frame U r s
  school : ∀ i : ↥U, s.μ i = r.μ (σ i)
  mark : ∀ j : ↥U, (j : ι) ∈ s.S ↔ p j = j
  edge : ∀ i j : ↥U, s.g i j ↔ p j = i ∧ i ≠ j

def liftPerm (U : Finset ι) (σ : Perm ↥U) : Perm ι :=
  Perm.subtypeCongr (p := fun i => i ∈ U) σ (Equiv.refl _)

def build (U : Finset ι) (r : Data ι) (σ : Perm ↥U) (p : ↥U → ↥U) : Data ι where
  μ := r.μ * liftPerm U σ
  g := fun i j =>
    if hi : i ∈ U then
      if hj : j ∈ U then p ⟨j,hj⟩ = ⟨i,hi⟩ ∧ i ≠ j
      else r.g (liftPerm U σ i) j
    else r.g i j
  S := univ.filter fun j => if hj : j ∈ U then p ⟨j,hj⟩ = ⟨j,hj⟩ else j ∈ r.S

lemma build_fits (U : Finset ι) (r : Data ι) (σ : Perm ↥U) (p : ↥U → ↥U) :
    Fits U r (build U r σ p) σ p := by
  let s := build U r σ p
  have hfix (i : ι) (hi : i ∉ U) : liftPerm U σ i = i := by
    exact Perm.subtypeCongr.right_apply σ (Equiv.refl _) hi
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i hi; simp [build,Perm.mul_apply,hfix i hi]
  · intro i hi; simp [build,hi]
  · intro i hi j; simp [build,hi]
  · intro j hj w
    obtain ⟨i,rfl⟩ := s.μ.surjective w
    change s.g (s.μ⁻¹ (s.μ i)) j ↔ r.g (r.μ⁻¹ (s.μ i)) j
    rw [show s.μ⁻¹ (s.μ i) = i by simp]
    by_cases hi : i ∈ U
    · simp [s,build,hi,hj,Perm.mul_apply]
    · simp [s,build,hi,Perm.mul_apply,hfix i hi]
  · intro i; simp [build,liftPerm,Perm.mul_apply]
  · intro j; simp [build,j.property]
  · intro i j; simp [build,i.property,j.property]

omit [Fintype ι] [DecidableEq ι] in
lemma Fits.inj {σ' : Perm ↥U} {p' : ↥U → ↥U}
    (h : Fits U r s σ p) (h' : Fits U r s σ' p') : σ = σ' ∧ p = p' := by
  constructor
  · exact Equiv.ext fun i => Subtype.ext (r.μ.injective ((h.school i).symm.trans (h'.school i)))
  · funext j
    by_cases he : p j = j
    · exact he.trans ((h'.mark j).mp ((h.mark j).mpr he)).symm
    exact ((h'.edge (p j) j).mp ((h.edge (p j) j).mpr ⟨rfl,he⟩)).1.symm

omit [Fintype ι] [DecidableEq ι] in
lemma Fits.unique {s' : Data ι} (h : Fits U r s σ p) (h' : Fits U r s' σ p) : s = s' := by
  have hm : s.μ = s'.μ := by
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ U
    · exact (h.school ⟨i,hi⟩).trans (h'.school ⟨i,hi⟩).symm
    exact (h.frame.school i hi).trans (h'.frame.school i hi).symm
  have he : s.g = s'.g := by
    funext i j
    apply propext
    by_cases hi : i ∈ U
    · by_cases hj : j ∈ U
      · exact (h.edge ⟨i,hi⟩ ⟨j,hj⟩).trans (h'.edge ⟨i,hi⟩ ⟨j,hj⟩).symm
      · exact (h.frame.wire.out j hj i).trans (by rw [hm];exact (h'.frame.wire.out j hj i).symm)
    exact (h.frame.row _ hi j).trans (h'.frame.row _ hi j).symm
  have hs : s.S = s'.S := by
    ext i
    by_cases hi : i ∈ U
    · exact (h.mark ⟨i,hi⟩).trans (h'.mark ⟨i,hi⟩).symm
    · exact (h.frame.mark i hi).trans (h'.frame.mark i hi).symm
  cases s; cases s'
  simp only [Data.mk.injEq]
  exact ⟨hm, he, hs⟩

omit [Fintype ι] [DecidableEq ι] in
lemma Fits.thin (h : Fits U r s σ p) : Thin s.g U U := by
  refine ⟨Subset.refl _, fun _ _ _ hi _ => hi, ?_⟩
  intro j i k hj hi hk hij hkj
  have e : (⟨i,hi⟩ : ↥U) = ⟨k,hk⟩ :=
    ((h.edge ⟨i,hi⟩ ⟨j,hj⟩).mp hij).1.symm.trans ((h.edge ⟨k,hk⟩ ⟨j,hj⟩).mp hkj).1
  exact congrArg Subtype.val e

omit [Fintype ι] [DecidableEq ι] in
lemma Fits.marked (h : Fits U r s σ p) :
    ∀ j ∈ U, j ∈ s.S ↔ ∀ i ∈ U, ¬s.g i j := by
  intro j hj
  let a : ↥U := ⟨j,hj⟩
  rw [show j ∈ s.S ↔ p a = a from h.mark a]
  constructor
  · intro he i hi hg
    have e := (h.edge ⟨i,hi⟩ a).mp hg
    exact e.2 (e.1.symm.trans he)
  · intro he
    by_contra hn
    exact he _ (p a).property ((h.edge (p a) a).mpr ⟨rfl,hn⟩)

omit [Fintype ι] [DecidableEq ι] in
lemma Fits.dag_iff (h : Fits U r s σ p) : DAG s.g U ↔ Forest p := by
  constructor
  · rintro hd j ⟨X,hj,hx⟩
    let T := U.filter fun k => ∃ hk : k ∈ U, (⟨k,hk⟩ : ↥U) ∈ X
    have ht (k : ↥U) (hk : k ∈ X) : k.val ∈ T := mem_filter.mpr ⟨k.property,k.property,hk⟩
    obtain ⟨k,hk,hn⟩ := hd T (filter_subset _ _) ⟨j,ht j hj⟩
    obtain ⟨hku,hkx⟩ := (mem_filter.mp hk).2
    have he := hx _ hkx
    exact hn _ (ht _ he.2) ((h.edge _ ⟨k,hku⟩).mpr ⟨rfl,he.1⟩)
  · intro hf T ht hn
    by_contra! he
    obtain ⟨j,hj⟩ := hn
    apply hf ⟨j,ht hj⟩
    refine ⟨{k | k.val ∈ T},hj,?_⟩
    intro k hk
    obtain ⟨i,hi,hg⟩ := he k.val hk
    obtain ⟨h1,h2⟩ := (h.edge ⟨i,ht hi⟩ k).mp hg
    rw [h1]
    exact ⟨h2,hi⟩

lemma extract (hs : Part q A U s) (hf : Frame U r s) :
    ∃ (σ : Perm ↥U) (p : ↥U → ↥U), Fits U r s σ p := by
  have ht : Thin s.g A U := hs.2.2 ▸ thin_core s.g A
  let σ : Perm ↥U := (r.μ⁻¹ * s.μ).subtypePerm (p := fun i => i ∈ U) hf.wire.mem
  have h (j : ↥U) : ∃ k : ↥U, (j.val ∈ s.S ↔ k = j) ∧
      ∀ i : ↥U, s.g i j ↔ k = i ∧ i ≠ j := by
    have hm := hs.2.1.mark _ (ht.sub j.property)
    by_cases hj : j.val ∈ s.S
    · exact ⟨j,iff_of_true hj rfl,fun i => iff_of_false (hm.mp hj i (ht.sub i.property))
        (fun he => he.2 he.1.symm)⟩
    have h0 := mt hm.mpr hj
    push Not at h0
    obtain ⟨k,hk,hg⟩ := h0
    let a : ↥U := ⟨k,ht.back j.property hk hg⟩
    have hne : a ≠ j := by
      intro he
      have hkj : k = j.val := congrArg Subtype.val he
      rw [hkj] at hg
      exact lt_irrefl _ (hs.1.strict _ _ hg)
    refine ⟨a,iff_of_false hj hne,fun i => ⟨fun hi => ?_,fun he => ?_⟩⟩
    · have he : a = i := Subtype.ext (ht.uniq j.property hk (ht.sub i.property) hg hi)
      exact ⟨he,he ▸ hne⟩
    · rw [← he.1]; exact hg
  choose p hp using h
  refine ⟨σ,p,hf,?_,fun i => (hp i).1,fun i j => (hp j).2 i⟩
  intro i
  change s.μ i = r.μ (r.μ⁻¹ (s.μ i))
  simp

def rankU (q : ι → ι → ℕ) (U : Finset ι) (r : Data ι) (w i : ↥U) : ℕ :=
  q (r.μ w) i

def eligibleU (q : ι → ι → ℕ) (U : Finset ι) (r : Data ι) (w i : ↥U) : Prop :=
  ∀ k ∉ U, r.g w k → q (r.μ w) i < q (r.μ w) k

omit [Fintype ι] [DecidableEq ι] in
lemma prefix_U (q : ι → ι → ℕ) (U : Finset ι) (r : Data ι) :
    Prefix (rankU q U r) (eligibleU q U r) :=
  fun _ _ _ h he k hk hg => Nat.lt_trans h (he k hk hg)

omit [Fintype ι] [DecidableEq ι] in
lemma Fits.strict_iff (h : Fits U r s σ p) (hr : r.strict q) :
    s.strict q ↔ Eligible (eligibleU q U r) σ ∧ ∀ j, allow (rankU q U r) σ j (p j) := by
  have hout (i : ↥U) (k : ι) (hk : k ∉ U) : s.g i k ↔ r.g (σ i) k := by
    have ht := h.frame.wire.out k hk i
    rw [Perm.mul_apply,h.school i, show r.μ⁻¹ (r.μ (σ i)) = (σ i).val by simp] at ht
    exact ht
  constructor
  · intro hs
    constructor
    · intro w
      obtain ⟨i,rfl⟩ := σ.surjective w
      rw [show σ⁻¹ (σ i) = i by simp]
      intro k hk hg
      have he := hs _ _ ((hout i k hk).mpr hg)
      rwa [h.school i] at he
    · intro j
      by_cases he : p j = j
      · exact Or.inl he
      have hi := hs _ _ ((h.edge (p j) j).mpr ⟨rfl,he⟩)
      rw [h.school (p j)] at hi
      exact Or.inr hi
  · rintro ⟨he,ha⟩ i k hg
    by_cases hi : i ∈ U
    · let a : ↥U := ⟨i,hi⟩
      change q (s.μ a) a < q (s.μ a) k
      rw [h.school a]
      by_cases hk : k ∈ U
      · let b : ↥U := ⟨k,hk⟩
        obtain ⟨hp,hn⟩ := (h.edge a b).mp hg
        have hv := ha b
        rw [hp] at hv
        exact hv.resolve_left hn
      · have e := he (σ a)
        rw [show σ⁻¹ (σ a) = a by simp] at e
        exact e k hk ((hout a _ hk).mp hg)
    · rw [h.frame.school _ hi]
      exact hr _ _ ((h.frame.row _ hi _).mp hg)

def Choice (q : ι → ι → ℕ) (U : Finset ι) (r : Data ι) (σ : Perm ↥U) (p : ↥U → ↥U) : Prop :=
  Eligible (eligibleU q U r) σ ∧ (∀ j, allow (rankU q U r) σ j (p j)) ∧ Forest p

lemma Fits.part_iff (h : Fits U r s σ p) (hr : Part q A U r) :
    Part q A U s ↔ Choice q U r σ p := by
  constructor
  · intro hs
    obtain ⟨he,ha⟩ := (h.strict_iff hr.1.strict).mp hs.1.strict
    have ht : Thin s.g A U := hs.2.2 ▸ thin_core s.g A
    exact ⟨he,ha,h.dag_iff.mp (fun T hT => hs.2.1.dag T (hT.trans ht.sub))⟩
  · rintro ⟨he,ha,hf⟩
    have ht : Thin r.g A U := hr.2.2 ▸ thin_core r.g A
    have hd := h.dag_iff.mpr hf
    have ht' := h.frame.wire.terminal ht hr.2.1 hd h.thin h.frame.mark h.marked
    exact ⟨valid_change h.frame ht.sub hr.1 ((h.strict_iff hr.1.strict).mpr ⟨he,ha⟩) ht',
      ht',h.frame.wire.core_eq hr.2.2 h.thin⟩

lemma Fits.nroots (h : Fits U r s σ p) (hs : Part q A U s) :
    (s.S ∩ A).card = (roots p).card := by
  have he := source_core hs.2.1
  rw [hs.2.2] at he
  have ht : Thin s.g A U := hs.2.2 ▸ thin_core s.g A
  symm
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_inter.mpr ⟨(h.mark i).mpr (mem_filter.mp hi).2,ht.sub i.property⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro j hj
    exact ⟨⟨j,he hj⟩,mem_filter.mpr ⟨mem_univ _,(h.mark _).mp (mem_inter.mp hj).1⟩,rfl⟩


lemma by_groups {α β : Type} [DecidableEq β] (s : Finset α) (k : α → β) (f : α → ℝ)
    (h : ∀ x ∈ s, 0 ≤ ∑ y ∈ s.filter (fun y => k y = k x), f y) : 0 ≤ ∑ y ∈ s, f y := by
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image k) (g := k)
    (fun _ hi => mem_image_of_mem k hi)]
  apply sum_nonneg
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact h x hx

variable (W : (ι → ℕ) → ℝ)

def cost (A : Finset ι) (r : Data ι) : ℝ :=
  W r.count * (-1:ℝ)^((r.S ∩ A).card + 1)

lemma group_eq (hr : Part q A U r) :
    (∑ s ∈ (univ.filter (Part q A U)).filter (fun s => key U s = key U r), cost W A s)
    = W r.count * ∑ σ : Perm ↥U, if Eligible (eligibleU q U r) σ
      then forestSum (rankU q U r) σ else 0 := by
  let T := Perm ↥U × (↥U → ↥U)
  let C : Finset T := univ.filter fun x => Choice q U r x.1 x.2
  have he : (∑ σ : Perm ↥U, if Eligible (eligibleU q U r) σ
      then forestSum (rankU q U r) σ else 0) =
      ∑ x ∈ C, (-1:ℝ)^((roots x.2).card + 1) := by
    unfold C T
    rw [sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro σ _
    by_cases hel : Eligible (eligibleU q U r) σ <;> simp [hel,Choice,forestSum]
  rw [he,mul_sum]
  symm
  have fits (x : T) := build_fits U r x.1 x.2
  have pt (x : T) (hx : x ∈ C) := ((fits x).part_iff hr).mpr (mem_filter.mp hx).2
  refine sum_bij (fun x _ => build U r x.1 x.2) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pt x hx⟩,frame_iff.mp (fits x).frame⟩
  · intro x _ y _ he
    have hy := fits y
    rw [← he] at hy
    exact Prod.ext ((fits x).inj hy).1 ((fits x).inj hy).2
  · intro s hs
    obtain ⟨hs',heq⟩ := mem_filter.mp hs
    have hpart := (mem_filter.mp hs').2
    obtain ⟨σ,p,h⟩ := extract hpart (frame_iff.mpr heq)
    exact ⟨(σ,p),mem_filter.mpr ⟨mem_univ _,(h.part_iff hr).mp hpart⟩,(build_fits U r σ p).unique h⟩
  · intro x hx
    rw [cost, count_eq hr (pt x hx) (fits x).frame, (fits x).nroots (pt x hx)]

theorem terminal_nonneg (hq : ∀ w, Function.Injective (q w)) (hw : ∀ v, 0 ≤ W v)
    (hn : 2 ≤ A.card) :
    0 ≤ ∑ r ∈ univ.filter (Valid q), W r.count * sTerm r.g r.S A := by
  have he : (∑ r ∈ univ.filter (Valid q), W r.count * sTerm r.g r.S A) =
      ∑ r ∈ univ.filter (fun r => Valid q r ∧ Terminal r.g r.S A), cost W A r := by
    simp only [sTerm, cost, mul_ite, mul_zero, ← sum_filter, filter_filter]
  rw [he]
  apply by_groups _ (fun r => core r.g A)
  intro s _
  rw [filter_filter]
  let B := core s.g A
  suffices he' : 0 ≤ ∑ r ∈ univ.filter (Part q A B), cost W A r by
    convert! he' using 3
    simp [Part,B,and_assoc]
  apply by_groups _ (key B)
  intro r hr
  have hr' := (mem_filter.mp hr).2
  rw [group_eq W hr']
  apply mul_nonneg (hw _)
  refine signed_forests _ _ ?_ (prefix_U q B r) ?_
  · intro w i j hij
    exact Subtype.ext (hq (r.μ w) hij)
  · rw [Fintype.card_coe, ← hr'.2.2]
    exact large_core hr'.2.1.dag hn

def score (r : Data ι) : ℝ :=
  (if r.S = ∅ then 0 else 1) - ∑ i ∈ r.S, if Sink r.g i then 1 else 0

/-- The exact inequality for arbitrary priorities and arbitrary nonnegative
    weights on the entire vector of marked indegrees. -/
theorem records_nonneg (hq : ∀ w, Function.Injective (q w)) (hw : ∀ v, 0 ≤ W v) :
    0 ≤ ∑ r ∈ univ.filter (Valid q), W r.count * score r := by
  simp only [score,score_decomp,mul_add,mul_sum,sum_add_distrib]
  apply add_nonneg
  · apply sum_nonneg
    intro r _
    exact mul_nonneg (hw _) (by split_ifs <;> simp)
  · rw [sum_comm]
    apply sum_nonneg
    intro A _
    by_cases h : 2 ≤ A.card
    · simp only [h,ite_true]
      exact terminal_nonneg W hq hw h
    · simp [h]

end KnuthDA.Rec
end

end KnuthRecordsSource

/- KnuthListCount -/
section KnuthListCountSource

open Finset Equiv
noncomputable section
open scoped Classical
namespace KnuthDA.ListCount
variable {n : ℕ} {L : Finset (Fin n)} {a k : Fin n} {P : Perm (Fin n)}

def Realizes (L : Finset (Fin n)) (a : Fin n) (P : Perm (Fin n)) : Prop :=
  ∀ i, i ∈ L ↔ P i < P a

lemma card_rank (h : Realizes L a P) : L.card = (P a).val := by
  rw [← Fin.card_Iio]
  exact card_equiv P (fun i => (h i).trans mem_Iio.symm)

lemma split_list (h : Realizes L a P) (hk : P a = k) :
    (∀ i, i ∈ L ↔ P i ∈ Iio k) ∧
    (∀ i, i ∈ (insert a L)ᶜ ↔ P i ∈ Ioi k) := by
  subst k
  refine ⟨fun i => (h i).trans mem_Iio.symm,fun i => ?_⟩
  rw [mem_compl,mem_insert,h,mem_Ioi]
  have he : i = a ↔ P i = P a := P.injective.eq_iff.symm
  rw [he]
  omega

theorem num_orders (ha : a ∉ L) :
    (univ.filter (Realizes L a)).card = L.card.factorial * (n-(L.card+1)).factorial := by
  have hl : L.card + 1 ≤ n := by
    simpa [ha] using card_le_univ (insert a L)
  let k : Fin n := ⟨L.card,hl⟩
  let R := (insert a L)ᶜ
  have hr : R.card = n - (L.card+1) := by simp [R, card_compl, ha]; omega
  have hl' : L.card = (Iio k).card := by rw [Fin.card_Iio]
  have hr' : R.card = (Ioi k).card := by
    rw [Fin.card_Ioi,hr]; change n - (L.card+1) = n - 1 - L.card; omega
  let X := {P : Perm (Fin n) // Realizes L a P}
  let Y := (↥L ≃ ↥(Iio k)) × (↥R ≃ ↥(Ioi k))
  have rank (x : X) : x.val a = k := Fin.ext (card_rank x.property).symm
  let f : X → Y := fun x =>
    (x.val.subtypeEquiv (split_list x.property (rank x)).1,
     x.val.subtypeEquiv (split_list x.property (rank x)).2)
  have finj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hl : i ∈ L
    · exact congrArg (fun z : Y => (z.1 ⟨i,hl⟩).val) h
    by_cases he : i = a
    · rw [he,rank x,rank y]
    have hi : i ∈ R := by simp [R,hl,he]
    exact congrArg (fun z : Y => (z.2 ⟨i,hi⟩).val) h
  have fsurj : Function.Surjective f := by
    rintro ⟨u,v⟩
    let g := fun i : Fin n => if h : i ∈ L then (u ⟨i,h⟩).val else
      if h : i ∈ R then (v ⟨i,h⟩).val else k
    have ga : g a = k := by simp [g,R,ha]
    have gu (i : ↥L) : g i = (u i).val := by simp [g,i.property]
    have gv (i : ↥R) : g i = (v i).val := by
      have h : i.val ∉ L := fun hi => mem_compl.mp i.property (mem_insert_of_mem hi)
      simp [g,h,i.property]
    have hg : Function.Surjective g := by
      intro j
      rcases lt_trichotomy j k with h|h|h
      · obtain ⟨i,he⟩ := u.surjective ⟨j, mem_Iio.mpr h⟩
        exact ⟨i,(gu i).trans (congrArg Subtype.val he)⟩
      · exact ⟨a,ga.trans h.symm⟩
      · obtain ⟨i,he⟩ := v.surjective ⟨j, mem_Ioi.mpr h⟩
        exact ⟨i,(gv i).trans (congrArg Subtype.val he)⟩
    let e := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hg,hg⟩
    have he : Realizes L a e := by
      intro i
      change i ∈ L ↔ g i < g a
      rw [ga]
      by_cases hi : i ∈ L
      · exact iff_of_true hi ((gu ⟨i,hi⟩).symm ▸ mem_Iio.mp (u ⟨i,hi⟩).property)
      have hn : ¬g i < k := by
        by_cases h : i ∈ R
        · rw [show g i = _ from gv ⟨i,h⟩]
          exact not_lt.mpr (mem_Ioi.mp (v ⟨i,h⟩).property).le
        simp [g,hi,h]
      exact iff_of_false hi hn
    exact ⟨⟨e,he⟩, Prod.ext (Equiv.ext fun i => Subtype.ext (gu i))
      (Equiv.ext fun i => Subtype.ext (gv i))⟩
  have eq := Fintype.card_congr (Equiv.ofBijective f ⟨finj,fsurj⟩)
  let L0 := Fintype.equivOfCardEq (show Fintype.card ↥L = Fintype.card ↥(Iio k) by simpa only [Fintype.card_coe] using hl')
  let R0 := Fintype.equivOfCardEq (show Fintype.card ↥R = Fintype.card ↥(Ioi k) by simpa only [Fintype.card_coe] using hr')
  unfold X Y at eq
  rwa [Fintype.card_subtype,Fintype.card_prod,Fintype.card_equiv L0,Fintype.card_equiv R0,
    Fintype.card_coe,Fintype.card_coe,hr] at eq

end KnuthDA.ListCount
end

end KnuthListCountSource

/- KnuthState -/
section KnuthStateSource

/- Pathwise facts for the unmodified Formal Conjectures transition. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}

abbrev Lists (n : ℕ) := Fin n → Equiv.Perm (Fin n)
abbrev State (n : ℕ) := ProposalState n

def pick (s : State n) : Option (Fin n) :=
  (List.finRange n).find? (fun m ↦ s.next m < n ∧ ∀ w, s.held w ≠ some m)

def vacant (s : State n) : Finset (Fin n) := univ.filter (fun w => s.held w = none)
def total (s : State n) : ℕ := ∑ i, s.next i
def init (n : ℕ) : State n := ⟨fun _ => 0, fun _ => none⟩
def run (p : Profile n) (t : ℕ) : State n := (proposalStep p)^[t] (init n)

theorem run_succ (p : Profile n) (t) :
    run p (t+1) = proposalStep p (run p t) := iterate_succ_apply' ..

theorem mem_vacant (s : State n) (w : Fin n) :
    w ∈ vacant s ↔ s.held w = none := by simp [vacant]

theorem picked {s : State n} {i : Fin n} (e : pick s = some i) :
    s.next i < n ∧ ∀ w, s.held w ≠ some i := by
  unfold pick at e
  simpa using List.find?_some e

theorem idle (p : Profile n) {s : State n} (e : pick s = none) :
    proposalStep p s = s := by
  unfold pick at e
  unfold proposalStep
  rw [e]

theorem next_step (p : Profile n) {s : State n} {i : Fin n} (e : pick s = some i) :
    (proposalStep p s).next = update s.next i (s.next i+1) := by
  have h := (picked e).1
  unfold pick at e
  unfold proposalStep
  rw [e]
  simp [h]

theorem next_ge (p : Profile n) (s : State n) (j : Fin n) :
    s.next j ≤ (proposalStep p s).next j := by
  cases e : pick s with
  | none => rw [idle p e]
  | some i =>
    rw [next_step p e]
    by_cases h : j = i <;> simp [h]

theorem total_step (p : Profile n) {s : State n} {i : Fin n} (e : pick s = some i) :
    total (proposalStep p s) = total s + 1 := by
  unfold total
  rw [next_step p e, sum_update_of_mem (mem_univ i)]
  have h := sum_update_of_mem (mem_univ i) s.next (s.next i)
  rw [Function.update_eq_self] at h
  omega

theorem vacant_step (p : Profile n) {s : State n} {i : Fin n}
    (e : pick s = some i) :
    vacant (proposalStep p s) = (vacant s).erase
      ((p.manRank i).symm ⟨s.next i, (picked e).1⟩) := by
  have h := (picked e).1
  let a := (p.manRank i).symm ⟨s.next i,h⟩
  change _ = (vacant s).erase a
  ext w
  rw [mem_vacant, mem_erase, mem_vacant]
  unfold pick at e
  unfold proposalStep
  rw [e]
  by_cases hw : w = a
  · subst w
    cases h0 : s.held a with
    | none => simp [h, a, show s.held ((p.manRank i).symm ⟨s.next i,h⟩) = none from h0]
    | some j =>
      by_cases hp : p.womanRank a i < p.womanRank a j
      · simp [h, a, show s.held ((p.manRank i).symm ⟨s.next i,h⟩) = some j from h0,
          show p.womanRank ((p.manRank i).symm ⟨s.next i,h⟩) i <
            p.womanRank ((p.manRank i).symm ⟨s.next i,h⟩) j from hp]
      · simp [h, a, show s.held ((p.manRank i).symm ⟨s.next i,h⟩) = some j from h0,
          show ¬ p.womanRank ((p.manRank i).symm ⟨s.next i,h⟩) i <
            p.womanRank ((p.manRank i).symm ⟨s.next i,h⟩) j from hp]
  · have hw' : w ≠ (p.manRank i).symm ⟨s.next i,h⟩ := hw
    simp only [hw, ne_eq, not_false_eq_true, true_and, dite_eq_left h]
    split <;> split_ifs <;> simp [hw']

def Valid (p : Profile n) (s : State n) : Prop :=
  ∀ w ∈ vacant s, ∀ i, s.next i ≤ (p.manRank i w).val

theorem valid (p : Profile n) (t : ℕ) : Valid p (run p t) := by
  induction t with
  | zero => intro w _ i; exact Nat.zero_le _
  | succ t ih =>
    rw [run_succ]
    cases e : pick (run p t) with
    | none => rw [idle p e]; exact ih
    | some i =>
      intro w hw j
      rw [vacant_step p e, mem_erase] at hw
      have h0 := ih w hw.2 j
      rw [next_step p e]
      by_cases hj : j = i
      · subst j
        rw [update_self]
        exact Nat.lt_of_le_of_ne h0 (fun he => hw.1
          ((p.manRank i).eq_symm_apply.mpr (Fin.ext he.symm)))
      · rw [update_of_ne hj]; exact h0

theorem full_of_idle {p : Profile n} {s : State n} (v : Valid p s) (e : pick s = none) :
    vacant s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro w hw
  have h : ∀ i : Fin n, ∃ a, s.held a = some i := by
    intro i
    by_contra! hn
    have hi : s.next i < n := lt_of_le_of_lt (v w hw i) (Fin.isLt _)
    have h0 := List.find?_eq_none.mp e i (List.mem_finRange i)
    simp [hi, hn] at h0
  choose g hg using h
  have inj : Injective g := by
    intro i j hij
    exact Option.some.inj ((hg i).symm.trans ((congrArg s.held hij).trans (hg j)))
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj w
  have hw' := (mem_vacant s w).mp hw
  rw [← hi, hg] at hw'
  contradiction

theorem progress (p : Profile n) (t : ℕ) :
    vacant (run p t) = ∅ ∨ total (run p t) = t := by
  induction t with
  | zero => right; simp [total,run,init]
  | succ t ih =>
    rw [run_succ]
    cases e : pick (run p t) with
    | none => rw [idle p e]; exact Or.inl (full_of_idle (valid p t) e)
    | some i =>
      rcases ih with h | h
      · left; rw [vacant_step p e, h]; simp
      · right; rw [total_step p e, h]

theorem terminal (p : Profile n) : vacant (run p (n*n)) = ∅ := by
  rcases progress p (n*n) with h | h
  · exact h
  apply eq_empty_of_forall_notMem
  intro w hw
  have hn := w.isLt
  have hlt : total (run p (n*n)) < ∑ _ : Fin n, n := by
    have : Nonempty (Fin n) := ⟨w⟩
    exact Finset.sum_lt_sum_of_nonempty univ_nonempty
      (fun j _ => lt_of_le_of_lt (valid p _ w hw j) (Fin.isLt _))
  simp [h] at hlt

theorem same_prefix {p p' : Profile n} (hq : p'.womanRank = p.womanRank)
    (t : ℕ) (hm : ∀ i (k : Fin n), k.val < (run p t).next i →
      (p'.manRank i).symm k = (p.manRank i).symm k) :
    run p' t = run p t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ] at hm
    have hs := ih (fun i k h => hm i k (lt_of_lt_of_le h (next_ge p _ i)))
    rw [run_succ, run_succ, hs]
    cases e : pick (run p t) with
    | none => rw [idle p e, idle p' e]
    | some i =>
      have h := (picked e).1
      have he := hm i ⟨_,h⟩ (by rw [next_step p e, update_self]; exact Nat.lt_succ_self _)
      unfold pick at e
      unfold proposalStep
      rw [e]
      simp only [dite_eq_left h, hq, he]
end KnuthDA

end KnuthStateSource

/- KnuthUniform -/
section KnuthUniformSource

/- Deferred decisions as identities of finite sums, using a rank transposition. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}

noncomputable section
def swapTail (i k l : Fin n) (P : Lists n) : Lists n :=
  update P i ((P i).trans (Equiv.swap k l))

lemma swap_twice (i k l : Fin n) (P : Lists n) :
    swapTail i k l (swapTail i k l P) = P := by
  funext j
  ext a
  by_cases he : j = i
  · subst j; simp [swapTail]
  · simp [swapTail, he]

lemma swap_keeps_state (Q P : Lists n) (t : ℕ) (i k l : Fin n)
    (hb : (run ⟨P,Q⟩ t).next i ≤ k.val) (hl : k ≤ l) :
    run ⟨swapTail i k l P, Q⟩ t = run ⟨P,Q⟩ t := by
  refine same_prefix (p := ⟨P,Q⟩) (p' := ⟨swapTail i k l P,Q⟩) rfl t ?_
  intro j a ha
  by_cases he : j = i
  · subst j
    have hk : a < k := Nat.lt_of_lt_of_le ha hb
    have hal := lt_of_lt_of_le hk hl
    simp [swapTail, Equiv.swap_apply_of_ne_of_ne hk.ne hal.ne]
  · simp [swapTail, he]

def hit (s : State n) (P : Lists n) (i k : Fin n) : ℝ :=
  if s.held ((P i).symm k) = none then 1 else 0

def reach (Q : Lists n) (t : ℕ) (s : State n) : Finset (Lists n) := by
  classical
  exact univ.filter fun P => run ⟨P,Q⟩ t = s

lemma mem_reach {Q P : Lists n} {t : ℕ} {s : State n} :
    P ∈ reach Q t s ↔ run ⟨P,Q⟩ t = s := by
  classical
  simp [reach]

lemma exchange (Q : Lists n) (t : ℕ) (s : State n) (i k l : Fin n)
    (hb : s.next i ≤ k.val) (hl : k ≤ l) :
    ∑ P ∈ reach Q t s, hit s P i k = ∑ P ∈ reach Q t s, hit s P i l := by
  have closed : ∀ P ∈ reach Q t s, swapTail i k l P ∈ reach Q t s := by
    intro P hp
    rw [mem_reach] at hp ⊢
    rw [swap_keeps_state Q P t i k l (by rw [hp]; exact hb) hl, hp]
  refine sum_nbij' (swapTail i k l) (swapTail i k l) closed closed
    (fun P _ => swap_twice ..) (fun P _ => swap_twice ..) ?_
  intro P _
  simp [hit, swapTail]

lemma all_slots (p : Profile n) (s : State n) (i k : Fin n)
    (hv : Valid p s) (hs : k.val = s.next i) :
    ∑ l ∈ Ici k, hit s p.manRank i l = ((vacant s).card : ℝ) := by
  have full : ∑ l : Fin n, hit s p.manRank i l = ((vacant s).card : ℝ) := by
    let f : Fin n → ℝ := fun w => if s.held w = none then 1 else 0
    change ∑ l : Fin n, f ((p.manRank i).symm l) = _
    rw [Equiv.sum_comp]
    simp [f, vacant]
  rw [← full]
  refine sum_subset (subset_univ _) ?_
  intro l _ hl
  rw [mem_Ici] at hl
  have he : s.held ((p.manRank i).symm l) ≠ none := by
    intro he
    have hm := hv _ ((mem_vacant ..).mpr he) i
    rw [Equiv.apply_symm_apply, ← hs] at hm
    exact hl hm
  simp [hit, he]

lemma hits_sum (Q : Lists n) (t : ℕ) (s : State n) (i k : Fin n)
    (hs : k.val = s.next i) :
    ((n - s.next i : ℕ) : ℝ) * (∑ P ∈ reach Q t s, hit s P i k) =
      ((reach Q t s).card : ℝ) * ((vacant s).card : ℝ) := by
  calc
    _ = ∑ _ ∈ Ici k, ∑ P ∈ reach Q t s, hit s P i k := by
      rw [sum_const, nsmul_eq_mul, Fin.card_Ici, hs]
    _ = ∑ l ∈ Ici k, ∑ P ∈ reach Q t s, hit s P i l :=
      sum_congr rfl (fun l hl => exchange Q t s i k l hs.ge (mem_Ici.mp hl))
    _ = ∑ _ ∈ reach Q t s, ((vacant s).card : ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro P hp
      exact all_slots ⟨P,Q⟩ s i k (by rw [← mem_reach.mp hp]; exact valid _ _) hs
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem by_state (Q : Lists n) (t : ℕ) (f g : Lists n → ℝ)
    (h : ∀ s : State n, (∑ P ∈ reach Q t s, f P) = ∑ P ∈ reach Q t s, g P) :
    (∑ P, f P) = ∑ P, g P := by
  classical
  let F : Lists n → State n := fun P => run ⟨P,Q⟩ t
  have hm : ∀ P ∈ (univ : Finset (Lists n)), F P ∈ univ.image F :=
    fun _ hp => mem_image_of_mem F hp
  rw [← sum_fiberwise_of_maps_to hm f, ← sum_fiberwise_of_maps_to hm g]
  exact sum_congr rfl (fun s _ => h s)

end
end KnuthDA

end KnuthUniformSource

/- KnuthBalance -/
section KnuthBalanceSource

/- A finite, exact reduction of the expected number of proposals.
The weight of an application in a round with u empty seats is 1/(u+1).
The last application in that round incurs an additional deduction r/(u+1),
where r counts all applications by its author up to and including that one. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}

noncomputable section
def base (n u : ℕ) : ℝ := (n + 1 : ℝ) * ((harmonic (u+1) : ℝ) - 1)

def potential (s : State n) : ℝ := (total s : ℝ) + base n (vacant s).card

def payment (P : Lists n) (s : State n) : ℝ :=
  if h : ∃ i, pick s = some i then
    let i := h.choose
    (1 - ((s.next i : ℝ) + 1) * hit s P i ⟨_,(picked h.choose_spec).1⟩) /
      ((vacant s).card + 1 : ℝ)
  else 0

lemma payment_some (P : Lists n) (s : State n) {i : Fin n} (e : pick s = some i) :
    payment P s = (1 - ((s.next i : ℝ)+1) * hit s P i ⟨_,(picked e).1⟩) /
      ((vacant s).card + 1 : ℝ) := by
  have h : ∃ j, pick s = some j := ⟨i,e⟩
  have he : h.choose = i := Option.some.inj (h.choose_spec.symm.trans e)
  unfold payment
  rw [dite_eq_left h]
  simp only [he]

lemma payment_none (P : Lists n) (s : State n) (e : pick s = none) :
    payment P s = 0 := by simp [payment, e]

lemma base_step (n u : ℕ) :
    base n (u+1) = base n u + ((n:ℝ)+1)/((u:ℝ)+1+1) := by
  unfold base
  rw [harmonic_succ (u+1)]
  push_cast
  ring

lemma base_erase (n u : ℕ) (h : 0 < u) :
    base n (u-1) = base n u - ((n:ℝ)+1)/((u:ℝ)+1) := by
  cases u with
  | zero => contradiction
  | succ u =>
    rw [Nat.succ_sub_one, base_step n u]
    push_cast
    ring

lemma change_potential (p : Profile n) (s : State n) {i} (e : pick s = some i) :
    potential (proposalStep p s) - potential s =
      1 - ((n:ℝ)+1) * hit s p.manRank i ⟨_,(picked e).1⟩ / ((vacant s).card+1 : ℝ) := by
  let a := (p.manRank i).symm ⟨s.next i,(picked e).1⟩
  unfold potential
  rw [total_step p e, vacant_step p e]
  unfold hit
  by_cases h : a ∈ vacant s
  · rw [card_erase_of_mem h, ite_eq_left ((mem_vacant ..).mp h),
        base_erase _ _ (card_pos.mpr ⟨a,h⟩)]
    push_cast
    ring
  · rw [erase_eq_of_notMem h, ite_eq_right (mt (mem_vacant ..).mpr h)]
    push_cast
    ring

lemma scalar (a b c d x : ℝ) (hd : 0 ≤ d) (hx : (a-b)*x = c*d) :
    c - (a+1)*x/(d+1) = (c - (b+1)*x)/(d+1) := by
  have hne : d+1 ≠ 0 := by positivity
  field_simp
  linarith

lemma fiber_balance (Q : Lists n) (t : ℕ) (s : State n) :
    ∑ P ∈ reach Q t s, (potential (proposalStep ⟨P,Q⟩ s) - potential s) =
    ∑ P ∈ reach Q t s, payment P s := by
  cases e : pick s with
  | none => simp [idle _ e, payment_none _ _ e]
  | some i =>
    have h := hits_sum Q t s i ⟨_,(picked e).1⟩ rfl
    rw [Nat.cast_sub (picked e).1.le] at h
    simp only [change_potential _ _ e, payment_some _ _ e, sum_sub_distrib, ← sum_div,
      ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    exact scalar _ _ _ _ _ (by positivity) h

lemma step_balance (Q : Lists n) (t : ℕ) :
    ∑ P : Lists n, (potential (run ⟨P,Q⟩ (t+1)) - potential (run ⟨P,Q⟩ t)) =
    ∑ P : Lists n, payment P (run ⟨P,Q⟩ t) := by
  apply by_state Q t
  intro s
  apply Eq.trans _ (Eq.trans (fiber_balance Q t s) _)
  · apply sum_congr rfl
    intro P hp
    rw [run_succ,mem_reach.mp hp]
  · apply sum_congr rfl
    intro P hp
    rw [mem_reach.mp hp]

lemma start_potential (p : Profile n) :
    potential (run p 0) = ((n:ℝ)+1) * (harmonic n : ℝ) - n := by
  have hv : vacant (init n) = univ := by ext w; simp [mem_vacant, init]
  change ((total (init n) : ℕ) : ℝ) + base n (vacant (init n)).card = _
  rw [hv,card_univ,Fintype.card_fin]
  have ht : total (init n) = 0 := by simp [total, init]
  rw [ht]
  unfold base
  rw [harmonic_succ]
  push_cast
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma end_potential (p : Profile n) :
    potential (run p (n*n)) = (numProposals p : ℝ) := by
  unfold potential
  rw [terminal,card_empty]
  have hz : base n 0 = 0 := by simp [base, harmonic_succ]
  rw [hz,add_zero]
  rfl

def excess (Q : Lists n) : ℝ :=
  ∑ t ∈ range (n*n), ∑ P : Lists n, payment P (run ⟨P,Q⟩ t)

theorem exact_sum (Q : Lists n) :
    (∑ P : Lists n, (numProposals ⟨P,Q⟩ : ℝ)) -
    (Fintype.card (Lists n) : ℝ) * (((n:ℝ) + 1) * (harmonic n : ℝ) - n) =
    excess Q := by
  unfold excess
  simp_rw [← step_balance]
  rw [sum_comm]
  have h : ∀ P : Lists n, (∑ t ∈ range (n*n),
      (potential (run ⟨P,Q⟩ (t+1)) - potential (run ⟨P,Q⟩ t))) =
      (numProposals ⟨P,Q⟩ : ℝ) - (((n:ℝ) + 1) * (harmonic n : ℝ) - n) := by
    intro P
    rw [sum_range_sub (fun t => potential (run ⟨P,Q⟩ t)),end_potential,start_potential]
  simp_rw [h]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]

theorem equivalent (Q : Lists n) :
    ((n:ℝ)+1) * (harmonic n : ℝ) - n ≤
      (∑ P : Lists n, (numProposals ⟨P,Q⟩ : ℝ)) / Fintype.card (Lists n)
    ↔ 0 ≤ excess Q := by
  have hc : 0 < (Fintype.card (Lists n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hc, ← exact_sum, sub_nonneg, mul_comm]

end
end KnuthDA

end KnuthBalanceSource

/- KnuthQueue -/
section KnuthQueueSource

/- Who can be active after a proposal in the least-index scheduler. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}

def Free (s : State n) (i : Fin n) : Prop := ∀ w, s.held w ≠ some i

structure Good (s : State n) : Prop where
  uniq : ∀ a b i, s.held a = some i → s.held b = some i → a = b
  used : ∀ a i, s.held a = some i → 0 < s.next i
  earlier : ∀ i j, i < j → 0 < s.next j → 0 < s.next i
  only : ∀ i j, Free s i → Free s j → 0 < s.next i → 0 < s.next j → i = j

lemma seat_exists {s : State n} (g : Good s) {i} (f : Free s i) :
    ∃ w, w ∈ vacant s := by
  by_contra! he
  have h : ∀ w, ∃ j, s.held w = some j := by
    intro w
    cases e : s.held w with
    | none => exact False.elim (he w ((mem_vacant ..).mpr e))
    | some j => exact ⟨j,rfl⟩
  choose b hb using h
  have hinj : Injective b := fun a c heq =>
    g.uniq a c (b c) ((hb a).trans (congrArg some heq)) (hb c)
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hinj i
  exact f a ((hb a).trans (congrArg some ha))

lemma pick_min {s : State n} {i j} (e : pick s = some i)
    (fj : Free s j) (hj : s.next j < n) : i ≤ j := by
  let test := fun a => decide (s.next a < n ∧ ∀ w, s.held w ≠ some a)
  have et : test j = true := by simp [test,show ∀ w, s.held w ≠ some j from fj,hj]
  change (List.finRange n).find? test = some i at e
  obtain ⟨_,as,bs,he,ha⟩ := List.find?_eq_some_iff_append.mp e
  have hm := List.mem_finRange j
  have hp := List.pairwise_le_finRange n
  rw [he,List.mem_append,List.mem_cons] at hm
  rw [he,List.pairwise_append] at hp
  rcases hm with hm|hm|hm
  · have hz := ha j hm
    simp [et] at hz
  · exact le_of_eq hm.symm
  · exact (List.pairwise_cons.mp hp.2.1).1 j hm

lemma least {s : State n} {p : Profile n} (g : Good s) (v : Valid p s)
    {i j} (e : pick s = some i) (fj : Free s j) : i ≤ j := by
  obtain ⟨a,ha⟩ := seat_exists g fj
  exact pick_min e fj (lt_of_le_of_lt (v a ha j) (Fin.isLt _))

lemma others_zero {s : State n} {p : Profile n} (g : Good s) (v : Valid p s)
    {i j} (e : pick s = some i) (fj : Free s j) (hn : j ≠ i) : s.next j = 0 := by
  have hlt := lt_of_le_of_ne (least g v e fj) (Ne.symm hn)
  by_contra! h
  have hp := Nat.pos_of_ne_zero h
  exact hn (g.only j i fj (picked e).2 hp (g.earlier i j hlt hp))

def accept (p : Profile n) (s : State n) (i a : Fin n) : Bool :=
  match s.held a with
  | none => true
  | some j => decide (p.womanRank a i < p.womanRank a j)

lemma holds_step (p : Profile n) {s : State n} {i} (e : pick s = some i)
    {a} (ha : (p.manRank i).symm ⟨_,(picked e).1⟩ = a) :
    (proposalStep p s).held =
      if accept p s i a then update s.held a (some i) else s.held := by
  have hi := (picked e).1
  unfold pick at e
  unfold proposalStep
  rw [e]
  simp only [dite_eq_left hi,ha]
  rfl

lemma good_step {s : State n} {p : Profile n} (g : Good s) (v : Valid p s) :
    Good (proposalStep p s) := by
  cases e : pick s with
  | none => rw [idle p e]; exact g
  | some i =>
    let a := (p.manRank i).symm ⟨_,(picked e).1⟩
    have ha := holds_step p e (a := a) rfl
    have hi := (picked e).2
    have ne := next_step p e
    have current : 0 < (proposalStep p s).next i := by simp [ne]
    have oldOrCur : ∀ j, 0 < (proposalStep p s).next j → 0 < s.next j ∨ j = i := by
      intro j hj
      by_cases h : j = i
      · exact Or.inr h
      · exact Or.inl (by simpa [ne,h] using hj)
    have onlyNew : ∀ j, Free (proposalStep p s) j → 0 < (proposalStep p s).next j →
        if accept p s i a then s.held a = some j else j = i := by
      intro j fj hj
      unfold Free at fj
      simp only [ha] at fj
      by_cases h : accept p s i a = true
      · rw [ite_eq_left h]
        simp only [ite_eq_left h] at fj
        have hji : j ≠ i := by
          rintro rfl
          exact fj a (by simp)
        by_contra hn
        have f : Free s j := by
          intro b
          by_cases he : b = a
          · exact he.symm ▸ hn
          · simpa [he] using fj b
        have hz := others_zero g v e f hji
        simp [ne,hji,hz] at hj
      · rw [ite_eq_right h]
        simp only [ite_eq_right h] at fj
        by_contra hn
        have hz := others_zero g v e fj hn
        simp [ne,hn,hz] at hj
    constructor
    · intro b c j hb hc
      rw [ha] at hb hc
      by_cases h : accept p s i a = true
      · rw [ite_eq_left h] at hb hc
        by_cases hb' : b = a <;> by_cases hc' : c = a
        · exact hb'.trans hc'.symm
        · simp [hb'] at hb
          subst j
          exact False.elim (hi c (by simpa [hc'] using hc))
        · simp [hc'] at hc
          subst j
          exact False.elim (hi b (by simpa [hb'] using hb))
        · exact g.uniq b c j (by simpa [hb'] using hb) (by simpa [hc'] using hc)
      · rw [ite_eq_right h] at hb hc
        exact g.uniq b c j hb hc
    · intro b j hb
      have aux : s.held b = some j → 0 < (proposalStep p s).next j :=
        fun hh => lt_of_lt_of_le (g.used b j hh) (next_ge p s j)
      rw [ha] at hb
      split at hb
      · by_cases he : b = a
        · simp [he] at hb
          exact hb ▸ current
        · exact aux (by simpa [he] using hb)
      · exact aux hb
    · intro b c hbc hc
      rcases oldOrCur c hc with h | rfl
      · exact lt_of_lt_of_le (g.earlier b c hbc h) (next_ge p s b)
      · have hbf : ¬ Free s b := fun f => (not_le.mpr hbc) (least g v e f)
        unfold Free at hbf
        push Not at hbf
        obtain ⟨w,hw⟩ := hbf
        exact lt_of_lt_of_le (g.used w b hw) (next_ge p s b)
    · intro b c fb fc hb hc
      have eb := onlyNew b fb hb
      have ec := onlyNew c fc hc
      split_ifs at eb ec
      · exact Option.some.inj (eb.symm.trans ec)
      · exact eb.trans ec.symm

theorem good (p : Profile n) (t : ℕ) : Good (run p t) := by
  induction t with
  | zero =>
    change Good (init n)
    constructor <;> simp [init]
  | succ t ih =>
    rw [run_succ]
    exact good_step ih (valid p t)

lemma picked_of_busy {s : State n} {p : Profile n} (g : Good s) (v : Valid p s)
    {i} (f : Free s i) (h : 0 < s.next i) : pick s = some i := by
  cases e : pick s with
  | none =>
    obtain ⟨w,hw⟩ := seat_exists g f
    rw [full_of_idle v e] at hw
    contradiction
  | some j =>
    by_cases he : i = j
    · rw [he]
    · have := others_zero g v e f he
      omega

end KnuthDA

end KnuthQueueSource

/- KnuthClock -/
section KnuthClockSource

/- Total expected cost in harmonic time, without an extra school. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}
noncomputable section

def elapsed (n r : ℕ) : ℝ := ∑ t ∈ range r, 1 / ((n-t : ℕ) : ℝ)
def clock (s : State n) : ℝ := (∑ i, elapsed n (s.next i)) + harmonic (vacant s).card

lemma clock_step (p : Profile n) {s : State n} {i} (e : pick s = some i)
    (hu : 0 < (vacant s).card) :
    clock (proposalStep p s) - clock s =
      1 / ((n-s.next i : ℕ) : ℝ) - hit s p.manRank i ⟨_,(picked e).1⟩ / (vacant s).card := by
  let f := fun j => elapsed n (s.next j)
  have aux : (fun j => elapsed n ((proposalStep p s).next j)) =
      update f i (elapsed n (s.next i+1)) := by
    funext j
    by_cases hh : j = i <;> simp [next_step _ e,hh,f]
  let w := (p.manRank i).symm ⟨_,(picked e).1⟩
  have hs : elapsed n (s.next i+1) = elapsed n (s.next i) + 1 / ((n-s.next i : ℕ) : ℝ) :=
    sum_range_succ ..
  unfold clock
  rw [aux,sum_update_of_mem (mem_univ i),hs,vacant_step _ e]
  have hf : (∑ j, elapsed n (s.next j)) = elapsed n (s.next i) + ∑ j ∈ univ.erase i, f j :=
    (add_sum_erase _ f (mem_univ i)).symm
  rw [hf,sdiff_singleton_eq_erase]
  unfold hit
  by_cases hw : w ∈ vacant s
  · have hu' : (harmonic (vacant s).card : ℝ) =
        (harmonic ((vacant s).card - 1) : ℝ) + 1 / ((vacant s).card : ℝ) := by
      have h := harmonic_succ ((vacant s).card-1)
      rw [Nat.sub_add_cancel hu] at h
      rw [h]
      push_cast
      ring
    rw [card_erase_of_mem hw, ite_eq_left ((mem_vacant ..).mp hw),hu']
    ring
  · rw [erase_eq_of_notMem hw,ite_eq_right (mt (mem_vacant ..).mpr hw)]
    ring

lemma clock_same (Q : Lists n) (t : ℕ) :
    (∑ P : Lists n, clock (run ⟨P,Q⟩ (t+1))) = ∑ P : Lists n, clock (run ⟨P,Q⟩ t) := by
  apply by_state Q t
  intro s
  by_cases hz : (reach Q t s).Nonempty
  · obtain ⟨P,hP⟩ := hz
    have hs := mem_reach.mp hP
    rw [← sub_eq_zero, ← sum_sub_distrib]
    have aux : ∀ R ∈ reach Q t s,
        clock (run ⟨R,Q⟩ (t+1)) - clock (run ⟨R,Q⟩ t) =
        clock (proposalStep ⟨R,Q⟩ s) - clock s :=
      fun R hR => by rw [run_succ,mem_reach.mp hR]
    rw [sum_congr rfl aux]
    cases e : pick s with
    | none => simp [idle _ e]
    | some i =>
      have hg : Good s := hs ▸ good ⟨P,Q⟩ t
      have hu := card_pos.mpr (seat_exists hg (picked e).2)
      have a : 0 < ((vacant s).card : ℝ) := by exact_mod_cast hu
      have b : 0 < ((n-s.next i : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt (picked e).1
      have h := hits_sum Q t s i ⟨_,(picked e).1⟩ rfl
      simp_rw [clock_step _ e hu]
      rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,sub_eq_zero]
      rw [mul_one, ← sum_div, div_eq_div_iff b.ne' a.ne']
      linarith only [h]
  · rw [not_nonempty_iff_eq_empty.mp hz]; simp

theorem clock_total (Q : Lists n) :
    (∑ P : Lists n, ∑ i, elapsed n ((run ⟨P,Q⟩ (n*n)).next i)) =
      (Fintype.card (Lists n) : ℝ) * harmonic n := by
  have aux : ∀ t, (∑ P : Lists n, clock (run ⟨P,Q⟩ t)) =
      (Fintype.card (Lists n) : ℝ) * harmonic n := by
    intro t
    induction t with
    | zero =>
      have hv : vacant (init n) = univ := by ext w; simp [mem_vacant,init]
      change (∑ _P : Lists n, clock (init n)) = _
      unfold clock
      rw [hv]
      simp [init,elapsed]
    | succ t ih => rw [clock_same,ih]
  simpa [clock,terminal] using aux (n*n)

end
end KnuthDA

end KnuthClockSource

/- KnuthCertificate -/
section KnuthCertificateSource

/- A characterization of the output independent of the order of proposals. -/
open Finset Function StableMarriage

namespace KnuthDA
variable {n : ℕ}

structure Faithful (p : Profile n) (s : State n) : Prop where
  last : ∀ w i, s.held w = some i → (p.manRank i w).val + 1 = s.next i
  best : ∀ w i, (p.manRank i w).val < s.next i →
    ∃ j, s.held w = some j ∧ p.womanRank w j ≤ p.womanRank w i

lemma faithful_step {p : Profile n} {s : State n} (f : Faithful p s) :
    Faithful p (proposalStep p s) := by
  cases e : pick s with
  | none => rw [idle p e]; exact f
  | some i =>
    let a := (p.manRank i).symm ⟨_,(picked e).1⟩
    have ha : (p.manRank i a).val = s.next i := by simp [a]
    have hh := holds_step p e (a := a) rfl
    have ne := next_step p e
    have keep : ∀ w j, s.held w = some j →
        ∃ k, (proposalStep p s).held w = some k ∧ p.womanRank w k ≤ p.womanRank w j := by
      intro w j h
      rw [hh]
      by_cases hw : w = a
      · subst w
        by_cases hlt : p.womanRank a i < p.womanRank a j
        · exact ⟨i,by simp [accept,h,hlt], hlt.le⟩
        · exact ⟨j,by simp [accept,h,hlt], le_rfl⟩
      · exact ⟨j,by split <;> simp [hw,h], le_rfl⟩
    constructor
    · intro w j hj
      have old : s.held w = some j → (p.manRank j w).val + 1 = (proposalStep p s).next j := by
        intro hj'
        have hji : j ≠ i := by rintro rfl; exact (picked e).2 w hj'
        rw [ne,update_of_ne hji,f.last w j hj']
      rw [hh] at hj
      split at hj
      · by_cases hw : w = a
        · subst w
          simp at hj
          subst j
          rw [ne,update_self,ha]
        · exact old (by simpa [hw] using hj)
      · exact old hj
    · intro w j hj
      by_cases he : (p.manRank j w).val < s.next j
      · obtain ⟨b,hb,hb'⟩ := f.best w j he
        obtain ⟨k,hk,hk'⟩ := keep w b hb
        exact ⟨k,hk,hk'.trans hb'⟩
      have hji : j = i := by
        by_contra hn
        rw [ne,update_of_ne hn] at hj
        exact he hj
      subst j
      rw [ne,update_self] at hj
      have hw : w = a := (p.manRank i).injective (Fin.ext (by omega))
      subst w
      rw [hh]
      cases ho : s.held a with
      | none => exact ⟨i,by simp [accept,ho],le_rfl⟩
      | some j =>
        by_cases hlt : p.womanRank a i < p.womanRank a j
        · exact ⟨i,by simp [accept,ho,hlt],le_rfl⟩
        · exact ⟨j,by simp [accept,ho,hlt],le_of_not_gt hlt⟩

lemma faithful (p : Profile n) (t : ℕ) : Faithful p (run p t) := by
  induction t with
  | zero => change Faithful p (init n); constructor <;> simp [init]
  | succ t ih => rw [run_succ]; exact faithful_step ih

def Certificate (p : Profile n) (r : Fin n → ℕ) : Prop :=
  ∀ i, ∃ w, (p.manRank i w).val + 1 = r i ∧
    ∀ j, (p.manRank j w).val < r j → p.womanRank w i ≤ p.womanRank w j

abbrev result (p : Profile n) := (deferredAcceptance p).next

lemma certificate (p : Profile n) : Certificate p (result p) := by
  intro i
  let s := run p (n*n)
  have h : ¬Free s i := by
    intro hf
    obtain ⟨a,ha⟩ := seat_exists (good p _) hf
    rw [terminal] at ha
    contradiction
  unfold Free at h
  push Not at h
  obtain ⟨w,hw⟩ := h
  have H := faithful p (n*n)
  refine ⟨w,H.last w i hw,?_⟩
  intro j hj
  obtain ⟨k,hk,hk'⟩ := H.best w j hj
  have : k = i := Option.some.inj (hk.symm.trans hw)
  exact this ▸ hk'

lemma least_prefix {p : Profile n} {r : Fin n → ℕ} (h : Certificate p r) (t : ℕ) :
    ∀ i, (run p t).next i ≤ r i := by
  induction t with
  | zero => exact fun _ => Nat.zero_le _
  | succ t ih =>
    rw [run_succ]
    cases e : pick (run p t) with
    | none => rw [idle p e]; exact ih
    | some i =>
      rw [next_step p e]
      intro j
      by_cases he : j = i
      · subst j
        rw [update_self]
        by_contra! hx
        obtain ⟨w,hw,hbest⟩ := h i
        obtain ⟨k,hk,hk'⟩ := (faithful p t).best w i (by omega)
        have hj := (faithful p t).last w k hk
        have hk'' := hbest k (by have := ih k; omega)
        have hki := (p.womanRank w).injective (le_antisymm hk' hk'')
        exact (picked e).2 w (hki ▸ hk)
      · rw [update_of_ne he]; exact ih j

theorem least_result {p : Profile n} {r : Fin n → ℕ} (h : Certificate p r) :
    result p ≤ r := least_prefix h (n*n)

def renamed (p : Profile n) (σ : Equiv.Perm (Fin n)) : Profile n :=
  ⟨fun i => p.manRank (σ i), fun w => σ.trans (p.womanRank w)⟩

lemma certificate_rename (p : Profile n) (σ : Equiv.Perm (Fin n)) (r : Fin n → ℕ) :
    Certificate (renamed p σ) (r ∘ σ) ↔ Certificate p r := by
  constructor
  · intro h i
    obtain ⟨a,rfl⟩ := σ.surjective i
    obtain ⟨w,hw,hk⟩ := h a
    refine ⟨w,hw,?_⟩
    intro j
    obtain ⟨b,rfl⟩ := σ.surjective j
    exact hk b
  · intro h i
    obtain ⟨w,hw,hk⟩ := h (σ i)
    exact ⟨w,hw,fun j => hk (σ j)⟩

theorem result_rename (p : Profile n) (σ : Equiv.Perm (Fin n)) :
    result (renamed p σ) = result p ∘ σ := by
  apply le_antisymm (least_result ((certificate_rename ..).mpr (certificate p)))
  let r := result (renamed p σ) ∘ σ.symm
  have hc : Certificate p r := by
    apply (certificate_rename p σ r).mp
    simpa [r, Function.comp_def] using certificate (renamed p σ)
  intro i
  simpa [r] using least_result hc (σ i)

theorem num_rename (p : Profile n) (σ : Equiv.Perm (Fin n)) :
    numProposals (renamed p σ) = numProposals p := by
  change ∑ i, result (renamed p σ) i = ∑ i, result p i
  rw [result_rename]
  exact Equiv.sum_comp σ (result p)

end KnuthDA

end KnuthCertificateSource

/- KnuthBlock -/
section KnuthBlockSource

/- A pair with a common set of higher-priority applicants can compete directly
at at most one seat. The relevant seat is independent of the pair's tie-breaks. -/
open Finset Function StableMarriage

namespace KnuthDA
variable {n : ℕ} {a b : Fin n} {P Q R : Lists n} {H : Fin n → Prop}

def Duo (a b i : Fin n) := i = a ∨ i = b

structure Block (a b : Fin n) (H : Fin n → Prop) (Q : Lists n) : Prop where
  diff : a ≠ b
  ahead : ∀ w i j, H i → Duo a b j → Q w i < Q w j
  behind : ∀ w i j, ¬ H i → ¬ Duo a b i → Duo a b j → Q w j < Q w i

def Agree (a b : Fin n) (Q R : Lists n) : Prop :=
  ∀ w i j, (Duo a b i → Duo a b j → False) → (Q w i ≤ Q w j ↔ R w i ≤ R w j)

lemma Block.disjoint (h : Block a b H Q) (i) (hi : Duo a b i) : ¬ H i :=
  fun hf => (h.ahead a i i hf hi).false

lemma Block.upper (h : Block a b H Q) (w i j) (hi : H i) (hj : Q w j < Q w i) : H j := by
  by_contra hf
  by_cases hm : Duo a b j
  · exact (h.ahead w i j hi hm).not_ge hj.le
  · exact (h.ahead w i a hi (.inl rfl)).not_ge
      (lt_trans (h.behind w j a hf hm (.inl rfl)) hj).le

lemma Agree.symm (e : Agree a b Q R) : Agree a b R Q :=
  fun w i j h => (e w i j h).symm

abbrev ranks (P Q : Lists n) := result ⟨P,Q⟩

lemma front_le (h : Block a b H Q) (e : Agree a b Q R) (P : Lists n) :
    ∀ t i, H i → (run ⟨P,Q⟩ t).next i ≤ ranks P R i := by
  intro t
  induction t with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ t ih =>
    rw [run_succ]
    cases hp : pick (run ⟨P,Q⟩ t) with
    | none => rw [idle _ hp]; exact ih
    | some i =>
      rw [next_step _ hp]
      intro j hj
      by_cases he : j = i
      · subst j
        rw [update_self]
        by_contra! hx
        obtain ⟨w,hw,hbest⟩ := certificate ⟨P,R⟩ i
        change (P i w).val + 1 = ranks P R i at hw
        obtain ⟨k,hk,hk'⟩ := (faithful ⟨P,Q⟩ t).best w i
          (show (P i w).val < _ from by omega)
        have hne : k ≠ i := by rintro rfl; exact (picked hp).2 w hk
        have hlt := lt_of_le_of_ne hk' ((Q w).injective.ne hne)
        have hf := h.upper w i k hj hlt
        have hl : (P k w).val + 1 = _ := (faithful ⟨P,Q⟩ t).last w k hk
        have hz : (P k w).val < ranks P R k := by have := ih k hf; omega
        exact hlt.not_ge ((e w i k (fun hh _ => h.disjoint i hh hj)).mpr (hbest k hz))
      · rw [update_of_ne he]; exact ih j hj

def Available (P Q : Lists n) (H : Fin n → Prop) (w : Fin n) : Prop :=
  ∀ i, H i → ranks P Q i ≤ (P i w).val

lemma available_eq (h : Block a b H Q) (g : Block a b H R) (e : Agree a b Q R)
    (P : Lists n) : Available P Q H = Available P R H := by
  funext w
  exact propext ⟨fun hq i hi => (front_le g e.symm P (n*n) i hi).trans (hq i hi),
    fun hr i hi => (front_le h e P (n*n) i hi).trans (hr i hi)⟩

def Seat (P Q : Lists n) (i w : Fin n) : Prop :=
  (P i w).val + 1 = ranks P Q i ∧
  ∀ j, (P j w).val < ranks P Q j → Q w i ≤ Q w j

lemma seat (P Q : Lists n) (i) : ∃ w, Seat P Q i w := certificate ⟨P,Q⟩ i

lemma seat_open (h : Block a b H Q) {i w} (hi : Duo a b i) (hw : Seat P Q i w) :
    Available P Q H w := by
  intro j hj
  exact le_of_not_gt fun hlt => (h.ahead w j i hj hi).not_ge (hw.2 j hlt)

lemma available_taken (h : Block a b H Q) {i w} (hi : Duo a b i)
    (hw : Available P Q H w) (hp : (P i w).val < ranks P Q i) :
    ∃ j, Duo a b j ∧ (P j w).val + 1 = ranks P Q j := by
  have hf := faithful ⟨P,Q⟩ (n*n)
  obtain ⟨j,hj,hbest⟩ := hf.best w i hp
  have he : (P j w).val + 1 = ranks P Q j := hf.last w j hj
  refine ⟨j,?_,he⟩
  by_contra hn
  have hn' : ¬H j := fun hu => by have := hw j hu; omega
  exact (h.behind w j i hn' hn hi).not_ge hbest

lemma no_trade (h : Block a b H Q) {w z}
    (hw : Available P Q H w) (hz : Available P Q H z)
    (ha : (P a w).val + 1 = ranks P Q a) (hb : (P b z).val + 1 = ranks P Q b)
    (ha' : P a z < P a w) (hb' : P b w < P b z) : False := by
  let r := update (update (ranks P Q) a ((P a z).val+1)) b ((P b w).val+1)
  have ra : r a = (P a z).val+1 := by simp [r,h.diff]
  have rb : r b = (P b w).val+1 := by simp [r]
  have re : ∀ i, ¬Duo a b i → r i = ranks P Q i := by
    intro i hi
    simp [Duo] at hi
    simp [r,hi]
  have le : ∀ i, r i ≤ ranks P Q i := by
    intro i
    by_cases he : Duo a b i
    · rcases he with rfl|rfl <;> omega
    · exact (re i he).le
  have check : ∀ t, Available P Q H t → ∀ i, Duo a b i →
      ∀ j, (P j t).val < r j → ¬ Duo a b j → Q t i ≤ Q t j := by
    intro t ht i hi j hj hn
    exact (h.behind t j i (fun hf => (not_lt.mpr (ht j hf)) (hj.trans_le (le j))) hn hi).le
  have hc : Certificate ⟨P,Q⟩ r := by
    intro i
    by_cases he : Duo a b i
    · rcases he with he|he <;> subst i
      · refine ⟨z,ra.symm,?_⟩
        intro j hj
        change (P j z).val < r j at hj
        by_cases hj' : Duo a b j
        · rcases hj' with h'|h' <;> subst j
          · exact le_rfl
          · omega
        exact check z hz _ (.inl rfl) j hj hj'
      · refine ⟨w,rb.symm,?_⟩
        intro j hj
        change (P j w).val < r j at hj
        by_cases hj' : Duo a b j
        · rcases hj' with h'|h' <;> subst j
          · omega
          · exact le_rfl
        exact check w hw _ (.inr rfl) j hj hj'
    · obtain ⟨t,ht,hb0⟩ := seat P Q i
      exact ⟨t, ht.trans (re i he).symm, fun j hj => hb0 j (hj.trans_le (le j))⟩
  have hc' : ranks P Q a ≤ r a := least_result hc a
  omega

end KnuthDA

end KnuthBlockSource

/- KnuthMenu -/
section KnuthMenuSource

/- The menu property for the upstream finite algorithm. The last member of
an improving coalition to pass their other school cannot be free. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ} {P Q R : Lists n}

lemma run_le_end (P Q : Lists n) (t : ℕ) (i) :
    (run ⟨P,Q⟩ t).next i ≤ ranks P Q i :=
  least_prefix (certificate ⟨P,Q⟩) t i

lemma seat_unique {i j w} (hi : Seat P Q i w) (hj : Seat P Q j w) : i = j := by
  have ha := hi.1
  have hb := hj.1
  exact (Q w).injective (le_antisymm (hi.2 j (by omega)) (hj.2 i (by omega)))

lemma seat_injective {x : Fin n → Fin n} (h : ∀ i, Seat P Q i (x i)) : Injective x := by
  intro i j he
  exact seat_unique (h i) (he.symm ▸ h j : Seat P Q j (x i))

theorem closed_full {s : State n} (g : Good s) (G : Fin n → Prop) (x : Fin n → Fin n)
    (hx : Injective x) (hh : ∀ i, G i → ∃ j, G j ∧ s.held (x i) = some j)
    (j : Fin n) (hj : G j) : ¬ Free s j := by
  classical
  have exists_map : ∀ i : {i // G i}, ∃ u : {i // G i}, s.held (x i) = some u.val := by
    intro i
    obtain ⟨v,hv,he⟩ := hh i i.property
    exact ⟨⟨v,hv⟩,he⟩
  choose f hf using exists_map
  have fi : Injective f := by
    intro a b he
    have eq := hf a
    rw [he] at eq
    exact Subtype.ext (hx (g.uniq _ _ _ eq (hf b)))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective fi ⟨j,hj⟩
  have he := hf i
  rw [hi] at he
  exact fun fr => fr _ he

theorem cannot_pass (P Q : Lists n) (G : Fin n → Prop) (x : Fin n → Fin n)
    (hne : ∃ i, G i) (hx : Injective x)
    (protect : ∀ i, G i → ∀ j, (P j (x i)).val < ranks P Q j →
       Q (x i) j ≤ Q (x i) i → G j) (t : ℕ) :
    ¬ ∀ i, G i → (P i (x i)).val + 1 < (run ⟨P,Q⟩ t).next i := by
  induction t with
  | zero =>
    intro h
    obtain ⟨i,hi⟩ := hne
    exact Nat.not_lt_zero _ (h i hi)
  | succ t ih =>
    intro h
    rw [run_succ] at h
    cases e : pick (run ⟨P,Q⟩ t) with
    | none => rw [idle _ e] at h; exact ih h
    | some a =>
      simp only [next_step _ e] at h
      have all : ∀ i, G i → (P i (x i)).val < (run ⟨P,Q⟩ t).next i := by
        intro i hi
        have he := h i hi
        by_cases hh : i = a
        · subst i
          rw [update_self] at he
          omega
        · rw [update_of_ne hh] at he
          omega
      have ga : G a := by
        by_contra hn
        apply ih
        intro i hi
        have he := h i hi
        rw [update_of_ne (show i ≠ a from fun hia => hn (hia ▸ hi))] at he
        exact he
      apply closed_full (good ⟨P,Q⟩ t) G x hx _ a ga (picked e).2
      intro i hi
      obtain ⟨j,hj,hq⟩ := (faithful ⟨P,Q⟩ t).best (x i) i (all i hi)
      have he : (P j (x i)).val + 1 = _ := (faithful ⟨P,Q⟩ t).last _ j hj
      have hl : (P j (x i)).val < ranks P Q j :=
        lt_of_lt_of_le (by omega) (run_le_end P Q t j)
      exact ⟨j,protect i hi j hl hq,hj⟩

def SameOthers (P R : Lists n) (a : Fin n) : Prop := ∀ j, j ≠ a → R j = P j

theorem truthful {a w : Fin n} (hr : SameOthers P R a) (hw : Seat R Q a w) :
    ranks P Q a ≤ (P a w).val + 1 := by
  by_contra! hn
  choose x hx using seat R Q
  have hwa : x a = w := (R a).injective (Fin.ext (by
    have := (hx a).1; have := hw.1; omega))
  let G := fun i => (P i (x i)).val + 1 < ranks P Q i
  have ga : G a := by unfold G; rw [hwa]; exact hn
  have protect : ∀ i, G i → ∀ j, (P j (x i)).val < ranks P Q j →
      Q (x i) j ≤ Q (x i) i → G j := by
    intro i hi j hp hq
    by_contra hj
    have hne : j ≠ a := fun h => hj (h.symm ▸ ga)
    have he := hr j hne
    have he' := (hx j).1
    rw [he] at he'
    unfold G at hj
    have hlt : (R j (x i)).val < ranks R Q j := by rw [he]; omega
    have hij := (Q (x i)).injective (le_antisymm hq ((hx i).2 j hlt))
    subst j
    exact hj hi
  exact cannot_pass P Q G x ⟨a,ga⟩ (seat_injective hx) protect (n*n) (fun _ hi => hi)

noncomputable def menu (P Q : Lists n) (a : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun w => ∃ R, SameOthers P R a ∧ Seat R Q a w

lemma mem_menu {a w} : w ∈ menu P Q a ↔ ∃ R, SameOthers P R a ∧ Seat R Q a w := by
  classical
  simp [menu]

theorem menu_independent {a} (h : SameOthers P R a) : menu P Q a = menu R Q a := by
  ext w
  simp only [mem_menu]
  constructor
  · rintro ⟨T,ht,hs⟩
    exact ⟨T,fun j hj => (ht j hj).trans (h j hj).symm,hs⟩
  · rintro ⟨T,ht,hs⟩
    exact ⟨T,fun j hj => (ht j hj).trans (h j hj),hs⟩

theorem menu_minimum (P Q : Lists n) (a) :
    (∃ w ∈ menu P Q a, (P a w).val + 1 = ranks P Q a) ∧
       ∀ v ∈ menu P Q a, ranks P Q a ≤ (P a v).val + 1 := by
  obtain ⟨w,hw⟩ := seat P Q a
  refine ⟨⟨w,mem_menu.mpr ⟨P,fun _ _ => rfl,hw⟩,hw.1⟩,?_⟩
  intro v hv
  obtain ⟨R,hr,hs⟩ := mem_menu.mp hv
  exact truthful hr hs

end KnuthDA

end KnuthMenuSource

/- KnuthMenuSum -/
section KnuthMenuSumSource

/- Exact counting of the first position of a feasible school. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ} {P Q : Lists n}
noncomputable section

def size (P Q : Lists n) (a : Fin n) : ℝ := (menu P Q a).card
lemma size_pos (P Q : Lists n) (a : Fin n) : 0 < size P Q a := by
  obtain ⟨w,hw,_⟩ := (menu_minimum P Q a).1
  unfold size
  exact_mod_cast (card_pos.mpr ⟨w,hw⟩ : 0 < (menu P Q a).card)

lemma through (P Q : Lists n) (a k : Fin n) :
    k.val < ranks P Q a ↔ ∀ w ∈ menu P Q a, k ≤ P a w := by
  obtain ⟨⟨w,hw,he⟩,h⟩ := menu_minimum P Q a
  constructor
  · intro hn z hz
    have := h z hz
    omega
  · intro hn
    have := hn w hw
    omega

lemma first_hit (P Q : Lists n) (a k : Fin n) (hh : k.val < ranks P Q a) :
    (P a).symm k ∈ menu P Q a ↔ k.val+1 = ranks P Q a := by
  constructor
  · intro h
    have he := (menu_minimum P Q a).2 _ h
    rw [Equiv.apply_symm_apply] at he
    omega
  · intro h
    obtain ⟨w,hw,he⟩ := (menu_minimum P Q a).1
    have hk : (P a).symm k = w := (P a).symm_apply_eq.mpr (Fin.ext (by omega))
    rwa [hk]

def live (Q : Lists n) (a k : Fin n) : Finset (Lists n) :=
  univ.filter fun P => k.val < ranks P Q a

lemma live_iff {a k} : P ∈ live Q a k ↔ k.val < ranks P Q a := by simp [live]

lemma swap_menu (P Q : Lists n) (a k l : Fin n) :
    menu (swapTail a k l P) Q a = menu P Q a :=
  (menu_independent (P := P) (R := swapTail a k l P)
    (fun j h => by simp [swapTail,h])).symm

lemma live_swap (Q : Lists n) (a k l : Fin n) (hl : k ≤ l) :
    ∀ P ∈ live Q a k, swapTail a k l P ∈ live Q a k := by
  intro P hp
  rw [live_iff,through,swap_menu]
  intro w hw
  have h := (through P Q a k).mp (live_iff.mp hp) w hw
  simp only [swapTail,update_self,Equiv.trans_apply]
  by_cases he : P a w = k
  · simpa [he] using hl
  by_cases he' : P a w = l
  · simp [he']
  rw [Equiv.swap_apply_of_ne_of_ne he he']
  exact h

def goodSlot (P Q : Lists n) (a l : Fin n) : ℝ :=
  if (P a).symm l ∈ menu P Q a then 1 else 0

lemma swap_slots (Q : Lists n) (a k l : Fin n) (hl : k ≤ l) (c : ℝ → ℝ) :
    ∑ P ∈ live Q a k, c (size P Q a) * goodSlot P Q a k =
    ∑ P ∈ live Q a k, c (size P Q a) * goodSlot P Q a l := by
  have cl := live_swap Q a k l hl
  refine sum_nbij' (swapTail a k l) (swapTail a k l) cl cl
    (fun P _ => swap_twice ..) (fun P _ => swap_twice ..) ?_
  intro P _
  unfold size goodSlot
  rw [swap_menu]
  simp [swapTail]

lemma count_slots (a k : Fin n) (h : P ∈ live Q a k) :
    ∑ l ∈ Ici k, goodSlot P Q a l = size P Q a := by
  have all : ∑ l, goodSlot P Q a l = size P Q a := by
    let f := fun w => if w ∈ menu P Q a then (1:ℝ) else 0
    change ∑ l, f ((P a).symm l) = _
    rw [Equiv.sum_comp]
    simp [f,size]
  rw [← all]
  refine sum_subset (subset_univ _) ?_
  intro l _ hn
  have hh : (P a).symm l ∉ menu P Q a := by
    intro hm
    have hk := (through P Q a k).mp (live_iff.mp h) _ hm
    rw [Equiv.apply_symm_apply] at hk
    exact hn (mem_Ici.mpr hk)
  simp [goodSlot,hh]

lemma menu_slots (Q : Lists n) (a k : Fin n) (c : ℝ → ℝ) :
    (∑ P : Lists n, if k.val < ranks P Q a then c (size P Q a) * size P Q a else 0) =
    ∑ P : Lists n, if k.val+1 = ranks P Q a then
      ((n-k.val : ℕ) : ℝ) * c (size P Q a) else 0 := by
  calc
    _ = ∑ P ∈ live Q a k, c (size P Q a) * size P Q a := (sum_filter ..).symm
    _ = ∑ P ∈ live Q a k, ∑ l ∈ Ici k, c (size P Q a) * goodSlot P Q a l := by
      refine sum_congr rfl (fun P hp => ?_)
      rw [← mul_sum,count_slots _ _ hp]
    _ = ∑ l ∈ Ici k, ∑ P ∈ live Q a k, c (size P Q a) * goodSlot P Q a k := by
      rw [sum_comm]
      exact sum_congr rfl (fun l hl => (swap_slots Q a k l (mem_Ici.mp hl) c).symm)
    _ = _ := by
      rw [sum_const,Fin.card_Ici,nsmul_eq_mul,live,sum_filter,mul_sum]
      apply sum_congr rfl
      intro P _
      by_cases hk : k.val < ranks P Q a
      · simp [hk,goodSlot,first_hit P Q a k hk]
      · have he : k.val+1 ≠ ranks P Q a := by omega
        simp [hk,he]

lemma slot_integral (Q : Lists n) (a : Fin n) (f : ℝ → Fin n → ℝ) :
    (∑ P : Lists n, ∑ k : Fin n,
      if k.val < ranks P Q a then f (size P Q a) k * size P Q a else 0) =
    ∑ P : Lists n, ∑ k : Fin n, if k.val+1 = ranks P Q a then
      ((n-k.val : ℕ) : ℝ) * f (size P Q a) k else 0 := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ => menu_slots Q a k (fun m => f m k)

end
end KnuthDA

end KnuthMenuSumSource

/- KnuthMoments -/
section KnuthMomentsSource

/- Two menu identities, expressed as finite sums over the upstream type. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}
noncomputable section

lemma rank_pos_le (P Q : Lists n) (a) : 0 < ranks P Q a ∧ ranks P Q a ≤ n := by
  obtain ⟨w,hw,_⟩ := seat P Q a
  omega

lemma prefix_range {r : ℕ} (hr : r ≤ n) (f : ℕ → ℝ) :
    (∑ t : Fin n, if t.val < r then f t.val else 0) = ∑ t ∈ range r, f t := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < r then f t else 0) n, ← sum_filter]
  have he : (range n).filter (fun t => t < r) = range r := by
    ext t
    simp only [mem_filter,mem_range]
    omega
  rw [he]

lemma at_end {r : ℕ} (hr : 0 < r ∧ r ≤ n) (f : ℕ → ℝ) :
    (∑ t : Fin n, if t.val+1 = r then f t.val else 0) = f (r-1) := by
  let l : Fin n := ⟨r-1,by omega⟩
  have he : ∀ t : Fin n, t.val+1 = r ↔ t = l := by
    intro t
    rw [Fin.ext_iff]
    change _ ↔ t.val = r-1
    omega
  simp_rw [he]
  rw [sum_ite_eq' _ l]
  simp [l]

lemma menu_rank (Q : Lists n) (a : Fin n) :
    (∑ P : Lists n, (ranks P Q a : ℝ)) =
       ∑ P : Lists n, ((n:ℝ)+1) * (1/(size P Q a + 1)) := by
  let f := fun m : ℝ => fun _ : Fin n => 1/(m+1)
  have h := slot_integral Q a f
  rw [← sub_eq_zero,← sum_sub_distrib] at h ⊢
  refine Eq.trans (sum_congr rfl ?_) h
  intro P _
  let k := size P Q a
  have hr := rank_pos_le P Q a
  rw [prefix_range hr.2 (fun _ => 1/(k+1)*k),
      at_end hr (fun t => ((n-t : ℕ) : ℝ) * (1/(k+1))),sum_const,card_range,nsmul_eq_mul]
  have hnat : n-(ranks P Q a - 1) = n+1-ranks P Q a := by omega
  rw [hnat,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have hk : 0 < k := size_pos P Q a
  change _ - ((n:ℝ)+1) * (1/(k+1)) = _
  field_simp
  ring

lemma menu_elapsed (Q : Lists n) (a : Fin n) :
    (∑ P : Lists n, elapsed n (ranks P Q a)) =
      ∑ P : Lists n, 1 / size P Q a := by
  let f := fun m : ℝ => fun t : Fin n => 1 / ((n - t.val : ℕ) : ℝ) / m
  have h := slot_integral Q a f
  refine Eq.trans (sum_congr rfl ?_) (Eq.trans h (sum_congr rfl ?_))
  · intro P _
    have hk := size_pos P Q a
    unfold f
    simp_rw [div_mul_cancel₀ _ hk.ne']
    exact (prefix_range (rank_pos_le P Q a).2 (fun t => 1 / ((n-t : ℕ) : ℝ))).symm
  · intro P _
    have hr := rank_pos_le P Q a
    rw [at_end hr (fun t => ((n-t : ℕ) : ℝ) * (1 / ((n-t : ℕ) : ℝ) / size P Q a))]
    have hp : 0 < ((n-(ranks P Q a - 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n-(ranks P Q a - 1) by omega)
    rw [← mul_div_assoc, mul_one_div_cancel hp.ne']

theorem inverse_total (Q : Lists n) :
    (∑ a, ∑ P : Lists n, 1 / size P Q a) = (Fintype.card (Lists n) : ℝ) * harmonic n := by
  simp_rw [← menu_elapsed]
  rw [sum_comm]
  exact clock_total Q

theorem costs_total (Q : Lists n) :
    (∑ P : Lists n, (numProposals ⟨P,Q⟩ : ℝ)) =
      ((n:ℝ)+1) * (∑ a, ∑ P : Lists n, 1 / (size P Q a + 1)) := by
  unfold numProposals
  simp_rw [Nat.cast_sum]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl (fun a _ => by rw [mul_sum]; exact menu_rank Q a)

end
end KnuthDA

end KnuthMomentsSource

/- KnuthBounds -/
section KnuthBoundsSource

/- Pointwise menu bounds. Rankings are encoded from zero, so an applicant
with index a has a.val earlier applicants. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ} {Q R : Lists n}

lemma order_by_key (key : Fin n → ℕ) (hi : Injective key) :
    ∃ f : Equiv.Perm (Fin n), ∀ i j, f i < f j ↔ key i < key j := by
  let A := fun i => univ.filter (fun j => key j < key i)
  have lt : ∀ i j, key i < key j → A i ⊂ A j := by
    intro i j h
    constructor
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hk).2 h⟩
    · intro e
      exact (lt_irrefl _) (mem_filter.mp (e (show i ∈ A j from mem_filter.mpr ⟨mem_univ _,h⟩))).2
  have hcard : ∀ i, (A i).card < n := by
    intro i
    have hs : A i ⊂ univ := ⟨subset_univ _,fun he =>
       (lt_irrefl _) (mem_filter.mp (he (mem_univ i))).2⟩
    simpa using card_lt_card hs
  let g : Fin n → Fin n := fun i => ⟨(A i).card,hcard i⟩
  have hm : ∀ i j, key i < key j → g i < g j :=
    fun i j h => Fin.lt_def.mpr (card_lt_card (lt i j h))
  have gi : Injective g := by
    intro i j h
    exact hi (le_antisymm (le_of_not_gt fun h' => (hm j i h').ne h.symm)
      (le_of_not_gt fun h' => (hm i j h').ne h))
  refine ⟨Equiv.ofBijective g ⟨gi,Finite.surjective_of_injective gi⟩,?_⟩
  intro i j
  change g i < g j ↔ _
  refine ⟨fun h => ?_,hm i j⟩
  rcases lt_trichotomy (key i) (key j) with hlt|he|hgt
  · exact hlt
  · exact False.elim (h.ne (congrArg g (hi he)))
  · exact False.elim (h.not_ge (hm j i hgt).le)

lemma owners (P Q : Lists n) :
    ∃ f : Equiv.Perm (Fin n), ∀ w, Seat P Q (f w) w := by
  choose x hx using seat P Q
  have hi := seat_injective hx
  let e := Equiv.ofBijective x ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨e.symm,fun w => ?_⟩
  have h : Seat P Q (e.symm w) (e (e.symm w)) := hx _
  rwa [Equiv.apply_symm_apply] at h

lemma avoid_first (P Q : Lists n) (i : Fin n) :
    ∃ R, SameOthers P R i ∧ ∀ w, w ∉ menu P Q i → (R i w).val + 1 < ranks R Q i := by
  let key := fun w : Fin n => if w ∈ menu P Q i then n + w.val else w.val
  have hi : Injective key := by
    intro w z h
    unfold key at h
    split_ifs at h <;> omega
  obtain ⟨p,hp⟩ := order_by_key key hi
  let R := update P i p
  have he : SameOthers P R i := fun j h => update_of_ne h ..
  refine ⟨R,he,?_⟩
  intro w hw
  obtain ⟨z,hz,ha⟩ := (menu_minimum R Q i).1
  rw [← menu_independent he] at hz
  have hlt : R i w < R i z := by
    have hh : R i = p := update_self ..
    rw [hh,hp]
    simp only [key,ite_eq_right hw,ite_eq_left hz]
    omega
  omega

lemma lower_bound (Q : Lists n) (i a : Fin n)
    (hi : i ≤ a) (hq : ∀ w j, Q w j < Q w i → j < a ∨ (j = a ∧ i ≠ a))
    (P : Lists n) : n - a.val ≤ (menu P Q i).card := by
  obtain ⟨R,_,hr⟩ := avoid_first P Q i
  obtain ⟨f,hf⟩ := owners R Q
  let g := (Equiv.swap a i).trans f.symm
  have he : ∀ w, w ∉ menu P Q i → f w ≠ i ∧ Q w (f w) < Q w i := by
    intro w hw
    have h := hr w hw
    have hh := hf w
    have hn : f w ≠ i := by
      intro hfi
      rw [hfi] at hh
      have h' := hh.1
      omega
    exact ⟨hn,lt_of_le_of_ne (hh.2 i (by omega)) ((Q w).injective.ne hn)⟩
  · have sub : univ \ menu P Q i ⊆ (Iio a).image g := by
      intro w hw
      obtain ⟨hn,hl⟩ := he w (mem_sdiff.mp hw).2
      have ht : Equiv.swap a i (f w) < a := by
        rcases hq w _ hl with h|⟨h,hn'⟩
        · rw [Equiv.swap_apply_of_ne_of_ne h.ne hn]; exact h
        · rw [h,Equiv.swap_apply_left]; exact lt_of_le_of_ne hi hn'
      exact mem_image.mpr ⟨_,mem_Iio.mpr ht,by simp [g]⟩
    have hc := (card_le_card sub).trans card_image_le
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,Fin.card_Iio] at hc
    omega

end KnuthDA

end KnuthBoundsSource
