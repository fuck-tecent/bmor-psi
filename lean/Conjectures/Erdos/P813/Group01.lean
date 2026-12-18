import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
/- Finite Bernoulli calculus for Erdős 567, Peilin Liu 2026-12-13 §3.2.
   Positive correlation of decreasing events replaces the LLL calculation. -/

namespace PL567
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {s t I : Finset ι} {p : ι → ℝ} {a : ι}

def Valid (p : ι → ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ 1

def weight (s : Finset ι) (p : ι → ℝ) (t : Finset ι) : ℝ :=
  ∏ i ∈ s, (if i ∈ t then p i else 1 - p i)

def avg (s : Finset ι) (p : ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, weight s p t * f t

def pr (s : Finset ι) (p : ι → ℝ) (A : Finset ι → Prop) : ℝ :=
  avg s p fun t => if A t then 1 else 0

def localOn (I : Finset ι) (A : Finset ι → Prop) : Prop :=
  ∀ i, i ∉ I → ∀ t, A (insert i t) ↔ A t

def avoid (F : Finset (Finset ι)) (t : Finset ι) : Prop :=
  ∀ b ∈ F, ¬ b ⊆ t

def cond (s : Finset ι) (p : ι → ℝ) (F : Finset (Finset ι)) (A : Finset ι → Prop) : ℝ :=
  pr s p (fun t => A t ∧ avoid F t) / pr s p (avoid F)

lemma weight_nn (hp : Valid p) (s t : Finset ι) : 0 ≤ weight s p t := by
  unfold weight
  exact prod_nonneg fun i _ => iteInduction (fun _ => (hp i).1) (fun _ => sub_nonneg.mpr (hp i).2)

lemma avg_empty (p : ι → ℝ) (f : Finset ι → ℝ) :
    avg ∅ p f = f ∅ := by simp [avg,weight]

lemma avg_insert (ha : a ∉ s) (p : ι → ℝ) (f : Finset ι → ℝ) :
    avg (insert a s) p f =
      (1-p a)*avg s p f + p a * avg s p (fun t => f (insert a t)) := by
  unfold avg
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro t ht
    have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
    simp only [weight,prod_insert ha,ite_eq_right hat,mul_assoc]
  · apply sum_congr rfl
    intro t _
    have eq : weight s p (insert a t) = weight s p t := by
      apply prod_congr rfl
      intro i hi
      have h : i ≠ a := fun e => ha (e ▸ hi)
      simp [h]
    rw [show weight (insert a s) p (insert a t) = p a * weight s p (insert a t) by
      simp [weight,ha],eq,mul_assoc]

lemma pr_empty (p : ι → ℝ) (A : Finset ι → Prop) :
    pr ∅ p A = if A ∅ then 1 else 0 := avg_empty _ _

lemma pr_insert (ha : a ∉ s) (p : ι → ℝ) (A : Finset ι → Prop) :
    pr (insert a s) p A =
      (1-p a)*pr s p A + p a * pr s p (fun t => A (insert a t)) := avg_insert ha _ _

lemma pr_true (s : Finset ι) (p : ι → ℝ) : pr s p (fun _ => True) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [pr_empty]
  | @insert a s ha ih => rw [pr_insert ha,ih]; ring

lemma pr_nn (hp : Valid p) (s : Finset ι) (A : Finset ι → Prop) : 0 ≤ pr s p A := by
  refine sum_nonneg fun t _ => mul_nonneg (weight_nn hp s t) ?_
  by_cases h : A t <;> simp [h]

lemma pr_mono (hp : Valid p) {A B : Finset ι → Prop} (h : ∀ t ⊆ s, A t → B t) :
    pr s p A ≤ pr s p B := by
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (weight_nn hp s t)
  have hu := h t (mem_powerset.mp ht)
  by_cases hx : A t
  · simp [hx,hu hx]
  · by_cases hy : B t <;> simp [hx,hy]

lemma pr_add_not (s : Finset ι) (p : ι → ℝ) (A : Finset ι → Prop) :
    pr s p A + pr s p (fun t => ¬ A t) = 1 := by
  conv => rhs; rw [← pr_true s p]
  unfold pr avg
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ => by by_cases h : A t <;> simp [h]

lemma pr_split (s : Finset ι) (p : ι → ℝ) (A B : Finset ι → Prop) :
    pr s p (fun t => A t ∧ B t) + pr s p (fun t => ¬ A t ∧ B t) = pr s p B := by
  unfold pr avg
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ => by by_cases h : A t <;> simp [h]

lemma avg2_assoc {u x y z w : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hx : y ≤ x) (hz : w ≤ z) :
    ((1-u)*x+u*y)*((1-u)*z+u*w) ≤ (1-u)*(x*z)+u*(y*w) := by
  have h := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu'))
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz))
  linarith only [h]

lemma harris (hp : Valid p) (s : Finset ι) {A B : Finset ι → Prop}
    (ha : Antitone A) (hb : Antitone B) :
    pr s p A * pr s p B ≤ pr s p (fun t => A t ∧ B t) := by
  induction s using Finset.induction_on generalizing A B with
  | empty => by_cases u : A ∅ <;> by_cases v : B ∅ <;> simp [pr_empty,u,v]
  | @insert i s hi ih =>
    rw [pr_insert hi,pr_insert hi,pr_insert hi]
    refine (avg2_assoc (hp i).1 (hp i).2 ?_ ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_left (ih ha hb) (sub_nonneg.mpr (hp i).2))
        (mul_le_mul_of_nonneg_left (ih ?_ ?_) (hp i).1))
    · exact pr_mono hp fun t _ => ha (Finset.subset_insert i t)
    · exact pr_mono hp fun t _ => hb (Finset.subset_insert i t)
    · exact fun _ _ h => ha (Finset.insert_subset_insert i h)
    · exact fun _ _ h => hb (Finset.insert_subset_insert i h)

omit [DecidableEq ι] in
lemma avoid_down (F : Finset (Finset ι)) : Antitone (avoid F) := by
  intro t u h hu b hb hbt
  exact hu b hb (hbt.trans h)

lemma cond_increasing (hp : Valid p) (s : Finset ι) (F : Finset (Finset ι))
    {A : Finset ι → Prop} (ha : Monotone A) : cond s p F A ≤ pr s p A := by
  by_cases hz : pr s p (avoid F) = 0
  · simpa [cond,hz] using pr_nn hp s A
  apply (div_le_iff₀ ((pr_nn hp s (avoid F)).lt_of_ne (Ne.symm hz))).mpr
  have hc := harris hp s (A := fun t => ¬ A t) (fun _ _ h => mt (ha h)) (avoid_down F)
  have ht := congrArg (· * pr s p (avoid F)) (pr_add_not s p A)
  linarith only [hc,ht,pr_split s p A (avoid F)]

lemma pr_indep (s : Finset ι) (p : ι → ℝ) {A B : Finset ι → Prop}
    (h : ∀ i, (∀ t, A (insert i t) ↔ A t) ∨ (∀ t, B (insert i t) ↔ B t)) :
    pr s p (fun t => A t ∧ B t) = pr s p A * pr s p B := by
  induction s using Finset.induction_on generalizing A B with
  | empty => by_cases u : A ∅ <;> by_cases v : B ∅ <;> simp [pr_empty,u,v]
  | @insert i s hi ih =>
    have h' : ∀ j, (∀ t, A (insert i (insert j t)) ↔ A (insert i t)) ∨
        (∀ t, B (insert i (insert j t)) ↔ B (insert i t)) := by
      intro j
      rcases h j with hj | hj
      · exact Or.inl fun t => by rw [Finset.insert_comm]; exact hj _
      · exact Or.inr fun t => by rw [Finset.insert_comm]; exact hj _
    rw [pr_insert hi,pr_insert hi,pr_insert hi,ih h,ih (A:=fun t => A (insert i t))
      (B:=fun t => B (insert i t)) h']
    rcases h i with hA | hB
    · rw [show (fun t => A (insert i t)) = A from funext fun t => propext (hA t)]; ring
    · rw [show (fun t => B (insert i t)) = B from funext fun t => propext (hB t)]; ring

lemma pr_equiv {A B : Finset ι → Prop} (h : ∀ t ⊆ s, A t ↔ B t) :
    pr s p A = pr s p B := by
  exact sum_congr rfl fun t ht => by simp only [h t (mem_powerset.mp ht)]

def cost (s : Finset ι) (p : ι → ℝ) (b : Finset ι) : ℝ :=
  pr s p fun t => b ⊆ t

lemma cost_prod (hb : I ⊆ s) (p : ι → ℝ) : cost s p I = ∏ i ∈ I, p i := by
  unfold cost
  induction s using Finset.induction_on generalizing I with
  | empty =>
    have h : I = ∅ := Finset.Subset.antisymm hb (Finset.empty_subset _)
    simp [h,pr_empty]
  | @insert i s hi ih =>
    rw [pr_insert hi]
    by_cases hu : i ∈ I
    · have he : I.erase i ⊆ s := by
        intro x hx
        exact (Finset.mem_insert.mp (hb (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      have hz : pr s p (fun t => I ⊆ t) = 0 := by
        refine sum_eq_zero fun t ht => ?_
        have hn : ¬ I ⊆ t := fun h => hi (mem_powerset.mp ht (h hu))
        simp [hn]
      have hrel : pr s p (fun t => I ⊆ insert i t) = pr s p (fun t => I.erase i ⊆ t) := by
        refine pr_equiv fun t _ => ⟨fun hu x hx => ?_,fun he x hx => ?_⟩
        · exact (mem_insert.mp (hu (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
        · by_cases h : x = i
          · exact mem_insert.mpr (Or.inl h)
          · exact mem_insert.mpr (Or.inr (he (mem_erase.mpr ⟨h, hx⟩)))
      rw [hz,hrel,ih he,mul_zero,zero_add,Finset.mul_prod_erase I p hu]
    · have he : I ⊆ s := by
        intro x hx
        exact (mem_insert.mp (hb hx)).resolve_left (fun e => hu (e ▸ hx))
      have hrel : pr s p (fun t => I ⊆ insert i t) = pr s p (fun t => I ⊆ t) :=
        pr_equiv fun t _ => ⟨fun h x hx => (mem_insert.mp (h hx)).resolve_left
          (fun e => hu (e ▸ hx)),fun h => h.trans (Finset.subset_insert _ _)⟩
      rw [hrel,ih he]; ring

lemma cost_nn (hp : Valid p) (s b : Finset ι) : 0 ≤ cost s p b := pr_nn hp _ _

lemma exp_cost (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1/2) :
    1 ≤ Real.exp (2*u) * (1-u) := by
  have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*u)) (show 0 ≤ 1-u by linarith)
  nlinarith only [hx,mul_nonneg hu (sub_nonneg.mpr hv)]

variable {F : Finset (Finset ι)} {ξ : ℝ}

lemma pr_avoid_protect (hp : Valid p) (hsmall : ∀ b ∈ F, cost s p b ≤ 1/2)
    {A : Finset ι → Prop} (ha : Antitone A) :
    pr s p A ≤ Real.exp (2 * ∑ b ∈ F, cost s p b) * pr s p (fun t => A t ∧ avoid F t) := by
  induction F using Finset.induction_on with
  | empty => simp [avoid]
  | @insert b F hb ih =>
    have ih' := ih (fun c hc => hsmall c (mem_insert_of_mem hc))
    let D : Finset ι → Prop := fun t => A t ∧ avoid F t
    let C : Finset ι → Prop := fun t => ¬ b ⊆ t
    have hd : Antitone D := fun _ _ h hu => ⟨ha h hu.1, avoid_down F h hu.2⟩
    have hc : Antitone C := fun _ _ h hu ht => hu (ht.trans h)
    have he : pr s p C = 1 - cost s p b := by
      exact eq_sub_of_add_eq' (pr_add_not s p (fun t => b ⊆ t))
    have hr : pr s p (fun t => A t ∧ avoid (insert b F) t) = pr s p (fun t => D t ∧ C t) := by
      apply pr_equiv
      intro t _
      simp [D,C,avoid,and_comm,and_left_comm]
    rw [hr,sum_insert hb,mul_add,Real.exp_add,mul_comm (Real.exp (2 * cost s p b)),mul_assoc]
    refine ih'.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    calc
      pr s p D ≤ pr s p D * (Real.exp (2*cost s p b) * (1-cost s p b)) :=
        le_mul_of_one_le_right (pr_nn hp _ _) (exp_cost _ (cost_nn hp _ _) (hsmall b (mem_insert_self _ _)))
      _ = Real.exp (2*cost s p b) * (pr s p D * pr s p C) := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (harris hp s hd hc) (Real.exp_pos _).le

lemma pr_avoid_pos (hp : Valid p) (hsmall : ∀ b ∈ F, cost s p b ≤ 1/2) :
    0 < pr s p (avoid F) := by
  have hx := pr_avoid_protect hp hsmall (A:=fun _ => True) (fun _ _ _ _ => trivial)
  simp only [pr_true,true_and] at hx
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hx) (Real.exp_pos _).le

def Budget (s : Finset ι) (p : ι → ℝ) (F : Finset (Finset ι)) (ξ : ℝ) : Prop :=
  (∀ b ∈ F, b.Nonempty) ∧ ∀ i, ∑ b ∈ F with i ∈ b, cost s p b ≤ ξ * p i

lemma Budget.small (h : Budget s p F ξ) (hp : Valid p) (hξ : ξ ≤ 1/2) :
    ∀ b ∈ F, cost s p b ≤ 1/2 := by
  intro b hb
  obtain ⟨i, hi⟩ := h.1 b hb
  exact (single_le_sum (f:=cost s p) (fun c _ => cost_nn hp s c)
    (mem_filter.mpr ⟨hb,hi⟩)).trans ((h.2 i).trans
      ((mul_le_mul_of_nonneg_right hξ (hp i).1).trans
        (mul_le_of_le_one_right (by norm_num) (hp i).2)))

lemma Budget.touch (h : Budget s p F ξ) (hp : Valid p) (I : Finset ι) :
    ∑ b ∈ F with ¬ Disjoint I b, cost s p b ≤ ξ * ∑ i ∈ I, p i := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum (s:=I) fun i _ => h.2 i)
  simp_rw [sum_filter]
  rw [Finset.sum_comm (s:=I)]
  refine sum_le_sum fun b hb => ?_
  by_cases hu : Disjoint I b
  · simp only [hu,not_true_eq_false,ite_false]
    exact sum_nonneg fun i _ => iteInduction (fun _ => cost_nn hp s b) (fun _ => le_rfl)
  · obtain ⟨i,hi,hb'⟩ := Finset.not_disjoint_iff.mp hu
    simpa only [ite_eq_left hu, ite_eq_left hb'] using
      (single_le_sum (s:=I) (f:=fun i => if i ∈ b then cost s p b else 0)
        (fun i _ => iteInduction (fun _ => cost_nn hp s b) (fun _ => le_rfl)) hi)

lemma cond_local (hp : Valid p) (h : Budget s p F ξ) (hξ : ξ ≤ 1/2)
    {A : Finset ι → Prop} (ha : localOn I A) :
    cond s p F A ≤ pr s p A * Real.exp (2 * ξ * ∑ i ∈ I, p i) := by
  let G := F.filter (Disjoint I)
  let H := F.filter (fun b => ¬ Disjoint I b)
  have hind : pr s p (fun t => A t ∧ avoid G t) = pr s p A * pr s p (avoid G) := by
    apply pr_indep
    intro i
    by_cases hi : i ∈ I
    · right
      intro t
      refine ⟨fun ht b hb hu => ht b hb (hu.trans (subset_insert _ _)),fun ht b hb hu => ht b hb ?_⟩
      intro j hj
      exact (mem_insert.mp (hu hj)).resolve_left (fun e =>
        Finset.disjoint_left.mp (mem_filter.mp hb).2 hi (e ▸ hj))
    · exact Or.inl (ha i hi)
  have heq : (fun t => avoid G t ∧ avoid H t) = avoid F := by
    funext t
    apply propext
    constructor
    · intro ht b hb
      by_cases hd : Disjoint I b
      · exact ht.1 b (mem_filter.mpr ⟨hb,hd⟩)
      · exact ht.2 b (mem_filter.mpr ⟨hb,hd⟩)
    · intro ht
      exact ⟨fun b hb => ht b (mem_filter.mp hb).1,fun b hb => ht b (mem_filter.mp hb).1⟩
  have hcond := pr_avoid_protect hp (F:=H)
    (fun b hb => h.small hp hξ b (mem_filter.mp hb).1) (avoid_down G)
  rw [heq] at hcond
  apply (div_le_iff₀ (pr_avoid_pos hp (h.small hp hξ))).mpr
  rw [mul_assoc]
  calc
    _ ≤ pr s p (fun t => A t ∧ avoid G t) :=
      pr_mono hp fun t _ ht => ⟨ht.1,fun b hb => ht.2 b (mem_filter.mp hb).1⟩
    _ = _ := hind
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcond.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.touch hp I) (by norm_num)))
         (pr_nn hp s (avoid F)))) (pr_nn hp s A)

/-- Exponential moment on a subset of the trials. -/
lemma mgf (hp : Valid p) (s I : Finset ι) (r : ℝ) :
    avg s p (fun t => Real.exp (r * (t ∩ I).card)) ≤
      Real.exp ((Real.exp r - 1) * ∑ i ∈ s ∩ I, p i) := by
  induction s using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert i s hi ih =>
    rw [avg_insert hi]
    by_cases h : i ∈ I
    · have hs : i ∉ s ∩ I := fun hi' => hi (mem_inter.mp hi').1
      have eq : avg s p (fun t => Real.exp (r * ((insert i t) ∩ I).card)) =
          Real.exp r * avg s p (fun t => Real.exp (r * (t ∩ I).card)) := by
        unfold avg
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have ht' : i ∉ t ∩ I := fun hi' => hi (mem_powerset.mp ht (mem_inter.mp hi').1)
        dsimp only
        rw [insert_inter_of_mem h,card_insert_of_notMem ht',Nat.cast_add,Nat.cast_one,
          mul_add,mul_one,Real.exp_add]
        ring
      rw [eq,insert_inter_of_mem h,sum_insert hs,mul_add,Real.exp_add]
      calc
        _ = (p i * (Real.exp r - 1) + 1) *
              avg s p (fun t => Real.exp (r * (t ∩ I).card)) := by ring
        _ ≤ _ := mul_le_mul
          (by rw [mul_comm (p i)]; exact Real.add_one_le_exp _) ih
          (sum_nonneg fun t _ => mul_nonneg (weight_nn hp s t) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    · simp only [insert_inter_of_notMem h]
      linarith only [ih]

lemma exp_tail (hp : Valid p) (hI : I ⊆ s) {A : Finset ι → Prop} (r y : ℝ)
    (h : ∀ t ⊆ s, A t → y ≤ r * (t ∩ I).card) :
    pr s p A ≤ Real.exp ((Real.exp r - 1) * (∑ i ∈ I, p i) - y) := by
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  have hm := mgf hp s I r
  rw [inter_eq_right.mpr hI] at hm
  refine le_trans ?_ hm
  unfold pr avg
  rw [sum_mul]
  refine sum_le_sum fun t ht => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weight_nn hp s t)
  by_cases hu : A t
  · simp only [hu,ite_true,one_mul]
    exact Real.exp_le_exp.mpr (h t (mem_powerset.mp ht) hu)
  · simpa [hu] using (Real.exp_pos (r * (t ∩ I).card)).le

lemma pr_lower (hp : Valid p) (hI : I ⊆ s) :
    pr s p (fun t => ((t ∩ I).card : ℝ) < (∑ i ∈ I, p i) / 2) ≤
      Real.exp (-(∑ i ∈ I, p i) / 8) := by
  refine (exp_tail hp hI (-1) (-(∑ i ∈ I, p i) / 2)
    (fun t _ ht => (by linarith only [ht]))).trans (Real.exp_le_exp.mpr ?_)
  have h : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [Real.exp_one_gt_d9]
  linarith only [mul_le_mul_of_nonneg_right h (sum_nonneg (s:=I) fun i _ => (hp i).1)]

lemma pr_upper (hp : Valid p) (hI : I ⊆ s) {y : ℝ} (hy : 4 * ∑ i ∈ I, p i ≤ y) :
    pr s p (fun t => y ≤ ((t ∩ I).card : ℝ)) ≤ Real.exp (-y/2) := by
  refine (exp_tail hp hI 1 y (fun t _ ht => (by simpa using ht))).trans (Real.exp_le_exp.mpr ?_)
  linarith only [hy,mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
    (sum_nonneg (s:=I) fun i _ => (hp i).1)]

lemma cond_lower (hp : Valid p) (h : Budget s p F ξ) (hξ : ξ ≤ 1/32) (hI : I ⊆ s) :
    cond s p F (fun t => ((t ∩ I).card : ℝ) < (∑ i ∈ I, p i) / 2) ≤
      Real.exp (-(∑ i ∈ I, p i) / 16) := by
  refine (cond_local hp h (by linarith only [hξ]) (I:=I)
    (fun i hi t => by simp only [insert_inter_of_notMem hi])).trans ?_
  refine (mul_le_mul_of_nonneg_right (pr_lower hp hI) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hξ (sum_nonneg (s:=I) fun i _ => (hp i).1)]

lemma cond_upper (hp : Valid p) (F : Finset (Finset ι)) (hI : I ⊆ s) {y : ℝ}
    (hy : 4 * ∑ i ∈ I, p i ≤ y) :
    cond s p F (fun t => y ≤ ((t ∩ I).card : ℝ)) ≤ Real.exp (-y/2) := by
  refine le_trans (cond_increasing hp s F ?_) (pr_upper hp hI hy)
  intro t u h ht
  exact le_trans ht (Nat.cast_le.mpr (card_le_card (inter_subset_inter h (Subset.refl I))))

lemma pr_twice (hp : Valid p) (hI : I ⊆ s) {y : ℝ} (hy : 2 * ∑ i ∈ I, p i ≤ y) :
    pr s p (fun t => y ≤ ((t ∩ I).card : ℝ)) ≤ Real.exp (-y/8) := by
  refine (exp_tail hp hI (1/2) (y/2) (fun t _ ht => (by linarith only [ht]))).trans
    (Real.exp_le_exp.mpr ?_)
  have h : Real.exp (1/2) ≤ 7/4 := by
    have hh : Real.exp (1/2) * Real.exp (1/2) < 3 := by
      rw [← Real.exp_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num]
      exact Real.exp_one_lt_three
    nlinarith only [hh]
  linarith only [hy,mul_le_mul_of_nonneg_right h (sum_nonneg (s:=I) fun i _ => (hp i).1)]

lemma cond_twice (hp : Valid p) (F : Finset (Finset ι)) (hI : I ⊆ s) {y : ℝ}
    (hy : 2 * ∑ i ∈ I, p i ≤ y) :
    cond s p F (fun t => y ≤ ((t ∩ I).card : ℝ)) ≤ Real.exp (-y/8) := by
  refine le_trans (cond_increasing hp s F ?_) (pr_twice hp hI hy)
  intro t u h ht
  exact le_trans ht (Nat.cast_le.mpr (card_le_card (inter_subset_inter h (Subset.refl I))))

lemma pr_union {κ : Type} (hp : Valid p) (s : Finset ι) (K : Finset κ)
    (A : κ → Finset ι → Prop) :
    pr s p (fun t => ∃ k ∈ K, A k t) ≤ ∑ k ∈ K, pr s p (A k) := by
  unfold pr avg
  rw [Finset.sum_comm (s:=K)]
  refine sum_le_sum fun t ht => ?_
  have hn : ∀ k ∈ K, 0 ≤ weight s p t * (if A k t then (1:ℝ) else 0) :=
    fun k _ => mul_nonneg (weight_nn hp s t) (by by_cases h : A k t <;> simp [h])
  by_cases hu : ∃ k ∈ K, A k t
  · obtain ⟨k,hk,ha⟩ := hu
    simpa [ha,show ∃ j ∈ K, A j t from ⟨k,hk,ha⟩] using single_le_sum hn hk
  · simpa [hu] using sum_nonneg hn

lemma cond_union {κ : Type} (hp : Valid p) (s : Finset ι) (F : Finset (Finset ι))
    (K : Finset κ) (A : κ → Finset ι → Prop) :
    cond s p F (fun t => ∃ k ∈ K, A k t) ≤ ∑ k ∈ K, cond s p F (A k) := by
  unfold cond
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pr_nn hp _ _))
  refine le_trans (pr_mono hp ?_) (pr_union hp s K (fun k t => A k t ∧ avoid F t))
  rintro t _ ⟨⟨k,hk,ha⟩,h⟩
  exact ⟨k,hk,ha,h⟩

lemma exists_avoid {κ : Type} (hp : Valid p) (h : Budget s p F ξ) (hξ : ξ ≤ 1/2)
    (K : Finset κ) (A : κ → Finset ι → Prop)
    (hsum : (∑ k ∈ K, cond s p F (A k)) < 1) :
    ∃ t ⊆ s, avoid F t ∧ ∀ k ∈ K, ¬ A k t := by
  by_contra hn
  have hz : pr s p (avoid F) ≤ pr s p (fun t => (∃ k ∈ K, A k t) ∧ avoid F t) := by
    refine pr_mono hp fun t ht h' => ⟨?_, h'⟩
    by_contra hno
    exact hn ⟨t,ht,h',fun k hk ha => hno ⟨k,hk,ha⟩⟩
  have hh := (cond_union hp s F K A).trans_lt hsum
  rw [cond, div_lt_iff₀ (pr_avoid_pos hp (h.small hp hξ)),one_mul] at hh
  exact hh.not_ge hz

end
end PL567
end

section
/- Two-stage Bernoulli exposure for Erdős 567. Truncate the expensive
   first-stage outcomes only after applying the Harris bound. -/

namespace PL567
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {p : ι → ℝ} {s : Finset ι}

lemma pr_or (hp : Valid p) (s : Finset ι) (A B : Finset ι → Prop) :
    pr s p (fun t => A t ∨ B t) ≤ pr s p A + pr s p B := by
  unfold pr avg
  rw [←sum_add_distrib]
  exact sum_le_sum fun t _ => by
    by_cases a : A t <;> by_cases b : B t <;> simp [a,b,weight_nn hp s t]

lemma pr_partition (s I : Finset ι) (p : ι → ℝ) :
    ∑ u ∈ I.powerset, pr s p (fun t => t ∩ I = u) = 1 := by
  conv => rhs; rw [←pr_true s p]
  unfold pr avg
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have ht : t ∩ I ∈ I.powerset := mem_powerset.mpr inter_subset_right
  rw [sum_eq_single (t ∩ I)]
  · simp
  · intro u hu h
    simp [Ne.symm h]
  · exact fun h => (h ht).elim

lemma pr_adaptive (hp : Valid p) (s I : Finset ι) (J : Finset ι → Finset ι)
    (D : Finset ι → Prop) {y : ℝ}
    (hd : ∀ u ⊆ I, Disjoint I (J u))
    (hs : ∀ u ⊆ I, J u ⊆ s)
    (hm : ∀ t, ¬ D t → 4 * ∑ i ∈ J (t ∩ I), p i ≤ y) :
    pr s p (fun t => y ≤ ((t ∩ J (t ∩ I)).card:ℝ)) ≤
      pr s p D + Real.exp (-y/2) := by
  let E := fun u t => t ∩ I = u ∧ y ≤ ((t ∩ J u).card:ℝ)
  let A := fun u => if 4 * ∑ i ∈ J u, p i ≤ y then E u else (fun _ => False)
  refine le_trans ?_ ((pr_or hp s D (fun t => ∃ u ∈ I.powerset, A u t)).trans
    (add_le_add (le_refl _) ((pr_union hp s I.powerset A).trans ?_)))
  · refine pr_mono hp fun t _ ht => ?_
    by_cases h : D t
    · exact Or.inl h
    · refine Or.inr ⟨t ∩ I, mem_powerset.mpr inter_subset_right,?_⟩
      simp only [A,ite_eq_left (hm t h)]
      exact ⟨rfl,ht⟩
  · conv => rhs; rw [←one_mul (Real.exp _),←pr_partition s I p,Finset.sum_mul]
    refine sum_le_sum fun u hu => ?_
    have hu' := mem_powerset.mp hu
    unfold A
    split
    next h =>
      have hi : pr s p (E u) = pr s p (fun t => t ∩ I = u) *
          pr s p (fun t => y ≤ ((t ∩ J u).card:ℝ)) := by
        unfold E
        apply pr_indep
        intro i
        by_cases h : i ∈ I
        · exact Or.inr fun t => by simp only [insert_inter_of_notMem (disjoint_left.mp (hd u hu') h)]
        · exact Or.inl fun t => by simp only [insert_inter_of_notMem h]
      rw [hi]
      exact mul_le_mul_of_nonneg_left (pr_upper hp (hs u hu') h) (pr_nn hp _ _)
    next =>
      have hn := mul_nonneg (pr_nn hp s (fun t => t ∩ I = u)) (Real.exp_pos (-y/2)).le
      simpa [pr,avg] using hn

lemma cond_adaptive (hp : Valid p) (s I : Finset ι) (F : Finset (Finset ι))
    {J : Finset ι → Finset ι} (hj : Monotone J)
    (D : Finset ι → Prop) {y : ℝ}
    (hd : ∀ u ⊆ I, Disjoint I (J u))
    (hs : ∀ u ⊆ I, J u ⊆ s)
    (hm : ∀ t, ¬ D t → 4 * ∑ i ∈ J (t ∩ I), p i ≤ y) :
    cond s p F (fun t => y ≤ ((t ∩ J (t ∩ I)).card:ℝ)) ≤
      pr s p D + Real.exp (-y/2) := by
  refine le_trans (cond_increasing hp s F ?_) (pr_adaptive hp s I J D hd hs hm)
  intro t u h ht
  exact le_trans ht (Nat.cast_le.mpr
    (card_le_card (inter_subset_inter h (hj (inter_subset_inter h (Subset.refl I))))))

end
end PL567
end

section
/- Parameters from P. Liu, 13 December 2026, Erdős 567, equations (5), (6).
   We only need an unbounded ratio along the chosen sequence. -/

namespace PL567.Scale
noncomputable section
open Filter

def eta : ℝ := 1/100000000
def gamma : ℝ := 1/10000000
def a : ℝ := (1/10 + eta - gamma) / 24
def delta : ℝ := 5/10000000
def b (q : ℕ) := q ^ 24
def M (q : ℕ) := (b q) ^ 3
def n (q : ℕ) := q ^ 600
def N (q : ℕ) := n q * M q
def x (q : ℕ) := (q:ℝ) ^ ((336:ℝ) - eta)
def t (q : ℕ) := ⌈x q⌉₊
def h (q : ℕ) := ⌊(t q:ℝ) / (q:ℝ)^5⌋₊
def d (q : ℕ) := (q:ℝ) ^ ((2881:ℝ) / 10)
def D0 (q : ℕ) := (q:ℝ) * d q
def activation (q : ℕ) := (q:ℝ) ^ (-a)
def supp (q : ℕ) := (q:ℝ)^6 / (t q:ℝ)

theorem M_eq (q : ℕ) : M q = q ^ 72 := by
  unfold M b
  rw [← pow_mul]

theorem N_eq (q : ℕ) : N q = q ^ 672 := by
  unfold N n
  rw [M_eq, ← pow_add]

theorem x_le (q : ℕ) : x q ≤ (t q:ℝ) := Nat.le_ceil _

theorem t_lt (q : ℕ) : (t q:ℝ) < x q + 1 :=
  Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)

variable {q : ℕ}

lemma x_ge_q (hq : 1 ≤ q) : (q:ℝ) ≤ x q := by
  change (q:ℝ) ≤ (q:ℝ) ^ ((336:ℝ) - eta)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ q by exact_mod_cast hq) (show (1:ℝ) ≤ (336:ℝ) - eta by norm_num [eta])

lemma t_le_two (hq : 1 ≤ q) : (t q:ℝ) ≤ 2 * x q := by
  linarith only [t_lt q,x_ge_q hq,show (1:ℝ) ≤ q by exact_mod_cast hq]

theorem D0_eq (hq : 0 < q) : D0 q = (q:ℝ)^((2891:ℝ)/10) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  rw [D0,d,show (2891:ℝ)/10 = (2881:ℝ)/10 + 1 by norm_num,Real.rpow_add_one hp.ne',mul_comm]

theorem collision (hq : 0 < q) :
    D0 q ^ 2 / (n q:ℝ) = (q:ℝ)^((-218:ℝ)/10) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  unfold n
  rw [D0_eq hq,Nat.cast_pow,←Real.rpow_mul_natCast hp.le,←Real.rpow_sub_natCast hp.ne']
  congr 1
  norm_num

theorem shadow (hq : 1 ≤ q) :
    D0 q * (b q:ℝ)^2 ≤ (t q:ℝ) * (q:ℝ)^((111:ℝ)/100) := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (x_le q) (Real.rpow_nonneg hp.le _))
  unfold b x
  rw [D0_eq hq,Nat.cast_pow,←pow_mul,←Real.rpow_add_natCast hp.ne',←Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
  norm_num [eta]

theorem active (hq : 0 < q) :
    d q * (b q:ℝ)^2 * activation q ^ 24 = x q * (q:ℝ)^gamma := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  unfold d b activation x
  rw [Nat.cast_pow,←pow_mul,←Real.rpow_add_natCast hp.ne',←Real.rpow_mul_natCast hp.le,
      ←Real.rpow_add hp,←Real.rpow_add hp]
  congr 1
  norm_num [eta,gamma,a]

theorem quadratic (hq : 0 < q) :
    (N q:ℝ) = (q:ℝ)^(2*eta) * x q * x q := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  unfold x
  rw [N_eq,Nat.cast_pow,←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_natCast _ 672]
  congr 1
  norm_num [eta]

theorem gap (C : ℕ) : ∀ᶠ q : ℕ in atTop, 2 ≤ t q ∧ C * t q * t q < N q := by
  have hlim : Tendsto (fun q : ℕ => (q:ℝ) ^ (2*eta)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [eta] : 0 < 2*eta)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlim.eventually (eventually_gt_atTop (4 * (C:ℝ)))]
    with q hq hg
  have h1 : 1 ≤ q := by omega
  have h2 : (2:ℝ) ≤ x q := le_trans (by exact_mod_cast hq : (2:ℝ) ≤ q) (x_ge_q h1)
  have hx : 0 < x q := by linarith only [h2]
  constructor
  · exact_mod_cast h2.trans (x_le q)
  · suffices h : (C:ℝ) * t q * t q < N q by exact_mod_cast h
    rw [quadratic h1]
    calc
      _ ≤ (C:ℝ) * (2 * x q) * (2 * x q) := by gcongr <;> exact t_le_two h1
      _ = 4 * (C:ℝ) * x q * x q := by ring
      _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hg hx) hx


open scoped Topology

theorem x_atTop : Tendsto x atTop atTop :=
  (tendsto_rpow_atTop (by norm_num [eta] : 0 < (336:ℝ)-eta)).comp tendsto_natCast_atTop_atTop

theorem t_atTop : Tendsto t atTop atTop := tendsto_nat_ceil_atTop.comp x_atTop

theorem active_ratio : Tendsto
    (fun q : ℕ => d q * (b q:ℝ)^2 * activation q ^ 24 / (t q:ℝ) / (q:ℝ)^gamma)
    atTop (𝓝 1) := by
  have h₁ : Tendsto (fun q => (t q:ℝ) / x q) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp x_atTop
  have h₂ := h₁.inv₀ one_ne_zero
  rw [inv_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hg : 0 < (q:ℝ)^gamma := Real.rpow_pos_of_pos (by exact_mod_cast hq) _
  rw [active hq,inv_div,div_right_comm,mul_div_cancel_right₀ _ hg.ne']

theorem seed_atTop : Tendsto (fun j : ℕ => 2 * (2 ^ j : ℕ) ^ 144) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun j : ℕ => 2 ^ j) ?_
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ)))
  intro j
  exact (Nat.le_self_pow (by decide : 144 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem seed_gap (C : ℕ) : ∀ᶠ j : ℕ in atTop,
    let q := 2 * (2 ^ j : ℕ) ^ 144
    2 ≤ t q ∧ C * t q * t q < N q :=
  seed_atTop.eventually (gap C)

end
end PL567.Scale
end

section
/- Erdős 813. An augmented adjacency is an edge or a pair of distinct
   pages on one root edge. Our stronger construction invariant rules
   out both K4 and a pair of diamonds with adjacent outer tips. -/
open SimpleGraph Finset
namespace PL567

variable {V : Type} {G : SimpleGraph V} {a b x y z : V}

def Sparse (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ U : Finset V, t ≤ U.card → ∃ x ∈ U, ∃ y ∈ U, G.Adj x y

structure Pages (G : SimpleGraph V) (a b x y : V) : Prop where
  root : G.Adj a b
  xa : G.Adj x a
  xb : G.Adj x b
  ya : G.Adj y a
  yb : G.Adj y b
  ne : x ≠ y

def D (G : SimpleGraph V) (x y : V) : Prop := ∃ a b, Pages G a b x y

theorem Pages.d (p : Pages G a b x y) : D G x y := ⟨a,b,p⟩
theorem Pages.swap (p : Pages G a b x y) : Pages G a b y x :=
  ⟨p.root,p.ya,p.yb,p.xa,p.xb,p.ne.symm⟩
theorem D.symm (p : D G x y) : D G y x := by
  obtain ⟨a,b,h⟩ := p
  exact h.swap.d
theorem D.ne (p : D G x y) : x ≠ y := by
  obtain ⟨a,b,hp⟩ := p
  exact hp.ne

def aug (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ D G x y
  symm := ⟨fun _ _ h => h.imp Adj.symm D.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) (fun d => d.ne rfl)⟩

def Safe (G : SimpleGraph V) : Prop :=
  (∀ ⦃x y⦄, D G x y → ¬G.Adj x y) ∧
  (∀ ⦃x y z⦄, D G x z → D G y z → ¬G.Adj x y)

end PL567
end

section
/- Two-stage edge deletion following P. Liu's combination method.
   We additionally protect two consecutive diamond-tip pairs, including
   when the diamonds are in opposite layers. -/
open SimpleGraph
namespace PL567

variable {V : Type} {G H G' H' : SimpleGraph V} {a b x y z : V}

def EE (G : SimpleGraph V) (x y : V) : Prop := ∃ z, G.Adj x z ∧ G.Adj y z

def ED (G : SimpleGraph V) (x y : V) : Prop := ∃ z, G.Adj x z ∧ D G y z

def DD (G : SimpleGraph V) (x y : V) : Prop := ∃ z, D G x z ∧ D G y z

theorem Pages.mono (p : Pages G a b x y) (h : G ≤ H) : Pages H a b x y :=
  ⟨h p.root,h p.xa,h p.xb,h p.ya,h p.yb,p.ne⟩
theorem D.mono (p : D G x y) (h : G ≤ H) : D H x y := by
  obtain ⟨a,b,hp⟩ := p
  exact (hp.mono h).d
theorem EE.mono (p : EE G x y) (h : G ≤ H) : EE H x y := by
  obtain ⟨z,hx,hy⟩ := p
  exact ⟨z,h hx,h hy⟩
theorem ED.mono (p : ED G x y) (h : G ≤ H) : ED H x y := by
  obtain ⟨z,hx,hy⟩ := p
  exact ⟨z,h hx,hy.mono h⟩
theorem DD.mono (p : DD G x y) (h : G ≤ H) : DD H x y := by
  obtain ⟨z,hx,hy⟩ := p
  exact ⟨z,hx.mono h,hy.mono h⟩

theorem Safe.mono (s : Safe G) (h : H ≤ G) : Safe H :=
  ⟨fun _ _ d e => s.1 (d.mono h) (h e),
   fun _ _ _ d f e => s.2 (d.mono h) (f.mono h) (h e)⟩

/-- Constraints imposed on the left graph by the right graph. -/
structure Avoid (G H : SimpleGraph V) : Prop where
  edge : ∀ ⦃x y⦄, G.Adj x y → ¬ EE H x y
  page : ∀ ⦃x y⦄, D G x y → ¬ EE H x y
  path : ∀ ⦃x y⦄, G.Adj x y → ¬ ED H x y
  double : ∀ ⦃x y⦄, G.Adj x y → ¬ DD H x y
  hinge : ∀ ⦃x y⦄, D G x y → ¬ ED H x y

theorem Avoid.mono (w : Avoid G H) (g : G' ≤ G) (h : H' ≤ H) : Avoid G' H' :=
  ⟨fun _ _ p q => w.edge (g p) (q.mono h),fun _ _ p q => w.page (p.mono g) (q.mono h),
   fun _ _ p q => w.path (g p) (q.mono h),
   fun _ _ p q => w.double (g p) (q.mono h),fun _ _ p q => w.hinge (p.mono g) (q.mono h)⟩

theorem Avoid.triangle (g : Avoid G H) (h : Avoid H G)
    (r : G.Adj a b) (xa : (G ⊔ H).Adj x a) (xb : (G ⊔ H).Adj x b) :
    G.Adj x a ∧ G.Adj x b := by
  rcases xa with xa | xa <;> rcases xb with xb | xb
  · exact ⟨xa,xb⟩
  · exact (h.edge xb ⟨a,xa,r.symm⟩).elim
  · exact (h.edge xa ⟨b,xb,r⟩).elim
  · exact (g.edge r ⟨x,xa.symm,xb.symm⟩).elim

theorem Avoid.pages (g : Avoid G H) (h : Avoid H G)
    (r : G.Adj a b) (p : Pages (G ⊔ H) a b x y) : Pages G a b x y :=
  let hx := g.triangle h r p.xa p.xb
  let hy := g.triangle h r p.ya p.yb
  ⟨r,hx.1,hx.2,hy.1,hy.2,p.ne⟩

theorem Avoid.side (g : Avoid G H) (h : Avoid H G)
    (d : D (G ⊔ H) x y) : D G x y ∨ D H x y := by
  obtain ⟨a,b,p⟩ := d
  rcases p.root with r | r
  · exact .inl (g.pages h r p).d
  · rw [sup_comm] at p
    exact .inr (h.pages g r p).d

theorem Avoid.protected (g : Avoid G H) (h : Avoid H G) (s : Safe G)
    (e : G.Adj x y) (d : D (G ⊔ H) x y) : False := by
  rcases g.side h d with d|⟨a,b,p⟩
  · exact s.1 d e
  exact g.edge e ⟨a,p.xa,p.ya⟩

theorem Avoid.two (g : Avoid G H) (h : Avoid H G) (s : Safe G)
    (e : G.Adj x y) (p : D (G ⊔ H) x z) (r : D (G ⊔ H) y z) : False := by
  rcases g.side h p with d|d <;> rcases g.side h r with f|f
  · exact s.2 d f e
  · exact h.hinge f ⟨x,e.symm,d.symm⟩
  · exact h.hinge d ⟨y,e,f.symm⟩
  · exact g.double e ⟨z,d,f⟩

theorem Safe.join (s : Safe G) (t : Safe H) (g : Avoid G H) (h : Avoid H G) :
    Safe (G ⊔ H) := by
  constructor
  · rintro x y d (e|e)
    · exact g.protected h s e d
    rw [sup_comm] at d
    exact h.protected g t e d
  · rintro x y z p r (e|e)
    · exact g.two h s e p r
    rw [sup_comm] at p r
    exact h.two g t e p r

def NoTri (G : SimpleGraph V) : Prop := ∀ ⦃x y⦄, G.Adj x y → ¬ EE G x y

theorem NoTri.empty (h : NoTri G) : ¬ D G x y := by
  rintro ⟨a,b,p⟩
  exact h p.root ⟨x,p.xa.symm,p.xb.symm⟩

theorem NoTri.safe (h : NoTri G) : Safe G :=
  ⟨fun _ _ p => (h.empty p).elim,fun _ _ _ p => (h.empty p).elim⟩

structure Supplement (G B : SimpleGraph V) : Prop where
  candidate : ∀ ⦃x y⦄, B.Adj x y → ¬ EE G x y ∧ ¬ ED G x y ∧ ¬ DD G x y
  avoid_pair : ∀ ⦃x y⦄, G.Adj x y ∨ D G x y → ¬ EE B x y
  avoid_triangle : NoTri B

namespace Supplement
variable {B : SimpleGraph V} (u : Supplement G B)
include u

theorem forward : Avoid G B :=
  ⟨fun _ _ p => u.avoid_pair (.inl p),fun _ _ p => u.avoid_pair (.inr p),
    by rintro _ _ _ ⟨_,_,d⟩; exact u.avoid_triangle.empty d,
    by rintro _ _ _ ⟨_,_,d⟩; exact u.avoid_triangle.empty d,
    by rintro _ _ _ ⟨_,_,d⟩; exact u.avoid_triangle.empty d⟩

theorem backward : Avoid B G :=
  ⟨fun _ _ p => (u.candidate p).1,fun _ _ p => (u.avoid_triangle.empty p).elim,
    fun _ _ p => (u.candidate p).2.1,fun _ _ p => (u.candidate p).2.2,
    fun _ _ p => (u.avoid_triangle.empty p).elim⟩

theorem safe (s : Safe G) : Safe (G ⊔ B) :=
  s.join u.avoid_triangle.safe u.forward u.backward

theorem pages (p : Pages (G ⊔ B) a b x y) : Pages G a b x y := by
  rcases p.root with r | r
  · exact u.forward.pages u.backward r p
  · rw [sup_comm] at p
    exact (u.avoid_triangle.empty (u.backward.pages u.forward r p).d).elim

theorem eqD : D (G ⊔ B) x y ↔ D G x y := by
  constructor
  · rintro ⟨a,b,p⟩
    exact (u.pages p).d
  · exact fun d => d.mono le_sup_left

end Supplement

/-- Enough of the blocking predicate for safety, computed before deletion. -/
structure Blocks (G : SimpleGraph V) (O : V → V → Prop) : Prop where
  pair : ∀ ⦃x y⦄, x ≠ y → EE G x y → O x y
  path : ∀ ⦃x y⦄, x ≠ y → ED G x y → O x y
  double : ∀ ⦃x y⦄, x ≠ y → DD G x y → O x y

structure Retains (G R : SimpleGraph V) (O : V → V → Prop) : Prop where
  sub : R ≤ G
  edge : ∀ ⦃x y⦄, R.Adj x y → ¬ O x y
  page : ∀ ⦃x y⦄, D R x y → ¬ O x y

theorem Retains.avoids {O : V → V → Prop} (g : Retains G G' O) (h : Blocks H O) :
    Avoid G' H :=
  ⟨fun _ _ p q => g.edge p (h.pair p.ne q),fun _ _ p q => g.page p (h.pair p.ne q),
   fun _ _ p q => g.edge p (h.path p.ne q),
   fun _ _ p q => g.edge p (h.double p.ne q),fun _ _ p q => g.page p (h.path p.ne q)⟩

theorem Safe.interlace {O P : V → V → Prop} (s : Safe G) (t : Safe H)
    (g : Blocks G O) (h : Blocks H P) (r : Retains G G' P) (w : Retains H H' O) :
    Safe (G' ⊔ H') :=
  (s.mono r.sub).join (t.mono w.sub) ((r.avoids h).mono le_rfl w.sub)
    ((w.avoids g).mono le_rfl r.sub)

end PL567
end

section
/- Independent development following P. Liu, Erdős 567, sections 3.3,
4.2 and 6.1. Use one family of embeddings for each stage of lifting. -/
open SimpleGraph
namespace PL567
variable {V S I : Type} (A : I → S ↪ V)
  {G : SimpleGraph S} {i j k : I} {a b x y z : V} {u v : S} {P Q : I → Prop}

def Inside (i : I) (x : V) : Prop := ∃ u, A i u = x

/-- A hypergraph of girth at least four in terms of its incident points. -/
structure Clean : Prop where
  single : ∀ ⦃i j x y⦄, x ≠ y → Inside A i x → Inside A i y →
    Inside A j x → Inside A j y → i = j
  triangle : ∀ ⦃i j k x y z⦄, x ≠ y → y ≠ z → z ≠ x →
    Inside A i x → Inside A i y → Inside A j y → Inside A j z →
    Inside A k z → Inside A k x → i = j ∨ j = k ∨ k = i

def Copies (G : SimpleGraph S) (P : I → Prop) : SimpleGraph V where
  Adj x y := ∃ i, P i ∧ ∃ u v, G.Adj u v ∧ A i u = x ∧ A i v = y
  symm := by
    constructor
    rintro x y ⟨i,hi,u,v,e,rfl,rfl⟩
    exact ⟨i,hi,v,u,e.symm,rfl,rfl⟩
  loopless := ⟨by
    rintro x ⟨i,_,u,v,e,rfl,h⟩
    exact e.ne ((A i).injective h.symm)⟩

def Shadow := Copies A ⊤ (fun _ => True)

variable {A}

theorem inside (i : I) (u : S) : Inside A i (A i u) := ⟨u,rfl⟩

theorem Copies.inject (h : P i) (e : G.Adj u v) : (Copies A G P).Adj (A i u) (A i v) :=
  ⟨i,h,u,v,e,rfl,rfl⟩

theorem Copies.mono (h : ∀ i, P i → Q i) : Copies A G P ≤ Copies A G Q := by
  rintro x y ⟨i,hi,t⟩
  exact ⟨i,h _ hi,t⟩

theorem Copies.shadow : Copies A G P ≤ Shadow A := by
  rintro x y ⟨i,_,u,v,e,rfl,rfl⟩
  exact ⟨i,trivial,u,v,e.ne,rfl,rfl⟩

theorem Clean.join (c : Clean A) (ne : x ≠ y) (ix : Inside A i x) (iy : Inside A i y)
    (xz : (Copies A G P).Adj x z) (yz : (Copies A G P).Adj y z) : Inside A i z := by
  obtain ⟨j,_,v,w,e,ev,ew⟩ := Copies.shadow yz
  obtain ⟨k,_,s,t,d,es,et⟩ := Copies.shadow xz.symm
  have jy : Inside A j y := ⟨v,ev⟩
  have jz : Inside A j z := ⟨w,ew⟩
  have kz : Inside A k z := ⟨s,es⟩
  have kx : Inside A k x := ⟨t,et⟩
  rcases c.triangle ne yz.ne xz.ne.symm ix iy jy jz kz kx with rfl|rfl|rfl
  · exact jz
  · rw [c.single ne ix iy kx jy]
    exact jz
  · exact kz

theorem Clean.reflect (c : Clean A) (e : (Copies A G P).Adj (A i u) (A i v)) :
    P i ∧ G.Adj u v := by
  have ne := e.ne
  obtain ⟨j,hj,s,t,d,es,et⟩ := e
  have h := c.single ne (inside i u) (inside i v) ⟨s,es⟩ ⟨t,et⟩
  subst j
  rw [← (A i).injective es,← (A i).injective et]
  exact ⟨hj,d⟩

theorem Clean.pages (c : Clean A) (p : Pages (Copies A G P) a b x y) :
    ∃ i, P i ∧ ∃ u v s t, Pages G u v s t ∧
      A i u = a ∧ A i v = b ∧ A i s = x ∧ A i t = y := by
  obtain ⟨i,h,u,v,e,eu,ev⟩ := p.root
  obtain ⟨s,es⟩ := c.join p.root.ne ⟨u,eu⟩ ⟨v,ev⟩ p.xa.symm p.xb.symm
  obtain ⟨t,et⟩ := c.join p.root.ne ⟨u,eu⟩ ⟨v,ev⟩ p.ya.symm p.yb.symm
  refine ⟨i,h,u,v,s,t,?_,eu,ev,es,et⟩
  subst a b x y
  exact ⟨e,(c.reflect p.xa).2,(c.reflect p.xb).2,(c.reflect p.ya).2,(c.reflect p.yb).2,
    fun hst => p.ne (congrArg (A i) hst)⟩

theorem Clean.diamond (c : Clean A) (p : D (Copies A G P) x y) :
    (Copies A (aug G) P).Adj x y := by
  obtain ⟨a,b,h⟩ := p
  obtain ⟨i,hi,u,v,r,s,hp,_,_,rfl,rfl⟩ := c.pages h
  exact Copies.inject hi (.inr hp.d)

theorem Clean.reflectD (c : Clean A) (p : D (Copies A G P) (A i u) (A i v)) :
    D G u v := by
  have ne := p.ne
  obtain ⟨a,b,h⟩ := p
  obtain ⟨j,_,r,s,t,w,hp,_,_,ht,hw⟩ := c.pages h
  have ij := c.single ne (inside i u) (inside i v) ⟨t,ht⟩ ⟨w,hw⟩
  subst j
  rw [←(A i).injective ht,←(A i).injective hw]
  exact hp.d

theorem Clean.safe (c : Clean A) (s : Safe G) : Safe (Copies A G P) := by
  constructor
  · rintro x y d ⟨i,_,u,v,h,rfl,rfl⟩
    exact s.1 (c.reflectD d) h
  · rintro x y z d f ⟨i,_,u,v,h,rfl,rfl⟩
    obtain ⟨w,rfl⟩ := c.join ((A i).injective.ne h.ne) (inside i u) (inside i v)
      (c.diamond d) (c.diamond f)
    exact s.2 (c.reflectD d) (c.reflectD f) h

theorem Clean.pages_in_shadow (c : Clean A) (d : D (Copies A G P) x y) :
    (Shadow A).Adj x y := by
  obtain ⟨a,b,p⟩ := d
  obtain ⟨i,_,u,v,s,t,w,_,_,rfl,rfl⟩ := c.pages p
  exact ⟨i,trivial,s,t,w.ne,rfl,rfl⟩

theorem Clean.nonadj (c : Clean A) (s : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v)
    (d : D (Copies A G P) x y) : ¬(Copies A G P).Adj x y := by
  obtain ⟨a,b,p⟩ := d
  obtain ⟨i,_,u,v,s',t,w,_,_,rfl,rfl⟩ := c.pages p
  exact fun e => s w.d (c.reflect e).2

section Project
variable {W J : Type} {B : J → S ↪ W} {π : V → W} {f : I → J}

structure Project (A : I → S ↪ V) (B : J → S ↪ W) (π : V → W) (f : I → J) : Prop where
  map : ∀ i u, π (A i u) = B (f i) u

theorem Project.inside (m : Project A B π f) (h : Inside A i x) :
    Inside B (f i) (π x) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,(m.map i u).symm⟩

theorem Project.ne (m : Project A B π f) (h : x ≠ y)
    (ix : Inside A i x) (iy : Inside A i y) : π x ≠ π y := by
  obtain ⟨u,rfl⟩ := ix
  obtain ⟨v,rfl⟩ := iy
  rw [m.map,m.map]
  exact (B _).injective.ne (fun e => h (congrArg (A i) e))

theorem Project.edge (m : Project A B π f) (e : (Copies A G P).Adj x y) :
    (Copies B G (fun _ => True)).Adj (π x) (π y) := by
  obtain ⟨i,_,u,v,e,rfl,rfl⟩ := e
  exact ⟨f i,trivial,u,v,e,(m.map i u).symm,(m.map i v).symm⟩

theorem Project.page (m : Project A B π f) (c : Clean A) (p : D (Copies A G P) x y) :
    D (Copies B G (fun _ => True)) (π x) (π y) := by
  obtain ⟨a,b,p⟩ := p
  refine ⟨π a,π b,m.edge p.root,m.edge p.xa,m.edge p.xb,m.edge p.ya,m.edge p.yb,?_⟩
  obtain ⟨i,_,u,v,s,t,w,_,_,rfl,rfl⟩ := c.pages p
  exact m.ne p.ne (PL567.inside i s) (PL567.inside i t)

theorem Project.clean (m : Project A B π f) (c : Clean B)
    (single : ∀ ⦃i j x y⦄, f i = f j → x ≠ y → Inside A i x → Inside A i y →
      Inside A j x → Inside A j y → i = j)
    (tri : ∀ ⦃i j k x y z⦄, f i = f j → f j = f k → x ≠ y → y ≠ z → z ≠ x →
      Inside A i x → Inside A i y → Inside A j y → Inside A j z →
      Inside A k z → Inside A k x → i = j ∨ j = k ∨ k = i) : Clean A := by
  constructor
  · intro i j x y ne ix iy jx jy
    exact single (c.single (m.ne ne ix iy) (m.inside ix) (m.inside iy)
      (m.inside jx) (m.inside jy)) ne ix iy jx jy
  · intro i j k x y z xy yz zx ix iy jy jz kz kx
    have a := m.ne xy ix iy
    have b := m.ne yz jy jz
    have d := m.ne zx kz kx
    have fi := m.inside ix
    have ft := m.inside iy
    have gj := m.inside jy
    have gs := m.inside jz
    have hk := m.inside kz
    have hr := m.inside kx
    have e : Inside B (f i) (π z) :=
      c.join (G:=⊤) (P:=fun _ => True) a fi ft
        (by obtain ⟨u,hu⟩ := hr; obtain ⟨v,hv⟩ := hk
            exact ⟨f k,trivial,u,v,fun he => d (hv.symm.trans ((congrArg (B _) he.symm).trans hu)),hu,hv⟩)
        (by obtain ⟨u,hu⟩ := gj; obtain ⟨v,hv⟩ := gs
            exact ⟨f j,trivial,u,v,fun he => b (hu.symm.trans ((congrArg (B _) he).trans hv)),hu,hv⟩)
    have h := c.single b ft e gj gs
    have l := c.single d e fi hk hr
    exact tri h (h.symm.trans l) xy yz zx ix iy jy jz kz kx

end Project

def Keep (A : I → S ↪ V) (O : V → V → Prop) (i : I) : Prop :=
  ∀ u v, u ≠ v → ¬ O (A i u) (A i v)

theorem Clean.retains {O : V → V → Prop} {B B' : SimpleGraph V}
    (c : Clean A) (s : Supplement (Copies A G P) B)
    (hb : B' ≤ B) (he : ∀ ⦃x y⦄, B'.Adj x y → ¬ O x y) :
    Retains (Copies A G P ⊔ B) (Copies A G (fun i => P i ∧ Keep A O i) ⊔ B') O := by
  have sub : Copies A G (fun i => P i ∧ Keep A O i) ≤ Copies A G P :=
    Copies.mono (fun _ h => h.1)
  have step : Supplement (Copies A G (fun i => P i ∧ Keep A O i)) B' :=
    ⟨fun _ _ e => ⟨fun w => (s.candidate (hb e)).1 (w.mono sub),
      fun w => (s.candidate (hb e)).2.1 (w.mono sub),
      fun w => (s.candidate (hb e)).2.2 (w.mono sub)⟩,
     fun _ _ w d => s.avoid_pair (w.imp (fun t => sub t) (fun t => t.mono sub)) (d.mono hb),
     fun _ _ e w => s.avoid_triangle (hb e) (w.mono hb)⟩
  refine ⟨sup_le_sup sub hb,?_,?_⟩
  · rintro x y (⟨i,h,u,v,e,rfl,rfl⟩|e)
    · exact h.2 u v e.ne
    · exact he e
  · intro x y d
    obtain ⟨a,b,p⟩ := d
    obtain ⟨i,h,u,v,s,t,w,_,_,rfl,rfl⟩ := c.pages (step.pages p)
    exact h.2 s t w.ne

end PL567
end

section
/- Random blocks as in P. Liu (December 13, 2026), Erdős 567, §3.3.
   The exact first moments follow by permutation symmetry. -/

namespace PL567.RandomBlock
open Finset
open scoped Classical
noncomputable section

variable (S : Type) [Fintype S] {V : Type} [Fintype V]

def labels (e : S ↪ V) : Finset V := univ.map e

def contain (A : Finset V) : Finset (S ↪ V) :=
  univ.filter fun e => A ⊆ labels S e

def mass (w : ℝ) (A : Finset V) : ℝ := ∑ _ ∈ contain S A, w

lemma mass_card (w : ℝ) (A : Finset V) :
    mass S w A = ((contain S A).card:ℝ) * w := by simp [mass]

omit [Fintype V] in
lemma labels_card (e : S ↪ V) : (labels S e).card = Fintype.card S := by simp [labels]

omit [Fintype V] in
lemma mem_labels {e : S ↪ V} {x : V} : x ∈ labels S e ↔ ∃ s, e s = x := by
  simp [labels]

lemma mem_contain {A : Finset V} {e : S ↪ V} : e ∈ contain S A ↔ A ⊆ labels S e := by
  simp [contain]

lemma count_symm {A : Finset V} {x y : V} (hx : x ∉ A) (hy : y ∉ A) :
    (contain S (insert x A)).card = (contain S (insert y A)).card := by
  let σ := Equiv.swap x y
  let f := fun e : S ↪ V => e.trans σ.toEmbedding
  have hm (e : S ↪ V) {z : V} (hz : z ∈ labels S e) : σ z ∈ labels S (f e) := by
    obtain ⟨u, rfl⟩ := (mem_labels S).mp hz
    exact (mem_labels S).mpr ⟨u,rfl⟩
  have ha (e : S ↪ V) (he : A ⊆ labels S e) : A ⊆ labels S (f e) := by
    intro z hz
    simpa only [σ,Equiv.swap_apply_of_ne_of_ne (show z ≠ x from fun e => hx (e ▸ hz))
      (show z ≠ y from fun e => hy (e ▸ hz))] using hm e (he hz)
  have hf (e : S ↪ V) : f (f e) = e := by
    ext u
    exact Equiv.swap_apply_self x y _
  refine Finset.card_bij' (fun e _ => f e) (fun e _ => f e) ?_ ?_
    (fun e _ => hf e) (fun e _ => hf e)
  · intro e he
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp ((mem_contain S).mp he)
    exact (mem_contain S).mpr (insert_subset_iff.mpr ⟨by simpa [σ] using hm e h₁,ha e h₂⟩)
  · intro e he
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp ((mem_contain S).mp he)
    exact (mem_contain S).mpr (insert_subset_iff.mpr ⟨by simpa [σ] using hm e h₁,ha e h₂⟩)

theorem count_step {A : Finset V} {x : V} (hx : x ∉ A) :
    (Fintype.card V - A.card) * (contain S (insert x A)).card =
      (Fintype.card S - A.card) * (contain S A).card := by
  calc
    _ = ∑ y ∈ univ \ A, ∑ e ∈ contain S A, if y ∈ labels S e then (1:ℕ) else 0 := by
      have hu : (univ \ A).card = Fintype.card V - A.card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ]
      rw [← hu,← smul_eq_mul,← sum_const]
      refine sum_congr rfl fun y hy => ?_
      rw [count_symm S hx (mem_sdiff.mp hy).2,sum_boole,Nat.cast_id]
      congr 1
      ext e
      simp [mem_contain,insert_subset_iff,and_comm]
    _ = _ := by
      rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
      refine sum_congr rfl fun e he => ?_
      rw [sum_boole,Nat.cast_id]
      have hh : ((univ \ A).filter (fun y => y ∈ labels S e)) = labels S e \ A := by
        ext y
        simp [and_comm]
      rw [hh,card_sdiff_of_subset ((mem_contain S).mp he),labels_card]

variable {w : ℝ}

lemma mass_nn (hw : 0 ≤ w) (A : Finset V) : 0 ≤ mass S w A :=
  sum_nonneg fun _ _ => hw

lemma mass_step {A : Finset V} {x : V} (hx : x ∉ A) (hA : A.card ≤ Fintype.card S)
    (w : ℝ) :
    ((Fintype.card V:ℝ) - A.card) * mass S w (insert x A) =
      ((Fintype.card S:ℝ) - A.card) * mass S w A := by
  have hu := congrArg (Nat.cast : ℕ → ℝ) (count_step S hx)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (card_le_univ _),Nat.cast_sub hA] at hu
  rw [mass_card,mass_card,←mul_assoc,hu,mul_assoc]

lemma mass_single (x : V) (w : ℝ) :
    (Fintype.card V:ℝ) * mass S w {x} =
      (Fintype.card S:ℝ) * Fintype.card (S ↪ V) * w := by
  have h := mass_step S (x:=x) (notMem_empty x) (by simp) w
  have he : contain S (∅ : Finset V) = univ := by simp [contain]
  rw [mass_card S w ∅,he,card_univ] at h
  simpa [mul_assoc] using h


lemma mass_ratio (hw : 0 ≤ w) (hq : 2 ≤ Fintype.card S) (hn : Fintype.card S ≤ Fintype.card V)
    {A : Finset V} (ha : A.Nonempty) {x : V} (hx : x ∉ A) :
    mass S w (insert x A) ≤
      ((Fintype.card S:ℝ) - 1) / ((Fintype.card V:ℝ) - 1) * mass S w A := by
  have hq' : (2:ℝ) ≤ Fintype.card S := by exact_mod_cast hq
  have hn' : (Fintype.card S:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hk : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr ha
  have hl : (A.card:ℝ) < Fintype.card V := by
    exact_mod_cast (card_lt_univ_of_notMem hx)
  by_cases hu : A.card ≤ Fintype.card S
  · have h := mass_step S hx hu w
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
    rw [← mul_assoc,h]
    have h' : ((Fintype.card S:ℝ) - A.card) * ((Fintype.card V:ℝ) - 1) ≤
        ((Fintype.card V:ℝ) - A.card) * ((Fintype.card S:ℝ) - 1) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hk)]
    linarith only [mul_le_mul_of_nonneg_right h' (mass_nn S hw A)]
  · have hz : contain S (insert x A) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      have hp := card_le_card (insert_subset_iff.mp ((mem_contain S).mp he)).2
      rw [labels_card] at hp
      contradiction
    rw [mass_card _ _ (insert x A),hz,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (mass_nn S hw _)

theorem mass_many (hw : 0 ≤ w) (hq : 2 ≤ Fintype.card S) (hn : Fintype.card S ≤ Fintype.card V)
    {μ : ℝ} (hm : 1 ≤ μ) {x : V} (hμ : mass S w {x} ≤ μ)
    {Y : Finset V} (hY : Y.Nonempty) (hx : x ∉ Y) :
    mass S w (insert x Y) ≤
      (((Fintype.card S:ℝ) - 1) / ((Fintype.card V:ℝ) - 1) * μ)^Y.card := by
  let c := ((Fintype.card S:ℝ) - 1) / ((Fintype.card V:ℝ) - 1)
  have hq' : (2:ℝ) ≤ Fintype.card S := by exact_mod_cast hq
  have hn' : (Fintype.card S:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hc : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  induction Y using Finset.induction_on with
  | empty => simp at hY
  | @insert y Y hy ih =>
    have hxy : x ≠ y := fun e => hx (mem_insert.mpr (Or.inl e))
    have hr : y ∉ insert x Y := by simp [hxy.symm,hy]
    rw [Finset.insert_comm,card_insert_of_notMem hy,pow_succ']
    refine (mass_ratio S hw hq hn (insert_nonempty x Y) hr).trans ?_
    by_cases he : Y.Nonempty
    · have hi := ih he (fun h => hx (mem_insert_of_mem h))
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc
      exact hi.trans (le_mul_of_one_le_left ((mass_nn S hw _).trans hi) hm)
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty,pow_zero,mul_one]
      exact mul_le_mul_of_nonneg_left hμ hc

def rho (q n : ℕ) (μ : ℝ) := ((q:ℝ)-1) / ((n:ℝ)-1) * μ

lemma rho_nonneg {q n : ℕ} {μ : ℝ} (hq : 2 ≤ q) (hn : q ≤ n) (hμ : 0 ≤ μ) :
    0 ≤ rho q n μ := by
  have h1 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (q:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hμ

lemma rho_le {q n : ℕ} {μ : ℝ} (hq : 2 ≤ q) (hn : q ≤ n) (hμ : 0 ≤ μ) :
    rho q n μ ≤ (q:ℝ) * μ / n := by
  have h1 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (q:ℝ) ≤ n := by exact_mod_cast hn
  rw [←div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ hμ
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

def intensity (S V : Type) [Fintype S] [Fintype V] (μ : ℝ) : ℝ :=
  Fintype.card V * μ / (Fintype.card S * Fintype.card (S ↪ V) : ℝ)

theorem calibrated (hq : 2 ≤ Fintype.card S) (hn : Fintype.card S ≤ Fintype.card V)
    (μ : ℝ) (x : V) :
    mass S (intensity S V μ) {x} = μ := by
  haveI : Nonempty (S ↪ V) := Function.Embedding.nonempty_of_card_le hn
  have hq' : (0:ℝ) < Fintype.card S := by exact_mod_cast (by omega : 0 < Fintype.card S)
  have hn' : (0:ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have he' : (0:ℝ) < Fintype.card (S ↪ V) := by exact_mod_cast Fintype.card_pos
  apply mul_left_cancel₀ hn'.ne'
  rw [mass_single,intensity,mul_div_cancel₀ _ (mul_pos hq' he').ne']


end
end PL567.RandomBlock
end

section
/- P. Liu, Erdős 567, §3.3. A local conditioning budget for random injections.
   The rooted incidence estimate also counts degenerate configurations.
   The conditioning event itself excludes only the prescribed faults. -/

namespace PL567.RandomBlock
open Finset
open scoped Classical
noncomputable section

variable (S V : Type) [Fintype S] [Fintype V]

def trials : Finset (S ↪ V) := univ

def bern (w : ℝ) : (S ↪ V) → ℝ := fun _ => w

structure Rates (w μ : ℝ) : Prop where
  seed : 2 ≤ Fintype.card S
  size : Fintype.card S ≤ Fintype.card V
  nn : 0 ≤ w
  mean : 1 ≤ μ
  point : ∀ x : V, mass S w {x} = μ
  pair_cap : rho (Fintype.card S) (Fintype.card V) μ ≤ 1

variable {V}

def pair (x y : V) : Finset (S ↪ V) :=
  if x ≠ y then contain S {x,y} else ∅

lemma mem_pair {x y : V} {i : S ↪ V} :
    i ∈ pair S x y ↔ x ≠ y ∧ x ∈ labels S i ∧ y ∈ labels S i := by
  by_cases h : x = y <;> simp [pair,h,mem_contain,insert_subset_iff]

def fault (b : Finset (S ↪ V)) : Prop :=
  (∃ i j : S ↪ V, ∃ x y : V, i ≠ j ∧ i ∈ pair S x y ∧ j ∈ pair S x y ∧ b = {i,j}) ∨
  (∃ i j k : S ↪ V, ∃ x y z : V, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
    i ∈ pair S x y ∧ j ∈ pair S y z ∧ k ∈ pair S z x ∧ b = {i,j,k})

def bad (V : Type) [Fintype V] : Finset (Finset (S ↪ V)) := univ.filter (fault S)

lemma bad_iff {b : Finset (S ↪ V)} : b ∈ bad S V ↔ fault S b := by simp [bad]

lemma bad_nonempty (b : Finset (S ↪ V)) (hb : b ∈ bad S V) : b.Nonempty := by
  rcases (bad_iff S).mp hb with ⟨i,j,x,y,_,_,_,rfl⟩|⟨i,j,k,x,y,z,_,_,_,_,_,_,rfl⟩
  · exact insert_nonempty _ _
  · exact insert_nonempty _ _

lemma clean (U : Finset (S ↪ V)) (hu : avoid (bad S V) U) :
    Clean (fun i : U => i.val) := by
  constructor
  · intro i j x y hx hix hiy hjx hjy
    apply Subtype.ext
    by_contra he
    apply hu {i.val,j.val}
    · exact (bad_iff S).mpr (.inl ⟨i.val,j.val,x,y,he,
        (mem_pair S).mpr ⟨hx,(mem_labels S).mpr hix,(mem_labels S).mpr hiy⟩,
        (mem_pair S).mpr ⟨hx,(mem_labels S).mpr hjx,(mem_labels S).mpr hjy⟩,rfl⟩)
    · simp [insert_subset_iff,i.property,j.property]
  · intro i j k x y z xy yz zx hix hiy hjy hjz hkz hkx
    by_cases a : i.val = j.val
    · exact Or.inl (Subtype.ext a)
    by_cases b : j.val = k.val
    · exact Or.inr (Or.inl (Subtype.ext b))
    by_cases c : k.val = i.val
    · exact Or.inr (Or.inr (Subtype.ext c))
    exfalso
    apply hu {i.val,j.val,k.val}
    · exact (bad_iff S).mpr (.inr ⟨i.val,j.val,k.val,x,y,z,a,b,c,
        (mem_pair S).mpr ⟨xy,(mem_labels S).mpr hix,(mem_labels S).mpr hiy⟩,
        (mem_pair S).mpr ⟨yz,(mem_labels S).mpr hjy,(mem_labels S).mpr hjz⟩,
        (mem_pair S).mpr ⟨zx,(mem_labels S).mpr hkz,(mem_labels S).mpr hkx⟩,rfl⟩)
    · simp [insert_subset_iff,i.property,j.property,k.property]

variable {S} {w μ : ℝ} {i j k : S ↪ V} {x y z : V}

lemma Rates.pos (r : Rates S V w μ) : 0 ≤ rho (Fintype.card S) (Fintype.card V) μ :=
  rho_nonneg r.seed r.size (zero_le_one.trans r.mean)

lemma Rates.pair_le (r : Rates S V w μ) (x y : V) :
    ∑ _ ∈ pair S x y, w ≤ rho (Fintype.card S) (Fintype.card V) μ := by
  unfold pair
  split
  next h =>
    simpa [rho,mass] using mass_many S r.nn r.seed r.size r.mean (r.point x).le
      (singleton_nonempty y) (by simpa using h)
  next => simpa using r.pos

lemma Rates.valid (r : Rates S V w μ) : Valid (bern S V w) := by
  intro e
  obtain ⟨u,v,ne⟩ := Fintype.one_lt_card_iff.mp r.seed
  have hm : e ∈ pair S (e u) (e v) := (mem_pair S).mpr
    ⟨e.injective.ne ne,(mem_labels S).mpr ⟨u,rfl⟩,(mem_labels S).mpr ⟨v,rfl⟩⟩
  exact ⟨r.nn,(single_le_sum (f:=fun _ => w) (fun _ _ => r.nn) hm).trans
    ((r.pair_le _ _).trans r.pair_cap)⟩

lemma local_fault {b : Finset (S ↪ V)} (hb : b ∈ bad S V) (hi : i ∈ b) :
    ∃ x ∈ labels S i, ∃ y ∈ labels S i,
    (∃ j ∈ (pair S x y).erase i, b = {i,j}) ∨
    (∃ z ∈ (univ : Finset V), ∃ j ∈ (pair S y z).erase i,
      ∃ k ∈ ((pair S z x).erase i).erase j, b = {i,j,k}) := by
  rcases (bad_iff S).mp hb with ⟨a,b,x,y,h,u,v,rfl⟩|⟨a,b,c,x,y,z,h,g,l,u,v,o,rfl⟩
  · simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · obtain ⟨_,hx,hy⟩ := (mem_pair S).mp u
      exact ⟨x,hx,y,hy,.inl ⟨b,mem_erase.mpr ⟨h.symm,v⟩,rfl⟩⟩
    · obtain ⟨_,hx,hy⟩ := (mem_pair S).mp v
      exact ⟨x,hx,y,hy,.inl ⟨a,mem_erase.mpr ⟨h,u⟩,Finset.pair_comm _ _⟩⟩
  · simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · obtain ⟨_,hx,hy⟩ := (mem_pair S).mp u
      exact ⟨x,hx,y,hy,.inr ⟨z,mem_univ _,b,mem_erase.mpr ⟨h.symm,v⟩,c,
        mem_erase.mpr ⟨g.symm,mem_erase.mpr ⟨l,o⟩⟩,rfl⟩⟩
    · obtain ⟨_,hy,hz⟩ := (mem_pair S).mp v
      exact ⟨y,hy,z,hz,.inr ⟨x,mem_univ _,c,mem_erase.mpr ⟨g.symm,o⟩,a,
        mem_erase.mpr ⟨l.symm,mem_erase.mpr ⟨h,u⟩⟩,by ext; simp; tauto⟩⟩
    · obtain ⟨_,hz,hx⟩ := (mem_pair S).mp o
      exact ⟨z,hz,x,hx,.inr ⟨y,mem_univ _,a,mem_erase.mpr ⟨l.symm,u⟩,b,
        mem_erase.mpr ⟨h.symm,mem_erase.mpr ⟨g,v⟩⟩,by ext; simp; tauto⟩⟩

section Charging
variable {α β : Type} {s : Finset β} {f : β → ℝ}

def bill (s : Finset β) (f : β → ℝ) (P : β → Prop) := ∑ b ∈ s with P b, f b

lemma charge {J : Finset α} {Q : α → β → Prop}
    (hf : ∀ b, 0 ≤ f b) {g : α → ℝ}
    (h : ∀ a ∈ J, bill s f (Q a) ≤ g a) :
    bill s f (fun b => ∃ a ∈ J, Q a b) ≤ ∑ a ∈ J, g a := by
  refine le_trans ?_ (sum_le_sum h)
  simp_rw [bill,sum_filter]
  rw [sum_comm (s:=J)]
  refine sum_le_sum fun b hb => ?_
  have hn : ∀ a ∈ J, 0 ≤ (if Q a b then f b else 0) :=
    fun a _ => iteInduction (fun _ => hf b) (fun _ => le_rfl)
  by_cases he : ∃ a ∈ J, Q a b
  · rw [ite_eq_left he]
    obtain ⟨a,ha,hu⟩ := he
    simpa [hu] using single_le_sum hn ha
  · simpa [he] using sum_nonneg hn

lemma charge_or {P Q : β → Prop} (hf : ∀ b, 0 ≤ f b) {g h : ℝ}
    (hp : bill s f P ≤ g) (hq : bill s f Q ≤ h) :
    bill s f (fun b => P b ∨ Q b) ≤ g + h := by
  refine le_trans ?_ (add_le_add hp hq)
  unfold bill
  rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib]
  exact sum_le_sum fun b _ => by
    by_cases p : P b <;> by_cases q : Q b <;> simp [p,q,hf b]

lemma charge_one (hf : ∀ b, 0 ≤ f b) (x : β) :
    bill s f (fun b => b = x) ≤ f x := by
  unfold bill
  rw [sum_filter]
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx,hf x]

lemma charge_full {P : β → Prop} (h : ∀ b ∈ s, P b) : ∑ b ∈ s, f b = bill s f P := by
  rw [bill,filter_true_of_mem h]

lemma sum_erase_upper [DecidableEq β] (hf : ∀ b, 0 ≤ f b) (x : β) :
    ∑ b ∈ s.erase x, f b ≤ ∑ b ∈ s, f b :=
  sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun b _ _ => hf b)

end Charging

def fee (q n : ℕ) (ρ : ℝ) : ℝ := (q:ℝ)^2 * (ρ + n*ρ^2)

set_option maxHeartbeats 500000 in
theorem Rates.budget (r : Rates S V w μ) :
    Budget (trials S V) (bern S V w) (bad S V)
      (fee (Fintype.card S) (Fintype.card V) (rho (Fintype.card S) (Fintype.card V) μ)) := by
  refine ⟨bad_nonempty S,?_⟩
  intro i
  let ρ := rho (Fintype.card S) (Fintype.card V) μ
  let f := cost (trials S V) (bern S V w)
  have hf : ∀ b, 0 ≤ f b := cost_nn r.valid _
  have hf' (b : Finset (S ↪ V)) : f b = w ^ b.card := by
    unfold f trials
    rw [cost_prod (subset_univ b)]
    simp [bern]
  let A := (bad S V).filter (fun b => i ∈ b)
  let E := labels S i
  let X := fun x y : V => fun b : Finset (S ↪ V) => ∃ j ∈ (pair S x y).erase i, b = {i,j}
  let Y := fun x y : V => fun b : Finset (S ↪ V) => ∃ z ∈ (univ : Finset V),
      ∃ j ∈ (pair S y z).erase i, ∃ k ∈ ((pair S z x).erase i).erase j, b = {i,j,k}
  have hx (x y : V) : bill A f (X x y) ≤ w * ρ := by
    have hh : ∑ _ ∈ (pair S x y).erase i, w ≤ ρ :=
      (sum_erase_upper (f:=fun _ => w) (fun _ => r.nn) i).trans (r.pair_le x y)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh r.nn)
    rw [mul_sum]
    refine charge (s:=A) (J:=(pair S x y).erase i) (Q:=fun j b => b = {i,j})
      (g:=fun _ => w*w) hf ?_
    intro j hj
    have hn := (mem_erase.mp hj).1.symm
    exact (charge_one (s:=A) hf {i,j}).trans (by rw [hf',card_pair hn,pow_two])
  have hy (x y : V) : bill A f (Y x y) ≤ Fintype.card V * (w * ρ^2) := by
    have hn : (Fintype.card V:ℝ) * (w * ρ^2) = ∑ _ : V, w * ρ^2 := by simp
    rw [hn]
    refine charge (s:=A) (J:=univ) (Q:=fun z b => ∃ j ∈ (pair S y z).erase i,
        ∃ k ∈ ((pair S z x).erase i).erase j, b = {i,j,k}) (g:=fun _ => w*ρ^2) hf ?_
    intro z hz
    have hh : ∑ _ ∈ (pair S y z).erase i, w ≤ ρ :=
      (sum_erase_upper (f:=fun _ => w) (fun _ => r.nn) i).trans (r.pair_le y z)
    rw [pow_two,←mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (mul_nonneg r.nn r.pos))
    rw [mul_sum]
    refine charge (s:=A) (J:=(pair S y z).erase i)
      (Q:=fun j b => ∃ k ∈ ((pair S z x).erase i).erase j, b = {i,j,k})
      (g:=fun _ => w*ρ*w) hf ?_
    intro j hj
    have hij := (mem_erase.mp hj).1.symm
    have hk : ∑ _ ∈ ((pair S z x).erase i).erase j, w ≤ ρ :=
      (sum_erase_upper (f:=fun _ => w) (fun _ => r.nn) j).trans
        ((sum_erase_upper (f:=fun _ => w) (fun _ => r.nn) i).trans (r.pair_le z x))
    rw [mul_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (mul_nonneg r.nn r.nn))
    rw [mul_sum]
    refine charge (s:=A) (J:=((pair S z x).erase i).erase j)
      (Q:=fun k b => b = {i,j,k}) (g:=fun _ => w*w*w) hf ?_
    intro k hl
    obtain ⟨hkj,hki⟩ := mem_erase.mp hl
    have hn : i ∉ ({j,k}:Finset (S ↪ V)) := by simp [hij,(mem_erase.mp hki).1.symm]
    exact (charge_one (s:=A) hf {i,j,k}).trans (by
      rw [hf',card_insert_of_notMem hn,card_pair hkj.symm,pow_succ,pow_two])
  have he : ∑ b ∈ A, f b = bill A f (fun b => ∃ x ∈ E, ∃ y ∈ E, X x y b ∨ Y x y b) := by
    exact charge_full fun b hb => local_fault (mem_filter.mp hb).1 (mem_filter.mp hb).2
  have hc : ∑ b ∈ A, f b ≤ ∑ _ ∈ E, ∑ _ ∈ E, (w * ρ + Fintype.card V * (w * ρ^2)) := by
    rw [he]
    refine charge (s:=A) (J:=E) (Q:=fun x b => ∃ y ∈ E, X x y b ∨ Y x y b)
      (g:=fun _ => ∑ _ ∈ E, (w * ρ + Fintype.card V * (w * ρ^2))) hf ?_
    intro x _
    refine charge (s:=A) (J:=E) (Q:=fun y b => X x y b ∨ Y x y b)
      (g:=fun _ => w * ρ + Fintype.card V * (w * ρ^2)) hf ?_
    intro y _
    exact charge_or hf (hx x y) (hy x y)
  refine hc.trans ?_
  simp only [sum_const,nsmul_eq_mul,E,labels_card,fee,bern,ρ]
  exact le_of_eq (by ring)

end
end PL567.RandomBlock
end

section
/- P. Liu, Erdős 567, Lemma 3.2. For part (2), expose the blocks at one
   endpoint first, avoiding the greedy selection of distinct witnesses. -/

namespace PL567.RandomBlock
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {S V : Type} [Fintype S] [Fintype V] {w μ : ℝ}
    {i : S ↪ V} {U W : Finset (S ↪ V)} {x y z : V}

def near (U : Finset (S ↪ V)) (x : V) : Finset V :=
  univ.filter fun y => ∃ i ∈ U, i ∈ pair S x y

lemma mem_near : y ∈ near U x ↔ ∃ i ∈ U, i ∈ pair S x y := by simp [near]

lemma near_shadow :
    y ∈ near U x ↔ (Shadow (fun i : U => i.val)).Adj x y := by
  constructor
  · intro h
    obtain ⟨i,hi,hp⟩ := mem_near.mp h
    obtain ⟨ne,hx,hy⟩ := (mem_pair S).mp hp
    obtain ⟨u,rfl⟩ := (mem_labels S).mp hx
    obtain ⟨v,rfl⟩ := (mem_labels S).mp hy
    exact ⟨⟨i,hi⟩,trivial,u,v,(show u ≠ v from fun e => ne (congrArg i e)),rfl,rfl⟩
  · rintro ⟨i,_,u,v,e,rfl,rfl⟩
    exact mem_near.mpr ⟨i.val,i.property,(mem_pair S).mpr
      ⟨i.val.injective.ne e.ne,(mem_labels S).mpr ⟨_,rfl⟩,(mem_labels S).mpr ⟨_,rfl⟩⟩⟩

lemma near_mono (h : U ⊆ W) : near U x ⊆ near W x := by
  intro z hz
  obtain ⟨i,hi,hp⟩ := mem_near.mp hz
  exact mem_near.mpr ⟨i,h hi,hp⟩

lemma near_restrict (h : contain S {x} ⊆ W) : near (U ∩ W) x = near U x := by
  refine Subset.antisymm (near_mono inter_subset_left) ?_
  intro z hz
  obtain ⟨i,hi,hp⟩ := mem_near.mp hz
  have hm := (mem_contain S).mpr (singleton_subset_iff.mpr ((mem_pair S).mp hp).2.1)
  exact mem_near.mpr ⟨i,mem_inter.mpr ⟨hi,h hm⟩,hp⟩

omit [Fintype V] in
lemma cover_card (L : Finset V) (B : Finset (S ↪ V)) (h : ∀ z ∈ L, ∃ i ∈ B, z ∈ labels S i) :
    L.card ≤ B.card * Fintype.card S := by
  have hs : L ⊆ B.biUnion (labels S) := fun z hz => mem_biUnion.mpr (h z hz)
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simp [labels_card]

lemma near_card : (near U x).card ≤ (U ∩ contain S {x}).card * Fintype.card S := by
  refine cover_card _ _ fun z hz => ?_
  obtain ⟨i,hi,hp⟩ := mem_near.mp hz
  obtain ⟨_,hx,hz⟩ := (mem_pair S).mp hp
  exact ⟨i,mem_inter.mpr ⟨hi,(mem_contain S).mpr (singleton_subset_iff.mpr hx)⟩,hz⟩

def hot (μ : ℝ) (x : V) (U : Finset (S ↪ V)) : Prop :=
  2 * μ ≤ ((U ∩ contain S {x}).card:ℝ)

lemma near_cold (hc : ¬hot μ x U) :
    ((near U x).card:ℝ) ≤ 2 * μ * Fintype.card S := by
  refine le_trans (Nat.cast_le.mpr near_card) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (not_le.mp hc).le (Nat.cast_nonneg _)

lemma Rates.hot_pr (r : Rates S V w μ) (x : V) :
    pr (trials S V) (bern S V w) (hot μ x) ≤ Real.exp (-(2*μ)/8) :=
  pr_twice r.valid (subset_univ (contain S {x})) (le_of_eq (congrArg (2 * ·) (r.point x)))

lemma Rates.hot_cond (r : Rates S V w μ) (x : V) :
    cond (trials S V) (bern S V w) (bad S V) (hot μ x) ≤ Real.exp (-(2*μ)/8) :=
  cond_twice r.valid (bad S V) (subset_univ (contain S {x})) (le_of_eq (congrArg (2 * ·) (r.point x)))

def reach (x y : V) (U : Finset (S ↪ V)) : Finset (S ↪ V) :=
  univ.filter fun i => i ∉ contain S {x} ∧ ∃ z ∈ near U x, i ∈ pair S z y

lemma mem_reach : i ∈ reach x y U ↔ i ∉ contain S {x} ∧ ∃ z ∈ near U x, i ∈ pair S z y := by
  simp [reach]

lemma reach_mono (x y : V) : Monotone (reach (S:=S) x y) := by
  intro U W h i hi
  obtain ⟨he,z,hz,hp⟩ := mem_reach.mp hi
  exact mem_reach.mpr ⟨he,z,near_mono h hz,hp⟩

lemma reach_restrict : reach x y (U ∩ contain S {x}) = reach x y U := by
  simp only [reach,near_restrict (Subset.refl (contain S {x}))]

lemma bill_mem {α : Type} [DecidableEq α] {f : α → ℝ} (hf : ∀ i, 0 ≤ f i)
    (B C : Finset α) : bill B f (fun i => i ∈ C) ≤ ∑ i ∈ C, f i := by
  unfold bill
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf i)
  intro i hi
  simp only [mem_filter] at hi
  exact hi.2

lemma Rates.reach_mass (r : Rates S V w μ) (U : Finset (S ↪ V)) (x y : V) :
    ∑ i ∈ reach x y U, bern S V w i ≤
      (near U x).card * rho (Fintype.card S) (Fintype.card V) μ := by
  let A := reach x y U
  let f := bern S V w
  have hs : ∑ i ∈ A, f i = bill A f (fun i => ∃ z ∈ near U x, i ∈ pair S z y) :=
    charge_full fun i hi => (mem_reach.mp hi).2
  refine hs.le.trans ?_
  have hsum : ∑ _ ∈ near U x, rho (Fintype.card S) (Fintype.card V) μ =
      (near U x).card * rho (Fintype.card S) (Fintype.card V) μ := by simp
  rw [←hsum]
  refine charge (s:=A) (J:=near U x) (Q:=fun z i => i ∈ pair S z y)
    (g:=fun _ => rho (Fintype.card S) (Fintype.card V) μ) (fun _ => r.nn) ?_
  intro z hz
  exact (bill_mem (f:=f) (fun _ => r.nn) A (pair S z y)).trans (r.pair_le z y)

def crowded (x y : V) (U : Finset (S ↪ V)) : Prop :=
  (Fintype.card S:ℝ) ≤ ((U ∩ reach x y U).card:ℝ)

theorem Rates.crowded_prob (r : Rates S V w μ)
    (h : 4 * (2 * μ * Fintype.card S) * rho (Fintype.card S) (Fintype.card V) μ ≤
      Fintype.card S) (x y : V) :
    cond (trials S V) (bern S V w) (bad S V) (crowded x y) ≤
      Real.exp (-(2*μ)/8) + Real.exp (-(Fintype.card S:ℝ)/2) := by
  have ha := cond_adaptive r.valid (trials S V) (contain S {x}) (bad S V) (reach_mono x y)
    (hot μ x) (y:=Fintype.card S)
    (fun _ _ => disjoint_left.mpr fun _ he hi => (mem_reach.mp hi).1 he)
    (fun _ _ => subset_univ _) (by
      intro U hc
      rw [reach_restrict]
      rw [mul_assoc] at h
      refine le_trans ?_ h
      exact mul_le_mul_of_nonneg_left ((r.reach_mass U x y).trans
        (mul_le_mul_of_nonneg_right (near_cold hc) r.pos)) (by norm_num))
  simp only [reach_restrict] at ha
  exact ha.trans (add_le_add (r.hot_pr x) (le_refl _))

lemma mem_star : i ∈ contain S {x} ↔ x ∈ labels S i := by simp [mem_contain]

lemma near_swap : y ∈ near U x ↔ x ∈ near U y := by
  rw [near_shadow,near_shadow]
  exact ⟨Adj.symm,Adj.symm⟩

lemma common_card (hc : Clean (fun i : U => i.val)) (hxy : x ≠ y) (hcrowd : ¬ crowded x y U) :
    (near U x ∩ near U y).card ≤ (Fintype.card S)^2 := by
  by_cases e : y ∈ near U x
  · obtain ⟨i,hi,hp⟩ := mem_near.mp e
    obtain ⟨_,hx,hy⟩ := (mem_pair S).mp hp
    have hs : near U x ∩ near U y ⊆ labels S i := by
      intro z hz
      let j : U := ⟨i,hi⟩
      have hix : Inside (fun k : U => k.val) j x := (mem_labels S).mp hx
      have hiy : Inside (fun k : U => k.val) j y := (mem_labels S).mp hy
      have hz' := hc.join hxy hix hiy (near_shadow.mp (mem_inter.mp hz).1) (near_shadow.mp (mem_inter.mp hz).2)
      exact (mem_labels S).mpr hz'
    exact (card_le_card hs).trans ((labels_card S i).le.trans (Nat.le_self_pow (by decide) _))
  · have hlt : (U ∩ reach x y U).card < Fintype.card S := by
      exact_mod_cast (not_le.mp hcrowd)
    rw [pow_two]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hlt.le)
    refine cover_card _ _ fun z hz => ?_
    obtain ⟨hzx,hzy⟩ := mem_inter.mp hz
    obtain ⟨i,hi,hp⟩ := mem_near.mp (near_swap.mp hzy)
    obtain ⟨_,hz',hy⟩ := (mem_pair S).mp hp
    have hn : i ∉ contain S {x} := fun h => e (mem_near.mpr
      ⟨i,hi,(mem_pair S).mpr ⟨hxy,mem_star.mp h,hy⟩⟩)
    exact ⟨i,mem_inter.mpr ⟨hi,mem_reach.mpr ⟨hn,z,hzx,hp⟩⟩,hz'⟩

def stars (S : Type) [Fintype S] (x y : V) := contain S {x} ∪ contain S {y}

def bridge (x y : V) (U : Finset (S ↪ V)) : Finset (S ↪ V) :=
  univ.filter fun i => i ∉ stars S x y ∧
    ∃ z ∈ near U x, ∃ t ∈ near U y, i ∈ pair S z t

lemma mem_bridge : i ∈ bridge x y U ↔ i ∉ stars S x y ∧
    ∃ z ∈ near U x, ∃ t ∈ near U y, i ∈ pair S z t := by simp [bridge]

lemma bridge_mono (x y : V) : Monotone (bridge (S:=S) x y) := by
  intro U W h i hi
  obtain ⟨he,z,hz,t,ht,hp⟩ := mem_bridge.mp hi
  exact mem_bridge.mpr ⟨he,z,near_mono h hz,t,near_mono h ht,hp⟩

lemma bridge_restrict : bridge x y (U ∩ stars S x y) = bridge x y U := by
  ext i
  simp only [mem_bridge,stars,near_restrict (subset_union_left (s₁:=contain S {x}) (s₂:=contain S {y})),
    near_restrict (subset_union_right (s₁:=contain S {x}) (s₂:=contain S {y}))]

lemma Rates.bridge_mass (r : Rates S V w μ) (U : Finset (S ↪ V)) (x y : V) :
    ∑ i ∈ bridge x y U, bern S V w i ≤
      (near U x).card * ((near U y).card * rho (Fintype.card S) (Fintype.card V) μ) := by
  let A := bridge x y U
  let f := bern S V w
  let ρ := rho (Fintype.card S) (Fintype.card V) μ
  have hs : ∑ i ∈ A, f i = bill A f
      (fun i => ∃ z ∈ near U x, ∃ t ∈ near U y, i ∈ pair S z t) :=
    charge_full fun i hi => (mem_bridge.mp hi).2
  refine hs.le.trans ?_
  have hsum : ∑ _ ∈ near U x, ∑ _ ∈ near U y, ρ =
      (near U x).card * ((near U y).card * rho (Fintype.card S) (Fintype.card V) μ) := by simp [ρ]
  rw [←hsum]
  refine charge (s:=A) (J:=near U x) (Q:=fun z i => ∃ t ∈ near U y, i ∈ pair S z t)
    (g:=fun _ => ∑ _ ∈ near U y, ρ) (fun _ => r.nn) ?_
  intro z _
  refine charge (s:=A) (J:=near U y) (Q:=fun t i => i ∈ pair S z t)
    (g:=fun _ => ρ) (fun _ => r.nn) ?_
  intro t _
  exact (bill_mem (f:=f) (fun _ => r.nn) A (pair S z t)).trans (r.pair_le z t)

def heavy (B : ℝ) (x y : V) (U : Finset (S ↪ V)) : Prop :=
  B ≤ ((U ∩ bridge x y U).card:ℝ)

theorem Rates.heavy_prob (r : Rates S V w μ) {B : ℝ}
    (h : 4 * ((2 * μ * Fintype.card S)^2 * rho (Fintype.card S) (Fintype.card V) μ) ≤ B)
    (x y : V) :
    cond (trials S V) (bern S V w) (bad S V) (heavy B x y) ≤
      (Real.exp (-(2*μ)/8) + Real.exp (-(2*μ)/8)) + Real.exp (-B/2) := by
  have ha := cond_adaptive r.valid (trials S V) (stars S x y) (bad S V) (bridge_mono x y)
    (fun U => hot μ x U ∨ hot μ y U) (y:=B)
    (fun _ _ => disjoint_left.mpr fun _ he hi => (mem_bridge.mp hi).1 he)
    (fun _ _ => subset_univ _) (by
      intro U hc
      have hx := near_cold (not_or.mp hc).1
      have hy := near_cold (not_or.mp hc).2
      rw [bridge_restrict]
      rw [pow_two,mul_assoc (2*μ*Fintype.card S)] at h
      refine le_trans ?_ h
      refine mul_le_mul_of_nonneg_left ((r.bridge_mass U x y).trans ?_) (by norm_num)
      exact mul_le_mul hx (mul_le_mul_of_nonneg_right hy r.pos)
        (mul_nonneg (Nat.cast_nonneg _) r.pos) ((Nat.cast_nonneg _).trans hx))
  simp only [bridge_restrict] at ha
  exact ha.trans (add_le_add ((pr_or r.valid (trials S V) (hot μ x) (hot μ y)).trans
    (add_le_add (r.hot_pr x) (r.hot_pr y))) (le_refl _))

def crossing (U : Finset (S ↪ V)) (x y : V) : Finset V :=
  (near U x).filter fun z => ∃ a ∈ near U y, a ∈ near U z

lemma pair_unique (hc : Clean (fun i : U => i.val)) (x y : V) :
    (U ∩ pair S x y).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hp⟩ := mem_inter.mp hi
  obtain ⟨hj,hq⟩ := mem_inter.mp hj
  obtain ⟨ne,hix,hiy⟩ := (mem_pair S).mp hp
  obtain ⟨_,hjx,hjy⟩ := (mem_pair S).mp hq
  have u : Inside (fun k : U => k.val) ⟨i,hi⟩ x := (mem_labels S).mp hix
  have v : Inside (fun k : U => k.val) ⟨j,hj⟩ x := (mem_labels S).mp hjx
  exact congrArg Subtype.val (hc.single ne u ((mem_labels S).mp hiy) v ((mem_labels S).mp hjy))

lemma crossing_card (hc : Clean (fun i : U => i.val)) (hxy : x ≠ y)
    (hne : y ∉ near U x) (hco : ¬ crowded x y U) :
    (crossing U x y).card ≤ ((U ∩ bridge x y U).card + (Fintype.card S)^2) *
      Fintype.card S + (Fintype.card S)^2 := by
  let C := near U x ∩ near U y
  let B := C.biUnion fun a => U ∩ pair S x a
  let E := (U ∩ bridge x y U) ∪ B
  have hc' : C.card ≤ (Fintype.card S)^2 := common_card hc hxy hco
  have hb : B.card ≤ (Fintype.card S)^2 := by
    refine (card_biUnion_le).trans ?_
    exact (sum_le_sum (s:=C) (fun a _ => pair_unique hc x a)).trans (by simpa using hc')
  have he : E.card ≤ (U ∩ bridge x y U).card + (Fintype.card S)^2 :=
    (card_union_le _ _).trans (Nat.add_le_add_left hb _)
  have hl : crossing U x y ⊆ E.biUnion (labels S) ∪ C := by
    intro z hz
    obtain ⟨hzx,a,hay,haz⟩ := mem_filter.mp hz
    obtain ⟨i,hi,hp⟩ := mem_near.mp haz
    obtain ⟨_,hiz,hia⟩ := (mem_pair S).mp hp
    by_cases hx : x ∈ labels S i
    · have ne : x ≠ a := fun e => hne (near_swap.mpr (e.symm ▸ hay))
      have hpa := (mem_pair S).mpr ⟨ne,hx,hia⟩
      have hax := mem_near.mpr ⟨i,hi,hpa⟩
      have hiB : i ∈ B := mem_biUnion.mpr ⟨a,mem_inter.mpr ⟨hax,hay⟩,mem_inter.mpr ⟨hi,hpa⟩⟩
      exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨i,mem_union.mpr (.inr hiB),hiz⟩))
    by_cases hy : y ∈ labels S i
    · have ne : y ≠ z := fun e => hne (e.symm ▸ hzx)
      have hzy := mem_near.mpr ⟨i,hi,(mem_pair S).mpr ⟨ne,hy,hiz⟩⟩
      exact mem_union.mpr (.inr (mem_inter.mpr ⟨hzx,hzy⟩))
    have hn : i ∉ stars S x y := by simp [stars,mem_star,hx,hy]
    have hi' : i ∈ bridge x y U := mem_bridge.mpr ⟨hn,z,hzx,a,hay,hp⟩
    exact mem_union.mpr (.inl (mem_biUnion.mpr
      ⟨i,mem_union.mpr (.inl (mem_inter.mpr ⟨hi,hi'⟩)),hiz⟩))
  refine (card_le_card hl).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ hc'))
  refine card_biUnion_le.trans ?_
  simpa [labels_card] using Nat.mul_le_mul_right (Fintype.card S) he

structure Sound (U : Finset (S ↪ V)) (μ B : ℝ) : Prop where
  block : Clean (fun i : U => i.val)
  occurrences : ∀ x : V, ((U ∩ contain S {x}).card:ℝ) ≤ 2 * μ
  degree : ∀ x : V, ((near U x).card:ℝ) ≤ 2 * μ * Fintype.card S
  common : ∀ x y : V, x ≠ y → (near U x ∩ near U y).card ≤ (Fintype.card S)^2
  boundary : ∀ x y : V, x ≠ y → y ∉ near U x →
    ((crossing U x y).card : ℝ) ≤
      (B + (Fintype.card S:ℝ)^2) * Fintype.card S + (Fintype.card S:ℝ)^2

def fails (μ B : ℝ) (xy : V × V) (U : Finset (S ↪ V)) : Prop :=
  hot μ xy.1 U ∨ crowded xy.1 xy.2 U ∨ heavy B xy.1 xy.2 U

theorem sound_of_no_failure {B : ℝ} (hu : avoid (bad S V) U)
    (h : ∀ xy : V × V, ¬ fails μ B xy U) : Sound U μ B := by
  have hc := clean S U hu
  have cold (x : V) : ¬ hot μ x U := fun hx => h (x,x) (.inl hx)
  have co (x y : V) : ¬ crowded x y U := fun hx => h (x,y) (.inr (.inl hx))
  have lt (x y : V) : ¬ heavy B x y U := fun hx => h (x,y) (.inr (.inr hx))
  refine ⟨hc,fun x => (not_le.mp (cold x)).le,fun x => near_cold (cold x),
    fun x y hxy => common_card hc hxy (co x y),?_⟩
  intro x y hxy hne
  have he := Nat.cast_le (α:=ℝ) |>.mpr (crossing_card hc hxy hne (co x y))
  push_cast at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add ((not_le.mp (lt x y)).le) (le_refl _)) (Nat.cast_nonneg _)) (le_refl _))

lemma cond_or (hp : Valid (bern S V w)) (A B : Finset (S ↪ V) → Prop) :
    cond (trials S V) (bern S V w) (bad S V) (fun t => A t ∨ B t) ≤
      cond (trials S V) (bern S V w) (bad S V) A + cond (trials S V) (bern S V w) (bad S V) B := by
  unfold cond
  rw [←add_div]
  refine div_le_div_of_nonneg_right ?_ (pr_nn hp _ _)
  exact (pr_mono hp (fun t _ => (or_and_right).mp)).trans (pr_or hp _ _ _)

def risk (q : ℕ) (μ B : ℝ) :=
  Real.exp (-(2*μ)/8) + ((Real.exp (-(2*μ)/8) + Real.exp (-(q:ℝ)/2)) +
    ((Real.exp (-(2*μ)/8) + Real.exp (-(2*μ)/8)) + Real.exp (-B/2)))

theorem Rates.failure_one (r : Rates S V w μ) {B : ℝ}
    (h₂ : 4 * (2 * μ * Fintype.card S) * rho (Fintype.card S) (Fintype.card V) μ ≤
      Fintype.card S)
    (h₃ : 4 * ((2 * μ * Fintype.card S)^2 * rho (Fintype.card S) (Fintype.card V) μ) ≤ B)
    (xy : V × V) :
    cond (trials S V) (bern S V w) (bad S V) (fails μ B xy) ≤ risk (Fintype.card S) μ B :=
  (cond_or r.valid (hot μ xy.1) (fun U => crowded xy.1 xy.2 U ∨ heavy B xy.1 xy.2 U)).trans
    (add_le_add (r.hot_cond xy.1) ((cond_or r.valid _ _).trans
      (add_le_add (r.crowded_prob h₂ xy.1 xy.2) (r.heavy_prob h₃ xy.1 xy.2))))

theorem Rates.failure (r : Rates S V w μ) {B : ℝ}
    (h₂ : 4 * (2 * μ * Fintype.card S) * rho (Fintype.card S) (Fintype.card V) μ ≤
      Fintype.card S)
    (h₃ : 4 * ((2 * μ * Fintype.card S)^2 * rho (Fintype.card S) (Fintype.card V) μ) ≤ B) :
    cond (trials S V) (bern S V w) (bad S V) (fun U => ¬ Sound U μ B) ≤
      (Fintype.card V:ℝ)^2 * risk (Fintype.card S) μ B := by
  refine le_trans ?_ ((cond_union r.valid (trials S V) (bad S V) univ (fails μ B)).trans ?_)
  · unfold cond
    refine div_le_div_of_nonneg_right (pr_mono r.valid ?_) (pr_nn r.valid _ _)
    intro U _ hU
    refine ⟨?_,hU.2⟩
    by_contra hn
    exact hU.1 (sound_of_no_failure hU.2 (fun xy hu => hn ⟨xy,mem_univ _,hu⟩))
  · refine (sum_le_sum (fun xy _ => r.failure_one h₂ h₃ xy)).trans ?_
    simp [Fintype.card_prod,pow_two]

end
end PL567.RandomBlock
end

section
/- P. Liu, Erdős 567, §§3.1–3.3. Numerical hypotheses for the block
   estimates. We take q ≥ 4 and 2 ≤ D ≤ q, where D is the minimum seed degree. -/

namespace PL567.RandomBlock
open Finset SimpleGraph Filter
open scoped Classical Topology
noncomputable section
open Scale

def mu (q D : ℕ) := d q / D
def cut (q : ℕ) := d q / (q:ℝ)^19
def eps (q : ℕ) := 6 * ((q:ℝ)^1200 * Real.exp (-(1/4) * q))

lemma eps_zero : Tendsto eps atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1200:ℝ) (1/4) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have g := h.const_mul (6:ℝ)
  rw [mul_zero] at g
  refine g.congr' ?_
  filter_upwards with q
  change 6 * ((q:ℝ)^(1200:ℝ) * Real.exp (-(1/4) * q)) = eps q
  rw [eps,Real.rpow_ofNat]

structure Size (q D : ℕ) : Prop where
  seed : 4 ≤ q
  degree : 2 ≤ D
  max : D ≤ q

namespace Size
variable {q D : ℕ} (h : Size q D)
include h

lemma q4 : (4:ℝ) ≤ q := by exact_mod_cast h.seed
lemma pos : (0:ℝ) < q := by linarith only [h.q4]
lemma q1 : (1:ℝ) ≤ q := by linarith only [h.q4]
lemma qn : q ≤ n q := by
  have hp : 0 < q := by have := h.seed; omega
  exact Nat.le_self_pow (by decide : 600 ≠ 0) _
lemma np : (0:ℝ) < n q := by
  exact h.pos.trans_le (Nat.cast_le.mpr h.qn)
lemma dlarge : (q:ℝ)^21 ≤ d q := by
  unfold d
  rw [←Real.rpow_natCast _ 21]
  apply Real.rpow_le_rpow_of_exponent_le h.q1
  norm_num
lemma cutlarge : (q:ℝ)^2 ≤ cut q := by
  unfold cut
  rw [le_div_iff₀ (pow_pos h.pos _),←pow_add]
  exact h.dlarge
lemma qcut : (q:ℝ) ≤ cut q :=
  (le_self_pow₀ h.q1 (by decide : (2:ℕ) ≠ 0)).trans h.cutlarge
lemma qmu : (q:ℝ) ≤ mu q D := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast h.degree
  rw [mu,le_div_iff₀ (by linarith)]
  calc
    _ ≤ (q:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.max) h.pos.le
    _ ≤ _ := (pow_le_pow_right₀ h.q1 (by decide : 2 ≤ 21)).trans h.dlarge
lemma mean : 1 ≤ mu q D := h.q1.trans h.qmu
lemma deg : 2 * mu q D * q ≤ D0 q := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast h.degree
  have hd' : 0 ≤ d q := (pow_pos h.pos _).le.trans h.dlarge
  rw [D0,mul_comm (q:ℝ),mu,←mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd hd')) h.pos.le
lemma oneD : 1 ≤ D0 q := by
  have h' := mul_le_mul (show (1:ℝ) ≤ 2 * mu q D by linarith only [h.mean]) h.q1
    zero_le_one (by linarith only [h.mean])
  simpa using h'.trans h.deg
lemma rho_cap : rho q (n q) (mu q D) ≤ D0 q / n q := by
  have hm := zero_le_one.trans h.mean
  refine (rho_le (by have := h.seed; omega) h.qn hm).trans ?_
  exact div_le_div_of_nonneg_right (le_trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) h.pos.le) h.deg) h.np.le
lemma rpos : 0 ≤ rho q (n q) (mu q D) :=
  rho_nonneg (by have := h.seed; omega) h.qn (zero_le_one.trans h.mean)
lemma collision21 : D0 q * rho q (n q) (mu q D) ≤ 1 / (q:ℝ)^21 := by
  refine (mul_le_mul_of_nonneg_left h.rho_cap (zero_le_one.trans h.oneD)).trans ?_
  rw [←mul_div_assoc,←pow_two,collision (by have := h.seed; omega),one_div,
      ←Real.rpow_natCast _ 21,←Real.rpow_neg h.pos.le]
  exact Real.rpow_le_rpow_of_exponent_le h.q1 (by norm_num)
lemma rho21 : rho q (n q) (mu q D) ≤ 1 / (q:ℝ)^21 :=
  (le_mul_of_one_le_left h.rpos h.oneD).trans h.collision21
lemma fee32 : fee q (n q) (rho q (n q) (mu q D)) ≤ 1/32 := by
  have hnr : n q * rho q (n q) (mu q D) ≤ D0 q := by
    rw [mul_comm]; exact (le_div_iff₀ h.np).mp h.rho_cap
  have hs : (n q:ℝ)*rho q (n q) (mu q D)^2 ≤ 1 / (q:ℝ)^21 := by
    rw [pow_two,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hnr h.rpos).trans h.collision21
  unfold fee
  refine (mul_le_mul_of_nonneg_left (add_le_add h.rho21 hs) (sq_nonneg _)).trans ?_
  rw [←add_div,←mul_div_assoc,div_le_div_iff₀ (pow_pos h.pos _) (by norm_num)]
  have h3 : (64:ℝ) ≤ (q:ℝ)^19 := by
    have h4 := h.q4
    exact le_trans (by norm_num : (64:ℝ) ≤ 4^3)
      ((pow_le_pow_left₀ (by norm_num) h4 3).trans (pow_le_pow_right₀ h.q1 (by decide : 3 ≤ 19)))
  rw [show 21 = 2+19 by decide,pow_add]
  linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg (q:ℝ))]

lemma crowd : 4 * (2 * mu q D * q) * rho q (n q) (mu q D) ≤ q := by
  have hd : 1 / (q:ℝ)^21 ≤ 1 := one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ h.q1) |>.trans (by norm_num)
  rw [mul_assoc]
  have h' := (mul_le_mul_of_nonneg_right h.deg h.rpos).trans (h.collision21.trans hd)
  linarith only [h.q4,h']

lemma heavy : 4 * ((2 * mu q D * q)^2 * rho q (n q) (mu q D)) ≤ cut q := by
  have hd : 0 ≤ d q := (pow_pos h.pos _).le.trans h.dlarge
  have hu : 0 ≤ 2 * mu q D * q :=
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans h.mean)) h.pos.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hu h.deg 2) h.rpos) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [pow_two,mul_assoc (D0 q)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.collision21
    (zero_le_one.trans h.oneD)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [D0,cut,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (pow_pos h.pos _) (pow_pos h.pos _)]
  rw [show 21 = 19+2 by decide,pow_add,pow_two]
  linarith only [mul_le_mul_of_nonneg_right h.q4
    (mul_nonneg (mul_nonneg hd h.pos.le) (pow_pos h.pos 19).le)]

lemma transfer :
    (cut q + (q:ℝ)^2) * q + (q:ℝ)^2 ≤ d q / (q:ℝ)^17 := by
  have he : d q / (q:ℝ)^17 = cut q * (q:ℝ)^2 := by
    rw [cut,show 19 = 17+2 by decide,pow_add]
    field_simp [h.pos.ne']
  rw [he,pow_two]
  have hz : 0 ≤ cut q := h.pos.le.trans h.qcut
  linarith only [h.cutlarge,mul_le_mul_of_nonneg_right h.cutlarge h.pos.le,
    mul_le_mul_of_nonneg_left h.q4 (mul_nonneg hz h.pos.le),
    mul_le_mul_of_nonneg_left h.q1 hz,mul_nonneg hz h.pos.le]

lemma errors : (n q:ℝ)^2 * risk q (mu q D) (cut q) ≤ eps q := by
  have hx : Real.exp (-(2*mu q D)/8) ≤ Real.exp (-(1/4)*(q:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [h.qmu])
  have hy : Real.exp (-(q:ℝ)/2) ≤ Real.exp (-(1/4)*(q:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [h.pos])
  have hz : Real.exp (-cut q/2) ≤ Real.exp (-(1/4)*(q:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [h.qcut,h.pos])
  unfold n eps risk
  rw [Nat.cast_pow,←pow_mul,mul_left_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hx,hy,hz]) (by positivity)
end Size

variable {S V : Type} [Fintype S] [Fintype V] {q D : ℕ}

theorem Size.rates (h : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q) :
    Rates S V (intensity S V (mu q D)) (mu q D) := by
  have hq : 2 ≤ Fintype.card S := hS.symm ▸ (show 2 ≤ q by have := h.seed; omega)
  have hn : Fintype.card S ≤ Fintype.card V := by rw [hS,hV]; exact h.qn
  have hm := zero_le_one.trans h.mean
  refine ⟨hq,hn,?_,h.mean,calibrated S hq hn _,?_⟩
  · unfold intensity
    positivity
  · rw [hS,hV]
    exact h.rho21.trans ((div_le_iff₀ (pow_pos h.pos _)).mpr
      (by rw [one_mul]; exact one_le_pow₀ h.q1))

def prob (S V : Type) [Fintype S] [Fintype V] (q D : ℕ) :=
  bern S V (intensity S V (mu q D))

theorem Size.budget (h : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q) :
    Budget (trials S V) (prob S V q D) (bad S V)
      (fee q (n q) (rho q (n q) (mu q D))) := by
  have hh := (h.rates hS hV).budget
  rw [hS,hV] at hh
  exact hh

def Good (q D : ℕ) (U : Finset (S ↪ V)) : Prop :=
  Sound U (mu q D) (cut q)

theorem Size.fail (h : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q) :
    cond (trials S V) (prob S V q D) (bad S V) (fun U => ¬ Good q D U) ≤ eps q := by
  have hh := (h.rates hS hV).failure (B:=cut q)
    (by rw [hS,hV]; exact h.crowd) (by rw [hS,hV]; exact h.heavy)
  rw [hS,hV] at hh
  exact hh.trans h.errors

variable {U : Finset (S ↪ V)}

abbrev shadowOf (U : Finset (S ↪ V)) := Shadow (fun i : U => i.val)

theorem Good.degree_bound (g : Good q D U) (h : Size q D) (hS : Fintype.card S = q) (z : V) :
    ((univ.filter ((shadowOf U).Adj z)).card:ℝ) ≤ D0 q := by
  have he : univ.filter ((shadowOf U).Adj z) = near U z := by ext; simp [near_shadow,shadowOf]
  rw [he]
  exact (Sound.degree g z).trans (by rw [hS];exact h.deg)

theorem Good.common_bound (g : Good q D U) (hS : Fintype.card S = q) {x y : V} (hne : x ≠ y) :
    (univ.filter fun z => (shadowOf U).Adj x z ∧ (shadowOf U).Adj y z).card ≤ q^2 := by
  have he : (univ.filter fun z => (shadowOf U).Adj x z ∧ (shadowOf U).Adj y z) =
      near U x ∩ near U y := by ext; simp [near_shadow,shadowOf]
  rw [he]
  exact (Sound.common g x y hne).trans (by rw [hS])

theorem Good.transfer (g : Good q D U) (h : Size q D) (hS : Fintype.card S = q) {x y : V}
    (hne : x ≠ y) (ha : ¬ (shadowOf U).Adj x y) :
    ((univ.filter fun z => (shadowOf U).Adj x z ∧ EE (shadowOf U) z y).card:ℝ) ≤
      d q / (q:ℝ)^17 := by
  have he : (univ.filter fun z => (shadowOf U).Adj x z ∧ EE (shadowOf U) z y) =
      crossing U x y := by ext; simp [crossing,near_shadow,shadowOf,EE,and_comm]
  rw [he]
  exact (Sound.boundary g x y hne (mt near_shadow.mp ha)).trans (by rw [hS];exact h.transfer)

end
end PL567.RandomBlock
end
