import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Conjectures.Erdos.P805.Threshold

-- Improved bounds for locally Ramsey graphs. Apache License 2.0, see LICENSE.
-- Formalization by Abhishek Methuku. Modified and regrouped for 4.36.0.
-- https://github.com/methuku-git-hub/locally-ramsey-lean/tree/c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9

-- LocallyRamsey.IndependentBlocks
noncomputable section
namespace LocallyRamsey.FiniteLaw
open scoped BigOperators
def bernoulli (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : FiniteLaw Bool where
  prob b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [hp, sub_nonneg.mpr hp']
  total := by rw [Fintype.sum_bool]; simp
@[simp]
theorem bernoulli_prob_true {p : ℝ} {hp hp'} : (bernoulli p hp hp').prob true = p := rfl
@[simp]
theorem bernoulli_prob_false {p : ℝ} {hp hp'} : (bernoulli p hp hp').prob false = 1 - p := rfl
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {S : I → Type*} [∀ i, Fintype (S i)]
abbrev Block (label : I → J) (j : J) (S : I → Type*) :=
  (i : {i // label i = j}) → S i.val
theorem mean_on_blocks (μ : ∀ i, FiniteLaw (S i)) (label : I → J)
    (X : ((j : J) → Block label j S) → ℝ) :
    (product μ).mean (fun ω => X (fun _ i => ω i.val)) =
      (product fun j => product (fun i : {i // label i = j} => μ i.val)).mean X := by
  classical
  let e : ((i : I) → S i) ≃ ((j : J) → Block label j S) :=
    Equiv.piCongrFiberwise (f := label) fun _ => Equiv.refl _
  simp only [mean]
  apply Fintype.sum_equiv e
  intro ω
  have hprod :
      (product μ).prob ω =
        (product fun j => product (fun i : {i // label i = j} => μ i.val)).prob (e ω) := by
    change (∏ i, (μ i).prob (ω i)) = ∏ j, ∏ i : {i // label i = j}, (μ i.val).prob (e ω j i)
    exact (Fintype.prod_fiberwise label (fun i => (μ i).prob (ω i))).symm
  rw [hprod]
  rfl
theorem event_all (μ : ∀ i, FiniteLaw (S i)) (P : ∀ i, S i → Prop) :
    (product μ).event (fun ω => ∀ i, P i (ω i)) = ∏ i, (μ i).event (P i) := by
  classical
  rw [← mean_indicator]
  have h (ω : (i : I) → S i) : (if ∀ i, P i (ω i) then (1 : ℝ) else 0) =
      ∏ i, if P i (ω i) then 1 else 0 := by
    by_cases h : ∀ i, P i (ω i)
    · simp [h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [ite_eq_right h]
      symm
      apply Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
      simp [hi]
  simp_rw [h]
  rw [mean_product μ (fun i s => if P i s then 1 else 0)]
  simp_rw [mean_indicator]
theorem event_all_blocks (μ : ∀ i, FiniteLaw (S i)) (label : I → J)
    (P : ∀ j, Block label j S → Prop) :
    (product μ).event (fun ω => ∀ j, P j (fun i => ω i.val)) =
      ∏ j, (product (fun i : {i // label i = j} => μ i.val)).event (P j) := by
  classical
  rw [← mean_indicator, mean_on_blocks μ label
    (fun ω => if ∀ j, P j (ω j) then 1 else 0), mean_indicator]
  exact event_all _ P
theorem event_no_success_in_coordinates_le (μ : ∀ i, FiniteLaw (S i))
    (active : Finset I) (good : ∀ i, S i → Prop)
    {p : ℝ} (h : ∀ i ∈ active, p ≤ (μ i).event (good i)) :
    (product μ).event (fun ω => ∀ i ∈ active, ¬ good i (ω i)) ≤
      (1 - p) ^ active.card := by
  classical
  rw [event_all μ (fun i w => i ∈ active → ¬ good i w)]
  have hterm (i : I) :
      (μ i).event (fun w => i ∈ active → ¬ good i w) ≤
        if i ∈ active then 1 - p else 1 := by
    by_cases hi : i ∈ active
    · simpa [hi, event_not] using sub_le_sub_left (h i hi) (1 : ℝ)
    · simp only [hi, ite_false]
      rw [← mean_indicator]
      simp [mean_const]
  refine (Finset.prod_le_prod₀
    (fun i _ => (μ i).event_nonneg _) (fun i _ => hterm i)).trans_eq ?_
  simp
theorem event_no_success_in_blocks_le (μ : ∀ i, FiniteLaw (S i)) (label : I → J)
    (active : Finset J) (good : ∀ j, Block label j S → Prop)
    {p : ℝ}
    (h : ∀ j ∈ active, p ≤ (product (fun i : {i // label i = j} => μ i.val)).event (good j)) :
    (product μ).event (fun ω => ∀ j ∈ active, ¬ good j (fun i => ω i.val)) ≤
      (1 - p) ^ active.card := by
  classical
  rw [event_all_blocks μ label (fun j ω => j ∈ active → ¬ good j ω)]
  have hterm (j : J) : (product (fun i : {i // label i = j} => μ i.val)).event
      (fun ω => j ∈ active → ¬ good j ω) ≤ if j ∈ active then 1 - p else 1 := by
    by_cases hj : j ∈ active
    · simpa [hj, event_not] using sub_le_sub_left (h j hj) (1 : ℝ)
    · simp only [hj, ite_false]
      rw [← mean_indicator]
      simp [mean_const]
  have hproduct := Finset.prod_le_prod₀ (s := (Finset.univ : Finset J))
    (fun j _ => event_nonneg _ (fun ω => j ∈ active → ¬ good j ω)) (fun j _ => hterm j)
  refine hproduct.trans_eq ?_
  simp
theorem mean_split_at (μ : ∀ i, FiniteLaw (S i)) (k : I)
    (X : S k × ((i : {i // i ≠ k}) → S i.val) → ℝ) :
    (product μ).mean (fun ω => X (ω k, fun i => ω i.val)) =
      ((μ k).staged (fun _ => product (fun i : {i // i ≠ k} => μ i.val))).mean X := by
  classical
  let e := Equiv.piSplitAt k S
  simp only [mean]
  apply Fintype.sum_equiv e
  intro ω
  congr 1
  change (∏ i, (μ i).prob (ω i)) = (μ k).prob (ω k) *
    ∏ i : {i // i ≠ k}, (μ i.val).prob (ω i.val)
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (μ i).prob (ω i)) (Finset.mem_univ k)]
  congr 1
  exact Finset.prod_subtype _ (by simp) _
theorem mean_coordinate (μ : ∀ i, FiniteLaw (S i)) (k : I) (f : S k → ℝ) :
    (product μ).mean (fun ω => f (ω k)) = (μ k).mean f := by
  rw [mean_split_at μ k (fun pair => f pair.1), staged_mean]
  simp only [mean_const]
theorem event_coordinate (μ : ∀ i, FiniteLaw (S i)) (k : I) (P : S k → Prop) :
    (product μ).event (fun ω => P (ω k)) = (μ k).event P := by
  classical
  rw [← mean_indicator, ← mean_indicator, mean_coordinate μ k (fun x => if P x then 1 else 0)]
theorem event_no_success_after_exposure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ι → Type*} [∀ i, Fintype (F i)]
    (μ : ∀ i, FiniteLaw (F i)) (k : ι) (active : Finset {i : ι // i ≠ k})
    (enabled : F k → Prop) (good : F k → (i : {i : ι // i ≠ k}) → F i.val → Prop)
    {p : ℝ} (hp : p ≤ 1)
    (h : ∀ x, enabled x → ∀ i ∈ active, p ≤ (μ i.val).event (good x i)) :
    (product μ).event (fun ω =>
      enabled (ω k) ∧ ∀ i ∈ active, ¬ good (ω k) i (ω i.val)) ≤ (1 - p) ^ active.card := by
  classical
  let P : F k × ((i : {i : ι // i ≠ k}) → F i.val) → Prop := fun pair =>
    enabled pair.1 ∧ ∀ i ∈ active, ¬ good pair.1 i (pair.2 i)
  rw [← mean_indicator,
    mean_split_at μ k (fun pair => if P pair then 1 else 0), staged_mean]
  let ν := product (fun i : {i : ι // i ≠ k} => μ i.val)
  have hstate (x : F k) : ν.mean (fun w => if P (x, w) then 1 else 0) =
      ν.event (fun w => P (x, w)) := mean_indicator _ _
  rw [← (μ k).mean_const ((1 - p) ^ active.card)]
  apply (μ k).mean_mono
  intro x
  rw [hstate x]
  by_cases hx : enabled x
  · have hP : (fun w => P (x, w)) = fun w => ∀ i, i ∈ active → ¬ good x i (w i) := by
      funext w
      simp [P, hx]
    rw [hP]
    exact event_no_success_in_coordinates_le (fun i => μ i.val) active (good x) (h x hx)
  · have hP : (fun w => P (x, w)) = fun _ => False := by funext w; simp [P, hx]
    rw [hP, ← mean_indicator]
    simpa only [ite_false, mean_const] using (pow_nonneg (sub_nonneg.mpr hp) active.card)
theorem event_split_at (μ : I → FiniteLaw Bool) (k : I) (P : (I → Bool) → Prop) :
    (product μ).event P = (μ k).mean (fun b =>
      (product (fun i : {i // i ≠ k} => μ i.val)).event
        (fun w => P ((Equiv.funSplitAt k Bool).symm (b, w)))) := by
  classical
  let e := Equiv.funSplitAt k Bool
  let X : Bool × ({i // i ≠ k} → Bool) → ℝ := fun pair => if P (e.symm pair) then 1 else 0
  have heq : (fun ω => if P ω then (1 : ℝ) else 0) = fun ω => X (ω k, fun i => ω i.val) := by
    funext ω
    change (if P ω then (1 : ℝ) else 0) = if P (e.symm (e ω)) then 1 else 0
    rw [e.symm_apply_apply]
  rw [← mean_indicator, heq, mean_split_at μ k X, staged_mean]
  simp_rw [X, mean_indicator]
  rfl
theorem event_ge_of_gate (μ : I → FiniteLaw Bool) (k : I) (b : Bool)
    (P : (I → Bool) → Prop) {p : ℝ}
    (hgate : p ≤ (μ k).prob b)
    (hcond : 1 / 2 ≤ (product (fun i : {i // i ≠ k} => μ i.val)).event
      (fun w => P ((Equiv.funSplitAt k Bool).symm (b, w)))) :
    p / 2 ≤ (product μ).event P := by
  rw [event_split_at μ k]
  let r : Bool → ℝ := fun c => (product (fun i : {i // i ≠ k} => μ i.val)).event
    (fun w => P ((Equiv.funSplitAt k Bool).symm (c, w)))
  change p / 2 ≤ (μ k).mean r
  have he : (μ k).prob b * r b ≤ (μ k).mean r :=
    Finset.single_le_sum (f := fun c => (μ k).prob c * r c)
      (fun c _ => mul_nonneg ((μ k).nonneg c) (by dsimp [r]; exact event_nonneg _ _))
      (Finset.mem_univ b)
  exact (show p / 2 ≤ (μ k).prob b * r b by
    rw [div_eq_mul_inv]
    exact mul_le_mul hgate (by simpa only [one_div, r] using hcond)
      (by norm_num) ((μ k).nonneg b)).trans he
end LocallyRamsey.FiniteLaw
end

-- LocallyRamsey.Lower.DeferredDraws
noncomputable section
open scoped BigOperators
namespace LocallyRamsey.FiniteLaw
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {S : I → Type*} [∀ i, Fintype (S i)]
theorem mean_split_revealed (μ : (i : I) → FiniteLaw (S i)) (A : Finset I)
    (f : ((i : {i // i ∈ A}) → S i.val) × ((i : {i // i ∉ A}) → S i.val) → ℝ) :
    (product μ).mean (fun ω => f (fun i => ω i.val, fun i => ω i.val)) =
      ((product (fun i : {i // i ∈ A} => μ i.val)).staged
        (fun _ => product (fun i : {i // i ∉ A} => μ i.val))).mean f := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun x => x ∈ A) S
  simp only [mean]
  apply Fintype.sum_equiv e
  intro ω
  congr 1
  change (∏ i, (μ i).prob (ω i)) =
    (∏ i : {i // i ∈ A}, (μ i.val).prob (ω i.val)) *
      (∏ i : {i // i ∉ A}, (μ i.val).prob (ω i.val))
  calc
    _ = (∏ i ∈ A, (μ i).prob (ω i)) * ∏ i ∈ Aᶜ, (μ i).prob (ω i) :=
      (Finset.prod_mul_prod_compl A (fun i => (μ i).prob (ω i))).symm
    _ = _ := by
      congr 1
      · exact Finset.prod_subtype (p := fun i => i ∈ A) A (fun _ => Iff.rfl) _
      · exact Finset.prod_subtype (p := fun i => i ∉ A) Aᶜ (by simp) _
theorem event_deferred_test_le (μ : (i : I) → FiniteLaw (S i)) (A : Finset I)
    (enabled : ((i : {i // i ∈ A}) → S i.val) → Prop)
    (X : ((i : {i // i ∈ A}) → S i.val) → (i : {i // i ∉ A}) → S i.val → ℝ)
    (hX : ∀ e i s, X e i s ∈ Set.Icc (0 : ℝ) 1)
    (a b : ℝ)
    (hmeans : ∀ e, enabled e → (∑ i, (μ i.val).mean (X e i)) ≤ a) :
    (product μ).event (fun ω => enabled (fun i => ω i.val) ∧
      b ≤ ∑ i : {i // i ∉ A}, X (fun j => ω j.val) i (ω i.val)) ≤
      Real.exp (a - Real.log 2 * b) := by
  classical
  let μA := product (fun i : {i // i ∈ A} => μ i.val)
  let ν := product (fun i : {i // i ∉ A} => μ i.val)
  let P (s : ((i : {i // i ∈ A}) → S i.val) × ((i : {i // i ∉ A}) → S i.val)) :=
    enabled s.1 ∧ b ≤ ∑ i, X s.1 i (s.2 i)
  have hsplit :
      (product μ).event (fun ω => enabled (fun i => ω i.val) ∧
        b ≤ ∑ i : {i // i ∉ A}, X (fun j => ω j.val) i (ω i.val)) =
      (μA.staged (fun _ => ν)).event P := by
    rw [← mean_indicator, ← mean_indicator]
    exact mean_split_revealed μ A (fun s => if P s then 1 else 0)
  rw [hsplit, staged_event, ← μA.mean_const (Real.exp (a - Real.log 2 * b))]
  apply μA.mean_mono
  intro e
  by_cases he : enabled e
  · simp only [P, he, true_and]
    have h := prob_sum_ge_le (fun i : {i // i ∉ A} => μ i.val) (X e) (hX e)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)) b
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at h
    exact h.trans (Real.exp_le_exp.mpr (sub_le_sub_right (hmeans e he) _))
  · rw [← ν.mean_indicator]
    simp only [P, he, false_and, ite_false, ν.mean_const]
    exact (Real.exp_pos _).le
theorem event_exists_deferred_test_le {D : Type*} [Fintype D]
    (μ : (i : I) → FiniteLaw (S i)) (A : D → Finset I)
    (enabled : (d : D) → ((i : {i // i ∈ A d}) → S i.val) → Prop)
    (X : (d : D) → ((i : {i // i ∈ A d}) → S i.val) → (i : {i // i ∉ A d}) → S i.val → ℝ)
    (hX : ∀ d e i s, X d e i s ∈ Set.Icc (0 : ℝ) 1)
    (a b : ℝ)
    (hmeans : ∀ d e, enabled d e → (∑ i, (μ i.val).mean (X d e i)) ≤ a) :
    (product μ).event (fun ω => ∃ d, enabled d (fun i => ω i.val) ∧
      b ≤ ∑ i : {i // i ∉ A d}, X d (fun j => ω j.val) i (ω i.val)) ≤
      (Fintype.card D : ℝ) * Real.exp (a - Real.log 2 * b) := by
  refine ((product μ).event_exists_le_sum (fun d ω => enabled d (fun i => ω i.val) ∧
    b ≤ ∑ i : {i // i ∉ A d}, X d (fun j => ω j.val) i (ω i.val))).trans ?_
  have h (d : D) := event_deferred_test_le μ (A d) (enabled d) (X d) (hX d) a b (hmeans d)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := (Finset.univ : Finset D)) (fun d _ => h d)
theorem exists_test_of_deferred_reconstruction {D Ω T : Type*} [Fintype D] [Fintype Ω]
    (μ : FiniteLaw Ω) (l : ℕ) (A : D → Finset (Fin l))
    (decode : (d : D) → ({i // i ∈ A d} → Ω) → T)
    (valid : T → Prop) (score : T → Ω → ℝ)
    (hscore : ∀ t ω, score t ω ∈ Set.Icc (0 : ℝ) 1)
    (successful : (Fin l → Ω) → Prop) {a b : ℝ} (ha : 0 ≤ a)
    (hcount : (Fintype.card D : ℝ) * Real.exp ((l : ℝ) * a - Real.log 2 * b) <
      (product (fun _ : Fin l => μ)).event successful)
    (hdecode : ∀ ω, successful ω → ∃ d,
      valid (decode d (fun i => ω i.val)) ∧
        b ≤ ∑ i : {i // i ∉ A d}, score (decode d (fun j => ω j.val)) (ω i.val)) :
    ∃ t, valid t ∧ a ≤ μ.mean (score t) := by
  classical
  by_contra! hbad
  let ν := product (fun _ : Fin l => μ)
  let enabled (d : D) (e : {i // i ∈ A d} → Ω) := valid (decode d e)
  let X (d : D) (e : {i // i ∈ A d} → Ω) (_ : {i // i ∉ A d}) (ω : Ω) := score (decode d e) ω
  have hm (d : D) (e : {i // i ∈ A d} → Ω) (h : enabled d e) :
      ∑ i : {i // i ∉ A d}, μ.mean (X d e i) ≤ (l : ℝ) * a := by
    have hc : (Fintype.card {i // i ∉ A d} : ℝ) ≤ l := by
      exact_mod_cast (Fintype.card_le_of_injective (fun i : {i // i ∉ A d} => i.val)
        Subtype.val_injective).trans_eq (Fintype.card_fin l)
    calc
      _ ≤ ∑ _i : {i // i ∉ A d}, a := Finset.sum_le_sum (fun _ _ => (hbad (decode d e) h).le)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc ha
  have hprob := event_exists_deferred_test_le (fun _ : Fin l => μ) A enabled X
    (fun d e _ ω => hscore (decode d e) ω) ((l : ℝ) * a) b hm
  exact (not_lt_of_ge ((ν.event_mono hdecode).trans hprob)) hcount
end LocallyRamsey.FiniteLaw
end

-- LocallyRamsey.Lower.RecoveringSample
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Ω : Type*} [DecidableEq V] [Fintype Ω]
theorem exists_region_of_common_nonNeighbors (G : SimpleGraph V)
    (μ : FiniteLaw Ω) (P : Ω → Finset V) (W : Finset V) {b l s K r limit : ℕ} (hK : 0 < K)
    (enumerate : Ω → Fin b → V)
    (hEnum : ∀ ω x, x ∈ P ω → ∃ j, enumerate ω j = x)
    (hOrder : ∀ ω, independenceOrder G (P ω) ≤ K)
    (successful : (Fin l → Ω) → Prop) {a : ℝ} (ha : 0 ≤ a)
    (hcount : ((l * b : ℕ) : ℝ) ^ s *
        Real.exp ((l : ℝ) * a - Real.log 2 * (((r : ℝ) - s * K) / K)) <
      (FiniteLaw.product (fun _ : Fin l => μ)).event successful)
    (hwitness : ∀ ω, successful ω → ∃ (Q : Finset V) (f : Fin s → Fin l) (v : Fin s → V),
      Q ⊆ W ∧ Q ⊆ Finset.univ.biUnion (fun i => P (ω i)) ∧ Gᶜ.IsClique (Q : Set V) ∧
      r ≤ Q.card ∧ (∀ j, v j ∈ Q ∧ v j ∈ P (ω (f j))) ∧
      (commonNeighborsIn Gᶜ W (Finset.univ.image v)).card ≤ limit) :
    ∃ S : Finset V, S ⊆ W ∧ S.card ≤ limit ∧
      (K : ℝ) * a ≤ μ.mean (fun ω => (independenceOrder G (S ∩ P ω) : ℝ)) := by
  classical
  let D := Fin s → Fin l × Fin b
  let A (d : D) := Finset.univ.image (fun j => (d j).1)
  let vdesc (d : D) (e : {i // i ∈ A d} → Ω) (j : Fin s) : V :=
    enumerate (e ⟨(d j).1, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩) (d j).2
  let decode (d : D) (e : {i // i ∈ A d} → Ω) :=
    commonNeighborsIn Gᶜ W (Finset.univ.image (vdesc d e))
  let valid (S : Finset V) := S ⊆ W ∧ S.card ≤ limit
  let score (S : Finset V) (ω : Ω) := (independenceOrder G (S ∩ P ω) : ℝ) / K
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hscore (S : Finset V) (ω : Ω) : score S ω ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by positivity) hKr.le, (div_le_one hKr).mpr
      (by exact_mod_cast (independenceOrder_mono Finset.inter_subset_right).trans (hOrder ω))⟩
  have hcount' : (Fintype.card D : ℝ) *
      Real.exp ((l : ℝ) * a - Real.log 2 * (((r : ℝ) - s * K) / K)) <
        (FiniteLaw.product (fun _ : Fin l => μ)).event successful := by
    simpa only [D, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow] using hcount
  have hdecode (ω : Fin l → Ω) (hω : successful ω) :
      ∃ d : D, valid (decode d (fun i => ω i.val)) ∧
        ((r : ℝ) - s * K) / K ≤
          ∑ i : {i // i ∉ A d}, score (decode d (fun j => ω j.val)) (ω i.val) := by
    obtain ⟨Q, f, v, hQW, hQcover, hQcl, hQr, hV, hlimit⟩ := hwitness ω hω
    let d : D := fun j => (f j, Classical.choose (hEnum _ _ (hV j).2))
    let E := (A d).biUnion (fun i => P (ω i))
    let Q' := Q \ E
    let S := decode d (fun i => ω i.val)
    have hVeq (j : Fin s) : vdesc d (fun i => ω i.val) j = v j :=
      Classical.choose_spec (hEnum _ _ (hV j).2)
    have hSeq : S = commonNeighborsIn Gᶜ W (Finset.univ.image v) :=
      congrArg (commonNeighborsIn Gᶜ W) (congrArg (Finset.univ.image ·) (funext hVeq))
    have hQ'S : Q' ⊆ S := by
      rw [hSeq]
      intro x hx
      obtain ⟨hxQ, hxE⟩ := Finset.mem_sdiff.mp hx
      refine mem_commonNeighborsIn.mpr ⟨hQW hxQ, fun y hy => ?_⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact hQcl (hV j).1 hxQ (fun heq => hxE (Finset.mem_biUnion.mpr
        ⟨f j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, heq ▸ (hV j).2⟩))
    have hQ'card : r ≤ Q'.card + s * K := by
      have hrem : (Q ∩ E).card ≤ s * K := by
        have hSub : Q ∩ E ⊆ (A d).biUnion (fun i => Q ∩ P (ω i)) := by
          intro x hx
          obtain ⟨hxQ, hxE⟩ := Finset.mem_inter.mp hx
          obtain ⟨i, hi, hxP⟩ := Finset.mem_biUnion.mp hxE
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hxQ, hxP⟩⟩
        refine ((Finset.card_le_card hSub).trans Finset.card_biUnion_le).trans ?_
        calc
          _ ≤ ∑ _i ∈ A d, K := by
            apply Finset.sum_le_sum
            intro i _
            refine (card_le_independenceOrder Finset.inter_subset_right (Q := Q ∩ P (ω i)) ?_).trans
              (hOrder (ω i))
            exact fun x hx y hy hxy => hQcl (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy
          _ = (A d).card * K := by simp
          _ ≤ s * K := Nat.mul_le_mul_right K (Finset.card_image_le.trans_eq (by simp))
      have heq : Q'.card + (Q ∩ E).card = Q.card := by
        change (Q \ E).card + (Q ∩ E).card = Q.card
        exact Finset.card_sdiff_add_card_inter _ _
      omega
    have hCover : Q' ⊆ (Finset.univ : Finset {i // i ∉ A d}).biUnion
        (fun i => S ∩ P (ω i.val)) := by
      intro x hx
      obtain ⟨hxQ, hxE⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨i, _, hxP⟩ := Finset.mem_biUnion.mp (hQcover hxQ)
      have hi : i ∉ A d := fun ha => hxE (Finset.mem_biUnion.mpr ⟨i, ha, hxP⟩)
      exact Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hQ'S hx, hxP⟩⟩
    have hQ'cl : Gᶜ.IsClique (Q' : Set V) :=
      fun x hx y hy hxy => hQcl (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
    have hSum : Q'.card ≤ ∑ i : {i // i ∉ A d}, independenceOrder G (S ∩ P (ω i.val)) :=
      (card_le_independenceOrder (Finset.Subset.refl Q') hQ'cl).trans
        (independenceOrder_le_sum_cover Finset.univ _ hCover)
    refine ⟨d, ⟨fun x hx => (mem_commonNeighborsIn.mp hx).1, ?_⟩, ?_⟩
    · change S.card ≤ limit
      rwa [hSeq]
    change _ ≤ ∑ i : {i // i ∉ A d}, (independenceOrder G (S ∩ P (ω i.val)) : ℝ) / K
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right hKr]
    have hc1 : (r : ℝ) ≤ (Q'.card : ℝ) + (s : ℝ) * K := by exact_mod_cast hQ'card
    have hc2 : (Q'.card : ℝ) ≤ ∑ i : {i // i ∉ A d}, (independenceOrder G (S ∩ P (ω i.val)) : ℝ) := by
      exact_mod_cast hSum
    linarith only [hc1, hc2]
  obtain ⟨S, hS, hmean⟩ := FiniteLaw.exists_test_of_deferred_reconstruction μ l A decode valid score
    hscore successful ha hcount' hdecode
  refine ⟨S, hS.1, hS.2, ?_⟩
  have hEq : score S = fun ω => (K : ℝ)⁻¹ * independenceOrder G (S ∩ P ω) := by
    funext ω
    simp only [score, div_eq_inv_mul]
  rw [hEq, μ.mean_mul_const, inv_mul_eq_div] at hmean
  simpa only [mul_comm] using (le_div_iff₀ hKr).mp hmean
theorem exists_list_recovering_against_all_laws {L : Type*} [Fintype L]
    (G : SimpleGraph V) (μL : FiniteLaw L) (P : L → Ω → Finset V) (W : L → Finset V)
    {b l s K r limit : ℕ} (hK : 0 < K) {a : ℝ} (ha : 0 ≤ a)
    (enumerate : L → Ω → Fin b → V)
    (hEnum : ∀ L ω x, x ∈ P L ω → ∃ j, enumerate L ω j = x)
    (hOrder : ∀ L ω, independenceOrder G (P L ω) ≤ K)
    (allowed : L → FiniteLaw Ω → Prop)
    (hjoint : ∀ ν : L → FiniteLaw Ω, (∀ L, allowed L (ν L)) →
      ∃ successful : L → (Fin l → Ω) → Prop,
        ((l * b : ℕ) : ℝ) ^ s * Real.exp ((l : ℝ) * a - Real.log 2 * (((r : ℝ) - s * K) / K)) <
          (μL.staged (fun L => FiniteLaw.product (fun _ : Fin l => ν L))).event
            (fun x => successful x.1 x.2) ∧
        ∀ L ω, successful L ω → ∃ (Q : Finset V) (f : Fin s → Fin l) (v : Fin s → V),
          Q ⊆ W L ∧ Q ⊆ Finset.univ.biUnion (fun i => P L (ω i)) ∧ Gᶜ.IsClique (Q : Set V) ∧
          r ≤ Q.card ∧ (∀ j, v j ∈ Q ∧ v j ∈ P L (ω (f j))) ∧
          (commonNeighborsIn Gᶜ (W L) (Finset.univ.image v)).card ≤ limit) :
    ∃ L : L, ∀ ν : FiniteLaw Ω, allowed L ν →
      ∃ S : Finset V, S ⊆ W L ∧ S.card ≤ limit ∧
        (K : ℝ) * a ≤ ν.mean (fun ω => (independenceOrder G (S ∩ P L ω) : ℝ)) := by
  classical
  by_contra! hbad
  choose ν hν hFailure using hbad
  obtain ⟨successful, hcount, hwitness⟩ := hjoint ν hν
  let error := ((l * b : ℕ) : ℝ) ^ s * Real.exp ((l : ℝ) * a - Real.log 2 * (((r : ℝ) - s * K) / K))
  have hsmall (L : L) : (FiniteLaw.product (fun _ : Fin l => ν L)).event (successful L) ≤ error := by
    by_contra! hLarge
    obtain ⟨S, hSW, hScard, hMean⟩ := exists_region_of_common_nonNeighbors G (ν L) (P L) (W L)
      hK (enumerate L) (hEnum L) (hOrder L) (successful L) ha hLarge (hwitness L)
    exact (not_lt_of_ge hMean) (hFailure L S hSW hScard)
  rw [FiniteLaw.staged_event] at hcount
  exact (not_lt_of_ge ((μL.mean_mono hsmall).trans_eq (μL.mean_const error))) hcount
end LocallyRamsey
end

-- LocallyRamsey.Lower.RandomList
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
namespace FiniteLaw
variable {A V J : Type*} [Fintype A] [Fintype V] [Fintype J] [DecidableEq J]
variable {S : J → Type*} [∀ j, Fintype (S j)]
theorem event_all_at_injective (μ : (j : J) → FiniteLaw (S j))
    {K : Type*} [Fintype K] (f : K → J) (hf : Function.Injective f)
    (P : (j : J) → S j → Prop) :
    (product μ).event (fun ω => ∀ k, P (f k) (ω (f k))) =
      ∏ k, (μ (f k)).event (P (f k)) := by
  classical
  let Q (j : J) (y : S j) := j ∈ Set.range f → P j y
  have heq (ω : (j : J) → S j) :
      (∀ k, P (f k) (ω (f k))) ↔ ∀ j, Q j (ω j) := by
    constructor
    · rintro H j ⟨k, rfl⟩
      exact H k
    · exact fun H k => H (f k) ⟨k, rfl⟩
  have hyes (j : J) (hj : j ∈ Finset.univ.image f) :
      (μ j).event (Q j) = (μ j).event (P j) := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    have hr : f k ∈ Set.range f := ⟨k, rfl⟩
    simp only [Q, hr, true_implies]
  have hno (j : J) (hj : j ∉ Finset.univ.image f) : (μ j).event (Q j) = 1 := by
    have hr : j ∉ Set.range f := by simpa using hj
    rw [← (μ j).mean_indicator (Q j)]
    simp only [Q, hr, false_implies, ite_true, mean_const]
  simp_rw [heq]
  rw [event_all]
  calc
    _ = ∏ j ∈ Finset.univ.image f, (μ j).event (Q j) := by
      symm
      exact Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => hno j hj)
    _ = ∏ j ∈ Finset.univ.image f, (μ j).event (P j) :=
      Finset.prod_congr rfl hyes
    _ = _ := Finset.prod_image (fun _ _ _ _ h => hf h)
omit [Fintype V] in
theorem staged_event_prescribed_inclusions_le (μ : FiniteLaw A)
    (ν : A → (j : J) → FiniteLaw (S j))
    (contains : A → (j : J) → S j → V → Prop) (a : J → V → ℝ)
    (ha : ∀ L j v, (ν L j).event (fun s => contains L j s v) ≤ a j v)
    {K : Type*} [Fintype K] (f : K → J) (hf : Function.Injective f) (v : K → V)
    (P : A → Prop) :
    (μ.staged (fun L => product (ν L))).event (fun Lω =>
      P Lω.1 ∧ ∀ k, contains Lω.1 (f k) (Lω.2 (f k)) (v k)) ≤
      μ.event P * ∏ k, a (f k) (v k) := by
  classical
  let read (L : A) (j : J) (s : S j) := ∀ k, f k = j → contains L j s (v k)
  have hread (L : A) (ω : (j : J) → S j) :
      (∀ k, contains L (f k) (ω (f k)) (v k)) ↔ ∀ k, read L (f k) (ω (f k)) := by
    constructor
    · intro H k l hl
      rw [hf hl]
      exact H k
    · exact fun H k => H k k rfl
  have hsingle (L : A) (k : K) :
      (ν L (f k)).event (read L (f k)) = (ν L (f k)).event (fun s => contains L (f k) s (v k)) := by
    congr 1
    funext s
    apply propext
    exact ⟨fun H => H k rfl, fun H l hl => by rw [hf hl]; exact H⟩
  let bound := ∏ k, a (f k) (v k)
  have htail (L : A) : (product (ν L)).event (fun ω =>
      ∀ k, contains L (f k) (ω (f k)) (v k)) ≤ bound := by
    simp_rw [hread]
    rw [event_all_at_injective (ν L) f hf, show bound = _ by rfl]
    exact Finset.prod_le_prod₀ (fun _ _ => event_nonneg _ _)
      (fun k _ => (hsingle L k).trans_le (ha L (f k) (v k)))
  have hcond (L : A) : (product (ν L)).event (fun ω =>
      P L ∧ ∀ k, contains L (f k) (ω (f k)) (v k)) ≤ (if P L then 1 else 0) * bound := by
    by_cases h : P L
    · simpa [h] using htail L
    · rw [← mean_indicator]
      simp [h, mean_const]
  rw [staged_event, ← mean_indicator]
  calc
    _ ≤ μ.mean (fun L => (if P L then 1 else 0) * bound) := μ.mean_mono hcond
    _ = _ := by simp_rw [mul_comm _ bound]; rw [μ.mean_mul_const, mul_comm]
theorem staged_event_exists_injective_inclusions_le (μ : FiniteLaw A)
    (ν : A → (j : J) → FiniteLaw (S j))
    (contains : A → (j : J) → S j → V → Prop) (a : J → V → ℝ)
    (ha : ∀ L j v, (ν L j).event (fun s => contains L j s v) ≤ a j v)
    (ha0 : ∀ j v, 0 ≤ a j v) (s : ℕ) (P : (Fin s → V) → A → Prop)
    {ε : ℝ} (hε : 0 ≤ ε) (hP : ∀ v, μ.event (P v) ≤ ε) :
    (μ.staged (fun L => product (ν L))).event (fun Lω =>
      ∃ (f : Fin s → J) (v : Fin s → V), Function.Injective f ∧ P v Lω.1 ∧
        ∀ k, contains Lω.1 (f k) (Lω.2 (f k)) (v k)) ≤ ε * (∑ j, ∑ v, a j v) ^ s := by
  classical
  let ξ := μ.staged (fun L => product (ν L))
  let Q (d : Fin s → J × V) (Lω : A × ((j : J) → S j)) :=
    Function.Injective (fun k => (d k).1) ∧ P (fun k => (d k).2) Lω.1 ∧
      ∀ k, contains Lω.1 (d k).1 (Lω.2 (d k).1) (d k).2
  have hUnion : ξ.event (fun Lω => ∃ (f : Fin s → J) (v : Fin s → V),
      Function.Injective f ∧ P v Lω.1 ∧
        ∀ k, contains Lω.1 (f k) (Lω.2 (f k)) (v k)) ≤ ∑ d, ξ.event (Q d) :=
    (ξ.event_mono (by rintro Lω ⟨f, v, h⟩; exact ⟨fun k => (f k, v k), h⟩)).trans
      (ξ.event_exists_le_sum Q)
  have hEach (d : Fin s → J × V) :
      ξ.event (Q d) ≤ ε * ∏ k, a (d k).1 (d k).2 := by
    by_cases h : Function.Injective (fun k => (d k).1)
    · refine (ξ.event_mono (fun _ h => h.2)).trans ?_
      exact (staged_event_prescribed_inclusions_le μ ν contains a ha (fun k => (d k).1)
        h (fun k => (d k).2) (P (fun k => (d k).2))).trans
        (mul_le_mul_of_nonneg_right (hP _) (Finset.prod_nonneg fun k _ => ha0 _ _))
    · have hempty : ξ.event (Q d) = 0 := by
        rw [← mean_indicator]
        simp [Q, h, mean_const]
      rw [hempty]
      exact mul_nonneg hε (Finset.prod_nonneg fun k _ => ha0 _ _)
  refine hUnion.trans ((Finset.sum_le_sum fun d _ => hEach d).trans_eq ?_)
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin s) (x : J × V) => a x.1 x.2)]
  simp [Fintype.sum_prod_type]
end FiniteLaw
end LocallyRamsey
end

-- LocallyRamsey.Lower.DisjointDraws
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Ω : Type*} [DecidableEq V] [Fintype Ω]
theorem event_pair_draw_le (μ : FiniteLaw Ω) {I : Type*} [Fintype I] [DecidableEq I]
    {i j : I} (hij : i ≠ j) (test : Ω → Ω → Prop) {c : ℝ}
    (h : ∀ x, μ.event (test x) ≤ c) :
    (FiniteLaw.product (fun _ : I => μ)).event (fun ω => test (ω i) (ω j)) ≤ c := by
  classical
  let j' : {k : I // k ≠ i} := ⟨j, hij.symm⟩
  let ν := FiniteLaw.product (fun _ : {k : I // k ≠ i} => μ)
  let f (s : Ω × ({k : I // k ≠ i} → Ω)) := if test s.1 (s.2 j') then (1 : ℝ) else 0
  rw [← FiniteLaw.mean_indicator]
  have hsplit := FiniteLaw.mean_split_at (S := fun _ : I => Ω) (fun _ => μ) i f
  change (FiniteLaw.product (fun _ : I => μ)).mean
    (fun ω => if test (ω i) (ω j) then 1 else 0) = (μ.staged (fun _ => ν)).mean f at hsplit
  rw [hsplit, FiniteLaw.staged_mean]
  have hmean (x : Ω) : ν.mean (fun ω => f (x, ω)) = μ.event (test x) :=
    (ν.mean_indicator (fun ω => test x (ω j'))).trans
      (FiniteLaw.event_coordinate (fun _ : {k : I // k ≠ i} => μ) j' (test x))
  simp_rw [hmean]
  exact (μ.mean_mono h).trans_eq (μ.mean_const c)
theorem event_intersecting_draws_le (μ : FiniteLaw Ω) (A : Ω → Finset V) (l b : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hsize : ∀ ω, (A ω).card ≤ b)
    (hmarginal : ∀ x, μ.event (fun ω => x ∈ A ω) ≤ p) :
    (FiniteLaw.product (fun _ : Fin l => μ)).event (fun ω =>
      ∃ i j, i ≠ j ∧ ¬ Disjoint (A (ω i)) (A (ω j))) ≤ (l : ℝ) ^ 2 * (b * p) := by
  classical
  let ν := FiniteLaw.product (fun _ : Fin l => μ)
  let test (d : Fin l × Fin l) (ω : Fin l → Ω) :=
    d.1 ≠ d.2 ∧ ¬ Disjoint (A (ω d.1)) (A (ω d.2))
  have hbound (B : Finset V) : μ.event (fun x => ¬ Disjoint B (A x)) ≤ (B.card : ℝ) * p := by
    refine (μ.event_mono (Q := fun ω => ∃ y : ↥B, y.val ∈ A ω) ?_).trans ?_
    · intro ω h
      obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.mp h
      exact ⟨⟨y, hy⟩, hy'⟩
    · refine (μ.event_exists_le_sum (fun y : ↥B => fun ω => y.val ∈ A ω)).trans ?_
      calc
        _ ≤ ∑ _y : ↥B, p := Finset.sum_le_sum (fun y _ => hmarginal y.val)
        _ = _ := by simp
  have htest (d : Fin l × Fin l) : ν.event (test d) ≤ (b : ℝ) * p := by
    by_cases h : d.1 = d.2
    · rw [← ν.mean_indicator]
      simpa [test, h, ν.mean_const] using mul_nonneg (Nat.cast_nonneg b) hp
    · refine (ν.event_mono (fun _ ht => ht.2)).trans ?_
      exact event_pair_draw_le μ h (fun x y => ¬ Disjoint (A x) (A y)) (fun a =>
        (hbound (A a)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize a) hp))
  have hunion : ν.event (fun ω => ∃ i j, i ≠ j ∧ ¬ Disjoint (A (ω i)) (A (ω j))) ≤
      ∑ d, ν.event (test d) := by
    refine (ν.event_mono ?_).trans (ν.event_exists_le_sum test)
    rintro ω ⟨i, j, h⟩
    exact ⟨(i, j), h⟩
  exact hunion.trans ((Finset.sum_le_sum fun d _ => htest d).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, pow_two]))
theorem exists_assignment_in_disjoint_draws {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (G : SimpleGraph V)
    (P : I → Finset V) (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (K : I → J → Finset V) (hK : ∀ i j, G.IsClique (K i j : Set V))
    (hcover : ∀ i, P i ⊆ Finset.univ.biUnion (K i))
    {Q : Finset V} (hQ : Gᶜ.IsClique (Q : Set V))
    (hQsub : Q ⊆ Finset.univ.biUnion P) :
    ∃ assign : ↥Q → I, (∀ x, x.val ∈ P (assign x)) ∧
      (∀ x i, x.val ∈ P i → assign x = i) ∧
      ∀ i, (Finset.univ.filter (fun x => assign x = i)).card ≤ Fintype.card J := by
  classical
  have hf (x : ↥Q) : ∃ i, x.val ∈ P i := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hQsub x.property)
    exact ⟨i, hi⟩
  let assign := fun x => Classical.choose (hf x)
  have ha (x : ↥Q) : x.val ∈ P (assign x) := Classical.choose_spec (hf x)
  refine ⟨assign, ha, fun x i hx => ?_, fun i => ?_⟩
  · by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (ha x) hx
  let cut := Finset.univ.filter (fun x => assign x = i)
  have hmap : cut.image Subtype.val ⊆ Q := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  have hmap' : cut.image Subtype.val ⊆ P i := by
    intro x hx
    obtain ⟨a, haCut, rfl⟩ := Finset.mem_image.mp hx
    have hai : assign a = i := (Finset.mem_filter.mp haCut).2
    exact hai ▸ ha a
  have hc : Gᶜ.IsClique (↑(cut.image Subtype.val) : Set V) :=
    fun x hx y hy hxy => hQ (hmap hx) (hmap hy) hxy
  have hh := card_independent_le_clique_cover Finset.univ (K i) (fun j _ => hK i j)
    (cut.image Subtype.val) hc (hmap'.trans (hcover i))
  rwa [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ] at hh
end LocallyRamsey
end

-- LocallyRamsey.Lower.ListExtraction
noncomputable section
namespace LocallyRamsey
open scoped BigOperators
namespace FiniteLaw
noncomputable def uniform (Q : Type*) [Fintype Q] [Nonempty Q] : FiniteLaw Q where
  prob _ := (Fintype.card Q : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact mul_inv_cancel₀ h
theorem uniform_event {Q : Type*} [Fintype Q] [Nonempty Q] (P : Q → Prop) [DecidablePred P] :
    (uniform Q).event P = ((Finset.univ.filter P).card : ℝ) / Fintype.card Q := by
  rw [← (uniform Q).mean_indicator P]
  rw [div_eq_mul_inv, mul_comm]
  calc
    _ = (Fintype.card Q : ℝ)⁻¹ * ∑ x, (if P x then 1 else 0) := by
      simp only [mean, uniform, Finset.mul_sum]
    _ = _ := by simp
theorem event_same_label_le {I Q K : Type*} [Fintype I] [DecidableEq I] [Fintype Q]
    (μ : FiniteLaw Q) (label : Q → K) {i j : I} (hij : i ≠ j) {c : ℝ}
    (hcap : ∀ x, μ.event (fun y => label x = label y) ≤ c) :
    (product (fun _ : I => μ)).event (fun ω => label (ω i) = label (ω j)) ≤ c := by
  exact event_pair_draw_le μ hij (fun x y => label x = label y) hcap
theorem event_noninjective_labels_le {Q K : Type*} [Fintype Q]
    (μ : FiniteLaw Q) (label : Q → K) (s : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hcap : ∀ x, μ.event (fun y => label x = label y) ≤ c) :
    (product (fun _ : Fin s => μ)).event (fun ω => ¬Function.Injective (label ∘ ω)) ≤
      (s : ℝ) ^ 2 * c := by
  classical
  let ν := product (fun _ : Fin s => μ)
  let test (d : Fin s × Fin s) (ω : Fin s → Q) :=
    d.1 ≠ d.2 ∧ label (ω d.1) = label (ω d.2)
  have hevent : ν.event (fun ω => ¬ Function.Injective (label ∘ ω)) ≤
      ∑ d, ν.event (test d) := by
    refine (ν.event_mono ?_).trans (ν.event_exists_le_sum test)
    intro ω h
    simp only [Function.Injective, Function.comp_apply, not_forall] at h
    obtain ⟨i, j, heq, hne⟩ := h
    exact ⟨(i, j), hne, heq⟩
  have htest (d : Fin s × Fin s) : ν.event (test d) ≤ c := by
    by_cases h : d.1 = d.2
    · rw [← ν.mean_indicator]
      simpa [test, h, mean_const] using hc
    · refine (ν.event_mono (fun _ ht => ht.2)).trans ?_
      exact event_same_label_le μ label h hcap
  exact hevent.trans ((Finset.sum_le_sum fun d _ => htest d).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, pow_two]))
end FiniteLaw
theorem exists_small_common_of_list {Q J Y : Type*} [Fintype Q]
    (μ : FiniteLaw Q) (assign : Q → J) (adj : Y → Q → Prop) [DecidableRel adj]
    {m s : ℕ} (list : Fin m → Y) {c d p : ℝ}
    (hc₀ : 0 ≤ c) (hcollision : (s : ℝ) ^ 2 * c ≤ 1 / 2)
    (hcap : ∀ x, μ.event (fun y => assign x = assign y) ≤ c)
    (hdeg : ∀ j, μ.event (adj (list j)) ≤ d) (_hd : 0 ≤ d)
    (hp : 0 ≤ p) (hsmall : m * d ^ s < p * m / 4)
    (largeCommon : (Fin s → Q) → Prop)
    (hlist : ∀ ω : Fin s → Q, Function.Injective (assign ∘ ω) → largeCommon ω →
      p * m / 2 ≤ ∑ j, if ∀ k, adj (list j) (ω k) then (1 : ℝ) else 0) :
    ∃ ω : Fin s → Q, Function.Injective (assign ∘ ω) ∧ ¬ largeCommon ω := by
  classical
  let ν := FiniteLaw.product (fun _ : Fin s => μ)
  let good (ω : Fin s → Q) := Function.Injective (assign ∘ ω)
  let count (ω : Fin s → Q) : ℝ := ∑ j, if ∀ k, adj (list j) (ω k) then 1 else 0
  by_contra! h
  have hgood : (1 : ℝ) / 2 ≤ ν.event good := by
    have hb := (FiniteLaw.event_noninjective_labels_le μ assign s hc₀ hcap).trans hcollision
    change ν.event (fun ω => ¬ good ω) ≤ 1 / 2 at hb
    rw [ν.event_not] at hb
    linarith
  have hlo : p * m / 4 ≤ ν.mean count := by
    calc
      _ = (p * m / 2) * (1 / 2) := by ring
      _ ≤ (p * m / 2) * ν.event good := mul_le_mul_of_nonneg_left hgood (by positivity)
      _ = ν.mean (fun ω => (p * m / 2) * (if good ω then 1 else 0)) := by
        rw [ν.mean_mul_const, ν.mean_indicator]
      _ ≤ _ := by
        apply ν.mean_mono
        intro ω
        by_cases hw : good ω
        · simpa [hw, count] using hlist ω hw (h ω hw)
        · simp only [hw, ite_false, mul_zero]
          exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  have hhi : ν.mean count ≤ m * d ^ s := by
    change ν.mean (fun ω => ∑ j, if ∀ k, adj (list j) (ω k) then 1 else 0) ≤ _
    rw [ν.mean_sum]
    calc
      _ ≤ ∑ _j : Fin m, d ^ s := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [ν.mean_indicator]
        change (FiniteLaw.product (fun _ : Fin s => μ)).event (fun ω => ∀ k, adj (list j) (ω k)) ≤ _
        rw [FiniteLaw.event_all (fun _ : Fin s => μ) (fun _ => adj (list j))]
        simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin s)))
          (fun _ _ => μ.event_nonneg (adj (list j))) (fun _ _ => hdeg j)
      _ = _ := by simp
  exact (not_lt_of_ge (hlo.trans hhi)) hsmall
end LocallyRamsey
end

-- LocallyRamsey.Lower.CommonNeighborList
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
def listCommonCount {Y V : Type*} (adj : Y → V → Prop) [DecidableRel adj]
    {m s : ℕ} (L : Fin m → Y) (v : Fin s → V) : ℝ :=
  ∑ j, if ∀ k, adj (L j) (v k) then 1 else 0
theorem initial_list_tuple_tail {Y V : Type*} [Fintype Y]
    (μ : FiniteLaw Y) (adj : Y → V → Prop) [DecidableRel adj]
    {m s : ℕ} (p : ℝ) (v : Fin s → V) :
    (FiniteLaw.product (fun _ : Fin m => μ)).event (fun L =>
      p ≤ μ.event (fun y => ∀ k, adj y (v k)) ∧ listCommonCount adj L v < p * m / 2) ≤
      Real.exp (-(p * m) / 8) := by
  classical
  let listLaw := FiniteLaw.product (fun _ : Fin m => μ)
  let c := μ.event (fun y => ∀ k, adj y (v k))
  by_cases hpc : p ≤ c
  · let X : Fin m → Y → ℝ := fun _ y => if ∀ k, adj y (v k) then 1 else 0
    have htotal : ∑ j, μ.mean (X j) = (m : ℝ) * c := by
      simp only [X, μ.mean_indicator, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, c]
    have hm := mul_le_mul_of_nonneg_right hpc (by positivity : 0 ≤ (m : ℝ))
    have hTail := FiniteLaw.prob_sum_le_half_mean (fun _ : Fin m => μ) X
      (fun j y => by dsimp [X]; split <;> norm_num)
    rw [htotal] at hTail
    refine (listLaw.event_mono ?_).trans (hTail.trans ?_)
    · intro L hL
      change (∑ j, X j (L j)) ≤ (m : ℝ) * c / 2
      have hL' : (∑ j, X j (L j)) < p * m / 2 := hL.2
      linarith only [hm, hL']
    · apply Real.exp_le_exp.mpr
      linarith only [hm]
  · rw [← listLaw.mean_indicator]
    simp only [hpc, c, false_and, ite_false, listLaw.mean_const]
    exact (Real.exp_pos _).le
section RandomList
variable {Y V J : Type*} [Fintype Y] [Fintype V] [Fintype J] [DecidableEq J]
variable {S : J → Type*} [∀ j, Fintype (S j)]
theorem event_bad_commonNeighbor_list_le (μ : FiniteLaw Y)
    (adj : Y → V → Prop) [DecidableRel adj] {m s : ℕ}
    (ν : (Fin m → Y) → (j : J) → FiniteLaw (S j))
    (contains : (j : J) → S j → V → Prop) (a : J → V → ℝ)
    (ha : ∀ L j x, (ν L j).event (fun z => contains j z x) ≤ a j x)
    (ha0 : ∀ j x, 0 ≤ a j x) (p : ℝ) :
    let listLaw := FiniteLaw.product (fun _ : Fin m => μ)
    (listLaw.staged (fun L => FiniteLaw.product (ν L))).event (fun Lω =>
      ∃ (f : Fin s → J) (v : Fin s → V), Function.Injective f ∧
        (p ≤ μ.event (fun y => ∀ k, adj y (v k)) ∧ listCommonCount adj Lω.1 v < p * m / 2) ∧
        ∀ k, contains (f k) (Lω.2 (f k)) (v k)) ≤
      Real.exp (-(p * m) / 8) * (∑ j, ∑ x, a j x) ^ s := by
  classical
  intro listLaw
  refine FiniteLaw.staged_event_exists_injective_inclusions_le listLaw ν (fun _ => contains) a ha ha0 s
    (fun v L => p ≤ μ.event (fun y => ∀ k, adj y (v k)) ∧ listCommonCount adj L v < p * m / 2)
    (Real.exp_pos _).le ?_
  exact initial_list_tuple_tail μ adj p
end RandomList
theorem exists_small_common_with_distinct_draws {Y V J Q : Type*} [Fintype Y] [Fintype Q]
    (μ : FiniteLaw Y) (μQ : FiniteLaw Q) (vertex : Q → V) (assign : Q → J)
    (adj : Y → V → Prop) [DecidableRel adj] {m s : ℕ}
    (L : Fin m → Y) (contains : J → V → Prop)
    (hall : ∀ x, contains (assign x) (vertex x))
    {p c d : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcap : ∀ x, μQ.event (fun y => assign x = assign y) ≤ c)
    (hcollision : (s : ℝ) ^ 2 * c ≤ 1 / 2)
    (hdeg : ∀ j, μQ.event (fun x => adj (L j) (vertex x)) ≤ d)
    (hsmall : m * d ^ s < p * m / 4)
    (hgood : ∀ (f : Fin s → J) (v : Fin s → V), Function.Injective f →
      (∀ k, contains (f k) (v k)) → p ≤ μ.event (fun y => ∀ k, adj y (v k)) →
      p * m / 2 ≤ listCommonCount adj L v) :
    ∃ q : Fin s → Q, Function.Injective (assign ∘ q) ∧
      μ.event (fun y => ∀ k, adj y (vertex (q k))) < p := by
  classical
  let rel : Y → Q → Prop := fun y x => adj y (vertex x)
  let _ : DecidableRel rel := fun y x => inferInstanceAs (Decidable (adj y (vertex x)))
  let large := fun q : Fin s → Q => p ≤ μ.event (fun y => ∀ k, adj y (vertex (q k)))
  obtain ⟨q, hq, hlt⟩ := exists_small_common_of_list μQ assign rel L hc hcollision hcap
    hdeg hd hp hsmall large (fun q hq hg => by
      simpa only [listCommonCount, Function.comp_apply, rel] using
        hgood (assign ∘ q) (vertex ∘ q) hq (fun k => hall (q k)) hg)
  exact ⟨q, hq, lt_of_not_ge hlt⟩
end LocallyRamsey
end

-- LocallyRamsey.Packing
noncomputable section
namespace LocallyRamsey
variable {V : Type*} [DecidableEq V]
theorem exists_packing {U : Finset V} {d b : ℕ} (hb : 0 < b)
    (family : Finset V → Prop)
    (hsupply : ∀ A : Finset V, A ⊆ U → d ≤ A.card →
      ∃ P : Finset V, P ⊆ A ∧ P.card = b ∧ family P) :
    ∃ packing : Finset (Finset V),
      (∀ P ∈ packing, P ⊆ U ∧ P.card = b ∧ family P) ∧
      (packing : Set (Finset V)).Pairwise Disjoint ∧
      (U \ packing.biUnion id).card < d := by
  suffices h : ∀ n (A : Finset V), A.card = n → A ⊆ U →
      ∃ packing : Finset (Finset V),
        (∀ P ∈ packing, P ⊆ A ∧ P.card = b ∧ family P) ∧
        (packing : Set (Finset V)).Pairwise Disjoint ∧
        (A \ packing.biUnion id).card < d from h U.card U rfl (Finset.Subset.refl U)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hcard hAU
    by_cases hlarge : d ≤ A.card
    · obtain ⟨P, hPA, hPcard, hPfamily⟩ := hsupply A hAU hlarge
      have hlt : (A \ P).card < n := by
        rw [Finset.card_sdiff_of_subset hPA, hPcard, hcard]
        have hp := Finset.card_le_card hPA
        omega
      obtain ⟨packing, hall, hpair, hrem⟩ :=
        ih (A \ P).card hlt (A \ P) rfl (Finset.sdiff_subset.trans hAU)
      refine ⟨insert P packing, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact ⟨hPA, hPcard, hPfamily⟩
        · exact ⟨(hall Q hQ).1.trans Finset.sdiff_subset, (hall Q hQ).2⟩
      · simp only [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hpair, fun Q hQ _ => ?_⟩
        have hDQ : Disjoint Q P :=
          Finset.disjoint_left.mpr fun _ hx hxP =>
            (Finset.mem_sdiff.mp ((hall Q hQ).1 hx)).2 hxP
        exact ⟨hDQ.symm, hDQ⟩
      · convert hrem using 2
        ext x
        simp [Finset.biUnion_insert, and_assoc]
    · exact ⟨∅, by simp, by simp, by simpa using Nat.lt_of_not_ge hlarge⟩
end LocallyRamsey
end

-- LocallyRamsey.Lower.PackedTests
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
universe u
variable {V : Type u} [DecidableEq V]
theorem exists_maximal_disjoint_packing (U : Finset V) (family : Finset V → Prop)
    (hne : ∀ P, family P → P.Nonempty) :
    ∃ packing : Finset (Finset V),
      (∀ P ∈ packing, P ⊆ U ∧ family P) ∧
      (packing : Set (Finset V)).Pairwise Disjoint ∧
      ∀ Q : Finset V, Q ⊆ U \ packing.biUnion id → ¬ family Q := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases h : ∃ P : Finset V, P ⊆ U ∧ family P
    · obtain ⟨P, hPU, hP⟩ := h
      have ht : (U \ P).card < n := by
        rw [Finset.card_sdiff_of_subset hPU, hcard]
        have hp := Finset.card_pos.mpr (hne P hP)
        have hle := Finset.card_le_card hPU
        omega
      obtain ⟨packing, hall, hpair, hmax⟩ := ih _ ht (U \ P) rfl
      refine ⟨insert P packing, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact ⟨hPU, hP⟩
        · exact ⟨(hall Q hQ).1.trans Finset.sdiff_subset, (hall Q hQ).2⟩
      · simp only [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hpair, fun Q hQ _ => ?_⟩
        have hDisj : Disjoint Q P := Finset.disjoint_left.mpr (fun _ hx hxP =>
          (Finset.mem_sdiff.mp ((hall Q hQ).1 hx)).2 hxP)
        exact ⟨hDisj.symm, hDisj⟩
      · intro Q hQU
        apply hmax Q
        intro x hx
        have hxU := hQU hx
        simp only [Finset.biUnion_insert, id_eq] at hxU
        obtain ⟨hxA, hxno⟩ := Finset.mem_sdiff.mp hxU
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxA, ?_⟩, ?_⟩
        · exact fun hxp => hxno (Finset.mem_union_left _ hxp)
        · exact fun hxr => hxno (Finset.mem_union_right _ hxr)
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro Q hQ hF
      exact h ⟨Q, hQ.trans Finset.sdiff_subset, hF⟩
theorem uniform_packing_marginal_le (packing : Finset (Finset V)) (hne : packing.Nonempty)
    (hpair : (packing : Set (Finset V)).Pairwise Disjoint) (x : V) :
    letI : Nonempty ↥packing := hne.to_subtype
    (FiniteLaw.uniform ↥packing).event (fun P => x ∈ P.val) ≤ 1 / (packing.card : ℝ) := by
  let _ : Nonempty ↥packing := hne.to_subtype
  rw [FiniteLaw.uniform_event]
  simp only [Fintype.card_coe]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply Nat.cast_le_one.mpr
  apply Finset.card_le_one.mpr
  intro P hP Q hQ
  apply Subtype.ext
  by_contra h
  exact (Finset.disjoint_left.mp (hpair P.property Q.property h))
    (Finset.mem_filter.mp hP).2 (Finset.mem_filter.mp hQ).2
theorem remove_bad_tests (U : Finset V) (hU : U.Nonempty) {b : ℕ} (hb : 0 < b)
    (test : Finset V → Prop) (payoff : Finset V → ℝ) (d : ℝ)
    (hmean : ∀ (I : Type u) [Fintype I] (μ : FiniteLaw I) (value : I → Finset V),
      (∀ i, value i ⊆ U ∧ (value i).card = b ∧ test (value i)) →
      (∀ x, μ.event (fun i => x ∈ value i) ≤ 4 * (b : ℝ) / U.card) →
      d ≤ μ.mean (fun i => payoff (value i))) :
    ∃ W : Finset V, W ⊆ U ∧ (3 / 4 : ℝ) * U.card ≤ W.card ∧
      ∀ P : Finset V, P ⊆ W → P.card = b → test P → d ≤ payoff P := by
  classical
  let bad := fun P : Finset V => P.card = b ∧ test P ∧ payoff P < d
  obtain ⟨packing, hpack, hpair, hmax⟩ := exists_maximal_disjoint_packing U bad
    (fun P h => Finset.card_pos.mp (h.1 ▸ hb))
  let A := packing.biUnion id
  have hAU : A ⊆ U := by
    intro x hx
    obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
    exact (hpack P hP).1 hxP
  have hcover : A.card = packing.card * b := by
    change (packing.biUnion (fun P => P)).card = _
    rw [Finset.card_biUnion hpair]
    trans ∑ _P ∈ packing, b
    · exact Finset.sum_congr rfl (fun P hP => (hpack P hP).2.1)
    · simp
  have hsmall : (A.card : ℝ) < (U.card : ℝ) / 4 := by
    by_contra! hbig
    have hcard : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
    have hp : packing.Nonempty := by
      apply Finset.card_pos.mp
      by_contra! h
      have h0 : packing.card = 0 := by omega
      rw [h0, zero_mul] at hcover
      rw [hcover, Nat.cast_zero] at hbig
      linarith
    let _ : Nonempty ↥packing := hp.to_subtype
    let μ := FiniteLaw.uniform ↥packing
    have hcap (x : V) : μ.event (fun i => x ∈ i.val) ≤ 4 * (b : ℝ) / U.card := by
      refine (uniform_packing_marginal_le packing hp hpair x).trans ?_
      have hp' : (0 : ℝ) < packing.card := by exact_mod_cast hp.card_pos
      rw [div_le_div_iff₀ hp' hcard, one_mul]
      rw [hcover, Nat.cast_mul] at hbig
      nlinarith only [hbig]
    have hlo := hmean ↥packing μ Subtype.val (fun i => ⟨(hpack _ i.property).1,
      (hpack _ i.property).2.1, (hpack _ i.property).2.2.1⟩) hcap
    have hhi : μ.mean (fun i => payoff i.val) < d := by
      have hμ (i : ↥packing) : 0 < μ.prob i := by
        change 0 < (Fintype.card ↥packing : ℝ)⁻¹
        positivity
      rw [← μ.mean_const d]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ =>
        mul_lt_mul_of_pos_left (hpack _ i.property).2.2.2 (hμ i))
    exact (not_lt_of_ge hlo) hhi
  refine ⟨U \ A, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hAU, Nat.cast_sub (Finset.card_le_card hAU)]
    linarith only [hsmall]
  · intro P hP hPc hPt
    by_contra! h
    exact hmax P hP ⟨hPc, hPt, h⟩
end LocallyRamsey
end

-- LocallyRamsey.Lower.ListClasses
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Y : Type*} [DecidableEq V]
def listSignature {m : ℕ} (adj : Y → V → Prop) [DecidableRel adj]
    (L : Fin m → Y) (x : V) : Finset (Fin m) :=
  Finset.univ.filter (fun i => adj (L i) x)
theorem card_small_signatures_ge_half {m : ℕ} (hm : 0 < m)
    (adj : Y → V → Prop) [DecidableRel adj] (L : Fin m → Y)
    (U : Finset V) {density : ℝ} (hdensity : 0 < density)
    (hdeg : ∀ i, ((U.filter (adj (L i))).card : ℝ) ≤ density * U.card) :
    (U.card : ℝ) / 2 ≤ ((U.filter (fun x => ((listSignature adj L x).card : ℝ) ≤ 2 * density * m)).card : ℝ) := by
  classical
  let good := U.filter (fun x => ((listSignature adj L x).card : ℝ) ≤ 2 * density * m)
  let bad := U.filter (fun x => 2 * density * m < ((listSignature adj L x).card : ℝ))
  have hs (x : V) : ((listSignature adj L x).card : ℝ) =
      ∑ i : Fin m, if adj (L i) x then (1 : ℝ) else 0 := by simp [listSignature]
  have heq : (∑ x ∈ U, ((listSignature adj L x).card : ℝ)) =
      ∑ i : Fin m, ((U.filter (adj (L i))).card : ℝ) := by
    simp_rw [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
  have hsum : (∑ x ∈ U, ((listSignature adj L x).card : ℝ)) ≤ (m : ℝ) * (density * U.card) := by
    rw [heq]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdeg i)
  have hfloor : (bad.card : ℝ) * (2 * density * m) ≤ ∑ x ∈ U, ((listSignature adj L x).card : ℝ) := by
    change (bad.card : ℝ) * (2 * density * m) ≤ _
    have hs₁ : ∑ _x ∈ bad, 2 * density * m ≤ ∑ x ∈ bad, ((listSignature adj L x).card : ℝ) :=
      Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.le)
    have hs₂ : ∑ x ∈ bad, ((listSignature adj L x).card : ℝ) ≤
        ∑ x ∈ U, ((listSignature adj L x).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    simpa using hs₁.trans hs₂
  have hsplit : good.card + bad.card = U.card := by
    have he : bad = U.filter (fun x => ¬(((listSignature adj L x).card : ℝ) ≤ 2 * density * m)) := by
      ext x
      simp [bad]
    rw [he]
    exact Finset.card_filter_add_card_filter_not _
  have hsplit' : (good.card : ℝ) + bad.card = U.card := by exact_mod_cast hsplit
  have hmul : 0 < density * (m : ℝ) := mul_pos hdensity (by exact_mod_cast hm)
  have hbad : 2 * (bad.card : ℝ) ≤ U.card := by
    by_contra! h
    have hcontra := mul_lt_mul_of_pos_right h hmul
    nlinarith only [hcontra, hsum, hfloor]
  change (U.card : ℝ) / 2 ≤ good.card
  linarith only [hbad, hsplit']
theorem card_small_signatures_le (m d : ℕ) :
    ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card ≤ d)).card ≤ (m + 1) ^ d := by
  classical
  let U : Finset (Fin m) := Finset.univ
  let S : Finset (Finset (Fin m)) := Finset.univ.filter (fun T => T.card ≤ d)
  have hsub : S ⊆ (Finset.range (d + 1)).biUnion (fun j => U.powersetCard j) := by
    intro P hP
    have hPc := (Finset.mem_filter.mp hP).2
    exact Finset.mem_biUnion.mpr ⟨P.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, rfl⟩⟩
  change S.card ≤ _
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  simp only [Finset.card_powersetCard, U, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ ∑ j ∈ Finset.range (d + 1), m ^ j := Finset.sum_le_sum (fun j _ => Nat.choose_le_pow m j)
    _ ≤ ∑ j ∈ Finset.range (d + 1), m ^ j * 1 ^ (d - j) * d.choose j := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have h := Nat.choose_pos (show j ≤ d by have := Finset.mem_range.mp hj; omega)
      simpa using Nat.mul_le_mul_left (m ^ j) (Nat.succ_le_of_lt h)
    _ = _ := by rw [add_pow]; simp
theorem pack_within_list_classes {m : ℕ} (adj : Y → V → Prop) [DecidableRel adj]
    (L : Fin m → Y) (U : Finset V) (d v₀ b : ℕ) (hb : 0 < b) (family : Finset V → Prop)
    (hshort : ∀ x ∈ U, (listSignature adj L x).card ≤ d)
    (hsupply : ∀ A : Finset V, A ⊆ U → v₀ ≤ A.card →
      ∃ F : Finset V, F ⊆ A ∧ F.card = b ∧ family F) :
    ∃ packing : Finset (Finset V),
      (∀ F ∈ packing, F ⊆ U ∧ F.card = b ∧ family F ∧
        ∀ x y, x ∈ F → y ∈ F → listSignature adj L x = listSignature adj L y) ∧
      (packing : Set (Finset V)).Pairwise Disjoint ∧
      (U \ packing.biUnion id).card ≤ (m + 1) ^ d * v₀ := by
  classical
  let homogeneous := fun F : Finset V =>
    F.card = b ∧ family F ∧ ∀ x y, x ∈ F → y ∈ F → listSignature adj L x = listSignature adj L y
  obtain ⟨packing, hpack, hdisj, hmax⟩ := exists_maximal_disjoint_packing U homogeneous
    (fun F hF => Finset.card_pos.mp (hF.1 ▸ hb))
  refine ⟨packing, hpack, hdisj, ?_⟩
  let X := U \ packing.biUnion id
  let fiber (s : Finset (Fin m)) := X.filter (fun x => listSignature adj L x = s)
  let codes := (Finset.univ : Finset (Finset (Fin m))).filter (fun s => s.card ≤ d)
  have hsize (s : Finset (Fin m)) : (fiber s).card < v₀ := by
    by_contra! h
    obtain ⟨F, hF, hbF, hfam⟩ := hsupply (fiber s)
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset) h
    exact hmax F (hF.trans (Finset.filter_subset _ _)) ⟨hbF, hfam, fun x y hx hy =>
      ((Finset.mem_filter.mp (hF hx)).2).trans (Finset.mem_filter.mp (hF hy)).2.symm⟩
  have hX : X ⊆ codes.biUnion fiber := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨listSignature adj L x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hshort x (Finset.sdiff_subset hx)⟩,
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  refine ((Finset.card_le_card hX).trans Finset.card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _s ∈ codes, v₀ := Finset.sum_le_sum (fun s _ => (hsize s).le)
    _ = codes.card * v₀ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_small_signatures_le m d)
theorem exists_in_one_list_class {m : ℕ} (adj : Y → V → Prop) [DecidableRel adj]
    (L : Fin m → Y) (A : Finset V) (d v₀ b : ℕ) (hb : 0 < b)
    (family : Finset V → Prop) (hshort : ∀ x ∈ A, (listSignature adj L x).card ≤ d)
    (hsupply : ∀ B : Finset V, B ⊆ A → v₀ ≤ B.card →
      ∃ F : Finset V, F ⊆ B ∧ F.card = b ∧ family F)
    (hLarge : (m + 1) ^ d * v₀ < A.card) :
    ∃ F : Finset V, F ⊆ A ∧ F.card = b ∧ family F ∧
      ∀ x y, x ∈ F → y ∈ F → listSignature adj L x = listSignature adj L y := by
  obtain ⟨packing, hp, _, hDeficit⟩ :=
    pack_within_list_classes adj L A d v₀ b hb family hshort hsupply
  have hNonempty : packing.Nonempty := by
    by_contra h
    have hEmpty : packing = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hEmpty] at hDeficit
    exact (not_lt_of_ge hDeficit) hLarge
  obtain ⟨F, hF⟩ := hNonempty
  exact ⟨F, hp F hF⟩
theorem pack_list_classes_for_unions {m : ℕ} (adj : Y → V → Prop) [DecidableRel adj]
    (L : Fin m → Y) (A : Finset V) (d v₀ K b : ℕ) (hb : 0 < b)
    (family : Finset V → Prop) (hshort : ∀ x ∈ A, (listSignature adj L x).card ≤ d)
    (hsupply : ∀ B : Finset V, B ⊆ A → v₀ ≤ B.card →
      ∃ F : Finset V, F ⊆ B ∧ F.card = b ∧ family F)
    (hSize : 4 * ((m + 1) ^ d * v₀ + K * b) ≤ 3 * A.card) :
    ∃ packing : Finset (Finset V),
      (∀ F ∈ packing, F ⊆ A ∧ F.card = b ∧ family F ∧
        ∀ x y, x ∈ F → y ∈ F → listSignature adj L x = listSignature adj L y) ∧
      (packing : Set (Finset V)).Pairwise Disjoint ∧
      A.card + 4 * (K * b) ≤ 4 * (packing.card * b) := by
  obtain ⟨packing, hp, hD, hDeficit⟩ :=
    pack_within_list_classes adj L A d v₀ b hb family hshort hsupply
  have hCover : packing.biUnion id ⊆ A := fun x hx => by
    obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.mp hx
    exact (hp F hF).1 hxF
  have hCard : (packing.biUnion id).card = packing.card * b := by
    change (packing.biUnion (fun P => P)).card = _
    rw [Finset.card_biUnion hD]
    trans ∑ _F ∈ packing, b
    · exact Finset.sum_congr rfl (fun F hF => (hp F hF).2.1)
    · simp
  rw [Finset.card_sdiff_of_subset hCover, hCard] at hDeficit
  have hLe := Finset.card_le_card hCover
  rw [hCard] at hLe
  exact ⟨packing, hp, hD, by omega⟩
end LocallyRamsey
end

-- LocallyRamsey.Lower.Stabilization
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω]
theorem event_union_le (μ : FiniteLaw Ω) (P Q : Ω → Prop) :
    μ.event (fun z => P z ∨ Q z) ≤ μ.event P + μ.event Q := by
  classical
  simp_rw [← μ.mean_indicator, ← μ.mean_add]
  exact μ.mean_mono fun z => by by_cases hP : P z <;> by_cases hQ : Q z <;> simp [hP, hQ]
theorem event_split_disjoint_le (μ : FiniteLaw Ω) {E P Q : Ω → Prop}
    (h : ∀ z, ¬(P z ∧ Q z)) :
    μ.event (fun z => E z ∧ P z) + μ.event (fun z => E z ∧ Q z) ≤ μ.event E := by
  classical
  simp_rw [← μ.mean_indicator, ← μ.mean_add]
  apply μ.mean_mono
  intro z
  by_cases hE : E z <;> by_cases hP : P z <;> by_cases hQ : Q z
  all_goals
    first | exact (h z ⟨hP, hQ⟩).elim | simp [hE, hP, hQ]
theorem event_le_mul_of_prob_le (μ ν : FiniteLaw Ω) (c : ℝ)
    (h : ∀ z, μ.prob z ≤ c * ν.prob z) (E : Ω → Prop) :
    μ.event E ≤ c * ν.event E := by
  classical
  simp_rw [← mean_indicator]
  simp only [mean, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have h' := mul_le_mul_of_nonneg_right (h z) (by split <;> norm_num :
    0 ≤ (if E z then (1 : ℝ) else 0))
  simpa [mul_assoc] using h'
end FiniteLaw
theorem exists_stable_set_of_separating_tests {V Ω : Type*} [DecidableEq V] [Fintype Ω]
    (A : Finset V) (hA : A.Nonempty) (μ : FiniteLaw Ω) (R : V → FiniteLaw Ω)
    {c δ L : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (_hδ : 0 ≤ δ) (hL₀ : 0 ≤ L)
    (hL : ∀ x ∈ A, ∀ z, (R x).prob z ≤ L * μ.prob z)
    (stable : Finset V → Prop)
    (hstep : ∀ B : Finset V, B ⊆ A → B.Nonempty → ¬ stable B →
      ∃ (B₁ B₂ : Finset V) (P Q : Ω → Prop),
        B₁ ⊆ B ∧ B₂ ⊆ B ∧ c * B.card ≤ B₁.card ∧ c * B.card ≤ B₂.card ∧
        (∀ z, ¬(P z ∧ Q z)) ∧
        (∀ x ∈ B₁, (R x).event (fun z => ¬ P z) ≤ δ) ∧
        (∀ x ∈ B₂, (R x).event (fun z => ¬ Q z) ≤ δ))
    (k : ℕ) (hstop : L * (1 / 2 : ℝ) ^ k < 1 - (k : ℝ) * δ) :
    ∃ B : Finset V, B ⊆ A ∧ c ^ k * (A.card : ℝ) ≤ B.card ∧ stable B := by
  classical
  by_contra! hbad
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hrec (n : ℕ) (hn : n ≤ k) : ∃ B : Finset V, ∃ E : Ω → Prop,
      B ⊆ A ∧ c ^ n * (A.card : ℝ) ≤ B.card ∧
      μ.event E ≤ (1 / 2 : ℝ) ^ n ∧
      (∀ x ∈ B, (R x).event (fun z => ¬E z) ≤ (n : ℝ) * δ) := by
    induction n with
    | zero =>
      refine ⟨A, fun _ => True, Finset.Subset.refl A, by simp, ?_, ?_⟩
      · rw [← μ.mean_indicator]
        simp [FiniteLaw.mean_const]
      · intro x hx
        rw [← (R x).mean_indicator]
        simp [FiniteLaw.mean_const]
    | succ n ih =>
      obtain ⟨B, E, hBA, hB, hE, hEx⟩ := ih (by omega)
      have hBpos : (0 : ℝ) < B.card := (mul_pos (pow_pos hc n) hA0).trans_le hB
      have hBne : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hBpos)
      have hk : c ^ k * (A.card : ℝ) ≤ B.card :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc.le hc' (by omega)) hA0.le).trans hB
      obtain ⟨B₁, B₂, P, Q, hB₁, hB₂, hB₁card, hB₂card, hdisj, hP, hQ⟩ :=
        hstep B hBA hBne (hbad B hBA hk)
      have hsplit := μ.event_split_disjoint_le (E := E) hdisj
      have hhalf : μ.event (fun z => E z ∧ P z) ≤ μ.event E / 2 ∨
          μ.event (fun z => E z ∧ Q z) ≤ μ.event E / 2 := by
        by_contra! h
        linarith only [hsplit, h.1, h.2]
      have advance (B' : Finset V) (T : Ω → Prop) (hsub : B' ⊆ B)
          (hcard : c * (B.card : ℝ) ≤ B'.card)
          (htest : ∀ x ∈ B', (R x).event (fun z => ¬T z) ≤ δ)
          (hhalf : μ.event (fun z => E z ∧ T z) ≤ μ.event E / 2) :
          ∃ B' : Finset V, ∃ E' : Ω → Prop,
            B' ⊆ A ∧ c ^ (n + 1) * (A.card : ℝ) ≤ B'.card ∧
            μ.event E' ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
            (∀ x ∈ B', (R x).event (fun z => ¬E' z) ≤ ((n + 1 : ℕ) : ℝ) * δ) := by
        refine ⟨B', fun z => E z ∧ T z, hsub.trans hBA, ?_, ?_, ?_⟩
        · rw [pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left hB hc.le).trans hcard
        · rw [pow_succ]
          exact hhalf.trans (by linarith only [hE])
        · intro x hx
          simp only [not_and_or]
          have h := (R x).event_union_le (fun z => ¬ E z) (fun z => ¬ T z)
          have ht := (add_le_add (hEx x (hsub hx)) (htest x hx))
          push_cast
          linarith only [h, ht]
      exact hhalf.elim (advance B₁ P hB₁ hB₁card hP) (advance B₂ Q hB₂ hB₂card hQ)
  obtain ⟨B, E, hBA, hB, hE, hEx⟩ := hrec k le_rfl
  have hBpos : (0 : ℝ) < B.card := (mul_pos (pow_pos hc k) hA0).trans_le hB
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by exact_mod_cast hBpos)
  have ex := hEx x hx
  rw [(R x).event_not] at ex
  have hR := (R x).event_le_mul_of_prob_le μ L (hL x (hBA hx)) E
  have hcap := mul_le_mul_of_nonneg_left hE hL₀
  linarith only [hstop, ex, hR, hcap]
end LocallyRamsey
end

-- LocallyRamsey.Lower.InitialSampling
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V : Type*} [DecidableEq V]
open Classical
theorem uniform_vertex_event (A : Finset V) (hA : A.Nonempty) (p : V → Prop)
    [DecidablePred p] :
    letI : Nonempty ↥A := hA.to_subtype
    (FiniteLaw.uniform ↥A).event (fun x => p x.val) =
      ((A.filter p).card : ℝ) / A.card := by
  classical
  let _ : Nonempty ↥A := hA.to_subtype
  rw [FiniteLaw.uniform_event]
  simp only [Fintype.card_coe]
  congr 2
  let B : Finset ↥A := Finset.univ.filter (fun x => p x.val)
  have heq : B.image Subtype.val = A.filter p := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨y.property, (Finset.mem_filter.mp hy).2⟩
    · intro hx
      obtain ⟨hxA, hxp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨⟨x, hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp⟩, rfl⟩
  exact (Finset.card_image_of_injective B Subtype.val_injective).symm.trans
    (congrArg Finset.card heq)
theorem initial_record_from_good_draws {G : SimpleGraph V} (U W : Finset V)
    (hU : U.Nonempty) (hWU : W ⊆ U)
    {m s l K b r M cap limit : ℕ} (hr : 0 < r)
    (L : Fin m → ↥U) (P : Fin l → Finset V)
    (clique : Fin l → Fin K → Finset V)
    (hP : ∀ j, P j ⊆ W)
    (hPcard : ∀ j, (P j).card = K * b)
    (hCl : ∀ j k, G.IsClique (clique j k : Set V))
    (hCover : ∀ j, P j ⊆ Finset.univ.biUnion (clique j))
    (hDisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hLarge : M ≤ l * (K * b))
    (hRamsey : ∀ A : Finset V, A ⊆ U → M ≤ A.card →
      ∃ Q : Finset V, Q ⊆ A ∧ Q.card = r ∧ Gᶜ.IsClique (Q : Set V))
    (hDeg : ∀ (j : Fin m),
      (∑ a : Fin l, ((Finset.univ : Finset (Fin K)).filter
        (fun k => ∃ x ∈ clique a k, Gᶜ.Adj (L j).val x)).card) ≤ cap)
    (hCollision : (s : ℝ) ^ 2 * ((K : ℝ) / r) ≤ 1 / 2)
    (hSmall : (m : ℝ) * ((cap : ℝ) / r) ^ s < ((limit : ℝ) / U.card) * m / 4)
    (hList : letI : Nonempty ↥U := hU.to_subtype
      ∀ (f : Fin s → Fin l) (v : Fin s → V), Function.Injective f →
        (∀ k, v k ∈ P (f k)) →
        ((limit : ℝ) / U.card) ≤ (FiniteLaw.uniform ↥U).event
          (fun y => ∀ k, Gᶜ.Adj y.val (v k)) →
        ((limit : ℝ) / U.card) * m / 2 ≤
          listCommonCount (fun (y : ↥U) x => Gᶜ.Adj y.val x) L v) :
    ∃ (Q : Finset V) (f : Fin s → Fin l) (v : Fin s → V),
      Q ⊆ W ∧ Q ⊆ Finset.univ.biUnion P ∧ Gᶜ.IsClique (Q : Set V) ∧
      r ≤ Q.card ∧ (∀ j, v j ∈ Q ∧ v j ∈ P (f j)) ∧
      (commonNeighborsIn Gᶜ W (Finset.univ.image v)).card ≤ limit := by
  let A := Finset.univ.biUnion P
  have hAW : A ⊆ W := by
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact hP j hj
  have hCard : A.card = l * (K * b) := by
    rw [Finset.card_biUnion (fun a _ b _ h => hDisj h)]
    simp [hPcard]
  obtain ⟨Q, hQA, hQcard, hQcl⟩ := hRamsey A (hAW.trans hWU) (hCard ▸ hLarge)
  obtain ⟨assign, hAssign, _, hCount⟩ :=
    exists_assignment_in_disjoint_draws G P hDisj clique hCl hCover hQcl hQA
  have hQ : Q.Nonempty := Finset.card_pos.mp (hQcard ▸ hr)
  let _ : Nonempty ↥Q := hQ.to_subtype
  let _ : Nonempty ↥U := hU.to_subtype
  let H (y : ↥U) (x : V) := Gᶜ.Adj y.val x
  have hAssignCap (x : ↥Q) : (FiniteLaw.uniform ↥Q).event (fun y => assign x = assign y) ≤
      (K : ℝ) / r := by
    rw [FiniteLaw.uniform_event, Fintype.card_coe, hQcard]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h : (Finset.univ.filter (fun y : ↥Q => assign x = assign y)).card =
        (Finset.univ.filter (fun y : ↥Q => assign y = assign x)).card := by
      congr 1
      ext y
      simp [eq_comm]
    rw [h]
    exact_mod_cast (hCount (assign x)).trans_eq (Fintype.card_fin K)
  have hDegQ (j : Fin m) : (FiniteLaw.uniform ↥Q).event (fun x => H (L j) x.val) ≤
      (cap : ℝ) / r := by
    rw [uniform_vertex_event Q hQ, hQcard]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    let tests (i : Fin l) := (Finset.univ : Finset (Fin K)).filter
      (fun k => ∃ x ∈ clique i k, Gᶜ.Adj (L j).val x)
    let nbr := Q.filter (H (L j))
    have hcover : nbr ⊆ Finset.univ.biUnion (fun i => (tests i).biUnion (clique i)) := by
      intro x hx
      obtain ⟨hxQ, hAdj⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hQA hxQ)
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (hCover i hi)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hk, hAdj⟩, hk⟩⟩
    have hcover' : nbr ⊆ Finset.univ.biUnion (fun i => (tests i).biUnion
        (fun k => nbr ∩ clique i k)) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (hcover hx)
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hxi
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr
        ⟨k, hk, Finset.mem_inter.mpr ⟨hx, hxk⟩⟩⟩
    have hSubcl : Gᶜ.IsClique (nbr : Set V) := fun x hx y hy hxy =>
      hQcl (Finset.filter_subset _ _ hx) (Finset.filter_subset _ _ hy) hxy
    have ht (i : Fin l) : ((tests i).biUnion (fun k => nbr ∩ clique i k)).card ≤ (tests i).card := by
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _k ∈ tests i, (1 : ℕ) :=
          Finset.sum_le_sum (fun k _ => by
            rw [Finset.inter_comm]
            exact card_inter_le_one_of_cliques (hCl i k) hSubcl)
        _ = _ := by simp
    have hCardN : nbr.card ≤ cap := ((Finset.card_le_card hcover').trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ht i))).trans (hDeg j)
    exact_mod_cast hCardN
  obtain ⟨q, _, hsmall⟩ := exists_small_common_with_distinct_draws
    (FiniteLaw.uniform ↥U) (FiniteLaw.uniform ↥Q) Subtype.val assign H L
    (fun i x => x ∈ P i) hAssign (by positivity) (by positivity) (by positivity)
    hAssignCap hCollision hDegQ hSmall hList
  let v : Fin s → V := fun k => (q k).val
  let R := Finset.univ.image v
  refine ⟨Q, assign ∘ q, v, hQA.trans hAW, hQA, hQcl, hQcard.ge, fun j =>
    ⟨(q j).property, hAssign (q j)⟩, ?_⟩
  change (FiniteLaw.uniform ↥U).event (fun y => ∀ k, Gᶜ.Adj y.val (v k)) < _ at hsmall
  rw [uniform_vertex_event U hU (fun y : V => ∀ k, Gᶜ.Adj y (v k))] at hsmall
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hlt := (div_lt_div_iff_of_pos_right hUpos).mp hsmall
  have hsub : commonNeighborsIn Gᶜ W R ⊆ U.filter (fun y => ∀ k, Gᶜ.Adj (v k) y) := by
    intro y hy
    obtain ⟨hyW, hyR⟩ := mem_commonNeighborsIn.mp hy
    exact Finset.mem_filter.mpr ⟨hWU hyW, fun k =>
      hyR (v k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)⟩
  have heq : (U.filter (fun y => ∀ k, Gᶜ.Adj (v k) y)) =
      U.filter (fun y => ∀ k, Gᶜ.Adj y (v k)) := by
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, fun k => (h.2 k).symm⟩,
      fun h => ⟨h.1, fun k => (h.2 k).symm⟩⟩
  rw [heq] at hsub
  have hle : (commonNeighborsIn Gᶜ W R).card ≤
      (U.filter (fun y => ∀ k, Gᶜ.Adj y (v k))).card := Finset.card_le_card hsub
  have hlt' : (U.filter (fun y => ∀ k, Gᶜ.Adj y (v k))).card < limit := by
    change (((U.filter (fun y => ∀ k, Gᶜ.Adj y (v k))).card : ℕ) : ℝ) < limit at hlt
    exact_mod_cast hlt
  exact hle.trans hlt'.le
theorem card_homogeneous_cliques_hit {K b : ℕ} (C : Fin K → Finset V)
    (hCard : ∀ k, (C k).card = b) (hDisj : Pairwise fun i j => Disjoint (C i) (C j))
    (test : V → Prop) [DecidablePred test]
    (hSame : ∀ k x y, x ∈ C k → y ∈ C k → (test x ↔ test y)) :
    ((Finset.univ.biUnion C).filter test).card =
      ((Finset.univ : Finset (Fin K)).filter (fun k => ∃ x ∈ C k, test x)).card * b := by
  let hit := (Finset.univ : Finset (Fin K)).filter (fun k => ∃ x ∈ C k, test x)
  have heq : (Finset.univ.biUnion C).filter test = hit.biUnion C := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_biUnion.mpr ⟨k,
        Finset.mem_filter.mpr ⟨hk, x, hxk, (Finset.mem_filter.mp hx).2⟩, hxk⟩
    · intro hx
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y, hyk, hy⟩ := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hxk⟩,
        (hSame k y x hyk hxk).mp hy⟩
  rw [heq, Finset.card_biUnion (fun _ _ _ _ h => hDisj h)]
  simp only [hCard, Finset.sum_const, Nat.nsmul_eq_mul]
  congr 2
theorem event_many_cliques_hit_le {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    {K b l cap : ℕ} (hK : 0 < K) (hb : 0 < b)
    (C : Ω → Fin K → Finset V) (hCard : ∀ ω k, (C ω k).card = b)
    (hDisj : ∀ ω, Pairwise fun i j => Disjoint (C ω i) (C ω j))
    (test : V → Prop) [DecidablePred test]
    (hSame : ∀ ω k x y, x ∈ C ω k → y ∈ C ω k → (test x ↔ test y))
    (N : Finset V) (hN : ∀ ω x, x ∈ Finset.univ.biUnion (C ω) → test x → x ∈ N)
    {p : ℝ} (hMarginal : ∀ x ∈ N,
      μ.event (fun ω => x ∈ Finset.univ.biUnion (C ω)) ≤ p) :
    (FiniteLaw.product (fun _ : Fin l => μ)).event (fun ω =>
      cap < ∑ i : Fin l, ((Finset.univ : Finset (Fin K)).filter
        (fun k => ∃ x ∈ C (ω i) k, test x)).card) ≤
      Real.exp ((l : ℝ) * (N.card * p / (b * K)) - Real.log 2 * (cap / K)) := by
  classical
  let P (ω : Ω) := Finset.univ.biUnion (C ω)
  let count (ω : Ω) := ((Finset.univ : Finset (Fin K)).filter
    (fun k => ∃ x ∈ C ω k, test x)).card
  let X (ω : Ω) : ℝ := (count ω : ℝ) / K
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hBr : (0 : ℝ) < b := by exact_mod_cast hb
  have hRange (ω : Ω) : X ω ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp [X]; positivity, (div_le_one hKr).mpr ?_⟩
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp : (Finset.univ : Finset (Fin K)).card = K)
  have hpoint (ω : Ω) :
      X ω ≤ (∑ x ∈ N, if x ∈ P ω then (1 : ℝ) else 0) / (b * K) := by
    have hcount : ((P ω).filter test).card = count ω * b :=
      card_homogeneous_cliques_hit (C ω) (hCard ω) (hDisj ω) test (hSame ω)
    have hsub : (P ω).filter test ⊆ N.filter (fun x => x ∈ P ω) := by
      intro x hx
      obtain ⟨hxP, hxTest⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hN ω x hxP hxTest, hxP⟩
    have hcard := Finset.card_le_card hsub
    rw [hcount] at hcard
    have hcard' : (count ω : ℝ) * b ≤ ((N.filter (fun x => x ∈ P ω)).card : ℝ) := by exact_mod_cast hcard
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, X]
    rw [div_le_div_iff₀ hKr (mul_pos hBr hKr)]
    have := mul_le_mul_of_nonneg_right hcard' hKr.le
    convert this using 1
    ring
  have hMean : μ.mean X ≤ N.card * p / (b * K) := by
    refine (μ.mean_mono hpoint).trans ?_
    simp_rw [div_eq_inv_mul]
    rw [μ.mean_mul_const, μ.mean_sum]
    simp_rw [μ.mean_indicator]
    gcongr
    calc
      ∑ x ∈ N, μ.event (fun ω => x ∈ P ω) ≤ ∑ _x ∈ N, p := Finset.sum_le_sum hMarginal
      _ = N.card * p := by simp
  let ν := FiniteLaw.product (fun _ : Fin l => μ)
  refine (ν.event_mono (Q := fun ω => (cap : ℝ) / K ≤ ∑ i, X (ω i)) ?_).trans ?_
  · intro ω hw
    have hcast : (cap : ℝ) ≤ ∑ i, (count (ω i) : ℝ) := by exact_mod_cast (Nat.le_of_lt hw)
    simpa only [X, Finset.sum_div] using div_le_div_of_nonneg_right hcast hKr.le
  · refine (FiniteLaw.prob_sum_ge_le (fun _ : Fin l => μ) (fun _ => X)
      (fun _ => hRange) (Real.log_pos (by norm_num : 1 < (2 : ℝ))) (cap / K)).trans ?_
    rw [Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    exact mul_le_mul_of_nonneg_left hMean (Nat.cast_nonneg l)
theorem exists_fixed_list_for_random_unions [Fintype V] {Ω : Type*} [Fintype Ω]
    (G : SimpleGraph V) (U : Finset V) (hU : U.Nonempty)
    {m s l K b r M cap limit : ℕ} (hK : 0 < K) (hb : 0 < b) (hr : 0 < r)
    (W : (Fin m → ↥U) → Finset V) (hW : ∀ L, W L ⊆ U)
    (C : (Fin m → ↥U) → Ω → Fin K → Finset V)
    (hC : ∀ L ω k, C L ω k ⊆ W L)
    (hClique : ∀ L ω k, G.IsClique (C L ω k : Set V))
    (hCard : ∀ L ω k, (C L ω k).card = b)
    (hDisj : ∀ L ω, Pairwise fun i j => Disjoint (C L ω i) (C L ω j))
    (hSame : ∀ L ω k j x y, x ∈ C L ω k → y ∈ C L ω k →
      (Gᶜ.Adj (L j).val x ↔ Gᶜ.Adj (L j).val y))
    (hRamsey : ∀ A : Finset V, A ⊆ U → M ≤ A.card →
      ∃ Q : Finset V, Q ⊆ A ∧ Q.card = r ∧ Gᶜ.IsClique (Q : Set V))
    (hLarge : M ≤ l * (K * b))
    (hCollision : (s : ℝ) ^ 2 * ((K : ℝ) / r) ≤ 1 / 2)
    (hSmall : (m : ℝ) * ((cap : ℝ) / r) ^ s < ((limit : ℝ) / U.card) * m / 4)
    {p δ a : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hDeg : ∀ y ∈ U, ((U.filter (Gᶜ.Adj y)).card : ℝ) ≤ δ)
    (herr :
      ((l * (K * b) : ℕ) : ℝ) ^ s *
          Real.exp ((l : ℝ) * a - Real.log 2 * (((r : ℝ) - s * K) / K)) +
        ((l : ℝ) ^ 2 * ((K * b : ℕ) * p) +
        m * Real.exp ((l : ℝ) * (δ * p / (b * K)) - Real.log 2 * (cap / K)) +
        Real.exp (-(((limit : ℝ) / U.card) * m) / 8) * ((l : ℝ) * (U.card * p)) ^ s) < 1) :
    ∃ L, ∀ μ : FiniteLaw Ω,
      (∀ x : V, μ.event (fun ω => x ∈ Finset.univ.biUnion (C L ω)) ≤ p) →
      ∃ S : Finset V, S ⊆ W L ∧ S.card ≤ limit ∧
        (K : ℝ) * a ≤ μ.mean (fun ω =>
          (independenceOrder G (S ∩ Finset.univ.biUnion (C L ω)) : ℝ)) := by
  let _ : Nonempty ↥U := hU.to_subtype
  let H (y : ↥U) (x : V) := Gᶜ.Adj y.val x
  let P (L : Fin m → ↥U) (ω : Ω) := Finset.univ.biUnion (C L ω)
  let μL := FiniteLaw.product (fun _ : Fin m => FiniteLaw.uniform ↥U)
  have hPU (L : Fin m → ↥U) (ω : Ω) : P L ω ⊆ W L := by
    intro x hx
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
    exact hC L ω k hk
  have hPcard (L : Fin m → ↥U) (ω : Ω) : (P L ω).card = K * b := by
    rw [Finset.card_biUnion (fun i _ j _ h => hDisj L ω h)]
    simp [hCard]
  have hOrder (L : Fin m → ↥U) (ω : Ω) : independenceOrder G (P L ω) ≤ K := by
    obtain ⟨Q, hQP, hQ⟩ := exists_independenceOrder G (P L ω)
    rw [← hQ.card_eq]
    exact (card_independent_le_clique_cover Finset.univ (C L ω)
      (fun k _ => hClique L ω k) Q hQ.isClique hQP).trans_eq (by simp)
  let enum (L : Fin m → ↥U) (ω : Ω) (j : Fin (K * b)) : V :=
    (Finset.equivFinOfCardEq (hPcard L ω)).symm j
  have hEnum (L : Fin m → ↥U) (ω : Ω) (x : V) (hx : x ∈ P L ω) :
      ∃ j, enum L ω j = x := by
    exact ⟨Finset.equivFinOfCardEq (hPcard L ω) ⟨x, hx⟩,
      congrArg Subtype.val ((Finset.equivFinOfCardEq (hPcard L ω)).symm_apply_apply _)⟩
  refine exists_list_recovering_against_all_laws G μL P W (l := l) (s := s) (r := r)
    hK ha enum hEnum hOrder
    (fun L μ => ∀ x, μ.event (fun ω => x ∈ P L ω) ≤ p) ?_
  intro ν hν
  let full := μL.staged (fun L => FiniteLaw.product (fun _ : Fin l => ν L))
  let tooMany (L : Fin m → ↥U) (j : Fin m) (ω : Fin l → Ω) := cap <
    ∑ i : Fin l, ((Finset.univ : Finset (Fin K)).filter
      (fun k => ∃ x ∈ C L (ω i) k, H (L j) x)).card
  let sharing (z : (Fin m → ↥U) × (Fin l → Ω)) :=
    ∃ i j, i ≠ j ∧ ¬ Disjoint (P z.1 (z.2 i)) (P z.1 (z.2 j))
  let badDegree (z : (Fin m → ↥U) × (Fin l → Ω)) := ∃ j, tooMany z.1 j z.2
  let d := (limit : ℝ) / U.card
  let badList (z : (Fin m → ↥U) × (Fin l → Ω)) :=
    ∃ (f : Fin s → Fin l) (v : Fin s → V), Function.Injective f ∧
      (d ≤ (FiniteLaw.uniform ↥U).event (fun y => ∀ k, H y (v k)) ∧
        listCommonCount H z.1 v < d * m / 2) ∧
      ∀ k, v k ∈ P z.1 (z.2 (f k))
  have hSharing : full.event sharing ≤ (l : ℝ) ^ 2 * ((K * b : ℕ) * p) := by
    rw [FiniteLaw.staged_event]
    refine (μL.mean_mono (Y := fun _ => _ ) ?_).trans_eq (μL.mean_const _)
    intro L
    exact event_intersecting_draws_le (ν L) (P L) l _ hp (fun ω => (hPcard L ω).le) (hν L)
  have hD : full.event badDegree ≤
      m * Real.exp ((l : ℝ) * (δ * p / (b * K)) - Real.log 2 * (cap / K)) := by
    rw [FiniteLaw.staged_event]
    refine (μL.mean_mono (Y := fun _ => _) ?_).trans_eq (μL.mean_const _)
    intro L
    let νL := FiniteLaw.product (fun _ : Fin l => ν L)
    refine (νL.event_exists_le_sum (tooMany L)).trans ?_
    calc
      _ ≤ ∑ _j : Fin m, Real.exp ((l : ℝ) * (δ * p / (b * K)) - Real.log 2 * (cap / K)) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        let N := U.filter (H (L j))
        refine (event_many_cliques_hit_le (ν L) hK hb (C L) (hCard L) (hDisj L)
          (H (L j)) (fun ω k x y hx hy => hSame L ω k j x y hx hy) N
          (fun ω x hx hn => Finset.mem_filter.mpr ⟨hW L (hPU L ω hx), hn⟩)
          (fun x _ => hν L x)).trans ?_
        apply Real.exp_le_exp.mpr
        gcongr
        exact hDeg (L j).val (L j).property
      _ = _ := by simp
  have hList : full.event badList ≤
      Real.exp (-(d * m) / 8) * ((l : ℝ) * (U.card * p)) ^ s := by
    let a (_ : Fin l) (x : V) : ℝ := if x ∈ U then p else 0
    have ha0 (i : Fin l) (x : V) : 0 ≤ a i x := by
      by_cases h : x ∈ U <;> simp [a, h, hp]
    have hMarginal (L : Fin m → ↥U) (i : Fin l) (x : V) :
        (ν L).event (fun ω => x ∈ P L ω) ≤ a i x := by
      by_cases hx : x ∈ U
      · simpa only [a, hx, ite_true] using hν L x
      · have hp' : ∀ ω, x ∉ P L ω := fun ω hxP => hx (hW L (hPU L ω hxP))
        simp only [← (ν L).mean_indicator, hp', ite_false, (ν L).mean_const, a, hx, le_refl]
    have hs (i : Fin l) : ∑ x : V, a i x = U.card * p := by
      simp only [a, ← Finset.sum_filter]
      have heq : Finset.univ.filter (fun x => x ∈ U) = U := by ext; simp
      rw [heq]
      simp
    refine (FiniteLaw.staged_event_exists_injective_inclusions_le μL
      (fun L _ => ν L) (fun L _ ω x => x ∈ P L ω) a hMarginal ha0 s
      (fun v L => d ≤ (FiniteLaw.uniform ↥U).event (fun y => ∀ k, H y (v k)) ∧
        listCommonCount H L v < d * m / 2) (Real.exp_pos (-(d * m) / 8)).le ?_).trans_eq ?_
    · exact initial_list_tuple_tail (FiniteLaw.uniform ↥U) H d
    · simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let successful := fun (L : Fin m → ↥U) (ω : Fin l → Ω) =>
    ¬ (sharing (L, ω) ∨ badDegree (L, ω) ∨ badList (L, ω))
  refine ⟨successful, ?_, ?_⟩
  · change _ < full.event (fun z => ¬ (sharing z ∨ badDegree z ∨ badList z))
    rw [full.event_not]
    have h := (full.event_union_le sharing (fun z => badDegree z ∨ badList z)).trans
      (add_le_add hSharing ((full.event_union_le badDegree badList).trans (add_le_add hD hList)))
    dsimp [d] at h
    linarith only [h, herr]
  · intro L ω hw
    have hw' : ¬ (sharing (L, ω) ∨ badDegree (L, ω) ∨ badList (L, ω)) := hw
    refine initial_record_from_good_draws U (W L) hU (hW L) hr L (fun i => P L (ω i))
      (fun i => C L (ω i)) (fun i => hPU L (ω i)) (fun i => hPcard L (ω i))
      (fun i k => hClique L (ω i) k) (fun _ => Finset.Subset.refl _)
      (fun i j hne => by_contra fun h => hw' (Or.inl ⟨i, j, hne, h⟩))
      hLarge hRamsey (fun j => le_of_not_gt (fun h => hw' (Or.inr (Or.inl ⟨j, h⟩))))
      hCollision hSmall ?_
    intro f v hf hv hd
    exact le_of_not_gt (fun h => hw' (Or.inr (Or.inr ⟨f, v, hf, ⟨hd, h⟩, hv⟩)))
end LocallyRamsey
end

-- LocallyRamsey.Lower.Minimax
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
private theorem positive_part_sq_step (x y : ℝ) :
    max (x + y) 0 ^ 2 ≤ (max x 0) ^ 2 + 2 * max x 0 * y + y ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    by_cases hxy : 0 ≤ x + y
    · rw [max_eq_left hxy]
      ring_nf
      rfl
    · rw [max_eq_right (le_of_not_ge hxy)]
      nlinarith only [sq_nonneg (x + y)]
  · rw [max_eq_right (le_of_not_ge hx)]
    by_cases hxy : 0 ≤ x + y
    · rw [max_eq_left hxy]
      have hpow := pow_le_pow_left₀ hxy (show x + y ≤ y by linarith) 2
      simpa using hpow
    · rw [max_eq_right (le_of_not_ge hxy)]
      simpa using sq_nonneg y
theorem exists_mixed_response {I : Type*} [Fintype I] {X : Set (I → ℝ)}
    (hX : IsCompact X) (hXnonempty : X.Nonempty) (hXconvex : Convex ℝ X)
    (d : ℝ) (hcoords : ∀ z ∈ X, ∃ i, d < z i) :
    ∃ μ : FiniteLaw I, ∀ z ∈ X, d < μ.mean z := by
  let F := fun z : I → ℝ => ∑ i, (max (z i - d) 0) ^ 2
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  obtain ⟨v, hv, hmin⟩ := hX.exists_isMinOn hXnonempty hF.continuousOn
  let w := fun i => max (v i - d) 0
  let W := ∑ i, w i
  have hw (i : I) : 0 ≤ w i := le_max_right _ _
  obtain ⟨k, hk⟩ := hcoords v hv
  have hwk : 0 < w k := (sub_pos.mpr hk).trans_le (le_max_left _ _)
  have hW : 0 < W := hwk.trans_le (Finset.single_le_sum
    (fun i _ => hw i) (Finset.mem_univ k))
  let μ : FiniteLaw I := {
    prob := fun i => w i / W
    nonneg := fun i => div_nonneg (hw i) hW.le
    total := by simp only [← Finset.sum_div, show (∑ i, w i) = W from rfl, div_self hW.ne']
  }
  have hdir (z : I → ℝ) (hz : z ∈ X) : 0 ≤ ∑ i, w i * (z i - v i) := by
    let L := ∑ i, w i * (z i - v i)
    let Q := ∑ i, (z i - v i) ^ 2
    change 0 ≤ L
    by_contra! hL
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
    let t := min 1 (-L / (Q + 1))
    have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hL) (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htQ : t * (Q + 1) ≤ -L := (le_div_iff₀ (by linarith : 0 < Q + 1)).mp (min_le_right _ _)
    let y := (1 - t) • v + t • z
    have hy : y ∈ X := hXconvex hv hz (sub_nonneg.mpr ht1) ht.le (by ring)
    have hstep : F y ≤ F v + 2 * t * L + t ^ 2 * Q := by
      have hi (i : I) : y i - d = (v i - d) + t * (z i - v i) := by
        change (1 - t) * v i + t * z i - d = _
        ring
      calc
        _ ≤ ∑ i, (w i ^ 2 + 2 * t * (w i * (z i - v i)) + t ^ 2 * (z i - v i) ^ 2) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [hi]
          convert positive_part_sq_step (v i - d) (t * (z i - v i)) using 1
          dsimp [w]
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F, w, L, Q]
    have hpress : 2 * L + t * Q < 0 := by nlinarith only [htQ, ht, hL]
    have hstrict : 2 * t * L + t ^ 2 * Q < 0 := by
      nlinarith only [mul_neg_of_pos_of_neg ht hpress]
    exact (not_lt_of_ge (hmin hy)) (hstep.trans_lt (by linarith))
  refine ⟨μ, fun z hz => ?_⟩
  have hpos : 0 < ∑ i, w i * (v i - d) := by
    have hs (i : I) : 0 ≤ w i * (v i - d) := by
      by_cases hi : 0 ≤ v i - d
      · exact mul_nonneg (hw i) hi
      · simp [w, max_eq_right (le_of_not_ge hi)]
    exact (mul_pos hwk (sub_pos.mpr hk)).trans_le (Finset.single_le_sum
      (fun i _ => hs i) (Finset.mem_univ k))
  have hsum : 0 < ∑ i, w i * (z i - d) := by
    have heq : (∑ i, w i * (z i - d)) = (∑ i, w i * (v i - d)) + ∑ i, w i * (z i - v i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [heq]
    exact add_pos_of_pos_of_nonneg hpos (hdir z hz)
  have hweighted : 0 < μ.mean (fun i => z i - d) := by
    change 0 < ∑ i, w i / W * (z i - d)
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_pos hsum hW
  change 0 < μ.mean (fun i => z i + -d) at hweighted
  rw [μ.mean_add, μ.mean_const] at hweighted
  linarith
theorem exists_common_response {I J V : Type*} [Fintype I] [Fintype J]
    (contains : V → J → Prop) [∀ x, DecidablePred (contains x)]
    (cap : V → ℝ) (payoff : I → J → ℝ) (d : ℝ)
    (hallowed : ∃ ν : FiniteLaw J, ∀ x, ν.event (contains x) ≤ cap x)
    (hresp : ∀ ν : FiniteLaw J, (∀ x, ν.event (contains x) ≤ cap x) →
      ∃ i, d < ν.mean (payoff i)) :
    ∃ μ : FiniteLaw I, ∀ ν : FiniteLaw J, (∀ x, ν.event (contains x) ≤ cap x) →
      d < μ.mean (fun i => ν.mean (payoff i)) := by
  let marginal (x : V) (p : J → ℝ) := ∑ j, p j * (if contains x j then (1 : ℝ) else 0)
  let D := stdSimplex ℝ J ∩ {p : J → ℝ | ∀ x, marginal x p ≤ cap x}
  let eval : (J → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun p i => ∑ j, p j * payoff i j
      map_add' := by
        intro p q
        ext i
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro t p
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hconv : Convex ℝ D := by
    refine (convex_stdSimplex ℝ J).inter ?_
    intro p hp q hq a b ha hb hab x
    change marginal x (a • p + b • q) ≤ cap x
    have heq : marginal x (a • p + b • q) = a * marginal x p + b * marginal x q := by
      simp only [marginal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        (add_mul), Finset.sum_add_distrib, mul_assoc]
    rw [heq]
    have hBound := add_le_add (mul_le_mul_of_nonneg_left (hp x) ha)
      (mul_le_mul_of_nonneg_left (hq x) hb)
    rwa [← add_mul, hab, one_mul] at hBound
  have hcomp : IsCompact D := by
    apply (isCompact_stdSimplex ℝ J).inter_right
    rw [show {p : J → ℝ | ∀ x, marginal x p ≤ cap x} =
      ⋂ x, {p : J → ℝ | marginal x p ≤ cap x} by ext p; simp]
    apply isClosed_iInter
    intro x
    exact isClosed_le (by unfold marginal; fun_prop) continuous_const
  have hmem (ν : FiniteLaw J) (hν : ∀ x, ν.event (contains x) ≤ cap x) : ν.prob ∈ D := by
    refine ⟨⟨ν.nonneg, ν.total⟩, fun x => ?_⟩
    change ν.mean (fun j => if contains x j then 1 else 0) ≤ cap x
    rw [ν.mean_indicator]
    exact hν x
  have hcont : Continuous eval := by
    change Continuous (fun p : J → ℝ => fun i => ∑ j, p j * payoff i j)
    fun_prop
  obtain ⟨ν₀, hν₀⟩ := hallowed
  have hnonempty : D.Nonempty := ⟨ν₀.prob, hmem ν₀ hν₀⟩
  have hcoords (z : I → ℝ) (hz : z ∈ eval '' D) : ∃ i, d < z i := by
    obtain ⟨p, hp, rfl⟩ := hz
    have hpSimplex : p ∈ stdSimplex ℝ J := hp.1
    let ν : FiniteLaw J := ⟨p, hpSimplex.1, hpSimplex.2⟩
    have hν (x : V) : ν.event (contains x) ≤ cap x := by
      rw [← ν.mean_indicator]
      exact hp.2 x
    exact hresp ν hν
  obtain ⟨μ, hμ⟩ := exists_mixed_response (hcomp.image hcont)
    (hnonempty.image eval) (hconv.linear_image eval) d hcoords
  exact ⟨μ, fun ν hν => hμ (eval ν.prob) ⟨ν.prob, hmem ν hν, rfl⟩⟩
end LocallyRamsey
end

-- LocallyRamsey.Lower.InitialRule
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey
namespace FiniteLaw
variable {I J : Type*} [Fintype I] [Fintype J]
noncomputable def map (μ : FiniteLaw I) (f : I → J) : FiniteLaw J where
  prob y := ∑ i, if f i = y then μ.prob i else 0
  nonneg y := Finset.sum_nonneg (fun i _ => by split <;> first | exact μ.nonneg i | rfl)
  total := by
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, μ.total]
theorem mean_map (μ : FiniteLaw I) (f : I → J) (X : J → ℝ) :
    (μ.map f).mean X = μ.mean (X ∘ f) := by
  simp only [mean, map, Finset.sum_mul, ite_mul, zero_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]
theorem event_map (μ : FiniteLaw I) (f : I → J) (E : J → Prop) :
    (μ.map f).event E = μ.event (E ∘ f) := by
  rw [← (μ.map f).mean_indicator, μ.mean_map, ← μ.mean_indicator]
  rfl
theorem mean_mean_comm (μ : FiniteLaw I) (ν : FiniteLaw J) (X : I → J → ℝ) :
    μ.mean (fun i => ν.mean (X i)) = ν.mean (fun j => μ.mean (fun i => X i j)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm]
end FiniteLaw
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem exists_initial_sample_on_large_set
    (G : SimpleGraph V) (W : Finset V) (hW : W.Nonempty) {B limit : ℕ} (hB : 0 < B)
    (test : Finset V → Prop) [DecidablePred test] (d : ℝ) (hd : 0 < d) {p : ℝ} (hp : 0 < p)
    (hbudget : (limit : ℝ) ≤ p * W.card / 4)
    (hAllowed : ∃ ν : FiniteLaw {P : Finset V // P ⊆ W ∧ P.card = B ∧ test P},
      ∀ x : V, ν.event (fun P => x ∈ P.val) ≤ 4 * (B : ℝ) / W.card)
    (hResponse : ∀ ν : FiniteLaw {P : Finset V // P ⊆ W ∧ P.card = B ∧ test P},
      (∀ x : V, ν.event (fun P => x ∈ P.val) ≤ 4 * (B : ℝ) / W.card) →
      ∃ S : Finset V, S ⊆ W ∧ S.card ≤ limit ∧
        2 * d ≤ ν.mean (fun P => (independenceOrder G (S ∩ P.val) : ℝ))) :
    ∃ (W' : Finset V) (μ : FiniteLaw {S : Finset V // S ⊆ W ∧ S.card ≤ limit}),
      let sample := fun S => S.val ∩ W'
      W' ⊆ W ∧ (W.card : ℝ) / 2 ≤ W'.card ∧
      (∀ x ∈ W', μ.event (fun S => x ∈ sample S) ≤ p) ∧
      ∀ P : Finset V, P ⊆ W' → P.card = B → test P →
        d ≤ μ.mean (fun S => (independenceOrder G (sample S ∩ P) : ℝ)) := by
  let T := {P : Finset V // P ⊆ W ∧ P.card = B ∧ test P}
  let A := {S : Finset V // S ⊆ W ∧ S.card ≤ limit}
  let gain (S : A) (P : T) := (independenceOrder G (S.val ∩ P.val) : ℝ)
  obtain ⟨μ, hmu⟩ := exists_common_response (fun (x : V) (P : T) => x ∈ P.val)
    (fun _ => 4 * (B : ℝ) / W.card) gain d hAllowed (by
      intro ν hν
      obtain ⟨S, hSW, hlim, hS⟩ := hResponse ν hν
      exact ⟨⟨S, hSW, hlim⟩, (by linarith only [hd] : d < 2 * d).trans_le hS⟩)
  let payoff (P : Finset V) := μ.mean (fun S => (independenceOrder G (S.val ∩ P) : ℝ))
  obtain ⟨W₁, hW₁, hLarge, hpay⟩ := remove_bad_tests W hW hB test payoff d (by
    intro I _ ν value hValue hcap
    let f (i : I) : T := ⟨value i, hValue i⟩
    have hcap' (x : V) : (ν.map f).event (fun P => x ∈ P.val) ≤ 4 * (B : ℝ) / W.card := by
      rw [ν.event_map]
      exact hcap x
    have h := (hmu (ν.map f) hcap').le
    rwa [μ.mean_mean_comm, ν.mean_map] at h)
  let bad := W.filter (fun x => p < μ.event (fun S => x ∈ S.val))
  have hb : (bad.card : ℝ) * p ≤ ∑ x ∈ bad, μ.event (fun S => x ∈ S.val) := by
    calc
      _ = ∑ _x ∈ bad, p := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.le)
  have hsum : (∑ x ∈ bad, μ.event (fun S => x ∈ S.val)) ≤ (limit : ℝ) := by
    simp_rw [← μ.mean_indicator]
    rw [← μ.mean_sum, ← μ.mean_const (limit : ℝ)]
    apply μ.mean_mono
    intro S
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (bad.filter (fun x => x ∈ S.val)) ⊆ S.val :=
      fun x hx => (Finset.mem_filter.mp hx).2
    exact_mod_cast (Finset.card_le_card hsub).trans S.property.2
  have hbad : (bad.card : ℝ) ≤ (W.card : ℝ) / 4 := by
    apply (mul_le_mul_iff_of_pos_right hp).mp
    exact (hb.trans hsum).trans (by linarith only [hbudget])
  let W' := W₁ \ bad
  refine ⟨W', μ, Finset.sdiff_subset.trans hW₁, ?_, ?_, ?_⟩
  · have hcard : (W'.card : ℝ) + (W₁ ∩ bad).card = W₁.card := by
      exact_mod_cast Finset.card_sdiff_add_card_inter W₁ bad
    have hc : ((W₁ ∩ bad).card : ℝ) ≤ bad.card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right (s := W₁ ∩ bad)
    linarith only [hcard, hc, hbad, hLarge]
  · intro x hx
    have hn := (Finset.mem_sdiff.mp hx).2
    have hxW := hW₁ (Finset.sdiff_subset hx)
    have h : μ.event (fun S : A => x ∈ S.val) ≤ p :=
      le_of_not_gt (fun ht => hn (Finset.mem_filter.mpr ⟨hxW, ht⟩))
    exact (μ.event_mono (fun _ h => (Finset.mem_inter.mp h).1)).trans h
  · intro P hP hcard htest
    have heq (S : A) : S.val ∩ W' ∩ P = S.val ∩ P := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hP]
    simp_rw [heq]
    exact hpay P (hP.trans Finset.sdiff_subset) hcard htest
theorem exists_capped_law_of_packed_unions (W : Finset V) (hW : W.Nonempty) {K b : ℕ}
    (hK : 0 < K) (family : Finset V → Prop)
    (packing : Finset (Finset V))
    (hPack : ∀ P ∈ packing, P ⊆ W ∧ P.card = b ∧ family P)
    (hDisj : (packing : Set (Finset V)).Pairwise Disjoint)
    (hEnough : W.card + 4 * (K * b) ≤ 4 * (packing.card * b))
    (test : Finset V → Prop) [DecidablePred test]
    (hTest : ∀ C : Fin K → Finset V, (∀ j, (C j).card = b ∧ family (C j)) →
      (Pairwise fun i j => Disjoint (C i) (C j)) → test (Finset.univ.biUnion C)) :
    ∃ ν : FiniteLaw {P : Finset V // P ⊆ W ∧ P.card = K * b ∧ test P},
      ∀ x : V, ν.event (fun P => x ∈ P.val) ≤ 4 * ((K * b : ℕ) : ℝ) / W.card := by
  let q := packing.card / K
  have hm : q * K ≤ packing.card := by
    simpa [q, mul_comm] using Nat.div_mul_le_self packing.card K
  have hmod : packing.card % K < K := Nat.mod_lt _ hK
  have hquot : q * K + packing.card % K = packing.card := Nat.div_add_mod' _ _
  have hcoverage : W.card ≤ 4 * (q * (K * b)) := by
    have hmod' := Nat.mul_le_mul_right b hmod.le
    rw [← hquot, Nat.add_mul, Nat.mul_assoc q K b] at hEnough
    omega
  have hq : 0 < q := Nat.pos_of_ne_zero (fun hzero => by
    rw [hzero, zero_mul, mul_zero] at hcoverage
    exact (Nat.not_le_of_lt hW.card_pos) hcoverage)
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let e (i : Fin q) (j : Fin K) : ↥packing :=
    (Finset.equivFinOfCardEq rfl).symm (Fin.castLE hm (finProdFinEquiv (i, j)))
  have he {i i' : Fin q} {j j' : Fin K} (h : e i j = e i' j') : i = i' ∧ j = j' := by
    have h' := finProdFinEquiv.injective (Fin.castLE_injective hm
      ((Finset.equivFinOfCardEq rfl).symm.injective h))
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  let C (i : Fin q) (j : Fin K) := (e i j).val
  let P (i : Fin q) := Finset.univ.biUnion (C i)
  have hCW i j : C i j ⊆ W := (hPack _ (e i j).property).1
  have hCC i j : (C i j).card = b := (hPack _ (e i j).property).2.1
  have hPW i : P i ⊆ W := by
    intro x hx
    obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp hx
    exact hCW i j h
  have hCDis i : Pairwise fun j j' => Disjoint (C i j) (C i j') :=
    fun j j' h => hDisj (e i j).property (e i j').property
      (fun heq => h (he (Subtype.ext heq)).2)
  have hPCard i : (P i).card = K * b := by
    rw [Finset.card_biUnion (fun j _ j' _ h => hCDis i h)]
    simp [hCC]
  let f (i : Fin q) : {P : Finset V // P ⊆ W ∧ P.card = K * b ∧ test P} :=
    ⟨P i, hPW i, hPCard i, hTest (C i) (fun j => ⟨hCC i j, (hPack _ (e i j).property).2.2⟩)
      (hCDis i)⟩
  have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨(FiniteLaw.uniform (Fin q)).map f, fun x => ?_⟩
  rw [FiniteLaw.event_map, FiniteLaw.uniform_event, Fintype.card_fin]
  have hcard : (Finset.univ.filter (fun i => x ∈ P i)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi i' hi'
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hi).2
    obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hi').2
    by_contra hne
    exact (Finset.disjoint_left.mp
      (hDisj (e i j).property (e i' j').property (fun heq => hne (he (Subtype.ext heq)).1))) hj hj'
  calc
    _ ≤ 1 / (q : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hcard) hqpos.le
    _ ≤ _ := by
      rw [div_le_div_iff₀ hqpos hWpos, one_mul]
      have hcast : (W.card : ℝ) ≤ 4 * ((q : ℝ) * ((K * b : ℕ) : ℝ)) := by
        exact_mod_cast hcoverage
      linarith only [hcast]
theorem exists_initial_sample_from_lists (G : SimpleGraph V) (U : Finset V) (hU : U.Nonempty)
    {m s l K b r M cap limit : ℕ} (hK : 0 < K) (hb : 0 < b) (hr : 0 < r)
    (W : (Fin m → ↥U) → Finset V) (hW : ∀ L, W L ⊆ U) (hWne : ∀ L, (W L).Nonempty)
    (family : (Fin m → ↥U) → Finset V → Prop)
    (hClique : ∀ L C, family L C → G.IsClique (C : Set V))
    (hSame : ∀ L C j x y, family L C → x ∈ C → y ∈ C →
      (Gᶜ.Adj (L j).val x ↔ Gᶜ.Adj (L j).val y))
    (hPack : ∀ L, ∃ packing : Finset (Finset V),
      (∀ P ∈ packing, P ⊆ W L ∧ P.card = b ∧ family L P) ∧
      (packing : Set (Finset V)).Pairwise Disjoint ∧
      (W L).card + 4 * (K * b) ≤ 4 * (packing.card * b))
    (hRamsey : ∀ A : Finset V, A ⊆ U → M ≤ A.card →
      ∃ Q : Finset V, Q ⊆ A ∧ Q.card = r ∧ Gᶜ.IsClique (Q : Set V))
    (hLarge : M ≤ l * (K * b))
    (hCollision : (s : ℝ) ^ 2 * ((K : ℝ) / r) ≤ 1 / 2)
    (hSmall : (m : ℝ) * ((cap : ℝ) / r) ^ s < ((limit : ℝ) / U.card) * m / 4)
    {p δ a pSample : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hpSample : 0 < pSample)
    (hDegree : ∀ y ∈ U, ((U.filter (Gᶜ.Adj y)).card : ℝ) ≤ δ)
    (hPCap : ∀ L, 4 * ((K * b : ℕ) : ℝ) / (W L).card ≤ p)
    (hSBudget : ∀ L, (limit : ℝ) ≤ pSample * (W L).card / 4)
    (herr :
      ((l * (K * b) : ℕ) : ℝ) ^ s *
          Real.exp ((l : ℝ) * a - Real.log 2 * (((r : ℝ) - s * K) / K)) +
        ((l : ℝ) ^ 2 * ((K * b : ℕ) * p) +
        m * Real.exp ((l : ℝ) * (δ * p / (b * K)) - Real.log 2 * (cap / K)) +
        Real.exp (-(((limit : ℝ) / U.card) * m) / 8) * ((l : ℝ) * (U.card * p)) ^ s) < 1) :
    ∃ (L : Fin m → ↥U) (W' : Finset V)
        (μ : FiniteLaw {S : Finset V // S ⊆ W L ∧ S.card ≤ limit}),
      let sample := fun S => S.val ∩ W'
      W' ⊆ W L ∧ ((W L).card : ℝ) / 2 ≤ W'.card ∧
      (∀ x ∈ W', μ.event (fun S => x ∈ sample S) ≤ pSample) ∧
      ∀ C : Fin K → Finset V,
        (∀ j, C j ⊆ W' ∧ (C j).card = b ∧ family L (C j)) →
        (Pairwise fun i j => Disjoint (C i) (C j)) →
        (K : ℝ) * a / 2 ≤ μ.mean (fun S =>
          (independenceOrder G (sample S ∩ Finset.univ.biUnion C) : ℝ)) := by
  let Ω := Fin K → Finset V
  let ok (L : Fin m → ↥U) (C : Ω) :=
    (∀ j, (C j).card = b ∧ family L (C j)) ∧ Pairwise fun i j => Disjoint (C i) (C j)
  let union (C : Ω) := Finset.univ.biUnion C
  let test (L : Fin m → ↥U) (P : Finset V) := ∃ C : Ω, P = union C ∧ ok L C
  let _ (L : Fin m → ↥U) : DecidablePred (test L) := fun _ => Classical.propDecidable _
  let T (L : Fin m → ↥U) := {P : Finset V // P ⊆ W L ∧ P.card = K * b ∧ test L P}
  have hAllowed (L : Fin m → ↥U) : ∃ η : FiniteLaw (T L),
      ∀ x : V, η.event (fun P => x ∈ P.val) ≤ 4 * ((K * b : ℕ) : ℝ) / (W L).card := by
    obtain ⟨packing, hF, hD, hb⟩ := hPack L
    exact exists_capped_law_of_packed_unions (W L) (hWne L) hK (family L) packing hF hD hb
      (test L) (fun C hCard hPair => ⟨C, rfl, hCard, hPair⟩)
  let representation (L : Fin m → ↥U) (P : T L) : Ω :=
    Classical.choose P.property.2.2
  have hrep (L : Fin m → ↥U) (P : T L) :
      P.val = union (representation L P) ∧ ok L (representation L P) :=
    Classical.choose_spec P.property.2.2
  have hExist (L : Fin m → ↥U) : ∃ C : Ω, union C ⊆ W L ∧ ok L C := by
    obtain ⟨η, _⟩ := hAllowed L
    cases isEmpty_or_nonempty (T L) with
    | inl h =>
      let _ : IsEmpty (T L) := h
      have hn := η.total
      simp at hn
    | inr h =>
      obtain ⟨P⟩ := h
      exact ⟨representation L P, (hrep L P).1 ▸ P.property.1, (hrep L P).2⟩
  let draw (L : Fin m → ↥U) (C : Ω) : Ω :=
    if union C ⊆ W L ∧ ok L C then C else Classical.choose (hExist L)
  have hDraw (L : Fin m → ↥U) (C : Ω) :
      union (draw L C) ⊆ W L ∧ ok L (draw L C) := by
    by_cases h : union C ⊆ W L ∧ ok L C
    · simp [draw, h]
    · simpa [draw, h] using Classical.choose_spec (hExist L)
  have hDrawW (L : Fin m → ↥U) (C : Ω) (j : Fin K) : draw L C j ⊆ W L :=
    fun x hx => (hDraw L C).1 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
  have hDrawRep (L : Fin m → ↥U) (P : T L) : union (draw L (representation L P)) = P.val := by
    have h : union (representation L P) ⊆ W L ∧ ok L (representation L P) :=
      ⟨(hrep L P).1 ▸ P.property.1, (hrep L P).2⟩
    simpa [draw, h] using (hrep L P).1.symm
  obtain ⟨L, hL⟩ := exists_fixed_list_for_random_unions G U hU hK hb hr W hW draw hDrawW
    (fun L C j => hClique L _ ((hDraw L C).2.1 j).2)
    (fun L C j => ((hDraw L C).2.1 j).1) (fun L C => (hDraw L C).2.2)
    (fun L C k j x y hx hy => hSame L _ j x y ((hDraw L C).2.1 k).2 hx hy)
    hRamsey hLarge hCollision hSmall hp ha.le hDegree herr
  have hd : 0 < (K : ℝ) * a / 2 := by positivity
  obtain ⟨W', μ, hW', hSize, hMarginal, hTest⟩ := exists_initial_sample_on_large_set G
    (W L) (hWne L) (Nat.mul_pos hK hb) (test L) ((K : ℝ) * a / 2) hd hpSample
    (hSBudget L) (hAllowed L) (by
      intro ν hν
      have hm (x : V) : (ν.map (representation L)).event (fun C => x ∈ union (draw L C)) ≤ p := by
        rw [ν.event_map, Function.comp_def]
        simp_rw [hDrawRep]
        exact (hν x).trans (hPCap L)
      obtain ⟨S, hS, hb, hPay⟩ := hL (ν.map (representation L)) hm
      refine ⟨S, hS, hb, ?_⟩
      rw [FiniteLaw.mean_map] at hPay
      change (K : ℝ) * a ≤ ν.mean (fun P => (independenceOrder G
        (S ∩ union (draw L (representation L P))) : ℝ)) at hPay
      simp_rw [hDrawRep] at hPay
      linarith only [hPay])
  refine ⟨L, W', μ, hW', hSize, hMarginal, ?_⟩
  intro C hC hpair
  have hU' : union C ⊆ W' := by
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact (hC j).1 hj
  have hCard : (union C).card = K * b := by
    rw [Finset.card_biUnion (fun i _ j _ h => hpair h)]
    simp only [fun j => (hC j).2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  exact hTest (union C) hU' hCard ⟨C, rfl, fun j => (hC j).2, hpair⟩
theorem exists_initial_sample_in_dense_region (G : SimpleGraph V)
    (U : Finset V) (hU : U.Nonempty)
    {m s l K b r M cap limit large cutoff : ℕ} (hm : 0 < m)
    (hK : 0 < K) (hb : 0 < b) (hr : 0 < r)
    {density payoff upper : ℝ} (hDensity : 0 < density) (hPayoff : 0 < payoff)
    (hUpper : 0 < upper)
    (hDeg : ∀ y ∈ U, ((U.filter (Gᶜ.Adj y)).card : ℝ) ≤ density * U.card)
    (hsupply : ∀ A : Finset V, A ⊆ U → large ≤ A.card →
      ∃ C : Finset V, C ⊆ A ∧ C.card = b ∧ G.IsClique (C : Set V))
    (hRamsey : ∀ A : Finset V, A ⊆ U → M ≤ A.card →
      ∃ Q : Finset V, Q ⊆ A ∧ Q.card = r ∧ Gᶜ.IsClique (Q : Set V))
    (hLarge : M ≤ l * (K * b))
    (hCollision : (s : ℝ) ^ 2 * ((K : ℝ) / r) ≤ 1 / 2)
    (hSmall : (m : ℝ) * ((cap : ℝ) / r) ^ s < ((limit : ℝ) / U.card) * m / 4)
    (hPacking : 8 * ((m + 1) ^ ⌊2 * density * m⌋₊ * large + K * b) ≤ 3 * U.card)
    (hCutoff : (m + 1) ^ ⌊2 * density * m⌋₊ * large < cutoff)
    (hBudget : (limit : ℝ) ≤ upper * U.card / 8)
    (herr : let p := 8 * ((K * b : ℕ) : ℝ) / U.card
      ((l * (K * b) : ℕ) : ℝ) ^ s *
          Real.exp ((l : ℝ) * payoff - Real.log 2 * (((r : ℝ) - s * K) / K)) +
        ((l : ℝ) ^ 2 * ((K * b : ℕ) * p) +
        m * Real.exp ((l : ℝ) * ((density * U.card) * p / (b * K)) - Real.log 2 * (cap / K)) +
        Real.exp (-(((limit : ℝ) / U.card) * m) / 8) * ((l : ℝ) * (U.card * p)) ^ s) < 1) :
    ∃ (V' : Finset V) (family : Finset V → Prop) (μ : FiniteLaw (Finset V)),
      V' ⊆ U ∧ (U.card : ℝ) / 4 ≤ V'.card ∧
      (∀ A : Finset V, A ⊆ V' → cutoff ≤ A.card →
        ∃ C : Finset V, C ⊆ A ∧ C.card = b ∧ family C) ∧
      (∀ C, family C → G.IsClique (C : Set V)) ∧
      (∀ S, 0 < μ.prob S → S ⊆ V') ∧
      (∀ x ∈ V', μ.event (fun S => x ∈ S) ≤ upper) ∧
      ∀ C : Fin K → Finset V, (∀ j, C j ⊆ V' ∧ (C j).card = b ∧ family (C j)) →
        (Pairwise fun i j => Disjoint (C i) (C j)) →
        (K : ℝ) * payoff / 2 ≤ μ.mean (fun S =>
          (independenceOrder G (S ∩ Finset.univ.biUnion C) : ℝ)) := by
  let H (y : ↥U) (x : V) := Gᶜ.Adj y.val x
  let d := ⌊2 * density * (m : ℝ)⌋₊
  let W (L : Fin m → ↥U) := U.filter (fun x =>
    ((listSignature H L x).card : ℝ) ≤ 2 * density * m)
  let family (L : Fin m → ↥U) (C : Finset V) := G.IsClique (C : Set V) ∧
    ∀ x y, x ∈ C → y ∈ C → listSignature H L x = listSignature H L y
  have hWU (L : Fin m → ↥U) : W L ⊆ U := Finset.filter_subset _ _
  have hHalf (L : Fin m → ↥U) : (U.card : ℝ) / 2 ≤ (W L).card :=
    card_small_signatures_ge_half hm H L U hDensity (fun i => hDeg (L i).val (L i).property)
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hWpos (L : Fin m → ↥U) : (0 : ℝ) < (W L).card :=
    (by positivity : (0 : ℝ) < U.card / 2).trans_le (hHalf L)
  have hWne (L : Fin m → ↥U) : (W L).Nonempty := Finset.card_pos.mp (by exact_mod_cast hWpos L)
  have hshort (L : Fin m → ↥U) (x : V) (hx : x ∈ W L) :
      (listSignature H L x).card ≤ d := Nat.le_floor (Finset.mem_filter.mp hx).2
  have hPack (L : Fin m → ↥U) : ∃ packing : Finset (Finset V),
      (∀ C ∈ packing, C ⊆ W L ∧ C.card = b ∧ family L C) ∧
      (packing : Set (Finset V)).Pairwise Disjoint ∧
      (W L).card + 4 * (K * b) ≤ 4 * (packing.card * b) := by
    have hSize : 4 * ((m + 1) ^ d * large + K * b) ≤ 3 * (W L).card := by
      have h1 : (8 : ℝ) * (((m + 1) ^ d * large + K * b : ℕ) : ℝ) ≤ 3 * U.card := by
        exact_mod_cast hPacking
      have h2 : (4 : ℝ) * (((m + 1) ^ d * large + K * b : ℕ) : ℝ) ≤ 3 * (W L).card :=
        by linarith only [h1, hHalf L]
      exact_mod_cast h2
    obtain ⟨packing, hp, hD, hEnough⟩ := pack_list_classes_for_unions H L (W L) d large K b hb
      (fun C => G.IsClique (C : Set V)) (hshort L)
      (fun A hA => hsupply A (hA.trans (hWU L))) hSize
    exact ⟨packing, hp, hD, hEnough⟩
  let p := 8 * ((K * b : ℕ) : ℝ) / U.card
  have hMarg (L : Fin m → ↥U) : 4 * ((K * b : ℕ) : ℝ) / (W L).card ≤ p := by
    dsimp [p]
    rw [div_le_div_iff₀ (hWpos L) hUpos]
    have hp := mul_le_mul_of_nonneg_left (hHalf L)
      (show (0 : ℝ) ≤ 8 * ((K * b : ℕ) : ℝ) by positivity)
    nlinarith only [hp]
  have hLocalB (L : Fin m → ↥U) : (limit : ℝ) ≤ upper * (W L).card / 4 :=
    hBudget.trans (by linarith only [mul_le_mul_of_nonneg_left (hHalf L) hUpper.le])
  obtain ⟨L, V', ν, hV'W, hV'size, hν, htests⟩ :=
    exists_initial_sample_from_lists G U hU hK hb hr W hWU hWne family
      (fun _ _ h => h.1)
      (fun L C i x y h hx hy => by
        have he := h.2 x y hx hy
        have hm : i ∈ listSignature H L x ↔ i ∈ listSignature H L y := by rw [he]
        simpa [listSignature, H] using hm)
      hPack hRamsey hLarge hCollision hSmall (show 0 ≤ p by dsimp [p]; positivity)
      hPayoff hUpper hDeg hMarg hLocalB herr
  let sample := fun S : {S : Finset V // S ⊆ W L ∧ S.card ≤ limit} => S.val ∩ V'
  refine ⟨V', family L, ν.map sample, hV'W.trans (hWU L),
    (by linarith only [hV'size, hHalf L]), ?_, fun _ h => h.1, ?_, ?_, ?_⟩
  · intro A hA hcard
    exact exists_in_one_list_class H L A d large b hb (fun C => G.IsClique (C : Set V))
      (fun x hx => hshort L x (hV'W (hA hx)))
      (fun C hC => hsupply C (hC.trans (hA.trans (hV'W.trans (hWU L)))))
      (hCutoff.trans_le hcard)
  · intro S hS
    by_contra hno
    have hn (x : {S : Finset V // S ⊆ W L ∧ S.card ≤ limit}) : sample x ≠ S :=
      fun h => hno (h ▸ Finset.inter_subset_right)
    simp [FiniteLaw.map, hn] at hS
  · intro x hx
    rw [ν.event_map]
    exact hν x hx
  · intro C hC hDis
    rw [ν.mean_map]
    exact htests C hC hDis
end LocallyRamsey
end
