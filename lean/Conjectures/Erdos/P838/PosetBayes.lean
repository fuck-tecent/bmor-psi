import Conjectures.Erdos.P838.TreeLaw

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Tree

variable {X : State} {raw : Finset Event} {like : Event → Pt → ℝ}

def observationMass (X : State) (like : Event → Pt → ℝ) (o : Event) : ℝ :=
  ∑ i ∈ X.s, X.μ i * like o i

def bayesObservations (X : State) (raw : Finset Event) (like : Event → Pt → ℝ) : Finset Event :=
  raw.filter (fun o => 0 < observationMass X like o)

def bayesSupport (X : State) (like : Event → Pt → ℝ) (o : Event) : Finset Pt :=
  X.s.filter (fun i => 0 < like o i)

theorem mem_bayesSupport {o : Event} {i : Pt} : i ∈ bayesSupport X like o ↔ i ∈ X.s ∧ 0 < like o i :=
  Finset.mem_filter

theorem observationMass_nonneg (hl : ∀ o ∈ raw, ∀ i ∈ X.s, 0 ≤ like o i)
    {o : Event} (ho : o ∈ raw) : 0 ≤ observationMass X like o :=
  Finset.sum_nonneg fun i hi => mul_nonneg (X.law.pos i hi).le (hl o ho i hi)

private theorem sum_bayesSupport {o : Event} (h : ∀ i ∈ X.s, 0 ≤ like o i) (f : Pt → ℝ) :
    ∑ i ∈ bayesSupport X like o, X.μ i * like o i * f i = ∑ i ∈ X.s, X.μ i * like o i * f i := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  have hz : like o i = 0 := le_antisymm (le_of_not_gt fun hp => hn (mem_bayesSupport.mpr ⟨hi, hp⟩)) (h i hi)
  simp [hz]

private def bayesState (X : State) (raw : Finset Event) (like : Event → Pt → ℝ)
    (hl : ∀ o ∈ raw, ∀ i ∈ X.s, 0 ≤ like o i) (o : Event) (ho : o ∈ bayesObservations X raw like) : State where
  s := bayesSupport X like o
  μ i := X.μ i * like o i / observationMass X like o
  law := by
    obtain ⟨hor, hp⟩ := Finset.mem_filter.mp ho
    refine ⟨fun i hi => div_pos (mul_pos (X.law.pos i (mem_bayesSupport.mp hi).1) (mem_bayesSupport.mp hi).2) hp, ?_⟩
    rw [← Finset.sum_div]
    have h := sum_bayesSupport (hl o hor) (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    exact div_self hp.ne'

private theorem sum_inactive {o : Event} (hl : ∀ i ∈ X.s, 0 ≤ like o i)
    (hp : observationMass X like o = 0) (f : Pt → ℝ) : ∑ i ∈ X.s, X.μ i * like o i * f i = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hh := Finset.single_le_sum (s := X.s) (f := fun j => X.μ j * like o j)
    (fun j hj => mul_nonneg (X.law.pos j hj).le (hl j hj)) hi
  change X.μ i * like o i ≤ observationMass X like o at hh
  rw [hp] at hh
  simp [le_antisymm hh (mul_nonneg (X.law.pos i hi).le (hl i hi))]

private theorem sum_bayesObservations (hl : ∀ o ∈ raw, ∀ i ∈ X.s, 0 ≤ like o i) (J : Event → Pt → ℝ) :
    ∑ o ∈ bayesObservations X raw like, ∑ i ∈ X.s, X.μ i * like o i * J o i =
      ∑ o ∈ raw, ∑ i ∈ X.s, X.μ i * like o i * J o i := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro o ho hn
  have hz : observationMass X like o = 0 := le_antisymm
    (le_of_not_gt fun hp => hn (Finset.mem_filter.mpr ⟨ho, hp⟩)) (observationMass_nonneg hl ho)
  exact sum_inactive (hl o ho) hz (J o)

private theorem bayes_row_sum (hr : ∀ i ∈ X.s, ∑ o ∈ raw, like o i = 1) (f : Pt → ℝ) :
    ∑ o ∈ raw, ∑ i ∈ X.s, X.μ i * like o i * f i = ∑ i ∈ X.s, X.μ i * f i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hr i hi, mul_one]

def bayesSensor (X : State) (raw : Finset Event) (like : Event → Pt → ℝ)
    (hl : ∀ o ∈ raw, ∀ i ∈ X.s, 0 ≤ like o i) (hr : ∀ i ∈ X.s, ∑ o ∈ raw, like o i = 1) : Sensor X where
  obs := bayesObservations X raw like
  pr := observationMass X like
  law := by
    refine ⟨fun o ho => (Finset.mem_filter.mp ho).2, ?_⟩
    have h := (sum_bayesObservations hl (fun _ _ => 1)).trans (bayes_row_sum hr (fun _ => 1))
    simpa only [mul_one, X.law.total, observationMass] using h
  step o := if ho : o ∈ bayesObservations X raw like then bayesState X raw like hl o ho else X
  smaller o ho := by
    rw [dite_eq_left ho]
    exact Finset.filter_subset _ _
  mean f := by
    refine (Finset.sum_congr rfl fun o ho => ?_).trans
      ((sum_bayesObservations hl (fun _ => f)).trans (bayes_row_sum hr f))
    rw [dite_eq_left ho]
    dsimp [bayesState]
    simp only [Finset.mul_sum]
    have hor := (Finset.mem_filter.mp ho).1
    have hp := (Finset.mem_filter.mp ho).2
    rw [← sum_bayesSupport (hl o hor)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_comm (observationMass X like o), div_mul_cancel₀ _ hp.ne']

theorem bayesSensor_support (hl : ∀ o ∈ raw, ∀ i ∈ X.s, 0 ≤ like o i)
    (hr : ∀ i ∈ X.s, ∑ o ∈ raw, like o i = 1) {o : Event} (ho : o ∈ bayesObservations X raw like) :
    ((bayesSensor X raw like hl hr).step o).s = bayesSupport X like o := by
  simp only [bayesSensor, dite_eq_left ho, bayesState]

theorem bayesSensor_posterior (hl : ∀ o ∈ raw, ∀ i ∈ X.s, 0 ≤ like o i)
    (hr : ∀ i ∈ X.s, ∑ o ∈ raw, like o i = 1) {o : Event} (ho : o ∈ bayesObservations X raw like) (i : Pt) :
    ((bayesSensor X raw like hl hr).step o).μ i = X.μ i * like o i / observationMass X like o := by
  simp only [bayesSensor, dite_eq_left ho, bayesState]

theorem bayesSensor_joint (hl : ∀ o ∈ raw, ∀ i ∈ X.s, 0 ≤ like o i)
    (hr : ∀ i ∈ X.s, ∑ o ∈ raw, like o i = 1) (J : Event → Pt → ℝ) :
    let Z := bayesSensor X raw like hl hr
    (∑ o ∈ Z.obs, Z.pr o * ∑ i ∈ (Z.step o).s, (Z.step o).μ i * J o i) =
      ∑ o ∈ raw, ∑ i ∈ X.s, X.μ i * like o i * J o i := by
  let Z := bayesSensor X raw like hl hr
  change (∑ o ∈ Z.obs, Z.pr o * ∑ i ∈ (Z.step o).s, (Z.step o).μ i * J o i) = _
  refine (Finset.sum_congr rfl fun o ho => ?_).trans (sum_bayesObservations hl J)
  rw [bayesSensor_support hl hr ho]
  simp only [Finset.mul_sum]
  rw [← sum_bayesSupport (hl o (Finset.mem_filter.mp ho).1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := (Finset.mem_filter.mp ho).2
  change observationMass X like o * (((bayesSensor X raw like hl hr).step o).μ i * J o i) = _
  rw [bayesSensor_posterior hl hr ho, ← mul_assoc, mul_comm (observationMass X like o), div_mul_cancel₀ _ hp.ne']

end Erdos838.Tree
