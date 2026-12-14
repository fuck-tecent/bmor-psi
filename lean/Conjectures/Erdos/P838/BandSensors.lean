import Conjectures.Erdos.P838.TreeLaw
import Conjectures.Erdos.P838.PosetGrid
import Conjectures.Erdos.P838.PosetEntropy

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838.Tree

def mapObs (X : State) (f : Pt → Event) : Finset Event :=
  @Finset.image Pt Event (Classical.decEq _) f X.s

theorem mem_mapObs {X : State} {f : Pt → Event} {e : Event} :
    e ∈ mapObs X f ↔ ∃ a ∈ X.s, f a = e := by
  simp [mapObs, Finset.mem_image]

def normalizeFiber (X : State) (f : Pt → Event) (e : Event) (he : e ∈ mapObs X f) : State where
  s := fiber X.s f e
  μ := fun a => X.μ a / Poset.pushLaw X.s X.μ f e
  law := by
    have hMass := (X.law.project f).pos e he
    constructor
    · intro a ha
      exact div_pos (X.law.pos a (mem_fiber.mp ha).1) hMass
    · rw [← sum_div]
      change Poset.pushLaw X.s X.μ f e / Poset.pushLaw X.s X.μ f e = 1
      exact div_self hMass.ne'

def mappedState (X : State) (f : Pt → Event) (o : Event) : State :=
  if ho : o ∈ mapObs X f then normalizeFiber X f o ho else X

theorem mappedState_support (X : State) (f : Pt → Event) {o : Event} (ho : o ∈ mapObs X f) :
    (mappedState X f o).s = fiber X.s f o := by
  simp only [mappedState, dite_eq_left ho, normalizeFiber]

theorem mappedState_posterior (X : State) (f : Pt → Event) {o : Event} (ho : o ∈ mapObs X f) (a : Pt) :
    (mappedState X f o).μ a = X.μ a / Poset.pushLaw X.s X.μ f o := by
  simp only [mappedState, dite_eq_left ho, normalizeFiber]

set_option maxHeartbeats 1000000 in
theorem mappedState_mean (X : State) (f : Pt → Event) (g : Pt → ℝ) :
    (∑ o ∈ mapObs X f, Poset.pushLaw X.s X.μ f o *
      ∑ i ∈ (mappedState X f o).s, (mappedState X f o).μ i * g i) =
      ∑ i ∈ X.s, X.μ i * g i := by
  have aux : ∀ o ∈ mapObs X f, Poset.pushLaw X.s X.μ f o *
      (∑ i ∈ (mappedState X f o).s, (mappedState X f o).μ i * g i) =
      ∑ i ∈ fiber X.s f o, X.μ i * g i := by
    intro o ho
    rw [mappedState_support X f ho, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hh := (X.law.project f).pos o ho
    rw [mappedState_posterior X f ho, ← mul_assoc, mul_comm (Poset.pushLaw X.s X.μ f o),
      div_mul_cancel₀ _ hh.ne']
  calc
    _ = ∑ o ∈ mapObs X f, ∑ i ∈ fiber X.s f o, X.μ i * g i := sum_congr rfl aux
    _ = _ := mass_fiber_sum X.s (fun a => X.μ a * g a) f (T := mapObs X f)
      (fun a ha => mem_mapObs.mpr ⟨a,ha,rfl⟩)

def Sensor.ofMap (X : State) (f : Pt → Event) : Sensor X where
  obs := mapObs X f
  pr := Poset.pushLaw X.s X.μ f
  law := X.law.project f
  step := mappedState X f
  smaller o ho := (mappedState_support X f ho).symm ▸ fiber_sub X.s f o
  mean := mappedState_mean X f

theorem Sensor.ofMap_support (X : State) (f : Pt → Event) {e : Event} (he : e ∈ (Sensor.ofMap X f).obs) :
    ((Sensor.ofMap X f).step e).s = fiber X.s f e := by
  have h : e ∈ mapObs X f := he
  exact mappedState_support X f h

theorem Sensor.ofMap_posterior (X : State) (f : Pt → Event) {e : Event} (he : e ∈ (Sensor.ofMap X f).obs) (a : Pt) :
    ((Sensor.ofMap X f).step e).μ a = X.μ a / (Sensor.ofMap X f).pr e := by
  have h : e ∈ mapObs X f := he
  exact mappedState_posterior X f h a

theorem Sensor.outcome_le_one {X : State} (Z : Sensor X) {e : Event} (he : e ∈ Z.obs) :
    Z.pr e ≤ 1 :=
  (single_le_sum (fun o ho => (Z.law.pos o ho).le) he).trans_eq Z.law.total

def posteriorGain (X Y : State) (a : Pt) : ℝ := Real.log (Y.μ a) - Real.log (X.μ a)

theorem Sensor.ofMap_gain (X : State) (f : Pt → Event) {e : Event}
    (he : e ∈ (Sensor.ofMap X f).obs) {a : Pt} (ha : a ∈ ((Sensor.ofMap X f).step e).s) :
    posteriorGain X ((Sensor.ofMap X f).step e) a = -Real.log ((Sensor.ofMap X f).pr e) := by
  unfold posteriorGain
  rw [Sensor.ofMap_posterior X f he, Real.log_div (X.law.pos _ ((Sensor.ofMap X f).smaller e he ha)).ne'
    ((Sensor.ofMap X f).law.pos _ he).ne']
  ring

theorem Sensor.ofMap_gain_nonneg (X : State) (f : Pt → Event) {e : Event}
    (he : e ∈ (Sensor.ofMap X f).obs) {a : Pt} (ha : a ∈ ((Sensor.ofMap X f).step e).s) :
    0 ≤ posteriorGain X ((Sensor.ofMap X f).step e) a := by
  rw [Sensor.ofMap_gain X f he ha]
  exact neg_nonneg.mpr (Real.log_nonpos ((Sensor.ofMap X f).law.pos _ he).le
    ((Sensor.ofMap X f).outcome_le_one he))

theorem Sensor.ofMap_expected_gain_le (X : State) (f : Pt → Event)
    {k : ℕ} (hk : 0 < k) (h : (mapObs X f).card ≤ k) :
    (∑ e ∈ (Sensor.ofMap X f).obs, (Sensor.ofMap X f).pr e *
      ∑ a ∈ ((Sensor.ofMap X f).step e).s, ((Sensor.ofMap X f).step e).μ a *
        posteriorGain X ((Sensor.ofMap X f).step e) a) ≤ Real.log k := by
  let Z := Sensor.ofMap X f
  have he : ∀ e ∈ Z.obs,
      (∑ a ∈ (Z.step e).s, (Z.step e).μ a * posteriorGain X (Z.step e) a) = -Real.log (Z.pr e) := by
    intro e he
    rw [sum_congr rfl (fun a ha => by rw [Sensor.ofMap_gain X f he ha]), ← sum_mul, (Z.step e).law.total, one_mul]
  calc
    _ = ∑ e ∈ Z.obs, Z.pr e * -Real.log (Z.pr e) := sum_congr rfl (fun e ho => by rw [he e ho])
    _ ≤ _ := by
      have hh := Poset.entropy_le_card_bound Z.law.pos hk h
      rwa [Z.law.total, Real.log_one, one_mul, mul_zero, sub_zero] at hh

theorem Sensor.ofMap_expectation (X : State) (f : Pt → Event) (G : Finset Pt → ℝ) :
    (∑ e ∈ (Sensor.ofMap X f).obs, (Sensor.ofMap X f).pr e * G ((Sensor.ofMap X f).step e).s) =
      ∑ a ∈ X.s, X.μ a * G (fiber X.s f (f a)) := by
  let Z := Sensor.ofMap X f
  have he : ∀ e ∈ Z.obs, Z.pr e * G (Z.step e).s = Z.pr e * G (fiber X.s f e) := by
    intro e he
    rw [Sensor.ofMap_support X f he]
  calc
    _ = ∑ e ∈ Z.obs, Z.pr e * G (fiber X.s f e) := sum_congr rfl he
    _ = _ := Poset.sum_pushLaw_mul f (fun e => G (fiber X.s f e))

def atomMap (a b : Pt) : Event := (0, if b = a then 1 else 0)

def heavySensor (X : State) (a : Pt) : Sensor X := Sensor.ofMap X (atomMap a)

theorem heavySensor_obs_card (X : State) (a : Pt) : (heavySensor X a).obs.card ≤ 2 := by
  have hsub : (heavySensor X a).obs ⊆ {(0,0), (0,1)} := by
    intro o ho
    obtain ⟨b, hb, rfl⟩ := mem_mapObs.mp ho
    by_cases h : b = a <;> simp [atomMap,h]
  exact (card_le_card hsub).trans card_le_two

theorem heavySensor_success (X : State) {a : Pt} (ha : a ∈ X.s) :
    (0,1) ∈ (heavySensor X a).obs ∧ (heavySensor X a).pr (0,1) = X.μ a ∧
      ((heavySensor X a).step (0,1)).s = {a} := by
  have ho : (0,1) ∈ (heavySensor X a).obs := mem_mapObs.mpr ⟨a,ha,by simp [atomMap]⟩
  have he : fiber X.s (atomMap a) (0,1) = {a} := by
    ext b
    simp only [mem_fiber, mem_singleton]
    by_cases h : b = a
    · simp [h,ha,atomMap]
    · simp [h,atomMap]
  refine ⟨ho, ?_, (Sensor.ofMap_support X (atomMap a) ho).trans he⟩
  change (∑ b ∈ fiber X.s (atomMap a) (0,1), X.μ b) = X.μ a
  rw [he, sum_singleton]

def expectedGain {X : State} (Z : Sensor X) : ℝ :=
  ∑ e ∈ Z.obs, Z.pr e * ∑ a ∈ (Z.step e).s, (Z.step e).μ a * posteriorGain X (Z.step e) a

theorem heavySensor_expectedGain_le (X : State) (a : Pt) :
    expectedGain (heavySensor X a) ≤ Real.log 2 :=
  Sensor.ofMap_expected_gain_le X (atomMap a) (by norm_num) (heavySensor_obs_card X a)

theorem Sensor.potential_nonincrease {X : State} (Z : Sensor X) (G : Finset Pt → ℝ)
    (hG : Monotone G) :
    (∑ o ∈ Z.obs, Z.pr o * G (Z.step o).s) ≤ G X.s := by
  calc
    _ ≤ ∑ o ∈ Z.obs, Z.pr o * G X.s := sum_le_sum fun o ho =>
      mul_le_mul_of_nonneg_left (hG (Z.smaller o ho)) (Z.law.pos o ho).le
    _ = _ := by rw [← sum_mul, Z.law.total, one_mul]

def unresolved (s : Finset Pt) : ℝ := if 1 < s.card then 1 else 0

theorem unresolved_mono : Monotone unresolved := by
  intro s t hst
  unfold unresolved
  by_cases hs : 1 < s.card
  · simp [hs, hs.trans_le (card_le_card hst)]
  · by_cases ht : 1 < t.card <;> simp [hs, ht]

theorem heavySensor_potential_drop (X : State) {a : Pt} (ha : a ∈ X.s) (hX : 1 < X.s.card) :
    X.μ a ≤ unresolved X.s -
      ∑ e ∈ (heavySensor X a).obs, (heavySensor X a).pr e * unresolved ((heavySensor X a).step e).s := by
  let Z := heavySensor X a
  obtain ⟨ho,hEq,hT⟩ := heavySensor_success X ha
  have he : (∑ e ∈ Z.obs, Z.pr e * (1 - unresolved (Z.step e).s)) =
      unresolved X.s - ∑ e ∈ Z.obs, Z.pr e * unresolved (Z.step e).s := by
    simp only [unresolved, mul_sub, sum_sub_distrib, mul_one, ite_eq_left hX, Z.law.total]
  rw [← he, ← hEq]
  have hOne : unresolved (Z.step (0,1)).s = 0 := by rw [hT]; simp [unresolved]
  have hh := single_le_sum (f := fun e => Z.pr e * (1 - unresolved (Z.step e).s))
    (fun e he => mul_nonneg (Z.law.pos e he).le (by unfold unresolved; split_ifs <;> norm_num)) ho
  simpa only [hOne, sub_zero, mul_one] using hh

theorem sum_expected_count_le (T : ℕ) (Φ E : ℕ → ℝ) {eps : ℝ} (heps : 0 < eps)
    (hEnd : 0 ≤ Φ T) (hStep : ∀ j < T, eps * E j ≤ Φ j - Φ (j+1)) :
    (∑ j ∈ range T, E j) ≤ Φ 0 / eps := by
  have hTel : ∀ t, (∑ j ∈ range t, (Φ j - Φ (j+1))) = Φ 0 - Φ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ, ih]; ring
  have hSum := sum_le_sum (fun j hj => hStep j (mem_range.mp hj))
  rw [← mul_sum, hTel] at hSum
  apply (le_div_iff₀ heps).mpr
  linarith

theorem sum_expected_cost_le (T : ℕ) (Φ E C : ℕ → ℝ) {eps B : ℝ}
    (heps : 0 < eps) (hB : 0 ≤ B) (hEnd : 0 ≤ Φ T)
    (hStep : ∀ j < T, eps * E j ≤ Φ j - Φ (j+1))
    (hCost : ∀ j < T, C j ≤ B * E j) :
    (∑ j ∈ range T, C j) ≤ B * (Φ 0 / eps) := by
  calc
    _ ≤ ∑ j ∈ range T, B * E j := sum_le_sum fun j hj => hCost j (mem_range.mp hj)
    _ = B * ∑ j ∈ range T, E j := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_expected_count_le T Φ E heps hEnd hStep) hB

end Erdos838.Tree
