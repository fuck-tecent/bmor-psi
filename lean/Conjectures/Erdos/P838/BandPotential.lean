import Conjectures.Erdos.P838.BandSensors
import Conjectures.Erdos.P838.TreeVariance

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838.Tree

def entropy (X : State) : ℝ := - X.avg (fun a => Real.log (X.μ a))

theorem entropy_nonneg (X : State) : 0 ≤ entropy X := by
  unfold entropy
  apply neg_nonneg.mpr
  rw [← X.avg_const 0]
  apply X.avg_le
  intro a ha
  have hμ : X.μ a ≤ 1 := (single_le_sum (fun b hb => (X.law.pos b hb).le) ha).trans_eq X.law.total
  exact Real.log_nonpos (X.law.pos a ha).le hμ

theorem entropy_le_log_card (X : State) : entropy X ≤ Real.log X.s.card := by
  have h := Poset.entropy_le_card_bound X.law.pos (card_pos.mpr X.law.nonempty) le_rfl
  rw [X.law.total, Real.log_one, one_mul, mul_zero, sub_zero] at h
  unfold entropy State.avg
  simpa only [mul_neg, sum_neg_distrib] using h

def idleSensor (X : State) : Sensor X where
  obs := {(0,0)}
  pr := fun _ => 1
  law := ⟨fun _ _ => zero_lt_one, by simp⟩
  step := fun _ => X
  smaller := fun _ _ => Subset.rfl
  mean := fun _ => by simp

theorem idleSensor_E (X : State) (f : Event → ℝ) :
    (idleSensor X).E f = f (0,0) := by
  simp [Sensor.E, idleSensor]

theorem Sensor.expectedGain_eq {X : State} (Z : Sensor X) :
    expectedGain Z = entropy X - Z.E (fun o => entropy (Z.step o)) := by
  have h (o : Event) :
      ((Z.step o).avg (fun a => posteriorGain X (Z.step o) a)) =
        -entropy (Z.step o) - (Z.step o).avg (fun a => Real.log (X.μ a)) := by
    simp only [entropy, neg_neg, State.avg, posteriorGain, mul_sub, sum_sub_distrib]
  change Z.E (fun o => (Z.step o).avg (fun a => posteriorGain X (Z.step o) a)) = _
  rw [show (fun o => (Z.step o).avg (fun a => posteriorGain X (Z.step o) a)) =
      (fun o => (0 - entropy (Z.step o)) - (Z.step o).avg (fun a => Real.log (X.μ a))) by
      funext o; rw [h, zero_sub]]
  rw [Z.E_sub, Z.E_sub, Z.E_const, Z.E_avg]
  unfold entropy
  ring

theorem idleSensor_expectedGain (X : State) : expectedGain (idleSensor X) = 0 := by
  rw [(idleSensor X).expectedGain_eq, idleSensor_E]
  change entropy X - entropy X = 0
  exact sub_self _

theorem Sensor.avg_le_expectedGain {X : State} (Z : Sensor X) (z : Pt → ℝ)
    (hz : ∀ o ∈ Z.obs, ∀ a ∈ (Z.step o).s, z a ≤ posteriorGain X (Z.step o) a) :
    X.avg z ≤ expectedGain Z := by
  rw [← Z.E_avg z]
  exact Z.E_mon (fun o ho => (Z.step o).avg_le (hz o ho))

def unfinished (X : State) : ℝ := unresolved X.s

theorem unfinished_spec (X : State) : unfinished X = if X.s.card = 1 then 0 else 1 := by
  have hP := card_pos.mpr X.law.nonempty
  by_cases h : X.s.card = 1
  · simp [unfinished, unresolved, h]
  · have h' : 1 < X.s.card := by omega
    simp [unfinished, unresolved, h, h']

theorem unfinished_bounds (X : State) : 0 ≤ unfinished X ∧ unfinished X ≤ 1 := by
  rw [unfinished_spec]
  split_ifs <;> norm_num

theorem Sensor.unfinished_mono {X : State} (Z : Sensor X) :
    Z.E (fun o => unfinished (Z.step o)) ≤ unfinished X :=
  Z.potential_nonincrease unresolved unresolved_mono

def timePotential (G : Finset Pt → ℝ) (m : ℕ) (τ : ℝ) (t : ℕ) (X : State) : ℝ :=
  ((t : ℝ) + (m : ℝ)^2) * unfinished X + (4/τ) * entropy X + (16 * Real.sqrt τ) * G X.s

def extraPotential (G : Finset Pt → ℝ) (m : ℕ) (τ κ ℒ : ℝ) (X : State) : ℝ :=
  (m : ℝ)^2 * unfinished X + κ * entropy X + (16 * Real.sqrt τ * ℒ) * G X.s

theorem timePotential_ge (G : Finset Pt → ℝ) (m : ℕ) {τ : ℝ} (hτ : 0 < τ) (t : ℕ) (X : State)
    (hG : 0 ≤ G X.s) : (t : ℝ) * unfinished X ≤ timePotential G m τ t X := by
  unfold timePotential
  have h₁ := mul_nonneg (sq_nonneg (m:ℝ)) (unfinished_bounds X).1
  have h₂ := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hτ.le) (entropy_nonneg X)
  have h₃ := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (Real.sqrt_nonneg τ)) hG
  linarith

theorem timePotential_nonneg (G : Finset Pt → ℝ) (m : ℕ) {τ : ℝ} (hτ : 0 < τ) (t : ℕ)
    (X : State) (hG : 0 ≤ G X.s) : 0 ≤ timePotential G m τ t X :=
  (mul_nonneg (Nat.cast_nonneg t) (unfinished_bounds X).1).trans (timePotential_ge G m hτ t X hG)

theorem extraPotential_nonneg (G : Finset Pt → ℝ) (m : ℕ) (τ : ℝ) {κ ℒ : ℝ}
    (hκ : 0 ≤ κ) (hℒ : 0 ≤ ℒ) (X : State) (hG : 0 ≤ G X.s) :
    0 ≤ extraPotential G m τ κ ℒ X := by
  unfold extraPotential
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (unfinished_bounds X).1)
    (mul_nonneg hκ (entropy_nonneg X)))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hℒ) hG)

theorem timePotential_initial (G : Finset Pt → ℝ) (m : ℕ) {τ L H : ℝ} (hτ : 0 < τ) (X : State)
    (hL : entropy X ≤ L) (hH : G X.s ≤ H) :
    timePotential G m τ 0 X ≤ (m : ℝ)^2 + (4/τ)*L + 16 * Real.sqrt τ * H := by
  unfold timePotential
  simp only [Nat.cast_zero, zero_add]
  exact add_le_add (add_le_add (mul_le_of_le_one_right (sq_nonneg _) (unfinished_bounds X).2)
    (mul_le_mul_of_nonneg_left hL (div_nonneg (by norm_num) hτ.le)))
    (mul_le_mul_of_nonneg_left hH (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

theorem extraPotential_initial (G : Finset Pt → ℝ) (m : ℕ) (τ : ℝ) {κ ℒ L H : ℝ}
    (hκ : 0 ≤ κ) (hℒ : 0 ≤ ℒ) (X : State) (hL : entropy X ≤ L) (hH : G X.s ≤ H) :
    extraPotential G m τ κ ℒ X ≤ (m : ℝ)^2 + κ*L + 16 * Real.sqrt τ * ℒ * H := by
  unfold extraPotential
  exact add_le_add (add_le_add (mul_le_of_le_one_right (sq_nonneg _) (unfinished_bounds X).2)
    (mul_le_mul_of_nonneg_left hL hκ))
    (mul_le_mul_of_nonneg_left hH (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hℒ))

theorem Sensor.timePotential_le {X : State} (Z : Sensor X) (G : Finset Pt → ℝ)
    (m : ℕ) (τ : ℝ) (t : ℕ)
    (h : 1 ≤ ((m : ℝ)^2 + t+1) * (unfinished X - Z.E (fun o => unfinished (Z.step o))) +
      (4/τ)*expectedGain Z + (16 * Real.sqrt τ) * (G X.s - Z.E (fun o => G (Z.step o).s))) :
    Z.E (fun o => timePotential G m τ (t+1) (Z.step o)) ≤ timePotential G m τ t X := by
  unfold timePotential
  simp_rw [Z.E_add, Z.E_scale, Nat.cast_succ]
  rw [Z.expectedGain_eq] at h
  have hU := (unfinished_bounds X).2
  linarith

theorem Sensor.extraPotential_le {X : State} (Z : Sensor X) (G : Finset Pt → ℝ)
    (m : ℕ) (τ κ ℒ : ℝ) (z : Pt → ℝ)
    (h : expectedGain Z - X.avg z ≤
      (m : ℝ)^2 * (unfinished X - Z.E (fun o => unfinished (Z.step o))) +
      κ*expectedGain Z + (16 * Real.sqrt τ * ℒ) * (G X.s - Z.E (fun o => G (Z.step o).s))) :
    Z.E (fun o => extraPotential G m τ κ ℒ (Z.step o)) + expectedGain Z - X.avg z ≤
      extraPotential G m τ κ ℒ X := by
  unfold extraPotential
  simp_rw [Z.E_add, Z.E_scale]
  rw [Z.expectedGain_eq] at *
  linarith

end Erdos838.Tree
