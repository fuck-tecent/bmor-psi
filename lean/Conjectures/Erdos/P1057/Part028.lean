import Conjectures.Erdos.P1057.Part027

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteNonzeroPathLift {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ) :
    ∀ ks x (p : FiniteEventPath E t ks x), finiteEventPathWeight E t w ks x p ≠ 0 →
      FiniteEventPath (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w) ks x
  | [], _, _, _ => PUnit.unit
  | k :: ks, x, ⟨a, p⟩, h =>
      ⟨⟨a, (mul_ne_zero_iff.mp h).1⟩,
        finiteNonzeroPathLift E t w ks (t k x a) p (mul_ne_zero_iff.mp h).2⟩
section
variable
  {K : Type uK}
  {X : Type uX}
  (E : K → X → Type uE)
  (t : ∀ k x, E k x → X)
  (w : ∀ k x, E k x → ℝ)
  (ks : List K)
  (x : X)
include K X E t w ks x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_nonzero_path_forget_lift  (p : FiniteEventPath E t ks x)
    (h : finiteEventPathWeight E t w ks x p ≠ 0) :
    finiteNonzeroPathForget E t w ks x (finiteNonzeroPathLift E t w ks x p h) = p := by
  induction ks generalizing x with
  | nil => cases p; rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    change (⟨a, finiteNonzeroPathForget E t w ks _ (finiteNonzeroPathLift E t w ks _ p _)⟩ :
      FiniteEventPath E t (k :: ks) x) = ⟨a, p⟩
    rw [ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_nonzero_path_weight
    (p : FiniteEventPath (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w) ks x) :
    finiteEventPathWeight E t w ks x (finiteNonzeroPathForget E t w ks x p) =
      finiteEventPathWeight (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w)
        (fun k x a => w k x a.val) ks x p := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    exact congrArg (w k x a.val * ·) (ih _ p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_nonzero_path_weight_ne_zero
    (p : FiniteEventPath (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w) ks x) :
    finiteEventPathWeight E t w ks x (finiteNonzeroPathForget E t w ks x p) ≠ 0 := by
  induction ks generalizing x with
  | nil => exact one_ne_zero
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    exact mul_ne_zero a.property (ih _ p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_nonzero_path_terminal
    (p : FiniteEventPath (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w) ks x) :
    finiteEventPathTerminal E t ks x (finiteNonzeroPathForget E t w ks x p) =
      finiteEventPathTerminal (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w) ks x p := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    exact ih _ p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_nonzero_path_lift_forget
    (p : FiniteEventPath (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w) ks x) :
    finiteNonzeroPathLift E t w ks x (finiteNonzeroPathForget E t w ks x p)
      (finite_nonzero_path_weight_ne_zero E t w ks x p) = p := by
  induction ks generalizing x with
  | nil => cases p; rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    change (⟨a, finiteNonzeroPathLift E t w ks _ (finiteNonzeroPathForget E t w ks _ p) _⟩ :
      FiniteEventPath (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w) (k :: ks) x) = ⟨a, p⟩
    rw [ih]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteNonzeroPathEquiv {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ)
    (ks : List K) (x : X) :
    FiniteEventPath (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w) ks x ≃
      {p : FiniteEventPath E t ks x // finiteEventPathWeight E t w ks x p ≠ 0} where
  toFun p := ⟨finiteNonzeroPathForget E t w ks x p, finite_nonzero_path_weight_ne_zero E t w ks x p⟩
  invFun p := finiteNonzeroPathLift E t w ks x p.val p.property
  left_inv := finite_nonzero_path_lift_forget E t w ks x
  right_inv p := Subtype.ext (finite_nonzero_path_forget_lift E t w ks x p.val p.property)
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteInvariantPathEquiv {K : Type uK} {X : Type uX} {Y : Type uY}
    (E : K → X → Type uE) (F : K → Y → Type uF)
    (t : ∀ k x, E k x → X) (u : ∀ k y, F k y → Y)
    (e : X → Y) (P : X → Prop)
    (closed : ∀ k x, P x → ∀ a, P (t k x a))
    (δ : ∀ k x, P x → E k x ≃ F k (e x))
    (ht : ∀ k x (hx : P x) a, e (t k x a) = u k (e x) (δ k x hx a)) :
    ∀ ks x, P x → FiniteEventPath E t ks x ≃ FiniteEventPath F u ks (e x)
  | [], _, _ => Equiv.punitEquivPUnit
  | k :: ks, x, hx => Equiv.sigmaCongr (δ k x hx) (fun a =>
      (finiteInvariantPathEquiv E F t u e P closed δ ht ks (t k x a) (closed k x hx a)).trans
        (Equiv.cast (congrArg (FiniteEventPath F u ks) (ht k x hx a))))
section
variable
  {K : Type uK}
  {X : Type uX}
  {Y : Type uY}
  (E : K → X → Type uE)
  (F : K → Y → Type uF)
  (t : ∀ k x, E k x → X)
  (u : ∀ k y, F k y → Y)
  (e : X → Y)
  (P : X → Prop)
  (closed : ∀ k x, P x → ∀ a, P (t k x a))
  (δ : ∀ k x, P x → E k x ≃ F k (e x))
  (ht : ∀ k x (hx : P x) a, e (t k x a) = u k (e x) (δ k x hx a))
include K X Y E F t u e P closed δ ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_invariant_path_equiv_terminal
    (ks : List K) (x : X) (hx : P x) (p : FiniteEventPath E t ks x) :
    finiteEventPathTerminal F u ks (e x) (finiteInvariantPathEquiv E F t u e P closed δ ht ks x hx p) =
      e (finiteEventPathTerminal E t ks x p) := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    change finiteEventPathTerminal F u ks _
      (cast (congrArg (FiniteEventPath F u ks) (ht k x hx a))
        (finiteInvariantPathEquiv E F t u e P closed δ ht ks (t k x a) (closed k x hx a) p)) = _
    rw [finite_event_path_terminal_cast F u ks (ht k x hx a)]
    exact ih _ (closed k x hx a) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_invariant_path_equiv_weight
    (w : ∀ k x, E k x → ℝ) (v : ∀ k y, F k y → ℝ)
    (hw : ∀ k x (hx : P x) a, v k (e x) (δ k x hx a) = w k x a)
    (ks : List K) (x : X) (hx : P x) (p : FiniteEventPath E t ks x) :
    finiteEventPathWeight F u v ks (e x) (finiteInvariantPathEquiv E F t u e P closed δ ht ks x hx p) =
      finiteEventPathWeight E t w ks x p := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    change v k (e x) (δ k x hx a) * finiteEventPathWeight F u v ks _
      (cast (congrArg (FiniteEventPath F u ks) (ht k x hx a))
        (finiteInvariantPathEquiv E F t u e P closed δ ht ks (t k x a) (closed k x hx a) p)) = _
    rw [hw, finite_event_path_weight_cast F u v ks (ht k x hx a), ih]
    rfl
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_invariant_path_action_equiv {K : Type uK} {X : Type uX} {Y : Type uY}
    (E : K → X → Type uE) (F : K → Y → Type uF)
    [∀ k x, Fintype (E k x)] [∀ k y, Fintype (F k y)]
    (t : ∀ k x, E k x → X) (u : ∀ k y, F k y → Y)
    (e : X → Y) (P : X → Prop)
    (closed : ∀ k x, P x → ∀ a, P (t k x a))
    (δ : ∀ k x, P x → E k x ≃ F k (e x))
    (ht : ∀ k x (hx : P x) a, e (t k x a) = u k (e x) (δ k x hx a))
    (w : ∀ k x, E k x → ℝ) (v : ∀ k y, F k y → ℝ)
    (hw : ∀ k x (hx : P x) a, v k (e x) (δ k x hx a) = w k x a)
    (ks : List K) (phase : ∀ y, FiniteEventPath F u ks y → ℂ)
    (f : Y → ℂ) (x : X) (hx : P x) :
    finiteEventPathAction E t w ks
        (fun x p => if hx : P x then phase (e x) (finiteInvariantPathEquiv E F t u e P closed δ ht ks x hx p) else 0) (fun x => f (e x)) x =
      finiteEventPathAction F u v ks phase f (e x) := by
  let _ := finiteEventPathFintype E t ks x
  let _ := finiteEventPathFintype F u ks (e x)
  have h := Equiv.sum_comp (finiteInvariantPathEquiv E F t u e P closed δ ht ks x hx)
    (fun p => (finiteEventPathWeight F u v ks (e x) p : ℂ) * phase (e x) p *
      f (finiteEventPathTerminal F u ks (e x) p))
  simpa only [finiteEventPathAction, dif_pos hx, finite_invariant_path_equiv_weight E F t u e P closed δ ht w v hw,
    finite_invariant_path_equiv_terminal E F t u e P closed δ ht] using h
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FiniteSelectedEvent {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (Q : ∀ k x, E k x → Prop) (k : K) (x : X) :=
  {a : E k x // Q k x a}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteSelectedTarget {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X)
    (Q : ∀ k x, E k x → Prop) (k : K) (x : X) (a : FiniteSelectedEvent E Q k x) : X :=
  t k x a.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FiniteEventPathSelected {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X) (Q : ∀ k x, E k x → Prop) :
    ∀ ks x, FiniteEventPath E t ks x → Prop
  | [], _, _ => True
  | k :: ks, x, ⟨a, p⟩ => Q k x a ∧ FiniteEventPathSelected E t Q ks (t k x a) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteSelectedPathForget {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X) (Q : ∀ k x, E k x → Prop) :
    ∀ ks x, FiniteEventPath (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) ks x →
      FiniteEventPath E t ks x
  | [], _, _ => PUnit.unit
  | _ :: ks, _, ⟨a, p⟩ => ⟨a.val, finiteSelectedPathForget E t Q ks _ p⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteSelectedPathLift {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X) (Q : ∀ k x, E k x → Prop) :
    ∀ ks x (p : FiniteEventPath E t ks x), FiniteEventPathSelected E t Q ks x p →
      FiniteEventPath (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) ks x
  | [], _, _, _ => PUnit.unit
  | k :: ks, x, ⟨a, p⟩, h =>
      ⟨⟨a, h.1⟩,
        finiteSelectedPathLift E t Q ks (t k x a) p h.2⟩
section
variable
  {K : Type uK}
  {X : Type uX}
  (E : K → X → Type uE)
  (t : ∀ k x, E k x → X)
  (Q : ∀ k x, E k x → Prop)
include K X E t Q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_selected_path_forget_lift
    (ks : List K) (x : X) (p : FiniteEventPath E t ks x)
    (h : FiniteEventPathSelected E t Q ks x p) :
    finiteSelectedPathForget E t Q ks x (finiteSelectedPathLift E t Q ks x p h) = p := by
  induction ks generalizing x with
  | nil => cases p; rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    change (⟨a, finiteSelectedPathForget E t Q ks _ (finiteSelectedPathLift E t Q ks _ p _)⟩ :
      FiniteEventPath E t (k :: ks) x) = ⟨a, p⟩
    rw [ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_selected_path_weight
    (w : ∀ k x, E k x → ℝ) (ks : List K) (x : X)
    (p : FiniteEventPath (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) ks x) :
    finiteEventPathWeight E t w ks x (finiteSelectedPathForget E t Q ks x p) =
      finiteEventPathWeight (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q)
        (fun k x a => w k x a.val) ks x p := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    exact congrArg (w k x a.val * ·) (ih _ p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_selected_path_selected
    (ks : List K) (x : X)
    (p : FiniteEventPath (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) ks x) :
    FiniteEventPathSelected E t Q ks x (finiteSelectedPathForget E t Q ks x p) := by
  induction ks generalizing x with
  | nil => trivial
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    exact ⟨a.property, ih _ p⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_selected_path_terminal
    (ks : List K) (x : X)
    (p : FiniteEventPath (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) ks x) :
    finiteEventPathTerminal E t ks x (finiteSelectedPathForget E t Q ks x p) =
      finiteEventPathTerminal (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) ks x p := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    exact ih _ p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_selected_path_lift_forget
    (ks : List K) (x : X)
    (p : FiniteEventPath (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) ks x) :
    finiteSelectedPathLift E t Q ks x (finiteSelectedPathForget E t Q ks x p)
      (finite_selected_path_selected E t Q ks x p) = p := by
  induction ks generalizing x with
  | nil => cases p; rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    change (⟨a, finiteSelectedPathLift E t Q ks _ (finiteSelectedPathForget E t Q ks _ p) _⟩ :
      FiniteEventPath (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) (k :: ks) x) = ⟨a, p⟩
    rw [ih]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteSelectedPathEquiv {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X) (Q : ∀ k x, E k x → Prop)
    (ks : List K) (x : X) :
    FiniteEventPath (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) ks x ≃
      {p : FiniteEventPath E t ks x // FiniteEventPathSelected E t Q ks x p} where
  toFun p := ⟨finiteSelectedPathForget E t Q ks x p, finite_selected_path_selected E t Q ks x p⟩
  invFun p := finiteSelectedPathLift E t Q ks x p.val p.property
  left_inv := finite_selected_path_lift_forget E t Q ks x
  right_inv p := Subtype.ext (finite_selected_path_forget_lift E t Q ks x p.val p.property)
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {G : Type*} [Fintype G] [DecidableEq G] {P Z : G → Type*}
  [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)] {M : G → ℕ} {b B : ℕ}
  (h : b ≤ B) (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
end
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_zero_prime_outside_pool {c L : ℝ} (hcL : 0 ≤ c * L)
    {p : ℕ} (hp : p ∈ candidateQBand (c * L) 0) :
    p.Prime ∧ p ∉ (candidatePIndices c L).biUnion (candidatePBand (c * L)) := by
  refine ⟨((mem_dyadicPrimeBand_iff (c * L) 1 (6/5) 0 p).mp hp).1, ?_⟩
  intro hP
  obtain ⟨j, _, hpj⟩ := mem_biUnion.mp hP
  exact disjoint_left.mp (disjoint_candidatePBand_candidateQBand hcL j 0) hpj hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_marked_weight_div_Q_zero {c L : ℝ} (hcL : 0 ≤ c * L)
    (q : ℝ) {p u : ℕ} (hp : p ∈ candidateQBand (c * L) 0) (hpu : p ∣ u) :
    markedDivisorWeight (candidatePIndices c L) (candidatePBand (c * L)) q
      (fun j => ∑ a ∈ candidatePBand (c * L) j, 1 / (a : ℝ)) (fun _ => 1) ((u / p : ℕ) : ℤ) =
    markedDivisorWeight (candidatePIndices c L) (candidatePBand (c * L)) q
      (fun j => ∑ a ∈ candidatePBand (c * L) j, 1 / (a : ℝ)) (fun _ => 1) (u : ℤ) := by
  obtain ⟨hpp, hpP⟩ := candidate_Q_zero_prime_outside_pool hcL hp
  have hfree : Disjoint p.primeFactors
      ((candidatePIndices c L).biUnion (candidatePBand (c * L))) := by
    simpa only [hpp.primeFactors, disjoint_singleton_left] using hpP
  have h := candidate_marked_weight_mul_of_free c L q hpp.ne_zero hfree (u / p)
  rw [Nat.div_mul_cancel hpu] at h
  exact h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_coefficient_remainder_convolution {c L : ℝ} (hcL : 0 ≤ c * L)
    (q : ℝ) (r jStar : ℕ) (hr : 0 < r) (hj : 0 < jStar)
    {u : ℕ} (hu : u ≠ 0) :
    candidateCoefficient c L q r jStar u =
      ∑ p ∈ (candidateQBand (c * L) 0).filter (fun p => p ∣ u),
        candidateRemainderCoefficient c L q r jStar hr (u / p) := by
  classical
  unfold candidateCoefficient
  rw [candidate_Q_weight_rest_divisor_split c L r jStar hr hj, sum_mul, sum_filter]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpp, hpP⟩ := candidate_Q_zero_prime_outside_pool hcL hp
  have hdiv := @prime_dvd_primePoolFreePart_iff
    ((candidatePIndices c L).biUnion (candidatePBand (c * L))) p u hpp hpP
  by_cases hpu : p ∣ u
  · rw [if_pos (hdiv.mpr hpu), if_pos hpu]
    unfold candidateRemainderCoefficient
    rw [primePoolFreePart_div_prime_of_not_mem hpp hpP hu hpu,
      candidate_marked_weight_div_Q_zero hcL q hp hpu]
  · rw [if_neg (fun h => hpu (hdiv.mp h)), if_neg hpu, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_rest_weight_zero_at_zero (c L : ℝ) (r jStar : ℕ) (hr : 0 < r) :
    candidateQRestWeight c L r jStar hr 0 = 0 := by
  classical
  unfold candidateQRestWeight orderedSlotWeight
  apply sum_eq_zero
  intro x _
  apply if_neg
  change (∏ slot, (x slot).val) ≠ 0
  apply prod_ne_zero_iff.mpr
  intro slot _
  exact candidate_Q_slot_nonzero c L r jStar slot.val (x slot).property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_remainder_coefficient_zero_at_zero (c L q : ℝ)
    (r jStar : ℕ) (hr : 0 < r) :
    candidateRemainderCoefficient c L q r jStar hr 0 = 0 := by
  unfold candidateRemainderCoefficient primePoolFreePart
  rw [Nat.zero_div, candidate_Q_rest_weight_zero_at_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_coefficient_remainder_convolution_all {c L : ℝ} (hcL : 0 ≤ c * L)
    (q : ℝ) (r jStar : ℕ) (hr : 0 < r) (hj : 0 < jStar) (u : ℕ) :
    candidateCoefficient c L q r jStar u =
      ∑ p ∈ (candidateQBand (c * L) 0).filter (fun p => p ∣ u),
        candidateRemainderCoefficient c L q r jStar hr (u / p) := by
  by_cases hu : u = 0
  · subst u
    have hz : candidateCoefficient c L q r jStar 0 = 0 := by
      unfold candidateCoefficient primePoolFreePart
      rw [Nat.zero_div, candidate_Q_weight_zero_at_zero, zero_mul]
    rw [hz]
    symm
    exact sum_eq_zero (fun p _ => by
      rw [Nat.zero_div, candidate_remainder_coefficient_zero_at_zero])
  · exact candidate_coefficient_remainder_convolution hcL q r jStar hr hj hu
end Bounty
end
section
open Filter
namespace Bounty
section
variable
  {a eta theta K C : ℝ}
  (ha : 0 < a)
  (heta : 0 < eta)
  (htheta : theta < 1 / 2)
  (hK : 0 ≤ K)
  (hC : 0 ≤ C)
  (D B : ℝ)
include a eta theta K C ha heta htheta hK hC D B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_large_sieve_profile_decay  :
    ∀ᶠ L : ℝ in atTop,
      (L ^ D * Real.exp (K * Real.sqrt L)) *
        (C * Real.exp ((1 - eta) * L) +
          2 * C * Real.exp ((1 - a / 2) * L) +
            Real.sqrt C * Real.exp ((theta + 1 / 2) * L)) ≤
        Real.exp L * L ^ (-B) := by
  have h1 := eventually_exp_neg_rpow_mul_rpow_mul_exp_sqrt_le
    (by norm_num : (1/2 : ℝ) < 1) heta hK D (B + 1)
  have h2 := eventually_exp_neg_rpow_mul_rpow_mul_exp_sqrt_le
    (by norm_num : (1/2 : ℝ) < 1) (half_pos ha) hK D (B + 1)
  have h3 := eventually_exp_neg_rpow_mul_rpow_mul_exp_sqrt_le
    (by norm_num : (1/2 : ℝ) < 1) (sub_pos.mpr htheta) hK D (B + 1)
  filter_upwards [h1, h2, h3, eventually_ge_atTop (3 * C + Real.sqrt C),
    eventually_gt_atTop (0 : ℝ)] with L h1 h2 h3 hCL hL
  simp only [Real.rpow_one] at h1 h2 h3
  have he (d : ℝ) : Real.exp ((1 - d) * L) = Real.exp L * Real.exp (-d * L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsum := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h1 hC)
      (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)))
    (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg C))
  have hcoeff : (3 * C + Real.sqrt C) * L ^ (-(B + 1)) ≤ L ^ (-B) := by
    calc
      _ ≤ L * L ^ (-(B + 1)) :=
        mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg hL.le _)
      _ = _ := by
        nth_rw 1 [← Real.rpow_one L]
        rw [← Real.rpow_add hL]
        congr 1
        ring
  calc
    _ = Real.exp L *
        (C * ((Real.exp (-eta * L) * L ^ D) * Real.exp (K * Real.sqrt L)) +
          (2 * C) * ((Real.exp (-(a / 2) * L) * L ^ D) * Real.exp (K * Real.sqrt L)) +
          Real.sqrt C * ((Real.exp (-(1 / 2 - theta) * L) * L ^ D) *
            Real.exp (K * Real.sqrt L))) := by
      rw [he eta, he (a / 2), show theta + 1 / 2 = 1 - (1 / 2 - theta) by ring,
        he (1 / 2 - theta)]
      ring
    _ ≤ Real.exp L * ((3 * C + Real.sqrt C) * L ^ (-(B + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg L)
      convert hsum using 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoeff (Real.exp_nonneg L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_large_sieve_subexponential_energy_bound  :
    ∀ᶠ L : ℝ in atTop, ∀ P U R E F : ℝ,
      Real.exp (a * L) ≤ P → Real.exp (a * L) ≤ U →
      P * U ≤ C * Real.exp L →
      Real.exp (eta * L) ≤ R → R ≤ Real.exp (theta * L) →
      0 ≤ F → E ≤ P * Real.exp (K * Real.sqrt L) →
      F ≤ U * Real.exp (K * Real.sqrt L) →
      (L ^ D / R) * Real.sqrt ((P + R ^ 2) * (U + R ^ 2) * E * F) ≤
        Real.exp L * L ^ (-B) := by
  filter_upwards [eventually_large_sieve_profile_decay ha heta htheta hK hC D B,
    eventually_gt_atTop (0 : ℝ)] with L hdecay hL
  intro P U R E F hP hU hPU hRlo hRhi hF hEP hFU
  have hP0 : 0 ≤ P := (Real.exp_pos _).le.trans hP
  have hU0 : 0 ≤ U := (Real.exp_pos _).le.trans hU
  have hR0 : 0 < R := (Real.exp_pos _).trans_le hRlo
  calc
    _ ≤ (L ^ D / R) * (Real.exp (K * Real.sqrt L) *
        Real.sqrt ((P + R ^ 2) * (U + R ^ 2) * P * U)) :=
      mul_le_mul_of_nonneg_left
        (large_sieve_energy_factor hP0 hU0 hF (Real.exp_nonneg _) hEP hFU)
        (div_nonneg (Real.rpow_nonneg hL.le _) hR0.le)
    _ = (L ^ D * Real.exp (K * Real.sqrt L)) *
        (Real.sqrt ((P + R ^ 2) * (U + R ^ 2) * P * U) / R) := by ring
    _ ≤ (L ^ D * Real.exp (K * Real.sqrt L)) *
        (C * Real.exp ((1 - eta) * L) +
          2 * C * Real.exp ((1 - a / 2) * L) +
            Real.sqrt C * Real.exp ((theta + 1 / 2) * L)) :=
      mul_le_mul_of_nonneg_left
        (large_sieve_exponential_ranges hC hP hU hPU hRlo hRhi) (by positivity)
    _ ≤ _ := hdecay
end
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_nat_dyadic_prefix {U : ℝ} (hU : 1 ≤ U)
    (T : Finset ℕ) (hT : ∀ n ∈ T, (n : ℝ) ≤ U) :
    T ⊆ range (2 ^ (⌊U⌋₊.log2 + 1)) ∧
      ∀ n ∈ range (2 ^ (⌊U⌋₊.log2 + 1)), (n : ℝ) ≤ 2*U := by
  have hfloor : 0 < ⌊U⌋₊ := Nat.floor_pos.mpr hU
  obtain ⟨hlower, hupper⟩ := (Nat.log2_eq_iff hfloor.ne').mp (rfl : ⌊U⌋₊.log2 = ⌊U⌋₊.log2)
  have hpow : 2 ^ (⌊U⌋₊.log2 + 1) ≤ 2*⌊U⌋₊ := by
    rw [pow_succ]
    omega
  constructor
  · intro n hn
    apply mem_range.mpr
    exact (Nat.le_floor (hT n hn)).trans_lt hupper
  · intro n hn
    have hnle : n ≤ 2*⌊U⌋₊ := (mem_range.mp hn).le.trans hpow
    have hcast : (n : ℝ) ≤ 2*(⌊U⌋₊ : ℝ) := by exact_mod_cast hnle
    exact hcast.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hU)) (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_window_dyadic_prefix_cost :
    ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, 1 ≤ U → U ≤ 32*Real.exp L →
      (⌊U⌋₊.log2 + 1 + 1 : ℝ) ≤ L^2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.log 32),
    eventually_ge_atTop (2/Real.log 2 + 2)] with L hL h32 hcost
  intro U hU hUL
  have hfloor : 0 < (⌊U⌋₊ : ℝ) := by exact_mod_cast (Nat.floor_pos.mpr hU)
  have hfl : (⌊U⌋₊ : ℝ) ≤ 32*Real.exp L :=
    (Nat.floor_le (zero_le_one.trans hU)).trans hUL
  have hlog : Real.log (⌊U⌋₊ : ℝ) ≤ 2*L := by
    have h := Real.log_le_log hfloor hfl
    rw [Real.log_mul (by norm_num : (32 : ℝ) ≠ 0) (Real.exp_ne_zero L), Real.log_exp] at h
    linarith
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ Real.log (⌊U⌋₊ : ℝ)/Real.log 2 + 2 := by
      have h := dyadic_log_count_le_log ⌊U⌋₊
      linarith
    _ ≤ 2*L/Real.log 2 + 2 := by
      exact add_le_add (div_le_div_of_nonneg_right hlog htwo.le) le_rfl
    _ ≤ 2*L/Real.log 2 + 2*L := by linarith
    _ = (2/Real.log 2 + 2)*L := by ring
    _ ≤ L^2 := by nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem window_dyadic_prefactor_le {L R : ℝ} (K : ℕ)
    (hR : 0 < R) (hK : (K + 1 : ℝ) ≤ L^2)
    (hL : 4*(6 + 8*Real.pi) ≤ L) :
    2*(K + 1 : ℝ)*((6 + 8*Real.pi)/(R/2)) ≤ L^3/R := by
  have hpi : 0 ≤ 4*(6 + 8*Real.pi) := by positivity
  calc
    _ = (4*(6 + 8*Real.pi)*(K + 1 : ℝ))/R := by ring
    _ ≤ (4*(6 + 8*Real.pi)*L^2)/R := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK hpi) hR.le
    _ ≤ (L*L^2)/R := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL (sq_nonneg L)) hR.le
    _ = _ := by ring
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalMarkObservation {K : Type*} {N J : ℕ} (P : Fin N → Finset ℕ)
    (ell : ℕ) (C : K → Fin N → Finset (Fin J)) :=
  PhysicalPermutations (Fin N) J ell ⊕ Option (Σ j : K, PhysicalAuxLabels P (C j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullEventObservation {I K : Type*} {N J ell B : ℕ}
    {P : Fin N → Finset ℕ} (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
    (before after : Fin N → Finset (Fin J)) :
    (tag : Option (I ⊕ K)) →
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B) →
    FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) tag s.2 →
      PhysicalMarkObservation P ell C
  | none, _, e => .inl ((physicalTransitionPermutationEquiv before after).symm e.down)
  | some (.inl _), _, _ => .inr none
  | some (.inr j), _, e => .inr (some ⟨j, e.1⟩)
end Bounty
end
section
namespace Bounty
section Recorded
variable {K X O : Type*} (E : K → X → Type*)
  (target : ∀ k x, E k x → X) (phase : ∀ k x, E k x → ℂ)
  (observe : ∀ k x, E k x → O)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteRecordedPathPhase (ks : List K) (initial : X → List O)
    (F : List O → X → ℂ) (x : X) (p : FiniteEventPath E target ks x) : ℂ :=
  finiteEventLocalPhase (fun k (s : List O × X) => E k s.2)
    (finiteLedgerEventTarget E target (finiteObservationLedgerUpdate E observe))
    (fun k s => phase k s.2) ks (initial x, x)
    ((finiteLedgerEventPathEquiv E target (finiteObservationLedgerUpdate E observe)
      ks (initial x) x).symm p) *
      F (initial x ++ finiteEventPathObservations E target observe ks x p)
        (finiteEventPathTerminal E target ks x p)
variable [∀ k x, Fintype (E k x)] (weight : ∀ k x, E k x → ℝ)
end Recorded
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Full
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (L R : PhysicalMarkLists P J ell)
  (H : (g : Fin N) → Finset ↥(P g))
  (q : (g : Fin N) → BoundedOrderedTuple
    (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_auxiliary_observed_rows
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (ω : ∀ _c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
    (F : PhysicalAuxLabels P C → GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ) :
    let S := fun g => physicalFullSharedIndices (ell := ell) (C g)
    let x := physicalFullMemoryState C L q
    let c := (productActiveMemorySplit S B x).1
    (∑ aux : PhysicalAuxLabels P C, (ω c aux : ℂ) *
      if physicalListAdmissible C aux L R then
        jointRawTensorCutoff B (physicalFullEdgeRawRow (B := B) C k L R β ρ V aux) (F aux)
          (fun g => (H g, boundedOrderedTupleToFinite (q g))) else 0) =
    ∑ e : PhysicalFullEdgeEvent C k x,
      (fullActiveEdgeEventWeight (fun g (p : ↥(P g)) => p.val) S B
        (fun _ => PhysicalAuxLabels P C) (physicalFullEdgeDelta C k) (physicalFullEdgeD C)
        ω (fun g p => β g p / V g) ρ V x e : ℂ) * physicalFullEdgePhase C k L R H q e *
      F e.1 (fullEdgeLedgerRawTarget (fun g (p : ↥(P g)) => p.val) S B
        (fun _ => PhysicalAuxLabels P C) (physicalFullEdgeDelta C k) (physicalFullEdgeD C) H x e) := by
  exact full_edge_ledger_observed_rows (fun g (p : ↥(P g)) => p.val)
    (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
    (physicalFullEdgeDelta C k) (physicalFullEdgeD C)
    (fun g => ((productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
      (physicalFullMemoryState C R q)).2 g).1) H (physicalFullMemoryState C L q)
    β ρ V ω (fun aux => physicalListAdmissible C aux L R)
    (physicalFullEdgeRawRow (B := B) C k L R β ρ V)
    (fun aux ha g K => physical_full_edge_local_row C k L R β ρ V aux ha hP hdis H q g K) F
end Full
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {G : Type*} {P Z : G → Type*} {M : G → ℕ} {b B : ℕ} (h : b ≤ B)
end
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicConductorRange_scale_bounds (c L : ℝ) (N h k : ℕ)
    (hk : k ∈ dyadicNatIndices
      (Icc (max 2 (⌊Real.exp (c * L / 512)⌋₊ + 1)) (N / h))) :
    Real.exp (c * L / 512) < (2 : ℝ) ^ (k + 1) ∧
      (2 : ℝ) ^ (k + 1) ≤ 2 * (N : ℝ) ∧
      1 ≤ (2 : ℝ) ^ (k + 1) := by
  obtain ⟨f, hf⟩ := (dyadicNatBucket_nonempty_iff _ k).mpr hk
  have hfmem := (mem_dyadicNatBucket _ k f).mp hf
  have hfI := mem_Icc.mp hfmem.1
  have hf2 : 2 ≤ f := (le_max_left _ _).trans hfI.1
  have hfloor : ⌊Real.exp (c * L / 512)⌋₊ < f := by
    have := (le_max_right _ _).trans hfI.1
    omega
  have hexpf : Real.exp (c * L / 512) < (f : ℝ) :=
    (Nat.floor_lt (Real.exp_pos _).le).mp hfloor
  have hsc := dyadicNatBucket_upper_scale_real _
    (fun n hn => by have := (le_max_left _ _).trans (mem_Icc.mp hn).1; omega) hf
  have hfN : f ≤ N := hfI.2.trans (Nat.div_le_self _ _)
  have hfNreal : (f : ℝ) ≤ N := by exact_mod_cast hfN
  have hf2real : (2 : ℝ) ≤ f := by exact_mod_cast hf2
  exact ⟨hexpf.trans_le hsc.1, hsc.2.trans (by linarith), by linarith [hsc.1]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_two_mul_exp_le_exp {a b : ℝ} (hab : a < b) :
    ∀ᶠ L : ℝ in atTop, 2 * Real.exp (a * L) ≤ Real.exp (b * L) := by
  filter_upwards [eventually_ge_atTop (Real.log 2 / (b - a))] with L hL
  have hlog : Real.log 2 ≤ L * (b - a) :=
    (div_le_iff₀ (sub_pos.mpr hab)).mp hL
  calc
    2 * Real.exp (a * L) = Real.exp (Real.log 2 + a * L) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (b * L) := Real.exp_le_exp.mpr (by nlinarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_dyadicConductorRange_scale_bounds (c : ℝ) {θ : ℝ}
    (hθ : θ < 1 / 2) :
    ∀ᶠ L : ℝ in atTop, ∀ (N h k : ℕ), (N : ℝ) ≤ Real.exp (θ * L) →
      k ∈ dyadicNatIndices
        (Icc (max 2 (⌊Real.exp (c * L / 512)⌋₊ + 1)) (N / h)) →
      Real.exp (c * L / 512) ≤ (2 : ℝ) ^ (k + 1) ∧
        (2 : ℝ) ^ (k + 1) ≤ Real.exp (((θ + 1 / 2) / 2) * L) ∧
        1 ≤ (2 : ℝ) ^ (k + 1) := by
  have hmid : θ < (θ + 1 / 2) / 2 := by linarith
  filter_upwards [eventually_two_mul_exp_le_exp hmid] with L hL
  intro N h k hN hk
  obtain ⟨hlow, hupp, hone⟩ := dyadicConductorRange_scale_bounds c L N h k hk
  exact ⟨hlow.le, hupp.trans ((mul_le_mul_of_nonneg_left hN (by norm_num)).trans hL),
    hone⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_dyadicConductorRange_card_le_linear (c : ℝ) {θ : ℝ}
    (hθ : θ < 1 / 2) :
    ∀ᶠ L : ℝ in atTop, ∀ (N h : ℕ), (N : ℝ) ≤ Real.exp (θ * L) →
      ((dyadicNatIndices
        (Icc (max 2 (⌊Real.exp (c * L / 512)⌋₊ + 1)) (N / h))).card : ℝ) ≤
        (2 / Real.log 2 + 1) * L := by
  filter_upwards [eventually_dyadicNatIndices_card_le_linear,
    eventually_ge_atTop (0 : ℝ)] with L hcount hL
  intro N h hN
  apply hcount N
  · calc
      (N : ℝ) ≤ Real.exp (θ * L) := hN
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ 16 * Real.exp L := by nlinarith [Real.exp_pos L]
  · intro n hn
    exact (mem_Icc.mp hn).2.trans (Nat.div_le_self _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_dyadic_counts_totient_factor_le_pow_five {L x y z : ℝ}
    (hL : 1 ≤ L) (hlog : Real.log 2 ≤ L)
    (hlarge : 4 * primeEulerProductUpperConstant * (2 / Real.log 2 + 1) ^ 3 ≤ L)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hx : x ≤ (2 / Real.log 2 + 1) * L)
    (hy : y ≤ (2 / Real.log 2 + 1) * L)
    (hz : z ≤ (2 / Real.log 2 + 1) * L) :
    (2 * primeEulerProductUpperConstant * Real.log (2 * Real.exp L)) * x * y * z ≤
      L ^ 5 := by
  have hL0 : 0 ≤ L := by linarith
  have hC := primeEulerProductUpperConstant_pos
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxyz : x * y * z ≤
      ((2 / Real.log 2 + 1) * L) * ((2 / Real.log 2 + 1) * L) *
        ((2 / Real.log 2 + 1) * L) := by
    gcongr
  have hfactor : 2 * primeEulerProductUpperConstant * Real.log (2 * Real.exp L) ≤
      4 * primeEulerProductUpperConstant * L := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne', Real.log_exp]
    nlinarith
  calc
    _ = (2 * primeEulerProductUpperConstant * Real.log (2 * Real.exp L)) *
        (x * y * z) := by ring
    _ ≤ (4 * primeEulerProductUpperConstant * L) *
        (((2 / Real.log 2 + 1) * L) * ((2 / Real.log 2 + 1) * L) *
          ((2 / Real.log 2 + 1) * L)) :=
      mul_le_mul hfactor hxyz (mul_nonneg (mul_nonneg hx0 hy0) hz0) (by positivity)
    _ = (4 * primeEulerProductUpperConstant * (2 / Real.log 2 + 1) ^ 3) *
        L ^ 4 := by ring
    _ ≤ L * L ^ 4 := mul_le_mul_of_nonneg_right hlarge (pow_nonneg hL0 _)
    _ = L ^ 5 := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_three_dyadic_counts_totient_factor_le_pow_five :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ ∀ x y z : ℝ,
      0 ≤ x → 0 ≤ y → 0 ≤ z →
      x ≤ (2 / Real.log 2 + 1) * L →
      y ≤ (2 / Real.log 2 + 1) * L →
      z ≤ (2 / Real.log 2 + 1) * L →
      (2 * primeEulerProductUpperConstant * Real.log (2 * Real.exp L)) * x * y * z ≤
        L ^ 5 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.log 2),
    eventually_ge_atTop (4 * primeEulerProductUpperConstant *
      (2 / Real.log 2 + 1) ^ 3)] with L hL hlog hlarge
  exact ⟨by linarith, fun _ _ _ hx0 hy0 hz0 hx hy hz =>
    three_dyadic_counts_totient_factor_le_pow_five hL hlog hlarge hx0 hy0 hz0 hx hy hz⟩
end Bounty
end
section
namespace Bounty
open OAI.Ostmann Complex Set
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_riesz_bound_right_of (b σ : ℝ) (hb : 7 / 8 ≤ b)
    (hbσ : b < σ) (hσ1 : σ < 1) (hZ : PrimitiveZeroFreeRightOf b) :
    ∃ D : ℝ, 0 < D ∧ ∀ (χ : PrimitiveComplexCharacter) (x : ℝ), 2 ≤ x →
      ‖characterRieszMean χ x‖ ≤ D * x ^ σ *
        (1 + Real.log (24 * (χ.modulus : ℝ) * (x ^ 2 + 2))) := by
  obtain ⟨K, C, hK, hC, hrect⟩ := characterRieszMean_rectangle_bound
  refine ⟨(K + 5 + 2 * C) * (36 / (σ - b) ^ 2), by positivity, ?_⟩
  intro χ x hx
  let L : ℝ := 1 + Real.log (24 * (χ.modulus : ℝ) * (x ^ 2 + 2))
  let M : ℝ := (36 / (σ - b) ^ 2) * L
  have hx0 : 0 < x := by linarith
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have hq0 : (0 : ℝ) < χ.modulus := by linarith
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hL : 1 ≤ L := by
    have hh : 1 ≤ 24 * (χ.modulus : ℝ) * (x ^ 2 + 2) := by nlinarith
    have hl := Real.log_nonneg hh
    dsimp [L]
    linarith
  have hmargin : 0 < σ - b := sub_pos.mpr hbσ
  have hmargin1 : σ - b ≤ 1 := by linarith
  have hfactor : 1 ≤ 36 / (σ - b) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hmargin)).mpr
    nlinarith
  have hM : 1 ≤ M := by dsimp [M]; nlinarith
  have hzre (z : ℂ) (hz : z ∈ uIcc σ 2 ×ℂ uIcc (-x ^ 2) (x ^ 2)) :
      σ ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ x ^ 2 := by
    have hz' : z.re ∈ Icc σ 2 ∧ z.im ∈ Icc (-x ^ 2) (x ^ 2) := by
      simpa only [mem_reProdIm, uIcc_of_le (by linarith : σ ≤ 2),
        uIcc_of_le (by nlinarith : -x ^ 2 ≤ x ^ 2)] using hz
    exact ⟨hz'.1.1, hz'.1.2, abs_le.mpr hz'.2⟩
  have hne : ∀ z ∈ uIcc σ 2 ×ℂ uIcc (-x ^ 2) (x ^ 2), χ.L z ≠ 0 := by
    intro z hz
    apply hZ χ z
    linarith [(hzre z hz).1]
  have hbound : ∀ z ∈ uIcc σ 2 ×ℂ uIcc (-x ^ 2) (x ^ 2),
      ‖logDeriv χ.L z‖ ≤ M := by
    intro z hz
    obtain ⟨hzlo, hzhi, hzim⟩ := hzre z hz
    have hh := character_logDeriv_bound_right_of b hb (by linarith) hZ χ
      (ε := σ - b) hmargin hmargin1 z (by linarith) hzhi
    have hl : Real.log (24 * (χ.modulus : ℝ) * (|z.im| + 2)) ≤ L := by
      have hhlog : Real.log (24 * (χ.modulus : ℝ) * (|z.im| + 2)) ≤
          Real.log (24 * (χ.modulus : ℝ) * (x ^ 2 + 2)) := by
        apply Real.log_le_log (by positivity)
        gcongr
      dsimp [L]
      linarith
    dsimp [M]
    exact hh.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hraw := hrect χ x σ 2 (x ^ 2) M (by linarith) (by linarith)
    (by linarith) (by norm_num) le_rfl (by positivity) (by linarith) hne hbound
  rw [Real.rpow_two] at hraw
  have hx24 : x ^ 2 ≤ (x ^ 2) ^ 2 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
  have hquot : M * x ^ 2 / (x ^ 2) ^ 2 ≤ M := by
    apply (div_le_iff₀ (by positivity : 0 < (x ^ 2) ^ 2)).mpr
    exact mul_le_mul_of_nonneg_left hx24 (by linarith)
  have hquot0 : 0 ≤ M * x ^ 2 / (x ^ 2) ^ 2 := by positivity
  have herr : 2 * (M * x ^ 2 / (x ^ 2) ^ 2) * (2 - σ) ≤ 3 * M := by
    nlinarith
  have htail : 2 * (1 / (2 - 1) + C) * x ^ 2 / x ^ 2 = 2 * (1 + C) := by
    field_simp
    ring
  rw [htail] at hraw
  have hp : 1 ≤ x ^ σ := Real.one_le_rpow (by linarith) (by linarith)
  have hscale : M ≤ M * x ^ σ := by nlinarith
  have hone : 1 ≤ M * x ^ σ := by nlinarith
  calc
    _ ≤ K * M * x ^ σ + 3 * M + 2 * (1 + C) := by linarith
    _ ≤ K * M * x ^ σ + 3 * (M * x ^ σ) +
        2 * (1 + C) * (M * x ^ σ) := by
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ 3 by norm_num))
      · simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hone (show 0 ≤ 2 * (1 + C) by positivity)
    _ = _ := by dsimp [M, L]; ring
end Bounty
end
section
open scoped BigOperators Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped BigOperators Classical
namespace Bounty
variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_active_four_partition (active A B : Finset I)
    (hA : A ⊆ active) (hB : B ⊆ active) (hAB : Disjoint A B) :
    Disjoint (active \ (A ∪ B)) A ∧
    Disjoint (active \ (A ∪ B)) B ∧
    Disjoint (active \ (A ∪ B)) activeᶜ ∧
    Disjoint A B ∧ Disjoint A activeᶜ ∧ Disjoint B activeᶜ ∧
    (active \ (A ∪ B)) ∪ A ∪ B ∪ activeᶜ = univ := by
  refine ⟨?_, ?_, ?_, hAB, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr (fun i hi ha => (mem_sdiff.mp hi).2 (mem_union_left B ha))
  · exact disjoint_left.mpr (fun i hi hb => (mem_sdiff.mp hi).2 (mem_union_right A hb))
  · exact disjoint_left.mpr (fun i hi ht => (mem_compl.mp ht) (mem_sdiff.mp hi).1)
  · exact disjoint_left.mpr (fun i hi ht => (mem_compl.mp ht) (hA hi))
  · exact disjoint_left.mpr (fun i hi ht => (mem_compl.mp ht) (hB hi))
  · ext i
    by_cases hi : i ∈ active <;> by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;>
      simp [hi, hiA, hiB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteFourPartitionFill (S A B T : Finset I) (hcover : S ∪ A ∪ B ∪ T = univ)
    (s : ∀ i : S, X i.1) (a : ∀ i : A, X i.1)
    (b : ∀ i : B, X i.1) (t : ∀ i : T, X i.1) (i : I) : X i :=
  if hiS : i ∈ S then s ⟨i, hiS⟩ else
  if hiA : i ∈ A then a ⟨i, hiA⟩ else
  if hiB : i ∈ B then b ⟨i, hiB⟩ else
  t ⟨i, by
    have hi : i ∈ S ∪ A ∪ B ∪ T := by rw [hcover]; exact mem_univ i
    simpa only [mem_union, hiS, hiA, hiB, false_or] using hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_four_partition_fill_s (S A B T : Finset I) (hcover : S ∪ A ∪ B ∪ T = univ)
    (s : ∀ i : S, X i.1) (a : ∀ i : A, X i.1)
    (b : ∀ i : B, X i.1) (t : ∀ i : T, X i.1) :
    finiteCoordinateRestrict S (finiteFourPartitionFill S A B T hcover s a b t) = s := by
  funext i
  simp only [finiteCoordinateRestrict, finiteFourPartitionFill, dif_pos i.property]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_four_partition_fill_a (S A B T : Finset I) (hcover : S ∪ A ∪ B ∪ T = univ)
    (hSA : Disjoint S A) (s : ∀ i : S, X i.1) (a : ∀ i : A, X i.1)
    (b : ∀ i : B, X i.1) (t : ∀ i : T, X i.1) :
    finiteCoordinateRestrict A (finiteFourPartitionFill S A B T hcover s a b t) = a := by
  funext i
  have hiS : i.1 ∉ S := fun hi => disjoint_left.mp hSA hi i.property
  simp only [finiteCoordinateRestrict, finiteFourPartitionFill, dif_neg hiS, dif_pos i.property]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_four_partition_fill_b (S A B T : Finset I) (hcover : S ∪ A ∪ B ∪ T = univ)
    (hSB : Disjoint S B) (hAB : Disjoint A B)
    (s : ∀ i : S, X i.1) (a : ∀ i : A, X i.1)
    (b : ∀ i : B, X i.1) (t : ∀ i : T, X i.1) :
    finiteCoordinateRestrict B (finiteFourPartitionFill S A B T hcover s a b t) = b := by
  funext i
  have hiS : i.1 ∉ S := fun hi => disjoint_left.mp hSB hi i.property
  have hiA : i.1 ∉ A := fun hi => disjoint_left.mp hAB hi i.property
  simp only [finiteCoordinateRestrict, finiteFourPartitionFill, dif_neg hiS, dif_neg hiA,
    dif_pos i.property]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_four_partition_fill_t (S A B T : Finset I) (hcover : S ∪ A ∪ B ∪ T = univ)
    (hST : Disjoint S T) (hAT : Disjoint A T) (hBT : Disjoint B T)
    (s : ∀ i : S, X i.1) (a : ∀ i : A, X i.1)
    (b : ∀ i : B, X i.1) (t : ∀ i : T, X i.1) :
    finiteCoordinateRestrict T (finiteFourPartitionFill S A B T hcover s a b t) = t := by
  funext i
  have hiS : i.1 ∉ S := fun hi => disjoint_left.mp hST hi i.property
  have hiA : i.1 ∉ A := fun hi => disjoint_left.mp hAT hi i.property
  have hiB : i.1 ∉ B := fun hi => disjoint_left.mp hBT hi i.property
  simp only [finiteCoordinateRestrict, finiteFourPartitionFill, dif_neg hiS, dif_neg hiA,
    dif_neg hiB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteFourPartitionEquiv (S A B T : Finset I)
    (hSA : Disjoint S A) (hSB : Disjoint S B) (hST : Disjoint S T)
    (hAB : Disjoint A B) (hAT : Disjoint A T) (hBT : Disjoint B T)
    (hcover : S ∪ A ∪ B ∪ T = univ) :
    (∀ i, X i) ≃ ((∀ i : S, X i.1) × (∀ i : A, X i.1) ×
      (∀ i : B, X i.1) × (∀ i : T, X i.1)) where
  toFun x := (finiteCoordinateRestrict S x, finiteCoordinateRestrict A x,
    finiteCoordinateRestrict B x, finiteCoordinateRestrict T x)
  invFun q := finiteFourPartitionFill S A B T hcover q.1 q.2.1 q.2.2.1 q.2.2.2
  left_inv x := by
    funext i
    unfold finiteFourPartitionFill
    dsimp only
    split_ifs <;> rfl
  right_inv q := by
    rcases q with ⟨s, a, b, t⟩
    simp only [finite_four_partition_fill_s, finite_four_partition_fill_a S A B T hcover hSA,
      finite_four_partition_fill_b S A B T hcover hSB hAB,
      finite_four_partition_fill_t S A B T hcover hST hAT hBT]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_value_four_partition {M : Type*} [CommMonoid M]
    (v : ∀ i, X i → M) (S A B T : Finset I)
    (hSA : Disjoint S A) (hSB : Disjoint S B) (hST : Disjoint S T)
    (hAB : Disjoint A B) (hAT : Disjoint A T) (hBT : Disjoint B T)
    (hcover : S ∪ A ∪ B ∪ T = univ) (x : ∀ i, X i) :
    (∏ i, v i (x i)) = (∏ i : S, v i.1 (x i.1)) * (∏ i : A, v i.1 (x i.1)) *
      (∏ i : B, v i.1 (x i.1)) * ∏ i : T, v i.1 (x i.1) := by
  rw [prod_coe_sort S (fun i => v i (x i)), prod_coe_sort A (fun i => v i (x i)),
    prod_coe_sort B (fun i => v i (x i)), prod_coe_sort T (fun i => v i (x i))]
  rw [← hcover, prod_union (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨hST, hAT⟩, hBT⟩),
    prod_union (disjoint_union_left.mpr ⟨hSB, hAB⟩), prod_union hSA]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_weight_four_partition (μ : ∀ i, X i → ℝ) (S A B T : Finset I)
    (hSA : Disjoint S A) (hSB : Disjoint S B) (hST : Disjoint S T)
    (hAB : Disjoint A B) (hAT : Disjoint A T) (hBT : Disjoint B T)
    (hcover : S ∪ A ∪ B ∪ T = univ) (x : ∀ i, X i) :
    finiteProductWeight μ x =
      finiteProductWeight (fun i : S => μ i.1) (finiteCoordinateRestrict S x) *
      finiteProductWeight (fun i : A => μ i.1) (finiteCoordinateRestrict A x) *
      finiteProductWeight (fun i : B => μ i.1) (finiteCoordinateRestrict B x) *
      finiteProductWeight (fun i : T => μ i.1) (finiteCoordinateRestrict T x) :=
  finite_product_value_four_partition μ S A B T hSA hSB hST hAB hAT hBT hcover x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_weight_four_fill (μ : ∀ i, X i → ℝ) (S A B T : Finset I)
    (hSA : Disjoint S A) (hSB : Disjoint S B) (hST : Disjoint S T)
    (hAB : Disjoint A B) (hAT : Disjoint A T) (hBT : Disjoint B T)
    (hcover : S ∪ A ∪ B ∪ T = univ)
    (s : ∀ i : S, X i.1) (a : ∀ i : A, X i.1)
    (b : ∀ i : B, X i.1) (t : ∀ i : T, X i.1) :
    finiteProductWeight μ (finiteFourPartitionFill S A B T hcover s a b t) =
      finiteProductWeight (fun i : S => μ i.1) s *
      finiteProductWeight (fun i : A => μ i.1) a *
      finiteProductWeight (fun i : B => μ i.1) b *
      finiteProductWeight (fun i : T => μ i.1) t := by
  rw [finite_product_weight_four_partition μ S A B T hSA hSB hST hAB hAT hBT hcover,
    finite_four_partition_fill_s, finite_four_partition_fill_a S A B T hcover hSA,
    finite_four_partition_fill_b S A B T hcover hSB hAB,
    finite_four_partition_fill_t S A B T hcover hST hAT hBT]
variable [∀ i, Fintype (X i)]
end Bounty
end
section
namespace Bounty
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteThreeWayKernel {C A B : Type*} [DecidableEq C]
    (μ : A → ℝ) (ν : B → ℝ) (H : C → A → B → ℂ)
    (x y : C × A × B) : ℂ :=
  if x.1 = y.1 then ((μ y.2.1 * ν y.2.2 : ℝ) : ℂ) * H x.1 y.2.1 x.2.2 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_three_way_kernel_row {C A B : Type*} [Fintype C] [DecidableEq C]
    [Fintype A] [Fintype B] (μ : A → ℝ) (ν : B → ℝ) (hν : ∑ b, ν b = 1)
    (H : C → A → B → ℂ) (G : C → A → ℂ) (x : C × A × B) :
    (∑ y, finiteThreeWayKernel μ ν H x y * G y.1 y.2.1) =
      ∑ a, (μ a : ℂ) * H x.1 a x.2.2 * G x.1 a := by
  simp only [Fintype.sum_prod_type]
  rw [sum_eq_single x.1]
  · apply sum_congr rfl
    intro a _
    simp only [finiteThreeWayKernel, if_true, Complex.ofReal_mul]
    have hn : (∑ b, (ν b : ℂ)) = 1 := by exact_mod_cast hν
    calc
      _ = ((μ a : ℂ) * H x.1 a x.2.2 * G x.1 a) * ∑ b, (ν b : ℂ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro b _
        ring
      _ = _ := by rw [hn, mul_one]
  · intro c _ hcx
    simp only [finiteThreeWayKernel, Ne.symm hcx, if_false, zero_mul, sum_const_zero]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_three_way_kernel_pairing {C A B : Type*} [Fintype C] [DecidableEq C]
    [Fintype A] [Fintype B] (ρ : C → ℝ) (μ : A → ℝ) (ν : B → ℝ)
    (hμ : ∑ a, μ a = 1) (hν : ∑ b, ν b = 1)
    (H : C → A → B → ℂ) (F : C → B → ℂ) (G : C → A → ℂ) :
    cleanKernelPairing (fun x : C × A × B => ρ x.1 * μ x.2.1 * ν x.2.2)
      (finiteThreeWayKernel μ ν H) (fun x => F x.1 x.2.2) (fun x => G x.1 x.2.1) =
      ∑ c, (ρ c : ℂ) * ∑ a, ∑ b, ((μ a * ν b : ℝ) : ℂ) *
        ((starRingEnd ℂ) (F c b) * G c a * H c a b) := by
  have hr (x : C × A × B) :
      (∑ y, ((ρ x.1 * μ x.2.1 * ν x.2.2 : ℝ) : ℂ) *
        (starRingEnd ℂ) (F x.1 x.2.2) * finiteThreeWayKernel μ ν H x y * G y.1 y.2.1) =
      (((ρ x.1 * μ x.2.1 * ν x.2.2 : ℝ) : ℂ) * (starRingEnd ℂ) (F x.1 x.2.2)) *
        ∑ a, (μ a : ℂ) * H x.1 a x.2.2 * G x.1 a := by
    rw [← finite_three_way_kernel_row μ ν hν H G x, mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  unfold cleanKernelPairing
  simp_rw [hr]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  have hm : (∑ a, (μ a : ℂ)) = 1 := by exact_mod_cast hμ
  have hu (b : B) :
      (∑ a, (((ρ c * μ a * ν b : ℝ) : ℂ) * (starRingEnd ℂ) (F c b)) *
        ∑ a', (μ a' : ℂ) * H c a' b * G c a') =
      ((ρ c * ν b : ℝ) : ℂ) * (starRingEnd ℂ) (F c b) *
        ∑ a', (μ a' : ℂ) * H c a' b * G c a' := by
    calc
      _ = (∑ a, (μ a : ℂ)) * (((ρ c * ν b : ℝ) : ℂ) * (starRingEnd ℂ) (F c b) *
          ∑ a', (μ a' : ℂ) * H c a' b * G c a') := by
        rw [sum_mul]
        apply sum_congr rfl
        intro a _
        push_cast
        ring
      _ = _ := by rw [hm, one_mul]
  simp_rw [hu, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_three_way_raw_pairing {C A B : Type*} [Fintype C]
    [Fintype A] [Fintype B] (ρ : C → ℝ) (μ : A → ℝ) (ν : B → ℝ)
    (phase : C → A → B → ℂ) (F : C → B → ℂ) (G : C → A → ℂ) :
    cleanRawPairing (fun x : C × A × B => ρ x.1 * μ x.2.1 * ν x.2.2)
      (fun x => phase x.1 x.2.1 x.2.2) (fun x => F x.1 x.2.2) (fun x => G x.1 x.2.1) =
      ∑ c, (ρ c : ℂ) * ∑ a, ∑ b, ((μ a * ν b : ℝ) : ℂ) *
        ((starRingEnd ℂ) (F c b) * G c a * phase c a b) := by
  simp only [cleanRawPairing, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  push_cast
  ring
end Bounty
end
section
namespace Bounty
open Finset
open scoped Classical
section
variable
  {A B : Type*}
  [sharedInstance1 : Fintype A]
  [sharedInstance2 : Fintype B]
  (μ : A → ℝ)
  (ν : B → ℝ)
  (KA : A → A → ℂ)
  (KB : B → B → ℂ)
include A B sharedInstance1 sharedInstance2 μ ν KA KB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_pairing_error_mul
    (phase : A → B → ℂ) (f : A → ℂ) (g : B → ℂ) (z : ℂ) :
    finiteTwoKernelPairingError μ ν KA KB (fun a b => z * phase a b) f g =
      z * finiteTwoKernelPairingError μ ν KA KB phase f g := by
  simp only [finiteTwoKernelPairingError, finite_two_kernel_average_mul, mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_shared_phase_error_norm
    (π : A → ℕ) (τ : B → ℕ) (hπ : ∀ a, 0 < π a) (hτ : ∀ b, 0 < τ b)
    (ζ Θ : ℝ) (C : ℕ) (hC : 0 < C) (f : A → ℂ) (g : B → ℂ) :
    ‖finiteTwoKernelPairingError μ ν KA KB
      (fun a b => primeTuplePhase ζ Θ (C * π a * τ b)) f g‖ =
    ‖finiteTwoKernelPairingError μ ν KA KB
      (fun a b => Complex.exp (Complex.I *
        (ζ * Real.log ((π a : ℝ) * τ b) + 2 * Real.pi * ((Θ * C) * ((π a : ℝ) * τ b)) : ℝ))) f g‖ := by
  have he : (fun a b => primeTuplePhase ζ Θ (C * π a * τ b)) =
      fun a b => physicalPhase ζ C * primeTuplePhase ζ (Θ * C) (π a * τ b) := by
    funext a b
    rw [Nat.mul_assoc, prime_tuple_phase_shared_mul ζ Θ C (π a * τ b) hC
      (Nat.mul_pos (hπ a) (hτ b))]
  rw [he, finite_two_kernel_pairing_error_mul, norm_mul, physical_phase_norm, one_mul]
  congr 2
  funext a b
  rw [prime_tuple_phase_eq_exp]
  congr 1
  push_cast
  ring
end
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_cell_error_profile_le {a K : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (S B : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      K*(Real.exp (-L^(1/8 : ℝ)) + L^(S+1)*Real.exp (-(a/2)*L)) ≤ L^(-B) := by
  have hfirst := eventually_exp_neg_rpow_mul_rpow_le
    (by norm_num : (0 : ℝ) < 1/8) (by norm_num : (0 : ℝ) < 1) 0 (B+1)
  have hsecond := eventually_exp_neg_rpow_mul_rpow_le
    (by norm_num : (0 : ℝ) < 1) (half_pos ha) (S+1) (B+1)
  filter_upwards [hfirst, hsecond, eventually_ge_atTop (2*K),
    eventually_gt_atTop (0 : ℝ)] with L hfirstL hsecondL hconst hL
  simp only [neg_one_mul, Real.rpow_zero, mul_one] at hfirstL
  simp only [Real.rpow_one] at hsecondL
  calc
    _ ≤ K*(L^(-(B+1)) + L^(-(B+1))) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact add_le_add hfirstL (by simpa only [mul_comm] using hsecondL)
    _ = (2*K)*L^(-(B+1)) := by ring
    _ ≤ L*L^(-(B+1)) :=
      mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hL.le _)
    _ = L^(-B) := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_cell_order_error_le {a K : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (S B : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      K*(Real.exp (-(roughCellSieveOrder L : ℝ)) +
        L^(S+1)*Real.exp (-(a/2)*L)) ≤ L^(-B) := by
  filter_upwards [eventually_rough_cell_error_profile_le ha hK S B,
    eventually_ge_atTop (1 : ℝ)] with L hprofile hL
  apply le_trans _ hprofile
  apply mul_le_mul_of_nonneg_left _ hK
  exact add_le_add (rough_cell_sieve_order_exponential_le hL) le_rfl
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_sqrt_avoidance_product_lower {L : ℝ} (hL : 1 ≤ L)
    (hlog : Real.log 2 ≤ L) :
    1 / ((4 * primeEulerProductUpperConstant) * L) ≤
      ∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1 - 1 / (p : ℝ)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hC := primeEulerProductUpperConstant_pos
  have hsqrt : Real.sqrt L ≤ L := Real.sqrt_le_self_iff.mpr (Or.inr hL)
  have hbound := finite_prime_avoidance_product_lower
    (primeBand 0 (Real.exp (Real.sqrt L))) (fun _ hp => small_prime_pool_prime hp)
    (Real.one_le_exp_iff.mpr (Real.sqrt_nonneg L))
    (fun _ hp => small_prime_pool_le (Real.exp_nonneg _) hp)
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hbound
  apply le_trans _ hbound
  apply one_div_le_one_div_of_le
  · have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_length_lower {L Y : ℝ} (hY : 0 ≤ Y) (S : ℝ) :
    Y * L^(-S) ≤ Real.exp (L^(-S)) * Y - Y := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (L^(-S))) hY
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_logarithmic_cell_main_term_lower {L Y : ℝ} (hL : 1 ≤ L)
    (hlog : Real.log 2 ≤ L) (hY : 0 ≤ Y) (S : ℝ) :
    Y / ((4 * primeEulerProductUpperConstant) * L^(S + 1)) ≤
      (Real.exp (L^(-S)) * Y - Y) *
        (∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1 - 1 / (p : ℝ))) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hC := primeEulerProductUpperConstant_pos
  have hlen := logarithmic_cell_length_lower (L := L) hY S
  have hV := rough_sqrt_avoidance_product_lower hL hlog
  have hV0 := (finite_prime_avoidance_product_pos
    (primeBand 0 (Real.exp (Real.sqrt L))) (fun _ hp => small_prime_pool_prime hp)).le
  have hlen0 : 0 ≤ Real.exp (L^(-S)) * Y - Y :=
    (mul_nonneg hY (Real.rpow_nonneg hL0.le _)).trans hlen
  have hmain := mul_le_mul hlen hV (by positivity) hlen0
  apply le_trans _ hmain
  apply le_of_eq
  rw [Real.rpow_add hL0, Real.rpow_one, Real.rpow_neg hL0.le]
  field_simp
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def intervalResidueDivisibilityRemainder (A B r u d : ℕ) : ℝ :=
  (((Ioc A B).filter (fun n => n % r = u % r ∧ d ∣ n)).card : ℝ) -
    ((B : ℝ) - A) / (r * d : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coprime_prime_pool_product (P : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPr : ∀ p ∈ P, ¬p ∣ r) :
    r.Coprime (∏ p ∈ P, p) := by
  apply Nat.Coprime.prod_right
  intro p hp
  exact ((hP p hp).coprime_iff_not_dvd.mpr (hPr p hp)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_residue_prime_intersection_moment (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (A B r u : ℕ) (S : Finset ℕ) (hS : S ⊆ P) :
    (∑ _n ∈ ((Ioc A B).filter (fun n => n % r = u % r)).filter
        (fun n => ∀ p ∈ S, p ∣ n), (1 : ℝ)) =
      (((B : ℝ) - A) / r) * (∏ p ∈ S, 1 / (p : ℝ)) +
        intervalResidueDivisibilityRemainder A B r u (∏ p ∈ S, p) := by
  have hfilter : ((Ioc A B).filter (fun n => n % r = u % r)).filter
        (fun n => ∀ p ∈ S, p ∣ n) =
      (Ioc A B).filter (fun n => n % r = u % r ∧ (∏ p ∈ S, p) ∣ n) := by
    rw [filter_filter]
    apply filter_congr
    intro n _
    rw [prime_subset_product_dvd_iff S (fun p hp => hP p (hS hp)) n]
  have hrecip : (∏ p ∈ S, 1 / (p : ℝ)) = 1 / ((∏ p ∈ S, p : ℕ) : ℝ) := by
    simp only [one_div, prod_inv_distrib, Nat.cast_prod]
  rw [hfilter, hrecip]
  simp only [sum_const, nsmul_eq_mul, mul_one, intervalResidueDivisibilityRemainder,
    Nat.cast_mul, div_mul_eq_div_mul_one_div]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_residue_divisibility_remainder_abs_le_one (A B r u d : ℕ)
    (hAB : A ≤ B) (hr : 0 < r) (hd : 0 < d) (hcop : r.Coprime d) :
    |intervalResidueDivisibilityRemainder A B r u d| ≤ 1 :=
  interval_residue_divisibility_error_le_one A B r u d hAB hr hd hcop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_residue_divisibility_remainder_sum_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ℕ) (hPr : ∀ p ∈ P, ¬p ∣ r)
    (A B u : ℕ) (hAB : A ≤ B) (hr : 0 < r) (D : ℝ) (hD : 0 ≤ D) :
    (∑ d ∈ blockSieveModuli P D, |intervalResidueDivisibilityRemainder A B r u d|) ≤ D := by
  have hcop := coprime_prime_pool_product P r hP hPr
  calc
    _ ≤ ∑ _d ∈ blockSieveModuli P D, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hprop := block_sieve_modulus_properties P hP D hd
      exact interval_residue_divisibility_remainder_abs_le_one A B r u d hAB hr hprop.1
        (hcop.of_dvd_right hprop.2.2.2)
    _ = ((blockSieveModuli P D).card : ℝ) := by simp
    _ ≤ ((Icc 1 ⌊D⌋₊).card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset (fun d => d ∣ ∏ p ∈ P, p) (Icc 1 ⌊D⌋₊))
    _ = (⌊D⌋₊ : ℝ) := by simp
    _ ≤ D := Nat.floor_le hD
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def WideSmoothShiftedPrimeSupply : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ σ : ℝ, 0 < σ →
    ∀ᶠ x : ℝ in atTop, ∃ P : Finset ℕ,
      P ⊆ primeBand (2 * x) (33 * x) ∧ x ^ (1 - σ) ≤ (P.card : ℝ) ∧
      ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rescaled_rpow_lower {k σ : ℝ} (hk : 0 < k)
    (hσ : 0 < σ) (a : ℝ) :
    ∀ᶠ y : ℝ in atTop, y ^ (a - σ) ≤ (y / k) ^ (a - σ / 2) := by
  filter_upwards [eventually_const_le_mul_rpow (by linarith : 0 < σ / 2)
    (by norm_num : (0 : ℝ) < 1) (k ^ (a - σ / 2)),
    eventually_gt_atTop (0 : ℝ)] with y hy hy0
  have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hy0.le (a - σ))
  rw [one_mul] at hmul
  have heq : y ^ (a - σ) * y ^ (σ / 2) = y ^ (a - σ / 2) := by
    rw [← Real.rpow_add hy0]
    congr 1
    ring
  rw [heq] at hmul
  rw [Real.div_rpow hy0.le hk.le]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hk _)).mpr hmul
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rpow_le_quarter {δ : ℝ} (hδ : δ < 1) :
    ∀ᶠ y : ℝ in atTop, y ^ δ ≤ y / 4 := by
  filter_upwards [eventually_const_le_mul_rpow (by linarith : 0 < 1 - δ)
    (by norm_num : (0 : ℝ) < 1) 4,
    eventually_gt_atTop (0 : ℝ)] with y hy hy0
  have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hy0.le δ)
  rw [one_mul] at hmul
  have heq : y ^ δ * y ^ (1 - δ) = y := by
    rw [← Real.rpow_add hy0]
    have hexp : δ + (1 - δ) = 1 := by ring
    rw [hexp, Real.rpow_one]
  rw [heq] at hmul
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wide_smooth_supply_rescaled (hS : WideSmoothShiftedPrimeSupply)
    {δ σ : ℝ} (hδ : 0 < δ) (hδsmall : δ < 1 / 4) (hσ : 0 < σ) :
    ∀ᶠ y : ℝ in atTop, ∃ P : Finset ℕ,
      P ⊆ primeBand (y / 4) (5 * y) ∧ y ^ (1 - σ) ≤ (P.card : ℝ) ∧
      ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ y ^ δ := by
  have ht : Tendsto (fun y : ℝ => y / 8) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id
  filter_upwards [ht.eventually (hS δ hδ hδsmall (σ / 2) (by linarith)),
    eventually_rescaled_rpow_lower (by norm_num : (0 : ℝ) < 8) hσ 1,
    eventually_ge_atTop (1 : ℝ)] with y hSy hcard hy
  obtain ⟨P, hP, hN, hsmooth⟩ := hSy
  have hy0 : 0 ≤ y := by linarith
  refine ⟨P, ?_, hcard.trans hN, ?_⟩
  · intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := (mem_primeBand_iff (by positivity) (by positivity) p).mp (hP hp)
    exact (mem_primeBand_iff (by positivity) (by positivity) p).mpr
      ⟨hpp, by linarith, by linarith⟩
  · intro p hp q hq hdiv
    exact (hsmooth p hp q hq hdiv).trans
      (Real.rpow_le_rpow (by positivity) (by linarith : y / 8 ≤ y) hδ.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def WideAmbientPrimeCancellationAt (β : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 16 → ∀ σ : ℝ, 0 < σ →
    ∀ᶠ y : ℝ in atTop, ∀ L : ℕ, 0 < L →
      Real.log (L : ℝ) ≤ y ^ δ * Real.log (5 * y) →
      ∀ χ : DirichletCharacter ℂ L, χ ≠ 1 →
        ‖∑ p ∈ primeBand (y / 4) (5 * y), χ (p : ZMod L)‖ ≤
          y ^ (β + 2 * δ + σ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem powerPrimeReservoir_of_wide_analytic_inputs_at {β : ℝ}
    (hS : WideSmoothShiftedPrimeSupply) (hC : WideAmbientPrimeCancellationAt β)
    {δ σ : ℝ} (hδ : 0 < δ) (hδsmall : δ < 1 / 16) (hσ : 0 < σ) :
    ∀ᶠ y : ℝ in atTop, PowerPrimeReservoirAt β δ σ y := by
  filter_upwards [wide_smooth_supply_rescaled hS hδ (by linarith) hσ,
    hC δ hδ hδsmall σ hσ,
    eventually_unitGroup_log_natLog_le_rpow δ hσ,
    eventually_rpow_le_quarter (by linarith : δ < 1),
    eventually_ge_atTop (1 : ℝ)] with y hSy hCy hGy hquarter hy
  obtain ⟨P, hPS, hPcard, hPsmooth⟩ := hSy
  have hy0 : 0 ≤ y := by linarith
  have hprime : ∀ p ∈ primeBand (y / 4) (5 * y), p.Prime := by
    intro p hp
    exact ((mem_primeBand_iff (by positivity) (by positivity) p).mp hp).1
  have hinterval : ∀ p ∈ primeBand (y / 4) (5 * y),
      y / 4 < (p : ℝ) ∧ (p : ℝ) ≤ 5 * y := by
    intro p hp
    exact ((mem_primeBand_iff (by positivity) (by positivity) p).mp hp).2
  obtain ⟨L, g, hL, hdiv, _, hlog, _, hcompat⟩ :=
    exists_real_smooth_prime_modulus_above_smoothness hy P (primeBand (y / 4) (5 * y))
      hPS hprime (fun p hp => (hinterval p hp).2)
      (fun p hp => hquarter.trans_lt (hinterval p hp).1) hPsmooth
  obtain ⟨hGlog, hGnatlog⟩ := hGy L hL hlog
  refine ⟨L, primeBand (y / 4) (5 * y), P, g, hL, hPS, hprime,
    (fun p hp => (hinterval p hp).2), hdiv,
    (fun p hp => hcompat p (hPS hp)), hPcard, hGlog, hGnatlog, ?_⟩
  intro ξ hξ
  exact unitCharacter_sum_bound_of_dirichlet (primeBand (y / 4) (5 * y)) g hcompat
    (hCy L hL hlog) ξ hξ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_wide_smooth_supply_and_cancellation {β : ℝ} (hβ : β < 1)
    (hS : WideSmoothShiftedPrimeSupply) (hC : WideAmbientPrimeCancellationAt β) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) := by
  apply target_of_power_prime_reservoirs_at hβ
  intro δ hδ hδsmall σ hσ
  exact powerPrimeReservoir_of_wide_analytic_inputs_at hS hC hδ hδsmall hσ
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_raw_step_row_mul {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, AddGroup (R p)] [∀ p, DecidableEq (R p)]
    {a b : P → Bool} (step : GlobalBirthRawStep (R := R) a b)
    (c : ℂ) (F : GlobalBirthHistoryState R → ℂ) (s : GlobalBirthHistoryState R) :
    globalBirthRawStepRow step (fun H q => c * F (H, q)) s.1 s.2 =
      c * globalBirthRawStepRow step (fun H q => F (H, q)) s.1 s.2 := by
  rw [global_birth_raw_step_event_sum step s (fun t => c * F t),
    global_birth_raw_step_event_sum step s F, mul_sum]
  apply sum_congr rfl
  intro e _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_raw_cutoff_mul {N : ℕ} {P : Fin N → Type*}
    {R : (g : Fin N) → P g → Type*} (B : ℕ)
    (c : ℂ) (F : GlobalBirthJointState R → ℂ) :
    globalBirthJointRawCutoff B (fun s => c * F s) =
      fun s => c * globalBirthJointRawCutoff B F s := by
  funext s
  unfold globalBirthJointRawCutoff
  split_ifs <;> simp only [mul_zero]
section
variable
  {N : ℕ}
  {P : Fin N → Type*}
  {R : (g : Fin N) → P g → Type*}
  (B : ℕ)
  (row : (g : Fin N) → (GlobalBirthHistoryState (R g) → ℂ) →
      GlobalBirthHistoryState (R g) → ℂ)
  (hrow : ∀ g c F s, row g (fun t => c * F t) s = c * row g F s)
include N P R B row hrow
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_raw_tensor_cutoff_mul
    (c : ℂ) (F : GlobalBirthJointState R → ℂ) (s : GlobalBirthJointState R) :
    jointRawTensorCutoff B row (fun t => c * F t) s =
      c * jointRawTensorCutoff B row F s := by
  unfold jointRawTensorCutoff
  rw [global_birth_joint_raw_cutoff_mul]
  have he : finTensorRow N row (fun u => c * globalBirthJointRawCutoff B F u) =
      (fun t => c * finTensorRow N row (globalBirthJointRawCutoff B F) t) := by
    funext t
    exact fin_tensor_row_mul_left N row hrow c _ t
  rw [he, global_birth_joint_raw_cutoff_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_raw_tensor_cutoff_zero
    (s : GlobalBirthJointState R) : jointRawTensorCutoff B row (fun _ => 0) s = 0 := by
  simpa only [zero_mul] using joint_raw_tensor_cutoff_mul B row hrow 0 (fun _ => 0) s
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_buchstab_identity {M : Type*} [AddCommMonoid M]
    (S : Finset ℕ) (N : ℕ) (w : ℕ → M) {z : ℝ} (hz : 0 ≤ z)
    (hSlo : ∀ n ∈ S, 2 ≤ n) (hShi : ∀ n ∈ S, n ≤ N)
    (hrough : ∀ n ∈ S, ∀ p ∈ n.primeFactors, z < (p : ℝ)) :
    (∑ n ∈ S, w n) = (∑ n ∈ S.filter Nat.Prime, w n) +
      ∑ p ∈ primeBand z (N : ℝ), ∑ m ∈ buchstabCompositeCofactors S N p, w (p*m) := by
  classical
  let C := S.filter (fun n => ¬n.Prime)
  have hmap : ∀ n ∈ C, n.minFac ∈ primeBand z (N : ℝ) := by
    intro n hn
    have hnS := (mem_filter.mp hn).1
    have hnlo := hSlo n hnS
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hp := Nat.minFac_prime hn1
    apply (mem_primeBand_iff hz (Nat.cast_nonneg N) _).mpr
    refine ⟨hp, hrough n hnS n.minFac ?_, ?_⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn0⟩
    · exact_mod_cast (Nat.minFac_le (by omega : 0 < n)).trans (hShi n hnS)
  have hfib := sum_fiberwise_of_maps_to (s := C) (t := primeBand z (N : ℝ))
    (g := Nat.minFac) hmap w
  have hcomposite : (∑ n ∈ C, w n) =
      ∑ p ∈ primeBand z (N : ℝ), ∑ m ∈ buchstabCompositeCofactors S N p, w (p*m) := by
    rw [← hfib]
    apply sum_congr rfl
    intro p hp
    have hpprime := ((mem_primeBand_iff hz (Nat.cast_nonneg N) p).mp hp).1
    have hfilter : C.filter (fun n => n.minFac = p) = S.filter (fun n => ¬n.Prime ∧ n.minFac = p) := by
      simp only [C, filter_filter]
    rw [hfilter, buchstab_minFac_fiber_image S hpprime hSlo hShi, sum_image]
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hpprime.pos hab
  have hsplit := sum_filter_add_sum_filter_not S Nat.Prime w
  change (∑ n ∈ S.filter Nat.Prime, w n) + (∑ n ∈ C, w n) = ∑ n ∈ S, w n at hsplit
  rw [hcomposite] at hsplit
  exact hsplit.symm
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pairSieveBadResidues (p : ℕ) [NeZero p] (rough banned : Bool) :
    Finset (ZMod p × ZMod p) := by
  classical
  exact Finset.univ.filter (fun v =>
    (rough = true ∧ v.1*v.2 = 0) ∨ (banned = true ∧ v.1*v.2 = 1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pairSieveDensity (p : ℕ) (rough banned : Bool) : ℝ :=
  ((if rough then 2*(p : ℝ)-1 else 0) + (if banned then (p : ℝ)-1 else 0)) / (p : ℝ)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_sieve_density_eq_card (p : ℕ) [Fact p.Prime] (rough banned : Bool) :
    ((pairSieveBadResidues p rough banned).card : ℝ) / (p : ℝ)^2 =
      pairSieveDensity p rough banned := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 1 ≤ p := by omega
  have hp2 : 1 ≤ 2*p := by omega
  have hp3 : 2 ≤ 3*p := by omega
  have h00 : pairSieveBadResidues p false false = ∅ := by
    ext v
    simp [pairSieveBadResidues]
  have h01 : pairSieveBadResidues p false true =
      (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun v => v.1*v.2 = 1) := by
    ext v
    simp [pairSieveBadResidues]
  have h10 : pairSieveBadResidues p true false =
      (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun v => v.1*v.2 = 0) := by
    ext v
    simp [pairSieveBadResidues]
  have h11 : pairSieveBadResidues p true true =
      (Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun v => v.1*v.2 = 0 ∨ v.1*v.2 = 1) := by
    ext v
    simp [pairSieveBadResidues]
  cases rough <;> cases banned
  · simp [h00, pairSieveDensity]
  · rw [h01, prime_mul_one_pair_card]
    simp [pairSieveDensity, Nat.cast_sub hp1]
  · rw [h10, prime_mul_zero_pair_card]
    simp [pairSieveDensity, Nat.cast_sub hp2]
  · rw [h11, prime_zero_or_one_pair_card]
    simp [pairSieveDensity, Nat.cast_sub hp3]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_sieve_density_bounds {p : ℕ} (hp : 3 ≤ p) (rough banned : Bool) :
    0 ≤ pairSieveDensity p rough banned ∧
      pairSieveDensity p rough banned ≤ 7/9 ∧ pairSieveDensity p rough banned ≤ 3/(p : ℝ) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp2 : (0 : ℝ) < (p : ℝ)^2 := sq_pos_of_pos hp0
  have hq : 0 ≤ ((p : ℝ)-3) * (7*(p : ℝ)-6) := mul_nonneg (by linarith) (by linarith)
  cases rough <;> cases banned <;> dsimp [pairSieveDensity] <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals first
    | exact div_nonneg (by linarith) hp2.le
    | apply (div_le_iff₀ hp2).mpr; nlinarith
    | apply (div_le_div_iff₀ hp2 hp0).mpr; nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_sieve_unbanned_rough_factor (p : ℕ) (hp : p ≠ 0) :
    1 - pairSieveDensity p true false = (1 - 1/(p : ℝ))^2 := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  dsimp [pairSieveDensity]
  field_simp
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_sieve_banned_rough_factor_le {p : ℕ} (hp : 3 ≤ p) :
    1 - pairSieveDensity p true true ≤ (1 - 1/(p : ℝ))^3 := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have ht : 0 ≤ 1 - 1/(p : ℝ) := sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith))
  have hid : (1 - 1/(p : ℝ))^3 - (1 - pairSieveDensity p true true) =
      (1/(p : ℝ))^2 * (1 - 1/(p : ℝ)) := by
    dsimp [pairSieveDensity]
    field_simp
    ring
  have hnn := mul_nonneg (sq_nonneg (1/(p : ℝ))) ht
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_sieve_banned_factor_le {p : ℕ} (hp : 3 ≤ p) :
    1 - pairSieveDensity p false true ≤
      (1 - 1/(p : ℝ)) * (1 + 2/(p : ℝ)^2) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have ht : 0 ≤ 1 - 2/(p : ℝ) := sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith))
  have hid : (1 - 1/(p : ℝ)) * (1 + 2/(p : ℝ)^2) -
      (1 - pairSieveDensity p false true) = (1/(p : ℝ))^2 * (1 - 2/(p : ℝ)) := by
    dsimp [pairSieveDensity]
    field_simp
    ring
  have hnn := mul_nonneg (sq_nonneg (1/(p : ℝ))) ht
  linarith
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_count_error_le {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : |a-x| ≤ 1) (hb : |b-y| ≤ 1) :
    |a*b-x*y| ≤ 1+x+y := by
  have hid : a*b-x*y = ((a-x)*(b-y)+x*(b-y))+y*(a-x) := by ring
  have htriangle := (abs_add_le ((a-x)*(b-y)+x*(b-y)) (y*(a-x))).trans
    (add_le_add (abs_add_le ((a-x)*(b-y)) (x*(b-y))) le_rfl)
  rw [← hid] at htriangle
  simp only [abs_mul, abs_of_nonneg hx, abs_of_nonneg hy] at htriangle
  have h1 := mul_le_mul ha hb (abs_nonneg (b-y)) (by norm_num : (0 : ℝ) ≤ 1)
  have h2 := mul_le_mul_of_nonneg_left hb hx
  have h3 := mul_le_mul_of_nonneg_left ha hy
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_residue_pair_count_error (A B C D r u v : ℕ)
    (hAB : A ≤ B) (hCD : C ≤ D) (hr : 0 < r) :
    |(((Finset.product (Ioc A B) (Ioc C D)).filter
        (fun n : ℕ × ℕ => n.1 % r = u % r ∧ n.2 % r = v % r)).card : ℝ) -
      (((B : ℝ)-A)/r) * (((D : ℝ)-C)/r)| ≤
      1 + ((B : ℝ)-A)/r + ((D : ℝ)-C)/r := by
  have hset : (Finset.product (Ioc A B) (Ioc C D)).filter
        (fun n : ℕ × ℕ => n.1 % r = u % r ∧ n.2 % r = v % r) =
      Finset.product ((Ioc A B).filter (fun n : ℕ => n % r = u % r))
        ((Ioc C D).filter (fun n : ℕ => n % r = v % r)) := by
    ext n
    simp only [Finset.product_eq_sprod, mem_filter, mem_product]
    tauto
  rw [hset, Finset.product_eq_sprod, card_product, Nat.cast_mul]
  exact product_count_error_le
    (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hAB)) (Nat.cast_nonneg r))
    (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hCD)) (Nat.cast_nonneg r))
    (interval_residue_error_le_one A B r u hAB hr)
    (interval_residue_error_le_one C D r v hCD hr)
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_probe_subset_card_le {G : Type*} [Fintype G] [DecidableEq G]
    {I : G → Type*} [∀ g, DecidableEq (I g)]
    (r : Finset G) (probes : ∀ g, Finset (I g)) (m : ℕ)
    (hm : ∀ g, (probes g).card ≤ m)
    (U : Finset (Sigma I)) (hU : U ⊆ r.sigma probes) :
    U.card ≤ Fintype.card G * m := by
  calc
    U.card ≤ (univ.sigma probes).card :=
      card_le_card (hU.trans (sigma_mono (subset_univ _) (fun _ => Subset.rfl)))
    _ = ∑ g, (probes g).card := card_sigma _ _
    _ ≤ ∑ _g : G, m := sum_le_sum (fun g _ => hm g)
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_subset_product_log_le {G : Type*} [Fintype G] [DecidableEq G]
    {I : G → Type*} [∀ g, DecidableEq (I g)]
    (P : G → Finset ℕ) (r : Finset G) (probes : ∀ g, Finset (I g)) (m : ℕ)
    (hm : ∀ g, (probes g).card ≤ m)
    {B D L : ℝ} (hB : 0 ≤ B)
    (hpos : ∀ g p, p ∈ P g → 0 < p)
    (hlog : ∀ g p, p ∈ P g → Real.log p ≤ B)
    (hcard : (Fintype.card G : ℝ) ≤ D * Real.log L)
    (U : Finset (Sigma I)) (hU : U ⊆ r.sigma probes)
    (a : ∀ i : U, P i.val.fst) :
    Real.log (∏ i : U, (a i).val : ℕ) ≤ (D * (m : ℝ)) * B * Real.log L := by
  have hp : ∀ i ∈ (univ : Finset U), ((a i).val : ℝ) ≠ 0 := by
    intro i _
    exact_mod_cast (hpos i.val.fst (a i).val (a i).property).ne'
  have hc : (U.card : ℝ) ≤ (Fintype.card G : ℝ) * (m : ℝ) := by
    exact_mod_cast grouped_probe_subset_card_le r probes m hm U hU
  calc
    _ = ∑ i : U, Real.log ((a i).val : ℝ) := by rw [Nat.cast_prod, Real.log_prod hp]
    _ ≤ ∑ _i : U, B := sum_le_sum (fun i _ => hlog i.val.fst (a i).val (a i).property)
    _ = (U.card : ℝ) * B := by simp
    _ ≤ ((Fintype.card G : ℝ) * (m : ℝ)) * B := mul_le_mul_of_nonneg_right hc hB
    _ ≤ ((D * Real.log L) * (m : ℝ)) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg m)) hB
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_subset_product_log_rpow (D s ε : ℝ) (m : ℕ)
    (hs : 0 ≤ s) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop,
    ∀ {G : Type*} [Fintype G] [DecidableEq G]
      {I : G → Type*} [∀ g, DecidableEq (I g)]
      (P : G → Finset ℕ) (r : Finset G) (probes : ∀ g, Finset (I g)),
    (∀ g, (probes g).card ≤ m) →
    (∀ g p, p ∈ P g → 0 < p) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ D * Real.log L →
    ∀ (U : Finset (Sigma I)), U ⊆ r.sigma probes →
    ∀ a : (∀ i : U, P i.val.fst), Real.log (∏ i : U, (a i).val : ℕ) ≤ L ^ (s + ε) := by
  filter_upwards [eventually_mul_rpow_log_add_le_rpow (a := s) (b := s + ε)
    (c := 1) (by linarith) (by linarith) (by norm_num) (D * (m : ℝ)) 0,
    eventually_gt_atTop (0 : ℝ)] with L hbound hL
  intro G _ _ I _ P r probes hm hpos hlog hcard U hU a
  exact (prime_subset_product_log_le P r probes m hm
    (Real.rpow_nonneg hL.le s) hpos hlog hcard U hU a).trans
    (by simpa only [add_zero, one_mul] using hbound)
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_composition_congr_before {S : ℕ → Type*} {V : Type*}
    (row other : ∀ i, (S (i + 1) → V) → S i → V) (n : ℕ)
    (hrow : ∀ i, i < n → ∀ F, row i F = other i F) (F : S n → V) :
    finiteRowComposition row n F = finiteRowComposition other n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finite_row_composition_succ, hrow n (Nat.lt_succ_self n),
      finite_row_composition_succ]
    exact ih (fun i hi => hrow i (Nat.lt_trans hi (Nat.lt_succ_self n))) (other n F)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_visit_three_grouping_constant {X V : Type*}
    (row : ℕ → (X → V) → X → V) (n : ℕ) (F : X → V) :
    finiteRowComposition (S := fun _ => X)
      (finiteRowGrouped (S := fun _ => X) row visitThreeBlockLength) (2 * n + 1) F =
      finiteRowComposition (S := fun _ => X) row (4 * n + 1) F := by
  have h := finite_row_visit_three_grouping (S := fun _ => X) row n F
  simpa only [cast_eq] using h
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Finset ℕ} {Z : G → Type*} [∀ g, Fintype (Z g)] {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMarkMass (μ : (g : G) → ↥(P g) → ℝ) : ℝ :=
  ∑ L : PhysicalMarkLists P J ell, ∏ g, ∏ i : PhysicalSlots J ell, μ g (L g i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_mass_nonneg (μ : (g : G) → ↥(P g) → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) : 0 ≤ physicalMarkMass (J := J) (ell := ell) μ := by
  exact sum_nonneg fun L _ => prod_nonneg fun g _ => prod_nonneg fun i _ => hμ g (L g i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_mass_le (μ : (g : G) → ↥(P g) → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) :
    physicalMarkMass (J := J) (ell := ell) μ ≤ ∏ g, (∑ p, μ g p) ^ (J + ell) := by
  let embed : PhysicalMarkLists P J ell → ((g : G) → PhysicalSlots J ell → ↥(P g)) :=
    fun L g => L g
  have he : Function.Injective embed := by
    intro L R h
    funext g
    apply Function.Embedding.coe_injective
    exact congrFun h g
  let weight := fun L : ((g : G) → PhysicalSlots J ell → ↥(P g)) =>
    ∏ g, ∏ i, μ g (L g i)
  have hw (L) : 0 ≤ weight L :=
    prod_nonneg fun g _ => prod_nonneg fun i _ => hμ g (L g i)
  calc
    physicalMarkMass μ = ∑ L ∈ univ.image embed, weight L := by
      rw [sum_image (fun _ _ _ _ h => he h)]
      rfl
    _ ≤ ∑ L, weight L := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun L _ _ => hw L)
    _ = ∏ g, (∑ p, μ g p) ^ (J + ell) := by
      dsimp [weight]
      rw [← Fintype.prod_sum (fun g (f : PhysicalSlots J ell → ↥(P g)) => ∏ i, μ g (f i))]
      apply prod_congr rfl
      intro g _
      rw [← Fintype.prod_sum (fun (_ : PhysicalSlots J ell) (p : ↥(P g)) => μ g p)]
      simp [PhysicalSlots]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_vacuum_energy_le
    (μ : (g : G) → ↥(P g) → ℝ) (ν : (g : G) → Z g → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (qempty : (g : G) → BoundedOrderedTuple (Z g) B)
    (hq : ∀ g, (qempty g).1.val = 0)
    (F : PhysicalMarkLists P J ell → ((g : G) → BoundedOrderedTuple (Z g) B) → ℂ) :
    (∑ L, (∏ g, ∏ i : PhysicalSlots J ell, μ g (L g i)) * ‖F L qempty‖ ^ 2) ≤
      physicalMarkMemoryEnergy μ ν F := by
  have hweight (g : G) : boundedOrderedMemoryWeight (ν g) (qempty g) = 1 := by
    have hp : (∏ j, ν g ((qempty g).2 j)) = 1 := by
      apply prod_eq_one
      intro i _
      have hi := i.isLt
      have hz := hq g
      omega
    simp [boundedOrderedMemoryWeight, hp, hq]
  apply sum_le_sum
  intro L _
  have h := single_le_sum (f := fun q : (g : G) → BoundedOrderedTuple (Z g) B =>
    (∏ g, (∏ i : PhysicalSlots J ell, μ g (L g i)) *
      boundedOrderedMemoryWeight (ν g) (q g)) * ‖F L q‖ ^ 2)
    (fun q _ => mul_nonneg (prod_nonneg fun g _ =>
      mul_nonneg (prod_nonneg fun i _ => hμ g (L g i))
        (boundedOrderedMemoryWeight_nonneg (ν g) (hν g) (q g))) (sq_nonneg _))
    (mem_univ qempty)
  simpa only [hweight, mul_one] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_vacuum_pairing_energy_le
    (μ : (g : G) → ↥(P g) → ℝ) (ν : (g : G) → Z g → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (qempty : (g : G) → BoundedOrderedTuple (Z g) B)
    (hq : ∀ g, (qempty g).1.val = 0)
    (F : PhysicalMarkLists P J ell → ((g : G) → BoundedOrderedTuple (Z g) B) → ℂ) :
    ‖∑ L, ((∏ g, ∏ i : PhysicalSlots J ell, μ g (L g i) : ℝ) : ℂ) * F L qempty‖ ^ 2 ≤
      physicalMarkMass (J := J) (ell := ell) μ * physicalMarkMemoryEnergy μ ν F := by
  exact (finite_weighted_sum_cauchy univ
    (fun L : PhysicalMarkLists P J ell => ∏ g, ∏ i, μ g (L g i))
    (fun L _ => prod_nonneg fun g _ => prod_nonneg fun i _ => hμ g (L g i))
    (fun L => F L qempty)).trans (mul_le_mul_of_nonneg_left
      (physical_mark_vacuum_energy_le μ ν hμ hν qempty hq F)
      (physical_mark_mass_nonneg μ hμ))
end Physical
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Expectation
variable {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ}
  [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_vertex_expectation_zero_of_incompatible
    (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (labels : ℕ → PhysicalMarkLists P J ell) (visits : Finset ℕ)
    (offset : ℕ → ℤ) (q : ℕ → ℝ)
    (h : ¬ ∃ r : PhysicalResidues P, physicalResiduePathCompatible labels visits offset r) :
    poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) univ visits
      (fun p => visits.filter (fun j => p ∈ physicalMarkedPrimes (labels j)))
      (fun p j => -(offset j : ZMod p.2.val)) (fun j => 1 - q j) = 0 := by
  rw [← physical_residue_vertex_expectation hP hprime]
  apply sum_eq_zero
  intro r _
  rw [physical_residue_vertex_product_zero_of_incompatible labels visits offset q r
    (fun hr => h ⟨r, hr⟩), mul_zero]
end Expectation
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section FinitePath
variable {G I : Type*} [Fintype G] [DecidableEq G]
  {P : G → Finset ℕ} {J ell : ℕ} {patterns : Finset I}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFinitePathResidueCompatible
    (C : I → G → Finset (Fin J)) (k : ℕ → I → ℤ)
    (N : ℕ) (r : PhysicalResidues P) (L₀ : PhysicalMarkLists P J ell)
    (p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) : Prop :=
  physicalResiduePathCompatible (finitePathMarks L₀ p) (range (N + 2))
    (physicalBareOffset C k (finitePathLabels p) (finitePathMarks L₀ p) (N + 1)) r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] in
theorem physical_finite_path_residue_compatible_iff
    (C : I → G → Finset (Fin J)) (k : ℕ → I → ℤ)
    (N : ℕ) (r : PhysicalResidues P) (L₀ : PhysicalMarkLists P J ell)
    (p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    physicalFinitePathResidueCompatible C k N r L₀ p ↔
      ∀ j : Fin (N + 2), ∀ a ∈ physicalMarkedPrimes (finitePathMarks L₀ p j.val),
        r a = -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L₀ p)
          (N + 1) j.val : ZMod a.2.val) := by
  exact physical_residue_path_compatible_range_iff _ _ _ _
variable (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hprime : ∀ g p, p ∈ P g → p.Prime)
  (V : G → ℝ) (C : I → G → Finset (Fin J)) {q : ℝ} (hq : 0 ≤ q)
  (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (N : ℕ) (r : PhysicalResidues P) (L₀ : PhysicalMarkLists P J ell)
include hP hprime hq
end FinitePath
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev RepeatedBigFlatIndex (G : Type*) (J ell : ℕ) :=
  Sigma (fun _ : G => PhysicalSlots J ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeatedBigFlatEquiv {G : Type*} (P : G → Finset ℕ) (J ell : ℕ) :
    RepeatedBigLists P J ell ≃ (∀ i : RepeatedBigFlatIndex G J ell, P i.1) :=
  finiteGroupFlattenEquiv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeatedBigFlatActive {G : Type*} [Fintype G] (J ell : ℕ) :
    Finset (RepeatedBigFlatIndex G J ell) :=
  univ.sigma (fun _ => (univ : Finset (Fin J)).map Function.Embedding.inl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeatedBigFlatShared {G : Type*} [Fintype G] {J ell : ℕ}
    (C : G → Finset (Fin J)) : Finset (RepeatedBigFlatIndex G J ell) :=
  univ.sigma (fun g => physicalSharedSlots (ell := ell) (C g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigFlatActive_mem_inl {G : Type*} [Fintype G] (J ell : ℕ)
    (g : G) (j : Fin J) : (⟨g, Sum.inl j⟩ : RepeatedBigFlatIndex G J ell) ∈ repeatedBigFlatActive J ell := by
  simp [repeatedBigFlatActive]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigFlatActive_not_mem_inr {G : Type*} [Fintype G] (J ell : ℕ)
    (g : G) (j : Fin ell) : (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ repeatedBigFlatActive J ell := by
  simp [repeatedBigFlatActive]
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (g : G)
include G sharedInstance1 J ell C g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigFlatShared_mem_iff  (s : PhysicalSlots J ell) :
    (⟨g, s⟩ : RepeatedBigFlatIndex G J ell) ∈ repeatedBigFlatShared C ↔
      ¬ repeatedBigUnshared C g s := by
  cases s <;> simp [repeatedBigFlatShared, physicalSharedSlots, repeatedBigUnshared]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigFlatShared_mem_inl  (j : Fin J) :
    (⟨g, Sum.inl j⟩ : RepeatedBigFlatIndex G J ell) ∈ repeatedBigFlatShared C ↔ j ∉ C g := by
  simp only [repeatedBigFlatShared_mem_iff, repeatedBigUnshared]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigFlatShared_not_mem_inr  (j : Fin ell) :
    (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ repeatedBigFlatShared C := by
  simp only [repeatedBigFlatShared_mem_iff, repeatedBigUnshared, not_true_eq_false, not_false_eq_true]
end
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
include G sharedInstance1 P J ell
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_shared_compatible_flat  (C : G → Finset (Fin J))
    (source target : RepeatedBigLists P J ell) :
    repeatedBigSharedCompatible C source target ↔
      finiteSharedCompatible (repeatedBigFlatShared C)
        (repeatedBigFlatEquiv P J ell source) (repeatedBigFlatEquiv P J ell target) := by
  constructor
  · intro h i hi
    rcases i with ⟨g, j | j⟩
    · exact h g j ((repeatedBigFlatShared_mem_inl C g j).mp hi)
    · exact False.elim (repeatedBigFlatShared_not_mem_inr C g j hi)
  · intro h g j hj
    exact h ⟨g, Sum.inl j⟩ ((repeatedBigFlatShared_mem_inl C g j).mpr hj)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_active_mass_flat_tilted  (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (source : RepeatedBigLists P J ell) :
    repeatedBigActiveMass V b source =
      finiteProductWeight (fun i : RepeatedBigFlatIndex G J ell => tiltedPhysicalBirthLaw V i.1 (b i.1))
        (repeatedBigFlatEquiv P J ell source) := by
  exact (finite_product_weight_flatten (fun g => tiltedPhysicalBirthLaw V g (b g)) source).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_active_mass_flat  (V : G → ℝ) (source : RepeatedBigLists P J ell) :
    repeatedBigActiveMass V (fun _ _ => 1) source =
      finiteProductWeight (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1)
        (repeatedBigFlatEquiv P J ell source) := by
  have hlaw : (fun i : RepeatedBigFlatIndex G J ell => tiltedPhysicalBirthLaw (P := P) V i.1 (fun _ => 1)) =
      (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw (P := P) V i.1) := by
    funext i p
    exact div_one _
  simpa only [hlaw] using repeated_big_active_mass_flat_tilted V (fun _ _ => 1) source
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_target_mass_flat_tilted {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (target : RepeatedBigLists P J ell) :
    repeatedBigTargetMass V b C target =
      finiteFreshMass (fun i : RepeatedBigFlatIndex G J ell => tiltedPhysicalBirthLaw V i.1 (b i.1))
        (repeatedBigFlatShared C) (repeatedBigFlatEquiv P J ell target) := by
  symm
  unfold finiteFreshMass
  have hset : (repeatedBigFlatShared (ell := ell) C)ᶜ =
      univ.sigma (fun g => univ.filter (repeatedBigUnshared (ell := ell) C g)) := by
    ext ⟨g, s⟩
    simp [repeatedBigFlatShared_mem_iff]
  rw [hset, prod_sigma]
  unfold repeatedBigTargetMass
  apply prod_congr rfl
  intro g _
  exact prod_subtype (univ.filter (repeatedBigUnshared C g)) (fun s => by simp)
    (fun s => tiltedPhysicalBirthLaw V g (b g) (target g s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_target_mass_flat {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ)
    (C : G → Finset (Fin J)) (target : RepeatedBigLists P J ell) :
    repeatedBigTargetMass V (fun _ _ => 1) C target =
      finiteFreshMass (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1)
        (repeatedBigFlatShared C) (repeatedBigFlatEquiv P J ell target) := by
  have hlaw : (fun i : RepeatedBigFlatIndex G J ell => tiltedPhysicalBirthLaw (P := P) V i.1 (fun _ => 1)) =
      (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw (P := P) V i.1) := by
    funext i p
    exact div_one _
  simpa only [hlaw] using repeated_big_target_mass_flat_tilted V (fun _ _ => 1) C target
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_flat_shared_prod {G H : Type*} [Fintype G] [CommMonoid H]
    {J ell : ℕ} (C : G → Finset (Fin J)) (F : G → PhysicalSlots J ell → H) :
    (∏ g, ∏ j ∈ univ \ C g, F g (Sum.inl j)) =
      ∏ i : repeatedBigFlatShared (ell := ell) C, F i.val.1 i.val.2 := by
  refine Eq.trans ?_ (prod_coe_sort (repeatedBigFlatShared (ell := ell) C)
    (fun i : RepeatedBigFlatIndex G J ell => F i.1 i.2)).symm
  rw [repeatedBigFlatShared, prod_sigma]
  apply prod_congr rfl
  intro g _
  exact (prod_map _ Function.Embedding.inl (F g)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_shared_label_product_flat {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (source : RepeatedBigLists P J ell) :
    (∏ g, ∏ j ∈ univ \ C g, (source g (Sum.inl j)).val) =
      ∏ i : repeatedBigFlatShared (ell := ell) C,
        (repeatedBigFlatEquiv P J ell source i.val).val :=
  repeated_big_flat_shared_prod C (fun g s => (source g s).val)
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_micro_Q_harmonic_comparison {c : ℝ} (hc : 0 < c) (r J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J ≤ jStar →
      candidateMicroQHarmonicMass c L r jStar J ≤ C * candidateQHarmonicMass c L r jStar := by
  obtain ⟨v, V, hv, _, hbands⟩ := exists_candidateQBands_bounds hc
  let u := min 1 (v^r / (r.factorial : ℝ))
  have hu0 : 0 < u := lt_min (by norm_num) (by positivity)
  have hu1 : u ≤ 1 := min_le_left _ _
  refine ⟨1/u^J, by positivity, ?_⟩
  filter_upwards [hbands] with L hL
  intro jStar hjStar
  let S := (candidateQIndices c L).filter (fun j => j < J)
  have hcard : S.card ≤ J := by
    have hsub : S ⊆ range J := fun j hj => mem_range.mpr (mem_filter.mp hj).2
    simpa only [card_range] using card_le_card hsub
  have hlocal : ∀ j ∈ S, u ≤ candidateQBandHarmonicFactor c L r jStar j := by
    intro j hj
    have hjs := (mem_filter.mp hj).2
    have hjQ := (mem_filter.mp hj).1
    rw [candidate_Q_band_factor_pure c L r jStar j (by omega)]
    apply (min_le_right _ _).trans
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hv.le (hL.2.2 j hjQ).2.2.1 r) (Nat.cast_nonneg _)
  have hprefix : u^J ≤ ∏ j ∈ S, candidateQBandHarmonicFactor c L r jStar j := by
    calc
      _ ≤ u^S.card := pow_le_pow_of_le_one hu0.le hu1 hcard
      _ = ∏ _j ∈ S, u := (prod_const u).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hu0.le) hlocal
  have hmass := mul_le_mul_of_nonneg_right hprefix (candidate_micro_Q_harmonic_nonneg c L r jStar J)
  rw [show (∏ j ∈ S, candidateQBandHarmonicFactor c L r jStar j) *
      candidateMicroQHarmonicMass c L r jStar J = candidateQHarmonicMass c L r jStar from
    (candidate_Q_harmonic_split_micro c L r jStar J).symm] at hmass
  calc
    _ ≤ candidateQHarmonicMass c L r jStar / u^J :=
      (le_div_iff₀ (pow_pos hu0 _)).mpr (by simpa only [mul_comm] using hmass)
    _ = _ := by ring
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateMicroAssignmentChoices (c L : ℝ) (r jStar J : ℕ) :
    ((candidateMicroQIndices c L J) × Fin r) ⊕ (candidatePIndices c L) → Finset ℕ :=
  Sum.elim (candidateMicroQSlotChoices c L r jStar J)
    (fun g => candidatePBand (c*L) g.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateMicroAssignmentNormalization (c L : ℝ) (r J : ℕ) : ℝ :=
  (r.factorial : ℝ)^(candidateMicroQIndices c L J).card *
    ∏ g ∈ candidatePIndices c L, ∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateMicroAssignmentWeight (c L : ℝ) (r jStar J n : ℕ) : ℝ :=
  orderedSlotWeight (candidateMicroAssignmentChoices c L r jStar J)
    (candidateMicroAssignmentNormalization c L r J) n
section
variable
  (c L : ℝ)
  (r jStar J : ℕ)
  (hP : ∀ g ∈ candidatePIndices c L, (∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) ≠ 0)
include c L r jStar J hP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_micro_assignment_harmonic_eq  :
    (∑' n : ℕ, candidateMicroAssignmentWeight c L r jStar J n / (n : ℝ)) =
      candidateMicroQHarmonicMass c L r jStar J := by
  classical
  have hprod : (∏ g ∈ candidatePIndices c L, ∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr hP
  unfold candidateMicroAssignmentWeight candidateMicroQHarmonicMass candidateMicroQWeight
  rw [ordered_slot_harmonic_sum, ordered_slot_harmonic_sum, Fintype.prod_sum_type]
  simp only [candidateMicroAssignmentChoices, Sum.elim_inl, Sum.elim_inr,
    candidateMicroAssignmentNormalization]
  have hPprod : (∏ g : candidatePIndices c L, ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ)) =
      ∏ g ∈ candidatePIndices c L, ∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ) :=
    prod_coe_sort (candidatePIndices c L) (fun g : ℕ => ∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ))
  rw [hPprod]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_micro_assignment_reciprocal_sum  :
    (∑ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
      (1 / candidateMicroAssignmentNormalization c L r J) /
        (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ)) =
      candidateMicroQHarmonicMass c L r jStar J := by
  classical
  rw [← candidate_micro_assignment_harmonic_eq c L r jStar J hP]
  unfold candidateMicroAssignmentWeight orderedSlotWeight
  simp only [Finset.sum_div]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr (by ext; simp)
    intro x _
    simp_rw [ite_div, zero_div]
    rw [tsum_ite_eq']
  · intro x _
    apply (hasSum_single (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x) ?_).summable
    intro n hn
    simp [Ne.symm hn]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_micro_assignment_normalization {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ r jStar J : ℕ,
      0 < candidateMicroAssignmentNormalization c L r J ∧
      (∑ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
        (1 / candidateMicroAssignmentNormalization c L r J) /
          (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ)) =
        candidateMicroQHarmonicMass c L r jStar J := by
  obtain ⟨v, V, hv, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  filter_upwards [hpool] with L hL
  rcases hL with ⟨_, _, _, _, _, hdata⟩
  have hP : ∀ g ∈ candidatePIndices c L, 0 < ∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ) :=
    fun g hg => hv.trans_le (hdata g hg).1
  intro r jStar J
  refine ⟨?_, candidate_micro_assignment_reciprocal_sum c L r jStar J (fun g hg => (hP g hg).ne')⟩
  unfold candidateMicroAssignmentNormalization
  exact mul_pos (by positivity) (prod_pos hP)
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullMixedBornData {N : ℕ} {P : Fin N → Type*}
    (n : (g : Fin N) → P g → ℕ) :=
  ((g : Fin N) × UnrestrictedResidueParticle (n g)) ⊕ ((g : Fin N) × P g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedBornPrime {N : ℕ} {P : Fin N → Type*}
    (n : (g : Fin N) → P g → ℕ) : FullMixedBornData n → ((g : Fin N) × P g)
  | .inl d => ⟨d.1, d.2.1⟩
  | .inr d => d
section Events
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedEventBornData :
    (tag : Option (J ⊕ K)) →
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullPermutationMixedEvent n S B A Δ D tag s →
    FullMixedLocalBirthAddress S B tag → Option (FullMixedBornData n)
  | none, _, _, a => Fin.elim0 a.2
  | some (.inl _), _, e, ⟨g, i⟩ =>
      if h : i.val < (e.down g).1.val then
        some (.inl ⟨g, (e.down g).2.2 ⟨i.val, h⟩⟩)
      else none
  | some (.inr _), _, e, ⟨g, i⟩ =>
      if h : i ∈ (e.2 g).2.1 then none
      else some (.inr ⟨g, (e.2 g).2.2.2 ⟨i, h⟩⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedEventBirthLabel (tag : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s)
    (a : FullMixedLocalBirthAddress S B tag) : Option ((g : Fin N) × P g) :=
  (fullMixedEventBornData n S B A Δ D tag s e a).map (fullMixedBornPrime n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedEventBirthPerformed (tag : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s)
    (a : FullMixedLocalBirthAddress S B tag) : Prop :=
  (fullMixedEventBornData n S B A Δ D tag s e a).isSome = true
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_born_data (j : J)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s)
    (g : Fin N) (i : Fin B) (hi : i.val < (e.down g).1.val) :
    fullMixedEventBornData n S B A Δ D (some (.inl j)) s e ⟨g, i⟩ =
      some (.inl ⟨g, (e.down g).2.2 ⟨i.val, hi⟩⟩) := by
  simp only [fullMixedEventBornData, dif_pos hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_birth_performed_iff (j : J)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s)
    (g : Fin N) (i : Fin B) :
    fullMixedEventBirthPerformed n S B A Δ D (some (.inl j)) s e ⟨g, i⟩ ↔
      i.val < (e.down g).1.val := by
  simp only [fullMixedEventBirthPerformed, fullMixedEventBornData]
  split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_edge_born_data (k : K)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent (J := J) n S B A Δ D (some (.inr k)) s)
    (g : Fin N) (i : Fin (S k g)ᶜ.card) (hi : i ∉ (e.2 g).2.1) :
    fullMixedEventBornData n S B A Δ D (some (.inr k)) s e ⟨g, i⟩ =
      some (.inr ⟨g, (e.2 g).2.2.2 ⟨i, hi⟩⟩) := by
  simp only [fullMixedEventBornData]
  split_ifs with h
  · exact (hi h).elim
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_edge_birth_performed_iff (k : K)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent (J := J) n S B A Δ D (some (.inr k)) s)
    (g : Fin N) (i : Fin (S k g)ᶜ.card) :
    fullMixedEventBirthPerformed n S B A Δ D (some (.inr k)) s e ⟨g, i⟩ ↔
      i ∉ (e.2 g).2.1 := by
  simp only [fullMixedEventBirthPerformed, fullMixedEventBornData]
  split_ifs with h
  · constructor
    · intro hf
      cases hf
    · intro hn
      exact (hn h).elim
  · constructor
    · intro _
      exact h
    · intro _
      rfl
end Events
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_ledger_event_path_occurrence
    {K L X : Type*} (E : K → X → Type*) (target : ∀ k x, E k x → X)
    (update : ∀ k, L → (x : X) → E k x → L)
    (steps : List K) (l : L) (x : X)
    (p : FiniteEventPath (fun k (s : L × X) => E k s.2)
      (finiteLedgerEventTarget E target update) steps (l, x)) (i : Fin steps.length) :
    (let e := finiteEventPathOccurrence (fun k (s : L × X) => E k s.2)
      (finiteLedgerEventTarget E target update) steps (l, x) p i
     (⟨e.1.2, e.2⟩ : Σ y, E (steps.get i) y)) =
    finiteEventPathOccurrence E target steps x
      (finiteLedgerEventPathEquiv E target update steps l x p) i := by
  induction steps generalizing l x with
  | nil => exact Fin.elim0 i
  | cons k steps ih =>
    rcases p with ⟨e, p⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (update k l x e) (target k x e) p j
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_kernel_pairing_sub_kernel {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (K H : X → Y → ℂ) (f : X → ℂ) (g : Y → ℂ) :
    cleanKernelPairing w (K - H) f g =
      cleanKernelPairing w K f g - cleanKernelPairing w H f g := by
  simp only [cleanKernelPairing, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_kernel_pairing_row_action {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (K : X → Y → ℂ) (f : X → ℂ) (g : Y → ℂ) :
    cleanKernelPairing w K f g =
      ∑ x, (w x : ℂ) * (starRingEnd ℂ) (f x) * (∑ y, K x y * g y) := by
  simp only [cleanKernelPairing, mul_sum, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_kernel_norm_le_of_bilinear {G : Type*}
    [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (hV : ∀ g, 0 ≤ V g)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → ℂ)
    {M : ℝ} (hM : 0 ≤ M)
    (hpair : ∀ f v : RepeatedBigLists P J ell → ℂ,
      f ∈ repeatedBigSymmetricSubspace → v ∈ repeatedBigSymmetricSubspace →
      ‖cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1)) K f v‖ ≤
        M * cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) f *
          cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) v)
    (v : RepeatedBigLists P J ell → ℂ) (hv : v ∈ repeatedBigSymmetricSubspace) :
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigSymmetrizeLinear (fun x => ∑ y, K x y * v y)) ≤
      M * cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) v := by
  apply repeated_big_untilted_operator_norm_le_of_symmetric_pairing V hV _ hM _ v hv
  intro f g hf hg
  rw [← clean_kernel_pairing_row_action]
  exact hpair f g hf hg
end Bounty
end
section
namespace Bounty
variable {J K : Type*} {N : ℕ} {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullMixedBirthLexAddress :=
  Lex ((i : Fin steps.length) ×
    Lex ((g : Fin N) × Fin (fullMixedBirthCapacity S B (steps.get i) g)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedBirthLexEquiv :
    FullMixedBirthLexAddress S B steps ≃ FullMixedBirthAddress S B steps where
  toFun a := ⟨(ofLex a).1, ofLex (ofLex a).2⟩
  invFun a := toLex ⟨a.1, toLex a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedBirthOrder :
    Fin (Fintype.card (FullMixedBirthAddress S B steps)) ≃
      FullMixedBirthAddress S B steps :=
  (Fintype.orderIsoFinOfCardEq (FullMixedBirthLexAddress S B steps)
    (Fintype.card_congr (fullMixedBirthLexEquiv S B steps))).toEquiv.trans
      (fullMixedBirthLexEquiv S B steps)
end Bounty
end
section
open Finset
namespace Bounty
section Paths
variable {K X Q : Type*} [DecidableEq Q]
    (E : K → X → Type*) (target : ∀ k x, E k x → X)
    (ledger : X → Finset Q) (birth : ∀ k x, E k x → Finset Q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteEventPathPriorBirths (steps : List K) (x : X)
    (p : FiniteEventPath E target steps x) (cut : ℕ) : Finset Q :=
  Finset.univ.biUnion fun i : Fin steps.length =>
    if i.val < cut then
      let e := finiteEventPathOccurrence E target steps x p i
      birth (steps.get i) e.1 e.2
    else ∅
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_finite_event_path_prior_births (steps : List K) (x : X)
    (p : FiniteEventPath E target steps x) (cut : ℕ) (q : Q) :
    q ∈ finiteEventPathPriorBirths E target birth steps x p cut ↔
      ∃ i : Fin steps.length, i.val < cut ∧
        q ∈ birth (steps.get i)
          (finiteEventPathOccurrence E target steps x p i).1
          (finiteEventPathOccurrence E target steps x p i).2 := by
  classical
  simp only [finiteEventPathPriorBirths, mem_biUnion, mem_univ, true_and]
  apply exists_congr
  intro i
  split_ifs <;> simp_all <;> omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_ledger_mem_before (steps : List K) (x : X)
    (p : FiniteEventPath E target steps x)
    (hstep : ∀ i : Fin steps.length,
      let e := finiteEventPathOccurrence E target steps x p i
      ledger (target (steps.get i) e.1 e.2) = ledger e.1 ∪ birth (steps.get i) e.1 e.2)
    (i : Fin steps.length) (q : Q) :
    q ∈ ledger (finiteEventPathOccurrence E target steps x p i).1 ↔
      q ∈ ledger x ∨ ∃ j : Fin steps.length, j.val < i.val ∧
        q ∈ birth (steps.get j)
          (finiteEventPathOccurrence E target steps x p j).1
          (finiteEventPathOccurrence E target steps x p j).2 := by
  induction steps generalizing x with
  | nil => exact Fin.elim0 i
  | cons k steps ih =>
    rcases p with ⟨e, p⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · change q ∈ ledger x ↔ _
      simp only [Fin.val_zero, not_lt_zero, false_and, exists_false, or_false]
    · have hs : ∀ r : Fin steps.length,
          let e' := finiteEventPathOccurrence E target steps (target k x e) p r
          ledger (target (steps.get r) e'.1 e'.2) =
            ledger e'.1 ∪ birth (steps.get r) e'.1 e'.2 := fun r => hstep r.succ
      have h0 : ledger (target k x e) = ledger x ∪ birth k x e := hstep 0
      change q ∈ ledger (finiteEventPathOccurrence E target steps (target k x e) p j).1 ↔ _
      rw [ih _ p hs j, h0, mem_union]
      constructor
      · rintro ((hx | hb) | ⟨r, hr, hb⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨0, Nat.zero_lt_succ _, hb⟩
        · exact Or.inr ⟨r.succ, Nat.succ_lt_succ hr, hb⟩
      · rintro (hx | ⟨r, hr, hb⟩)
        · exact Or.inl (Or.inl hx)
        · revert hr hb
          refine Fin.cases ?_ (fun r => ?_) r
          · intro _ hb
            exact Or.inl (Or.inr hb)
          · intro hr hb
            exact Or.inr ⟨r, Nat.lt_of_succ_lt_succ hr, hb⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_ledger_union_before (steps : List K) (x : X)
    (p : FiniteEventPath E target steps x)
    (hstep : ∀ i : Fin steps.length,
      let e := finiteEventPathOccurrence E target steps x p i
      ledger (target (steps.get i) e.1 e.2) = ledger e.1 ∪ birth (steps.get i) e.1 e.2)
    (i : Fin steps.length) :
    ledger (finiteEventPathOccurrence E target steps x p i).1 =
      ledger x ∪ finiteEventPathPriorBirths E target birth steps x p i.val := by
  ext q
  rw [mem_union, mem_finite_event_path_prior_births]
  exact finite_event_path_ledger_mem_before E target ledger birth steps x p hstep i q
end Paths
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def BoundedResidueLedgerCovers {P : Type*} (n : P → ℕ) {t B : ℕ}
    (H : Finset P) (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) : Prop :=
  (∀ i, s.1 i ∈ H) ∧ ∀ i, (s.2.2 i).1 ∈ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_birth_tuple_all {Z : Type*} {N b : ℕ} (Q : Z → Prop)
    (old : Fin N → Z) (retained : Finset (Fin N)) (fresh : Fin b → Z)
    (hold : ∀ i, Q (old i)) (hfresh : ∀ i, Q (fresh i)) :
    ∀ i, Q ((retainedBirthTuple old retained fresh).2 i) := by
  dsimp only [retainedBirthTuple]
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.addCases_left]
    exact hold (retained.equivFin.symm j).val
  · intro j
    rw [Fin.addCases_right]
    exact hfresh j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_residue_output_labels_mem {P : Type*} {N t : ℕ}
    (n : P → ℕ) (H : Finset P) (source : Fin t → P)
    (old : Fin N → UnrestrictedResidueParticle n) (Δ : ℤ)
    (stores promotions : Finset (Fin t)) {eligible : Finset (Fin N)}
    (e : promotions ↪ ↥eligible)
    (hsource : ∀ i, source i ∈ H) (hold : ∀ i, (old i).1 ∈ H) :
    ∀ i, ((unrestrictedEdgeOutput source old (unrestrictedResidueSeed n)
      (unrestrictedResidueTransport n Δ) stores promotions e).2 i).1 ∈ H := by
  apply retained_birth_tuple_all (fun z : UnrestrictedResidueParticle n => z.1 ∈ H)
  · intro i
    exact hold i
  · intro i
    exact hsource (stores.equivFin.symm i).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_ledger_target_covers {P : Type*} [DecidableEq P]
    (n : P → ℕ) (t B : ℕ) (H : Finset P)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : BoundedGhostEvent t B s) (hs : BoundedResidueLedgerCovers n H s) :
    BoundedResidueLedgerCovers n (boundedGhostLedgerTarget n t B (H, s) e).1
      (boundedGhostLedgerTarget n t B (H, s) e).2 := by
  change BoundedResidueLedgerCovers n (H ∪ univ.image (fun j => (e.2.2 j).1))
    (boundedGhostEventTarget t B s e)
  unfold boundedGhostEventTarget
  dsimp only
  split_ifs
  · constructor
    · intro i
      exact mem_union_left _ (hs.1 i)
    · apply retained_birth_tuple_all (fun z : UnrestrictedResidueParticle n =>
        z.1 ∈ H ∪ univ.image (fun j => (e.2.2 j).1))
      · intro i
        exact mem_union_left _ (hs.2 i)
      · intro i
        exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  · constructor
    · intro i
      exact mem_union_left _ (hs.1 i)
    · intro i
      exact mem_union_left _ (hs.2 i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_edge_ledger_target_covers {P : Type*} [DecidableEq P]
    (n : P → ℕ) (Δ D : ℤ) (t B : ℕ) (H : Finset P)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : UnrestrictedBoundedEvent n Δ D t B s) (hs : BoundedResidueLedgerCovers n H s) :
    BoundedResidueLedgerCovers n
      (H ∪ univ.image (unrestrictedBoundedEventTarget n Δ D t B s e).1)
      (unrestrictedBoundedEventTarget n Δ D t B s e) := by
  unfold unrestrictedBoundedEventTarget
  dsimp only
  split_ifs
  · constructor
    · intro i
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    · intro i
      apply mem_union_left
      exact unrestricted_residue_output_labels_mem n H s.1 s.2.2 Δ e.1 e.2.1 e.2.2.1
        hs.1 hs.2 i
  · constructor
    · intro i
      exact mem_union_left _ (hs.1 i)
    · intro i
      exact mem_union_left _ (hs.2 i)
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_occurrence_weight_ne_zero {K X : Type*}
    (E : K → X → Type*) (target : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ)
    (steps : List K) (x : X) (p : FiniteEventPath E target steps x)
    (hp : finiteEventPathWeight E target w steps x p ≠ 0) (i : Fin steps.length) :
    w (steps.get i) (finiteEventPathOccurrence E target steps x p i).1
      (finiteEventPathOccurrence E target steps x p i).2 ≠ 0 := by
  induction steps generalizing x with
  | nil => exact Fin.elim0 i
  | cons k steps ih =>
    rcases p with ⟨e, p⟩
    have h : w k x e ≠ 0 ∧ finiteEventPathWeight E target w steps (target k x e) p ≠ 0 :=
      mul_ne_zero_iff.mp hp
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.1
    · exact ih (target k x e) p h.2 j
end Bounty
end
section
open Finset
namespace Bounty
section Law
variable {G : Type*} {P : G → Finset ℕ} (V : G → ℝ) (q : ℝ) (edges : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_beta_law (g : G) (p : P g) :
    ((p.val : ℝ) * physicalEndpointBaseline q edges p.val)⁻¹ / V g =
      tiltedPhysicalBirthLaw V g (fun p => physicalEndpointBaseline q edges p.val) p := by
  unfold tiltedPhysicalBirthLaw physicalLabelLaw
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_beta_pos (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (g : G)
    (hV : 0 < V g) (p : P g) (hp : 0 < p.val) (hsize : 2 * (edges + 1) ≤ p.val) :
    0 < ((p.val : ℝ) * physicalEndpointBaseline q edges p.val)⁻¹ / V g := by
  exact div_pos (inv_pos.mpr (mul_pos (by exact_mod_cast hp)
    (physical_endpoint_baseline_pos hq0 hq1 edges p.val hp hsize))) hV
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_beta_mass_bounds (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (g : G)
    (hV : 0 < V g) (hMass : ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (hp : ∀ p : P g, 0 < p.val) (hsize : ∀ p : P g, 2 * (edges + 1) ≤ p.val) :
    1 ≤ ∑ p : P g, ((p.val : ℝ) * physicalEndpointBaseline q edges p.val)⁻¹ / V g ∧
    (∑ p : P g, ((p.val : ℝ) * physicalEndpointBaseline q edges p.val)⁻¹ / V g) ≤ 2 := by
  simp_rw [physical_endpoint_beta_law]
  exact tiltedPhysicalBirthLaw_sum_bounds V g _ hV hMass
    (fun p => physical_endpoint_baseline_bounds hq0 hq1 edges p.val (hp p) (hsize p))
end Law
end Bounty
end
section
open Filter
namespace Bounty
end Bounty
end
end
