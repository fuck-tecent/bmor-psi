import Mathlib
open Finset
noncomputable section
namespace ThresholdCount

lemma poly {m N : ℕ} [NeZero N] (A : Fin m → Finset (ZMod N))
    (h : ZMod N) (x y : ℝ) :
    (∑ σ : Fin m → ZMod N,
      x ^ (Finset.univ.filter (fun i => 0 + σ i ∈ A i)).card *
      y ^ (Finset.univ.filter (fun i => h + σ i ∈ A i)).card) =
    ∏ i, ∑ t : ZMod N,
      (if t ∈ A i then x else 1) * (if t + h ∈ A i then y else 1) := by
  rw [Fintype.prod_sum (κ := fun _ : Fin m => ZMod N)
    (fun i t => (if t ∈ A i then x else 1) * (if t + h ∈ A i then y else 1))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_const,
    Finset.prod_filter, Finset.prod_filter]
  simp only [zero_add, add_comm h]


lemma supportBounds {α : Type} [Fintype α] (S : Finset α) (n : α → ℕ) (N P Q : ℕ)
    (hN : 0 < N) (hs : ∀ a, a ∈ S ↔ 0 < n a)
    (h1 : ∑ a, n a = N * P) (h2 : ∑ a, (n a)^2 = N * Q) :
    S.card ≤ N * P ∧ N * P^2 ≤ S.card * Q := by
  classical
  have hz (a : α) (ha : a ∉ S) : n a = 0 :=
    Nat.eq_zero_of_not_pos (fun h => ha ((hs a).mpr h))
  have ht : ∑ a ∈ S, n a = N * P :=
    (sum_subset (subset_univ S) (fun a _ ha => hz a ha)).trans h1
  have hu : ∑ a ∈ S, (n a)^2 = N * Q := by
    refine Eq.trans ?_ h2
    exact sum_subset (subset_univ S) (fun a _ ha => by simp [hz a ha])
  constructor
  · calc
      S.card = ∑ _a ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ a ∈ S, n a := sum_le_sum fun a ha => (hs a).mp ha
      _ = _ := ht
  · have hc : (∑ a ∈ S, n a)^2 ≤ S.card * ∑ a ∈ S, (n a)^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) n
    rw [ht, hu] at hc
    apply le_of_mul_le_mul_left _ hN
    calc
      N * (N * P^2) = (N * P)^2 := by ring
      _ ≤ S.card * (N * Q) := hc
      _ = N * (S.card * Q) := by ring


end ThresholdCount
end


theorem Conjectures.TriangleLogSaving.Am25 : (open MeasureTheory in
open scoped Classical in
∀ (m N : ℕ) [NeZero N] (A : Fin m → Finset (ZMod N)) (k : ℕ),
let cnt := fun (σ : Fin m → ZMod N) (t : ZMod N) =>
  (Finset.univ.filter (fun i => t+σ i ∈ A i)).card
let S := Finset.univ.filter (fun σ => ∃ t, k ≤ cnt σ t)
let P := fun h : ZMod N => (Finset.univ.filter
  (fun σ => k ≤ cnt σ 0 ∧ k ≤ cnt σ h)).card
let B := fun h (x y : ℝ) => ∏ i, ∑ t : ZMod N,
  (if t ∈ A i then x else 1) * (if t+h ∈ A i then y else 1)
(∀ (h : ZMod N) (x y : ℝ),
  (∑ σ, x^(cnt σ 0)*y^(cnt σ h)) = B h x y) ∧
S.card ≤ N * P 0 ∧ N * (P 0)^2 ≤ S.card * ∑ h, P h) := by
  intro m N hN A k cnt S P B
  refine ⟨ThresholdCount.poly A, ?_⟩
  let X := fun (σ : Fin m → ZMod N) (t : ZMod N) => if k ≤ cnt σ t then (1:ℕ) else 0
  let n := fun σ => ∑ t, X σ t
  have hc (σ : Fin m → ZMod N) (t u : ZMod N) :
      cnt (σ + fun _ => t) u = cnt σ (u+t) := by
    simp only [cnt, Pi.add_apply, add_assoc, add_comm (σ _) t]
  have hp (t u : ZMod N) :
      (∑ σ, X σ t * X σ u) = P (u-t) := by
    trans ∑ σ, if k ≤ cnt σ 0 ∧ k ≤ cnt σ (u-t) then (1:ℕ) else 0
    swap
    · simp [P]
    refine Fintype.sum_equiv (Equiv.addRight (fun _ : Fin m => t)) _ _ ?_
    intro σ
    simp only [X, Equiv.coe_addRight, hc, zero_add, sub_add_cancel]
    by_cases ht : k ≤ cnt σ t <;> by_cases hu : k ≤ cnt σ u <;> simp [ht, hu]
  apply ThresholdCount.supportBounds S n N (P 0) (∑ h, P h) (NeZero.pos _)
  · intro σ
    simp [S, n, X, Finset.sum_boole, Finset.card_pos, Finset.Nonempty]
  · unfold n
    rw [Finset.sum_comm]
    have h (t : ZMod N) : ∑ σ, X σ t = P 0 := by
      have hh := hp t t
      rw [sub_self] at hh
      refine Eq.trans (Finset.sum_congr rfl ?_) hh
      intro σ _
      unfold X
      split <;> simp
    simp [h, ZMod.card]
  · have h (σ : Fin m → ZMod N) :
        n σ ^ 2 = ∑ t, ∑ u, X σ t * X σ u := by
      rw [show n σ = ∑ t, X σ t from rfl, sq, sum_mul]
      simp_rw [mul_sum]
    simp_rw [h]
    rw [Finset.sum_comm]
    have ht (t : ZMod N) : (∑ σ, ∑ u, X σ t * X σ u) = ∑ v, P v := by
      rw [Finset.sum_comm]
      simp_rw [hp]
      exact Fintype.sum_equiv (Equiv.subRight t) _ _ fun _ => rfl
    simp_rw [ht]
    simp [ZMod.card]
