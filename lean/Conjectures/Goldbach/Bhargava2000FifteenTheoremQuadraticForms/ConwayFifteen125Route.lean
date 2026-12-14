import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenM2510Final

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

open Fifteen Ankeny125


set_option maxHeartbeats 1000000 in
def childPoly (rb rc k : ℕ) (x y z w : ℤ) : ℤ :=
  x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 + 2 * rb * y * w + 2 * rc * z * w + k * w ^ 2

set_option maxHeartbeats 1000000 in
def cleanD (rb rc k : ℕ) : ℕ :=
  match rb, rc with
  | 0, 0 => k
  | 0, 1 => 25 * k - 5
  | 0, _ => 25 * k - 20
  | _, 0 => 4 * k - 2
  | _, 1 => 100 * k - 70
  | _, _ => 100 * k - 130

set_option maxHeartbeats 1000000 in
def cleanY (rb rc s : ℕ) : ℤ :=
  match rb, rc with
  | 0, _ => 0
  | _, 0 => -(s : ℤ)
  | _, _ => -5 * (s : ℤ)

set_option maxHeartbeats 1000000 in
def cleanZ (rb rc s : ℕ) : ℤ :=
  match rb, rc with
  | _, 0 => 0
  | 0, _ => -(rc : ℤ) * (s : ℤ)
  | _, _ => -2 * (rc : ℤ) * (s : ℤ)

set_option maxHeartbeats 1000000 in
def cleanW (rb rc s : ℕ) : ℤ :=
  match rb, rc with
  | 0, 0 => s
  | 0, _ => 5 * (s : ℤ)
  | _, 0 => 2 * (s : ℤ)
  | _, _ => 10 * (s : ℤ)

set_option maxHeartbeats 1000000 in
def GoodResidue125 (r : ℕ) : Prop :=
  ((Nat.mod r 2) = 1 ∧ (Nat.mod r 25) ≠ 0 ∧ (Nat.mod r 25) ≠ 10 ∧ (Nat.mod r 25) ≠ 15) ∨
  ((Nat.mod r 4) = 2 ∧ (Nat.mod r 100) ≠ 10 ∧ (Nat.mod r 100) ≠ 50 ∧ (Nat.mod r 100) ≠ 90)

set_option maxHeartbeats 1000000 in
private theorem odd_not_exceptional {n : ℕ}
    (h25 : (Nat.mod n 25) ≠ 0) (h10 : (Nat.mod n 25) ≠ 10) (h15 : (Nat.mod n 25) ≠ 15) :
    ∀ a b : ℕ, n ≠ 25 ^ a * (25 * b + 10) ∧ n ≠ 25 ^ a * (25 * b + 15) := by
  simp only [natRemainder_eq] at *
  intro a b
  constructor <;> intro h
  · cases a with
    | zero => simp at h; omega
    | succ a =>
      have hd : 25 ∣ n := ⟨25 ^ a * (25 * b + 10), by rw [h, pow_succ]; ring⟩
      omega
  · cases a with
    | zero => simp at h; omega
    | succ a =>
      have hd : 25 ∣ n := ⟨25 ^ a * (25 * b + 15), by rw [h, pow_succ]; ring⟩
      omega

set_option maxHeartbeats 1000000 in
theorem represents125_of_good {n : ℕ} (hn : 0 < n) (hgood : GoodResidue125 n) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n : ℤ) := by
  rcases hgood with ⟨hodd, h250, h2510, h2515⟩ | ⟨h4, h10, h50, h90⟩
  · exact Ankeny125.represents_125_odd n hn hodd
      (odd_not_exceptional h250 h2510 h2515)
  · obtain ⟨v, hv⟩ : ∃ v : ℕ, n = 2 * v := ⟨n / 2, by (simp only [natRemainder_eq] at * <;> omega)⟩
    have hvodd : (HMod.hMod v 2) = 1 := by (simp only [natRemainder_eq] at * <;> omega)
    by_cases hv5 : 5 ∣ v
    · obtain ⟨u, rfl⟩ := hv5
      have huodd : (HMod.hMod u 2) = 1 := by omega
      rw [hv] at h10 h50 h90
      have hu5 : (HMod.hMod u 5) = 2 ∨ (HMod.hMod u 5) = 3 := by
        (simp only [natRemainder_eq] at * <;> omega)
      obtain ⟨x, y, z, hxyz⟩ := M2510.represents_125_ten_good u huodd hu5
      refine ⟨x, y, z, ?_⟩
      rw [hv]
      push_cast
      linear_combination hxyz
    · rcases (by omega : (HMod.hMod v 4) = 1 ∨ (HMod.hMod v 4) = 3) with hv4 | hv4
      · simpa [hv] using M6.represents_125_even_one v hv4 hv5
      · simpa [hv] using T5M.represents_125_even v hv4 hv5

set_option maxHeartbeats 1000000 in
def residueAfter (r d s : ℕ) : ℕ :=
  (HMod.hMod (r + 100 * (d * s ^ 2 + 1) - d * s ^ 2) 100)

set_option maxHeartbeats 1000000 in
def goodResidueB (r : ℕ) : Bool :=
  ((HMod.hMod r 2) == 1 && (HMod.hMod r 25) != 0 && (HMod.hMod r 25) != 10 && (HMod.hMod r 25) != 15) ||
  ((HMod.hMod r 4) == 2 && (HMod.hMod r 100) != 10 && (HMod.hMod r 100) != 50 && (HMod.hMod r 100) != 90)

set_option maxHeartbeats 1000000 in
def routeS (rb rc k r : ℕ) : ℕ :=
  let d := cleanD rb rc k
  if goodResidueB (residueAfter r d 0) then 0
  else if goodResidueB (residueAfter r d 1) then 1
  else if goodResidueB (residueAfter r d 2) then 2
  else if goodResidueB (residueAfter r d 3) then 3
  else 4

set_option maxHeartbeats 1000000 in
theorem goodResidueB_iff (r : ℕ) : goodResidueB r = true ↔ GoodResidue125 r := by
  simp [goodResidueB, GoodResidue125]
  tauto

set_option maxHeartbeats 1000000 in
def RouteValid (rb rc k : ℕ) : Prop :=
  ∀ r : Fin 100, (HMod.hMod r.val 4) ≠ 0 → (HMod.hMod r.val 25) ≠ 0 →
    routeS rb rc k r.val ≤ 4 ∧
      GoodResidue125
        (residueAfter r.val (cleanD rb rc k) (routeS rb rc k r.val))

set_option maxHeartbeats 1000000 in
theorem routeS_spec {rb rc k n : ℕ} (hroute : RouteValid rb rc k)
    (hn4 : (Nat.mod n 4) ≠ 0) (hn25 : (Nat.mod n 25) ≠ 0) :
    routeS rb rc k (Nat.mod n 100) ≤ 4 ∧
      GoodResidue125
        (residueAfter (Nat.mod n 100) (cleanD rb rc k) (routeS rb rc k (Nat.mod n 100))) := by
  simp only [natRemainder_eq] at *
  let r' : Fin 100 := ⟨(HMod.hMod n 100), Nat.mod_lt _ (by norm_num)⟩
  have h := hroute r' (by simp [r']; omega) (by simp [r']; omega)
  simpa [r'] using h

set_option maxHeartbeats 1000000 in
theorem good_after_sub {n d s : ℕ} (hds : d * s ^ 2 ≤ n)
    (hgood : GoodResidue125 (residueAfter (Nat.mod n 100) d s)) :
    GoodResidue125 (n - d * s ^ 2) := by
  simp only [natRemainder_eq] at *
  have hmod : (HMod.hMod (n - d * s ^ 2) 100) = residueAfter (HMod.hMod n 100) d s := by
    unfold residueAfter
    omega
  unfold GoodResidue125 at hgood ⊢
  (simp only [natRemainder_eq] at * <;> omega)

set_option maxHeartbeats 1000000 in
theorem scale_four_child {rb rc k n : ℕ} {x y z w : ℤ}
    (h : childPoly rb rc k x y z w = (n : ℤ)) :
    childPoly rb rc k (2 * x) (2 * y) (2 * z) (2 * w) = (4 * n : ℕ) := by
  push_cast
  unfold childPoly at h ⊢
  linear_combination (4 : ℤ) * h

set_option maxHeartbeats 1000000 in
theorem scale_twentyfive_child {rb rc k n : ℕ} {x y z w : ℤ}
    (h : childPoly rb rc k x y z w = (n : ℤ)) :
    childPoly rb rc k (5 * x) (5 * y) (5 * z) (5 * w) = (25 * n : ℕ) := by
  push_cast
  unfold childPoly at h ⊢
  linear_combination (25 : ℤ) * h

set_option maxHeartbeats 1000000 in
private theorem cast_sub_add {d n s : ℕ} (hds : d * s ^ 2 ≤ n) :
    (((n - d * s ^ 2 : ℕ) : ℤ)) + (d : ℤ) * (s : ℤ) ^ 2 = (n : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.sub_add_cancel hds)
  push_cast at h
  exact h

set_option maxHeartbeats 1000000 in
theorem represents_child00 {k n s : ℕ} (hds : k * s ^ 2 ≤ n)
    (hrep : ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n - k * s ^ 2 : ℕ)) :
    ∃ x y z w : ℤ, childPoly 0 0 k x y z w = (n : ℤ) := by
  obtain ⟨x, y, z, hxyz⟩ := hrep
  refine ⟨x, y, z, s, ?_⟩
  unfold childPoly
  linear_combination hxyz + cast_sub_add hds

set_option maxHeartbeats 1000000 in
theorem represents_child01 {d k n s : ℕ} (hd : (d : ℤ) = 25 * (k : ℤ) - 5)
    (hds : d * s ^ 2 ≤ n)
    (hrep : ∃ x y z : ℤ,
      x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n - d * s ^ 2 : ℕ)) :
    ∃ x y z w : ℤ, childPoly 0 1 k x y z w = (n : ℤ) := by
  obtain ⟨x, y, z, hxyz⟩ := hrep
  have hc := cast_sub_add hds
  refine ⟨x, y, z - (s : ℤ), 5 * (s : ℤ), ?_⟩
  unfold childPoly
  linear_combination hxyz + hc - (s : ℤ) ^ 2 * hd

set_option maxHeartbeats 1000000 in
theorem represents_child02 {d k n s : ℕ} (hd : (d : ℤ) = 25 * (k : ℤ) - 20)
    (hds : d * s ^ 2 ≤ n)
    (hrep : ∃ x y z : ℤ,
      x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n - d * s ^ 2 : ℕ)) :
    ∃ x y z w : ℤ, childPoly 0 2 k x y z w = (n : ℤ) := by
  obtain ⟨x, y, z, hxyz⟩ := hrep
  have hc := cast_sub_add hds
  refine ⟨x, y, z - 2 * (s : ℤ), 5 * (s : ℤ), ?_⟩
  unfold childPoly
  linear_combination hxyz + hc - (s : ℤ) ^ 2 * hd

set_option maxHeartbeats 1000000 in
theorem represents_child10 {d k n s : ℕ} (hd : (d : ℤ) = 4 * (k : ℤ) - 2)
    (hds : d * s ^ 2 ≤ n)
    (hrep : ∃ x y z : ℤ,
      x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n - d * s ^ 2 : ℕ)) :
    ∃ x y z w : ℤ, childPoly 1 0 k x y z w = (n : ℤ) := by
  obtain ⟨x, y, z, hxyz⟩ := hrep
  have hc := cast_sub_add hds
  refine ⟨x, y - (s : ℤ), z, 2 * (s : ℤ), ?_⟩
  unfold childPoly
  linear_combination hxyz + hc - (s : ℤ) ^ 2 * hd

set_option maxHeartbeats 1000000 in
theorem represents_child11 {d k n s : ℕ} (hd : (d : ℤ) = 100 * (k : ℤ) - 70)
    (hds : d * s ^ 2 ≤ n)
    (hrep : ∃ x y z : ℤ,
      x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n - d * s ^ 2 : ℕ)) :
    ∃ x y z w : ℤ, childPoly 1 1 k x y z w = (n : ℤ) := by
  obtain ⟨x, y, z, hxyz⟩ := hrep
  have hc := cast_sub_add hds
  refine ⟨x, y - 5 * (s : ℤ), z - 2 * (s : ℤ), 10 * (s : ℤ), ?_⟩
  unfold childPoly
  linear_combination hxyz + hc - (s : ℤ) ^ 2 * hd

set_option maxHeartbeats 1000000 in
theorem represents_child12 {d k n s : ℕ} (hd : (d : ℤ) = 100 * (k : ℤ) - 130)
    (hds : d * s ^ 2 ≤ n)
    (hrep : ∃ x y z : ℤ,
      x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n - d * s ^ 2 : ℕ)) :
    ∃ x y z w : ℤ, childPoly 1 2 k x y z w = (n : ℤ) := by
  obtain ⟨x, y, z, hxyz⟩ := hrep
  have hc := cast_sub_add hds
  refine ⟨x, y - 5 * (s : ℤ), z - 4 * (s : ℤ), 10 * (s : ℤ), ?_⟩
  unfold childPoly
  linear_combination hxyz + hc - (s : ℤ) ^ 2 * hd

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125
