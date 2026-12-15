import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryExactMassSound.MassCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean
-/

/-! Soundness of the packed lanes, population counts, wide moments and lane folding. -/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

def packLanes (w n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range n, f ℓ * 2 ^ (w * ℓ)

lemma packLanes_lt {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ ℓ < n, f ℓ < 2 ^ w) :
    packLanes w n f < 2 ^ (w * n) := by
  induction n with
  | zero => simp [packLanes]
  | succ n ih =>
    unfold packLanes
    rw [Finset.sum_range_succ]
    have h1 : packLanes w n f < 2 ^ (w * n) := ih (fun ℓ hℓ => hf ℓ (Nat.lt_succ_of_lt hℓ))
    have h2 : f n ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt (hf n (Nat.lt_succ_self n))
    have h3 : (2 ^ w - 1) * 2 ^ (w * n) + 2 ^ (w * n) = 2 ^ (w * (n + 1)) := by
      have hpos : 1 ≤ 2 ^ w := Nat.two_pow_pos w
      calc (2 ^ w - 1) * 2 ^ (w * n) + 2 ^ (w * n)
          = (2 ^ w - 1 + 1) * 2 ^ (w * n) := by rw [Nat.add_mul, one_mul]
        _ = 2 ^ w * 2 ^ (w * n) := by rw [Nat.sub_add_cancel hpos]
        _ = 2 ^ (w * (n + 1)) := by rw [← pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have h4 : f n * 2 ^ (w * n) ≤ (2 ^ w - 1) * 2 ^ (w * n) := Nat.mul_le_mul_right _ h2
    unfold packLanes at h1
    lia

lemma packLanes_testBit {w n : ℕ} {f : ℕ → ℕ} (hw : 0 < w)
    (hf : ∀ ℓ < n, f ℓ < 2 ^ w) (k : ℕ) :
    (packLanes w n f).testBit k = if k / w < n then (f (k / w)).testBit (k % w) else false := by
  induction n generalizing k with
  | zero => simp [packLanes]
  | succ n ih =>
    have hf' : ∀ ℓ < n, f ℓ < 2 ^ w := fun ℓ hℓ => hf ℓ (Nat.lt_succ_of_lt hℓ)
    have hlow : packLanes w n f < 2 ^ (w * n) := packLanes_lt hf'
    have hsum : packLanes w (n + 1) f = packLanes w n f + f n * 2 ^ (w * n) := by
      unfold packLanes; rw [Finset.sum_range_succ]
    rw [hsum, add_comm, mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlow]
    by_cases hlt : k < w * n
    · have hdiv : k / w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm])
      have hdiv1 : k / w < n + 1 := Nat.lt_succ_of_lt hdiv
      simp only [hlt, ↓reduceIte]
      rw [ih hf' k]
      simp only [hdiv, hdiv1, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      have hge : n ≤ k / w := (Nat.le_div_iff_mul_le hw).mpr (by rw [mul_comm]; lia)
      by_cases heq : k / w = n
      · rw [heq]
        simp only [Nat.lt_succ_self, ↓reduceIte]
        have hrem : k - w * n = k % w := by
          have := Nat.div_add_mod k w
          rw [heq] at this; lia
        rw [hrem]
      · have hnot : ¬ (k / w < n + 1) := by lia
        simp only [hnot, ↓reduceIte]
        have hge2 : w ≤ k - w * n := by
          have h1 : n + 1 ≤ k / w := by lia
          have h2 := (Nat.le_div_iff_mul_le hw).mp h1
          rw [Nat.succ_mul] at h2; lia
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (hf n (Nat.lt_succ_self n)) (Nat.pow_le_pow_right (by decide) hge2))

lemma packLanes_eq_self {w n x : ℕ} (hw : 0 < w) (hx : x < 2 ^ (w * n)) :
    x = packLanes w n (fun ℓ => (x >>> (w * ℓ)) % 2 ^ w) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [packLanes_testBit hw (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos w))]
  by_cases hlt : k / w < n
  · simp only [hlt, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have hrem : k % w < w := Nat.mod_lt k hw
    simp only [decide_eq_true hrem, Bool.true_and]
    rw [Nat.div_add_mod k w]
  · simp only [hlt, ↓reduceIte]
    have hge : w * n ≤ k := by
      have : n ≤ k / w := Nat.le_of_not_lt hlt
      have := (Nat.le_div_iff_mul_le hw).mp this
      rw [mul_comm] at this; exact this
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))

lemma repW_eq_packLanes {w n pat : ℕ} (hw : 0 < w) :
    repW w n pat = packLanes w n (fun _ => pat) := by
  unfold repW packLanes
  dsimp only
  rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul, ← Finset.mul_sum]
  congr 1
  have hgeom : (2 ^ w - 1) * (∑ ℓ ∈ Finset.range n, 2 ^ (w * ℓ)) = 2 ^ (w * n) - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      have h1 : (2 ^ w - 1) * 2 ^ (w * n) = 2 ^ (w * (n + 1)) - 2 ^ (w * n) := by
        rw [Nat.sub_mul, one_mul, Nat.mul_add, Nat.mul_one, pow_add, mul_comm (2 ^ (w * n))]
      rw [h1]
      have hpos1 : 1 ≤ 2 ^ (w * n) := Nat.two_pow_pos _
      have hpos2 : 2 ^ (w * n) ≤ 2 ^ (w * (n + 1)) :=
        Nat.pow_le_pow_right (by decide) (by lia)
      lia
  have hpos : 0 < 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := Nat.le_self_pow hw.ne' 2
    lia
  rw [← hgeom, Nat.mul_div_cancel_left _ hpos]

lemma packLanes_add (w n : ℕ) (f g : ℕ → ℕ) :
    packLanes w n f + packLanes w n g = packLanes w n (fun ℓ => f ℓ + g ℓ) := by
  unfold packLanes; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => by rw [Nat.add_mul]

lemma packLanes_mul_const (w n c : ℕ) (f : ℕ → ℕ) :
    c * packLanes w n f = packLanes w n (fun ℓ => c * f ℓ) := by
  unfold packLanes; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => by rw [Nat.mul_assoc]

lemma packLanes_sub {w n : ℕ} {f g : ℕ → ℕ} (hle : ∀ ℓ < n, g ℓ ≤ f ℓ) :
    packLanes w n f - packLanes w n g = packLanes w n (fun ℓ => f ℓ - g ℓ) := by
  apply Nat.sub_eq_of_eq_add
  rw [packLanes_add]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  dsimp only
  rw [Nat.sub_add_cancel (hle ℓ (Finset.mem_range.mp hℓ))]

lemma packLanes_land {w n : ℕ} {f g : ℕ → ℕ} (hw : 0 < w)
    (hf : ∀ ℓ < n, f ℓ < 2 ^ w) (hg : ∀ ℓ < n, g ℓ < 2 ^ w) :
    packLanes w n f &&& packLanes w n g = packLanes w n (fun ℓ => f ℓ &&& g ℓ) := by
  have hfg : ∀ ℓ < n, f ℓ &&& g ℓ < 2 ^ w := fun ℓ hℓ =>
    Nat.and_lt_two_pow (f ℓ) (hg ℓ hℓ)
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, packLanes_testBit hw hf, packLanes_testBit hw hg, packLanes_testBit hw hfg]
  by_cases hlt : k / w < n
  · simp only [hlt, ↓reduceIte, Nat.testBit_and]
  · simp only [hlt, ↓reduceIte, Bool.and_self]

lemma packLanes_shift_eq {w n s : ℕ} {f : ℕ → ℕ}
    (hs0 : 0 < s) (hsw : s < w) (hf : ∀ ℓ < n, f ℓ < 2 ^ w) :
    packLanes w n f >>> s =
      packLanes w n (fun ℓ => f ℓ / 2 ^ s + if ℓ + 1 < n then (f (ℓ + 1) % 2 ^ s) * 2 ^ (w - s) else 0) := by
  set g : ℕ → ℕ := fun ℓ => f ℓ / 2 ^ s + if ℓ + 1 < n then (f (ℓ + 1) % 2 ^ s) * 2 ^ (w - s) else 0
  have hg : ∀ ℓ < n, g ℓ < 2 ^ w := by
    intro ℓ hℓ
    dsimp [g]
    have h1 : f ℓ / 2 ^ s < 2 ^ (w - s) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← pow_add, Nat.sub_add_cancel hsw.le]
      exact hf ℓ hℓ
    split_ifs with hlt
    · have h2 : f (ℓ + 1) % 2 ^ s ≤ 2 ^ s - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos s))
      have h3 : (2 ^ s - 1) * 2 ^ (w - s) + 2 ^ (w - s) = 2 ^ w := by
        calc (2 ^ s - 1) * 2 ^ (w - s) + 2 ^ (w - s)
            = (2 ^ s - 1 + 1) * 2 ^ (w - s) := by rw [Nat.add_mul, one_mul]
          _ = 2 ^ s * 2 ^ (w - s) := by rw [Nat.sub_add_cancel (Nat.two_pow_pos s)]
          _ = 2 ^ w := by rw [← pow_add, Nat.add_sub_of_le hsw.le]
      have h4 : (f (ℓ + 1) % 2 ^ s) * 2 ^ (w - s) ≤ (2 ^ s - 1) * 2 ^ (w - s) :=
        Nat.mul_le_mul_right _ h2
      lia
    · exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by lia))
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, packLanes_testBit (by lia) hf, packLanes_testBit (by lia) hg]
  set ℓ := k / w
  set r := k % w
  have hr : r < w := Nat.mod_lt k (by lia)
  have hk_eq : w * ℓ + r = k := by
    dsimp [ℓ, r]; exact Nat.div_add_mod k w
  by_cases hlt : ℓ < n
  · simp only [hlt, ↓reduceIte]
    by_cases hrs : r + s < w
    · have hdiv : (s + k) / w = ℓ := by
        rw [← hk_eq, show s + (w * ℓ + r) = w * ℓ + (r + s) by lia]
        rw [Nat.mul_add_div (by lia), Nat.div_eq_of_lt hrs, Nat.add_zero]
      have hmod : (s + k) % w = r + s := by
        rw [← hk_eq, show s + (w * ℓ + r) = w * ℓ + (r + s) by lia]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrs]
      rw [hdiv, hmod]
      simp only [hlt, ↓reduceIte]
      have h1 : f ℓ / 2 ^ s < 2 ^ (w - s) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← pow_add, Nat.sub_add_cancel hsw.le]
        exact hf ℓ hlt
      dsimp [g]
      split_ifs with hlt2
      · rw [add_comm (f ℓ / 2 ^ s), mul_comm (f (ℓ + 1) % 2 ^ s) (2 ^ (w - s)),
          Nat.testBit_two_pow_mul_add _ h1]
        simp only [show r < w - s by lia, ↓reduceIte, Nat.testBit_div_two_pow]
      · rw [Nat.add_zero, Nat.testBit_div_two_pow]
    · have hdiv : (s + k) / w = ℓ + 1 := by
        rw [← hk_eq, show s + (w * ℓ + r) = w * (ℓ + 1) + (r + s - w) by rw [Nat.mul_add, Nat.mul_one]; lia]
        rw [Nat.mul_add_div (by lia), Nat.div_eq_of_lt (by lia : r + s - w < w), Nat.add_zero]
      have hmod : (s + k) % w = r + s - w := by
        rw [← hk_eq, show s + (w * ℓ + r) = w * (ℓ + 1) + (r + s - w) by rw [Nat.mul_add, Nat.mul_one]; lia]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by lia : r + s - w < w)]
      rw [hdiv, hmod]
      have h1 : f ℓ / 2 ^ s < 2 ^ (w - s) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← pow_add, Nat.sub_add_cancel hsw.le]
        exact hf ℓ hlt
      dsimp [g]
      by_cases hlt2 : ℓ + 1 < n
      · simp only [hlt2, ↓reduceIte]
        rw [add_comm (f ℓ / 2 ^ s), mul_comm (f (ℓ + 1) % 2 ^ s) (2 ^ (w - s)),
          Nat.testBit_two_pow_mul_add _ h1]
        simp only [show ¬ (r < w - s) by lia, ↓reduceIte, Nat.testBit_mod_two_pow,
          decide_eq_true (by lia : r - (w - s) < s), Bool.true_and]
        congr 1; lia
      · simp only [hlt2, ↓reduceIte, Nat.add_zero]
        exact (Nat.testBit_lt_two_pow
          (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by lia : w - s ≤ r)))).symm
  · simp only [hlt, ↓reduceIte]
    have hnot : ¬ ((s + k) / w < n) := by
      have h1 : k / w ≤ (s + k) / w := Nat.div_le_div_right (by lia)
      lia
    simp only [hnot, ↓reduceIte]

def pop16Local (x : ℕ) : ℕ :=
  let x1 := x - ((x >>> 1) &&& 0x5555)
  let x2 := (x1 &&& 0x3333) + ((x1 >>> 2) &&& 0x3333)
  let x3 := (x2 + (x2 >>> 4)) &&& 0x0f0f
  (x3 + (x3 >>> 8)) &&& 0x00ff

def pop4Local (z : ℕ) : ℕ :=
  let z1 := z - ((z >>> 1) &&& 0x5)
  (z1 &&& 0x3) + ((z1 >>> 2) &&& 0x3)

lemma pop4Local_eq : ∀ z < 16, pop4Local z = bitCount 4 z := by
  decide

lemma pop16Local_eq {x : ℕ} (hx : x < 2 ^ 16) : pop16Local x = bitCount 16 x := by
  set a0 := x % 16
  set a1 := (x / 16) % 16
  set a2 := (x / 256) % 16
  set a3 := (x / 4096) % 16
  have hx_eq : x = a0 + 16 * a1 + 256 * a2 + 4096 * a3 := by dsimp [a0, a1, a2, a3]; lia
  have hlt0 : a0 < 16 := Nat.mod_lt _ (by decide)
  have hlt1 : a1 < 16 := Nat.mod_lt _ (by decide)
  have hlt2 : a2 < 16 := Nat.mod_lt _ (by decide)
  have hlt3 : a3 < 16 := Nat.mod_lt _ (by decide)
  have hpack : x = packLanes 4 4 (fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) := by
    unfold packLanes
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num; lia
  have hf4 : ∀ ℓ < 4, (match ℓ with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) < 2 ^ 4 := by
    intro ℓ hℓ; rcases (by lia : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl | rfl <;> simpa
  have h55 : (0x5555 : ℕ) = packLanes 4 4 (fun _ => 0x5) := by decide
  have h33 : (0x3333 : ℕ) = packLanes 4 4 (fun _ => 0x3) := by decide
  -- Compute x1, x2 in 4-bit lanes directly via packLanes 4 4!
  set f : ℕ → ℕ := fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
  have hx1_lane : x - ((x >>> 1) &&& 0x5555) =
      packLanes 4 4 (fun ℓ => f ℓ - ((f ℓ >>> 1) &&& 0x5)) := by
    rw [hpack, packLanes_shift_eq (by decide) (by decide) hf4, h55]
    rw [packLanes_land (by decide) (fun ℓ hℓ => by
      have h1 := hf4 ℓ hℓ
      split_ifs with hlt
      · have h2 := hf4 (ℓ + 1) hlt; lia
      · lia) (fun _ _ => by decide)]
    have hland_eq : (fun ℓ =>
        (f ℓ / 2 ^ 1 + if ℓ + 1 < 4 then f (ℓ + 1) % 2 ^ 1 * 2 ^ (4 - 1) else 0) &&& 0x5) =
        (fun ℓ => (f ℓ >>> 1) &&& 0x5) := by
      funext ℓ
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hk : (0x5 : ℕ).testBit k = true
      · have hk3 : k < 3 := by
          by_contra hge
          have : (0x5 : ℕ).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0x5 < 2 ^ 3)
              (Nat.pow_le_pow_right (by decide) (by lia)))
          rw [this] at hk; cases hk
        rw [hk, Bool.and_true, Bool.and_true]
        by_cases hlt : ℓ < 4
        · have h1 : f ℓ / 2 ^ 1 < 2 ^ 3 := by have := hf4 ℓ hlt; lia
          split_ifs
          · rw [add_comm (f ℓ / 2 ^ 1), mul_comm _ (2 ^ 3), Nat.testBit_two_pow_mul_add _ h1]
            simp only [hk3, ↓reduceIte, Nat.testBit_div_two_pow, show 1 + k = k + 1 by lia]
          · rw [Nat.add_zero, Nat.testBit_div_two_pow, show 1 + k = k + 1 by lia]
        · have hf0 : f ℓ = a3 := by dsimp [f]; rcases ℓ with _ | _ | _ | _ | _ <;> simp at hlt ⊢
          have h1 : f ℓ / 2 ^ 1 < 2 ^ 3 := by rw [hf0]; lia
          split_ifs
          · lia
          · rw [Nat.add_zero, Nat.testBit_div_two_pow, show 1 + k = k + 1 by lia]
      · have hkf : (0x5 : ℕ).testBit k = false := Bool.eq_false_iff.mpr hk
        rw [hkf, Bool.and_false, Bool.and_false]
    rw [hland_eq]
    refine packLanes_sub fun ℓ hℓ => ?_
    have : ∀ z < 16, (z >>> 1) &&& 0x5 ≤ z := by decide
    exact this (f ℓ) (hf4 ℓ hℓ)
  set g : ℕ → ℕ := fun ℓ => f ℓ - ((f ℓ >>> 1) &&& 0x5)
  have hg4 : ∀ ℓ < 4, g ℓ < 2 ^ 4 := fun ℓ hℓ => lt_of_le_of_lt (Nat.sub_le _ _) (hf4 ℓ hℓ)
  have hx2_lane : ((x - ((x >>> 1) &&& 0x5555)) &&& 0x3333) +
      (((x - ((x >>> 1) &&& 0x5555)) >>> 2) &&& 0x3333) =
      packLanes 4 4 (fun ℓ => pop4Local (f ℓ)) := by
    rw [hx1_lane, h33, packLanes_land (by decide) hg4 (fun _ _ => by decide),
      packLanes_shift_eq (by decide) (by decide) hg4,
      packLanes_land (by decide) (fun ℓ hℓ => by
        have h1 := hg4 ℓ hℓ
        split_ifs with hlt
        · have h2 := hg4 (ℓ + 1) hlt; lia
        · lia) (fun _ _ => by decide),
      packLanes_add]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    dsimp only
    congr 1
    have hℓ4 : ℓ < 4 := Finset.mem_range.mp hℓ
    unfold pop4Local
    change (g ℓ &&& 0x3) + _ = (g ℓ &&& 0x3) + ((g ℓ >>> 2) &&& 0x3)
    congr 1
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : (0x3 : ℕ).testBit k = true
    · have hk2 : k < 2 := by
        by_contra hge
        have : (0x3 : ℕ).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0x3 < 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (by lia)))
        rw [this] at hk; cases hk
      rw [hk, Bool.and_true, Bool.and_true]
      have h1 : g ℓ / 2 ^ 2 < 2 ^ 2 := by have := hg4 ℓ hℓ4; lia
      split_ifs
      · rw [add_comm (g ℓ / 2 ^ 2), mul_comm _ (2 ^ 2), Nat.testBit_two_pow_mul_add _ h1]
        simp only [hk2, ↓reduceIte, Nat.testBit_div_two_pow, show 2 + k = k + 2 by lia]
      · rw [Nat.add_zero, Nat.testBit_div_two_pow, show 2 + k = k + 2 by lia]
    · have hkf : (0x3 : ℕ).testBit k = false := Bool.eq_false_iff.mpr hk
      rw [hkf, Bool.and_false, Bool.and_false]
  -- Finish steps 3 & 4 directly on the 4 nibbles p0, p1, p2, p3 <= 4!
  have hp4_le : ∀ z < 16, pop4Local z ≤ 4 := by decide
  set p0 := pop4Local a0; set p1 := pop4Local a1; set p2 := pop4Local a2; set p3 := pop4Local a3
  have hp0 : p0 ≤ 4 := hp4_le a0 hlt0
  have hp1 : p1 ≤ 4 := hp4_le a1 hlt1
  have hp2 : p2 ≤ 4 := hp4_le a2 hlt2
  have hp3 : p3 ≤ 4 := hp4_le a3 hlt3
  have hx2_val : ((x - ((x >>> 1) &&& 0x5555)) &&& 0x3333) +
      (((x - ((x >>> 1) &&& 0x5555)) >>> 2) &&& 0x3333) =
      p0 + 16 * p1 + 256 * p2 + 4096 * p3 := by
    rw [hx2_lane]; unfold packLanes
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    dsimp [f, p0, p1, p2, p3]; ring
  have hstep34 : ∀ q0 q1 q2 q3 : ℕ, q0 ≤ 4 → q1 ≤ 4 → q2 ≤ 4 → q3 ≤ 4 →
      let y := q0 + 16 * q1 + 256 * q2 + 4096 * q3
      let z := (y + (y >>> 4)) &&& 0x0f0f
      (z + (z >>> 8)) &&& 0x00ff = q0 + q1 + q2 + q3 := by
    intro q0 q1 q2 q3 h0 h1 h2 h3
    dsimp only
    have hy4 : (q0 + 16 * q1 + 256 * q2 + 4096 * q3) >>> 4 = q1 + 16 * q2 + 256 * q3 := by
      rw [Nat.shiftRight_eq_div_pow]; lia
    rw [hy4]
    have hsum1 : (q0 + 16 * q1 + 256 * q2 + 4096 * q3) + (q1 + 16 * q2 + 256 * q3) =
        packLanes 4 4 (fun i => match i with | 0 => q0 + q1 | 1 => q1 + q2 | 2 => q2 + q3 | _ => q3) := by
      unfold packLanes
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num; lia
    have h0f : (0x0f0f : ℕ) = packLanes 4 4 (fun i => match i with | 0 => 0xf | 1 => 0 | 2 => 0xf | _ => 0) := by
      decide
    rw [hsum1, h0f, packLanes_land (by decide) (fun ℓ hℓ => by
      rcases (by lia : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl | rfl <;> lia)
      (fun ℓ hℓ => by rcases (by lia : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl | rfl <;> decide)]
    have hz_val : packLanes 4 4 (fun ℓ =>
        (match ℓ with | 0 => q0 + q1 | 1 => q1 + q2 | 2 => q2 + q3 | _ => q3) &&&
        (match ℓ with | 0 => 0xf | 1 => 0 | 2 => 0xf | _ => 0)) =
        (q0 + q1) + 256 * (q2 + q3) := by
      unfold packLanes
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have ha : (q0 + q1) &&& 0xf = q0 + q1 := by
        rw [show (0xf : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by lia)]
      have hc : (q2 + q3) &&& 0xf = q2 + q3 := by
        rw [show (0xf : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by lia)]
      simp only [Nat.and_zero, ha, hc]
      ring
    rw [hz_val]
    have hz8 : ((q0 + q1) + 256 * (q2 + q3)) >>> 8 = q2 + q3 := by
      rw [Nat.shiftRight_eq_div_pow]; lia
    rw [hz8, show (0x00ff : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have : ((q0 + q1) + 256 * (q2 + q3) + (q2 + q3)) % 2 ^ 8 = q0 + q1 + q2 + q3 := by
      rw [show (q0 + q1) + 256 * (q2 + q3) + (q2 + q3) = (q0 + q1 + q2 + q3) + 2 ^ 8 * (q2 + q3) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]
    exact this
  have hpop_eq : pop16Local x = p0 + p1 + p2 + p3 := by
    unfold pop16Local; dsimp only; rw [hx2_val]; exact hstep34 p0 p1 p2 p3 hp0 hp1 hp2 hp3
  rw [hpop_eq]
  dsimp [p0, p1, p2, p3]
  rw [pop4Local_eq a0 hlt0, pop4Local_eq a1 hlt1, pop4Local_eq a2 hlt2, pop4Local_eq a3 hlt3]
  have hbc : bitCount 16 x = bitCount 4 a0 + bitCount 4 a1 + bitCount 4 a2 + bitCount 4 a3 := by
    unfold bitCount
    have hsplit : ∀ k < 16, x.testBit k =
        if k < 4 then a0.testBit k
        else if k < 8 then a1.testBit (k - 4)
        else if k < 12 then a2.testBit (k - 8)
        else a3.testBit (k - 12) := by
      intro k hk
      rw [hpack, packLanes_testBit (by decide) hf4 k]
      have hk4 : k / 4 < 4 := by lia
      simp only [hk4, ↓reduceIte]
      by_cases h0 : k < 4
      · have hd : k / 4 = 0 := by lia
        have hm : k % 4 = k := by lia
        simp only [h0, ↓reduceIte, hd, hm]
      · by_cases h1 : k < 8
        · have hd : k / 4 = 1 := by lia
          have hm : k % 4 = k - 4 := by lia
          simp only [h0, h1, ↓reduceIte, hd, hm]
        · by_cases h2 : k < 12
          · have hd : k / 4 = 2 := by lia
            have hm : k % 4 = k - 8 := by lia
            simp only [h0, h1, h2, ↓reduceIte, hd, hm]
          · have hd : k / 4 = 3 := by lia
            have hm : k % 4 = k - 12 := by lia
            simp only [h0, h1, h2, ↓reduceIte, hd, hm]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    repeat rw [hsplit _ (by decide)]
    simp only [show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide,
      show (2 : ℕ) < 4 by decide, show (3 : ℕ) < 4 by decide,
      show ¬ ((4 : ℕ) < 4) by decide, show (4 : ℕ) < 8 by decide,
      show ¬ ((5 : ℕ) < 4) by decide, show (5 : ℕ) < 8 by decide,
      show ¬ ((6 : ℕ) < 4) by decide, show (6 : ℕ) < 8 by decide,
      show ¬ ((7 : ℕ) < 4) by decide, show (7 : ℕ) < 8 by decide,
      show ¬ ((8 : ℕ) < 4) by decide, show ¬ ((8 : ℕ) < 8) by decide, show (8 : ℕ) < 12 by decide,
      show ¬ ((9 : ℕ) < 4) by decide, show ¬ ((9 : ℕ) < 8) by decide, show (9 : ℕ) < 12 by decide,
      show ¬ ((10 : ℕ) < 4) by decide, show ¬ ((10 : ℕ) < 8) by decide, show (10 : ℕ) < 12 by decide,
      show ¬ ((11 : ℕ) < 4) by decide, show ¬ ((11 : ℕ) < 8) by decide, show (11 : ℕ) < 12 by decide,
      show ¬ ((12 : ℕ) < 4) by decide, show ¬ ((12 : ℕ) < 8) by decide, show ¬ ((12 : ℕ) < 12) by decide,
      show ¬ ((13 : ℕ) < 4) by decide, show ¬ ((13 : ℕ) < 8) by decide, show ¬ ((13 : ℕ) < 12) by decide,
      show ¬ ((14 : ℕ) < 4) by decide, show ¬ ((14 : ℕ) < 8) by decide, show ¬ ((14 : ℕ) < 12) by decide,
      show ¬ ((15 : ℕ) < 4) by decide, show ¬ ((15 : ℕ) < 8) by decide, show ¬ ((15 : ℕ) < 12) by decide,
      ↓reduceIte]
    ring
  rw [hbc]

lemma pop16Wide_packLanes {n : ℕ} {f : ℕ → ℕ} (hf : ∀ ℓ < n, f ℓ < 2 ^ 16) :
    pop16Wide (repW 16 n 0x5555) (repW 16 n 0x3333) (repW 16 n 0x0f0f) (repW 16 n 0x00ff)
      (packLanes 16 n f) = packLanes 16 n (fun ℓ => pop16Local (f ℓ)) := by
  have hm55 : repW 16 n 0x5555 = packLanes 16 n (fun _ => 0x5555) := repW_eq_packLanes (by decide)
  have hm33 : repW 16 n 0x3333 = packLanes 16 n (fun _ => 0x3333) := repW_eq_packLanes (by decide)
  have hm0f : repW 16 n 0x0f0f = packLanes 16 n (fun _ => 0x0f0f) := repW_eq_packLanes (by decide)
  have hm00ff : repW 16 n 0x00ff = packLanes 16 n (fun _ => 0x00ff) := repW_eq_packLanes (by decide)
  unfold pop16Wide
  dsimp only
  rw [hm55, hm33, hm0f, hm00ff]
  -- Step 1: x1 = x - ((x >>> 1) &&& m55)
  have hs1 : packLanes 16 n f - ((packLanes 16 n f >>> 1) &&& packLanes 16 n (fun _ => 0x5555)) =
      packLanes 16 n (fun ℓ => f ℓ - ((f ℓ >>> 1) &&& 0x5555)) := by
    rw [packLanes_shift_eq (by decide) (by decide) hf]
    rw [packLanes_land (by decide) (fun ℓ hℓ => by
      have h1 := hf ℓ hℓ
      split_ifs with hlt
      · have h2 := hf (ℓ + 1) hlt; lia
      · lia) (fun _ _ => by decide)]
    have hstep1_and : ∀ ℓ < n,
        (f ℓ / 2 ^ 1 + if ℓ + 1 < n then f (ℓ + 1) % 2 ^ 1 * 2 ^ (16 - 1) else 0) &&& 0x5555 =
        (f ℓ >>> 1) &&& 0x5555 := by
      intro ℓ hℓ
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hk : (0x5555 : ℕ).testBit k = true
      · have hk15 : k < 15 := by
          by_contra hge
          have : (0x5555 : ℕ).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0x5555 < 2 ^ 15)
              (Nat.pow_le_pow_right (by decide) (by lia)))
          rw [this] at hk; cases hk
        rw [hk, Bool.and_true, Bool.and_true]
        have h1 : f ℓ / 2 ^ 1 < 2 ^ 15 := by have := hf ℓ hℓ; lia
        split_ifs
        · rw [add_comm (f ℓ / 2 ^ 1), mul_comm _ (2 ^ 15), Nat.testBit_two_pow_mul_add _ h1]
          simp only [hk15, ↓reduceIte, Nat.testBit_div_two_pow, show 1 + k = k + 1 by lia]
        · rw [Nat.add_zero, Nat.testBit_div_two_pow, show 1 + k = k + 1 by lia]
      · have hkf : (0x5555 : ℕ).testBit k = false := Bool.eq_false_iff.mpr hk
        rw [hkf, Bool.and_false, Bool.and_false]
    have hland : packLanes 16 n (fun ℓ =>
        (f ℓ / 2 ^ 1 + if ℓ + 1 < n then f (ℓ + 1) % 2 ^ 1 * 2 ^ (16 - 1) else 0) &&& 0x5555) =
        packLanes 16 n (fun ℓ => (f ℓ >>> 1) &&& 0x5555) :=
      Finset.sum_congr rfl fun ℓ hℓ => by dsimp only; rw [hstep1_and ℓ (Finset.mem_range.mp hℓ)]
    rw [hland]
    refine packLanes_sub fun ℓ hℓ => ?_
    have hle1 : (f ℓ >>> 1) &&& 0x5555 ≤ f ℓ >>> 1 := Nat.and_le_left
    have hle2 : f ℓ >>> 1 ≤ f ℓ := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
    exact hle1.trans hle2
  rw [hs1]
  set f1 : ℕ → ℕ := fun ℓ => f ℓ - ((f ℓ >>> 1) &&& 0x5555)
  have hf1 : ∀ ℓ < n, f1 ℓ < 2 ^ 16 := fun ℓ hℓ => lt_of_le_of_lt (Nat.sub_le _ _) (hf ℓ hℓ)
  -- Step 2: x2 = (x1 &&& m33) + ((x1 >>> 2) &&& m33)
  have hs2 : (packLanes 16 n f1 &&& packLanes 16 n (fun _ => 0x3333)) +
      ((packLanes 16 n f1 >>> 2) &&& packLanes 16 n (fun _ => 0x3333)) =
      packLanes 16 n (fun ℓ => (f1 ℓ &&& 0x3333) + ((f1 ℓ >>> 2) &&& 0x3333)) := by
    rw [packLanes_land (by decide) hf1 (fun _ _ => by decide),
      packLanes_shift_eq (by decide) (by decide) hf1,
      packLanes_land (by decide) (fun ℓ hℓ => by
        have h1 := hf1 ℓ hℓ
        split_ifs with hlt
        · have h2 := hf1 (ℓ + 1) hlt; lia
        · lia) (fun _ _ => by decide),
      packLanes_add]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓn : ℓ < n := Finset.mem_range.mp hℓ
    dsimp only
    congr 1; congr 1
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : (0x3333 : ℕ).testBit k = true
    · have hk14 : k < 14 := by
        by_contra hge
        have : (0x3333 : ℕ).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0x3333 < 2 ^ 14)
            (Nat.pow_le_pow_right (by decide) (by lia)))
        rw [this] at hk; cases hk
      rw [hk, Bool.and_true, Bool.and_true]
      have h1 : f1 ℓ / 2 ^ 2 < 2 ^ 14 := by have := hf1 ℓ hℓn; lia
      split_ifs
      · rw [add_comm (f1 ℓ / 2 ^ 2), mul_comm _ (2 ^ 14), Nat.testBit_two_pow_mul_add _ h1]
        simp only [hk14, ↓reduceIte, Nat.testBit_div_two_pow, show 2 + k = k + 2 by lia]
      · rw [Nat.add_zero, Nat.testBit_div_two_pow, show 2 + k = k + 2 by lia]
    · have hkf : (0x3333 : ℕ).testBit k = false := Bool.eq_false_iff.mpr hk
      rw [hkf, Bool.and_false, Bool.and_false]
  rw [hs2]
  set f2 : ℕ → ℕ := fun ℓ => (f1 ℓ &&& 0x3333) + ((f1 ℓ >>> 2) &&& 0x3333)
  -- Each nibble of f2 ℓ is <= 6 (since x &&& 0x3333 has every nibble <= 3), so zero carry out of bit 15!
  have hf2_bd : ∀ ℓ < n, f2 ℓ ≤ 0x6666 ∧ f2 ℓ % 16 ≤ 6 := by
    intro ℓ _
    have h1 : f1 ℓ &&& 0x3333 ≤ 0x3333 := Nat.and_le_right
    have h2 : (f1 ℓ >>> 2) &&& 0x3333 ≤ 0x3333 := Nat.and_le_right
    have hm1 : (f1 ℓ &&& 0x3333) % 16 ≤ 3 := by
      have : (f1 ℓ &&& 0x3333) % 16 = (f1 ℓ &&& 0x3333) &&& 0xf := by
        rw [show (0xf : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      rw [this, Nat.and_assoc, show (0x3333 &&& 0xf : ℕ) = 3 by decide]
      exact Nat.and_le_right
    have hm2 : ((f1 ℓ >>> 2) &&& 0x3333) % 16 ≤ 3 := by
      have : ((f1 ℓ >>> 2) &&& 0x3333) % 16 = ((f1 ℓ >>> 2) &&& 0x3333) &&& 0xf := by
        rw [show (0xf : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      rw [this, Nat.and_assoc, show (0x3333 &&& 0xf : ℕ) = 3 by decide]
      exact Nat.and_le_right
    dsimp [f2]
    exact ⟨by lia, by lia⟩
  have hf2_lt : ∀ ℓ < n, f2 ℓ < 2 ^ 16 := fun ℓ hℓ => by have := (hf2_bd ℓ hℓ).1; lia
  -- Step 3: x3 = (x2 + (x2 >>> 4)) &&& m0f
  have hs3 : (packLanes 16 n f2 + (packLanes 16 n f2 >>> 4)) &&& packLanes 16 n (fun _ => 0x0f0f) =
      packLanes 16 n (fun ℓ => (f2 ℓ + (f2 ℓ >>> 4)) &&& 0x0f0f) := by
    rw [packLanes_shift_eq (by decide) (by decide) hf2_lt, packLanes_add]
    rw [packLanes_land (by decide) (fun ℓ hℓ => by
      have h1 := (hf2_bd ℓ hℓ).1
      split_ifs with hlt
      · have h2 := (hf2_bd (ℓ + 1) hlt).2; lia
      · lia) (fun _ _ => by decide)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    dsimp only
    congr 1
    have h0f_lt : (0x0f0f : ℕ) < 2 ^ 12 := by decide
    have hmod_and : ∀ a b : ℕ, (a + b * 2 ^ 12) &&& 0x0f0f = a &&& 0x0f0f := by
      intro a b
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and]
      by_cases hk : (0x0f0f : ℕ).testBit k = true
      · have hk12 : k < 12 := by
          by_contra hge
          have : (0x0f0f : ℕ).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h0f_lt (Nat.pow_le_pow_right (by decide) (by lia)))
          rw [this] at hk; cases hk
        rw [hk, Bool.and_true, Bool.and_true]
        have h1 : (a + b * 2 ^ 12) % 2 ^ 12 = a % 2 ^ 12 := by
          rw [mul_comm, Nat.add_mul_mod_self_left]
        have h2 : ((a + b * 2 ^ 12) % 2 ^ 12).testBit k = (a % 2 ^ 12).testBit k := by rw [h1]
        simpa only [Nat.testBit_mod_two_pow, decide_eq_true hk12, Bool.true_and] using h2
      · have hkf : (0x0f0f : ℕ).testBit k = false := Bool.eq_false_iff.mpr hk
        rw [hkf, Bool.and_false, Bool.and_false]
    split_ifs
    · rw [← Nat.add_assoc, show 16 - 4 = 12 by decide, hmod_and, Nat.shiftRight_eq_div_pow]
    · rw [Nat.add_zero, Nat.shiftRight_eq_div_pow]
  rw [hs3]
  set f3 : ℕ → ℕ := fun ℓ => (f2 ℓ + (f2 ℓ >>> 4)) &&& 0x0f0f
  have hf3_bd : ∀ ℓ < n, f3 ℓ ≤ 0x0f0f ∧ f3 ℓ % 256 ≤ 15 := by
    intro ℓ _
    have h1 : f3 ℓ ≤ 0x0f0f := Nat.and_le_right
    have hm : f3 ℓ % 256 ≤ 15 := by
      have : f3 ℓ % 256 = f3 ℓ &&& 0xff := by
        rw [show (0xff : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [f3] at this ⊢
      rw [this, Nat.and_assoc, show (0x0f0f &&& 0xff : ℕ) = 15 by decide]
      exact Nat.and_le_right
    exact ⟨h1, hm⟩
  have hf3_lt : ∀ ℓ < n, f3 ℓ < 2 ^ 16 := fun ℓ hℓ => by have := (hf3_bd ℓ hℓ).1; lia
  -- Step 4: (x3 + (x3 >>> 8)) &&& m00ff
  rw [packLanes_shift_eq (by decide) (by decide) hf3_lt, packLanes_add]
  rw [packLanes_land (by decide) (fun ℓ hℓ => by
    have h1 := (hf3_bd ℓ hℓ).1
    split_ifs with hlt
    · have h2 := (hf3_bd (ℓ + 1) hlt).2; lia
    · lia) (fun _ _ => by decide)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  dsimp only
  congr 1
  have hmod_and8 : ∀ a b : ℕ, (a + b * 2 ^ 8) &&& 0x00ff = a &&& 0x00ff := by
    intro a b
    rw [show (0x00ff : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, mul_comm, Nat.add_mul_mod_self_left]
  split_ifs
  · rw [← Nat.add_assoc, show 16 - 8 = 8 by decide, hmod_and8, show f3 ℓ / 2 ^ 8 = f3 ℓ >>> 8 by rw [Nat.shiftRight_eq_div_pow]]
    rfl
  · rw [Nat.add_zero, show f3 ℓ / 2 ^ 8 = f3 ℓ >>> 8 by rw [Nat.shiftRight_eq_div_pow]]
    rfl

def momBit (r w pm ℓ : ℕ) : ℕ :=
  ∑ i ∈ Finset.range w, i ^ r * (if pm.testBit (w * ℓ + i) then 1 else 0)

lemma momBit_le_pow {r w pm ℓ : ℕ} (hw : 1 ≤ w) :
    momBit r w pm ℓ ≤ w * (w - 1) ^ r := by
  unfold momBit
  calc ∑ i ∈ Finset.range w, i ^ r * (if pm.testBit (w * ℓ + i) then 1 else 0)
      ≤ ∑ _i ∈ Finset.range w, (w - 1) ^ r := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiw : i ≤ w - 1 := by have := Finset.mem_range.mp hi; lia
        split_ifs
        · rw [mul_one]; exact Nat.pow_le_pow_left hiw r
        · rw [mul_zero]; exact Nat.zero_le _
    _ = w * (w - 1) ^ r := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma momBit_lt_two_pow {r k pm ℓ : ℕ} (hr : r ≤ 3) :
    momBit r (16 * 2 ^ k) pm ℓ < 2 ^ (16 * 2 ^ k) := by
  set w := 16 * 2 ^ k
  have hw1 : 1 ≤ w := by dsimp [w]; have := Nat.two_pow_pos k; lia
  have h1 := momBit_le_pow (r := r) (pm := pm) (ℓ := ℓ) hw1
  have h2 : (w - 1) ^ r ≤ (w - 1) ^ 3 := Nat.pow_le_pow_right (by dsimp [w]; have := Nat.two_pow_pos k; lia) hr
  have h3 : w * (w - 1) ^ 3 < w ^ 4 := by
    have hlt : (w - 1) ^ 3 < w ^ 3 := Nat.pow_lt_pow_left (by lia) (by decide)
    calc w * (w - 1) ^ 3 < w * w ^ 3 := Nat.mul_lt_mul_of_pos_left hlt (by lia)
      _ = w ^ 4 := by ring
  have h4 : w ^ 4 = 2 ^ (16 + 4 * k) := by
    dsimp [w]
    rw [mul_pow, show (16 : ℕ) ^ 4 = 2 ^ 16 by decide, ← pow_mul, ← pow_add, mul_comm k 4]
  have h5_all : ∀ m : ℕ, 16 + 4 * m ≤ 16 * 2 ^ m := by
    intro m; induction m with
    | zero => decide
    | succ m ih =>
      have hp : 1 ≤ 2 ^ m := Nat.two_pow_pos m
      have h2 : 16 * 2 ^ (m + 1) = 32 * 2 ^ m := by rw [pow_succ]; ring
      lia
  have h5 : 16 + 4 * k ≤ 16 * 2 ^ k := h5_all k
  have h6 : 2 ^ (16 + 4 * k) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h5
  have hmul : w * (w - 1) ^ r ≤ w * (w - 1) ^ 3 := Nat.mul_le_mul_left w h2
  lia

lemma local_mom16_identities (y : ℕ) :
    let b0 := bitCount 16 (y &&& 0xaaaa)
    let b1 := bitCount 16 (y &&& 0xcccc)
    let b2 := bitCount 16 (y &&& 0xf0f0)
    let b3 := bitCount 16 (y &&& 0xff00)
    let p01 := bitCount 16 ((y &&& 0xaaaa) &&& (y &&& 0xcccc))
    let p02 := bitCount 16 ((y &&& 0xaaaa) &&& (y &&& 0xf0f0))
    let p03 := bitCount 16 ((y &&& 0xaaaa) &&& (y &&& 0xff00))
    let p12 := bitCount 16 ((y &&& 0xcccc) &&& (y &&& 0xf0f0))
    let p13 := bitCount 16 ((y &&& 0xcccc) &&& (y &&& 0xff00))
    let p23 := bitCount 16 ((y &&& 0xf0f0) &&& (y &&& 0xff00))
    let t012 := bitCount 16 (((y &&& 0xaaaa) &&& (y &&& 0xcccc)) &&& (y &&& 0xf0f0))
    let t013 := bitCount 16 (((y &&& 0xaaaa) &&& (y &&& 0xcccc)) &&& (y &&& 0xff00))
    let t023 := bitCount 16 (((y &&& 0xaaaa) &&& (y &&& 0xf0f0)) &&& (y &&& 0xff00))
    let t123 := bitCount 16 (((y &&& 0xcccc) &&& (y &&& 0xf0f0)) &&& (y &&& 0xff00))
    b0 + 2 * b1 + 4 * b2 + 8 * b3 =
      (∑ i ∈ Finset.range 16, i ^ 1 * (if y.testBit i then 1 else 0)) ∧
    b0 + 4 * b1 + 16 * b2 + 64 * b3 + 4 * p01 + 8 * p02 + 16 * p03 + 16 * p12 + 32 * p13 + 64 * p23 =
      (∑ i ∈ Finset.range 16, i ^ 2 * (if y.testBit i then 1 else 0)) ∧
    b0 + 8 * b1 + 64 * b2 + 512 * b3 + 18 * p01 + 60 * p02 + 216 * p03 + 144 * p12 + 480 * p13 + 1152 * p23
      + 48 * t012 + 96 * t013 + 192 * t023 + 384 * t123 =
      (∑ i ∈ Finset.range 16, i ^ 3 * (if y.testBit i then 1 else 0)) := by
  dsimp only
  have hbit_and : ∀ (m : ℕ) (i : ℕ),
      (if (y &&& m).testBit i then 1 else 0) =
      (if m.testBit i then 1 else 0) * (if y.testBit i then 1 else 0) := by
    intro m i
    rw [Nat.testBit_and]
    cases y.testBit i <;> cases m.testBit i <;> rfl
  have hbit2 : ∀ (m1 m2 : ℕ) (i : ℕ),
      (if ((y &&& m1) &&& (y &&& m2)).testBit i then 1 else 0) =
      (if (m1 &&& m2).testBit i then 1 else 0) * (if y.testBit i then 1 else 0) := by
    intro m1 m2 i
    simp only [Nat.testBit_and]
    cases y.testBit i <;> cases m1.testBit i <;> cases m2.testBit i <;> rfl
  have hbit3 : ∀ (m1 m2 m3 : ℕ) (i : ℕ),
      (if (((y &&& m1) &&& (y &&& m2)) &&& (y &&& m3)).testBit i then 1 else 0) =
      (if (m1 &&& m2 &&& m3).testBit i then 1 else 0) * (if y.testBit i then 1 else 0) := by
    intro m1 m2 m3 i
    simp only [Nat.testBit_and]
    cases y.testBit i <;> cases m1.testBit i <;> cases m2.testBit i <;> cases m3.testBit i <;> rfl
  have hpt1 : ∀ i < 16,
      (if (0xaaaa : ℕ).testBit i then 1 else 0) +
      2 * (if (0xcccc : ℕ).testBit i then 1 else 0) +
      4 * (if (0xf0f0 : ℕ).testBit i then 1 else 0) +
      8 * (if (0xff00 : ℕ).testBit i then 1 else 0) = i ^ 1 := by decide
  have hpt2 : ∀ i < 16,
      (if (0xaaaa : ℕ).testBit i then 1 else 0) +
      4 * (if (0xcccc : ℕ).testBit i then 1 else 0) +
      16 * (if (0xf0f0 : ℕ).testBit i then 1 else 0) +
      64 * (if (0xff00 : ℕ).testBit i then 1 else 0) +
      4 * (if (0xaaaa &&& 0xcccc : ℕ).testBit i then 1 else 0) +
      8 * (if (0xaaaa &&& 0xf0f0 : ℕ).testBit i then 1 else 0) +
      16 * (if (0xaaaa &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      16 * (if (0xcccc &&& 0xf0f0 : ℕ).testBit i then 1 else 0) +
      32 * (if (0xcccc &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      64 * (if (0xf0f0 &&& 0xff00 : ℕ).testBit i then 1 else 0) = i ^ 2 := by decide
  have hpt3 : ∀ i < 16,
      (if (0xaaaa : ℕ).testBit i then 1 else 0) +
      8 * (if (0xcccc : ℕ).testBit i then 1 else 0) +
      64 * (if (0xf0f0 : ℕ).testBit i then 1 else 0) +
      512 * (if (0xff00 : ℕ).testBit i then 1 else 0) +
      18 * (if (0xaaaa &&& 0xcccc : ℕ).testBit i then 1 else 0) +
      60 * (if (0xaaaa &&& 0xf0f0 : ℕ).testBit i then 1 else 0) +
      216 * (if (0xaaaa &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      144 * (if (0xcccc &&& 0xf0f0 : ℕ).testBit i then 1 else 0) +
      480 * (if (0xcccc &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      1152 * (if (0xf0f0 &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      48 * (if (0xaaaa &&& 0xcccc &&& 0xf0f0 : ℕ).testBit i then 1 else 0) +
      96 * (if (0xaaaa &&& 0xcccc &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      192 * (if (0xaaaa &&& 0xf0f0 &&& 0xff00 : ℕ).testBit i then 1 else 0) +
      384 * (if (0xcccc &&& 0xf0f0 &&& 0xff00 : ℕ).testBit i then 1 else 0) = i ^ 3 := by decide
  unfold bitCount
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hbit_and]
    rw [← hpt1 i (Finset.mem_range.mp hi)]
    ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hbit_and, hbit2]
    rw [← hpt2 i (Finset.mem_range.mp hi)]
    ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hbit_and, hbit2, hbit3]
    rw [← hpt3 i (Finset.mem_range.mp hi)]
    ring

lemma pop16Wide_bitCount {nLanes : ℕ} {g : ℕ → ℕ}
    (hg : ∀ ℓ < nLanes, g ℓ < 2 ^ 16) :
    pop16Wide (repW 16 nLanes 0x5555) (repW 16 nLanes 0x3333)
      (repW 16 nLanes 0x0f0f) (repW 16 nLanes 0x00ff) (packLanes 16 nLanes g) =
    packLanes 16 nLanes (fun ℓ => bitCount 16 (g ℓ)) := by
  rw [pop16Wide_packLanes hg]
  refine Finset.sum_congr rfl fun ℓ hℓ => by
    dsimp only; rw [pop16Local_eq (hg ℓ (Finset.mem_range.mp hℓ))]

lemma wideMom16_combine {nLanes : ℕ} {y : ℕ → ℕ}
    {c0 b0 b1 b2 b3 p01 p02 p03 p12 p13 p23 t012 t013 t023 t123 : ℕ}
    (hc0 : c0 = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ)))
    (hb0 : b0 = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xaaaa)))
    (hb1 : b1 = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xcccc)))
    (hb2 : b2 = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xf0f0)))
    (hb3 : b3 = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xff00)))
    (hp01 : p01 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc))))
    (hp02 : p02 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xf0f0))))
    (hp03 : p03 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xff00))))
    (hp12 : p12 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xf0f0))))
    (hp13 : p13 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xff00))))
    (hp23 : p23 = packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xf0f0) &&& (y ℓ &&& 0xff00))))
    (ht012 : t012 = packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc)) &&& (y ℓ &&& 0xf0f0))))
    (ht013 : t013 = packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc)) &&& (y ℓ &&& 0xff00))))
    (ht023 : t023 = packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xf0f0)) &&& (y ℓ &&& 0xff00))))
    (ht123 : t123 = packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xf0f0)) &&& (y ℓ &&& 0xff00)))) :
    c0 = packLanes 16 nLanes (fun ℓ => ∑ i ∈ Finset.range 16, i ^ 0 * (if (y ℓ).testBit i then 1 else 0)) ∧
    b0 + 2 * b1 + 4 * b2 + 8 * b3 =
      packLanes 16 nLanes (fun ℓ => ∑ i ∈ Finset.range 16, i ^ 1 * (if (y ℓ).testBit i then 1 else 0)) ∧
    b0 + 4 * b1 + 16 * b2 + 64 * b3 + 4 * p01 + 8 * p02 + 16 * p03 + 16 * p12 + 32 * p13 + 64 * p23 =
      packLanes 16 nLanes (fun ℓ => ∑ i ∈ Finset.range 16, i ^ 2 * (if (y ℓ).testBit i then 1 else 0)) ∧
    b0 + 8 * b1 + 64 * b2 + 512 * b3 + 18 * p01 + 60 * p02 + 216 * p03 + 144 * p12 + 480 * p13 + 1152 * p23
      + 48 * t012 + 96 * t013 + 192 * t023 + 384 * t123 =
      packLanes 16 nLanes (fun ℓ => ∑ i ∈ Finset.range 16, i ^ 3 * (if (y ℓ).testBit i then 1 else 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc0]; unfold packLanes
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    refine congrArg (· * 2 ^ (16 * ℓ)) ?_
    unfold bitCount; refine Finset.sum_congr rfl fun i _ => by simp
  · rw [hb0, hb1, hb2, hb3]; unfold packLanes
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← (local_mom16_identities (y ℓ)).1]
    simp only [← Nat.mul_assoc, ← Nat.add_mul]
  · rw [hb0, hb1, hb2, hb3, hp01, hp02, hp03, hp12, hp13, hp23]; unfold packLanes
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← (local_mom16_identities (y ℓ)).2.1]
    simp only [← Nat.mul_assoc, ← Nat.add_mul]
  · rw [hb0, hb1, hb2, hb3, hp01, hp02, hp03, hp12, hp13, hp23, ht012, ht013, ht023, ht123]; unfold packLanes
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← (local_mom16_identities (y ℓ)).2.2]
    simp only [← Nat.mul_assoc, ← Nat.add_mul]

lemma wideMom16_spec {nLanes pm : ℕ} (hpm : pm < 2 ^ (16 * nLanes)) :
    let m := wideMom16 nLanes pm
    m.s0 = packLanes 16 nLanes (momBit 0 16 pm) ∧
    m.s1 = packLanes 16 nLanes (momBit 1 16 pm) ∧
    m.s2 = packLanes 16 nLanes (momBit 2 16 pm) ∧
    m.s3 = packLanes 16 nLanes (momBit 3 16 pm) := by
  have h16p : (0 : ℕ) < 16 := by norm_num
  have hma : (0xaaaa : ℕ) < 2 ^ 16 := by norm_num
  have hmc : (0xcccc : ℕ) < 2 ^ 16 := by norm_num
  have hmf : (0xf0f0 : ℕ) < 2 ^ 16 := by norm_num
  have hmff : (0xff00 : ℕ) < 2 ^ 16 := by norm_num
  set y : ℕ → ℕ := fun ℓ => (pm >>> (16 * ℓ)) % 2 ^ 16
  have hy : ∀ ℓ < nLanes, y ℓ < 2 ^ 16 := fun _ _ => Nat.mod_lt _ (by norm_num)
  have hpm_pack : pm = packLanes 16 nLanes y := packLanes_eq_self h16p hpm
  have hy_bit : ∀ ℓ i, i < 16 → (y ℓ).testBit i = pm.testBit (16 * ℓ + i) := by
    intro ℓ i hi
    dsimp only [y]
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftRight]
  have hmom_y : ∀ r, (fun ℓ => ∑ i ∈ Finset.range 16, i ^ r * (if (y ℓ).testBit i then 1 else 0)) =
      momBit r 16 pm := by
    intro r; funext ℓ; unfold momBit
    refine Finset.sum_congr rfl fun i hi => by rw [hy_bit ℓ i (Finset.mem_range.mp hi)]
  have hlt1 : ∀ (m : ℕ), m < 2 ^ 16 → ∀ ℓ < nLanes, y ℓ &&& m < 2 ^ 16 :=
    fun _ hm _ _ => Nat.and_lt_two_pow _ hm
  have hlt2 : ∀ (m1 m2 : ℕ), m2 < 2 ^ 16 → ∀ ℓ < nLanes, (y ℓ &&& m1) &&& (y ℓ &&& m2) < 2 ^ 16 :=
    fun _ _ hm2 _ _ => Nat.and_lt_two_pow _ (Nat.and_lt_two_pow _ hm2)
  have hlt3 : ∀ (m1 m2 m3 : ℕ), m3 < 2 ^ 16 → ∀ ℓ < nLanes,
      ((y ℓ &&& m1) &&& (y ℓ &&& m2)) &&& (y ℓ &&& m3) < 2 ^ 16 :=
    fun _ _ _ hm3 _ _ => Nat.and_lt_two_pow _ (Nat.and_lt_two_pow _ hm3)
  have hland_m : ∀ (m : ℕ), m < 2 ^ 16 →
      pm &&& repW 16 nLanes m = packLanes 16 nLanes (fun ℓ => y ℓ &&& m) := fun m hm => by
    rw [hpm_pack, repW_eq_packLanes h16p, packLanes_land h16p hy (fun _ _ => hm)]
  have hw0 := hland_m 0xaaaa hma
  have hw1 := hland_m 0xcccc hmc
  have hw2 := hland_m 0xf0f0 hmf
  have hw3 := hland_m 0xff00 hmff
  have hw01 : (pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xcccc) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc)) := by
    rw [hw0, hw1, packLanes_land h16p (hlt1 _ hma) (hlt1 _ hmc)]
  have hw02 : (pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xf0f0) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xf0f0)) := by
    rw [hw0, hw2, packLanes_land h16p (hlt1 _ hma) (hlt1 _ hmf)]
  have hw03 : (pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xff00) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xff00)) := by
    rw [hw0, hw3, packLanes_land h16p (hlt1 _ hma) (hlt1 _ hmff)]
  have hw12 : (pm &&& repW 16 nLanes 0xcccc) &&& (pm &&& repW 16 nLanes 0xf0f0) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xf0f0)) := by
    rw [hw1, hw2, packLanes_land h16p (hlt1 _ hmc) (hlt1 _ hmf)]
  have hw13 : (pm &&& repW 16 nLanes 0xcccc) &&& (pm &&& repW 16 nLanes 0xff00) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xff00)) := by
    rw [hw1, hw3, packLanes_land h16p (hlt1 _ hmc) (hlt1 _ hmff)]
  have hw23 : (pm &&& repW 16 nLanes 0xf0f0) &&& (pm &&& repW 16 nLanes 0xff00) =
      packLanes 16 nLanes (fun ℓ => (y ℓ &&& 0xf0f0) &&& (y ℓ &&& 0xff00)) := by
    rw [hw2, hw3, packLanes_land h16p (hlt1 _ hmf) (hlt1 _ hmff)]
  let P := pop16Wide (repW 16 nLanes 0x5555) (repW 16 nLanes 0x3333)
    (repW 16 nLanes 0x0f0f) (repW 16 nLanes 0x00ff)
  have hc0 : P pm = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ)) := by
    dsimp only [P]; rw [hpm_pack]; exact pop16Wide_bitCount hy
  have hb0 : P (pm &&& repW 16 nLanes 0xaaaa) = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xaaaa)) := by
    dsimp only [P]; rw [hw0]; exact pop16Wide_bitCount (hlt1 _ hma)
  have hb1 : P (pm &&& repW 16 nLanes 0xcccc) = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xcccc)) := by
    dsimp only [P]; rw [hw1]; exact pop16Wide_bitCount (hlt1 _ hmc)
  have hb2 : P (pm &&& repW 16 nLanes 0xf0f0) = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xf0f0)) := by
    dsimp only [P]; rw [hw2]; exact pop16Wide_bitCount (hlt1 _ hmf)
  have hb3 : P (pm &&& repW 16 nLanes 0xff00) = packLanes 16 nLanes (fun ℓ => bitCount 16 (y ℓ &&& 0xff00)) := by
    dsimp only [P]; rw [hw3]; exact pop16Wide_bitCount (hlt1 _ hmff)
  have hp01 : P ((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xcccc)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc))) := by
    dsimp only [P]; rw [hw01]; exact pop16Wide_bitCount (hlt2 _ _ hmc)
  have hp02 : P ((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xf0f0)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xf0f0))) := by
    dsimp only [P]; rw [hw02]; exact pop16Wide_bitCount (hlt2 _ _ hmf)
  have hp03 : P ((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw03]; exact pop16Wide_bitCount (hlt2 _ _ hmff)
  have hp12 : P ((pm &&& repW 16 nLanes 0xcccc) &&& (pm &&& repW 16 nLanes 0xf0f0)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xf0f0))) := by
    dsimp only [P]; rw [hw12]; exact pop16Wide_bitCount (hlt2 _ _ hmf)
  have hp13 : P ((pm &&& repW 16 nLanes 0xcccc) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw13]; exact pop16Wide_bitCount (hlt2 _ _ hmff)
  have hp23 : P ((pm &&& repW 16 nLanes 0xf0f0) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 ((y ℓ &&& 0xf0f0) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw23]; exact pop16Wide_bitCount (hlt2 _ _ hmff)
  have ht012 : P (((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xcccc)) &&& (pm &&& repW 16 nLanes 0xf0f0)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc)) &&& (y ℓ &&& 0xf0f0))) := by
    dsimp only [P]; rw [hw01, hw2, packLanes_land h16p (hlt2 _ _ hmc) (hlt1 _ hmf)]; exact pop16Wide_bitCount (hlt3 _ _ _ hmf)
  have ht013 : P (((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xcccc)) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xcccc)) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw01, hw3, packLanes_land h16p (hlt2 _ _ hmc) (hlt1 _ hmff)]; exact pop16Wide_bitCount (hlt3 _ _ _ hmff)
  have ht023 : P (((pm &&& repW 16 nLanes 0xaaaa) &&& (pm &&& repW 16 nLanes 0xf0f0)) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xaaaa) &&& (y ℓ &&& 0xf0f0)) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw02, hw3, packLanes_land h16p (hlt2 _ _ hmf) (hlt1 _ hmff)]; exact pop16Wide_bitCount (hlt3 _ _ _ hmff)
  have ht123 : P (((pm &&& repW 16 nLanes 0xcccc) &&& (pm &&& repW 16 nLanes 0xf0f0)) &&& (pm &&& repW 16 nLanes 0xff00)) =
      packLanes 16 nLanes (fun ℓ => bitCount 16 (((y ℓ &&& 0xcccc) &&& (y ℓ &&& 0xf0f0)) &&& (y ℓ &&& 0xff00))) := by
    dsimp only [P]; rw [hw12, hw3, packLanes_land h16p (hlt2 _ _ hmf) (hlt1 _ hmff)]; exact pop16Wide_bitCount (hlt3 _ _ _ hmff)
  have hcomb := wideMom16_combine hc0 hb0 hb1 hb2 hb3 hp01 hp02 hp03 hp12 hp13 hp23 ht012 ht013 ht023 ht123
  rw [hmom_y 0, hmom_y 1, hmom_y 2, hmom_y 3] at hcomb
  exact hcomb

lemma packLanes_pair_lo_hi {w nPairs : ℕ} {g : ℕ → ℕ} (hw : 0 < w)
    (hg : ∀ ℓ < 2 * nPairs, g ℓ < 2 ^ w) :
    let loMask := repW (2 * w) nPairs ((1 <<< w) - 1)
    (packLanes w (2 * nPairs) g &&& loMask = packLanes (2 * w) nPairs (fun c => g (2 * c))) ∧
    ((packLanes w (2 * nPairs) g >>> w) &&& loMask = packLanes (2 * w) nPairs (fun c => g (2 * c + 1))) := by
  set loMask := repW (2 * w) nPairs ((1 <<< w) - 1)
  have hmask_val : (1 <<< w) - 1 = 2 ^ w - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  have hloMask_pack : loMask = packLanes (2 * w) nPairs (fun _ => 2 ^ w - 1) := by
    dsimp [loMask]; rw [hmask_val, repW_eq_packLanes (by lia)]
  have hpair_all : ∀ m : ℕ, packLanes w (2 * m) g =
      packLanes (2 * w) m (fun c => g (2 * c) + g (2 * c + 1) * 2 ^ w) := by
    intro m; unfold packLanes
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have h1 : w * (2 * m) = 2 * w * m := by ring
      have h2 : w * (2 * m + 1) = w + 2 * w * m := by ring
      rw [h1, h2, pow_add, ← mul_assoc, add_assoc, ← Nat.add_mul]
  have hpair := hpair_all nPairs
  have h2w_id : (2 ^ w - 1) * 2 ^ w + 2 ^ w = 2 ^ (2 * w) := by
    calc (2 ^ w - 1) * 2 ^ w + 2 ^ w
        = (2 ^ w - 1 + 1) * 2 ^ w := by rw [Nat.add_mul, one_mul]
      _ = 2 ^ w * 2 ^ w := by rw [Nat.sub_add_cancel (Nat.two_pow_pos w)]
      _ = 2 ^ (2 * w) := by rw [← pow_add, two_mul]
  have hpair_lt : ∀ c < nPairs, g (2 * c) + g (2 * c + 1) * 2 ^ w < 2 ^ (2 * w) := by
    intro c hc
    have h1 := hg (2 * c) (by lia)
    have h2 : g (2 * c + 1) ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt (hg (2 * c + 1) (by lia))
    have h4 : g (2 * c + 1) * 2 ^ w ≤ (2 ^ w - 1) * 2 ^ w := Nat.mul_le_mul_right _ h2
    lia
  have hmask_lt : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by lia)
    have := Nat.two_pow_pos w; lia
  constructor
  · rw [hpair, hloMask_pack, packLanes_land (by lia) hpair_lt (fun _ _ => hmask_lt)]
    refine Finset.sum_congr rfl fun c hc => ?_
    dsimp only; congr 1
    rw [Nat.and_two_pow_sub_one_eq_mod, mul_comm (g (2 * c + 1)), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hg (2 * c) (by have := Finset.mem_range.mp hc; lia))]
  · rw [hpair, packLanes_shift_eq hw (by lia : w < 2 * w) hpair_lt, hloMask_pack]
    rw [packLanes_land (by lia) (fun c hc => by
      have hdiv : (g (2 * c) + g (2 * c + 1) * 2 ^ w) / 2 ^ w = g (2 * c + 1) := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
          Nat.div_eq_of_lt (hg (2 * c) (by lia)), zero_add]
      rw [hdiv, show 2 * w - w = w by lia]
      split_ifs with hlt
      · have h2 : (g (2 * (c + 1)) + g (2 * (c + 1) + 1) * 2 ^ w) % 2 ^ w ≤ 2 ^ w - 1 :=
          Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w))
        have h4 : _ * 2 ^ w ≤ (2 ^ w - 1) * 2 ^ w := Nat.mul_le_mul_right _ h2
        have h5 := hg (2 * c + 1) (by lia)
        lia
      · exact lt_of_lt_of_le (hg (2 * c + 1) (by lia)) (Nat.pow_le_pow_right (by decide) (by lia)))
      (fun _ _ => hmask_lt)]
    refine Finset.sum_congr rfl fun c hc => ?_
    dsimp only; congr 1
    have hcn : c < nPairs := Finset.mem_range.mp hc
    have hdiv : (g (2 * c) + g (2 * c + 1) * 2 ^ w) / 2 ^ w = g (2 * c + 1) := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt (hg (2 * c) (by lia)), zero_add]
    rw [hdiv, show 2 * w - w = w by lia, Nat.and_two_pow_sub_one_eq_mod]
    split_ifs
    · rw [mul_comm _ (2 ^ w), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg (2 * c + 1) (by lia))]
    · rw [Nat.add_zero, Nat.mod_eq_of_lt (hg (2 * c + 1) (by lia))]

lemma momBit_double (w pm c : ℕ) :
    momBit 0 (2 * w) pm c = momBit 0 w pm (2 * c) + momBit 0 w pm (2 * c + 1) ∧
    momBit 1 (2 * w) pm c = momBit 1 w pm (2 * c) + momBit 1 w pm (2 * c + 1) +
      w * momBit 0 w pm (2 * c + 1) ∧
    momBit 2 (2 * w) pm c = momBit 2 w pm (2 * c) + momBit 2 w pm (2 * c + 1) +
      (2 * w) * momBit 1 w pm (2 * c + 1) + (w * w) * momBit 0 w pm (2 * c + 1) ∧
    momBit 3 (2 * w) pm c = momBit 3 w pm (2 * c) + momBit 3 w pm (2 * c + 1) +
      (3 * w) * momBit 2 w pm (2 * c + 1) + (3 * w * w) * momBit 1 w pm (2 * c + 1) +
      (w * w * w) * momBit 0 w pm (2 * c + 1) := by
  have hsplit : ∀ r, momBit r (2 * w) pm c =
      momBit r w pm (2 * c) +
      ∑ i ∈ Finset.range w, (w + i) ^ r * (if pm.testBit (w * (2 * c + 1) + i) then 1 else 0) := by
    intro r
    unfold momBit
    rw [two_mul, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [show (w + w) * c + i = w * (2 * c) + i by ring]
    · refine Finset.sum_congr rfl fun i _ => by rw [show (w + w) * c + (w + i) = w * (2 * c + 1) + i by ring]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsplit 0]; unfold momBit; simp
  · rw [hsplit 1]; unfold momBit
    rw [add_assoc]; congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rw [hsplit 2]; unfold momBit
    rw [add_assoc, add_assoc]; congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rw [hsplit 3]; unfold momBit
    rw [add_assoc, add_assoc, add_assoc]; congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

lemma foldK_spec (pm : ℕ) :
    ∀ (k r nLanes : ℕ) (m : WideMom),
      2 ^ k ∣ nLanes →
      m.s0 = packLanes (16 * 2 ^ r) nLanes (momBit 0 (16 * 2 ^ r) pm) →
      m.s1 = packLanes (16 * 2 ^ r) nLanes (momBit 1 (16 * 2 ^ r) pm) →
      m.s2 = packLanes (16 * 2 ^ r) nLanes (momBit 2 (16 * 2 ^ r) pm) →
      m.s3 = packLanes (16 * 2 ^ r) nLanes (momBit 3 (16 * 2 ^ r) pm) →
      let mf := foldK k (16 * 2 ^ r) nLanes m
      let w' := 16 * 2 ^ (r + k)
      let n' := nLanes / 2 ^ k
      mf.s0 = packLanes w' n' (momBit 0 w' pm) ∧
      mf.s1 = packLanes w' n' (momBit 1 w' pm) ∧
      mf.s2 = packLanes w' n' (momBit 2 w' pm) ∧
      mf.s3 = packLanes w' n' (momBit 3 w' pm)
  | 0, r, nLanes, m, _, h0, h1, h2, h3 => by
    simp [foldK, h0, h1, h2, h3]
  | k + 1, r, nLanes, m, hdvd, h0, h1, h2, h3 => by
    set w := 16 * 2 ^ r
    have hw : 0 < w := by dsimp [w]; have := Nat.two_pow_pos r; lia
    have h2dvd : 2 ∣ nLanes := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hdvd
    set nPairs := nLanes / 2
    have hn_eq : nLanes = 2 * nPairs := (Nat.mul_div_cancel' h2dvd).symm
    have hdvd' : 2 ^ k ∣ nPairs := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      dsimp [nPairs]
      rw [hq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hn_eq] at h0 h1 h2 h3
    have hp0 := packLanes_pair_lo_hi hw (fun ℓ _ => momBit_lt_two_pow (r := 0) (k := r) (by decide)) (g := momBit 0 w pm) (nPairs := nPairs)
    have hp1 := packLanes_pair_lo_hi hw (fun ℓ _ => momBit_lt_two_pow (r := 1) (k := r) (by decide)) (g := momBit 1 w pm) (nPairs := nPairs)
    have hp2 := packLanes_pair_lo_hi hw (fun ℓ _ => momBit_lt_two_pow (r := 2) (k := r) (by decide)) (g := momBit 2 w pm) (nPairs := nPairs)
    have hp3 := packLanes_pair_lo_hi hw (fun ℓ _ => momBit_lt_two_pow (r := 3) (k := r) (by decide)) (g := momBit 3 w pm) (nPairs := nPairs)
    have hstep0 : (foldStep w nPairs m).s0 = packLanes (2 * w) nPairs (momBit 0 (2 * w) pm) := by
      unfold foldStep; dsimp only; rw [h0, hp0.1, hp0.2, packLanes_add]
      refine Finset.sum_congr rfl fun c _ => by rw [(momBit_double w pm c).1]
    have hstep1 : (foldStep w nPairs m).s1 = packLanes (2 * w) nPairs (momBit 1 (2 * w) pm) := by
      unfold foldStep; dsimp only; rw [h0, h1, hp0.2, hp1.1, hp1.2, packLanes_mul_const,
        packLanes_add, packLanes_add]
      refine Finset.sum_congr rfl fun c _ => by rw [(momBit_double w pm c).2.1]
    have hstep2 : (foldStep w nPairs m).s2 = packLanes (2 * w) nPairs (momBit 2 (2 * w) pm) := by
      unfold foldStep; dsimp only; rw [h0, h1, h2, hp0.2, hp1.2, hp2.1, hp2.2,
        packLanes_mul_const, packLanes_mul_const, packLanes_add, packLanes_add, packLanes_add]
      refine Finset.sum_congr rfl fun c _ => by rw [(momBit_double w pm c).2.2.1]
    have hstep3 : (foldStep w nPairs m).s3 = packLanes (2 * w) nPairs (momBit 3 (2 * w) pm) := by
      unfold foldStep; dsimp only; rw [h0, h1, h2, h3, hp0.2, hp1.2, hp2.2, hp3.1, hp3.2,
        packLanes_mul_const, packLanes_mul_const, packLanes_mul_const,
        packLanes_add, packLanes_add, packLanes_add, packLanes_add]
      refine Finset.sum_congr rfl fun c _ => by rw [(momBit_double w pm c).2.2.2]
    have hw2 : 2 * w = 16 * 2 ^ (r + 1) := by dsimp [w]; rw [pow_succ]; ring
    rw [hw2] at hstep0 hstep1 hstep2 hstep3
    have hih := foldK_spec pm k (r + 1) nPairs (foldStep w nPairs m) hdvd' hstep0 hstep1 hstep2 hstep3
    unfold foldK
    dsimp only
    rw [hw2]
    have hrk : r + 1 + k = r + (k + 1) := by lia
    have hdiv : nPairs / 2 ^ k = nLanes / 2 ^ (k + 1) := by
      dsimp [nPairs]; rw [Nat.div_div_eq_div_mul, pow_succ']
    rwa [hrk, hdiv] at hih

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
