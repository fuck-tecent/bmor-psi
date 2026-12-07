import Conjectures.Erdos.P776.UniformA

/-
Erdos Problem 776 (Threshold for r-fold antichains with n-3 distinct set sizes)
Adapted from lefttosolve2/open-math-agents (commit 7971efbe87a31156644158706d42d8b286ac02ff,
file proofs/erdos-776.lean), Copyright 2026 The Left to Solve Contributors,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Split into modular files and adapted for v4.36.0 and Conjectures.Erdos.P776.
-/

/-!
# Cascade states and ordinary in-phase transitions

The lists in this file are the active runs (6.0a)--(6.0b), not merely their
cardinalities.  The main transition lemma evaluates the actual canonical
Kruskal--Katona shadow through such a list and appends the new paying term.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

/-! ### Generic cascade transition lemmas -/

theorem length_diagonalDigits_of_le
    {a len : ℕ} (hlen : len ≤ a) :
    (diagonalDigits a len).length = len := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih =>
      cases a with
      | zero => omega
      | succ a =>
          simp only [diagonalDigits_succ, List.length_cons]
          rw [ih (by omega)]

/-- Appending one term that has value at least `r` gives a supersolution step. -/
theorem cascade_append_pays
    {r k a : ℕ} {digits : List ℕ}
    (hcanon : IsCanonical k digits)
    (hpay : r ≤ a.choose (k - 1 - digits.length)) :
    r + canonicalShadow k (cascadeValue k digits) ≤
      cascadeValue (k - 1) (digits ++ [a]) := by
  rw [canonicalShadow_eq_cascadeShadowValue hcanon rfl]
  unfold cascadeShadowValue
  rw [cascadeValue_append]
  simp only [cascadeValue_cons, cascadeValue_nil, Nat.add_zero]
  omega

/-- A descending incomplete run is dominated, after shadowing, by its completion. -/
theorem diagonalRun_shadow_le_completion
    {s p len : ℕ} (hp : 1 ≤ p) (hlen : len ≤ p) (hps : p < s) :
    cascadeShadowValue p (diagonalDigits (s - 1) len) ≤
      s.choose (p - 1) := by
  have hspos : 1 ≤ s := by omega
  have hcanonTop : IsCanonical (s - 1)
      (diagonalDigits (s - 1) len) :=
    isCanonical_diagonalDigits (by omega)
  have hcanon : IsCanonical p (diagonalDigits (s - 1) len) :=
    hcanonTop.lowerIndex (by omega) (by
      rw [length_diagonalDigits_of_le (by omega)]
      exact hlen)
  have hall : ∀ d ∈ diagonalDigits (s - 1) len, d < s := by
    intro d hd
    exact (mem_diagonalDigits_le hd).trans_lt (by omega)
  have hvalue : cascadeValue p (diagonalDigits (s - 1) len) <
      s.choose p :=
    cascadeValue_lt_choose_of_all_lt (by omega) hcanon hall
  have hmono := canonicalShadow_mono p hp hvalue.le
  rw [canonicalShadow_eq_cascadeShadowValue hcanon rfl,
    canonicalShadow_choose hp (by omega)] at hmono
  exact hmono

/--
Complete an old descending run to the digit `s`; a newborn term `a` then
pays the incoming load.  This is the abstract hockey-stick harvest argument.
-/
theorem cascade_harvest_pays
    {r k s a len : ℕ} {fixed : List ℕ}
    (hcanon : IsCanonical k (fixed ++ diagonalDigits (s - 1) len))
    (hfixed : fixed.length + 2 ≤ k)
    (hlen : len ≤ k - fixed.length)
    (hstone : k - fixed.length < s)
    (hpay : r ≤ a.choose (k - fixed.length - 2)) :
    r + canonicalShadow k
        (cascadeValue k (fixed ++ diagonalDigits (s - 1) len)) ≤
      cascadeValue (k - 1) (fixed ++ [s, a]) := by
  rw [canonicalShadow_eq_cascadeShadowValue hcanon rfl]
  unfold cascadeShadowValue
  rw [cascadeValue_append, cascadeValue_append]
  have hp : 1 ≤ k - fixed.length := by omega
  have hcomplete := diagonalRun_shadow_le_completion
    hp hlen hstone
  simp only [cascadeValue_cons, cascadeValue_nil, Nat.add_zero]
  have hidx1 : k - 1 - fixed.length = k - fixed.length - 1 := by omega
  have hidx2 : k - fixed.length - 1 - 1 =
      k - fixed.length - 2 := by omega
  rw [hidx1, hidx2]
  change cascadeValue (k - fixed.length - 1)
      (diagonalDigits (s - 1) len) ≤ s.choose (k - fixed.length - 1)
    at hcomplete
  omega

/-! ### The displayed phase states -/

/-- The already-completed tower stones `s₁,...,s_count`. -/
def towerDigits (r t : ℕ) : ℕ → List ℕ
  | 0 => []
  | count + 1 => towerDigits r t count ++ [towerStone r t (count + 1)]

@[simp] theorem length_towerDigits (r t count : ℕ) :
    (towerDigits r t count).length = count := by
  induction count with
  | zero => rfl
  | succ count ih => simp [towerDigits, ih]

theorem towerDigits_succ (r t count : ℕ) :
    towerDigits r t (count + 1) =
      towerDigits r t count ++ [towerStone r t (count + 1)] := rfl

/-- A useful list form of extending a descending digit run by one place. -/
theorem diagonalDigits_add_one (a len : ℕ) :
    diagonalDigits a (len + 1) =
      diagonalDigits a len ++ [a - len] := by
  induction len generalizing a with
  | zero => simp
  | succ len ih =>
      change a :: diagonalDigits (a - 1) (len + 1) =
        (a :: diagonalDigits (a - 1) len) ++ [a - (len + 1)]
      rw [List.cons_append, ih]
      congr 2
      simp [Nat.sub_sub, Nat.add_comm]

/-- Number of active terms after `L` extensions in phase `j`. -/
def phaseRunLength (j L : ℕ) : ℕ :=
  if j = 1 then L + 2 else L + 1

/-- The active run `R_{j,L}` from (6.0a)--(6.0b), represented by its digits. -/
def phaseRunDigits (r t j L : ℕ) : List ℕ :=
  diagonalDigits (towerStone r t j - 1) (phaseRunLength j L)

@[simp] theorem length_phaseRunDigits
    {r t j L : ℕ} (hlen : phaseRunLength j L ≤ towerStone r t j - 1) :
    (phaseRunDigits r t j L).length = phaseRunLength j L := by
  unfold phaseRunDigits
  exact length_diagonalDigits_of_le hlen

/-- The new digit appended by the next in-phase extension. -/
def phaseExtensionDigit (r t j L : ℕ) : ℕ :=
  if j = 1 then towerStone r t j - 3 - L
  else towerStone r t j - 2 - L

/-- Its lower binomial index, as displayed in (6.1) and (6.3). -/
def phaseExtensionIndex (r t j L : ℕ) : ℕ :=
  if j = 1 then phaseTop r t j - 3 - 2 * L
  else phaseTop r t j - 2 - 2 * L

theorem phaseRunDigits_succ (r t j L : ℕ) :
    phaseRunDigits r t j (L + 1) =
      phaseRunDigits r t j L ++ [phaseExtensionDigit r t j L] := by
  by_cases hj1 : j = 1
  · subst j
    simp only [phaseRunDigits, phaseRunLength, if_pos, phaseExtensionDigit]
    rw [show L + 1 + 2 = (L + 2) + 1 by omega,
      diagonalDigits_add_one]
    congr 2
    simp [Nat.sub_sub, Nat.add_comm, Nat.add_left_comm]
  · simp only [phaseRunDigits, phaseRunLength, if_neg hj1,
      phaseExtensionDigit]
    rw [show L + 1 + 1 = (L + 1) + 1 by omega,
      diagonalDigits_add_one]
    congr 2
    simp [Nat.sub_sub, Nat.add_comm, Nat.add_left_comm]

/-- Digits that remain fixed during phase `j`. -/
def phaseFixedDigits (r t j : ℕ) : List ℕ :=
  anchorHeadDigits r (t + 1) ++ towerDigits r t (j - 1)

@[simp] theorem length_phaseFixedDigits (r t j : ℕ) :
    (phaseFixedDigits r t j).length = t + 2 + (j - 1) := by
  simp [phaseFixedDigits]

/-- The complete digit list at level `b_j-L`. -/
def phaseDigits (r t j L : ℕ) : List ℕ :=
  phaseFixedDigits r t j ++ phaseRunDigits r t j L

/-- The numerical state represented by the displayed phase cascade. -/
def phaseState (r t j L : ℕ) : ℕ :=
  cascadeValue (phaseBirth r t j - L) (phaseDigits r t j L)

theorem phaseDigits_succ (r t j L : ℕ) :
    phaseDigits r t j (L + 1) =
      phaseDigits r t j L ++ [phaseExtensionDigit r t j L] := by
  unfold phaseDigits
  rw [phaseRunDigits_succ]
  simp [List.append_assoc]

theorem phaseExtensionIndex_four_le
    {r t j L : ℕ} (_ht : IsMaximalAnchorIndex r t)
    (_hj : 1 ≤ j) (_hjK : j ≤ phaseCount r t)
    (hL : L < phaseExtensionCount r t j) :
    4 ≤ phaseExtensionIndex r t j L := by
  unfold phaseExtensionIndex
  unfold phaseExtensionCount at hL
  by_cases hj1 : j = 1
  · simp only [hj1, if_pos] at hL ⊢
    omega
  · simp only [if_neg hj1] at hL ⊢
    omega

theorem phaseRunLength_le_stone
    {r t j L : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L ≤ phaseExtensionCount r t j) :
    phaseRunLength j L ≤ towerStone r t j - 1 := by
  have hu := (phaseTop_between_at_phase ht hj hjK).2
  have hs := towerStone_phase_lower ht hj hjK
  unfold phaseRunLength
  unfold phaseExtensionCount at hL
  by_cases hj1 : j = 1
  · subst j
    simp at hL
    simp only [if_pos]
    have hu1 := five_le_phaseTop_one ht
    have hstone : towerStone r t 1 = phaseTop r t 1 + 2 := by
      rw [first_towerStone_eq]
      simp only [phaseTop_one]
      rw [phaseTop_one] at hu1
      omega
    rw [hstone]
    rw [phaseTop_one]
    rw [phaseTop_one] at hu1
    omega
  · simp only [if_neg hj1] at hL ⊢
    have hj2 : 2 ≤ j := by omega
    have huHalf := phaseTop_le_half_add_one_of_two_le ht hj2
    have h64 := sixtyFour_mul_phaseWidth_le ht
    have hc : 3 ≤ phaseWidth t := by simp [phaseWidth]
    omega

theorem phaseExtension_actual_index
    {r t j L : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L < phaseExtensionCount r t j) :
    phaseBirth r t j - L - 1 - (phaseDigits r t j L).length =
      phaseExtensionIndex r t j L := by
  have hrun := phaseRunLength_le_stone ht hj hjK hL.le
  unfold phaseDigits
  rw [List.length_append, length_phaseFixedDigits,
    length_phaseRunDigits hrun]
  unfold phaseBirth phaseRunLength phaseExtensionIndex
  by_cases hj1 : j = 1
  · subst j
    simp only [if_pos]
    omega
  · simp only [if_neg hj1]
    omega

/-- One actual in-phase cascade transition from Section 6. -/
theorem phase_extension_pays
    {r t j L : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L < phaseExtensionCount r t j)
    (hcanon : IsCanonical (phaseBirth r t j - L) (phaseDigits r t j L))
    (hpay : r ≤ (phaseExtensionDigit r t j L).choose
      (phaseExtensionIndex r t j L)) :
    r + canonicalShadow (phaseBirth r t j - L) (phaseState r t j L) ≤
      phaseState r t j (L + 1) := by
  have hindex := phaseExtension_actual_index ht hj hjK hL
  have hidx4 := phaseExtensionIndex_four_le ht hj hjK hL
  have hlevel : phaseBirth r t j - (L + 1) =
      phaseBirth r t j - L - 1 := by
    have : L + 1 ≤ phaseBirth r t j := by
      have hnonneg : 4 ≤ phaseBirth r t j - L - 1 := by
        have hsub : phaseBirth r t j - L - 1 -
            (phaseDigits r t j L).length ≤ phaseBirth r t j - L - 1 :=
          Nat.sub_le _ _
        rw [hindex] at hsub
        exact hidx4.trans hsub
      omega
    omega
  unfold phaseState
  rw [phaseDigits_succ, hlevel]
  apply cascade_append_pays hcanon
  rw [hindex]
  exact hpay

end Erdos776.Uniform


/-!
# Quantitative bounds for ordinary phase terms

This file supplies the binomial estimates from Lemma 5.1 and Section 6.  The
proof is uniform in `r`; no finite numerical scan is imported.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

/-- Binomial coefficients increase in the lower index up to the midpoint. -/
theorem choose_mono_right_of_le_half
    {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
      exact (ih (by omega)).trans
        (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Away from both endpoints, `choose d k` is at least `choose d 2`. -/
theorem choose_two_le_choose_of_interior
    {d k : ℕ} (hk : 2 ≤ k) (hcomp : k + 2 ≤ d) :
    d.choose 2 ≤ d.choose k := by
  have hkd : k ≤ d := by omega
  by_cases hkhalf : k ≤ d / 2
  · exact choose_mono_right_of_le_half hk hkhalf
  · have hcompHalf : d - k ≤ d / 2 := by omega
    have hcompTwo : 2 ≤ d - k := by omega
    rw [← Nat.choose_symm hkd]
    exact choose_mono_right_of_le_half hcompTwo hcompHalf

/-- A convenient linear lower bound for triangular numbers. -/
theorem five_mul_le_choose_two :
    ∀ d : ℕ, 11 ≤ d → 5 * d ≤ d.choose 2 := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
      by_cases hd11 : 11 ≤ d
      · have hprev := ih hd11
        rw [show (d + 1).choose 2 = d.choose 1 + d.choose 2 by
          simpa using Nat.choose_succ_succ d 1]
        simp only [Nat.choose_one_right]
        omega
      · have hd10 : d = 10 := by omega
        subst d
        norm_num [Nat.choose_two_right]

/-- For `r ≥ 378`, even the quarter-scale endpoint binomial exceeds `r`. -/
theorem r_lt_choose_quarter_sub_one
    {r : ℕ} (hr : 378 ≤ r) :
    r < (r / 4 - 1).choose 2 := by
  let d := r / 4 - 1
  have hd : 11 ≤ d := by
    dsimp [d]
    omega
  have hfive := five_mul_le_choose_two d hd
  have hrfive : r < 5 * d := by
    dsimp [d]
    omega
  exact hrfive.trans_le hfive

/-- A term with both indices at least two and a quarter-scale digit pays `r`. -/
theorem binomial_pays_of_quarter_digit
    {r d k : ℕ} (hr : 378 ≤ r)
    (hd : r / 4 - 1 ≤ d) (hk : 2 ≤ k) (hcomp : k + 2 ≤ d) :
    r ≤ d.choose k := by
  have hquarter := r_lt_choose_quarter_sub_one hr
  have hfirst : (r / 4 - 1).choose 2 ≤ d.choose 2 :=
    Nat.choose_le_choose 2 hd
  have hsecond := choose_two_le_choose_of_interior hk hcomp
  exact hquarter.le.trans (hfirst.trans hsecond)

theorem phaseExtensionDigit_quarter_lower
    {r t j L : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L < phaseExtensionCount r t j) :
    r / 4 - 1 ≤ phaseExtensionDigit r t j L := by
  unfold phaseExtensionDigit
  unfold phaseExtensionCount at hL
  by_cases hj1 : j = 1
  · subst j
    simp only [if_pos] at hL ⊢
    have hu := five_le_phaseTop_one ht
    have hstone : towerStone r t 1 = phaseTop r t 1 + 2 := by
      rw [first_towerStone_eq]
      simp only [phaseTop_one]
      have hu := five_le_phaseTop_one ht
      rw [phaseTop_one] at hu
      omega
    rw [hstone]
    have hueq := phaseTop_one_eq_width ht
    have h64 := sixtyFour_mul_phaseWidth_le ht
    omega
  · simp only [if_neg hj1] at hL ⊢
    have hj2 : 2 ≤ j := by omega
    have hu := phaseTop_le_half_add_one_of_two_le ht hj2
    have hs := towerStone_phase_lower ht hj hjK
    omega

theorem phaseExtensionIndex_add_two_le_digit
    {r t j L : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L < phaseExtensionCount r t j) :
    phaseExtensionIndex r t j L + 2 ≤ phaseExtensionDigit r t j L := by
  unfold phaseExtensionDigit phaseExtensionIndex
  unfold phaseExtensionCount at hL
  by_cases hj1 : j = 1
  · subst j
    simp only [if_pos] at hL ⊢
    have hu := five_le_phaseTop_one ht
    have hstone : towerStone r t 1 = phaseTop r t 1 + 2 := by
      rw [first_towerStone_eq]
      simp only [phaseTop_one]
      rw [phaseTop_one] at hu
      omega
    rw [hstone]
    omega
  · simp only [if_neg hj1] at hL ⊢
    have hj2 : 2 ≤ j := by omega
    have hu := phaseTop_le_half_add_one_of_two_le ht hj2
    have hs := towerStone_phase_lower ht hj hjK
    omega

/-- Every displayed in-phase extension term pays the full incoming load. -/
theorem phaseExtension_binomial_pays
    {r t j L : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L < phaseExtensionCount r t j) :
    r ≤ (phaseExtensionDigit r t j L).choose
      (phaseExtensionIndex r t j L) := by
  apply binomial_pays_of_quarter_digit hr
  · exact phaseExtensionDigit_quarter_lower hr ht hj hjK hL
  · exact (phaseExtensionIndex_four_le ht hj hjK hL).trans' (by omega)
  · exact phaseExtensionIndex_add_two_le_digit hr ht hj hjK hL

/-- The in-phase transition with its quantitative payment discharged. -/
theorem phase_extension_valid
    {r t j L : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L < phaseExtensionCount r t j)
    (hcanon : IsCanonical (phaseBirth r t j - L) (phaseDigits r t j L)) :
    r + canonicalShadow (phaseBirth r t j - L) (phaseState r t j L) ≤
      phaseState r t j (L + 1) :=
  phase_extension_pays ht hj hjK hL hcanon
    (phaseExtension_binomial_pays hr ht hj hjK hL)

end Erdos776.Uniform


/-!
# Ordinary phase harvests

At a harvest the old diagonal run is completed to `s_j`, while the first
term of phase `j+1` pays the incoming load.  The theorem below identifies
both sides with the explicit phase cascades, including the exceptional
length of phase one.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

theorem phaseFixedDigits_succ
    {r t j : ℕ} (hj : 1 ≤ j) :
    phaseFixedDigits r t (j + 1) =
      phaseFixedDigits r t j ++ [towerStone r t j] := by
  unfold phaseFixedDigits
  rw [show j + 1 - 1 = (j - 1) + 1 by omega,
    towerDigits_succ, show j - 1 + 1 = j by omega]
  simp [List.append_assoc]

theorem phaseRunDigits_next_zero
    {r t j : ℕ} (hj : 1 ≤ j) :
    phaseRunDigits r t (j + 1) 0 = [towerStone r t (j + 1) - 1] := by
  unfold phaseRunDigits phaseRunLength
  simp only [if_neg (show j + 1 ≠ 1 by omega)]
  rfl

theorem phaseDigits_next_zero
    {r t j : ℕ} (hj : 1 ≤ j) :
    phaseDigits r t (j + 1) 0 =
      phaseFixedDigits r t j ++
        [towerStone r t j, towerStone r t (j + 1) - 1] := by
  unfold phaseDigits
  rw [phaseFixedDigits_succ hj, phaseRunDigits_next_zero hj]
  simp [List.append_assoc]

theorem phase_harvest_active_index
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    phaseBirth r t j - phaseExtensionCount r t j -
        (phaseFixedDigits r t j).length =
      phaseTop r t j - phaseExtensionCount r t j := by
  rw [length_phaseFixedDigits]
  unfold phaseBirth
  have hu := four_le_phaseTop_at_phase ht hj hjK
  omega

theorem phaseRunLength_le_active_at_harvest
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    phaseRunLength j (phaseExtensionCount r t j) ≤
      phaseTop r t j - phaseExtensionCount r t j := by
  have hu := four_le_phaseTop_at_phase ht hj hjK
  unfold phaseRunLength phaseExtensionCount
  by_cases hj1 : j = 1
  · simp only [hj1, if_pos]
    have hu5 := five_le_phaseTop_one ht
    simpa only [hj1] using (show
      (phaseTop r t 1 - 5) / 2 + 2 ≤
        phaseTop r t 1 - (phaseTop r t 1 - 5) / 2 by omega)
  · simp only [if_neg hj1]
    omega

theorem phase_harvest_active_lt_stone
    {r t j : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    phaseTop r t j - phaseExtensionCount r t j < towerStone r t j := by
  by_cases hj1 : j = 1
  · subst j
    have hu := five_le_phaseTop_one ht
    have hstone : towerStone r t 1 = phaseTop r t 1 + 2 := by
      rw [first_towerStone_eq]
      simp only [phaseTop_one]
      rw [phaseTop_one] at hu
      omega
    rw [hstone]
    omega
  · have hj2 : 2 ≤ j := by omega
    have hu := phaseTop_le_half_add_one_of_two_le ht hj2
    have hs := towerStone_phase_lower ht hj hjK
    omega

/-- The newborn active term at an ordinary harvest pays `r` by itself. -/
theorem newborn_binomial_pays
    {r t j : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 2 ≤ j) (hjK : j ≤ phaseCount r t) :
    r ≤ (towerStone r t j - 1).choose (phaseTop r t j) := by
  apply binomial_pays_of_quarter_digit hr
  · have hs := towerStone_phase_lower ht (by omega) hjK
    omega
  · have hu := four_le_phaseTop_at_phase ht (by omega) hjK
    omega
  · have hu := phaseTop_le_half_add_one_of_two_le ht hj
    have hs := towerStone_phase_lower ht (by omega) hjK
    omega

theorem phase_harvest_newborn_index
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    phaseBirth r t j - phaseExtensionCount r t j -
        (phaseFixedDigits r t j).length - 2 =
      phaseTop r t (j + 1) := by
  rw [phase_harvest_active_index ht hj hjK,
    phaseTop_succ_eq_sub hj (four_le_phaseTop_at_phase ht hj hjK)]

/--
The ordinary harvest transition, with both the hockey-stick completion and
the newborn payment discharged.  It is used for `j+1 ≤ K`; the manuscript
replaces the last such ordinary birth by the one-digit final zone.
-/
theorem phase_harvest_valid
    {r t j : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j + 1 ≤ phaseCount r t)
    (hcanon : IsCanonical
      (phaseBirth r t j - phaseExtensionCount r t j)
      (phaseDigits r t j (phaseExtensionCount r t j))) :
    r + canonicalShadow
        (phaseBirth r t j - phaseExtensionCount r t j)
        (phaseState r t j (phaseExtensionCount r t j)) ≤
      phaseState r t (j + 1) 0 := by
  let ell := phaseExtensionCount r t j
  let k := phaseBirth r t j - ell
  let fixed := phaseFixedDigits r t j
  let s := towerStone r t j
  let a := towerStone r t (j + 1) - 1
  have hjK' : j ≤ phaseCount r t := by omega
  have hactive := phase_harvest_active_index ht hj hjK'
  have hrun := phaseRunLength_le_active_at_harvest ht hj hjK'
  have hactiveLt := phase_harvest_active_lt_stone hr ht hj hjK'
  have hindex := phase_harvest_newborn_index ht hj hjK'
  have hpay := newborn_binomial_pays hr ht (show 2 ≤ j + 1 by omega) hjK
  have hfixed : fixed.length + 2 ≤ k := by
    dsimp [fixed, k, ell]
    have hu := four_le_phaseTop_at_phase ht hj hjK'
    rw [length_phaseFixedDigits]
    unfold phaseBirth phaseExtensionCount
    by_cases hj1 : j = 1
    · simp only [hj1, if_pos]
      have hu5 := five_le_phaseTop_one ht
      omega
    · simp only [if_neg hj1]
      omega
  have hgeneric : r + canonicalShadow k
      (cascadeValue k (fixed ++ diagonalDigits (s - 1)
        (phaseRunLength j ell))) ≤
      cascadeValue (k - 1) (fixed ++ [s, a]) := by
    apply cascade_harvest_pays hcanon hfixed
    · rw [hactive]
      exact hrun
    · rw [hactive]
      exact hactiveLt
    · change r ≤ (towerStone r t (j + 1) - 1).choose
        (phaseBirth r t j - phaseExtensionCount r t j -
          (phaseFixedDigits r t j).length - 2)
      rw [hindex]
      exact hpay
  have hbirth : phaseBirth r t (j + 1) = k - 1 := by
    dsimp [k, ell]
    exact phaseBirth_succ ht hj hjK'
  unfold phaseState
  rw [phaseDigits_next_zero hj]
  unfold phaseDigits phaseRunDigits
  change r + canonicalShadow k
      (cascadeValue k (fixed ++ diagonalDigits (s - 1)
        (phaseRunLength j ell))) ≤
    cascadeValue (phaseBirth r t (j + 1)) (fixed ++ [s, a])
  rw [hbirth]
  exact hgeneric

end Erdos776.Uniform


/-!
# Canonicity of the displayed phase cascades

The transition lemmas evaluate `canonicalShadow` through the displayed digit
lists.  This file proves that the first phase is canonical and that every
in-phase extension preserves canonicity.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

theorem isCanonical_pairwise_gt
    {k : ℕ} {digits : List ℕ} (h : IsCanonical k digits) :
    digits.Pairwise (· > ·) := by
  induction digits generalizing k with
  | nil => simp
  | cons a digits ih =>
      cases k with
      | zero => simp at h
      | succ k =>
          simp only [isCanonical_succ_cons] at h
          simp only [List.pairwise_cons]
          exact ⟨h.2.1, ih h.2.2⟩

/-- Lower a canonical list one level and append a digit below its old last digit. -/
theorem isCanonical_lower_append_after_last
    {k last a : ℕ} {init : List ℕ}
    (hcanon : IsCanonical k (init ++ [last]))
    (hlen : (init ++ [last]).length ≤ k - 1)
    (hindex : 1 ≤ k - 1 - (init ++ [last]).length)
    (hvalid : k - 1 - (init ++ [last]).length ≤ a)
    (ha : a < last) :
    IsCanonical (k - 1) ((init ++ [last]) ++ [a]) := by
  have hlower : IsCanonical (k - 1) (init ++ [last]) :=
    hcanon.lowerIndex (by omega) hlen
  have hsingle : IsCanonical (k - 1 - (init ++ [last]).length) [a] :=
    isCanonical_singleton hindex hvalid
  apply isCanonical_append hlower hsingle
  intro d hd b hb
  simp only [List.mem_singleton] at hb
  subst b
  rcases List.mem_append.mp hd with hd | hd
  · have hp := isCanonical_pairwise_gt hcanon
    simp only [List.pairwise_append, List.pairwise_singleton,
      List.mem_singleton, forall_eq] at hp
    exact ha.trans (hp.2.2 d hd)
  · simp only [List.mem_singleton] at hd
    subst d
    exact ha

/-- The part of the current run before its last digit. -/
def phaseRunInitLength (j L : ℕ) : ℕ :=
  if j = 1 then L + 1 else L

def phasePreviousDigit (r t j L : ℕ) : ℕ :=
  towerStone r t j - 1 - phaseRunInitLength j L

theorem phaseRunLength_eq_init_add_one (j L : ℕ) :
    phaseRunLength j L = phaseRunInitLength j L + 1 := by
  unfold phaseRunLength phaseRunInitLength
  split <;> omega

theorem phaseDigits_eq_append_previous (r t j L : ℕ) :
    phaseDigits r t j L =
      (phaseFixedDigits r t j ++
        diagonalDigits (towerStone r t j - 1)
          (phaseRunInitLength j L)) ++
        [phasePreviousDigit r t j L] := by
  unfold phaseDigits phaseRunDigits phasePreviousDigit
  rw [phaseRunLength_eq_init_add_one, diagonalDigits_add_one]
  simp [List.append_assoc]

theorem phaseExtensionDigit_lt_previous
    {r t j L : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L < phaseExtensionCount r t j) :
    phaseExtensionDigit r t j L < phasePreviousDigit r t j L := by
  have hpos := phaseExtensionDigit_quarter_lower hr ht hj hjK hL
  unfold phaseExtensionDigit at hpos
  unfold phaseExtensionDigit phasePreviousDigit phaseRunInitLength
  by_cases hj1 : j = 1
  · simp only [hj1, if_pos] at hpos ⊢
    omega
  · simp only [if_neg hj1] at hpos ⊢
    omega

theorem phase_one_birth_index_after_anchors
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    phaseBirth r t 1 - (anchorHeadDigits r (t + 1)).length =
      phaseTop r t 1 := by
  rw [length_anchorHeadDigits, phaseBirth_one ht]
  have h64 := sixtyFour_mul_phaseWidth_le ht
  simp only [phaseWidth] at h64
  simp only [phaseTop_one, anchorN]
  omega

/-- The two-term state (4.2), i.e. phase one at birth, is canonical. -/
theorem isCanonical_phase_one_birth
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    IsCanonical (phaseBirth r t 1) (phaseDigits r t 1 0) := by
  have h64 := sixtyFour_mul_phaseWidth_le ht
  simp only [phaseWidth] at h64
  have hanchorTop := isCanonical_anchorHeadDigits
    (r := r) (q := t + 1) (show 2 * (t + 1) + 2 ≤ r by
      have hc : 3 ≤ phaseWidth t := by simp [phaseWidth]
      omega)
  have hbirth : phaseBirth r t 1 = r - t - 2 := phaseBirth_one ht
  have hanchorLen : (anchorHeadDigits r (t + 1)).length ≤
      phaseBirth r t 1 := by
    rw [length_anchorHeadDigits, hbirth]
    omega
  have hanchor : IsCanonical (phaseBirth r t 1)
      (anchorHeadDigits r (t + 1)) := by
    apply hanchorTop.lowerIndex
    · rw [hbirth]
      omega
    · exact hanchorLen
  have hu := five_le_phaseTop_one ht
  have hstone : towerStone r t 1 = phaseTop r t 1 + 2 := by
    rw [first_towerStone_eq]
    simp only [phaseTop_one]
    rw [phaseTop_one] at hu
    omega
  have hrunTop : IsCanonical (towerStone r t 1 - 1)
      (diagonalDigits (towerStone r t 1 - 1) 2) :=
    isCanonical_diagonalDigits (by omega)
  have hrun : IsCanonical (phaseBirth r t 1 -
      (anchorHeadDigits r (t + 1)).length)
      (diagonalDigits (towerStone r t 1 - 1) 2) := by
    rw [phase_one_birth_index_after_anchors ht]
    apply hrunTop.lowerIndex
    · rw [hstone]
      omega
    · rw [length_diagonalDigits_of_le (by omega)]
      omega
  have hcross : ∀ a ∈ anchorHeadDigits r (t + 1),
      ∀ b ∈ diagonalDigits (towerStone r t 1 - 1) 2, b < a := by
    intro a ha b hb
    obtain ⟨q, hq, rfl⟩ := mem_anchorHeadDigits
      (q := t + 1) (by omega) ha
    have hbLe := mem_diagonalDigits_le hb
    have hbN : b < anchorN r t := by
      rw [first_towerStone_eq] at hbLe
      have hN : 5 ≤ anchorN r t := by
        have hu' := five_le_phaseTop_one ht
        rw [phaseTop_one] at hu'
        omega
      omega
    have hNa : anchorN r t ≤ r + 2 - 2 * q := by
      unfold anchorN
      omega
    exact hbN.trans_le hNa
  have hfull := isCanonical_append hanchor hrun hcross
  unfold phaseDigits phaseFixedDigits phaseRunDigits phaseRunLength
  simp [towerDigits]
  exact hfull

/-- Every legal in-phase extension preserves canonicity. -/
theorem isCanonical_phase_extension
    {r t j L : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L < phaseExtensionCount r t j)
    (hcanon : IsCanonical (phaseBirth r t j - L) (phaseDigits r t j L)) :
    IsCanonical (phaseBirth r t j - (L + 1))
      (phaseDigits r t j (L + 1)) := by
  let k := phaseBirth r t j - L
  let init := phaseFixedDigits r t j ++
    diagonalDigits (towerStone r t j - 1) (phaseRunInitLength j L)
  let last := phasePreviousDigit r t j L
  let a := phaseExtensionDigit r t j L
  have hdecomp := phaseDigits_eq_append_previous r t j L
  have hcanon' : IsCanonical k (init ++ [last]) := by
    dsimp [k, init, last]
    rw [← hdecomp]
    exact hcanon
  have hindexEq := phaseExtension_actual_index ht hj hjK hL
  have hindex4 := phaseExtensionIndex_four_le ht hj hjK hL
  have hlen : (init ++ [last]).length ≤ k - 1 := by
    have hpos : 0 < k - 1 - (phaseDigits r t j L).length := by
      rw [hindexEq]
      omega
    have hlenPhase : (phaseDigits r t j L).length ≤ k - 1 :=
      (Nat.sub_pos_iff_lt.mp hpos).le
    dsimp [init, last, k]
    rw [← hdecomp]
    exact hlenPhase
  have hactual : k - 1 - (init ++ [last]).length =
      phaseExtensionIndex r t j L := by
    dsimp [k, init, last]
    rw [← hdecomp]
    exact hindexEq
  have hvalid := phaseExtensionIndex_add_two_le_digit hr ht hj hjK hL
  have ha := phaseExtensionDigit_lt_previous hr ht hj hjK hL
  have hnext := isCanonical_lower_append_after_last hcanon' hlen
    (by rw [hactual]; omega) (by rw [hactual]; omega) ha
  have hlevel : phaseBirth r t j - (L + 1) = k - 1 := by
    have : L + 1 ≤ phaseBirth r t j := by
      have hnonneg : 4 ≤ k - 1 := by
        exact hindex4.trans (by
          rw [← hindexEq]
          exact Nat.sub_le _ _)
      dsimp [k] at hnonneg
      omega
    dsimp [k]
    omega
  rw [phaseDigits_succ, hlevel]
  dsimp [init, last, a] at hnext
  rw [← hdecomp] at hnext
  exact hnext

/-! ### Canonicity across a harvest -/

theorem isCanonical_append_left
    {k : ℕ} {xs ys : List ℕ} (h : IsCanonical k (xs ++ ys)) :
    IsCanonical k xs := by
  induction xs generalizing k with
  | nil => simp
  | cons a xs ih =>
      cases k with
      | zero => simp at h
      | succ k =>
          simp only [List.cons_append, isCanonical_succ_cons] at h ⊢
          refine ⟨h.1, ?_, ih h.2.2⟩
          intro b hb
          exact h.2.1 b (List.mem_append_left ys hb)

theorem mem_towerDigits
    {r t count d : ℕ} (hd : d ∈ towerDigits r t count) :
    ∃ q, 1 ≤ q ∧ q ≤ count ∧ d = towerStone r t q := by
  induction count with
  | zero => simp [towerDigits] at hd
  | succ count ih =>
      rw [towerDigits_succ] at hd
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨q, hq1, hqCount, rfl⟩ := ih hd
        exact ⟨q, hq1, by omega, rfl⟩
      · simp only [List.mem_singleton] at hd
        exact ⟨count + 1, by omega, le_rfl, hd⟩

theorem towerStone_anti_of_le
    {r t q j : ℕ} (hq : 1 ≤ q) (hqj : q ≤ j) :
    towerStone r t j ≤ towerStone r t q := by
  have hexp : q - 1 ≤ j - 1 := by omega
  have hpow : 2 ^ (q - 1) ≤ 2 ^ (j - 1) :=
    pow_le_pow_right' (by omega) hexp
  have hmul : phaseWidth t * 2 ^ (q - 1) ≤
      phaseWidth t * 2 ^ (j - 1) := Nat.mul_le_mul_left _ hpow
  unfold towerStone
  omega

theorem towerStone_strict_of_lt
    {r t q j : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hq : 1 ≤ q) (hqj : q < j) (hjK : j ≤ phaseCount r t) :
    towerStone r t j < towerStone r t q := by
  have hexp : q - 1 < j - 1 := by omega
  have hpow : 2 ^ (q - 1) < 2 ^ (j - 1) :=
    Nat.pow_lt_pow_right (by omega) hexp
  have hc : 0 < phaseWidth t := by simp [phaseWidth]
  have hmul : phaseWidth t * 2 ^ (q - 1) <
      phaseWidth t * 2 ^ (j - 1) :=
    (Nat.mul_lt_mul_left hc).2 hpow
  have hjpos : 1 ≤ j := by omega
  have hexpK : j - 1 ≤ phaseCount r t - 1 := by omega
  have hpowK : 2 ^ (j - 1) ≤ 2 ^ (phaseCount r t - 1) :=
    pow_le_pow_right' (by omega) hexpK
  have hdist : phaseWidth t * 2 ^ (j - 1) ≤ r / 4 :=
    (Nat.mul_le_mul_left _ hpowK).trans (phaseCount_spec ht).2.1
  unfold towerStone
  omega

theorem phaseFixed_digit_gt_stone
    {r t j d : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hd : d ∈ phaseFixedDigits r t j) :
    towerStone r t j < d := by
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨q, hq, rfl⟩ := mem_anchorHeadDigits
      (q := t + 1) (by
        have h64 := sixtyFour_mul_phaseWidth_le ht
        simp [phaseWidth] at h64
        omega) hd
    have hstoneFirst : towerStone r t j ≤ towerStone r t 1 :=
      towerStone_anti_of_le (by omega) hj
    rw [first_towerStone_eq] at hstoneFirst
    unfold anchorN at hstoneFirst
    have h64 := sixtyFour_mul_phaseWidth_le ht
    simp only [phaseWidth] at h64
    omega
  · obtain ⟨q, hq1, hqCount, rfl⟩ := mem_towerDigits hd
    exact towerStone_strict_of_lt ht hq1 (by omega) hjK

/-- An ordinary harvest produces a canonical birth state for the next phase. -/
theorem isCanonical_phase_harvest
    {r t j : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j + 1 ≤ phaseCount r t)
    (hcanon : IsCanonical
      (phaseBirth r t j - phaseExtensionCount r t j)
      (phaseDigits r t j (phaseExtensionCount r t j))) :
    IsCanonical (phaseBirth r t (j + 1)) (phaseDigits r t (j + 1) 0) := by
  let ell := phaseExtensionCount r t j
  let k := phaseBirth r t j - ell
  let fixed := phaseFixedDigits r t j
  let s := towerStone r t j
  let a := towerStone r t (j + 1) - 1
  have hjK' : j ≤ phaseCount r t := by omega
  have hfixedSize : fixed.length + 2 ≤ k := by
    dsimp [fixed, k, ell]
    rw [length_phaseFixedDigits]
    unfold phaseBirth phaseExtensionCount
    by_cases hj1 : j = 1
    · simp only [hj1, if_pos]
      have hu := five_le_phaseTop_one ht
      omega
    · simp only [if_neg hj1]
      have hu := four_le_phaseTop_at_phase ht hj hjK'
      omega
  have hfixedCanonK : IsCanonical k fixed := by
    apply isCanonical_append_left
    simpa [k, fixed, ell, phaseDigits] using hcanon
  have hfixedCanon : IsCanonical (k - 1) fixed :=
    hfixedCanonK.lowerIndex (by omega) (by omega)
  have hactive := phase_harvest_active_index ht hj hjK'
  have hnewIndex := phase_harvest_newborn_index ht hj hjK'
  have hnewIndex' : k - fixed.length - 2 = phaseTop r t (j + 1) := by
    simpa [k, fixed, ell] using hnewIndex
  have hp : k - 1 - fixed.length =
      phaseTop r t (j + 1) + 1 := by
    omega
  have hnewInterior : phaseTop r t (j + 1) + 2 ≤ a := by
    dsimp [a]
    have hu := phaseTop_le_half_add_one_of_two_le ht (show 2 ≤ j + 1 by omega)
    have hs := towerStone_phase_lower ht (show 1 ≤ j + 1 by omega) hjK
    omega
  have hstoneStep : towerStone r t (j + 1) < s := by
    dsimp [s]
    exact towerStone_strict_of_lt ht hj (by omega) hjK
  have htail : IsCanonical (k - 1 - fixed.length) [s, a] := by
    rw [hp]
    simp only [isCanonical_succ_cons]
    refine ⟨?_, ?_, ?_⟩
    · have huNext := four_le_phaseTop_at_phase ht (by omega) hjK
      have hsNext := towerStone_phase_lower ht (by omega) hjK
      dsimp [s]
      omega
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst b
      have hstep := hstoneStep
      dsimp [a, s]
      dsimp [s] at hstep
      omega
    · have huNext := four_le_phaseTop_at_phase ht (by omega) hjK
      exact isCanonical_singleton (by omega) (by omega)
  have hcross : ∀ d ∈ fixed, ∀ b ∈ [s, a], b < d := by
    intro d hd b hb
    have hsd := phaseFixed_digit_gt_stone ht hj hjK' hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hsd
    · have has : a < s := by
        have hstep := hstoneStep
        dsimp [a, s]
        dsimp [s] at hstep
        omega
      exact has.trans hsd
  have hfull := isCanonical_append hfixedCanon htail hcross
  have hbirth : phaseBirth r t (j + 1) = k - 1 := by
    dsimp [k, ell]
    exact phaseBirth_succ ht hj hjK'
  rw [phaseDigits_next_zero hj, hbirth]
  exact hfull

/-! ### Chainable ordinary phases -/

theorem isCanonical_phase_within
    {r t j : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hbirth : IsCanonical (phaseBirth r t j) (phaseDigits r t j 0)) :
    ∀ L, L ≤ phaseExtensionCount r t j →
      IsCanonical (phaseBirth r t j - L) (phaseDigits r t j L) := by
  intro L hL
  induction L, Nat.zero_le L using Nat.le_induction with
  | base => simpa using hbirth
  | succ L _ ih =>
      exact isCanonical_phase_extension hr ht hj hjK (by omega) (ih (by omega))

/-- Every ordinary phase birth through `K` has the displayed canonical cascade. -/
theorem isCanonical_phase_birth
    {r t j : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    IsCanonical (phaseBirth r t j) (phaseDigits r t j 0) := by
  induction j, hj using Nat.le_induction with
  | base => exact isCanonical_phase_one_birth ht
  | succ j hj ih =>
      have hjK' : j ≤ phaseCount r t := by omega
      have hend := isCanonical_phase_within hr ht hj hjK' (ih hjK')
        (phaseExtensionCount r t j) le_rfl
      exact isCanonical_phase_harvest hr ht hj (by omega) hend

theorem isCanonical_phase_state
    {r t j L : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L ≤ phaseExtensionCount r t j) :
    IsCanonical (phaseBirth r t j - L) (phaseDigits r t j L) :=
  isCanonical_phase_within hr ht hj hjK
    (isCanonical_phase_birth hr ht hj hjK) L hL

/-- Every in-phase transition in phases `1,...,K` is a valid supersolution step. -/
theorem phase_extension_valid_auto
    {r t j L : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L < phaseExtensionCount r t j) :
    r + canonicalShadow (phaseBirth r t j - L) (phaseState r t j L) ≤
      phaseState r t j (L + 1) :=
  phase_extension_valid hr ht hj hjK hL
    (isCanonical_phase_state hr ht hj hjK hL.le)

/-- Every ordinary harvest before the final phase is a valid supersolution step. -/
theorem phase_harvest_valid_auto
    {r t j : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j + 1 ≤ phaseCount r t) :
    r + canonicalShadow
        (phaseBirth r t j - phaseExtensionCount r t j)
        (phaseState r t j (phaseExtensionCount r t j)) ≤
      phaseState r t (j + 1) 0 :=
  phase_harvest_valid hr ht hj hjK
    (isCanonical_phase_state hr ht hj (by omega) le_rfl)

end Erdos776.Uniform


/-!
# Entry into the ordinary phase block

This is the transition (4.1)--(4.3): after shadowing the completed anchor,
the two-term run `(N-3,N-4)` pays the incoming load and becomes phase one.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

theorem phase_one_digits_at_birth (r t : ℕ) :
    phaseDigits r t 1 0 =
      anchorHeadDigits r (t + 1) ++
        diagonalDigits (towerStone r t 1 - 1) 2 := by
  unfold phaseDigits phaseFixedDigits phaseRunDigits phaseRunLength
  simp [towerDigits]

/-- The two newborn phase-one terms have total value `2N-7 ≥ r`. -/
theorem phase_one_run_pays
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    r ≤ cascadeValue (phaseTop r t 1)
      (diagonalDigits (towerStone r t 1 - 1) 2) := by
  have hu := five_le_phaseTop_one ht
  have hstone : towerStone r t 1 = phaseTop r t 1 + 2 := by
    rw [first_towerStone_eq]
    simp only [phaseTop_one]
    rw [phaseTop_one] at hu
    omega
  rw [hstone]
  simp only [diagonalDigits_succ, cascadeValue_cons]
  have hchoose1 : (phaseTop r t 1 + 2 - 1).choose (phaseTop r t 1) =
      phaseTop r t 1 + 1 := by
    rw [show phaseTop r t 1 + 2 - 1 = phaseTop r t 1 + 1 by omega]
    exact Nat.choose_succ_self_right _
  have hchoose2 : (phaseTop r t 1 + 2 - 1 - 1).choose
      (phaseTop r t 1 - 1) = phaseTop r t 1 := by
    rw [show phaseTop r t 1 + 2 - 1 - 1 = phaseTop r t 1 by omega]
    rw [Nat.choose_symm (n := phaseTop r t 1) (k := 1) (by omega),
      Nat.choose_one_right]
  rw [hchoose1, hchoose2]
  simp only [diagonalDigits_zero, cascadeValue_nil, Nat.add_zero]
  rw [phaseTop_one_eq_width ht]
  have h64 := sixtyFour_mul_phaseWidth_le ht
  omega

/-- The completed anchor feeds the first phase birth. -/
theorem completedAnchor_to_phase_one
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    r + canonicalShadow (r - t - 1) (completedAnchorValue r t) ≤
      phaseState r t 1 0 := by
  have hcanon0 := isCanonical_anchorHeadDigits
    (r := r) (q := t + 1) (show 2 * (t + 1) + 2 ≤ r by
      have h64 := sixtyFour_mul_phaseWidth_le ht
      simp [phaseWidth] at h64
      omega)
  have hcanon : IsCanonical (r - t - 1) (anchorHeadDigits r (t + 1)) := by
    simpa only [show r - (t + 1) = r - t - 1 by omega] using hcanon0
  rw [canonicalShadow_eq_cascadeShadowValue hcanon]
  · unfold phaseState
    rw [phase_one_digits_at_birth, phaseBirth_one ht, cascadeValue_append]
    unfold cascadeShadowValue
    have hindex : r - t - 2 - (anchorHeadDigits r (t + 1)).length =
        phaseTop r t 1 := by
      rw [length_anchorHeadDigits]
      have h64 := sixtyFour_mul_phaseWidth_le ht
      simp only [phaseTop_one, anchorN, phaseWidth] at h64 ⊢
      omega
    simp only [Nat.sub_zero,
      show r - t - 1 - 1 = r - t - 2 by omega]
    rw [hindex]
    simpa [Nat.add_comm] using Nat.add_le_add_left (phase_one_run_pays ht)
      (cascadeValue (r - t - 2) (anchorHeadDigits r (t + 1)))
  · rfl

end Erdos776.Uniform


/-!
# Capacity of the ordinary phase states

Every displayed phase cascade has all digits below `r+3`.  Together with
canonicity, this puts its value below the `(r+3)`-ground-set level and hence
below the required `(r+4)` capacity.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

theorem towerStone_le_r (r t j : ℕ) : towerStone r t j ≤ r := by
  have hc : 0 < phaseWidth t := by simp [phaseWidth]
  have hp : 0 < 2 ^ (j - 1) := pow_pos (by omega) _
  have hprod : 0 < phaseWidth t * 2 ^ (j - 1) := Nat.mul_pos hc hp
  unfold towerStone
  omega

theorem phaseDigits_all_lt_r3
    {r t j L d : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hd : d ∈ phaseDigits r t j L) :
    d < r + 3 := by
  rcases List.mem_append.mp hd with hd | hd
  · rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨q, hq, rfl⟩ := mem_anchorHeadDigits
        (q := t + 1) (by
          have h64 := sixtyFour_mul_phaseWidth_le ht
          simp [phaseWidth] at h64
          omega) hd
      omega
    · obtain ⟨q, hq1, hqCount, rfl⟩ := mem_towerDigits hd
      exact (towerStone_le_r r t q).trans_lt (by omega)
  · have hdLe := mem_diagonalDigits_le hd
    exact hdLe.trans_lt (by
      have hs := towerStone_le_r r t j
      omega)

theorem phaseBirth_le_phaseBirth_one
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    phaseBirth r t j ≤ phaseBirth r t 1 := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
      have hjK' : j ≤ phaseCount r t := by omega
      rw [phaseBirth_succ ht hj hjK']
      exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (ih hjK'))

theorem phaseLevel_le_r
    {r t j L : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    phaseBirth r t j - L ≤ r := by
  exact (Nat.sub_le _ _).trans
    ((phaseBirth_le_phaseBirth_one ht hj hjK).trans (by
      rw [phaseBirth_one ht]
      omega))

/-- Every state in every ordinary phase fits the required level capacity. -/
theorem phaseState_lt_capacity
    {r t j L : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t)
    (hL : L ≤ phaseExtensionCount r t j) :
    phaseState r t j L < (r + 4).choose (phaseBirth r t j - L) := by
  have hcanon := isCanonical_phase_state hr ht hj hjK hL
  have hlevel := phaseLevel_le_r (L := L) ht hj hjK
  have hsmall : phaseState r t j L <
      (r + 3).choose (phaseBirth r t j - L) := by
    unfold phaseState
    exact cascadeValue_lt_choose_of_all_lt (by omega) hcanon
      (fun d hd => phaseDigits_all_lt_r3 ht hd)
  exact hsmall.trans_le (Nat.choose_le_choose _ (by omega))

end Erdos776.Uniform


/-!
# The one-digit final zone

This file formalizes Section 7.  The completed stones remain fixed while one
tail digit rises as its lower index descends from `u_K-1` to `2`.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

/-- `D=s_{K+1}+2` from (7.1). -/
noncomputable def finalTailCeiling (r t : ℕ) : ℕ :=
  towerStone r t (phaseCount r t + 1) + 2

/-- The digit `d_p` from (7.3). -/
noncomputable def risingTailDigit (r t p : ℕ) : ℕ :=
  if p = 2 then finalTailCeiling r t
  else finalTailCeiling r t - p + 1

/-- The anchors and all completed stones `s₁,...,s_K`. -/
noncomputable def risingFixedDigits (r t : ℕ) : List ℕ :=
  phaseFixedDigits r t (phaseCount r t) ++ [towerStone r t (phaseCount r t)]

theorem length_risingFixedDigits (r t : ℕ) (hK : 1 ≤ phaseCount r t) :
    (risingFixedDigits r t).length = t + 2 + phaseCount r t := by
  simp [risingFixedDigits]
  omega

/-- At tail position `p`, the common level is `t+K+p+2`. -/
noncomputable def risingLevel (r t p : ℕ) : ℕ := t + phaseCount r t + p + 2

noncomputable def risingDigits (r t p : ℕ) : List ℕ :=
  risingFixedDigits r t ++ [risingTailDigit r t p]

noncomputable def risingState (r t p : ℕ) : ℕ :=
  cascadeValue (risingLevel r t p) (risingDigits r t p)

theorem finalTop_le_eighth_add_two
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    phaseTop r t (phaseCount r t) ≤ r / 8 + 2 := by
  have hu := finalTop_le_eight_mul_phaseWidth_add_two ht
  have h64 := sixtyFour_mul_phaseWidth_le ht
  have hwidth : 8 * phaseWidth t ≤ r / 8 := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 8)).2
    omega
  omega

theorem finalTailCeiling_lower
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    r / 2 + 3 ≤ finalTailCeiling r t := by
  unfold finalTailCeiling
  have hs := towerStone_after_phases_lower ht
  omega

theorem finalTailCeiling_lt_finalStone
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    finalTailCeiling r t < towerStone r t (phaseCount r t) := by
  let K := phaseCount r t
  let c := phaseWidth t
  let p := 2 ^ (K - 1)
  have hK : 5 ≤ K := five_le_phaseCount ht
  have hpow : 2 ^ K = 2 * p := by
    dsimp [p]
    conv_lhs => rw [show K = K - 1 + 1 by omega, pow_succ]
    omega
  have hdist : c * 2 ^ K ≤ r / 2 := by
    have hlower := (phaseCount_spec ht).2.1
    dsimp [K, c, p] at hpow ⊢
    rw [hpow]
    calc
      phaseWidth t * (2 * 2 ^ (phaseCount r t - 1)) =
          2 * (phaseWidth t * 2 ^ (phaseCount r t - 1)) := by
        simp [Nat.mul_assoc, Nat.mul_comm]
      _ ≤ 2 * (r / 4) := Nat.mul_le_mul_left 2 hlower
      _ ≤ r / 2 := by omega
  have hgap : 3 ≤ c * p := by
    have hc : 3 ≤ c := by simp [c, phaseWidth]
    have hp : 0 < p := pow_pos (by omega) _
    exact (show 3 * 1 ≤ c * p from Nat.mul_le_mul hc hp)
  have hrec : towerStone r t (K + 1) =
      2 * towerStone r t K - r - 1 := by
    apply towerStone_succ (j := K) (by omega)
    exact hdist.trans (by omega)
  have hsK : towerStone r t K ≤ r - 2 := by
    unfold towerStone
    dsimp [c, p] at hgap ⊢
    omega
  unfold finalTailCeiling
  dsimp [K] at hrec hsK ⊢
  rw [hrec]
  have hsLower := towerStone_phase_lower ht (phaseCount_spec ht).1 le_rfl
  omega

theorem risingTailDigit_le_ceiling {r t p : ℕ}
    (ht : IsMaximalAnchorIndex r t) (hp : 1 ≤ p) :
    risingTailDigit r t p ≤ finalTailCeiling r t := by
  have hD := finalTailCeiling_lower ht
  unfold risingTailDigit
  by_cases h : p = 2
  · simp [h]
  · simp only [if_neg h]
    omega

theorem risingTailDigit_lt_finalStone
    {r t p : ℕ} (ht : IsMaximalAnchorIndex r t) (hp : 1 ≤ p) :
    risingTailDigit r t p < towerStone r t (phaseCount r t) :=
  (risingTailDigit_le_ceiling ht hp).trans_lt
    (finalTailCeiling_lt_finalStone ht)

theorem risingTailDigit_valid
    {r t p : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hp2 : 2 ≤ p) (hpu : p < phaseTop r t (phaseCount r t)) :
    p ≤ risingTailDigit r t p := by
  have hD := finalTailCeiling_lower ht
  have hu := finalTop_le_eighth_add_two ht
  unfold risingTailDigit
  by_cases hp : p = 2
  · simp only [hp, if_pos]
    omega
  · simp only [if_neg hp]
    omega

theorem risingLevel_sub_fixedLength (r t p : ℕ)
    (hK : 1 ≤ phaseCount r t) :
    risingLevel r t p - (risingFixedDigits r t).length = p := by
  rw [length_risingFixedDigits r t hK]
  unfold risingLevel
  omega

theorem risingLevel_le_birth
    {r t p : ℕ} (hp : p < phaseTop r t (phaseCount r t)) :
    risingLevel r t p ≤ phaseBirth r t (phaseCount r t) := by
  unfold risingLevel phaseBirth
  omega

/-- Every displayed rising-tail state is a canonical cascade. -/
theorem isCanonical_risingState
    {r t p : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hp2 : 2 ≤ p) (hpu : p < phaseTop r t (phaseCount r t)) :
    IsCanonical (risingLevel r t p) (risingDigits r t p) := by
  let K := phaseCount r t
  let fixed := phaseFixedDigits r t K
  let s := towerStone r t K
  let d := risingTailDigit r t p
  have hK : 1 ≤ K := (phaseCount_spec ht).1
  have hbirth := isCanonical_phase_birth hr ht hK le_rfl
  have hfixedBirth : IsCanonical (phaseBirth r t K) fixed := by
    apply isCanonical_append_left
    simpa [K, fixed, phaseDigits, phaseRunDigits, phaseRunLength] using hbirth
  have hlevel := risingLevel_le_birth hpu
  have hfixedLen : fixed.length ≤ risingLevel r t p := by
    rw [length_phaseFixedDigits]
    unfold risingLevel
    omega
  have hfixed : IsCanonical (risingLevel r t p) fixed :=
    hfixedBirth.lowerIndex hlevel hfixedLen
  have htailIndex : risingLevel r t p - fixed.length = p + 1 := by
    dsimp [fixed, K]
    rw [length_phaseFixedDigits]
    unfold risingLevel
    omega
  have hdValid := risingTailDigit_valid hr ht hp2 hpu
  have hsValid : p + 1 ≤ s := by
    have hs := towerStone_phase_lower ht hK le_rfl
    have hu := finalTop_le_eighth_add_two ht
    dsimp [K] at hs
    dsimp [s, K]
    omega
  have htail : IsCanonical (risingLevel r t p - fixed.length) [s, d] := by
    rw [htailIndex]
    simp only [isCanonical_succ_cons]
    refine ⟨?_, ?_, isCanonical_singleton (by omega) hdValid⟩
    · exact hsValid
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst b
      dsimp [d, s, K]
      exact risingTailDigit_lt_finalStone ht (by omega)
  have hcross : ∀ a ∈ fixed, ∀ b ∈ [s, d], b < a := by
    intro a ha b hb
    have hsa := phaseFixed_digit_gt_stone ht hK le_rfl ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hsa
    · exact (risingTailDigit_lt_finalStone ht (by omega)).trans hsa
  have hfull := isCanonical_append hfixed htail hcross
  unfold risingDigits risingFixedDigits
  dsimp [fixed, s, d, K] at hfull ⊢
  simpa [List.append_assoc] using hfull

theorem risingTailDigit_step
    {r t p : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hp4 : 4 ≤ p) (hpu : p < phaseTop r t (phaseCount r t)) :
    risingTailDigit r t (p - 1) = risingTailDigit r t p + 1 := by
  have hvalid := risingTailDigit_valid hr ht (by omega) hpu
  unfold risingTailDigit at hvalid ⊢
  simp only [if_neg (show p ≠ 2 by omega),
    if_neg (show p - 1 ≠ 2 by omega)] at hvalid ⊢
  omega

theorem risingTail_gain_pays
    {r t p : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hp4 : 4 ≤ p) (hpu : p < phaseTop r t (phaseCount r t)) :
    r + (risingTailDigit r t p).choose (p - 1) ≤
      (risingTailDigit r t (p - 1)).choose (p - 1) := by
  have hstep := risingTailDigit_step hr ht hp4 hpu
  have hdValid := risingTailDigit_valid hr ht (by omega) hpu
  have hD := finalTailCeiling_lower ht
  have hu := finalTop_le_eighth_add_two ht
  have hdQuarter : r / 4 - 1 ≤ risingTailDigit r t p := by
    unfold risingTailDigit
    simp only [if_neg (show p ≠ 2 by omega)]
    omega
  have hpay : r ≤ (risingTailDigit r t p).choose (p - 2) := by
    apply binomial_pays_of_quarter_digit hr hdQuarter (by omega)
    omega
  have hpascal := Nat.choose_succ_succ (risingTailDigit r t p) (p - 2)
  have hpascal' : (risingTailDigit r t p + 1).choose (p - 1) =
      (risingTailDigit r t p).choose (p - 2) +
        (risingTailDigit r t p).choose (p - 1) := by
    simpa only [Nat.succ_eq_add_one, show p - 2 + 1 = p - 1 by omega] using hpascal
  rw [hstep, hpascal']
  simpa [Nat.add_comm, Nat.add_left_comm] using
    Nat.add_le_add_right hpay ((risingTailDigit r t p).choose (p - 1))

/-- Every ordinary `p → p-1` rise (`p ≥ 4`) is a valid supersolution step. -/
theorem risingState_step
    {r t p : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hp4 : 4 ≤ p) (hpu : p < phaseTop r t (phaseCount r t)) :
    r + canonicalShadow (risingLevel r t p) (risingState r t p) ≤
      risingState r t (p - 1) := by
  have hcanon := isCanonical_risingState hr ht (by omega) hpu
  unfold risingState
  rw [show risingLevel r t (p - 1) = risingLevel r t p - 1 by
    unfold risingLevel
    omega]
  unfold risingDigits
  unfold risingDigits at hcanon
  rw [canonicalShadow_eq_cascadeShadowValue hcanon rfl]
  unfold cascadeShadowValue
  rw [cascadeValue_append, cascadeValue_append]
  simp only [cascadeValue_cons, cascadeValue_nil, Nat.add_zero]
  rw [show risingLevel r t p - 1 - (risingFixedDigits r t).length = p - 1 by
      rw [length_risingFixedDigits r t (phaseCount_spec ht).1]
      unfold risingLevel
      omega]
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    Nat.add_le_add_left (risingTail_gain_pays hr ht hp4 hpu)
      (cascadeValue (risingLevel r t p - 1) (risingFixedDigits r t))

/-! ### Entry, final jump, and capacity -/

theorem risingEntryPosition_two_le
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    2 ≤ phaseTop r t (phaseCount r t) - 1 := by
  have hu := three_mul_phaseWidth_le_finalTop ht
  have hc : 3 ≤ phaseWidth t := by simp [phaseWidth]
  omega

theorem risingEntryLevel
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    risingLevel r t (phaseTop r t (phaseCount r t) - 1) =
      phaseBirth r t (phaseCount r t) := by
  unfold risingLevel phaseBirth
  have hu := risingEntryPosition_two_le ht
  omega

theorem phaseK_state_le_rising_entry
    {r t : ℕ} (_hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t) :
    phaseState r t (phaseCount r t) 0 ≤
      risingState r t (phaseTop r t (phaseCount r t) - 1) := by
  let K := phaseCount r t
  let u := phaseTop r t K
  let fixed := phaseFixedDigits r t K
  let s := towerStone r t K
  let p := u - 1
  have hK : 1 ≤ K := (phaseCount_spec ht).1
  have hK5 : 5 ≤ K := by
    dsimp [K]
    exact five_le_phaseCount ht
  have hp2 : 2 ≤ p := by
    dsimp [p, u, K]
    exact risingEntryPosition_two_le ht
  have hlevel : risingLevel r t p = phaseBirth r t K := by
    dsimp [p, u, K]
    exact risingEntryLevel ht
  have hphaseDigits : phaseDigits r t K 0 = fixed ++ [s - 1] := by
    have hK1 : K ≠ 1 := by omega
    unfold phaseDigits phaseRunDigits phaseRunLength
    simp [fixed, s, hK1]
  unfold phaseState risingState
  rw [hlevel, hphaseDigits]
  unfold risingDigits risingFixedDigits
  dsimp [fixed, s, p, u, K]
  rw [cascadeValue_append, cascadeValue_append, cascadeValue_append]
  simp only [cascadeValue_cons, cascadeValue_nil, Nat.add_zero]
  have hindex : phaseBirth r t (phaseCount r t) -
      (phaseFixedDigits r t (phaseCount r t)).length =
      phaseTop r t (phaseCount r t) := by
    rw [length_phaseFixedDigits]
    unfold phaseBirth
    omega
  rw [hindex]
  have hmono : (towerStone r t (phaseCount r t) - 1).choose
      (phaseTop r t (phaseCount r t)) ≤
      (towerStone r t (phaseCount r t)).choose
        (phaseTop r t (phaseCount r t)) :=
    Nat.choose_le_choose _ (Nat.sub_le _ _)
  omega

/-- The special final gain `choose D 2 - choose (D-2) 2 = 2D-3`. -/
theorem risingTail_final_gain
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    r + (risingTailDigit r t 3).choose 2 ≤
      (risingTailDigit r t 2).choose 2 := by
  let D := finalTailCeiling r t
  have hD : r / 2 + 3 ≤ D := by
    dsimp [D]
    exact finalTailCeiling_lower ht
  have hD2 : 2 ≤ D := by omega
  have hd3 : risingTailDigit r t 3 = D - 2 := by
    unfold risingTailDigit
    simp only [if_neg (by omega : (3 : ℕ) ≠ 2)]
    dsimp [D] at hD ⊢
    omega
  have hd2 : risingTailDigit r t 2 = D := by
    simp [risingTailDigit, D]
  rw [hd3, hd2]
  have hp1 : D.choose 2 = (D - 1).choose 1 + (D - 1).choose 2 := by
    have h := Nat.choose_succ_succ (D - 1) 1
    simpa only [Nat.succ_eq_add_one, show D - 1 + 1 = D by omega] using h
  have hp2 : (D - 1).choose 2 =
      (D - 2).choose 1 + (D - 2).choose 2 := by
    have h := Nat.choose_succ_succ (D - 2) 1
    simpa only [Nat.succ_eq_add_one,
      show D - 2 + 1 = D - 1 by omega] using h
  rw [hp1, hp2, Nat.choose_one_right, Nat.choose_one_right]
  omega

theorem risingState_final_step
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t) :
    r + canonicalShadow (risingLevel r t 3) (risingState r t 3) ≤
      risingState r t 2 := by
  have hu := three_mul_phaseWidth_le_finalTop ht
  have hc : 3 ≤ phaseWidth t := by simp [phaseWidth]
  have hcanon := isCanonical_risingState (p := 3) hr ht (by omega) (by omega)
  unfold risingState
  rw [show risingLevel r t 2 = risingLevel r t 3 - 1 by
    unfold risingLevel
    omega]
  unfold risingDigits
  unfold risingDigits at hcanon
  rw [canonicalShadow_eq_cascadeShadowValue hcanon rfl]
  unfold cascadeShadowValue
  rw [cascadeValue_append, cascadeValue_append]
  simp only [cascadeValue_cons, cascadeValue_nil, Nat.add_zero]
  have hK := (phaseCount_spec ht).1
  rw [show risingLevel r t 3 - 1 - (risingFixedDigits r t).length = 2 by
    rw [length_risingFixedDigits r t hK]
    unfold risingLevel
    omega]
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    Nat.add_le_add_left (risingTail_final_gain ht)
      (cascadeValue (risingLevel r t 3 - 1) (risingFixedDigits r t))

/-- The last ordinary harvest enters the one-digit final zone. -/
theorem final_phase_harvest_to_rising
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t) :
    let K := phaseCount r t
    let j := K - 1
    r + canonicalShadow
        (phaseBirth r t j - phaseExtensionCount r t j)
        (phaseState r t j (phaseExtensionCount r t j)) ≤
      risingState r t (phaseTop r t K - 1) := by
  dsimp only
  have hK : 5 ≤ phaseCount r t := five_le_phaseCount ht
  have hharvest := phase_harvest_valid_auto hr ht
    (j := phaseCount r t - 1) (by omega)
    (show phaseCount r t - 1 + 1 ≤ phaseCount r t by omega)
  rw [show phaseCount r t - 1 + 1 = phaseCount r t by omega] at hharvest
  exact hharvest.trans (phaseK_state_le_rising_entry hr ht)

theorem risingDigits_all_lt_r3
    {r t p d : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hp : 1 ≤ p) (hd : d ∈ risingDigits r t p) :
    d < r + 3 := by
  rcases List.mem_append.mp hd with hd | hd
  · rcases List.mem_append.mp hd with hd | hd
    · rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨q, hq, rfl⟩ := mem_anchorHeadDigits
          (q := t + 1) (by
            have h64 := sixtyFour_mul_phaseWidth_le ht
            simp [phaseWidth] at h64
            omega) hd
        omega
      · obtain ⟨q, hq1, hqCount, rfl⟩ := mem_towerDigits hd
        exact (towerStone_le_r r t q).trans_lt (by omega)
    · simp only [List.mem_singleton] at hd
      subst d
      exact (towerStone_le_r r t (phaseCount r t)).trans_lt (by omega)
  · simp only [List.mem_singleton] at hd
    subst d
    exact (risingTailDigit_lt_finalStone ht hp).trans
      ((towerStone_le_r r t (phaseCount r t)).trans_lt (by omega))

theorem risingState_lt_capacity
    {r t p : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hp2 : 2 ≤ p) (hpu : p < phaseTop r t (phaseCount r t)) :
    risingState r t p < (r + 4).choose (risingLevel r t p) := by
  have hcanon := isCanonical_risingState hr ht hp2 hpu
  have hlevel : risingLevel r t p ≤ r := by
    exact (risingLevel_le_birth hpu).trans
      (phaseLevel_le_r (L := 0) ht (phaseCount_spec ht).1 le_rfl)
  have hsmall : risingState r t p < (r + 3).choose (risingLevel r t p) := by
    unfold risingState
    exact cascadeValue_lt_choose_of_all_lt (by omega) hcanon
      (fun d hd => risingDigits_all_lt_r3 ht (by omega) hd)
  exact hsmall.trans_le (Nat.choose_le_choose _ (by omega))

end Erdos776.Uniform


/-!
# The exact generalized envelope

This is Section 8.  At level `i`, `envelopeCount t i = i-t-4` tower stones
have been completed, and the terminal position-two digit is the next stone
plus two.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

def envelopeCount (t i : ℕ) : ℕ := i - t - 4

def generalizedEnvelopeDigits (r t i : ℕ) : List ℕ :=
  anchorHeadDigits r (t + 1) ++ towerDigits r t (envelopeCount t i) ++
    [towerStone r t (envelopeCount t i + 1) + 2]

def generalizedEnvelopeState (r t i : ℕ) : ℕ :=
  cascadeValue i (generalizedEnvelopeDigits r t i)

theorem envelope_level_eq
    {t i : ℕ} (hi : t + 4 ≤ i) :
    i = t + envelopeCount t i + 4 := by
  unfold envelopeCount
  omega

theorem envelopeCount_pos
    {t i : ℕ} (hi : t + 5 ≤ i) : 1 ≤ envelopeCount t i := by
  unfold envelopeCount
  omega

theorem envelopeCount_le_phaseCount
    {r t i : ℕ} (hi : i ≤ t + phaseCount r t + 4) :
    envelopeCount t i ≤ phaseCount r t := by
  unfold envelopeCount
  omega

theorem generalizedEnvelopeDigits_eq_phaseFixed
    {r t i : ℕ} (hi : t + 5 ≤ i) :
    generalizedEnvelopeDigits r t i =
      phaseFixedDigits r t (envelopeCount t i) ++
        [towerStone r t (envelopeCount t i),
          towerStone r t (envelopeCount t i + 1) + 2] := by
  let m := envelopeCount t i
  have hm : 1 ≤ m := envelopeCount_pos hi
  unfold generalizedEnvelopeDigits phaseFixedDigits
  rw [show envelopeCount t i = (envelopeCount t i - 1) + 1 by omega,
    towerDigits_succ, show envelopeCount t i - 1 + 1 = envelopeCount t i by omega]
  simp [List.append_assoc]

theorem towerStone_succ_add_two_lt
    {r t m : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hm : 1 ≤ m) (hmK : m ≤ phaseCount r t) :
    towerStone r t (m + 1) + 2 < towerStone r t m := by
  have hK : 1 ≤ phaseCount r t := (phaseCount_spec ht).1
  have hpowK : 2 ^ phaseCount r t =
      2 * 2 ^ (phaseCount r t - 1) := by
    conv_lhs => rw [show phaseCount r t = phaseCount r t - 1 + 1 by omega,
      pow_succ]
    omega
  have hpow : 2 ^ m ≤ 2 ^ phaseCount r t :=
    pow_le_pow_right' (by omega) hmK
  have hdistK : phaseWidth t * 2 ^ phaseCount r t ≤ r / 2 := by
    rw [hpowK]
    calc
      phaseWidth t * (2 * 2 ^ (phaseCount r t - 1)) =
          2 * (phaseWidth t * 2 ^ (phaseCount r t - 1)) := by
        simp [Nat.mul_assoc, Nat.mul_comm]
      _ ≤ 2 * (r / 4) :=
        Nat.mul_le_mul_left 2 (phaseCount_spec ht).2.1
      _ ≤ r / 2 := by omega
  have hdist : phaseWidth t * 2 ^ m ≤ r / 2 :=
    (Nat.mul_le_mul_left _ hpow).trans hdistK
  have hrec := towerStone_succ (r := r) (t := t) (j := m) hm
    (hdist.trans (by omega))
  have hgap : 3 ≤ phaseWidth t * 2 ^ (m - 1) := by
    have hc : 3 ≤ phaseWidth t := by simp [phaseWidth]
    have hp : 0 < 2 ^ (m - 1) := pow_pos (by omega) _
    exact Nat.mul_le_mul hc hp
  have hs : towerStone r t m ≤ r - 2 := by
    unfold towerStone
    omega
  have hsLower := towerStone_phase_lower ht hm hmK
  omega

/-- Every generalized-envelope display is canonical in its stated range. -/
theorem isCanonical_generalizedEnvelope
    {r t i : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hiLower : t + 5 ≤ i) (hiUpper : i ≤ t + phaseCount r t + 4) :
    IsCanonical i (generalizedEnvelopeDigits r t i) := by
  let m := envelopeCount t i
  let fixed := phaseFixedDigits r t m
  let s := towerStone r t m
  let d := towerStone r t (m + 1) + 2
  have hm : 1 ≤ m := envelopeCount_pos hiLower
  have hmK : m ≤ phaseCount r t := envelopeCount_le_phaseCount hiUpper
  have hbirth := isCanonical_phase_birth hr ht hm hmK
  have hfixedBirth : IsCanonical (phaseBirth r t m) fixed := by
    apply isCanonical_append_left
    simpa [m, fixed, phaseDigits] using hbirth
  have hiEq : i = t + m + 4 := by
    dsimp [m]
    exact envelope_level_eq (by omega)
  have hiBirth : i ≤ phaseBirth r t m := by
    rw [hiEq]
    unfold phaseBirth
    have hu := four_le_phaseTop_at_phase ht hm hmK
    omega
  have hfixedLen : fixed.length ≤ i := by
    dsimp [fixed]
    rw [length_phaseFixedDigits, hiEq]
    omega
  have hfixed : IsCanonical i fixed :=
    hfixedBirth.lowerIndex hiBirth hfixedLen
  have htailIndex : i - fixed.length = 3 := by
    dsimp [fixed]
    rw [length_phaseFixedDigits, hiEq]
    omega
  have hsd : d < s := by
    dsimp [d, s, m]
    exact towerStone_succ_add_two_lt ht hm hmK
  have hsLower := towerStone_phase_lower ht hm hmK
  have htail : IsCanonical (i - fixed.length) [s, d] := by
    rw [htailIndex]
    norm_num [IsCanonical]
    omega
  have hcross : ∀ a ∈ fixed, ∀ b ∈ [s, d], b < a := by
    intro a ha b hb
    have hsa := phaseFixed_digit_gt_stone ht hm hmK ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hsa
    · exact hsd.trans hsa
  have hfull := isCanonical_append hfixed htail hcross
  rw [generalizedEnvelopeDigits_eq_phaseFixed hiLower]
  simpa [m, fixed, s, d] using hfull

theorem generalizedEnvelope_top_eq_rising
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    generalizedEnvelopeState r t (t + phaseCount r t + 4) =
      risingState r t 2 := by
  unfold generalizedEnvelopeState risingState
  have hcount : envelopeCount t (t + phaseCount r t + 4) =
      phaseCount r t := by
    unfold envelopeCount
    omega
  have hlevel : risingLevel r t 2 = t + phaseCount r t + 4 := by
    unfold risingLevel
    omega
  rw [hlevel]
  have hK := five_le_phaseCount ht
  rw [generalizedEnvelopeDigits_eq_phaseFixed (show
    t + 5 ≤ t + phaseCount r t + 4 by omega)]
  rw [hcount]
  unfold risingDigits risingFixedDigits risingTailDigit finalTailCeiling
  simp [List.append_assoc]

theorem envelope_stone_recurrence
    {r t m : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hm : 1 ≤ m) (hmK : m ≤ phaseCount r t) :
    towerStone r t (m + 1) = 2 * towerStone r t m - r - 1 := by
  have hpow : phaseWidth t * 2 ^ m ≤ r / 2 := by
    have hKm : 2 ^ m ≤ 2 ^ phaseCount r t :=
      pow_le_pow_right' (a := 2) (by omega) hmK
    have hpowK : 2 ^ phaseCount r t =
        2 * 2 ^ (phaseCount r t - 1) := by
      conv_lhs => rw [show phaseCount r t = phaseCount r t - 1 + 1 by
        have := (phaseCount_spec ht).1
        omega, pow_succ]
      omega
    calc
      phaseWidth t * 2 ^ m ≤ phaseWidth t * 2 ^ phaseCount r t :=
        Nat.mul_le_mul_left _ hKm
      _ = 2 * (phaseWidth t * 2 ^ (phaseCount r t - 1)) := by
        rw [hpowK]
        simp [Nat.mul_assoc, Nat.mul_comm]
      _ ≤ 2 * (r / 4) :=
        Nat.mul_le_mul_left 2 (phaseCount_spec ht).2.1
      _ ≤ r / 2 := by omega
  exact towerStone_succ hm (hpow.trans (by omega))

theorem envelope_bottom_gain
    {r t m : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hm : 1 ≤ m) (hmK : m ≤ phaseCount r t) :
    r + (towerStone r t m).choose 2 +
        (towerStone r t (m + 1) + 2) =
      (towerStone r t m + 2).choose 2 := by
  let s := towerStone r t m
  let sn := towerStone r t (m + 1)
  have hrec : sn = 2 * s - r - 1 := by
    dsimp [sn, s]
    exact envelope_stone_recurrence ht hm hmK
  have hs := towerStone_phase_lower ht hm hmK
  have hp1 : (s + 1).choose 2 = s + s.choose 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ s 1
  have hp2 : (s + 2).choose 2 = s + 1 + (s + 1).choose 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ (s + 1) 1
  change r + s.choose 2 + (sn + 2) = (s + 2).choose 2
  rw [hp2, hp1]
  omega

/-- The exact envelope recurrence (8.2). -/
theorem generalizedEnvelope_step
    {r t i : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hiLower : t + 6 ≤ i) (hiUpper : i ≤ t + phaseCount r t + 4) :
    generalizedEnvelopeState r t (i - 1) =
      r + canonicalShadow i (generalizedEnvelopeState r t i) := by
  let m := envelopeCount t i
  let fixed := phaseFixedDigits r t m
  let s := towerStone r t m
  let d := towerStone r t (m + 1) + 2
  have hm : 2 ≤ m := by
    dsimp [m]
    unfold envelopeCount
    omega
  have hmK : m ≤ phaseCount r t := envelopeCount_le_phaseCount hiUpper
  have hiEq : i = t + m + 4 := by
    dsimp [m]
    exact envelope_level_eq (by omega)
  have holdDigits : generalizedEnvelopeDigits r t i = fixed ++ [s, d] := by
    dsimp [fixed, s, d, m]
    exact generalizedEnvelopeDigits_eq_phaseFixed (by omega)
  have hnewCount : envelopeCount t (i - 1) = m - 1 := by
    dsimp [m]
    unfold envelopeCount
    omega
  have hnewDigits : generalizedEnvelopeDigits r t (i - 1) =
      fixed ++ [s + 2] := by
    unfold generalizedEnvelopeDigits
    rw [hnewCount]
    dsimp [fixed, s, m]
    unfold phaseFixedDigits
    rw [show envelopeCount t i - 1 + 1 = envelopeCount t i by omega]
  have hcanon := isCanonical_generalizedEnvelope hr ht (by omega) hiUpper
  rw [holdDigits] at hcanon
  unfold generalizedEnvelopeState
  rw [holdDigits, hnewDigits,
    canonicalShadow_eq_cascadeShadowValue hcanon rfl]
  unfold cascadeShadowValue
  rw [cascadeValue_append, cascadeValue_append]
  simp only [cascadeValue_cons, cascadeValue_nil, Nat.add_zero]
  have hindex : i - 1 - fixed.length = 2 := by
    dsimp [fixed]
    rw [length_phaseFixedDigits, hiEq]
    omega
  rw [hindex]
  have hgain := envelope_bottom_gain ht (by omega) hmK
  norm_num [Nat.choose_one_right]
  dsimp [s, d] at hgain ⊢
  omega

theorem generalizedEnvelopeState_lt_capacity
    {r t i : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hiLower : t + 5 ≤ i) (hiUpper : i ≤ t + phaseCount r t + 4) :
    generalizedEnvelopeState r t i < (r + 4).choose i := by
  have hcanon := isCanonical_generalizedEnvelope hr ht hiLower hiUpper
  have hall : ∀ d ∈ generalizedEnvelopeDigits r t i, d < r + 3 := by
    intro d hd
    rw [generalizedEnvelopeDigits_eq_phaseFixed hiLower] at hd
    rcases List.mem_append.mp hd with hd | hd
    · unfold phaseFixedDigits at hd
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨q, hq, rfl⟩ := mem_anchorHeadDigits
          (q := t + 1) (by
            have h64 := sixtyFour_mul_phaseWidth_le ht
            simp [phaseWidth] at h64
            omega) hd
        omega
      · obtain ⟨q, hq1, hqCount, rfl⟩ := mem_towerDigits hd
        exact (towerStone_le_r r t q).trans_lt (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact (towerStone_le_r r t (envelopeCount t i)).trans_lt (by omega)
      · have hs := towerStone_le_r r t (envelopeCount t i + 1)
        omega
  have hlevel : i ≤ r + 3 := by
    let m := envelopeCount t i
    have hm1 : 1 ≤ m := envelopeCount_pos hiLower
    have hmK : m ≤ phaseCount r t := envelopeCount_le_phaseCount hiUpper
    have hb := phaseLevel_le_r (L := 0) ht hm1 hmK
    have hiEq : i = t + m + 4 := by
      dsimp [m]
      exact envelope_level_eq (by omega)
    have hu := four_le_phaseTop_at_phase ht hm1 hmK
    have hiBirth : i ≤ phaseBirth r t m := by
      rw [hiEq]
      unfold phaseBirth
      omega
    exact hiBirth.trans (hb.trans (by omega))
  have hsmall : generalizedEnvelopeState r t i < (r + 3).choose i := by
    unfold generalizedEnvelopeState
    exact cascadeValue_lt_choose_of_all_lt hlevel hcanon hall
  exact hsmall.trans_le (Nat.choose_le_choose _ (by omega))

end Erdos776.Uniform


/-!
# Semantic scalar-collapse states

The scalar recurrence was proved in `ScalarCollapse.lean`.  Here `F_q(z)` is
represented by its actual canonical-cascade digit list, the envelope collision
is checked, and one scalar recurrence step is evaluated through
`canonicalShadow`.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

/-- The digit list representing `F_q(z)` from (9.1). -/
def scalarDigits (r q z : ℕ) : List ℕ :=
  anchorHeadDigits r q ++ [r - 2 * q + 1] ++ canonicalDigits 2 z

def scalarState (r q z : ℕ) : ℕ :=
  cascadeValue (q + 4) (scalarDigits r q z)

theorem scalarState_value (r q z : ℕ) :
    scalarState r q z =
      cascadeValue (q + 4) (anchorHeadDigits r q) +
        (r - 2 * q + 1).choose 3 + z := by
  unfold scalarState scalarDigits
  rw [cascadeValue_append, cascadeValue_append]
  rw [length_anchorHeadDigits]
  have hidx3 : q + 4 - (q + 1) = 3 := by omega
  rw [hidx3]
  simp only [cascadeValue_cons, cascadeValue_nil,
    Nat.add_zero]
  rw [List.length_append, length_anchorHeadDigits, List.length_singleton]
  have hidx2 : q + 4 - (q + 1 + 1) = 2 := by omega
  rw [hidx2, cascadeValue_canonicalDigits (by omega)]

@[simp] theorem scalarState_zero_residual (r q : ℕ) :
    scalarState r q 0 =
      cascadeValue (q + 4) (anchorHeadDigits r q) +
        (r - 2 * q + 1).choose 3 := by
  rw [scalarState_value]
  omega

theorem scalarState_bottom_eq_finalFour (r z : ℕ) :
    scalarState r 0 z = finalFourState r z := by
  rw [scalarState_value]
  unfold finalFourState
  simp [anchorHeadDigits, cascadeValue]

theorem envelope_bottom_digits
    {r t : ℕ} :
    generalizedEnvelopeDigits r t (t + 5) =
      anchorHeadDigits r t ++
        [anchorN r t, towerStone r t 1, towerStone r t 2 + 2] := by
  have hcount : envelopeCount t (t + 5) = 1 := by
    unfold envelopeCount
    omega
  rw [generalizedEnvelopeDigits_eq_phaseFixed (r := r) (by omega), hcount]
  simp [phaseFixedDigits, towerDigits, anchorHeadDigits, anchorN,
    List.append_assoc]

/-- Section 9: the extra anchors collide exactly to `F_t(0)`. -/
theorem generalizedEnvelope_collision
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t) :
    scalarState r t 0 =
      r + canonicalShadow (t + 5) (generalizedEnvelopeState r t (t + 5)) := by
  have hK := five_le_phaseCount ht
  have hcanon := isCanonical_generalizedEnvelope hr ht (by omega)
    (show t + 5 ≤ t + phaseCount r t + 4 by omega)
  have hdigits := envelope_bottom_digits (r := r) (t := t)
  rw [hdigits] at hcanon
  unfold generalizedEnvelopeState
  rw [hdigits, canonicalShadow_eq_cascadeShadowValue hcanon rfl]
  unfold cascadeShadowValue scalarState scalarDigits
  have hanchor : anchorHeadDigits r (t + 1) =
      anchorHeadDigits r t ++ [anchorN r t] := by
    rw [anchorHeadDigits]
    rfl
  have hscalarZero : canonicalDigits 2 0 = [] := by simp
  rw [hscalarZero]
  simp only [List.append_nil]
  rw [show t + 5 - 1 = t + 4 by omega]
  rw [cascadeValue_append, cascadeValue_append]
  have hlen : (anchorHeadDigits r t).length = t + 1 :=
    length_anchorHeadDigits r t
  rw [hlen]
  have hidxNew : t + 4 - (t + 1) = 3 := by omega
  rw [hidxNew]
  simp only [cascadeValue_cons, cascadeValue_nil, Nat.add_zero]
  have hN : towerStone r t 1 + 2 = anchorN r t := by
    rw [first_towerStone_eq]
    have hu := five_le_phaseTop_one ht
    rw [phaseTop_one] at hu
    omega
  have hgain := envelope_bottom_gain ht (m := 1) (by omega)
    (show 1 ≤ phaseCount r t from (phaseCount_spec ht).1)
  rw [hN] at hgain
  norm_num at hgain
  have hpascal : (anchorN r t + 1).choose 3 =
      (anchorN r t).choose 2 + (anchorN r t).choose 3 := by
    simpa using Nat.choose_succ_succ (anchorN r t) 2
  have hspecial : r - 2 * t + 1 = anchorN r t + 1 := by
    unfold anchorN
    have h64 := sixtyFour_mul_phaseWidth_le ht
    simp [phaseWidth] at h64
    omega
  rw [hspecial, hpascal]
  norm_num [Nat.choose_one_right]
  omega

theorem anchorHeadDigits_pred_append
    {r q : ℕ} (hq : 1 ≤ q) :
    anchorHeadDigits r q =
      anchorHeadDigits r (q - 1) ++ [r - 2 * (q - 1)] := by
  conv_lhs => rw [show q = (q - 1) + 1 by omega, anchorHeadDigits]

/-- One semantic scalar transition, assuming the displayed old state is canonical. -/
theorem scalarState_step
    {r t q : ℕ} (hq : 1 ≤ q) (hqt : q ≤ t) (hqr : 2 * q ≤ r)
    (hcanon : IsCanonical (q + 4)
      (scalarDigits r q (scalarResidual t q))) :
    scalarState r (q - 1) (scalarResidual t (q - 1)) =
      r + canonicalShadow (q + 4) (scalarState r q (scalarResidual t q)) := by
  let a := r - 2 * q + 2
  let z := scalarResidual t q
  let z' := scalarResidual t (q - 1)
  let fixed := anchorHeadDigits r (q - 1)
  have hanchor := anchorHeadDigits_pred_append (r := r) hq
  have ha : r - 2 * (q - 1) = a := by
    dsimp [a]
    omega
  have hspecialOld : r - 2 * q + 1 = a - 1 := by
    dsimp [a]
  have hspecialNew : r - 2 * (q - 1) + 1 = a + 1 := by
    dsimp [a]
    omega
  have hzstep : z' = 2 * q - 1 + canonicalShadow 2 z := by
    dsimp [z', z]
    exact scalarResidual_step hq hqt
  have hcanon' : IsCanonical (q + 4)
      (fixed ++ [a, a - 1] ++ canonicalDigits 2 z) := by
    dsimp [fixed, a, z]
    unfold scalarDigits at hcanon
    rw [hanchor, ha, hspecialOld] at hcanon
    dsimp [a] at hcanon
    have hconv : anchorHeadDigits r (q - 1) ++
          [r - 2 * q + 2] ++ [r - 2 * q + 1] ++
            canonicalDigits 2 (scalarResidual t q) =
        anchorHeadDigits r (q - 1) ++
          [r - 2 * q + 2, r - 2 * q + 1] ++
            canonicalDigits 2 (scalarResidual t q) := by
      simp [List.append_assoc]
    rw [hconv] at hcanon
    exact hcanon
  unfold scalarState scalarDigits
  rw [hanchor, ha, hspecialOld]
  simp only [List.append_assoc]
  have hcanon'' : IsCanonical (q + 4)
      (fixed ++ ([a] ++ ([a - 1] ++ canonicalDigits 2 z))) := by
    have hconv : fixed ++ [a, a - 1] ++ canonicalDigits 2 z =
        fixed ++ ([a] ++ ([a - 1] ++ canonicalDigits 2 z)) := by
      simp [List.append_assoc]
    rw [hconv] at hcanon'
    exact hcanon'
  change cascadeValue (q - 1 + 4)
      (fixed ++ ([a + 1] ++ canonicalDigits 2 z')) =
    r + canonicalShadow (q + 4)
      (cascadeValue (q + 4)
        (fixed ++ ([a] ++ ([a - 1] ++ canonicalDigits 2 z))))
  rw [canonicalShadow_eq_cascadeShadowValue hcanon'' rfl]
  unfold cascadeShadowValue
  rw [cascadeValue_append (q - 1 + 4) fixed
      ([a + 1] ++ canonicalDigits 2 z')]
  rw [cascadeValue_append (q + 4 - 1) fixed
      ([a] ++ ([a - 1] ++ canonicalDigits 2 z))]
  have hlen : fixed.length = q := by
    dsimp [fixed]
    rw [length_anchorHeadDigits]
    omega
  rw [hlen]
  have hidx : q + 4 - 1 - q = 3 := by omega
  have hidxNew : q - 1 + 4 - q = 3 := by omega
  rw [hidx, hidxNew]
  change cascadeValue (q - 1 + 4) fixed +
      ((a + 1).choose 3 + cascadeValue 2 (canonicalDigits 2 z')) =
    r + (cascadeValue (q + 4 - 1) fixed +
      (a.choose 3 + ((a - 1).choose 2 +
        cascadeValue 1 (canonicalDigits 2 z))))
  rw [cascadeValue_canonicalDigits (by omega)]
  have hzshadow : cascadeValue 1 (canonicalDigits 2 z) = canonicalShadow 2 z := rfl
  rw [hzshadow, hzstep]
  have hp1 : (a + 1).choose 3 = a.choose 2 + a.choose 3 := by
    simpa using Nat.choose_succ_succ a 2
  have hp2 : a.choose 2 = (a - 1) + (a - 1).choose 2 := by
    have haPos : 1 ≤ a := by
      dsimp [a]
      omega
    have h := Nat.choose_succ_succ (a - 1) 1
    have hasucc : (a - 1).succ = a := by omega
    rw [hasucc] at h
    simpa [Nat.choose_one_right] using h
  have hfixedIndex : q - 1 + 4 = q + 4 - 1 := by omega
  have har : a - 1 + (2 * q - 1) = r := by
    dsimp [a]
    omega
  rw [hp1, hp2]
  rw [hfixedIndex]
  omega

/-! ### Canonicity and capacity of the scalar states -/

theorem scalarResidual_five_four_three_bounds
    {t : ℕ} (ht : 6 ≤ t) :
    scalarResidual t 5 ≤ 20 ∧
      scalarResidual t 4 ≤ 16 ∧ scalarResidual t 3 ≤ 14 := by
  have hz6 := scalarResidual_le_sq (t := t) (q := 6) (by omega) ht
  have hs6 := canonicalShadow_mono 2 (by omega) hz6
  rw [show (6 : ℕ) ^ 2 = 36 by norm_num,
    canonicalShadow_two_thirtySix] at hs6
  have hz5 : scalarResidual t 5 ≤ 20 := by
    rw [show 5 = 6 - 1 by omega,
      scalarResidual_step (q := 6) (by omega) ht]
    omega
  have hs5 := canonicalShadow_mono 2 (by omega) hz5
  rw [canonicalShadow_two_twenty] at hs5
  have hz4 : scalarResidual t 4 ≤ 16 := by
    rw [show 4 = 5 - 1 by omega,
      scalarResidual_step (q := 5) (by omega) (by omega)]
    omega
  have hs4 := canonicalShadow_mono 2 (by omega) hz4
  rw [canonicalShadow_two_sixteen] at hs4
  have hz3 : scalarResidual t 3 ≤ 14 := by
    rw [show 3 = 4 - 1 by omega,
      scalarResidual_step (q := 4) (by omega) (by omega)]
    omega
  exact ⟨hz5, hz4, hz3⟩

theorem scalarResidual_le_thirtySix
    {t q : ℕ} (ht : 1 ≤ t) (hqt : q ≤ t) (hq : q ≤ 5) :
    scalarResidual t q ≤ 36 := by
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [scalarResidual_zero t ht]
    by_cases ht1 : t = 1
    · simp [ht1]
    by_cases ht2 : t = 2
    · simp [ht2]
    · simp [ht1, ht2]
  · by_cases ht1 : t = 1
    · subst t
      simp
    have ht2 : 2 ≤ t := by omega
    by_cases ht2' : t = 2
    · subst t
      rw [show 1 = 2 - 1 by omega,
        scalarResidual_step (q := 2) (by omega) (by omega),
        scalarResidual_top]
      simp
    have ht3 : 3 ≤ t := by omega
    have hz2 := (scalarResidual_two_bounds ht3).2
    have hs2 := canonicalShadow_mono 2 (by omega) hz2
    rw [canonicalShadow_two_eleven] at hs2
    rw [show 1 = 2 - 1 by omega,
      scalarResidual_step (q := 2) (by omega) (by omega)]
    omega
  · by_cases ht2 : t = 2
    · subst t
      simp
    exact (scalarResidual_two_bounds (by omega)).2.trans (by omega)
  · by_cases ht3 : t = 3
    · subst t
      simp
    by_cases ht4 : t = 4
    · subst t
      rw [show 3 = 4 - 1 by omega,
        scalarResidual_step (q := 4) (by omega) (by omega),
        scalarResidual_top]
      simp
    by_cases ht5 : t = 5
    · subst t
      have hz4 : scalarResidual 5 4 = 9 := by
        rw [show 4 = 5 - 1 by omega,
          scalarResidual_step (q := 5) (by omega) (by omega),
          scalarResidual_top]
        simp
      rw [show 3 = 4 - 1 by omega,
        scalarResidual_step (q := 4) (by omega) (by omega), hz4,
        canonicalShadow_two_nine]
      omega
    exact (scalarResidual_five_four_three_bounds (by omega)).2.2.trans
      (by omega)
  · by_cases ht4 : t = 4
    · subst t
      simp
    by_cases ht5 : t = 5
    · subst t
      rw [show 4 = 5 - 1 by omega,
        scalarResidual_step (q := 5) (by omega) (by omega),
        scalarResidual_top]
      simp
    exact (scalarResidual_five_four_three_bounds (by omega)).2.1.trans
      (by omega)
  · by_cases ht5 : t = 5
    · subst t
      simp
    exact (scalarResidual_five_four_three_bounds (by omega)).1.trans
      (by omega)

theorem scalarResidual_lt_special_choose_two
    {r t q : ℕ} (ht : IsMaximalAnchorIndex r t) (hqt : q ≤ t) :
    scalarResidual t q < (r - 2 * q + 1).choose 2 := by
  have h64 := sixtyFour_mul_phaseWidth_le ht
  simp [phaseWidth] at h64
  by_cases hq6 : 6 ≤ q
  · have hz := scalarResidual_le_sq hq6 hqt
    have hquad := choose_two_mul_gt_sq (show 2 ≤ q by omega)
    have hspecial : 2 * q ≤ r - 2 * q + 1 := by omega
    exact hz.trans_lt (hquad.trans_le (Nat.choose_le_choose 2 hspecial))
  · have hz := scalarResidual_le_thirtySix ht.1 hqt (by omega)
    have hspecial : 10 ≤ r - 2 * q + 1 := by omega
    have hchoose := Nat.choose_le_choose 2 hspecial
    have hbase : 36 < (10 : ℕ).choose 2 := by norm_num [Nat.choose]
    exact hz.trans_lt (hbase.trans_le hchoose)

theorem isCanonical_scalarDigits
    {r t q : ℕ} (ht : IsMaximalAnchorIndex r t) (hqt : q ≤ t) :
    IsCanonical (q + 4) (scalarDigits r q (scalarResidual t q)) := by
  let s := r - 2 * q + 1
  let tail := canonicalDigits 2 (scalarResidual t q)
  have h64 := sixtyFour_mul_phaseWidth_le ht
  simp [phaseWidth] at h64
  have hrq : 2 * q + 4 ≤ r := by omega
  have hheadHigh := isCanonical_anchorHeadDigits
    (r := r) (q := q) (show 2 * q + 2 ≤ r by omega)
  have hhead : IsCanonical (q + 4) (anchorHeadDigits r q) := by
    apply hheadHigh.lowerIndex (by omega)
    rw [length_anchorHeadDigits]
    omega
  have hresLt : scalarResidual t q < s.choose 2 := by
    dsimp [s]
    exact scalarResidual_lt_special_choose_two ht hqt
  have htailDigits : IsCanonical 2 tail := by
    dsimp [tail]
    exact isCanonical_canonicalDigits (by omega)
  have htailLt : ∀ d ∈ tail, d < s := by
    dsimp [tail]
    exact canonicalDigits_all_lt (by omega) hresLt
  have hs3 : 3 ≤ s := by
    dsimp [s]
    omega
  have htail : IsCanonical 3 (s :: tail) := by
    rw [isCanonical_succ_cons]
    exact ⟨hs3, htailLt, htailDigits⟩
  have hcross : ∀ a ∈ anchorHeadDigits r q, ∀ b ∈ s :: tail, b < a := by
    intro a ha b hb
    obtain ⟨j, hj, rfl⟩ := mem_anchorHeadDigits
      (q := q) (show 2 * q ≤ r by omega) ha
    have hba : b < s + 1 := by
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · exact (htailLt b hb).trans_le (by omega)
    dsimp [s] at hba ⊢
    omega
  unfold scalarDigits
  simp only [List.append_assoc]
  change IsCanonical (q + 4)
    (anchorHeadDigits r q ++ (s :: tail))
  apply isCanonical_append hhead
  · simpa [length_anchorHeadDigits] using htail
  · exact hcross

theorem scalarState_lt_capacity
    {r t q : ℕ} (ht : IsMaximalAnchorIndex r t) (hqt : q ≤ t) :
    scalarState r q (scalarResidual t q) < (r + 4).choose (q + 4) := by
  have hcanon := isCanonical_scalarDigits ht hqt
  have h64 := sixtyFour_mul_phaseWidth_le ht
  simp [phaseWidth] at h64
  have hlevel : q + 4 ≤ r + 3 := by omega
  have hall : ∀ d ∈ scalarDigits r q (scalarResidual t q), d < r + 3 := by
    intro d hd
    unfold scalarDigits at hd
    simp only [List.append_assoc] at hd
    change d ∈ anchorHeadDigits r q ++
      ((r - 2 * q + 1) :: canonicalDigits 2 (scalarResidual t q)) at hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨j, hj, rfl⟩ := mem_anchorHeadDigits
        (q := q) (by omega) hd
      omega
    · rcases List.mem_cons.mp hd with rfl | hd
      · omega
      · have hlt := canonicalDigits_all_lt (k := 2)
          (m := scalarResidual t q) (A := r - 2 * q + 1)
          (by omega) (scalarResidual_lt_special_choose_two ht hqt) d hd
        omega
  have hsmall : scalarState r q (scalarResidual t q) <
      (r + 3).choose (q + 4) := by
    unfold scalarState
    exact cascadeValue_lt_choose_of_all_lt hlevel hcanon hall
  exact hsmall.trans_le (Nat.choose_le_choose _ (by omega))

/-- The scalar recurrence with all semantic side conditions discharged. -/
theorem scalarState_step_auto
    {r t q : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hq : 1 ≤ q) (hqt : q ≤ t) :
    scalarState r (q - 1) (scalarResidual t (q - 1)) =
      r + canonicalShadow (q + 4)
        (scalarState r q (scalarResidual t q)) := by
  apply scalarState_step hq hqt
  · have h64 := sixtyFour_mul_phaseWidth_le ht
    simp [phaseWidth] at h64
    omega
  · exact isCanonical_scalarDigits ht hqt

end Erdos776.Uniform


/-!
# Assembly of the symbolic lower-window envelope

The individual phase, rising-tail, generalized-envelope, and scalar proofs
are stitched here into one capacity-bounded supersolution from the completed
anchor down to level four.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

theorem phase_extension_segment
    {r t j : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    HasEnvelopeSegment r
      (phaseBirth r t j - phaseExtensionCount r t j)
      (phaseBirth r t j)
      (phaseState r t j (phaseExtensionCount r t j))
      (phaseState r t j 0) := by
  apply hasEnvelopeSegment_of_descent
  · have hu := four_le_phaseTop_at_phase ht hj hjK
    unfold phaseBirth phaseExtensionCount
    split <;> omega
  · intro L hL
    exact phase_extension_valid_auto hr ht hj hjK hL
  · intro L hL
    exact (phaseState_lt_capacity hr ht hj hjK hL).le

theorem completed_anchor_entry_segment
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t) :
    HasEnvelopeSegment r (phaseBirth r t 1) (r - t - 1)
      (phaseState r t 1 0) (completedAnchorValue r t) := by
  let f : ℕ → ℕ := fun L =>
    if L = 0 then completedAnchorValue r t else phaseState r t 1 0
  have hseg : HasEnvelopeSegment r ((r - t - 1) - 1) (r - t - 1)
      (phaseState r t 1 0) (completedAnchorValue r t) := by
    apply hasEnvelopeSegment_of_descent (f := f)
    · have h64 := sixtyFour_mul_phaseWidth_le ht
      simp [phaseWidth] at h64
      omega
    · intro L hL
      have hL0 : L = 0 := by omega
      subst L
      simpa [f] using completedAnchor_to_phase_one ht
    · intro L hL
      have hcases : L = 0 ∨ L = 1 := by omega
      rcases hcases with rfl | rfl
      · simpa [f] using (completedAnchorValue_lt_capacity ht).le
      · have hcap := phaseState_lt_capacity hr ht
          (j := 1) (L := 0) (by omega)
          (show 1 ≤ phaseCount r t from (phaseCount_spec ht).1) (by omega)
        simpa [f, phaseBirth_one ht, show r - t - 1 - 1 = r - t - 2 by omega] using hcap.le
  simpa [phaseBirth_one ht, show r - t - 1 - 1 = r - t - 2 by omega] using hseg

theorem ordinary_harvest_segment
    {r t j : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j + 1 ≤ phaseCount r t) :
    HasEnvelopeSegment r (phaseBirth r t (j + 1))
      (phaseBirth r t j - phaseExtensionCount r t j)
      (phaseState r t (j + 1) 0)
      (phaseState r t j (phaseExtensionCount r t j)) := by
  let f : ℕ → ℕ := fun L => if L = 0 then
    phaseState r t j (phaseExtensionCount r t j)
    else phaseState r t (j + 1) 0
  have hjK' : j ≤ phaseCount r t := by omega
  have hseg := hasEnvelopeSegment_of_descent (r := r)
    (hi := phaseBirth r t j - phaseExtensionCount r t j)
    (len := 1) (f := f)
    (by
      have hu := four_le_phaseTop_at_phase ht hj hjK'
      unfold phaseBirth phaseExtensionCount
      split <;> omega)
    (by
      intro L hL
      have hL0 : L = 0 := by omega
      subst L
      simpa [f] using phase_harvest_valid_auto hr ht hj hjK)
    (by
      intro L hL
      have hcases : L = 0 ∨ L = 1 := by omega
      rcases hcases with rfl | rfl
      · simpa [f] using
          (phaseState_lt_capacity hr ht hj hjK' (L := phaseExtensionCount r t j)
            le_rfl).le
      · simpa [f, phaseBirth_succ ht hj hjK'] using
          (phaseState_lt_capacity hr ht (j := j + 1) (L := 0)
            (by omega) hjK (by omega)).le)
  simpa [f, phaseBirth_succ ht hj hjK'] using hseg

theorem ordinary_birth_to_anchor_segment
    {r t j : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t - 1) :
    HasEnvelopeSegment r (phaseBirth r t j) (r - t - 1)
      (phaseState r t j 0) (completedAnchorValue r t) := by
  induction j, hj using Nat.le_induction with
  | base => exact completed_anchor_entry_segment hr ht
  | succ j hj ih =>
      have hjK' : j ≤ phaseCount r t - 1 := by omega
      have hjCount : j ≤ phaseCount r t := by omega
      have hjNext : j + 1 ≤ phaseCount r t := by omega
      have hacc := ih hjK'
      have hphase := phase_extension_segment hr ht hj hjCount
      have hbirthLt : phaseBirth r t j < r - t - 1 := by
        have hb := phaseBirth_le_phaseBirth_one ht hj hjCount
        rw [phaseBirth_one ht] at hb
        have h64 := sixtyFour_mul_phaseWidth_le ht
        simp [phaseWidth] at h64
        omega
      have hext := hphase.stitch hacc (Nat.sub_le _ _) hbirthLt
      have hharvest := ordinary_harvest_segment hr ht hj hjNext
      exact hharvest.stitch hext
        (by rw [phaseBirth_succ ht hj hjCount]; omega)
        (lt_of_le_of_lt (Nat.sub_le _ _) hbirthLt)

theorem final_harvest_segment
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t) :
    let K := phaseCount r t
    let j := K - 1
    let p := phaseTop r t K - 1
    HasEnvelopeSegment r (risingLevel r t p)
      (phaseBirth r t j - phaseExtensionCount r t j)
      (risingState r t p)
      (phaseState r t j (phaseExtensionCount r t j)) := by
  dsimp only
  let K := phaseCount r t
  let j := K - 1
  let p := phaseTop r t K - 1
  have hK : 5 ≤ K := by dsimp [K]; exact five_le_phaseCount ht
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hjK : j ≤ K := by dsimp [j]; omega
  have hp2 : 2 ≤ p := by
    dsimp [p, K]
    exact risingEntryPosition_two_le ht
  have hpu : p < phaseTop r t K := by dsimp [p]; omega
  let f : ℕ → ℕ := fun L => if L = 0 then
    phaseState r t j (phaseExtensionCount r t j) else risingState r t p
  have hseg := hasEnvelopeSegment_of_descent (r := r)
    (hi := phaseBirth r t j - phaseExtensionCount r t j)
    (len := 1) (f := f)
    (by
      have hu := four_le_phaseTop_at_phase ht hj hjK
      unfold phaseBirth phaseExtensionCount
      split <;> omega)
    (by
      intro L hL
      have hL0 : L = 0 := by omega
      subst L
      simpa [f, K, j, p] using final_phase_harvest_to_rising hr ht)
    (by
      intro L hL
      have hcases : L = 0 ∨ L = 1 := by omega
      rcases hcases with rfl | rfl
      · simpa [f, K, j] using
          (phaseState_lt_capacity hr ht hj hjK
            (L := phaseExtensionCount r t j) le_rfl).le
      · have hcap := risingState_lt_capacity hr ht hp2 hpu
        have hlevel : risingLevel r t p =
            phaseBirth r t j - phaseExtensionCount r t j - 1 := by
          have hentry := risingEntryLevel ht
          have hsucc := phaseBirth_succ ht (j := K - 1) (by omega) (by omega)
          dsimp [K, j, p] at hentry hsucc ⊢
          rw [show phaseCount r t - 1 + 1 = phaseCount r t by omega] at hsucc
          omega
        simpa [f, hlevel] using hcap.le)
  have hlevel : risingLevel r t p =
      phaseBirth r t j - phaseExtensionCount r t j - 1 := by
    have hentry := risingEntryLevel ht
    have hsucc := phaseBirth_succ ht (j := K - 1) (by omega) (by omega)
    dsimp [K, j, p] at hentry hsucc ⊢
    rw [show phaseCount r t - 1 + 1 = phaseCount r t by omega] at hsucc
    omega
  change HasEnvelopeSegment r (risingLevel r t p)
    (phaseBirth r t j - phaseExtensionCount r t j)
    (risingState r t p)
    (phaseState r t j (phaseExtensionCount r t j))
  rw [hlevel]
  exact hseg

theorem rising_tail_segment
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t) :
    let p := phaseTop r t (phaseCount r t) - 1
    HasEnvelopeSegment r (risingLevel r t 2) (risingLevel r t p)
      (risingState r t 2) (risingState r t p) := by
  dsimp only
  let u := phaseTop r t (phaseCount r t)
  let p₀ := u - 1
  have hp2 : 2 ≤ p₀ := by
    dsimp [p₀, u]
    exact risingEntryPosition_two_le ht
  have hpU : p₀ < u := by dsimp [p₀]; omega
  have hseg := hasEnvelopeSegment_of_descent (r := r)
    (hi := risingLevel r t p₀) (len := p₀ - 2)
    (f := fun L => risingState r t (p₀ - L))
    (by unfold risingLevel; omega)
    (by
      intro L hL
      let p := p₀ - L
      have hp3 : 3 ≤ p := by dsimp [p]; omega
      have hpU' : p < u := by dsimp [p]; omega
      have hlevel : risingLevel r t p₀ - L = risingLevel r t p := by
        dsimp [p]
        unfold risingLevel
        omega
      have hnext : p₀ - (L + 1) = p - 1 := by
        dsimp [p]
        omega
      change r + canonicalShadow (risingLevel r t p₀ - L)
          (risingState r t (p₀ - L)) ≤
        risingState r t (p₀ - (L + 1))
      rw [hlevel, show p₀ - L = p by rfl, hnext]
      by_cases hp : p = 3
      · rw [hp]
        exact risingState_final_step hr ht
      · exact risingState_step hr ht (by omega) (by
          dsimp [u] at hpU' ⊢
          exact hpU'))
    (by
      intro L hL
      let p := p₀ - L
      have hp2' : 2 ≤ p := by dsimp [p]; omega
      have hpU' : p < u := by dsimp [p]; omega
      have hlevel : risingLevel r t p₀ - L = risingLevel r t p := by
        dsimp [p]
        unfold risingLevel
        omega
      change risingState r t (p₀ - L) ≤
        (r + 4).choose (risingLevel r t p₀ - L)
      rw [hlevel]
      exact (risingState_lt_capacity hr ht hp2' (by
        dsimp [u] at hpU' ⊢
        exact hpU')).le)
  change HasEnvelopeSegment r (risingLevel r t 2) (risingLevel r t p₀)
    (risingState r t 2) (risingState r t p₀)
  have hlo : risingLevel r t p₀ - (p₀ - 2) = risingLevel r t 2 := by
    unfold risingLevel
    omega
  have hpbot : p₀ - (p₀ - 2) = 2 := by omega
  change HasEnvelopeSegment r (risingLevel r t p₀ - (p₀ - 2))
    (risingLevel r t p₀)
    (risingState r t (p₀ - (p₀ - 2))) (risingState r t (p₀ - 0)) at hseg
  rw [hlo, hpbot, Nat.sub_zero] at hseg
  exact hseg

theorem generalized_envelope_segment
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t) :
    HasEnvelopeSegment r (t + 5) (t + phaseCount r t + 4)
      (generalizedEnvelopeState r t (t + 5))
      (generalizedEnvelopeState r t (t + phaseCount r t + 4)) := by
  let hi := t + phaseCount r t + 4
  let len := phaseCount r t - 1
  have hK : 5 ≤ phaseCount r t := five_le_phaseCount ht
  have hseg := hasEnvelopeSegment_of_descent (r := r) (hi := hi) (len := len)
    (f := fun L => generalizedEnvelopeState r t (hi - L))
    (by dsimp [hi, len]; omega)
    (by
      intro L hL
      let i := hi - L
      have hiLower : t + 6 ≤ i := by dsimp [i, hi, len] at *; omega
      have hiUpper : i ≤ t + phaseCount r t + 4 := by
        dsimp [i, hi]
        omega
      have hpred : hi - (L + 1) = i - 1 := by dsimp [i]; omega
      change r + canonicalShadow (hi - L)
          (generalizedEnvelopeState r t (hi - L)) ≤
        generalizedEnvelopeState r t (hi - (L + 1))
      rw [show hi - L = i by rfl, hpred]
      exact (generalizedEnvelope_step hr ht hiLower hiUpper).ge)
    (by
      intro L hL
      let i := hi - L
      have hiLower : t + 5 ≤ i := by dsimp [i, hi, len] at *; omega
      have hiUpper : i ≤ t + phaseCount r t + 4 := by
        dsimp [i, hi]
        omega
      change generalizedEnvelopeState r t i ≤ (r + 4).choose (hi - L)
      rw [show hi - L = i by rfl]
      exact (generalizedEnvelopeState_lt_capacity hr ht hiLower hiUpper).le)
  have hlo : hi - len = t + 5 := by dsimp [hi, len]; omega
  change HasEnvelopeSegment r (hi - len) hi
    (generalizedEnvelopeState r t (hi - len))
    (generalizedEnvelopeState r t (hi - 0)) at hseg
  rw [hlo, Nat.sub_zero] at hseg
  dsimp [hi] at hseg
  exact hseg

theorem envelope_collision_segment
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t) :
    HasEnvelopeSegment r (t + 4) (t + 5)
      (scalarState r t 0) (generalizedEnvelopeState r t (t + 5)) := by
  let f : ℕ → ℕ := fun L => if L = 0 then
    generalizedEnvelopeState r t (t + 5) else scalarState r t 0
  have hseg := hasEnvelopeSegment_of_descent (r := r) (hi := t + 5)
    (len := 1) (f := f)
    (by omega)
    (by
      intro L hL
      have hL0 : L = 0 := by omega
      subst L
      simpa [f] using (generalizedEnvelope_collision hr ht).ge)
    (by
      intro L hL
      have hcases : L = 0 ∨ L = 1 := by omega
      rcases hcases with rfl | rfl
      · simpa [f] using
          (generalizedEnvelopeState_lt_capacity hr ht (by omega)
            (show t + 5 ≤ t + phaseCount r t + 4 by
              have := five_le_phaseCount ht
              omega)).le
      · simpa [f] using (scalarState_lt_capacity ht (q := t) le_rfl).le)
  have hlo : t + 5 - 1 = t + 4 := by omega
  rw [hlo] at hseg
  exact hseg

theorem scalar_collapse_segment
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    HasEnvelopeSegment r 4 (t + 4)
      (finalFourState r (scalarResidual t 0)) (scalarState r t 0) := by
  have hseg := hasEnvelopeSegment_of_descent (r := r) (hi := t + 4) (len := t)
    (f := fun L => scalarState r (t - L) (scalarResidual t (t - L)))
    (by omega)
    (by
      intro L hL
      let q := t - L
      have hq : 1 ≤ q := by dsimp [q]; omega
      have hnext : t - (L + 1) = q - 1 := by dsimp [q]; omega
      have hlevel : t + 4 - L = q + 4 := by dsimp [q]; omega
      change r + canonicalShadow (t + 4 - L)
          (scalarState r (t - L) (scalarResidual t (t - L))) ≤
        scalarState r (t - (L + 1)) (scalarResidual t (t - (L + 1)))
      rw [hlevel, show t - L = q by rfl, hnext]
      exact (scalarState_step_auto ht hq (by dsimp [q]; omega)).ge)
    (by
      intro L hL
      let q := t - L
      have hlevel : t + 4 - L = q + 4 := by dsimp [q]; omega
      change scalarState r (t - L) (scalarResidual t (t - L)) ≤
        (r + 4).choose (t + 4 - L)
      rw [hlevel]
      exact (scalarState_lt_capacity ht (q := q) (by dsimp [q]; omega)).le)
  have hlo : t + 4 - t = 4 := by omega
  rw [hlo] at hseg
  simp only [Nat.sub_self, Nat.sub_zero, scalarResidual_top] at hseg
  rw [scalarState_bottom_eq_finalFour] at hseg
  exact hseg

end Erdos776.Uniform


/-!
# Assembly interface for the phase/envelope segment

All top anchors and the scalar bottom collapse are already proved.  This file
checks that the remaining Section 4--9 phase construction has exactly the
right endpoints and inequalities to imply `LowerWindowFits` and hence the
global Erdős threshold.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

/-- The level-three endpoint selected by the terminal scalar residual. -/
def finalThreeState (r t : ℕ) : ℕ :=
  if t = 1 then (r + 3).choose 3 + 1 else (r + 3).choose 3 + 3

/--
The assembly interface for Sections 4--10: a capacity-bounded supersolution
from the completed anchor down to `F₀(z₀)` at level four.
-/
def HasLowerWindowPhaseEnvelope (r t : ℕ) : Prop :=
  ∃ V : ℕ → ℕ,
    V (r - t - 1) = completedAnchorValue r t ∧
    V 4 = finalFourState r (scalarResidual t 0) ∧
    (∀ i, 4 ≤ i → i < r - t - 1 →
      r + canonicalShadow (i + 1) (V (i + 1)) ≤ V i) ∧
    ∀ i, 4 ≤ i → i ≤ r - t - 1 → V i ≤ (r + 4).choose i

/-- Sections 4--10, assembled into the exact lower-window obligation. -/
theorem hasLowerWindowPhaseEnvelope
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t) :
    HasLowerWindowPhaseEnvelope r t := by
  let K := phaseCount r t
  let j := K - 1
  let p := phaseTop r t K - 1
  let A := r - t - 1
  have hK : 5 ≤ K := by dsimp [K]; exact five_le_phaseCount ht
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hjLast : j ≤ phaseCount r t - 1 := by
    dsimp [j, K]
    exact le_rfl
  have hjCount : j ≤ phaseCount r t := by dsimp [j, K]; omega
  have hp2 : 2 ≤ p := by
    dsimp [p, K]
    exact risingEntryPosition_two_le ht
  have h64 := sixtyFour_mul_phaseWidth_le ht
  simp [phaseWidth] at h64
  have hbirthLt : phaseBirth r t j < A := by
    have hb := phaseBirth_le_phaseBirth_one ht hj hjCount
    rw [phaseBirth_one ht] at hb
    dsimp [A]
    omega
  have hendLt : phaseBirth r t j - phaseExtensionCount r t j < A :=
    lt_of_le_of_lt (Nat.sub_le _ _) hbirthLt
  have hfinalLevel : risingLevel r t p =
      phaseBirth r t j - phaseExtensionCount r t j - 1 := by
    have hentry := risingEntryLevel ht
    have hsucc := phaseBirth_succ ht (j := K - 1) (by omega) (by omega)
    dsimp [K, j, p] at hentry hsucc ⊢
    rw [show phaseCount r t - 1 + 1 = phaseCount r t by omega] at hsucc
    omega
  have hord := ordinary_birth_to_anchor_segment hr ht hj hjLast
  change HasEnvelopeSegment r (phaseBirth r t j) A
    (phaseState r t j 0) (completedAnchorValue r t) at hord
  have hphase := phase_extension_segment hr ht hj hjCount
  have hthroughPhase := hphase.stitch hord (Nat.sub_le _ _) hbirthLt
  have hfinal := final_harvest_segment hr ht
  change HasEnvelopeSegment r (risingLevel r t p)
    (phaseBirth r t j - phaseExtensionCount r t j)
    (risingState r t p)
    (phaseState r t j (phaseExtensionCount r t j)) at hfinal
  have hthroughFinal := hfinal.stitch hthroughPhase
    (by rw [hfinalLevel]; omega) hendLt
  have hrising := rising_tail_segment hr ht
  change HasEnvelopeSegment r (risingLevel r t 2) (risingLevel r t p)
    (risingState r t 2) (risingState r t p) at hrising
  have hrisingTopLt : risingLevel r t p < A := by
    rw [hfinalLevel]
    omega
  have hthroughRising := hrising.stitch hthroughFinal
    (by unfold risingLevel; omega) hrisingTopLt
  have henv0 := generalized_envelope_segment hr ht
  rw [generalizedEnvelope_top_eq_rising ht] at henv0
  have henv : HasEnvelopeSegment r (t + 5) (risingLevel r t 2)
      (generalizedEnvelopeState r t (t + 5)) (risingState r t 2) := by
    simpa [risingLevel, K] using henv0
  have henvTopLt : risingLevel r t 2 < A := by
    have : risingLevel r t 2 ≤ risingLevel r t p := by
      unfold risingLevel
      omega
    exact this.trans_lt hrisingTopLt
  have hthroughEnvelope := henv.stitch hthroughRising
    (by unfold risingLevel; omega) henvTopLt
  have hcollision := envelope_collision_segment hr ht
  have hcollisionTopLt : t + 5 < A := by
    have : t + 5 ≤ risingLevel r t 2 := by
      unfold risingLevel
      omega
    exact this.trans_lt henvTopLt
  have hthroughCollision := hcollision.stitch hthroughEnvelope
    (by omega) hcollisionTopLt
  have hscalar := scalar_collapse_segment ht
  have hscalarTopLt : t + 4 < A := by omega
  have hfull := hscalar.stitch hthroughCollision (by omega) hscalarTopLt
  rcases hfull with ⟨V, hV4, hVtop, hstep, hcap⟩
  exact ⟨V, hVtop, hV4, hstep, hcap⟩

theorem lowerWindowChain_le_phaseEnvelope
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hphase : HasLowerWindowPhaseEnvelope r t) :
    ∀ i, 4 ≤ i → i ≤ r - t - 1 →
      lowerWindowChain r i ≤ hphase.choose i := by
  intro i hi4 hii
  let V := hphase.choose
  have hVtop : V (r - t - 1) = completedAnchorValue r t :=
    hphase.choose_spec.1
  have hstart : lowerWindowChain r (r - t - 1) ≤ V (r - t - 1) := by
    rw [hVtop]
    exact lowerWindowChain_le_completedAnchor ht
  apply Erdos776.decreasingInduction'
      (P := fun k => lowerWindowChain r k ≤ V k)
      (m := i) (n := r - t - 1) ?_ hii
  · exact hstart
  · intro k hk hki ih
    have hk4 : 4 ≤ k := hi4.trans hki
    rw [lowerWindowChain_step r k (by omega),
      lowerWindowProfile_eq_of_le (by omega)]
    have hshadow := canonicalShadow_mono (k + 1) (by omega) ih
    exact (Nat.add_le_add_left hshadow r).trans
      (hphase.choose_spec.2.2.1 k hk4 (by omega))

theorem lowerWindowChain_three_le_final
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hphase : HasLowerWindowPhaseEnvelope r t) :
    lowerWindowChain r 3 ≤ finalThreeState r t := by
  let V := hphase.choose
  have hi4 : 4 ≤ r - t - 1 := by
    have hlower := anchorThreshold_lower t ht.1
    have hTr := ht.2.1
    have hsum : 4 + (t + 1) ≤ r := by omega
    rw [show r - t - 1 = r - (t + 1) by omega]
    exact Nat.le_sub_of_add_le hsum
  have hchain4 : lowerWindowChain r 4 ≤ V 4 :=
    lowerWindowChain_le_phaseEnvelope ht hphase 4 le_rfl hi4
  rw [lowerWindowChain_step r 3 (by omega),
    lowerWindowProfile_eq_of_le (by omega)]
  have hshadow := canonicalShadow_mono 4 (by omega) hchain4
  have hV4 : V 4 = finalFourState r (scalarResidual t 0) :=
    hphase.choose_spec.2.1
  rw [hV4] at hshadow
  exact (Nat.add_le_add_left hshadow r).trans_eq
    (by simpa [finalThreeState] using
      finalFourState_scalar_step (r := r) (t := t) (by omega) ht.1)

theorem finalThreeState_le_capacity
    {r t : ℕ} (hr : 6 ≤ r) :
    finalThreeState r t ≤ (r + 4).choose 3 := by
  have hp : (r + 4).choose 3 =
      (r + 3).choose 2 + (r + 3).choose 3 := by
    simpa only [Nat.succ_eq_add_one,
      show r + 3 + 1 = r + 4 by omega] using
        Nat.choose_succ_succ (r + 3) 2
  have hcap : 3 ≤ (r + 3).choose 2 := by
    have hmono := Nat.choose_le_choose 2 (show 3 ≤ r + 3 by omega)
    norm_num at hmono
    exact hmono
  unfold finalThreeState
  split <;> omega

theorem lowerWindowChain_two_le_capacity_of_phaseEnvelope
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hphase : HasLowerWindowPhaseEnvelope r t) :
    lowerWindowChain r 2 ≤ (r + 4).choose 2 := by
  have hthree := lowerWindowChain_three_le_final hr ht hphase
  rw [lowerWindowChain_step r 2 (by omega),
    lowerWindowProfile_eq_of_le (by omega)]
  have hshadow := canonicalShadow_mono 3 (by omega) hthree
  have hbottom := finalScalar_bottom (r := r) (t := t) (by omega) ht.1
  have hbottom' : r + canonicalShadow 3 (finalThreeState r t) =
      if t = 1 then (r + 4).choose 2 - 1 else (r + 4).choose 2 := by
    simpa [finalThreeState] using hbottom
  exact (Nat.add_le_add_left hshadow r).trans (by
    rw [hbottom']
    split <;> omega)

/-- The phase-envelope obligation implies the complete symbolic lower window. -/
theorem lowerWindowFits_of_phaseEnvelope
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hphase : HasLowerWindowPhaseEnvelope r t) :
    LowerWindowFits r := by
  intro i hi2 hir
  by_cases hitop : i = r + 2
  · subst i
    simp
  have hir' : i ≤ r + 1 := by omega
  by_cases hi2eq : i = 2
  · subst i
    exact lowerWindowChain_two_le_capacity_of_phaseEnvelope hr ht hphase
  by_cases hi3eq : i = 3
  · subst i
    exact (lowerWindowChain_three_le_final hr ht hphase).trans
      (finalThreeState_le_capacity (by omega))
  have hi4 : 4 ≤ i := by omega
  by_cases hiPhase : i ≤ r - t - 1
  · exact (lowerWindowChain_le_phaseEnvelope ht hphase i hi4 hiPhase).trans
      (hphase.choose_spec.2.2.2 i hi4 hiPhase)
  · have hiAnchor : r - t ≤ i := by omega
    exact lowerWindowChain_fit_anchor_segment ht.2.1 hiAnchor hir'

/-- A phase envelope implies the global threshold. -/
theorem isErdosThreshold_of_phaseEnvelope
    {r t : ℕ} (hr : 378 ≤ r) (ht : IsMaximalAnchorIndex r t)
    (hphase : HasLowerWindowPhaseEnvelope r t) :
    IsErdosThreshold r (2 * r + 5) := by
  exact isErdosThreshold_of_lowerWindowFits r (by omega)
    (lowerWindowFits_of_phaseEnvelope hr ht hphase)

/-- The symbolic lower-window capacities hold uniformly from `r=378` onward. -/
theorem lowerWindowFits_of_ge_378 (r : ℕ) (hr : 378 ≤ r) :
    LowerWindowFits r := by
  let t := maximalAnchorIndex r
  have ht : IsMaximalAnchorIndex r t := maximalAnchorIndex_spec r hr
  exact lowerWindowFits_of_phaseEnvelope hr ht
    (hasLowerWindowPhaseEnvelope hr ht)

/-- The full middle-profile threshold in the non-computational uniform range. -/
theorem fullMiddleProfileThreshold_of_ge_378 (r : ℕ) (hr : 378 ≤ r) :
    FullMiddleProfileThreshold r := by
  exact fullMiddleProfileThreshold_of_lowerWindowFits r (by omega)
    (lowerWindowFits_of_ge_378 r hr)

/-- The global Erdős threshold in the non-computational uniform range. -/
theorem isErdosThreshold_of_ge_378 (r : ℕ) (hr : 378 ≤ r) :
    IsErdosThreshold r (2 * r + 5) := by
  exact isErdosThreshold_of_lowerWindowFits r (by omega)
    (lowerWindowFits_of_ge_378 r hr)

end Erdos776.Uniform
