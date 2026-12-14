import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenTriples

/-!
# A disjoint dyadic subdivision for the ordered switch

SPDX-License-Identifier: Apache-2.0
The single-coordinate construction and its basic interval facts are adapted
from Goldbach-Proofs, Dyadic2kLitP3starUpperSieveGrh/Proof1.lean and
Proof2.lean, distributed under Apache-2.0. Uniqueness is stated here for
all integer points and the mesh is chosen for the moving target N.
-/

namespace ChenMass.Bins

open Finset

def dyadicBins (s k : ℕ) : Finset (ℕ × ℕ) := Finset.Ico s k ×ˢ Finset.range (2 ^ s)

def binStep (s : ℕ) (i : ℕ × ℕ) : ℕ := 2 ^ (i.1 - s)

def binStart (s : ℕ) (i : ℕ × ℕ) : ℕ := 2 ^ i.1 + i.2 * binStep s i

def binEnd (s : ℕ) (i : ℕ × ℕ) : ℕ := binStart s i + binStep s i - 1

theorem bin_bounds {s k : ℕ} {i : ℕ × ℕ} (hi : i ∈ dyadicBins s k) :
    2 ^ s ≤ binStart s i ∧ binStart s i ≤ binEnd s i ∧ binEnd s i < 2 ^ k := by
  have hji := Finset.mem_Ico.mp (Finset.mem_product.mp hi).1
  have hji' := Finset.mem_range.mp (Finset.mem_product.mp hi).2
  have hstep : 1 ≤ binStep s i := Nat.succ_le_of_lt (by unfold binStep; positivity)
  have hproduct : 2 ^ s * binStep s i = 2 ^ i.1 := by
    rw [binStep, ← pow_add, Nat.add_sub_of_le hji.1]
  refine ⟨(Nat.pow_le_pow_right (by decide) hji.1).trans (Nat.le_add_right ..), ?_, ?_⟩
  · unfold binEnd
    omega
  · have hprod := Nat.mul_le_mul_right (binStep s i) (Nat.succ_le_of_lt hji')
    rw [hproduct, Nat.succ_mul] at hprod
    have houter : (2 : ℕ) ^ (i.1 + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) hji.2
    rw [pow_succ, Nat.mul_two] at houter
    unfold binEnd binStart
    omega

theorem bin_exists {s k p : ℕ} (hs : 2 ^ s ≤ p) (hk : p < 2 ^ k) :
    ∃ i ∈ dyadicBins s k, binStart s i ≤ p ∧ p ≤ binEnd s i := by
  let j := Nat.log 2 p
  have hp : 0 < p := (by positivity : 0 < (2 : ℕ) ^ s).trans_le hs
  have hj₀ : s ≤ j := Nat.le_log_of_pow_le (by decide) hs
  have hja : 2 ^ j ≤ p := Nat.pow_log_le_self 2 hp.ne'
  have hjb : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hj₁ : j < k := by
    by_contra! hj
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide) hj).trans hja)) hk
  let m : ℕ := 2 ^ (j - s)
  have hm : 0 < m := by dsimp [m]; positivity
  let b := (p - 2 ^ j) / m
  have hproduct : 2 ^ s * m = 2 ^ j := by rw [show m = 2 ^ (j - s) from rfl, ← pow_add, Nat.add_sub_of_le hj₀]
  have hb : b < 2 ^ s := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    rw [hproduct]
    rw [pow_succ, Nat.mul_two] at hjb
    omega
  have hleft := Nat.div_mul_le_self (p - 2 ^ j) m
  have hright := Nat.lt_mul_div_succ (p - 2 ^ j) hm
  refine ⟨(j, b), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hj₀, hj₁⟩, Finset.mem_range.mpr hb⟩, ?_⟩
  change 2 ^ j + b * m ≤ p ∧ p ≤ 2 ^ j + b * m + m - 1
  change b * m ≤ p - 2 ^ j at hleft
  change p - 2 ^ j < m * (b + 1) at hright
  rw [Nat.mul_succ, Nat.mul_comm m b] at hright
  omega

theorem binEnd_le_mul {s : ℕ} {i : ℕ × ℕ} (hi : s ≤ i.1) {p : ℕ}
    (hp : binStart s i ≤ p) :
    (binEnd s i : ℝ) ≤ (1 + ((2 : ℝ) ^ s)⁻¹) * p := by
  have hproduct : 2 ^ s * binStep s i = 2 ^ i.1 := by
    rw [binStep, ← pow_add, Nat.add_sub_of_le hi]
  have hstart : 2 ^ i.1 ≤ p := (Nat.le_add_right ..).trans hp
  have hnum : (2 : ℝ) ^ s * (binStep s i : ℝ) ≤ p := by
    exact_mod_cast (show 2 ^ s * binStep s i ≤ p by rw [hproduct]; exact hstart)
  have hstep : (binStep s i : ℝ) ≤ ((2 : ℝ) ^ s)⁻¹ * p := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ s)).2 (by simpa [mul_comm] using hnum)
  have hend : binEnd s i ≤ p + binStep s i := by
    unfold binEnd
    omega
  have hreal : (binEnd s i : ℝ) ≤ (p : ℝ) + binStep s i := by exact_mod_cast hend
  linarith

private theorem before_bin {s k : ℕ} {i j : ℕ × ℕ}
    (hi : i ∈ dyadicBins s k) (hij : i.1 < j.1) : binEnd s i < binStart s j := by
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
  have hi' : i ∈ dyadicBins s (i.1 + 1) := Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi₁).1, by omega⟩, hi₂⟩
  exact (bin_bounds hi').2.2.trans_le ((Nat.pow_le_pow_right (by decide) hij).trans (Nat.le_add_right ..))

theorem eq_bin_of_mem {s k p : ℕ} {i j : ℕ × ℕ}
    (hi : i ∈ dyadicBins s k) (hj : j ∈ dyadicBins s k)
    (hpi : binStart s i ≤ p ∧ p ≤ binEnd s i)
    (hpj : binStart s j ≤ p ∧ p ≤ binEnd s j) : i = j := by
  obtain ⟨hil,hi₁⟩ := hpi
  obtain ⟨hjl,hj₁⟩ := hpj
  have hfst : i.1 = j.1 := by
    obtain h | h | h := lt_trichotomy i.1 j.1
    · exact (not_lt_of_ge (hjl.trans hi₁) (before_bin hi h)).elim
    · exact h
    · exact (not_lt_of_ge (hil.trans hj₁) (before_bin hj h)).elim
  have has (a b : ℕ × ℕ) (hab : a.1 = b.1) (hsnd : a.2 < b.2) : binEnd s a < binStart s b := by
    have hm := Nat.mul_le_mul_right (binStep s a) (Nat.succ_le_of_lt hsnd)
    rw [Nat.succ_mul] at hm
    have hstep : binStep s a = binStep s b := by simp [binStep, hab]
    have hpow : (2 : ℕ) ^ a.1 = 2 ^ b.1 := by rw [hab]
    rw [hstep] at hm
    have hbase : binStart s a + binStep s a ≤ binStart s b := by
      simp only [binStart, hstep, hpow]
      omega
    exact (Nat.sub_lt (by unfold binStart binStep; positivity) (by decide)).trans_le hbase
  refine Prod.ext hfst ?_
  obtain h | h | h := lt_trichotomy i.2 j.2
  · exact (not_lt_of_ge (hjl.trans hi₁) (has i j hfst h)).elim
  · exact h
  · exact (not_lt_of_ge (hil.trans hj₁) (has j i hfst.symm h)).elim

abbrev Index := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

def mesh (k : ℕ) : ℕ := 3 * (Nat.log 2 (k+1) + 1)

def denom (k : ℕ) : ℕ := (k+1)^3

def grid (k : ℕ) : Finset Index :=
  let B := dyadicBins (mesh k) k
  B ×ˢ B ×ˢ B

theorem denom_le_mesh (k : ℕ) : denom k ≤ 2 ^ mesh k := by
  rw [mesh, Nat.mul_comm, pow_mul, denom]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le _

theorem mesh_le (k : ℕ) : 2 ^ mesh k ≤ 8 * denom k := by
  rw [mesh, Nat.mul_comm, pow_mul, pow_succ (2:ℕ) (Nat.log 2 (k+1)), mul_pow, denom]
  have hu := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) 3
  rw [Nat.mul_comm 8]
  exact Nat.mul_le_mul_right _ hu

theorem grid_card (k : ℕ) : (grid k).card ≤ 512 * (k+1)^12 := by
  let B := dyadicBins (mesh k) k
  have hB : B.card ≤ (k+1) * (8 * (k+1)^3) := by
    unfold B dyadicBins
    rw [card_product, Nat.card_Ico, card_range]
    exact Nat.mul_le_mul (by omega) (mesh_le k)
  change (B ×ˢ B ×ˢ B).card ≤ _
  rw [card_product, card_product]
  exact (Nat.mul_le_mul hB (Nat.mul_le_mul hB hB)).trans_eq (by ring)

end ChenMass.Bins
