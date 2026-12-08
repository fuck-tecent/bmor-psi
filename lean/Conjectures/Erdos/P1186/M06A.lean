import Conjectures.Erdos.P1186.M03
import Conjectures.Erdos.P1186.M21
import Conjectures.Erdos.P1186.M22

/- M06A: PART 1 OF M06 SECOND-SLAB CERTIFICATE (3/10 <= M <= 2/5, SPLIT FOR POLICY V3.2 <= 128 KIB/FILE).
   UPSTREAM CREDITS, FULL APACHE-2.0, MIT, CC BY 4.0, AND NOTICES IN CONJECTURES/ERDOS/P1186.LEAN. -/

/- M06: R1.H1.R1.H3 SECOND-SLAB CERTIFICATE (3/10 <= M <= 2/5, PR #32508; ADAPTS DREADPIRATECHAN/ERDOS-1186 V1.0.0 CODE APACHE-2.0 & CERT_REGION3.JSON DATA CC BY 4.0, COPYRIGHT 2026 CHANDLER SNIVELY).
   ADAPTED FROM LEFTTOSOLVE2/OPEN-MATH-AGENTS (43b93376863504b013d32a228979b5b85199cabd), APACHE-2.0.
   UPSTREAM CREDITS, FULL APACHE-2.0, MIT, CC BY 4.0, AND NOTICES IN CONJECTURES.ERDOS.P1186. -/

section
namespace Erdos1186Port.Shared.Erdos1186G24NearCut
open Finset Erdos1186Port.Shared.Erdos1186G24Cut Erdos1186Port.Shared.Erdos1186Region2 Erdos1186Port.Shared.Erdos1186G24Profile
open Erdos1186Port.Shared.Erdos1186ProfilePrefix Erdos1186Port.Shared.Erdos1186GridBoundary Erdos1186Port.Shared.Erdos1186G24Energy

/-- Transfer a high-mass G24 box estimate to the exact discrete near-cut target. -/
theorem high_cut_of_box
    (box : ∀ y : ℕ → ℝ, (∀ i < 130, 0 ≤ y i ∧ y i ≤ 1) →
      (3/10 : ℝ) ≤ g24Mass y → g24Mass y ≤ (2/5 : ℝ) → 0 ≤ g24Objective y) :
    Erdos1186Port.R1H1R1.H3 := by
  refine ⟨110680, by norm_num, ?_⟩
  intro w hw d
  dsimp only
  intro hlo hhi
  let n := 1096*w
  let t := ((Icc 1 n).filter (fun x => d x = true)).card
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 1096) (show 0 < w from hw)
  have hloReal : 3 * (n : ℝ) ≤ 10 * (t : ℝ) := by exact_mod_cast hlo
  have hhiReal : 5 * (t : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hhi
  have hMass := density_mass w hw d
  have hMassLower : (3/10 : ℝ) ≤ g24Mass (density w d) := by
    rw [hMass]
    exact (le_div_iff₀ hn).2 (by linarith only [hloReal])
  have hMassUpper : g24Mass (density w d) ≤ (2/5 : ℝ) := by
    rw [hMass]
    exact (div_le_iff₀ hn).2 (by linarith only [hhiReal])
  have hObj := box (density w d) (fun _ hi => density_bounds w d hw hi) hMassLower hMassUpper
  have hTerm : 0 ≤ 2 * (n : ℝ)^2 * g24Objective (density w d) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hObj
  change (signedCutWeight w d : ℝ) ≤ 110680 * (n : ℝ)
  exact (le_add_of_nonneg_right hTerm).trans (transfer w hw d)

end Erdos1186Port.Shared.Erdos1186G24NearCut

end

section

/- Pure kernel decoders for the low-slab packed witness. -/

namespace Erdos1186Port.H3Low

/-- A signed row, with entries translated by half the base. -/
structure SignedRow where
  length : Nat
  width : Nat
  word : Nat

/-- Sorted stored column entries. A field contains a column byte and an unsigned value. -/
structure SparseRow where
  length : Nat
  width : Nat
  word : Nat

def digit (word width index : Nat) : Nat :=
  (word >>> (width*index)) &&& ((1 <<< width)-1)

def SignedRow.entry (row : SignedRow) (index : Nat) : Int :=
  if index < row.length then
    (digit row.word row.width index : Int) - (1 <<< (row.width-1) : Nat)
  else 0

private def findColumn (row : SparseRow) (column : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      let field := digit row.word (row.width+8) mid
      let found := field &&& 255
      if column = found then field >>> 8
      else if column < found then findColumn row column fuel lo mid
      else findColumn row column fuel (mid+1) hi
    else 0

def SparseRow.entry (row : SparseRow) (column : Nat) : Nat :=
  findColumn row column row.length 0 row.length

/-- Read a symmetric matrix from lower-triangular rows scaled by `scale`. -/
def lowerEntry (scale : Int) (rows : List SignedRow) (i j : Nat) : Int :=
  scale * ((rows[max i j]?.map fun row => row.entry (min i j)).getD 0)

theorem lowerEntry_comm (scale : Int) (rows : List SignedRow) (i j : Nat) :
    lowerEntry scale rows i j = lowerEntry scale rows j i := by
  simp only [lowerEntry, Nat.max_comm i j, Nat.min_comm i j]

end Erdos1186Port.H3Low

end

section

/- Reconstruct the box multipliers from prescribed symmetric quadratic coefficients. -/

namespace Erdos1186Port.H3Low

private def positivePart (a : ℤ) : ℤ := max a 0

private def negativePart (a : ℤ) : ℤ := max (-a) 0

private theorem positive_sub_negative (a : ℤ) : positivePart a - negativePart a = a := by
  rcases le_total a 0 with h | h
  · have hn : 0 ≤ -a := by omega
    simp [positivePart, negativePart, max_eq_right h, max_eq_left hn]
  · have hn : -a ≤ 0 := by omega
    simp [positivePart, negativePart, max_eq_left h, max_eq_right hn]

/-- One orientation of a negative pair. The certificate supplies its shorter
share and the direction which receives the complement. Clamping makes every
decoded hint valid for the prescribed pair total. -/
private def firstShare (total : ℤ) (hint : ℕ) (preferFirst : Bool) : ℤ :=
  let bound := negativePart total
  let share := min bound (hint : ℤ)
  if preferFirst then bound - share else share

private theorem firstShare_bounds (total : ℤ) (hint : ℕ) (preferFirst : Bool) :
    0 ≤ firstShare total hint preferFirst ∧ firstShare total hint preferFirst ≤ negativePart total := by
  have hb : 0 ≤ negativePart total := le_max_right _ _
  have hm : 0 ≤ min (negativePart total) (hint : ℤ) :=
    le_min hb (Int.natCast_nonneg _)
  have hu : min (negativePart total) (hint : ℤ) ≤ negativePart total := min_le_left _ _
  cases preferFirst <;> simp only [firstShare, Bool.false_eq_true, if_false, if_true] <;> omega

/-- The coefficient of `y i * y j` assigned directly to a nonnegative box term. -/
def yy (R : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i = j then positivePart (R i i)
  else if i < j then positivePart (R i j + R j i) else 0

/-- The coefficient of `y i * (1 - y j)`, directed by one hint per unordered pair. -/
def yo (R : ℕ → ℕ → ℤ) (hint : ℕ → ℕ → ℕ) (preferFirst : ℕ → ℕ → Bool) (i j : ℕ) : ℤ :=
  if i = j then negativePart (R i i)
  else if i < j then firstShare (R i j + R j i) (hint i j) (preferFirst i j)
  else negativePart (R j i + R i j) - firstShare (R j i + R i j) (hint j i) (preferFirst j i)

private def splitNeg (b h : ℕ) (p isSecond : Bool) : ℤ :=
  match h with
  | 0 => if isSecond != p then (b : ℤ) else 0
  | m + 1 =>
    let h' := m + 1
    match Nat.ble b h' with
    | true => if isSecond != p then 0 else (b : ℤ)
    | false => if isSecond != p then ((b - h' : ℕ) : ℤ) else (h' : ℤ)

def yoOfSum (diag : ℕ → ℤ) (pairSum : ℕ → ℕ → ℤ) (hint : ℕ → ℕ → ℕ)
    (preferFirst : ℕ → ℕ → Bool) (i j : ℕ) : ℤ :=
  if i = j then
    match diag i with
    | .ofNat _ => 0
    | .negSucc k => ((k + 1 : ℕ) : ℤ)
  else if i < j then
    match pairSum i j with
    | .ofNat _ => 0
    | .negSucc k => splitNeg (k + 1) (hint i j) (preferFirst i j) false
  else
    match pairSum j i with
    | .ofNat _ => 0
    | .negSucc k => splitNeg (k + 1) (hint j i) (preferFirst j i) true

private theorem splitNeg_false (k h : ℕ) (p : Bool) :
    splitNeg (k + 1) h p false = firstShare (Int.negSucc k) h p := by
  unfold splitNeg firstShare negativePart
  cases h with
  | zero => cases p <;> simp <;> omega
  | succ m =>
    simp only [Bool.false_bne]
    cases hb : Nat.ble (k + 1) (m + 1) <;>
      (have hle : (k + 1 ≤ m + 1) ↔ Nat.ble (k + 1) (m + 1) = true := by rw [Nat.ble_eq]) <;>
      cases p <;> simp [hb] at hle ⊢ <;> omega

private theorem splitNeg_true (k h : ℕ) (p : Bool) :
    splitNeg (k + 1) h p true = negativePart (Int.negSucc k) - firstShare (Int.negSucc k) h p := by
  unfold splitNeg firstShare negativePart
  cases h with
  | zero => cases p <;> simp <;> omega
  | succ m =>
    simp only [Bool.true_bne]
    cases hb : Nat.ble (k + 1) (m + 1) <;>
      (have hle : (k + 1 ≤ m + 1) ↔ Nat.ble (k + 1) (m + 1) = true := by rw [Nat.ble_eq]) <;>
      cases p <;> simp [hb] at hle ⊢ <;> omega

theorem yoOfSum_eq_yo (R : ℕ → ℕ → ℤ) (diag : ℕ → ℤ) (pairSum : ℕ → ℕ → ℤ)
    (hint : ℕ → ℕ → ℕ) (preferFirst : ℕ → ℕ → Bool)
    (hd : ∀ i, diag i = R i i) (hs : ∀ i j, pairSum i j = R i j + R j i) (i j : ℕ) :
    yoOfSum diag pairSum hint preferFirst i j = yo R hint preferFirst i j := by
  unfold yoOfSum yo
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, hd, negativePart]
    cases R i i with
    | ofNat n => simp
    | negSucc k => simp [Int.negSucc_eq]; omega
  · simp only [hij, ite_false]
    by_cases hlt : i < j
    · simp only [hlt, ite_true, hs]
      cases R i j + R j i with
      | ofNat n => unfold firstShare negativePart; cases preferFirst i j <;> simp <;> omega
      | negSucc k => exact splitNeg_false k (hint i j) (preferFirst i j)
    · simp only [hlt, ite_false, hs]
      cases R j i + R i j with
      | ofNat n => unfold firstShare negativePart; cases preferFirst j i <;> simp <;> omega
      | negSucc k => exact splitNeg_true k (hint j i) (preferFirst j i)

theorem yy_nonneg (R : ℕ → ℕ → ℤ) (i j : ℕ) : 0 ≤ yy R i j := by
  unfold yy
  split
  · exact le_max_right _ _
  · split
    · exact le_max_right _ _
    · exact le_rfl

theorem yo_nonneg (R : ℕ → ℕ → ℤ) (hint : ℕ → ℕ → ℕ) (preferFirst : ℕ → ℕ → Bool)
    (i j : ℕ) : 0 ≤ yo R hint preferFirst i j := by
  unfold yo
  split
  · exact le_max_right _ _
  · split
    · exact (firstShare_bounds _ _ _).1
    · exact sub_nonneg.mpr (firstShare_bounds _ _ _).2

private theorem coefficient_lt (R : ℕ → ℕ → ℤ) (hint : ℕ → ℕ → ℕ)
    (preferFirst : ℕ → ℕ → Bool) {i j : ℕ} (h : i < j) :
    (yy R i j - yo R hint preferFirst i j) + (yy R j i - yo R hint preferFirst j i) =
      R i j + R j i := by
  simp only [yy, yo, if_neg h.ne, if_neg h.ne.symm, if_pos h, if_neg (Nat.not_lt.mpr h.le)]
  have hc := positive_sub_negative (R i j + R j i)
  omega

/-- The directed coefficients realize the quadratic part by construction. -/
theorem coefficient_symmetric (R : ℕ → ℕ → ℤ) (hint : ℕ → ℕ → ℕ)
    (preferFirst : ℕ → ℕ → Bool) (i j : ℕ) :
    (yy R i j - yo R hint preferFirst i j) + (yy R j i - yo R hint preferFirst j i) =
      R i j + R j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact coefficient_lt R hint preferFirst h
  · simp [yy, yo, positive_sub_negative]
  · rw [add_comm (yy R i j - yo R hint preferFirst i j), add_comm (R i j)]
    exact coefficient_lt R hint preferFirst h

end Erdos1186Port.H3Low

end

section

/-
An integer Gram witness and exact row dominance imply nonnegativity over the reals.

This is a finite-set version of the certificate principle used by Chandler Snively
in `erdos-1186` v1.0.0, `P1186Cert128Lib.psd_of_dom` and `P1186M2CertLib.Cert.psd`.
-/

namespace Erdos1186Port.H3PSD

open Finset
open scoped BigOperators

variable {ι κ : Type*}

def quadratic (V : Finset ι) (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ V, ∑ j ∈ V, A i j * x i * x j

private theorem rowTerm_ge {a u v : ℝ} :
    0 ≤ 2 * a * u * v + |a| * (u ^ 2 + v ^ 2) := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
    have heq : 2 * a * u * v + a * (u ^ 2 + v ^ 2) = a * (u + v)^2 := by ring
    rw [heq]
    exact mul_nonneg ha (sq_nonneg _)
  · rw [abs_of_neg (lt_of_not_ge ha)]
    have heq : 2 * a * u * v + (-a) * (u ^ 2 + v ^ 2) = (-a) * (u - v)^2 := by ring
    rw [heq]
    exact mul_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge ha))) (sq_nonneg _)

theorem quadratic_nonneg_of_dominance (V : Finset ι) (E : ι → ι → ℝ)
    (hsym : ∀ i ∈ V, ∀ j ∈ V, E i j = E j i)
    (hdom : ∀ i ∈ V, (∑ j ∈ V, |E i j|) ≤ 2 * E i i) (x : ι → ℝ) :
    0 ≤ quadratic V E x := by
  classical
  have hdiag (i) (hi : i ∈ V) : 0 ≤ E i i := by
    have hn : 0 ≤ ∑ j ∈ V, |E i j| := sum_nonneg (fun j _ => abs_nonneg _)
    exact nonneg_of_mul_nonneg_right (hn.trans (hdom i hi)) zero_lt_two
  have hpoint (i) (hi : i ∈ V) (j) :
      (if i = j then 4 * E i i * (x i)^2 else 0) ≤
        2 * (E i j * x i * x j) + (|E i j| * (x i)^2 + |E i j| * (x j)^2) := by
    by_cases h : i = j
    · subst j
      simp only [if_true, abs_of_nonneg (hdiag i hi)]
      exact le_of_eq (by ring)
    · rw [if_neg h]
      have h := rowTerm_ge (a := E i j) (u := x i) (v := x j)
      have heq : 2 * E i j * x i * x j = 2 * (E i j * x i * x j) := by ring
      rw [heq, mul_add] at h
      exact h
  have hsum : (∑ i ∈ V, ∑ j ∈ V, if i = j then 4 * E i i * (x i)^2 else 0) ≤
      ∑ i ∈ V, ∑ j ∈ V,
        (2 * (E i j * x i * x j) + (|E i j| * (x i)^2 + |E i j| * (x j)^2)) :=
    sum_le_sum (fun i hi => sum_le_sum (fun j _ => hpoint i hi j))
  have hleft : (∑ i ∈ V, ∑ j ∈ V, if i = j then 4 * E i i * (x i)^2 else 0) =
      ∑ i ∈ V, 4 * E i i * (x i)^2 := by
    apply sum_congr rfl
    intro i hi
    simp [hi]
  have hright : (∑ i ∈ V, ∑ j ∈ V, |E i j| * (x j)^2) =
      ∑ i ∈ V, ∑ j ∈ V, |E i j| * (x i)^2 := by
    rw [sum_comm]
    exact sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => by rw [hsym i hi j hj]))
  have hmass : (∑ i ∈ V, ∑ j ∈ V, |E i j| * (x i)^2) ≤
      ∑ i ∈ V, 2 * E i i * (x i)^2 := by
    simp_rw [← sum_mul]
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hdom i hi) (sq_nonneg _))
  rw [hleft] at hsum
  simp_rw [sum_add_distrib, ← mul_sum] at hsum
  rw [hright] at hsum
  have hfactor : (∑ i ∈ V, 4 * E i i * (x i)^2) = 2 * ∑ i ∈ V, 2 * E i i * (x i)^2 := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  rw [hfactor] at hsum
  unfold quadratic
  apply nonneg_of_mul_nonneg_right _ zero_lt_two
  have ht := hsum.trans (add_le_add_right (add_le_add hmass hmass) _)
  let U := ∑ i ∈ V, ∑ j ∈ V, E i j * x i * x j
  let B := ∑ i ∈ V, 2 * E i i * (x i)^2
  have ht' : 0 ≤ 2 * U + (B + B) - 2 * B := sub_nonneg.mpr ht
  change 0 ≤ 2 * U
  rwa [← two_mul, add_sub_cancel_right] at ht'

theorem quadratic_gram (V : Finset ι) (K : Finset κ) (C : ι → κ → ℝ) (x : ι → ℝ) :
    quadratic V (fun i j => ∑ k ∈ K, C i k * C j k) x =
      ∑ k ∈ K, (∑ i ∈ V, C i k * x i)^2 := by
  unfold quadratic
  calc
    _ = ∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ K, (C i k * x i) * (C j k * x j) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp_rw [sum_mul]
      exact sum_congr rfl (fun k _ => by ring)
    _ = ∑ i ∈ V, ∑ k ∈ K, ∑ j ∈ V, (C i k * x i) * (C j k * x j) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = ∑ k ∈ K, ∑ i ∈ V, ∑ j ∈ V, (C i k * x i) * (C j k * x j) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k _
      simp_rw [← mul_sum]
      rw [← sum_mul, pow_two]

def intResidual (K : Finset κ) (S : ℤ) (N : ι → ι → ℤ) (C : ι → κ → ℤ) (i j : ι) : ℤ :=
  S * N i j - ∑ k ∈ K, C i k * C j k

theorem intQuadratic_nonneg (V : Finset ι) (K : Finset κ) (S : ℤ) (hS : 0 < S)
    (N : ι → ι → ℤ) (C : ι → κ → ℤ)
    (hN : ∀ i ∈ V, ∀ j ∈ V, N i j = N j i)
    (hdom : ∀ i ∈ V, (∑ j ∈ V, |intResidual K S N C i j|) ≤ 2 * intResidual K S N C i i)
    (x : ι → ℝ) : 0 ≤ quadratic V (fun i j => (N i j : ℝ)) x := by
  let E := intResidual K S N C
  have hE : ∀ i ∈ V, ∀ j ∈ V, (E i j : ℝ) = E j i := by
    intro i hi j hj
    congr 1
    dsimp [E, intResidual]
    rw [hN i hi j hj]
    congr 1
    exact sum_congr rfl (fun k _ => mul_comm _ _)
  have hR (i) (hi : i ∈ V) : (∑ j ∈ V, |(E i j : ℝ)|) ≤ 2 * E i i := by
    exact_mod_cast hdom i hi
  have hPSD := quadratic_nonneg_of_dominance V (fun i j => (E i j : ℝ)) hE hR x
  have hG : 0 ≤ quadratic V (fun i j => ∑ k ∈ K, (C i k : ℝ) * C j k) x := by
    rw [quadratic_gram]
    exact sum_nonneg (fun k _ => sq_nonneg _)
  have hsplit : (S : ℝ) * quadratic V (fun i j => (N i j : ℝ)) x =
      quadratic V (fun i j => (E i j : ℝ)) x +
        quadratic V (fun i j => ∑ k ∈ K, (C i k : ℝ) * C j k) x := by
    simp only [quadratic, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [E, intResidual]
    push_cast
    ring
  exact nonneg_of_mul_nonneg_right (hsplit.symm ▸ add_nonneg hPSD hG)
    (show (0 : ℝ) < S by exact_mod_cast hS)

theorem scaledQuadratic_nonneg (V : Finset ι) (K : Finset κ) (S : ℤ) (hS : 0 < S)
    (N : ι → ι → ℤ) (C : ι → κ → ℤ)
    (hN : ∀ i ∈ V, ∀ j ∈ V, N i j = N j i)
    (hdom : ∀ i ∈ V, (∑ j ∈ V, |intResidual K S N C i j|) ≤ 2 * intResidual K S N C i i)
    (A : ι → ι → ℝ) (D : ℝ) (hD : 0 < D)
    (hscale : ∀ i ∈ V, ∀ j ∈ V, (N i j : ℝ) = D * A i j) (x : ι → ℝ) :
    0 ≤ quadratic V A x := by
  have h := intQuadratic_nonneg V K S hS N C hN hdom x
  have heq : D * quadratic V A x = quadratic V (fun i j => (N i j : ℝ)) x := by
    unfold quadratic
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    change D * (A i j * x i * x j) = (N i j : ℝ) * x i * x j
    rw [hscale i hi j hj]
    ring
  exact nonneg_of_mul_nonneg_right (heq.symm ▸ h) hD

end Erdos1186Port.H3PSD

end

section

/-
Copyright 2026 Chandler Snively.
Released under the Apache License, Version 2.0. See LICENSE-Apache-2.0
and UPSTREAM-NOTICE in this audit directory.

Adapted from dreadpiratechan/erdos-1186 v1.0.0,
commit 0b0155ead09841892690b9f9c469d1ff0edaff4c.
Sources: lean/Erdos/Proofs/P1186ExCertLib.lean and P1186ExCertAlg.lean.
The underlying certificate argument is due to Carlos Toledo.
The general polynomial and affine-form declarations are extracted into a
separate namespace with narrower dependencies.
-/

namespace Erdos1186Port.H3Forms

open Finset
open scoped BigOperators


/- ### Quadratic polynomials in `n` variables with integer coefficients -/

/-- `c0 + Σ l_i y_i + Σ_{ij} q_ij y_i y_j`. -/
noncomputable def evq (n : ℕ) (c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) : ℝ :=
  (c0 : ℝ) + ∑ i ∈ range n, (l i : ℝ) * y i + ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)

theorem evq_add (n : ℕ) (c0 c0' : ℤ) (l l' : ℕ → ℤ) (q q' : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    evq n (c0 + c0') (fun i => l i + l' i) (fun i j => q i j + q' i j) y
      = evq n c0 l q y + evq n c0' l' q' y := by
  unfold evq
  push_cast
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem evq_neg (n : ℕ) (c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    evq n (-c0) (fun i => -l i) (fun i j => -q i j) y = -evq n c0 l q y := by
  unfold evq
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem evq_smul (n : ℕ) (u c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    (u : ℝ) * evq n c0 l q y = evq n (u * c0) (fun i => u * l i) (fun i j => u * q i j) y := by
  unfold evq
  have h1 : (u : ℝ) * ∑ i ∈ range n, (l i : ℝ) * y i = ∑ i ∈ range n, ((u * l i : ℤ) : ℝ) * y i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have h2 : (u : ℝ) * ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, ((u * q i j : ℤ) : ℝ) * (y i * y j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [mul_add, mul_add, h1, h2]
  push_cast
  ring

/-- The quadratic part only sees `q i j + q j i`. -/
theorem sum_sym (n : ℕ) (q q' : ℕ → ℕ → ℤ) (y : ℕ → ℝ)
    (hq : ∀ i < n, ∀ j < n, q i j + q j i = q' i j + q' j i) :
    ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, (q' i j : ℝ) * (y i * y j) := by
  have e1 : ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, (q j i : ℝ) * (y i * y j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have e2 : ∑ i ∈ range n, ∑ j ∈ range n, (q' i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, (q' j i : ℝ) * (y i * y j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have e3 : ∑ i ∈ range n, ∑ j ∈ range n, ((q i j : ℝ) + (q j i : ℝ)) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, ((q' i j : ℝ) + (q' j i : ℝ)) * (y i * y j) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have := hq i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    have : ((q i j : ℝ) + (q j i : ℝ)) = ((q' i j : ℝ) + (q' j i : ℝ)) := by exact_mod_cast this
    rw [this]
  simp only [add_mul, Finset.sum_add_distrib] at e3
  linarith

theorem evq_congr (n : ℕ) (c0 c0' : ℤ) (l l' : ℕ → ℤ) (q q' : ℕ → ℕ → ℤ) (y : ℕ → ℝ)
    (h0 : c0 = c0') (hl : ∀ i < n, l i = l' i) (hq : ∀ i < n, ∀ j < n, q i j + q j i = q' i j + q' j i) :
    evq n c0 l q y = evq n c0' l' q' y := by
  unfold evq
  rw [h0, sum_sym n q q' y hq]
  have : ∑ i ∈ range n, (l i : ℝ) * y i = ∑ i ∈ range n, (l' i : ℝ) * y i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hl i (Finset.mem_range.mp hi)]
  rw [this]

/- ### Affine functions and the double-sum expansion -/

/-- `c + Σ_k e_k y_k`. -/
noncomputable def afn (n : ℕ) (c : ℤ) (e : ℕ → ℤ) (y : ℕ → ℝ) : ℝ := (c : ℝ) + ∑ k ∈ range n, (e k : ℝ) * y k

theorem afn_mul (n : ℕ) (c d : ℤ) (e f : ℕ → ℤ) (y : ℕ → ℝ) :
    afn n c e y * afn n d f y = evq n (c * d) (fun i => c * f i + d * e i) (fun i j => e i * f j) y := by
  unfold afn evq
  have h1 : ∑ i ∈ range n, (((c * f i + d * e i : ℤ) : ℝ)) * y i
      = (c : ℝ) * ∑ i ∈ range n, (f i : ℝ) * y i + (d : ℝ) * ∑ i ∈ range n, (e i : ℝ) * y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have h2 : (∑ i ∈ range n, (e i : ℝ) * y i) * ∑ j ∈ range n, (f j : ℝ) * y j
      = ∑ i ∈ range n, ∑ j ∈ range n, ((e i * f j : ℤ) : ℝ) * (y i * y j) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [h1, ← h2]
  push_cast
  ring

theorem sum2_aff (n : ℕ) (u t u' t' : ℤ) (C : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, (C i j : ℝ) * (((u : ℝ) + t * y i) * ((u' : ℝ) + t' * y j))
      = evq n (u * u' * ∑ i ∈ range n, ∑ j ∈ range n, C i j)
          (fun a => u * t' * (∑ i ∈ range n, C i a) + t * u' * (∑ j ∈ range n, C a j))
          (fun i j => t * t' * C i j) y := by
  unfold evq
  have key : ∀ i j, (C i j : ℝ) * (((u : ℝ) + t * y i) * ((u' : ℝ) + t' * y j))
      = ((u * u' : ℤ) : ℝ) * (C i j : ℝ) + ((u * t' : ℤ) : ℝ) * (C i j : ℝ) * y j
        + ((t * u' : ℤ) : ℝ) * (C i j : ℝ) * y i + ((t * t' * C i j : ℤ) : ℝ) * (y i * y j) := by
    intro i j
    push_cast
    ring
  simp only [key, Finset.sum_add_distrib]
  have e1 : ∑ i ∈ range n, ∑ j ∈ range n, ((u * u' : ℤ) : ℝ) * (C i j : ℝ)
      = ((u * u' * ∑ i ∈ range n, ∑ j ∈ range n, C i j : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have e2 : ∑ i ∈ range n, ∑ j ∈ range n, ((u * t' : ℤ) : ℝ) * (C i j : ℝ) * y j
      = ∑ a ∈ range n, ((u * t' * ∑ i ∈ range n, C i a : ℤ) : ℝ) * y a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  have e3 : ∑ i ∈ range n, ∑ j ∈ range n, ((t * u' : ℤ) : ℝ) * (C i j : ℝ) * y i
      = ∑ a ∈ range n, ((t * u' * ∑ j ∈ range n, C a j : ℤ) : ℝ) * y a := by
    apply Finset.sum_congr rfl
    intro a _
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [e1, e2, e3]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/- ### The form side -/

/-- The form tables (already multiplied by the common factor), and the integer data of `R·m`, `R·lo`, `R·hi`. -/
structure FD where
  n : ℕ
  Yv : ℕ → ℤ
  Ov : ℕ → ℤ
  A1 : ℕ → ℤ
  A2 : ℕ → ℤ
  A3 : ℕ → ℤ
  A4 : ℕ → ℤ
  YY : ℕ → ℕ → ℤ
  OO : ℕ → ℕ → ℤ
  YO : ℕ → ℕ → ℤ
  pp : ℤ
  rr : ℤ
  ss : ℤ
  om : ℕ → ℤ
  Lo : ℤ
  Hi : ℤ

/-- `R = 20 · 1096`, `U = R²`. -/
def Rr : ℤ := 21920
def Uu : ℤ := 21920 * 21920

namespace FD

/-- The nonnegative combination of atom products (atoms `y_i`, `1 - y_i`, `m - lo`, `hi - m`). -/
noncomputable def FSr (d : FD) (m lo hi : ℝ) (y : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range d.n, ((d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i)))
  + ((d.pp : ℝ) * (m - lo) + (d.rr : ℝ) * (hi - m))
  + ∑ i ∈ range d.n, ∑ j ∈ range d.n, ((d.YY i j : ℝ) * (y i * y j)
      + (d.OO i j : ℝ) * ((1 - y i) * (1 - y j)) + (d.YO i j : ℝ) * (y i * (1 - y j)))
  + ∑ i ∈ range d.n, ((d.A1 i : ℝ) * (y i * (m - lo)) + (d.A2 i : ℝ) * ((1 - y i) * (m - lo))
      + (d.A3 i : ℝ) * (y i * (hi - m)) + (d.A4 i : ℝ) * ((1 - y i) * (hi - m)))
  + (d.ss : ℝ) * ((m - lo) * (hi - m))

/-- all multipliers are `≥ 0`. -/
structure Nonneg (d : FD) : Prop where
  Yv : ∀ i < d.n, 0 ≤ d.Yv i
  Ov : ∀ i < d.n, 0 ≤ d.Ov i
  A1 : ∀ i < d.n, 0 ≤ d.A1 i
  A2 : ∀ i < d.n, 0 ≤ d.A2 i
  A3 : ∀ i < d.n, 0 ≤ d.A3 i
  A4 : ∀ i < d.n, 0 ≤ d.A4 i
  YY : ∀ i < d.n, ∀ j < d.n, 0 ≤ d.YY i j
  OO : ∀ i < d.n, ∀ j < d.n, 0 ≤ d.OO i j
  YO : ∀ i < d.n, ∀ j < d.n, 0 ≤ d.YO i j
  pp : 0 ≤ d.pp
  rr : 0 ≤ d.rr
  ss : 0 ≤ d.ss

theorem FSr_nonneg (d : FD) (h : d.Nonneg) (m lo hi : ℝ) (y : ℕ → ℝ) (hy : ∀ i < d.n, 0 ≤ y i ∧ y i ≤ 1)
    (hl : lo ≤ m) (hh : m ≤ hi) : 0 ≤ d.FSr m lo hi y := by
  have ml : 0 ≤ m - lo := by linarith
  have hm : 0 ≤ hi - m := by linarith
  have c : ∀ z : ℤ, 0 ≤ z → (0 : ℝ) ≤ (z : ℝ) := fun z hz => by exact_mod_cast hz
  unfold FSr
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · refine Finset.sum_nonneg fun i hi' => ?_
    have hi'' := Finset.mem_range.mp hi'
    obtain ⟨h0, h1⟩ := hy i hi''
    exact add_nonneg (mul_nonneg (c _ (h.Yv i hi'')) h0) (mul_nonneg (c _ (h.Ov i hi'')) (by linarith))
  · exact add_nonneg (mul_nonneg (c _ h.pp) ml) (mul_nonneg (c _ h.rr) hm)
  · refine Finset.sum_nonneg fun i hi' => Finset.sum_nonneg fun j hj' => ?_
    have hi'' := Finset.mem_range.mp hi'
    have hj'' := Finset.mem_range.mp hj'
    obtain ⟨a0, a1⟩ := hy i hi''
    obtain ⟨b0, b1⟩ := hy j hj''
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (c _ (h.YY i hi'' j hj'')) (mul_nonneg a0 b0)
    · exact mul_nonneg (c _ (h.OO i hi'' j hj'')) (mul_nonneg (by linarith) (by linarith))
    · exact mul_nonneg (c _ (h.YO i hi'' j hj'')) (mul_nonneg a0 (by linarith))
  · refine Finset.sum_nonneg fun i hi' => ?_
    have hi'' := Finset.mem_range.mp hi'
    obtain ⟨a0, a1⟩ := hy i hi''
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact mul_nonneg (c _ (h.A1 i hi'')) (mul_nonneg a0 ml)
    · exact mul_nonneg (c _ (h.A2 i hi'')) (mul_nonneg (by linarith) ml)
    · exact mul_nonneg (c _ (h.A3 i hi'')) (mul_nonneg a0 hm)
    · exact mul_nonneg (c _ (h.A4 i hi'')) (mul_nonneg (by linarith) hm)
  · exact mul_nonneg (c _ h.ss) (mul_nonneg ml hm)

/- #### The integer coefficients of `U · FSr` -/

def u1 (d : FD) (i : ℕ) : ℤ := d.A1 i - d.A2 i
def u2 (d : FD) (i : ℕ) : ℤ := d.A3 i - d.A4 i
def u10 (d : FD) : ℤ := (∑ i ∈ range d.n, d.A2 i) + d.pp
def u20 (d : FD) : ℤ := (∑ i ∈ range d.n, d.A4 i) + d.rr

def cF (d : FD) : ℤ :=
  Uu * ((∑ i ∈ range d.n, d.Ov i) + ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.OO i j)
    + Rr * (-d.Lo * d.u10 + d.Hi * d.u20) - d.ss * d.Lo * d.Hi

def lF (d : FD) (a : ℕ) : ℤ :=
  Uu * (d.Yv a - d.Ov a - (∑ j ∈ range d.n, d.OO a j) - (∑ i ∈ range d.n, d.OO i a) + ∑ j ∈ range d.n, d.YO a j)
    + Rr * (d.om a * d.u10 - d.Lo * d.u1 a - d.om a * d.u20 + d.Hi * d.u2 a)
    + d.ss * d.om a * (d.Lo + d.Hi)

def qF (d : FD) (i j : ℕ) : ℤ :=
  Uu * (d.YY i j + d.OO i j - d.YO i j) + Rr * d.om j * (d.u1 i - d.u2 i) - d.ss * d.om i * d.om j

theorem evq_zero (n : ℕ) (y : ℕ → ℝ) : evq n 0 (fun _ => 0) (fun _ _ => 0) y = 0 := by
  simp [evq]

theorem evq_afn (n : ℕ) (c : ℤ) (e : ℕ → ℤ) (y : ℕ → ℝ) :
    afn n c e y = evq n c e (fun _ _ => 0) y := by
  simp [afn, evq]

/-- `U · FSr = evq cF lF qF`, where `R m = Σ om y`, `R lo = Lo`, `R hi = Hi`. -/
theorem FSr_evq (d : FD) (m lo hi : ℝ) (y : ℕ → ℝ)
    (hm : (Rr : ℝ) * m = ∑ k ∈ range d.n, (d.om k : ℝ) * y k)
    (hlo : (Rr : ℝ) * lo = d.Lo) (hhi : (Rr : ℝ) * hi = d.Hi) :
    (Uu : ℝ) * d.FSr m lo hi y = evq d.n d.cF d.lF d.qF y := by
  have hUR : (Uu : ℝ) = (Rr : ℝ) * (Rr : ℝ) := by norm_num [Uu, Rr]
  have hml : (Rr : ℝ) * (m - lo) = afn d.n (-d.Lo) d.om y := by
    unfold afn
    push_cast
    rw [mul_sub, hm, hlo]
    ring
  have hhm : (Rr : ℝ) * (hi - m) = afn d.n d.Hi (fun k => - d.om k) y := by
    unfold afn
    push_cast
    rw [mul_sub, hm, hhi]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  -- the four groups
  have g1 : ∑ i ∈ range d.n, ((d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i))
      = evq d.n (∑ i ∈ range d.n, d.Ov i) (fun a => d.Yv a - d.Ov a) (fun _ _ => 0) y := by
    unfold evq
    simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have : ∀ i, (d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i)
        = (d.Ov i : ℝ) + ((d.Yv i - d.Ov i : ℤ) : ℝ) * y i := by
      intro i
      push_cast
      ring
    simp only [this, Finset.sum_add_distrib]
    push_cast
    rfl
  have hGml : afn d.n d.u10 d.u1 y
      = (d.pp : ℝ) + ∑ i ∈ range d.n, ((d.A1 i : ℝ) * y i + (d.A2 i : ℝ) * (1 - y i)) := by
    unfold afn FD.u10 FD.u1
    have : ∀ i, (d.A1 i : ℝ) * y i + (d.A2 i : ℝ) * (1 - y i)
        = (d.A2 i : ℝ) + ((d.A1 i - d.A2 i : ℤ) : ℝ) * y i := by
      intro i
      push_cast
      ring
    simp only [this, Finset.sum_add_distrib]
    push_cast
    ring
  have hGhm : afn d.n d.u20 d.u2 y
      = (d.rr : ℝ) + ∑ i ∈ range d.n, ((d.A3 i : ℝ) * y i + (d.A4 i : ℝ) * (1 - y i)) := by
    unfold afn FD.u20 FD.u2
    have : ∀ i, (d.A3 i : ℝ) * y i + (d.A4 i : ℝ) * (1 - y i)
        = (d.A4 i : ℝ) + ((d.A3 i - d.A4 i : ℤ) : ℝ) * y i := by
      intro i
      push_cast
      ring
    simp only [this, Finset.sum_add_distrib]
    push_cast
    ring
  have g2 : (d.pp : ℝ) * (m - lo) + (d.rr : ℝ) * (hi - m)
      + ∑ i ∈ range d.n, ((d.A1 i : ℝ) * (y i * (m - lo)) + (d.A2 i : ℝ) * ((1 - y i) * (m - lo))
        + (d.A3 i : ℝ) * (y i * (hi - m)) + (d.A4 i : ℝ) * ((1 - y i) * (hi - m)))
      = afn d.n d.u10 d.u1 y * (m - lo) + afn d.n d.u20 d.u2 y * (hi - m) := by
    rw [hGml, hGhm]
    have e : ∀ i, (d.A1 i : ℝ) * (y i * (m - lo)) + (d.A2 i : ℝ) * ((1 - y i) * (m - lo))
        + (d.A3 i : ℝ) * (y i * (hi - m)) + (d.A4 i : ℝ) * ((1 - y i) * (hi - m))
        = ((d.A1 i : ℝ) * y i + (d.A2 i : ℝ) * (1 - y i)) * (m - lo)
          + ((d.A3 i : ℝ) * y i + (d.A4 i : ℝ) * (1 - y i)) * (hi - m) := by
      intro i
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have g3 : ∑ i ∈ range d.n, ∑ j ∈ range d.n, ((d.YY i j : ℝ) * (y i * y j)
      + (d.OO i j : ℝ) * ((1 - y i) * (1 - y j)) + (d.YO i j : ℝ) * (y i * (1 - y j)))
      = evq d.n (0 * 0 * ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.YY i j)
          (fun a => 0 * 1 * (∑ i ∈ range d.n, d.YY i a) + 1 * 0 * (∑ j ∈ range d.n, d.YY a j))
          (fun i j => 1 * 1 * d.YY i j) y
        + evq d.n (1 * 1 * ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.OO i j)
          (fun a => 1 * (-1) * (∑ i ∈ range d.n, d.OO i a) + (-1) * 1 * (∑ j ∈ range d.n, d.OO a j))
          (fun i j => (-1) * (-1) * d.OO i j) y
        + evq d.n (0 * 1 * ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.YO i j)
          (fun a => 0 * (-1) * (∑ i ∈ range d.n, d.YO i a) + 1 * 1 * (∑ j ∈ range d.n, d.YO a j))
          (fun i j => 1 * (-1) * d.YO i j) y := by
    rw [← sum2_aff d.n 0 1 0 1 d.YY y, ← sum2_aff d.n 1 (-1) 1 (-1) d.OO y,
      ← sum2_aff d.n 0 1 1 (-1) d.YO y]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  have g5 : (d.ss : ℝ) * ((m - lo) * (hi - m)) * (Uu : ℝ)
      = (d.ss : ℝ) * (afn d.n (-d.Lo) d.om y * afn d.n d.Hi (fun k => - d.om k) y) := by
    rw [← hml, ← hhm, hUR]
    ring
  -- assemble
  have hFS : d.FSr m lo hi y
      = ∑ i ∈ range d.n, ((d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i))
        + ∑ i ∈ range d.n, ∑ j ∈ range d.n, ((d.YY i j : ℝ) * (y i * y j)
          + (d.OO i j : ℝ) * ((1 - y i) * (1 - y j)) + (d.YO i j : ℝ) * (y i * (1 - y j)))
        + (afn d.n d.u10 d.u1 y * (m - lo) + afn d.n d.u20 d.u2 y * (hi - m))
        + (d.ss : ℝ) * ((m - lo) * (hi - m)) := by
    rw [← g2]
    unfold FD.FSr
    ring
  have hG2 : (Uu : ℝ) * (afn d.n d.u10 d.u1 y * (m - lo) + afn d.n d.u20 d.u2 y * (hi - m))
      = (Rr : ℝ) * (afn d.n d.u10 d.u1 y * afn d.n (-d.Lo) d.om y
          + afn d.n d.u20 d.u2 y * afn d.n d.Hi (fun k => - d.om k) y) := by
    rw [← hml, ← hhm, hUR]
    ring
  rw [hFS, mul_add, mul_add, mul_add, hG2, g1, g3, mul_comm (Uu : ℝ) ((d.ss : ℝ) * _), g5,
    afn_mul, afn_mul, afn_mul]
  simp only [mul_add, evq_smul, ← evq_add]
  apply evq_congr
  · unfold FD.cF FD.u10 FD.u20
    ring
  · intro a _
    unfold FD.lF FD.u10 FD.u20 FD.u1 FD.u2
    ring
  · intro i _ j _
    unfold FD.qF FD.u1 FD.u2
    ring

end FD

end Erdos1186Port.H3Forms

end

section

/-
Algebraic bridges shared by the certificate's real quadratic objective and
its augmented integer matrix.
-/

namespace Erdos1186Port.H3PSD

open Finset
open scoped BigOperators

def evalPolynomial (n : ℕ) (c : ℝ) (l : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (y : ℕ → ℝ) : ℝ :=
  c + (∑ i ∈ range n, l i * y i) + quadratic (range n) q y

theorem affine_product (n : ℕ) (a b : ℝ) (u v y : ℕ → ℝ) :
    (a + ∑ i ∈ range n, u i * y i) * (b + ∑ i ∈ range n, v i * y i) =
      evalPolynomial n (a*b) (fun i => a*v i + b*u i) (fun i j => u i*v j) y := by
  have linear : (∑ i ∈ range n, (a*v i + b*u i) * y i) =
      a * (∑ i ∈ range n, v i * y i) + b * (∑ i ∈ range n, u i * y i) := by
    simp only [add_mul, sum_add_distrib, mul_sum]
    apply congrArg₂ (· + ·)
    all_goals exact sum_congr rfl (fun i _ => by ring)
  have product : quadratic (range n) (fun i j => u i*v j) y =
      (∑ i ∈ range n, u i * y i) * (∑ j ∈ range n, v j * y j) := by
    unfold quadratic
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [evalPolynomial, linear, product]
  ring

private theorem quadratic_symmetrization (n : ℕ) (A q : ℕ → ℕ → ℝ)
    (h : ∀ i < n, ∀ j < n, 2 * A i j = q i j + q j i) (y : ℕ → ℝ) :
    quadratic (range n) A y = quadratic (range n) q y := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  have swap : (∑ i ∈ range n, ∑ j ∈ range n, q j i * y i * y j) =
      quadratic (range n) q y := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range n, (q i j + q j i) * y i * y j := by
      simp only [quadratic, mul_sum]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [← h i (mem_range.mp hi) j (mem_range.mp hj)]
      ring
    _ = quadratic (range n) q y + quadratic (range n) q y := by
      simp_rw [add_mul, sum_add_distrib]
      rw [swap]
      rfl
    _ = _ := by ring

theorem augmented_matrix_polynomial (n : ℕ) (A : ℕ → ℕ → ℝ)
    (c : ℝ) (l : ℕ → ℝ) (q : ℕ → ℕ → ℝ)
    (hc : A 0 0 = c) (hl : ∀ i < n, A 0 (i+1) + A (i+1) 0 = l i)
    (hq : ∀ i < n, ∀ j < n, 2 * A (i+1) (j+1) = q i j + q j i) (y : ℕ → ℝ) :
    quadratic (range (n+1)) A (fun k => if k = 0 then 1 else y (k-1)) =
      evalPolynomial n c l q y := by
  have hsym := quadratic_symmetrization n (fun i j => A (i+1) (j+1)) q hq y
  have hlin : (∑ i ∈ range n, A 0 (i+1) * y i) + (∑ i ∈ range n, A (i+1) 0 * y i) =
      ∑ i ∈ range n, l i * y i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← add_mul, hl i (mem_range.mp hi)]
  unfold quadratic at hsym ⊢
  simp_rw [sum_range_succ']
  simp only [Nat.add_one_ne_zero, if_false, if_true, Nat.add_sub_cancel, mul_one]
  rw [sum_add_distrib, hc, hsym, evalPolynomial]
  unfold quadratic
  rw [← hlin]
  ring

end Erdos1186Port.H3PSD

end

section

/- Positive semidefiniteness from a triangular Gram factor and a certified residual. -/

namespace Erdos1186Port.H3High

open Finset Erdos1186Port.H3Low Erdos1186Port.H3PSD
open scoped BigOperators

def rowDot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a*b + rowDot as bs
  | _, _ => 0

private theorem rowDot_comm (u v : List ℤ) : rowDot u v = rowDot v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih => cases v <;> simp [rowDot, ih, mul_comm]

private theorem rowDot_eq_sum (n : ℕ) (u v : List ℤ) (hu : u.length ≤ n) :
    rowDot u v = ∑ k ∈ range n, (u[k]?.getD 0) * (v[k]?.getD 0) := by
  induction n generalizing u v with
  | zero =>
    have he : u = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hu)
    subst u
    simp [rowDot]
  | succ n ih =>
    cases u with
    | nil => simp [rowDot]
    | cons a u =>
      cases v with
      | nil => simp [rowDot]
      | cons b v =>
        rw [sum_range_succ']
        have hu' : u.length ≤ n := Nat.le_of_succ_le_succ hu
        simp [rowDot, ih u v hu', add_comm]

def gramResidual (E : ℕ → ℕ → ℤ) (C : List (List ℤ)) (i j : ℕ) : ℤ :=
  E i j + rowDot (C[i]?.getD []) (C[j]?.getD [])

def residualEntry (scale : ℤ) (diagonal : SignedRow) (offDiagonal : List SignedRow) (i j : ℕ) : ℤ :=
  if i = j then diagonal.entry i else lowerEntry scale offDiagonal i j

theorem residualEntry_symm (scale : ℤ) (diagonal : SignedRow) (offDiagonal : List SignedRow) (i j : ℕ) :
    residualEntry scale diagonal offDiagonal i j = residualEntry scale diagonal offDiagonal j i := by
  by_cases h : i = j
  · subst j
    rfl
  · rw [residualEntry, residualEntry, if_neg h, if_neg (Ne.symm h), lowerEntry_comm]

theorem gramResidual_symm (E : ℕ → ℕ → ℤ) (C : List (List ℤ))
    (hE : ∀ i j, E i j = E j i) (i j : ℕ) : gramResidual E C i j = gramResidual E C j i := by
  unfold gramResidual
  rw [hE i j, rowDot_comm]

def residualCheck (n : ℕ) (E : ℕ → ℕ → ℤ) (i : ℕ) : Bool :=
  decide ((((List.range n).map (fun j => (E i j).natAbs)).sum : ℤ) ≤ 2 * E i i)

theorem sum_map_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

theorem gramResidual_nonneg (n : ℕ) (E : ℕ → ℕ → ℤ) (C : List (List ℤ))
    (hE : ∀ i j, E i j = E j i) (hC : ∀ row ∈ C, row.length ≤ n)
    (hCheck : ∀ i < n, residualCheck n E i = true) (x : ℕ → ℝ) :
    0 ≤ quadratic (range n) (fun i j => (gramResidual E C i j : ℝ)) x := by
  refine intQuadratic_nonneg (range n) (range n) 1 (by decide) (gramResidual E C)
    (fun a k => (C[a]?.getD [])[k]?.getD 0) (fun i _ j _ => gramResidual_symm E C hE i j) ?_ x
  intro i hi
  have hc : (C[i]?.getD []).length ≤ n := by
    cases hr : C[i]? with
    | none => simp
    | some r => exact hC r (List.mem_of_getElem? hr)
  have hR (j : ℕ) : intResidual (range n) 1 (gramResidual E C)
      (fun a k => (C[a]?.getD [])[k]?.getD 0) i j = E i j := by
    simp [intResidual, gramResidual, rowDot_eq_sum n _ _ hc]
  simp_rw [hR]
  have h := of_decide_eq_true (hCheck i (mem_range.mp hi))
  push_cast at h
  simpa only [List.map_map, Function.comp_apply, sum_map_range, Int.natCast_natAbs] using h

end Erdos1186Port.H3High

end

section

/- The high-slab retained affine weights on the exact common integer scale. -/

namespace Erdos1186Port.H3High

open Finset Erdos1186Port.H3Forms
open scoped BigOperators

/-- The weights other than the reconstructed `y`, `yy` and `yo` and the triangles. -/
structure Retained where
  o : ℕ → ℤ
  oo : ℕ → ℕ → ℤ
  ml : ℤ
  hm : ℤ
  mhm : ℤ
  yhm : ℕ → ℤ
  ohm : ℕ → ℤ

def highWeightScale : ℤ := 360364800

def keptTable (n : ℕ) (L : ℕ → ℤ) (d : Retained) : FD where
  n := n
  Yv := fun _ => 0
  Ov := d.o
  A1 := fun _ => 0
  A2 := fun _ => 0
  A3 := d.yhm
  A4 := d.ohm
  YY := fun _ _ => 0
  OO := d.oo
  YO := fun _ _ => 0
  pp := d.ml
  rr := d.hm
  ss := d.mhm
  om := fun i => 20*L i
  Lo := 6576
  Hi := 8768

private def upperSum (n : ℕ) (d : Retained) : ℤ := ((List.range n).map d.ohm).sum + d.hm

def keptC (n : ℕ) (d : Retained) : ℤ :=
  highWeightScale * (((List.range n).map d.o).sum +
      ((List.range n).map fun i => ((List.range n).map (d.oo i)).sum).sum)
    + 32880 * (-3288*d.ml + 4384*upperSum n d) - 3*d.mhm*3288*4384

def keptL (n : ℕ) (L : ℕ → ℤ) (d : Retained) (i : ℕ) : ℤ :=
  highWeightScale * (-d.o i - ((List.range n).map (d.oo i)).sum -
      ((List.range n).map fun j => d.oo j i).sum)
    + 32880 * (10*L i*d.ml - 10*L i*upperSum n d + 4384*(d.yhm i - d.ohm i))
    + 3*d.mhm*(10*L i)*(3288+4384)

def keptQ (L : ℕ → ℤ) (d : Retained) (i j : ℕ) : ℤ :=
  highWeightScale * d.oo i j - 32880*(10*L j)*(d.yhm i-d.ohm i) - 3*d.mhm*(10*L i)*(10*L j)

theorem keptTable_nonneg (n : ℕ) (L : ℕ → ℤ) (d : Retained)
    (ho : ∀ i < n, 0 ≤ d.o i) (hoo : ∀ i < n, ∀ j < n, 0 ≤ d.oo i j)
    (hml : 0 ≤ d.ml) (hhm : 0 ≤ d.hm) (hmhm : 0 ≤ d.mhm)
    (hyhm : ∀ i < n, 0 ≤ d.yhm i) (hohm : ∀ i < n, 0 ≤ d.ohm i) :
    (keptTable n L d).Nonneg := by
  exact ⟨fun _ _ => le_rfl, ho, fun _ _ => le_rfl, fun _ _ => le_rfl, hyhm, hohm,
    fun _ _ _ _ => le_rfl, hoo, fun _ _ _ _ => le_rfl, hml, hhm, hmhm⟩

/-- On the high interval, the retained coefficients evaluate to `W · FSr`.
The factors use `10960`, half of the affine library's normalization `21920`. -/
theorem kept_evq (n : ℕ) (L : ℕ → ℤ) (d : Retained) (m : ℝ) (y : ℕ → ℝ)
    (hm : (Rr : ℝ)*m = ∑ i ∈ range n, ((20*L i : ℤ) : ℝ)*y i) :
    evq n (keptC n d) (keptL n L d) (keptQ L d) y =
      (highWeightScale : ℝ) * (keptTable n L d).FSr m (3/10) (2/5) y := by
  let K := keptTable n L d
  have hc : 4 * keptC n d = 3 * K.cF := by
    simp only [K, keptC, keptTable, FD.cF, FD.u10, FD.u20, upperSum, Rr, Uu,
      highWeightScale, sum_map_range, Finset.sum_const_zero, zero_add]
    ring
  have hl (i : ℕ) : 4 * keptL n L d i = 3 * K.lF i := by
    simp only [K, keptL, keptTable, FD.lF, FD.u10, FD.u20, FD.u1, FD.u2,
      upperSum, Rr, Uu, highWeightScale, sum_map_range, Finset.sum_const_zero, zero_add, sub_zero]
    ring
  have hq (i j : ℕ) : 4 * keptQ L d i j = 3 * K.qF i j := by
    simp only [K, keptQ, keptTable, FD.qF, FD.u1, FD.u2, Rr, Uu, highWeightScale,
      zero_sub, zero_add, sub_zero]
    ring
  have hscale : (4 : ℝ) * evq n (keptC n d) (keptL n L d) (keptQ L d) y =
      (3 : ℝ) * evq n K.cF K.lF K.qF y := by
    exact (evq_smul n 4 _ _ _ y).trans ((evq_congr n _ _ _ _ _ _ y hc
      (fun i _ => hl i) (fun i _ j _ => by rw [hq i j, hq j i])).trans (evq_smul n 3 _ _ _ y).symm)
  have hForms := FD.FSr_evq K m (3/10) (2/5) y hm
    (by norm_num [K, Rr, keptTable]) (by norm_num [K, Rr, keptTable])
  change (Uu : ℝ) * K.FSr m (3/10) (2/5) y = evq n K.cF K.lF K.qF y at hForms
  rw [← hForms] at hscale
  norm_num [Uu, highWeightScale] at hscale ⊢
  linarith only [hscale]

end Erdos1186Port.H3High

end

section

/- Decompose the high-slab objective into the Gram, affine and box certificates. -/

namespace Erdos1186Port.H3High

open Finset Erdos1186Port.H3Forms Erdos1186Port.H3Low Erdos1186Port.H3PSD
open scoped BigOperators

structure Coefficients where
  constant : ℤ
  linear : ℕ → ℤ
  pair : ℕ → ℕ → ℤ

noncomputable def Coefficients.evaluate (c : Coefficients) (n : ℕ) (y : ℕ → ℝ) : ℝ :=
  evq n c.constant c.linear c.pair y

/-- The polynomial given by the quadratic form of `N` at `(1,y)`. -/
def matrixCoeffs (N : ℕ → ℕ → ℤ) : Coefficients where
  constant := N 0 0
  linear := fun i => N 0 (i+1) + N (i+1) 0
  pair := fun i j => N (i+1) (j+1)

theorem evaluate_matrixCoeffs (n : ℕ) (N : ℕ → ℕ → ℤ) (hsym : ∀ i j, N i j = N j i)
    (y : ℕ → ℝ) : (matrixCoeffs N).evaluate n y =
      quadratic (range (n+1)) (fun i j => (N i j : ℝ)) (fun k => if k=0 then 1 else y (k-1)) := by
  have h := augmented_matrix_polynomial n (fun i j => (N i j : ℝ)) (N 0 0 : ℝ)
    (fun i => ((N 0 (i+1) + N (i+1) 0 : ℤ) : ℝ)) (fun i j => (N (i+1) (j+1) : ℝ)) rfl
    (fun i _ => by push_cast; rfl)
    (fun i _ j _ => by rw [← hsym (i+1) (j+1), two_mul]) y
  rw [h]
  unfold Coefficients.evaluate matrixCoeffs evalPolynomial evq quadratic
  simp only [mul_assoc]

def surplus (f g t : Coefficients) (N : ℕ → ℕ → ℤ) : Coefficients where
  constant := f.constant - N 0 0 - g.constant - highWeightScale*t.constant
  linear := fun i => f.linear i - (N 0 (i+1) + N (i+1) 0) - g.linear i - highWeightScale*t.linear i
  pair := fun i j => f.pair i j - N (i+1) (j+1) - g.pair i j - highWeightScale*t.pair i j

def rowBudget (n : ℕ) (r : Coefficients) (hint : ℕ → ℕ → ℕ)
    (prefer : ℕ → ℕ → Bool) (i : ℕ) : ℤ :=
  r.linear i - ((List.range n).map (yo r.pair hint prefer i)).sum

private theorem evaluate_surplus (n : ℕ) (f g t : Coefficients) (N : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    f.evaluate n y = (matrixCoeffs N).evaluate n y + g.evaluate n y +
      (highWeightScale : ℝ) * t.evaluate n y + (surplus f g t N).evaluate n y := by
  unfold Coefficients.evaluate
  rw [evq_smul, ← evq_add, ← evq_add, ← evq_add]
  refine evq_congr n _ _ _ _ _ _ y ?_ ?_ ?_
  · unfold matrixCoeffs surplus
    ring
  · intro i _
    unfold matrixCoeffs surplus
    ring
  · intro i _ j _
    unfold matrixCoeffs surplus
    ring

private theorem evaluate_reconstructed (n : ℕ) (r : Coefficients) (hint : ℕ → ℕ → ℕ)
    (prefer : ℕ → ℕ → Bool) (hzero : r.constant = 0) (y : ℕ → ℝ) :
    r.evaluate n y = evq n 0 (rowBudget n r hint prefer) (yy r.pair) y +
      ∑ i ∈ range n, ∑ j ∈ range n, (yo r.pair hint prefer i j : ℝ) * (y i * (1-y j)) := by
  let O := yo r.pair hint prefer
  have ho : (∑ i ∈ range n, ∑ j ∈ range n, (O i j : ℝ) * (y i * (1-y j))) =
      evq n 0 (fun i => ∑ j ∈ range n, O i j) (fun i j => -O i j) y := by
    simpa [sub_eq_add_neg] using sum2_aff n 0 1 1 (-1) O y
  change evq n r.constant r.linear r.pair y = _ +
    ∑ i ∈ range n, ∑ j ∈ range n, (O i j : ℝ) * (y i * (1-y j))
  rw [ho, ← evq_add]
  refine evq_congr n _ _ _ _ _ _ y (hzero.trans (by decide)) ?_ ?_
  · intro i _
    simp only [rowBudget, sum_map_range, O]
    ring
  · intro i _ j _
    simpa only [sub_eq_add_neg] using (coefficient_symmetric r.pair hint prefer i j).symm

/-- With the constant term canceled, the signed pair surplus and linear budgets
realize the rest of the objective. Only the row budgets require a finite check. -/
theorem high_decomposition (n : ℕ) (f g t : Coefficients) (N : ℕ → ℕ → ℤ)
    (hsym : ∀ i j, N i j = N j i) (hint : ℕ → ℕ → ℕ) (prefer : ℕ → ℕ → Bool)
    (hzero : (surplus f g t N).constant = 0) (y : ℕ → ℝ) :
    let r := surplus f g t N
    f.evaluate n y =
      quadratic (range (n+1)) (fun i j => (N i j : ℝ)) (fun k => if k=0 then 1 else y (k-1)) +
      g.evaluate n y + (highWeightScale : ℝ) * t.evaluate n y +
      (evq n 0 (rowBudget n r hint prefer) (yy r.pair) y +
        ∑ i ∈ range n, ∑ j ∈ range n, (yo r.pair hint prefer i j : ℝ) * (y i * (1-y j))) := by
  rw [evaluate_surplus n f g t N y, evaluate_matrixCoeffs n N hsym y,
    evaluate_reconstructed n (surplus f g t N) hint prefer hzero y]

end Erdos1186Port.H3High

end

section

/-
High G24 certificate for 3/10 ≤ m ≤ 2/5. The mathematics is due to Carlos Toledo.
Certificate data from Chandler Snively, erdos-1186 v1.0.0 (commit
0b0155ead09841892690b9f9c469d1ff0edaff4c), Copyright 2026 Chandler Snively.
Source: https://github.com/dreadpiratechan/erdos-1186/blob/v1.0.0/computation/theorem-c/data/cert_region3.json
Source SHA-256: 8e118f99b502a9222ba5fb859f0f6a05468a3f84369a509d2243ca0878d4f304.
The release's JSON data are licensed under CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/. The Apache-2.0 license above
applies to the adapted formal code from the release.
The residual N − CCᵀ keeps its original diagonal. Each off-diagonal entry is
rounded downward to a multiple of 2^29 and packed as one bit. The matrix used
in the proof is this revised residual plus the original exact Gram factor CCᵀ.
The retained weights, branch complements,
short shares and orientations are derived from the release data. The inequalities
certifying this representation are checked by the formal kernel.
-/

namespace Erdos1186Port.H3High

open Erdos1186Port.H3Low

def highQ : Nat := 1099511627776
def highD : Nat := 396225287841172684800

def highResidualRows : List SignedRow := [
  ⟨1, 1, 0x1⟩,
  ⟨1, 1, 0x1⟩,
  ⟨2, 1, 0x2⟩,
  ⟨3, 1, 0x0⟩,
  ⟨4, 1, 0xb⟩,
  ⟨5, 1, 0x17⟩,
  ⟨6, 1, 0x22⟩,
  ⟨7, 1, 0x7f⟩,
  ⟨8, 1, 0x41⟩,
  ⟨9, 1, 0x5c⟩,
  ⟨10, 1, 0x3fe⟩,
  ⟨11, 1, 0x2bd⟩,
  ⟨12, 1, 0x3ec⟩,
  ⟨13, 1, 0x385⟩,
  ⟨14, 1, 0x6fa⟩,
  ⟨15, 1, 0x561f⟩,
  ⟨16, 1, 0xfe7e⟩,
  ⟨17, 1, 0x1e7e4⟩,
  ⟨18, 1, 0x313c⟩,
  ⟨19, 1, 0x21c5f⟩,
  ⟨20, 1, 0x3f95f⟩,
  ⟨21, 1, 0x77c5e⟩,
  ⟨22, 1, 0x2694e⟩,
  ⟨23, 1, 0xaf90e⟩,
  ⟨24, 1, 0xcc3348⟩,
  ⟨25, 1, 0x106f946⟩,
  ⟨26, 1, 0x43a48⟩,
  ⟨27, 1, 0x3a31dc1⟩,
  ⟨28, 1, 0xfe40101⟩,
  ⟨29, 1, 0x69afc7f⟩,
  ⟨30, 1, 0xefc8eb5⟩,
  ⟨31, 1, 0x3637f47e⟩,
  ⟨32, 1, 0xa4f98eba⟩,
  ⟨33, 1, 0x1a6ffdefe⟩,
  ⟨34, 1, 0x286f9dcfb⟩,
  ⟨35, 1, 0x18ffd8cb4⟩,
  ⟨36, 1, 0x8ff9b6b4⟩,
  ⟨37, 1, 0x1acc79dcf3⟩,
  ⟨38, 1, 0x19ffd8691⟩,
  ⟨39, 1, 0x786fbceb0⟩,
  ⟨40, 1, 0x85c051fe76⟩,
  ⟨41, 1, 0x19fae0ffe7e⟩,
  ⟨42, 1, 0x2bdd22ff6ba⟩,
  ⟨43, 1, 0x1ff6c08e34e⟩,
  ⟨44, 1, 0xdc0300afb01⟩,
  ⟨45, 1, 0x104543e42239⟩,
  ⟨46, 1, 0x5fb73033879⟩,
  ⟨47, 1, 0x32fa79073940⟩,
  ⟨48, 1, 0x7fff8023d7a⟩,
  ⟨49, 1, 0x34507007790b⟩,
  ⟨50, 1, 0x145f7302b94c⟩,
  ⟨51, 1, 0x15db51077f44⟩,
  ⟨52, 1, 0xbd4077237541⟩,
  ⟨53, 1, 0x1235d1f9077b4f⟩,
  ⟨54, 1, 0x15fa83c67c6b⟩,
  ⟨55, 1, 0x3239405dc621c0⟩,
  ⟨56, 1, 0x8274525901397f⟩,
  ⟨57, 1, 0x35de5302785e⟩,
  ⟨58, 1, 0x3fabd4f77073100⟩,
  ⟨59, 1, 0x40035fa7803f95f⟩,
  ⟨60, 1, 0x782b5d25dc40949⟩,
  ⟨61, 1, 0x40035ffd806755f⟩,
  ⟨62, 1, 0x3ffeb44551c403c0⟩,
  ⟨63, 1, 0x5480a95a74820359⟩,
  ⟨64, 1, 0xdc04d01ff1802079⟩,
  ⟨65, 1, 0x1518403ff5003fd43⟩,
  ⟨66, 1, 0xbb019a3ff603dc45⟩,
  ⟨67, 1, 0xa01bcbfbc4a3f67f⟩,
  ⟨68, 1, 0x413adcb9875f3d35e⟩,
  ⟨69, 1, 0x7befff3001f68c255⟩,
  ⟨70, 1, 0x16241dc5bf2232f6e6⟩,
  ⟨71, 1, 0x43aacd783027f80381⟩,
  ⟨72, 1, 0xd4000107bf7cba9cbe⟩,
  ⟨73, 1, 0x1dc800d64e91f2bfc7a⟩,
  ⟨74, 1, 0x3d7aa0d0aaf8453dcc4⟩,
  ⟨75, 1, 0x701120fc0bd0ff80381⟩,
  ⟨76, 1, 0x201ebdd63b80cfc019e⟩,
  ⟨77, 1, 0x3519149c0dff203f6a4⟩,
  ⟨78, 1, 0x2f542a4d42bfa3dbc7c6⟩,
  ⟨79, 1, 0x6b598201c31e4347de59⟩,
  ⟨80, 1, 0xa7508bcdc18f3392a7b1⟩,
  ⟨81, 1, 0x1c708abffd40515fd03a1⟩,
  ⟨82, 1, 0x3afdda20d22bf6021a1a8⟩,
  ⟨83, 1, 0x68b8dbf4f9e6061f20385⟩,
  ⟨84, 1, 0x7ab110bdfc880f0c9c81f⟩,
  ⟨85, 1, 0x17e7f422dc0a25b787fe6a⟩,
  ⟨86, 1, 0x70820c31fffe00b0a1b⟩,
  ⟨87, 1, 0x7feff880000b9ff557fc7e⟩,
  ⟨88, 1, 0x1f2f5da3fb971fe2461304⟩,
  ⟨89, 1, 0x497dbafcfad04539d605b5⟩,
  ⟨90, 1, 0xfff5f8ceeb8d0093f94381⟩,
  ⟨91, 1, 0x31d7c70404807bfd62bdcf2⟩,
  ⟨92, 1, 0x86dd98f50706f448bd8ae3e⟩,
  ⟨93, 1, 0x185c1503fee31c254fe403b1⟩,
  ⟨94, 1, 0x204bf9a45c107de58fa285be⟩,
  ⟨95, 1, 0x600939925b22ad7788e14e57⟩,
  ⟨96, 1, 0xf04d30aadf62f9009b8c8380⟩,
  ⟨97, 1, 0x60fd99bc180009a103d2e601⟩,
  ⟨98, 1, 0x204dfde4993751fe000afc4f⟩,
  ⟨99, 1, 0x557dadd320d47ff00afe43⟩,
  ⟨100, 1, 0x7ff5c40aefe9002afff26f⟩,
  ⟨101, 1, 0x41dffffd080007fffc0f7c5a⟩,
  ⟨102, 1, 0x25dfff5080087dbf601fc2f⟩,
  ⟨103, 1, 0x5fc7ba0058bcdfea0496fc400d⟩,
  ⟨104, 1, 0x7ec1b66ffcfa0616ffac116380⟩,
  ⟨105, 1, 0x19ffe800003ffffd9001ff617d6⟩,
  ⟨106, 1, 0xfbdfb222188dc91f8ff3077c7e⟩,
  ⟨107, 1, 0x4f6deb60250040103ffe0077c7f⟩,
  ⟨108, 1, 0x7ffec00000847f2bff6007fa3e⟩,
  ⟨109, 1, 0x4700fb7dff0000007ff6003fe7f⟩,
  ⟨110, 1, 0x2c1087f62f5805c004be600171c1⟩,
  ⟨111, 1, 0x7cd43fdf4e902586149fa44bfc73⟩,
  ⟨112, 1, 0xfcd009fffff5002418bffc2437d6⟩,
  ⟨113, 1, 0x17c375df203c47dc0467fa90bfb83⟩,
  ⟨114, 1, 0x21b0f4a9ff7fc6f40e3a2bf8f7682⟩,
  ⟨115, 1, 0x41885593cffb3f803930017f400c1⟩,
  ⟨116, 1, 0x81a8ffac0200d3fef8b009ef80305⟩,
  ⟨117, 1, 0x1309ba6cf80bfffff8001ffc0380⟩,
  ⟨118, 1, 0x23f80026c95f9803a0fbfd403f45a⟩,
  ⟨119, 1, 0x281301020fffebc3009d108666f7c7⟩,
  ⟨120, 1, 0x20166fd85e727c00034ef888d9ff47⟩,
  ⟨121, 1, 0x821b093a3bfd43aeb84b17c7e9d67a⟩,
  ⟨122, 1, 0x4760e3dabfe6562000358ff22bfde6⟩,
  ⟨123, 1, 0x2ff44fff1b757bc80000fff602df67a⟩,
  ⟨124, 1, 0xc07ad76e3ffffe41c0441e2c705d656⟩,
  ⟨125, 1, 0xd001e07f569f8814ffdff001ff863c2⟩,
  ⟨126, 1, 0x2df9961fde41904cfffc0604eb67710a⟩,
  ⟨127, 1, 0x6f80d64ffe00381867d11dbeb92dfeee⟩,
  ⟨128, 1, 0xad91fe00005ffeff14513406a776ee28⟩,
  ⟨129, 1, 0x187fc027ff8002403efefb420b6f88389⟩,
  ⟨130, 1, 0x2ef101a8bf81dff964000473bc34a841f⟩
]

def highResidualDiagonal : SignedRow := ⟨131, 51,
  0x18930ce7a27b9712619e1318a9624c330608c83c4986778638878930cf0c8917f12619d30168f624c3415a5b32c49866a416f058930ce2582e8712619ba461bae24c33ce7c617c49868f34a56f8930cbac85a3712619fd483d8e24c33b4ed2e5c49866ef9041b8930ce7ef23af12619d155f29e24c342a39377c49867e9d87b38930d0dfdb8d71261a04ab79de24c332d21e1fc49866743cb478930cdfd7ecd312619bf1aac1e24c33d4ba9d5c498676637da38930ce29977df12619c395216624c33573cf46c4986828c33bf8930ce883411312619e7dbfd2e24c34bb2b2bcc4986758a34478930cfe4b2f2b1261a1262c88e24c33df896cfc49866d33845f8930cd351111b12619d4688a2624c33f00e719c49867fe7652b8930cec8fa33712619f4d4696e24c3402e0ce1c49867128a5f58930d4472734312619bed43ce624c3348988ebc498681ab576f8930d0021170b12619de21c25624c322198176c49867c9cd1798930d14a625cb1261a15faa44624c344182f1ec4986724b0ee18930d226a410712619655002c624c34dd1592fc498683efec5d8930d03173e1312619b66d524e24c33d24198fc4986867597a98930cfff0c1a71261960fd6fae24c33fb554acc49865b78300b8930cf1d3cd0f126198ebf5c2624c3403e8c8bc4986897a78758930cd2c2fe871261a4b0d44be24c336fdc6edc49864bdfb2bf8930cce5d338f12619efa03ba624c32218357ec498645b551018930cc20ce54712619f27f8f8e24c340bede6dc4986661630a78930cd91bb6f712619ff0e630e24c33e2f4a8dc49867abbff338930cb26f61531261a499f892e24c337da6c5dc4986714188218930cf52500cf1261a089e52fe24c33aab31c7c498674b339538930cdce9638f12619fab76d1624c33de0d061c49867431d8ef8930cdfe20d6712619b135635624c345e5d6f3c49867a72f7978930cea3a75af12619a140f8ae24c3359708dec49866ce9bccd8930cef8b2db312619de254cde24c338f96c72c49867a0f8c698930d1c8404ab126197c69a15624c336afeaffc49866e77a4c98930ce384a40312619ae97221e24c3396835c1c49866fb3cc1d8930cf63e6adf12619d65af8f624c33b413406c498680d5de258930cdf57193712619fa4b126624c32412caec
  ⟩

def highResidual : Nat → Nat → Int := residualEntry 536870912 highResidualDiagonal highResidualRows

def highPack : Erdos1186Port.Kronecker.KPack := ⟨131, 68, 734868932, highFwd, highBwd, highTot⟩

def highMatrix (i j : Nat) : Int := highResidual i j + highPack.readDot (min i j) (max i j)

def highCuts : List SparseRow := [
  ⟨3, 40, 0xd6486d42fff9788dd841195713ef9500⟩,
  ⟨2, 23, 0x312f98a1e1ec9000⟩,
  ⟨3, 39, 0x120379f24f10c05971945f0080001f7a4c00⟩,
  ⟨2, 24, 0x7fc63b4482867e01⟩,
  ⟨2, 40, 0x204f99444d85e5c4bf902⟩,
  ⟨2, 40, 0x9983a5c17b44000693980f02⟩,
  ⟨2, 40, 0x17ea5f145fffef92e7002⟩,
  ⟨2, 40, 0x2ff8e9f45fffe67f93a02⟩,
  ⟨2, 40, 0x83c2458c0345fffc7fc9bb02⟩,
  ⟨2, 27, 0x2147c40a2900ad2802⟩,
  ⟨2, 38, 0x89b213e7a914000b4c6d502⟩,
  ⟨3, 40, 0xfffe6341b745000203db6403000029c3c502⟩,
  ⟨2, 24, 0x87148a468addaa03⟩,
  ⟨4, 40, 0x1b6dd74700039fd62b46dafca61852050001031c6604⟩,
  ⟨2, 40, 0x897d5e47fffce4598d06⟩,
  ⟨2, 31, 0x54256ea3c1579fbc06⟩,
  ⟨2, 40, 0xd8b5ed47fffccce7ce07⟩,
  ⟨2, 40, 0xfffe642eb44700036dd1f107⟩,
  ⟨2, 40, 0xfffef6b87247ffead76f8308⟩,
  ⟨2, 40, 0xffff3f09824700036d962c08⟩,
  ⟨2, 40, 0xfff931cb0648ffecdd6b3109⟩,
  ⟨4, 40, 0x8cf4dc07f449ffffbf73a848ffffcc9eba0b00095d54c80a⟩,
  ⟨2, 40, 0xffff702ecf49ffff533dc90b⟩,
  ⟨3, 40, 0xffffdeade249ffffc2fa000c7664d16c6f0b⟩,
  ⟨2, 40, 0xfffd4b273c4afffdfe47870c⟩,
  ⟨2, 40, 0xfffc9bfa704a196aa892340c⟩,
  ⟨2, 40, 0xfffd5b02b34afffea510150d⟩,
  ⟨2, 40, 0xffff02b5264affff2ec4ff0d⟩,
  ⟨3, 40, 0x86d5d94bfff844ac854a00022e14ae0d⟩,
  ⟨2, 25, 0x13ee40e973f9cb70d⟩,
  ⟨2, 25, 0x2f5d54097e235ed0d⟩,
  ⟨2, 24, 0x88d7f34b5655be0d⟩,
  ⟨3, 27, 0x175a116d2cc640068701bc67e0d⟩,
  ⟨2, 25, 0xfc03b0997b79280f⟩,
  ⟨4, 40, 0x19463d4d00017aff714cffff8155df1100009ab24a10⟩,
  ⟨2, 40, 0x4babeb4dfffe85cb6a12⟩,
  ⟨3, 40, 0x5f01a64dffffc9f23814fffe83722f13⟩,
  ⟨2, 40, 0x935a544efffe82a0b214⟩,
  ⟨3, 40, 0x1f2fde4f000be146e44effffd988af15⟩,
  ⟨2, 40, 0xba22e54ffffec7d26515⟩,
  ⟨2, 40, 0xf6e4b24ffffdebc95215⟩,
  ⟨2, 40, 0x16eaa0f4ffff8f133b815⟩,
  ⟨2, 40, 0xffff75e3ac4f00009f45b915⟩,
  ⟨2, 40, 0xffff8b56b84f82c1a0713516⟩,
  ⟨2, 40, 0xffff9b00284f0002f7788c16⟩,
  ⟨2, 40, 0xfffe829045500000973ddb16⟩,
  ⟨3, 40, 0xfffe76f7b451ffffc9e0ae500000794a9d17⟩,
  ⟨2, 40, 0xffff8157ac51000052f79c17⟩,
  ⟨3, 40, 0xffffe06a1f5100018a10821800001acb3917⟩,
  ⟨3, 40, 0xfffe837e4e520005e7ea071900008a2b3618⟩,
  ⟨5, 40, 0xfffe7615b853ffffc9e87052ffff8354bf1c0000bebc0b1b0000d8d4171a⟩,
  ⟨3, 40, 0xffff80ef3d53ffff0883831dffc8f3ddb21c⟩,
  ⟨4, 40, 0xffffe06b0353ffffc9df3f1ffffe051b1c1efff9e0e5501d⟩,
  ⟨2, 40, 0xfffb7b6b0b54fffe8346671f⟩,
  ⟨3, 40, 0xa57e18155ffffaf9c9354ffffdff10120⟩,
  ⟨2, 40, 0xfffe09e42d56ffff7cbab220⟩,
  ⟨4, 40, 0x7eb5ea58ffff62e38257ffffc9e40521fffe2b165520⟩,
  ⟨2, 40, 0x17c682e59fffe8458f121⟩,
  ⟨3, 40, 0x193d9c5b00017bbb115affffd95e2022⟩,
  ⟨2, 40, 0x4bb8dd5bffff36c83322⟩,
  ⟨3, 40, 0x5ed7bc5bffffb46cb92300013d385222⟩,
  ⟨2, 40, 0x7e57255cacdf4290d323⟩,
  ⟨3, 40, 0x204b775d00017e712c5cffffa4a05524⟩,
  ⟨2, 40, 0x74d0005dfffc1aef5224⟩,
  ⟨2, 28, 0x89dce55dd18623824⟩,
  ⟨2, 29, 0x21e633eeba089f51124⟩,
  ⟨2, 40, 0xfffc52fa105d000074a29b24⟩,
  ⟨3, 40, 0xffffa6519d5d00017d74e2250000203ca924⟩,
  ⟨2, 40, 0xb0a851eb1b5e00007e6d8725⟩,
  ⟨3, 40, 0x12d4dbc5fffffb459105e00005ef43826⟩,
  ⟨2, 40, 0xffff35ac2d5f00004bcde126⟩,
  ⟨3, 40, 0xffffd937335f00017b0a8a27000019425126⟩,
  ⟨2, 40, 0xfffe8460a06000017bb37d28⟩,
  ⟨4, 40, 0xfffe346a8561ffffc9a93a60ffff62553e2a00007e86a129⟩,
  ⟨2, 40, 0xffff7d361261fffe02bf2e2b⟩,
  ⟨3, 40, 0xffffe0023461ffffb022f32d000bc27e612c⟩,
  ⟨2, 40, 0xfffe83beb462fffbb9f4ab2d⟩,
  ⟨4, 40, 0xfff9e694d464fffe05b75563ffffc9dd2e62ffffe061af2e⟩,
  ⟨3, 40, 0xffd22464e265ffff091b3164ffff8133d02e⟩,
  ⟨5, 40, 0xd7eae5670000bcf03f66ffff83525f65ffffc9e3682ffffe7667ea2e⟩,
  ⟨3, 40, 0x89e084690005e92ea768fffe818bce2f⟩,
  ⟨3, 40, 0x1acd836a000181a2fe69ffffe06a1f30⟩,
  ⟨2, 40, 0x52eb666affff815fdd30⟩,
  ⟨3, 40, 0x7a2cc86affffc9e48731fffe761f3630⟩,
  ⟨2, 40, 0x976e006bfffe83f52731⟩,
  ⟨2, 40, 0x2f928006bffff9afd2e32⟩,
  ⟨2, 40, 0x807cc1cd596bffff8b483632⟩,
  ⟨2, 40, 0xa1201c6cffff75f77c32⟩,
  ⟨2, 40, 0xfff8dcc1736c00016d9c4d32⟩,
  ⟨2, 40, 0xfffde9dc086c0000f66ab332⟩,
  ⟨2, 40, 0xfffec658026c0000b9e6fc32⟩,
  ⟨3, 40, 0xffffd980b76c000dd974d83300001f27ce32⟩,
  ⟨2, 40, 0xfffe81870f6d000094128633⟩,
  ⟨3, 40, 0xfffe84864b6effffc9eb936d00005ed1b734⟩,
  ⟨2, 40, 0xfffe85e9cb6f00004baba134⟩,
  ⟨4, 40, 0x9bcf7571ffff8136847000017b827535000019464634⟩,
  ⟨2, 25, 0x2f6852ee47e08dc35⟩,
  ⟨3, 28, 0x1bb0367418b07e97389ba82036⟩,
  ⟨2, 24, 0x55fc5d748a4b1836⟩,
  ⟨2, 25, 0x3c11208e97e1bff36⟩,
  ⟨2, 25, 0x278d716e8a0c31e36⟩,
  ⟨3, 40, 0x22e86a874fff7bf4f8137000087a49d36⟩,
  ⟨2, 40, 0xffff2e9fdf74ffff0352f037⟩,
  ⟨2, 40, 0xfffea542c674fffd5de97937⟩,
  ⟨2, 40, 0xb1cc6fc1375fffc9c109737⟩,
  ⟨2, 40, 0xfffdfd160d75fffd50ee0a37⟩,
  ⟨3, 40, 0x75c0da615d76ffffc2fc8b75ffffde8ea538⟩,
  ⟨2, 40, 0xffff5441c476ffff6fe4c738⟩,
  ⟨4, 40, 0x85478b277ffffcc54df76ffffbf9c8b398e70e601bc38⟩,
  ⟨2, 40, 0xffeaef9eff78fff975d8a539⟩,
  ⟨2, 40, 0x3688bae79ffff3c68bf3a⟩,
  ⟨2, 40, 0xffe97cb52379fffef0b4493a⟩,
  ⟨2, 40, 0x36356297afffe58c65c3a⟩,
  ⟨2, 40, 0xfffcc2bc957a0000d86a393a⟩,
  ⟨2, 30, 0xdccf57edec0a85c003a⟩,
  ⟨2, 40, 0xfffcda2fad7b0000896cb33a⟩,
  ⟨4, 40, 0x100cb107ddc448369bd7c00038b57563b00001b65283a⟩,
  ⟨2, 24, 0x8aee047e86c99f3b⟩,
  ⟨3, 40, 0x29d6a97f0002009c227efffe8064ed3c⟩,
  ⟨2, 38, 0x2d0e8c5fe861e2ab073c⟩,
  ⟨2, 27, 0x813ac6bfc41f3423c⟩,
  ⟨2, 40, 0xfffc82dff87f8736ac4f463c⟩,
  ⟨2, 40, 0xfffe68e9077f0002fa38ec3c⟩,
  ⟨2, 40, 0xfffefa63267f00017bd7ab3c⟩,
  ⟨2, 40, 0x6450fbb7f9540aaf2f03d⟩,
  ⟨2, 40, 0xda54dd1f227f000202b64b3d⟩,
  ⟨2, 24, 0x82ef1d807fb6ae3d⟩,
  ⟨3, 39, 0x7df20a0409543b1d0c0486fcc81c93e⟩,
  ⟨2, 23, 0x30e75740e277533e⟩,
  ⟨3, 40, 0x17e0647b4f81fff9d10fec400000d7e2c73f⟩
]

def highOO : List SparseRow := [
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨3, 17, 0x43378ae27105577731c⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨2, 17, 0x335065b448b1d⟩,
  ⟨3, 17, 0x70c00b7f7fa55929d1d⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨4, 17, 0xd3952cfab5963ccf257f8b02a⟩,
  ⟨9, 19, 0x3a0c05a7db9cb33c4e1613f48a1113d24153c825b1b488b2952395e68392a⟩,
  ⟨10, 20, 0x1ee575b439d55a4e884596a38d582e09b4212484412eefe2d56ee02c69be62b87bb12a⟩,
  ⟨10, 21, 0x47f54b65d43d5a3a927acaa85b560606ee84129e441243da16a62220b1c1468575ec102a⟩,
  ⟨6, 20, 0x967e857b661f567bb11555edf75412dc44023c193f⟩,
  ⟨5, 19, 0x63c0057f5630ad7a2bd562fff2a13fe140⟩,
  ⟨6, 19, 0x2f7502beeefa56abd04aaf85d1509f78201fca13f⟩,
  ⟨4, 19, 0x79ebcaf1224559bf792a9238740⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨2, 18, 0x9daad666f7d58⟩,
  ⟨3, 17, 0x548c96af118b3633158⟩,
  ⟨4, 17, 0x80b12bbf01d5a149eaaecbd54⟩,
  ⟨4, 18, 0x935755e1c99568165155cba354⟩,
  ⟨1, 17, 0x17ea857⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨5, 19, 0x1f76f6743a56ccbc741697f52accbedd58⟩,
  ⟨3, 19, 0x11bf616a48ba2ceb2cb58⟩,
  ⟨4, 20, 0x211ba5b4e5135a506aa5995c0358⟩,
  ⟨6, 19, 0xa9bbb92160e6645304b744de56aab122cfe99c58⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨3, 18, 0x171af72930a19dfbc466⟩,
  ⟨1, 18, 0x25c0972⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩
]

def highOnes : SparseRow := ⟨130, 10, 0x77e05af808b1fded7e999f6577cca9ef4e7ad59e67c78939dddc765d1d69174a45ce9172a49c69270a45be836e9fdb6816c635ae4e6aa59a69268a4d9e9366a61969264a458e8c6286d854e606097db85e99976855ca456e935aa4d669458a4d5e9356a49569154a354e70528e945b4506493d724e52d358a4c7352d7b4a615259f489851e6646a2d168e44a3d0e9242a39068f40a44fe8f3ea34f68b3c9b0ee673a670e584385e4ddcf36634d54b345cccd92326d0c635309b4be8c2ea48b6932ca4cae942aa4ca69328a489e8f26a18966d246e08d8022538861720a2c7e911ea4876981ca4c6e931aa40668f1893c5d90169ec567c14a0c4e8f12a44469110a383e8f0ea5835750c7642e4e0a9f0275708d201f29069601663047ac0e2d026b805de00⟩
def highYhm : SparseRow := ⟨71, 32, 0x1d1388100023ff3800000797c7f00008cdb7e00005af27d0003dda375000061c273000063557200007ae86c000274516b00007d306a0000e34b6100128803602e6db7ec5f180249445e0000bd095d0000785e5c000067d45b000063d55a000071a0530000a850520001127051240576cc50958d360d4f55313d024e79a6442d4d320354d34c00047f004b2474c7254a70654dfc4932a0613b480000c6af470000b90a4600006df545000066e04400006678430000706b3e00006c8e3d000070603c0000b2823b0000bb793a2e15d87b396f76804338243b2b60370003fdf4362ddf0b42357d28a5ac3451d1e3b83392fd8eef3221f4f9193100012d42300000a5262f00006d7e2e00006ef02600007a26250000afe42419eb60832332b7cb2e22000e2b5c210000e7db200000811517000234c01600008095150000673a1000006a480f00040bd80c000064e00400009bf403000073650200025a75010002164c00⟩
def highOhm : SparseRow := ⟨26, 26, 0x59dd65ee83dc797a0e662c5e400637e740018a21c00062216f0019011b8006acb650018cf19000636c6300187198800648d57001a0810400636c40001a93ca80064111f001a1607800685a1d001bc907000697813001a574480066f81100185a834a5f0e20817e1d101c2a307c06⟩

def highHints : List SparseRow := [
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨1, 17, 0x1205c1b⟩,
  ⟨3, 17, 0x548389e4d9e35947119⟩,
  ⟨2, 17, 0x3d68237eff61a⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨1, 17, 0x10f061b⟩,
  ⟨1, 18, 0x246f01a⟩,
  ⟨0, 1, 0x0⟩,
  ⟨2, 18, 0x98b20a6086d27⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨6, 18, 0x7449d59f27555a7071521e625382a98a273f127⟩,
  ⟨7, 20, 0x36fbd5740ffa563f9a8553b235542e4823f4fd5c29b47f428⟩,
  ⟨7, 20, 0x475955751905564976b5536b7554169ae402c3fd3f8276429⟩,
  ⟨6, 19, 0x341d7abd6aaf5688bceaac5c1150a6b0a0240483f⟩,
  ⟨8, 20, 0x3f18b5a3d6ed59695fa582500c4210faf412fd3a2d8a5a42cc6a0d2b⟩,
  ⟨8, 21, 0xf85cad91f78568888b0b25b9ca5814a1a21047d75048c7805bc6e1f2c⟩,
  ⟨6, 19, 0x108b0adcc3735a89becb33391d615849a1506172d⟩,
  ⟨6, 18, 0xacf656ff4915ac8df96743f158dc661090bb62e⟩,
  ⟨1, 17, 0x13a355b⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨1, 18, 0x3586f3f⟩,
  ⟨2, 18, 0xad405525b4c40⟩,
  ⟨2, 17, 0x25c02af475d56⟩,
  ⟨3, 17, 0x4f4c5662f00b1bbe742⟩,
  ⟨4, 18, 0xe113d6af28c59a603162ae1e43⟩,
  ⟨2, 18, 0xae3596dd7b65a⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨1, 17, 0x18ce254⟩,
  ⟨3, 19, 0xd77295e4197ab5b02c55⟩,
  ⟨2, 21, 0x1087aeaf33abe56⟩,
  ⟨1, 20, 0xb8f1957⟩,
  ⟨0, 1, 0x0⟩,
  ⟨3, 20, 0x3178266627d45a93f8a59⟩,
  ⟨2, 20, 0x262f15b9742f5a⟩,
  ⟨3, 18, 0x2570872cf4f19aeb005b⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨1, 18, 0x2b0c771⟩,
  ⟨3, 19, 0xa9309c9b82338c3d2c68⟩,
  ⟨1, 18, 0x362e372⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩,
  ⟨0, 1, 0x0⟩
]

def highDirections : List Nat := [
  0x300601d80007e00001e0000000000,
  0x80700400001e0000000000000000,
  0x0,
  0x2800000000,
  0x0,
  0x0,
  0x3,
  0x1,
  0x0,
  0x200000200000e00000000,
  0x80000000,
  0x200,
  0x301,
  0x0,
  0x7001602,
  0x800f01,
  0x800000c00600,
  0x400,
  0x600,
  0x700000400000000300,
  0x300000200000000180,
  0x0,
  0x0,
  0x0,
  0x4000000000018004,
  0x3,
  0x1,
  0xe00000000001000,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x1000080001,
  0x400000000000000000180001,
  0x10000000c00000c0003f,
  0x7e0000300001f,
  0x3e0000780000f,
  0x1e00003000007,
  0xe00001000003,
  0x600000000001,
  0x0,
  0x0,
  0x100000000000,
  0x180000100000,
  0x1c0000080000,
  0x1e0000080000,
  0xf0000040000,
  0xf8000200000,
  0xbc000000000,
  0x80000000000,
  0x40001000000,
  0x800000740026200003,
  0x40400300028000001,
  0x20040001c000000,
  0x60000000,
  0xe000000,
  0x3f80001f,
  0x1e00001d,
  0xf80001e,
  0x7c0000f,
  0x3e00007,
  0x1e00003,
  0xf00000,
  0x600000,
  0xc00001,
  0xe00000,
  0x600000f00000,
  0x300600780000,
  0x1805003c0000,
  0x800801e0000,
  0x20040070000,
  0x700e01f8000,
  0x300700fc000,
  0x100400f8000,
  0x802003a000,
  0x20000,
  0x380009,
  0x200007c001b,
  0x1003e0007,
  0x801e007f,
  0x400e003f,
  0x1f,
  0xf,
  0x7,
  0x3,
  0x1,
  0x0,
  0x2000000,
  0x1000000,
  0x2800,
  0x401400,
  0x600a00,
  0x100100,
  0x100000,
  0x0,
  0x280e01,
  0x0,
  0x7,
  0x3,
  0x1,
  0x0,
  0x0,
  0x0,
  0x100,
  0x80,
  0x0,
  0x2001,
  0x0,
  0x7,
  0x3,
  0x1,
  0x0,
  0x0,
  0x1,
  0x0,
  0x0,
  0x38,
  0x14,
  0x1,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0
]

def highConstantRows : List Int := [
  -7366966293441600, -308746776000, -5956396479446400, -243762177600, -1115277221286000, -791603619120000, -1319611218507600, -3958349567108400, -3202162812465600, -975818727600,
  -1242120972968400, -11874750091519200, -258527980800, -4515265574438400, -306656374800, -1318217554954800, -312548372400, -563356904400, -1319259188958000, -434676909600,
  -2089011345600, -7648940703350400, -298758412800, -2837127550123200, -274099659300, -297223865912400, -331244326200, -349882111200, -330157141386000, -326362113600,
  -328454746500, -351029400000, -2136326376000, -238287283200, -504007396800, -237994200000, -358284753600, -259028937600, -1249066224000, -332876721600,
  -384023241600, -628126695600, -307361418000, -674032389078000, -298325390400, -262719033600, -395435203200, -250025203200, -369622296000, -358125198000,
  -629456073600, -1364406332400, -481241673600, -483594921600, -5277120895094400, -281832331200, -534504345600, -239094052800, -384385483200, -308993702400,
  -5277841781832000, -1713870771744000, -519925735200, -825136164000, -9234171439813200, -9233628331000800, -785289003600, -514210910400, -1635831837667200, -5277847097798400,
  -310169846400, -384829310400, -238862577600, -532425590400, -283624992000, -5277005417520000, -463774468800, -480805887600, -1178817032400, -627777832800,
  -358585069200, -367013332800, -249919982400, -396779793600, -262457976000, -298736733600, -662337995552400, -309480441600, -632370511200, -384443638800,
  -333487956000, -1407636278400, -260054030400, -357767020800, -237955094400, -505335868800, -238246094400, -3027757761600, -352760568000, -329529994500,
  -326305658400, -330155659825200, -349750941600, -330610235100, -315654705546000, -273429418500, -2850332195760000, -298072929600, -7618419887539200, -2222938963200,
  -436587678000, -1319238071940000, -570751957200, -314784710400, -1318421743417200, -308997938400, -4541659918670400, -258312081600, -11874769966046400, -1457088125853600,
  -995041191600, -3113134351519200, -3958350162735600, -1319610395965200, -769620768193200, -1125393413533200, -244090526400, -5997565012852800, -308711448000, -7246301043288000
]

def sparseAt (rows : List SparseRow) (i j : Nat) : Nat :=
  (rows[i]?.map fun row => row.entry j).getD 0

def highHint (i j : Nat) : Nat := highWeightScale.toNat * sparseAt highHints i j

def highPrefer (i j : Nat) : Bool := digit (highDirections[i]?.getD 0) 1 (j-i-1) == 1

def highRetained : Retained where
  o := fun i => highOnes.entry i
  oo := fun i j => sparseAt highOO i j
  ml := 4423
  hm := 12967
  mhm := 20288193324
  yhm := fun i => highYhm.entry i
  ohm := fun i => highOhm.entry i

end Erdos1186Port.H3High

end

section

/- Real lower bound from the integer G24 branch weights. -/

namespace Erdos1186Port.H3High

open Finset Erdos1186Port.Shared.Erdos1186Region2 Erdos1186Port.H3Forms
open scoped BigOperators

def highLength (i : ℕ) : ℤ := g24Length i

private def fullCorners (i j : ℕ) : Prop :=
  1 ≤ (2 * (g24Endpoint j + 1 : ℕ) - g24Endpoint (i+1) - 1 : ℤ) ∧
    (2 * (g24Endpoint (j+1) : ℤ) - (g24Endpoint i + 1 : ℕ) - 1) ≤ 1094

private instance (i j : ℕ) : Decidable (fullCorners i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

def branchComplement (i j : ℕ) : ℕ :=
  if fullCorners i j then highQ else min highQ (sparseAt highCuts i j)

private theorem branchComplement_le (i j : ℕ) : branchComplement i j ≤ highQ := by
  unfold branchComplement
  split
  · exact le_rfl
  · exact min_le_left _ _

def highA (i : ℕ) : ℤ :=
  (highD / 300304 : ℕ) * (digit g24AlphaWord 9 (min i (129-i)) : ℤ)

def highBeta (i : ℕ) : ℤ :=
  (highD / 1801824 : ℕ) * (digit g24BetaWord 9 (min i (129-i)) : ℤ)

def highPair (i j : ℕ) : ℤ := (if g24Sign i = g24Sign j then 1 else -1) *
    300 * (branchComplement i j : ℤ) * highLength i * highLength j

def highPairConstant (i j : ℕ) : ℤ :=
  if g24Sign i = g24Sign j then
    -75 * (branchComplement i j : ℤ) * (4 * highLength i * highLength j - g24Area4 i j)
  else -75 * ((highQ : ℤ) - branchComplement i j) * g24Area4 i j

def highObjectiveCoeffs : Coefficients where
  constant := highConstantRows.sum
  linear := highA
  pair := fun i j => highPair i j + if i = j then highBeta i else 0

def constantRowCheck (i : ℕ) : Bool := decide
  (((List.range 130).map (highPairConstant i)).sum = (highConstantRows[i]?.getD 0))

private theorem weighted_le_max (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t)*a + t*b ≤ max a b := by
  calc
    _ ≤ (1-t)*max a b + t*max a b := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
    _ = _ := by ring

private theorem highPair_le (i j : ℕ) (u v : ℝ) :
    (highPair i j : ℝ) * (u*v) + highPairConstant i j ≤ (highD : ℝ) * pairObjective i j u v := by
  let t := (branchComplement i j : ℝ) / (highQ : ℝ)
  let p := (g24Length i : ℝ) * g24Length j / 1096^2 * (u*v)
  let inside := (g24Area4 i j : ℝ) / (4 * 1096^2)
  let outside := (g24Length i : ℝ) * g24Length j / 1096^2 - inside
  have hQ : (0 : ℝ) < highQ := by norm_num [highQ]
  have hD : (0 : ℝ) ≤ highD := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hQ.le
  have ht1 : t ≤ 1 := (div_le_one hQ).mpr (by exact_mod_cast branchComplement_le i j)
  by_cases hs : g24Sign i = g24Sign j
  · have h : (highPair i j : ℝ) * (u*v) + highPairConstant i j =
        (highD : ℝ) * ((1-t)*0+t*(p-outside)) := by
      unfold highPair highPairConstant highLength
      rw [if_pos hs, if_pos hs]
      dsimp only [t,p,outside,inside]
      push_cast
      norm_num [highD,highQ]
      ring
    rw [h]
    change _ ≤ (highD : ℝ) * (if g24Sign i = g24Sign j then max 0 (p-outside) else max (-inside) (-p))
    rw [if_pos hs]
    exact mul_le_mul_of_nonneg_left (weighted_le_max _ _ t ht0 ht1) hD
  · have h : (highPair i j : ℝ) * (u*v) + highPairConstant i j =
        (highD : ℝ) * ((1-t)*(-inside)+t*(-p)) := by
      unfold highPair highPairConstant highLength
      rw [if_neg hs, if_neg hs]
      dsimp only [t,p,inside]
      push_cast
      norm_num [highD,highQ]
      ring
    rw [h]
    change _ ≤ (highD : ℝ) * (if g24Sign i = g24Sign j then max 0 (p-outside) else max (-inside) (-p))
    rw [if_neg hs]
    exact mul_le_mul_of_nonneg_left (weighted_le_max _ _ t ht0 ht1) hD

private theorem highA_real (i : ℕ) : (highA i : ℝ) = (highD : ℝ) * g24RealAlpha i := by
  unfold highA g24RealAlpha
  rw [show highD / 300304 = 1319413953331200 by decide +kernel]
  push_cast
  norm_num [highD]
  ring

private theorem highBeta_real (i : ℕ) : (highBeta i : ℝ) = (highD : ℝ) * g24RealBeta i := by
  unfold highBeta g24RealBeta
  rw [show highD / 1801824 = 219902325555200 by decide +kernel]
  push_cast
  norm_num [highD]
  ring

private theorem listSum_eq_sum_get (f : List ℤ) :
    f.sum = ∑ i ∈ range f.length, f[i]?.getD 0 := by
  induction f with
  | nil => simp
  | cons a f ih =>
    rw [List.length_cons, sum_range_succ']
    simp [ih, add_comm]

theorem highObjective_le (hConst : ∀ i < 130, constantRowCheck i = true) (y : ℕ → ℝ) :
    highObjectiveCoeffs.evaluate 130 y ≤ (highD : ℝ) * g24Objective y := by
  have hConstLen : highConstantRows.length = 130 := by decide +kernel
  have hc : ((highConstantRows.sum : ℤ) : ℝ) = ∑ i ∈ range 130, ∑ j ∈ range 130,
      (highPairConstant i j : ℝ) := by
    rw [listSum_eq_sum_get, hConstLen, Int.cast_sum]
    apply sum_congr rfl
    intro i hi
    have h := of_decide_eq_true (hConst i (mem_range.mp hi))
    rw [sum_map_range] at h
    rw [← h, Int.cast_sum]
  have hdiag (i j : ℕ) : (highObjectiveCoeffs.pair i j : ℝ) * (y i * y j) =
      (highPair i j : ℝ) * (y i * y j) +
      if i = j then (highBeta i : ℝ) * (y i)^2 else 0 := by
    by_cases hij : i = j
    · subst j
      simp [highObjectiveCoeffs, pow_two, add_mul]
    · simp [highObjectiveCoeffs, hij]
  have hdiagSum : (∑ i ∈ range 130, ∑ j ∈ range 130,
          if i = j then (highBeta i : ℝ) * (y i)^2 else 0) =
        ∑ i ∈ range 130, (highBeta i : ℝ) * (y i)^2 := by
    apply sum_congr rfl
    intro i hi
    simp [hi]
  have hp := sum_le_sum (s := range 130) (fun i _ =>
    sum_le_sum (s := range 130) (fun j _ => highPair_le i j (y i) (y j)))
  simp_rw [sum_add_distrib, ← mul_sum] at hp
  unfold Coefficients.evaluate evq g24Objective cellCount
  rw [show highObjectiveCoeffs.constant = highConstantRows.sum from rfl]
  simp_rw [hdiag, sum_add_distrib, hdiagSum, hc, show highObjectiveCoeffs.linear = highA from rfl,
    highA_real, highBeta_real, mul_add, mul_sum]
  have ha : (∑ x ∈ range 130, (highD : ℝ) * g24RealAlpha x * y x) =
      ∑ x ∈ range 130, (highD : ℝ) * (g24RealAlpha x * y x) :=
    sum_congr rfl (fun i _ => by ring)
  have hb : (∑ x ∈ range 130, (highD : ℝ) * g24RealBeta x * y x ^ 2) =
      ∑ x ∈ range 130, (highD : ℝ) * (g24RealBeta x * y x ^ 2) :=
    sum_congr rfl (fun i _ => by ring)
  rw [ha, hb]
  simp_rw [← mul_sum]
  linarith only [hp]

end Erdos1186Port.H3High

end

section

/- Soundness of the high certificate once its finite row tests pass. -/

namespace Erdos1186Port.H3High

open Finset Erdos1186Port.Shared.Erdos1186Region2 Erdos1186Port.H3Forms
open scoped BigOperators

def highKeptCoeffs : Coefficients where
  constant := keptC 130 highRetained
  linear := keptL 130 highLength highRetained
  pair := keptQ highLength highRetained

def highSurplus (t : Coefficients) : Coefficients :=
  surplus highObjectiveCoeffs highKeptCoeffs t highMatrix

private def highPairSum (t : Coefficients) (i j : ℕ) : ℤ :=
  (highObjectiveCoeffs.pair i j + highObjectiveCoeffs.pair j i) -
    2 * highMatrix (i + 1) (j + 1) -
    (highKeptCoeffs.pair i j + highKeptCoeffs.pair j i) -
    highWeightScale * (t.pair i j + t.pair j i)

def budgetCheck (t : Coefficients) (i : ℕ) : Bool :=
  decide (0 ≤ (highObjectiveCoeffs.linear i - 2 * highMatrix 0 (i + 1) -
    highKeptCoeffs.linear i - highWeightScale * t.linear i) -
    ((List.range 130).map
      (Erdos1186Port.H3Low.yoOfSum (fun a => (highSurplus t).pair a a)
        (highPairSum t) highHint highPrefer i)).sum)

private theorem budgetCheck_nonneg (t : Coefficients) (i : ℕ) (h : budgetCheck t i = true) :
    0 ≤ rowBudget 130 (highSurplus t) highHint highPrefer i := by
  have hSym : ∀ a b, highMatrix a b = highMatrix b a := by
    intro a b; unfold highMatrix highResidual
    rw [residualEntry_symm 536870912 highResidualDiagonal highResidualRows a b,
      Nat.min_comm a b, Nat.max_comm a b]
  have h' := of_decide_eq_true h
  have hlin : (highSurplus t).linear i =
      highObjectiveCoeffs.linear i - 2 * highMatrix 0 (i + 1) -
        highKeptCoeffs.linear i - highWeightScale * t.linear i := by
    simp only [highSurplus, surplus, hSym (i + 1) 0]; ring
  have hmap : ∀ j ∈ List.range 130,
      Erdos1186Port.H3Low.yoOfSum (fun a => (highSurplus t).pair a a)
        (highPairSum t) highHint highPrefer i j =
      Erdos1186Port.H3Low.yo (highSurplus t).pair highHint highPrefer i j := by
    intro j _
    exact Erdos1186Port.H3Low.yoOfSum_eq_yo (highSurplus t).pair (fun a => (highSurplus t).pair a a) (highPairSum t) highHint highPrefer (fun _ => rfl) (fun a b => by
      simp only [highPairSum, highSurplus, surplus, hSym (b + 1) (a + 1)]; ring) i j
  rw [rowBudget, hlin, ← List.map_congr_left hmap]
  exact h'

def dominanceCheck (i : ℕ) : Bool := residualCheck 131 highResidual i

private theorem kept_nonneg (y : ℕ → ℝ) (hy : ∀ i < 130, 0 ≤ y i ∧ y i ≤ 1)
    (hm0 : (3/10 : ℝ) ≤ g24Mass y) (hm1 : g24Mass y ≤ (2/5 : ℝ)) :
    0 ≤ highKeptCoeffs.evaluate 130 y := by
  have hm : (Rr : ℝ) * g24Mass y = ∑ i ∈ range 130, ((20*highLength i : ℤ) : ℝ) * y i := by
    unfold g24Mass cellCount Rr
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold highLength
    push_cast
    ring
  have hkeep := keptTable_nonneg 130 highLength highRetained
    (fun _ _ => by unfold highRetained; positivity)
    (fun _ _ _ _ => by unfold highRetained; positivity)
    (by decide) (by decide) (by decide)
    (fun _ _ => by unfold highRetained; positivity)
    (fun _ _ => by unfold highRetained; positivity)
  change 0 ≤ evq 130 (keptC 130 highRetained) (keptL 130 highLength highRetained)
    (keptQ highLength highRetained) y
  rw [kept_evq 130 highLength highRetained (g24Mass y) y hm]
  exact mul_nonneg (by norm_num [highWeightScale])
    (FD.FSr_nonneg _ hkeep _ _ _ _ hy hm0 hm1)

theorem high_box_of_checks (t : Coefficients)
    (hPack : ∀ i < 131, highPack.check i = true)
    (ht : ∀ y : ℕ → ℝ, (∀ i < 130, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ t.evaluate 130 y)
    (hConst : ∀ i < 130, constantRowCheck i = true)
    (hDom : ∀ i < 131, dominanceCheck i = true)
    (hBudget : ∀ i < 130, budgetCheck t i = true) (hZero : (highSurplus t).constant = 0)
    (y : ℕ → ℝ) (hy : ∀ i < 130, 0 ≤ y i ∧ y i ≤ 1)
    (hm0 : (3/10 : ℝ) ≤ g24Mass y) (hm1 : g24Mass y ≤ (2/5 : ℝ)) :
    0 ≤ g24Objective y := by
  have hSym : ∀ i j, highResidual i j = highResidual j i :=
    residualEntry_symm 536870912 highResidualDiagonal highResidualRows
  have hMatSym : ∀ i j, highMatrix i j = highMatrix j i := by
    intro i j
    unfold highMatrix
    rw [hSym i j, Nat.min_comm i j, Nat.max_comm i j]
  have hPSD : 0 ≤ Erdos1186Port.H3PSD.quadratic (range 131) (fun i j => (highMatrix i j : ℝ))
      (fun k => if k = 0 then 1 else y (k - 1)) := by
    refine Erdos1186Port.H3PSD.intQuadratic_nonneg (range 131) (range 131) 1 (by decide)
      highMatrix highPack.val (fun i _ j _ => hMatSym i j) ?_ _
    intro i hi
    have hi' : i < 131 := mem_range.mp hi
    have hR (j : ℕ) (hj : j < 131) :
        Erdos1186Port.H3PSD.intResidual (range 131) 1 highMatrix highPack.val i j = highResidual i j := by
      simp only [Erdos1186Port.H3PSD.intResidual, one_mul, highMatrix,
        highPack.dot_symm_correct (by decide) (by decide +kernel) hPack hi' hj,
        show highPack.n = 131 from rfl]
      ring
    rw [hR i hi']
    have hsum_eq : ∑ j ∈ range 131,
        |Erdos1186Port.H3PSD.intResidual (range 131) 1 highMatrix highPack.val i j| =
        ∑ j ∈ range 131, |highResidual i j| :=
      sum_congr rfl fun j hj => by rw [hR j (mem_range.mp hj)]
    rw [hsum_eq]
    have h := of_decide_eq_true (hDom i hi')
    push_cast at h
    simpa only [List.map_map, Function.comp_apply, sum_map_range, Int.natCast_natAbs] using h
  have hMain := high_decomposition 130 highObjectiveCoeffs highKeptCoeffs t highMatrix
    hMatSym highHint highPrefer hZero y
  change _ = _ + _ + _ + (evq 130 0 (rowBudget 130 (highSurplus t) highHint highPrefer)
    (Erdos1186Port.H3Low.yy (highSurplus t).pair) y + _) at hMain
  have hYY : 0 ≤ evq 130 0 (rowBudget 130 (highSurplus t) highHint highPrefer)
      (Erdos1186Port.H3Low.yy (highSurplus t).pair) y := by
    unfold evq
    rw [Int.cast_zero, zero_add]
    apply add_nonneg
    · apply sum_nonneg
      intro i hi
      exact mul_nonneg (by exact_mod_cast budgetCheck_nonneg t i (hBudget i (mem_range.mp hi)))
        (hy i (mem_range.mp hi)).1
    · exact sum_nonneg fun i hi => sum_nonneg fun j hj =>
        mul_nonneg (by exact_mod_cast Erdos1186Port.H3Low.yy_nonneg (highSurplus t).pair i j)
          (mul_nonneg (hy i (mem_range.mp hi)).1 (hy j (mem_range.mp hj)).1)
  have hYO : 0 ≤ ∑ i ∈ range 130, ∑ j ∈ range 130,
      (Erdos1186Port.H3Low.yo (highSurplus t).pair highHint highPrefer i j : ℝ) * (y i * (1-y j)) := by
    exact sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (by exact_mod_cast Erdos1186Port.H3Low.yo_nonneg (highSurplus t).pair highHint highPrefer i j)
        (mul_nonneg (hy i (mem_range.mp hi)).1 (sub_nonneg.mpr (hy j (mem_range.mp hj)).2))
  have h : 0 ≤ highObjectiveCoeffs.evaluate 130 y := by
    rw [hMain]
    exact add_nonneg (add_nonneg (add_nonneg hPSD (kept_nonneg y hy hm0 hm1))
      (mul_nonneg (by norm_num [highWeightScale]) (ht y hy))) (add_nonneg hYY hYO)
  exact nonneg_of_mul_nonneg_right (h.trans (highObjective_le hConst y)) (by norm_num [highD])

end Erdos1186Port.H3High

end

section

/-
Copyright 2026 Chandler Snively. Apache License, Version 2.0.
Adapted from P1186ExCertTri.lean and the quadratic polynomial operations in
P1186ExCertLib.lean, erdos-1186 v1.0.0 commit
0b0155ead09841892690b9f9c469d1ff0edaff4c.
https://github.com/dreadpiratechan/erdos-1186/tree/v1.0.0
The underlying mathematical argument is due to Carlos Toledo.
Changes isolate the triangle terms and exact coefficient semantics from the
upstream certificate loader. Numerical data are licensed separately under
CC BY 4.0 and do not appear in this module.
-/

namespace Erdos1186Port.H3Tri

open Finset
open scoped BigOperators

/-- `c0 + Σ l_i y_i + Σ_{ij} q_ij y_i y_j`. -/
noncomputable def evq (n : ℕ) (c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) : ℝ :=
  (c0 : ℝ) + ∑ i ∈ range n, (l i : ℝ) * y i + ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)

theorem evq_add (n : ℕ) (c0 c0' : ℤ) (l l' : ℕ → ℤ) (q q' : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    evq n (c0 + c0') (fun i => l i + l' i) (fun i j => q i j + q' i j) y
      = evq n c0 l q y + evq n c0' l' q' y := by
  unfold evq
  push_cast
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem evq_neg (n : ℕ) (c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    evq n (-c0) (fun i => -l i) (fun i j => -q i j) y = -evq n c0 l q y := by
  unfold evq
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem evq_smul (n : ℕ) (u c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    (u : ℝ) * evq n c0 l q y = evq n (u * c0) (fun i => u * l i) (fun i j => u * q i j) y := by
  unfold evq
  have h1 : (u : ℝ) * ∑ i ∈ range n, (l i : ℝ) * y i = ∑ i ∈ range n, ((u * l i : ℤ) : ℝ) * y i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have h2 : (u : ℝ) * ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, ((u * q i j : ℤ) : ℝ) * (y i * y j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [mul_add, mul_add, h1, h2]
  push_cast
  ring

/- ### One triangle -/

structure TriT where
  i : ℕ
  j : ℕ
  k : ℕ
  s1 : ℤ
  s2 : ℤ
  s3 : ℤ
  w : ℤ

def TriT.ok (n : ℕ) (t : TriT) : Bool :=
  decide (t.i < n ∧ t.j < n ∧ t.k < n ∧ (t.s1 = 1 ∨ t.s1 = -1) ∧ (t.s2 = 1 ∨ t.s2 = -1) ∧
    (t.s3 = 1 ∨ t.s3 = -1) ∧ t.s1 * t.s2 * t.s3 = 1 ∧ 0 ≤ t.w)

noncomputable def triv (t : TriT) (y : ℕ → ℝ) : ℝ :=
  1 + (t.s1 : ℝ) * ((1 - 2 * y t.i) * (1 - 2 * y t.j)) + (t.s2 : ℝ) * ((1 - 2 * y t.j) * (1 - 2 * y t.k))
    + (t.s3 : ℝ) * ((1 - 2 * y t.i) * (1 - 2 * y t.k))

theorem tri_ineq (u v w : ℝ) (s1 s2 s3 : ℤ) (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (hw1 : -1 ≤ w) (hw2 : w ≤ 1) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1)
    (hp : s1 * s2 * s3 = 1) :
    0 ≤ 1 + (s1 : ℝ) * (u * v) + (s2 : ℝ) * (v * w) + (s3 : ℝ) * (u * w) := by
  have pu : 0 ≤ 1 + u := by linarith
  have mu : 0 ≤ 1 - u := by linarith
  have pv : 0 ≤ 1 + v := by linarith
  have mv : 0 ≤ 1 - v := by linarith
  have pw : 0 ≤ 1 + w := by linarith
  have mw : 0 ≤ 1 - w := by linarith
  have A := mul_nonneg (mul_nonneg pu pv) pw
  have B := mul_nonneg (mul_nonneg mu mv) mw
  have C := mul_nonneg (mul_nonneg pu pv) mw
  have D := mul_nonneg (mul_nonneg mu mv) pw
  have E := mul_nonneg (mul_nonneg pu mv) mw
  have F := mul_nonneg (mul_nonneg mu pv) pw
  have G := mul_nonneg (mul_nonneg pu mv) pw
  have H := mul_nonneg (mul_nonneg mu pv) mw
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    first
    | (exfalso; norm_num at hp; done)
    | (push_cast; nlinarith [A, B, C, D, E, F, G, H])

theorem triv_nonneg (t : TriT) (n : ℕ) (ht : t.ok n = true) (y : ℕ → ℝ) (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ 1) :
    0 ≤ triv t y := by
  unfold TriT.ok at ht
  obtain ⟨hi, hj, hk, h1, h2, h3, hp, _⟩ := of_decide_eq_true ht
  obtain ⟨a0, a1⟩ := hy t.i hi
  obtain ⟨b0, b1⟩ := hy t.j hj
  obtain ⟨c0, c1⟩ := hy t.k hk
  unfold triv
  exact tri_ineq (1 - 2 * y t.i) (1 - 2 * y t.j) (1 - 2 * y t.k) t.s1 t.s2 t.s3 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) h1 h2 h3 hp

/- ### Coefficients of one triangle in `evq` -/

def tc (t : TriT) : ℤ := 1 + t.s1 + t.s2 + t.s3

def tl (t : TriT) (a : ℕ) : ℤ :=
  -2 * ((if a = t.i then t.s1 + t.s3 else 0) + (if a = t.j then t.s1 + t.s2 else 0)
    + (if a = t.k then t.s2 + t.s3 else 0))

def tq (t : TriT) (a b : ℕ) : ℤ :=
  4 * ((if a = t.i ∧ b = t.j then t.s1 else 0) + (if a = t.j ∧ b = t.k then t.s2 else 0)
    + (if a = t.i ∧ b = t.k then t.s3 else 0))

theorem sum_if_eq (n i : ℕ) (hi : i < n) (f : ℕ → ℝ) :
    ∑ a ∈ range n, (if a = i then f a else 0) = f i := by
  rw [Finset.sum_ite_eq']
  simp [hi]

theorem sum2_if (n i j : ℕ) (hi : i < n) (hj : j < n) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ range n, ∑ b ∈ range n, (if a = i ∧ b = j then f a b else 0) = f i j := by
  have : ∀ a b : ℕ, (if a = i ∧ b = j then f a b else 0) = if a = i then (if b = j then f a b else 0) else 0 := by
    intro a b
    by_cases h1 : a = i <;> by_cases h2 : b = j <;> simp [h1, h2]
  simp only [this]
  have e : ∀ a ∈ range n, ∑ b ∈ range n, (if a = i then (if b = j then f a b else 0) else 0)
      = if a = i then f a j else 0 := by
    intro a _
    by_cases h1 : a = i
    · simp only [h1, if_true]
      rw [Finset.sum_ite_eq']
      simp [hj]
    · simp [h1]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  simp [hi]

theorem evq_tri (n : ℕ) (t : TriT) (hi : t.i < n) (hj : t.j < n) (hk : t.k < n) (y : ℕ → ℝ) :
    evq n (tc t) (tl t) (tq t) y = triv t y := by
  unfold evq
  have hl : ∑ a ∈ range n, ((tl t a : ℤ) : ℝ) * y a
      = (∑ a ∈ range n, (if a = t.i then -2 * ((t.s1 : ℝ) + t.s3) * y a else 0))
        + (∑ a ∈ range n, (if a = t.j then -2 * ((t.s1 : ℝ) + t.s2) * y a else 0))
        + (∑ a ∈ range n, (if a = t.k then -2 * ((t.s2 : ℝ) + t.s3) * y a else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    unfold tl
    push_cast
    split_ifs <;> ring
  have hq : ∑ a ∈ range n, ∑ b ∈ range n, ((tq t a b : ℤ) : ℝ) * (y a * y b)
      = (∑ a ∈ range n, ∑ b ∈ range n, (if a = t.i ∧ b = t.j then 4 * (t.s1 : ℝ) * (y a * y b) else 0))
        + (∑ a ∈ range n, ∑ b ∈ range n, (if a = t.j ∧ b = t.k then 4 * (t.s2 : ℝ) * (y a * y b) else 0))
        + (∑ a ∈ range n, ∑ b ∈ range n, (if a = t.i ∧ b = t.k then 4 * (t.s3 : ℝ) * (y a * y b) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    unfold tq
    push_cast
    split_ifs <;> ring
  rw [hl, hq, sum_if_eq n t.i hi, sum_if_eq n t.j hj, sum_if_eq n t.k hk,
    sum2_if n t.i t.j hi hj (fun a b => 4 * (t.s1 : ℝ) * (y a * y b)),
    sum2_if n t.j t.k hj hk (fun a b => 4 * (t.s2 : ℝ) * (y a * y b)),
    sum2_if n t.i t.k hi hk (fun a b => 4 * (t.s3 : ℝ) * (y a * y b))]
  unfold triv tc
  push_cast
  ring

/- ### Sums over a list of triangles -/

def cS (ts : List TriT) : ℤ := (ts.map (fun t => t.w * tc t)).sum
def lS (ts : List TriT) (a : ℕ) : ℤ := (ts.map (fun t => t.w * tl t a)).sum
def qS (ts : List TriT) (a b : ℕ) : ℤ := (ts.map (fun t => t.w * tq t a b)).sum

theorem evq_triS (n : ℕ) (y : ℕ → ℝ) : ∀ ts : List TriT, (∀ t ∈ ts, t.ok n = true) →
    evq n (cS ts) (lS ts) (qS ts) y = (ts.map (fun t => (t.w : ℝ) * triv t y)).sum
  | [], _ => by simp [cS, lS, qS, evq]
  | t :: ts, h => by
      have ht : t.ok n = true := h t (by simp)
      have hts : ∀ s ∈ ts, s.ok n = true := fun s hs => h s (by simp [hs])
      have ih := evq_triS n y ts hts
      unfold TriT.ok at ht
      obtain ⟨hi, hj, hk, _⟩ := of_decide_eq_true ht
      have e1 := evq_tri n t hi hj hk y
      have e2 := evq_smul n t.w (tc t) (tl t) (tq t) y
      have e3 := evq_add n (t.w * tc t) (cS ts) (fun a => t.w * tl t a) (lS ts) (fun a b => t.w * tq t a b)
        (qS ts) y
      have hc : cS (t :: ts) = t.w * tc t + cS ts := by simp [cS]
      have hl : lS (t :: ts) = fun a => t.w * tl t a + lS ts a := by funext a; simp [lS]
      have hq : qS (t :: ts) = fun a b => t.w * tq t a b + qS ts a b := by funext a b; simp [qS]
      rw [hc, hl, hq, e3, ← e2, e1, ih]
      simp

theorem list_sum_nonneg_of (n : ℕ) (y : ℕ → ℝ) (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ 1) :
    ∀ ts : List TriT, (∀ t ∈ ts, t.ok n = true) → 0 ≤ (ts.map (fun t => (t.w : ℝ) * triv t y)).sum
  | [], _ => by simp
  | t :: ts, h => by
      have ht : t.ok n = true := h t (by simp)
      have hts : ∀ s ∈ ts, s.ok n = true := fun s hs => h s (by simp [hs])
      have ih := list_sum_nonneg_of n y hy ts hts
      have hw : (0 : ℝ) ≤ t.w := by
        unfold TriT.ok at ht
        obtain ⟨_, _, _, _, _, _, _, hw⟩ := of_decide_eq_true ht
        exact_mod_cast hw
      have := mul_nonneg hw (triv_nonneg t n ht y hy)
      simp only [List.map_cons, List.sum_cons]
      linarith


/-- The aggregate certificate polynomial is nonnegative on the real box. -/
theorem aggregate_nonneg (n : ℕ) (y : ℕ → ℝ)
    (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ 1) (ts : List TriT)
    (h : ∀ t ∈ ts, t.ok n = true) :
    0 ≤ evq n (cS ts) (lS ts) (qS ts) y := by
  rw [evq_triS n y ts h]
  exact list_sum_nonneg_of n y hy ts h

end Erdos1186Port.H3Tri

end

section

/-
Check one packed word per row of triangle coefficients. The word for one
triangle contains at most two occupied columns in an ordered row. Exact
equality of signed words determines the coefficients when they fit the base.
-/

namespace Erdos1186Port.H3Tri

/-- Little-endian packing with signed integer coefficients. -/
def pack (base : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + base * pack base n (fun i => f (i + 1))

private theorem pack_zero (base : ℤ) (n : ℕ) :
    pack base n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack, ih]

private theorem pack_affine (base : ℤ) (n : ℕ) (c : ℤ) (f g : ℕ → ℤ) :
    pack base n (fun i => c * f i + g i) = c * pack base n f + pack base n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
      simp only [pack, ih]
      ring

private theorem pack_add (base : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    pack base n (fun i => f i + g i) = pack base n f + pack base n g := by
  simpa only [one_mul] using pack_affine base n 1 f g

private theorem pack_mul (base : ℤ) (n : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    pack base n (fun i => c * f i) = c * pack base n f := by
  simpa only [add_zero, pack_zero] using pack_affine base n c f (fun _ => 0)

private theorem pack_single (base : ℤ) (n j : ℕ) (x : ℤ) (hj : j < n) :
    pack base n (fun i => if i = j then x else 0) = x * base ^ j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
        have he : (fun i : ℕ => if i + 1 = 0 then x else 0) = fun _ => 0 := by
          funext i
          simp
        simp only [pack, he, pack_zero, mul_zero, add_zero, pow_zero, mul_one, if_true]
    | succ j =>
        have he : (fun i : ℕ => if i + 1 = j + 1 then x else 0) =
            fun i => if i = j then x else 0 := by
          funext i
          simp
        have hj' : j < n := Nat.lt_of_succ_lt_succ hj
        change (if (0 : ℕ) = j + 1 then x else 0) +
          base * pack base n (fun i => if i + 1 = j + 1 then x else 0) = x * base ^ (j + 1)
        rw [he, ih j hj', pow_succ, if_neg (Ne.symm (Nat.succ_ne_zero j)), zero_add]
        ring

private theorem pack_masked_slot (base : ℤ) (n j : ℕ) (x : ℤ)
    (p : Prop) [Decidable p] (hj : j < n) :
    pack base n (fun i => if p ∧ i = j then x else 0) = if p then x * base ^ j else 0 := by
  by_cases hp : p
  · simpa only [hp, true_and, if_true] using pack_single base n j x hj
  · simp only [hp, false_and, if_false, pack_zero]

/-- A row contribution reads only the three edge positions in a triangle. -/
def trianglePairWord (base : ℤ) (row : ℕ) (t : TriT) : ℤ :=
  4 * ((if row = t.i then t.s1 * base ^ t.j else 0) +
    (if row = t.j then t.s2 * base ^ t.k else 0) +
    (if row = t.i then t.s3 * base ^ t.k else 0))

/-- Exactly one scan of the decoded triangle data per row. -/
def pairWord (base : ℤ) (row : ℕ) (ts : List TriT) : ℤ :=
  (ts.map fun t => t.w * trianglePairWord base row t).sum

/-- Keep the concrete kernel sums within the size of one decoding group. -/
def groupedSum (f : TriT → ℤ) (groups : List (List TriT)) : ℤ :=
  (groups.map fun ts => (ts.map f).sum).sum

theorem groupedSum_eq_flatten (f : TriT → ℤ) (groups : List (List TriT)) :
    groupedSum f groups = (groups.flatten.map f).sum := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
      change (group.map f).sum + groupedSum f groups =
        ((group ++ groups.flatten).map f).sum
      rw [ih, List.map_append, List.sum_append]

theorem groupedPairWord_eq (base : ℤ) (row : ℕ) (groups : List (List TriT)) :
    groupedSum (fun t => t.w * trianglePairWord base row t) groups =
      pairWord base row groups.flatten :=
  groupedSum_eq_flatten _ _

theorem groupedLinear_eq (row : ℕ) (groups : List (List TriT)) :
    groupedSum (fun t => t.w * tl t row) groups = lS groups.flatten row :=
  groupedSum_eq_flatten _ _

theorem groupedConstant_eq (groups : List (List TriT)) :
    groupedSum (fun t => t.w * tc t) groups = cS groups.flatten :=
  groupedSum_eq_flatten _ _

private theorem trianglePairWord_eq (base : ℤ) (n row : ℕ) (t : TriT)
    (hj : t.j < n) (hk : t.k < n) :
    pack base n (tq t row) = trianglePairWord base row t := by
  unfold tq trianglePairWord
  rw [pack_mul, pack_add, pack_add,
    pack_masked_slot base n t.j t.s1 _ hj,
    pack_masked_slot base n t.k t.s2 _ hk,
    pack_masked_slot base n t.k t.s3 _ hk]

theorem pairWord_eq (base : ℤ) (n row : ℕ) (ts : List TriT)
    (h : ∀ t ∈ ts, t.ok n = true) :
    pairWord base row ts = pack base n (qS ts row) := by
  induction ts with
  | nil => exact (pack_zero base n).symm
  | cons t ts ih =>
      have ht := h t (by simp)
      have hts : ∀ u ∈ ts, u.ok n = true := fun u hu => h u (List.mem_cons_of_mem _ hu)
      unfold TriT.ok at ht
      obtain ⟨_, hj, hk, _⟩ := of_decide_eq_true ht
      unfold pairWord
      simp only [List.map_cons, List.sum_cons]
      rw [show qS (t :: ts) row = (fun j => t.w * tq t row j + qS ts row j) by
        funext j
        simp [qS], pack_affine, trianglePairWord_eq base n row t hj hk]
      exact congrArg (t.w * trianglePairWord base row t + ·) (ih hts)

private theorem first_slot (radius x tail : ℤ) (hx : -radius ≤ x ∧ x < radius) :
    (x + (2 * radius) * tail + radius) % (2 * radius) = x + radius := by
  calc
    _ = (x + radius + tail * (2 * radius)) % (2 * radius) := by
      congr 1
      ring
    _ = (x + radius) % (2 * radius) := Int.add_mul_emod_self_right _ _ _
    _ = x + radius := Int.emod_eq_of_lt (by omega) (by omega)

/-- Equality of signed words can be checked before decoding each coefficient. -/
theorem pack_entries_eq {radius : ℤ} (hr : 0 < radius) {n : ℕ}
    {f g : ℕ → ℤ}
    (hf : ∀ i < n, -radius ≤ f i ∧ f i < radius)
    (hg : ∀ i < n, -radius ≤ g i ∧ g i < radius)
    (h : pack (2 * radius) n f = pack (2 * radius) n g) :
    ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => omega
  | succ n ih =>
      let ft := pack (2 * radius) n (fun i => f (i + 1))
      let gt := pack (2 * radius) n (fun i => g (i + 1))
      change f 0 + (2 * radius) * ft = g 0 + (2 * radius) * gt at h
      have hzero : f 0 = g 0 := by
        have hz := congrArg (fun a : ℤ => (a + radius) % (2 * radius)) h
        rw [first_slot radius _ _ (hf 0 (Nat.zero_lt_succ n)),
          first_slot radius _ _ (hg 0 (Nat.zero_lt_succ n))] at hz
        omega
      rw [hzero] at h
      have htail : ft = gt := mul_left_cancel₀ (by omega : 2 * radius ≠ 0)
        (add_left_cancel h)
      intro i hi
      cases i with
      | zero => exact hzero
      | succ i =>
          exact ih
            (f := fun j => f (j + 1)) (g := fun j => g (j + 1))
            (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj))
            (fun j hj => hg (j + 1) (Nat.succ_lt_succ hj))
            htail i (Nat.lt_of_succ_lt_succ hi)

def weightSum (ts : List TriT) : ℤ := (ts.map TriT.w).sum

private theorem tq_abs_le (n : ℕ) (t : TriT) (h : t.ok n = true) (i j : ℕ) :
    |tq t i j| ≤ 12 := by
  unfold TriT.ok at h
  obtain ⟨_, _, _, h1, h2, h3, _, _⟩ := of_decide_eq_true h
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp only [tq, h1, h2, h3] <;> split_ifs <;> norm_num

private theorem qS_abs_le (n : ℕ) (ts : List TriT)
    (h : ∀ t ∈ ts, t.ok n = true) (i j : ℕ) :
    |qS ts i j| ≤ 12 * weightSum ts := by
  induction ts with
  | nil => simp [qS, weightSum]
  | cons t ts ih =>
      have ht := h t (by simp)
      have hts : ∀ u ∈ ts, u.ok n = true := fun u hu => h u (List.mem_cons_of_mem _ hu)
      have hw : 0 ≤ t.w := by
        unfold TriT.ok at ht
        obtain ⟨_, _, _, _, _, _, _, hw⟩ := of_decide_eq_true ht
        exact hw
      change |t.w * tq t i j + qS ts i j| ≤ 12 * (t.w + weightSum ts)
      calc
        _ ≤ |t.w * tq t i j| + |qS ts i j| := abs_add_le _ _
        _ ≤ t.w * 12 + 12 * weightSum ts := by
          rw [abs_mul, abs_of_nonneg hw]
          exact add_le_add (mul_le_mul_of_nonneg_left (tq_abs_le n t (h t (by simp)) i j) hw) (ih hts)
        _ = _ := by ring

/-- The cached quadratic coefficients need just one checked word per row. -/
theorem quadratic_cache_eq (n : ℕ) (ts : List TriT) (cached : ℕ → ℕ → ℤ)
    (h : ∀ t ∈ ts, t.ok n = true) {radius : ℤ} (hr : 0 < radius)
    (hweight : 12 * weightSum ts < radius)
    (hcache : ∀ i < n, ∀ j < n, -radius ≤ cached i j ∧ cached i j < radius)
    (hrow : ∀ i < n, pairWord (2 * radius) i ts = pack (2 * radius) n (cached i)) :
    ∀ i < n, ∀ j < n, qS ts i j = cached i j := by
  intro i hi
  apply pack_entries_eq hr
  · intro j _
    have hj := (abs_lt.mp ((qS_abs_le n ts h i j).trans_lt hweight))
    exact ⟨hj.1.le, hj.2⟩
  · exact hcache i hi
  · rw [← pairWord_eq (2 * radius) n i ts h]
    exact hrow i hi

end Erdos1186Port.H3Tri

end
