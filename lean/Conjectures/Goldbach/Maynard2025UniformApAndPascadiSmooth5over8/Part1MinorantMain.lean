import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1MinorantDef

/-!
`Part1MinorantMain`: Construction of the explicit Harman minorant `harmanMinorant x δ n` on
`Icc 1 (16 * ⌊x⌋₊)` together with:
1. `harmanMinorant_le_prime`: pointwise prime minorant `≤ 1_{n ∈ I_n ∧ n.Prime}`,
2. `harmanMinorant_coprime_sum_ge`: zero-loss coprime-sum shortcut for all `q ≤ x^{1/2 + δ}`,
3. `harmanMinorant_main_lower`: `q`-free main-term lower bound `≥ (12 / 100) * x / Real.log x`.
-/

namespace MaynardPascadi.Part1MinorantMain

open Finset Filter Set Real Complex
open scoped BigOperators Classical
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part1Fund
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Harman
open MaynardPascadi.Part1ModClean
open MaynardPascadi.Part1MinorantChar
open MaynardPascadi.Part1MinorantAp
open MaynardPascadi.Part1MinorantDef

noncomputable section

/-! ### 1. Harman minorant parameters and 6 explicit components -/

def hNlo (x : ℝ) : ℕ := ⌊x / (Real.log x) ^ 2⌋₊
def hNhi (x : ℝ) : ℕ := ⌊x⌋₊
def hNmax (x : ℝ) : ℕ := 16 * hNhi x
def hZ0 (x : ℝ) : ℕ := harmanZ0 x
def hYa (x δ : ℝ) : ℕ := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
def hYb (x δ : ℝ) : ℕ := ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊
def hYlo (x δ : ℝ) : ℕ := ⌊x ^ ((1 : ℝ) / 2 - 5 * δ)⌋₊
def hYhi (x δ : ℝ) : ℕ := ⌊x ^ ((1 : ℝ) / 2 + 5 * δ)⌋₊
def hRsel (x : ℝ) : ℕ := ⌊x ^ ((1 : ℝ) / 200)⌋₊
def hKbrun (x : ℝ) : ℕ := ⌈20 * Real.log (Real.log x)⌉₊ + 1
def hEta (x : ℝ) : ℝ := 1 / (Real.log x) ^ 3
def hJgrid (x : ℝ) : ℕ := ⌈(Real.log x) ^ 3⌉₊ * (Nat.log 2 (2 * hNhi x) + 2)
def hJgap (x : ℝ) : ℕ := 10 * (Nat.log 2 (2 * hNhi x) + 2)

def hPa (x δ : ℝ) : Finset ℕ := (Finset.Icc (hZ0 x + 1) (hYa x δ)).filter Nat.Prime
def hUnf (x δ : ℝ) : Finset (Finset ℕ) := (hPa x δ).powerset.filter (IsUnfolded (hYa x δ) (hYb x δ))
def hLeaves (x δ : ℝ) : Finset (Finset ℕ) := (hPa x δ).powerset.filter (IsLeaf (hYa x δ) (hYb x δ))

/-- Component 1: Unfolded Type I with Brun pure sieve (`+` on even `|S|`, `-` on odd `|S|`). -/
def wUnf (x δ : ℝ) (n : ℕ) : ℝ :=
  if n ∈ Finset.Icc (hNlo x + 1) (hNhi x) then
    ∑ S ∈ hUnf x δ, (-1 : ℝ) ^ S.card *
      (if subsetProd S ∣ n then
        brunSieve (hZ0 x) (if Even S.card then 2 * hKbrun x - 1 else 2 * hKbrun x) (n / subsetProd S)
      else 0)
  else 0

/-- Geometric box sets for Step-1 Type II (`p ∈ (Y_a, Y_lo]` prime, `m = n / p` prime). -/
def step1T2Nset (x δ : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc (gLo (hYa x δ : ℝ) (hEta x) j + 1) (min (hYlo x δ) (gHi (hYa x δ : ℝ) (hEta x) j))).filter Nat.Prime

def step1T2Mset (x δ : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc ⌊(hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1)⌋₊
    ⌊(hNhi x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j⌋₊).filter Nat.Prime

/-- Component 2: Step-1 Type II outer geometric box covering (subtracted). -/
def wStep1T2 (x δ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (hJgrid x),
    ∑ m ∈ step1T2Mset x δ j, ∑ p ∈ step1T2Nset x δ j, if m * p = n then (1 : ℝ) else 0

/-- Smooth dyadic index range `J_m` and `1.1`-adic `P`-box for Gap 1B. -/
def gapPbox (x δ : ℝ) (P_all : Finset ℕ) (j : ℕ) : Finset ℕ :=
  P_all.filter (fun p =>
    gLo (hYlo x δ : ℝ) (1 / 10) j + 1 ≤ p ∧ p ≤ gHi (hYlo x δ : ℝ) (1 / 10) j)

def gapJset (x δ : ℝ) (j : ℕ) : Finset ℕ :=
  Finset.Icc
    (Nat.log 2 (max 1 ⌊(hNlo x : ℝ) / gPt (hYlo x δ : ℝ) (1 / 10) (j + 1)⌋₊))
    (Nat.log 2 (max 1 ⌊(hNhi x : ℝ) / gPt (hYlo x δ : ℝ) (1 / 10) j⌋₊))

/-- Components 3 & 4: Smoothed Selberg Gap 1B covering weight (subtracted). -/
def wGapSmooth (x δ : ℝ) (P_all : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (hJgap x),
    ∑ p ∈ gapPbox x δ P_all j,
      if p ∣ n then selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) else 0

def pStep1Gap (x δ : ℝ) : Finset ℕ :=
  (Finset.Icc (hYlo x δ + 1) ⌊Real.sqrt x⌋₊).filter Nat.Prime

def leavesGapOdd (x δ : ℝ) : Finset (Finset ℕ) :=
  (hLeaves x δ).filter (fun S => Odd S.card ∧ hYlo x δ < subsetProd S ∧ subsetProd S ≤ hYhi x δ)

def pGapOdd (x δ : ℝ) : Finset ℕ := (leavesGapOdd x δ).image subsetProd

/-- Geometric boxes for `Leaves_T2_lo` (`Y_a < subsetProd S ≤ Y_lo`). -/
def t2LoSbox (x δ : ℝ) (parPred : Finset ℕ → Prop) (i j : ℕ) : Finset (Finset ℕ) :=
  (hLeaves x δ).filter (fun S =>
    parPred (subsetParent S) ∧
    (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
      S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
    hYa x δ < subsetProd S ∧ subsetProd S ≤ hYlo x δ ∧
    gLo (hYa x δ : ℝ) (hEta x) j < subsetProd S ∧
      subsetProd S ≤ min (hYlo x δ) (gHi (hYa x δ : ℝ) (hEta x) j))

lemma mem_t2LoSbox {x δ : ℝ} {parPred : Finset ℕ → Prop} {i j : ℕ} {S : Finset ℕ} :
    S ∈ t2LoSbox x δ parPred i j ↔
      S ∈ hLeaves x δ ∧ parPred (subsetParent S) ∧
      (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
        S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
      hYa x δ < subsetProd S ∧ subsetProd S ≤ hYlo x δ ∧
      gLo (hYa x δ : ℝ) (hEta x) j < subsetProd S ∧
        subsetProd S ≤ min (hYlo x δ) (gHi (hYa x δ : ℝ) (hEta x) j) :=
  Finset.mem_filter

def t2LoNset (x δ : ℝ) (parPred : Finset ℕ → Prop) (i j : ℕ) : Finset ℕ :=
  (t2LoSbox x δ parPred i j).image subsetProd

def t2LoMsetEven (x δ : ℝ) (i j : ℕ) : Finset ℕ :=
  (Finset.Icc (⌊(hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j⌋₊ + 1)
    ⌊(hNhi x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1)⌋₊).filter
    (fun m => ∀ p ∈ m.primeFactors, min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i) < p)

def t2LoMsetOdd (x δ : ℝ) (i j : ℕ) : Finset ℕ :=
  (Finset.Icc ⌊(hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1)⌋₊
    ⌊(hNhi x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j⌋₊).filter
    (fun m => ∀ p ∈ m.primeFactors, gLo (hZ0 x : ℝ) (hEta x) i < p)

def wT2LoEven (x δ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
    ∑ m ∈ t2LoMsetEven x δ i j, ∑ d ∈ t2LoNset x δ (fun T => Odd T.card) i j,
      if m * d = n then (1 : ℝ) else 0

def wT2LoOdd (x δ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
    ∑ m ∈ t2LoMsetOdd x δ i j, ∑ d ∈ t2LoNset x δ (fun T => Even T.card) i j,
      if m * d = n then (1 : ℝ) else 0

/-- Geometric boxes for `Leaves_T2_hi` (`Y_hi < subsetProd S ≤ Y_b`). -/
def t2HiSbox (x δ : ℝ) (parPred : Finset ℕ → Prop) (i j : ℕ) : Finset (Finset ℕ) :=
  (hLeaves x δ).filter (fun S =>
    parPred (subsetParent S) ∧
    (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
      S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
    hYhi x δ < subsetProd S ∧ subsetProd S ≤ hYb x δ ∧
    gLo (hYhi x δ : ℝ) (hEta x) j < subsetProd S ∧
      subsetProd S ≤ min (hYb x δ) (gHi (hYhi x δ : ℝ) (hEta x) j))

lemma mem_t2HiSbox {x δ : ℝ} {parPred : Finset ℕ → Prop} {i j : ℕ} {S : Finset ℕ} :
    S ∈ t2HiSbox x δ parPred i j ↔
      S ∈ hLeaves x δ ∧ parPred (subsetParent S) ∧
      (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
        S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
      hYhi x δ < subsetProd S ∧ subsetProd S ≤ hYb x δ ∧
      gLo (hYhi x δ : ℝ) (hEta x) j < subsetProd S ∧
        subsetProd S ≤ min (hYb x δ) (gHi (hYhi x δ : ℝ) (hEta x) j) :=
  Finset.mem_filter

def t2HiMset (x δ : ℝ) (parPred : Finset ℕ → Prop) (i j : ℕ) : Finset ℕ :=
  (t2HiSbox x δ parPred i j).image subsetProd

def t2HiNsetEven (x δ : ℝ) (i j : ℕ) : Finset ℕ :=
  (Finset.Icc (⌊(hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) j⌋₊ + 1)
    ⌊(hNhi x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) (j + 1)⌋₊).filter
    (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i) < p)

def t2HiNsetOdd (x δ : ℝ) (i j : ℕ) : Finset ℕ :=
  (Finset.Icc (max 2 ⌊(hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) (j + 1)⌋₊)
    ⌊(hNhi x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) j⌋₊).filter
    (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, gLo (hZ0 x : ℝ) (hEta x) i < p)

def wT2HiEven (x δ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
    ∑ d ∈ t2HiMset x δ (fun T => Odd T.card) i j, ∑ m ∈ t2HiNsetEven x δ i j,
      if d * m = n then (1 : ℝ) else 0

def wT2HiOdd (x δ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
    ∑ d ∈ t2HiMset x δ (fun T => Even T.card) i j, ∑ m ∈ t2HiNsetOdd x δ i j,
      if d * m = n then (1 : ℝ) else 0

/-- Full Harman minorant weight `harmanMinorant x δ n` on `Icc 1 (hNmax x)`. -/
def harmanMinorant (x δ : ℝ) (n : ℕ) : ℝ :=
  wUnf x δ n
  - wStep1T2 x δ n
  - wGapSmooth x δ (pStep1Gap x δ) n
  - wGapSmooth x δ (pGapOdd x δ) n
  + wT2LoEven x δ n - wT2LoOdd x δ n
  + wT2HiEven x δ n - wT2HiOdd x δ n

/-! ### 2. Basic helper lemmas for `hPa`, `subsetProd`, parity, and geometric boxes -/

lemma subsetProd_injOn_hPa (x δ : ℝ) :
    Set.InjOn subsetProd ((hPa x δ).powerset : Set (Finset ℕ)) := by
  have hsub : hPa x δ ⊆ primeSetUpTo (hYa x δ) := fun p hp => by
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Icc.mp hpI).2⟩, hpr⟩
  intro S₁ h1 S₂ h2 heq
  exact setProd_injOn_powerset (hYa x δ)
    (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h1).trans hsub))
    (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h2).trans hsub)) heq

lemma subsetProd_pos_of_mem_powerset {x δ : ℝ} {S : Finset ℕ} (hS : S ∈ (hPa x δ).powerset) :
    1 ≤ subsetProd S :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2.pos

lemma odd_parent_iff_even {S : Finset ℕ} (hS : S.Nonempty) :
    Odd (subsetParent S).card ↔ Even S.card := by
  unfold subsetParent; rw [dite_eq_left hS, Finset.card_erase_of_mem (Finset.min'_mem S hS)]
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩

lemma even_parent_iff_odd {S : Finset ℕ} (hS : S.Nonempty) :
    Even (subsetParent S).card ↔ Odd S.card := by
  unfold subsetParent; rw [dite_eq_left hS, Finset.card_erase_of_mem (Finset.min'_mem S hS)]
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩

/-- Sum of `1 / subsetProd S` over any subset `F ⊆ (hPa x δ).powerset` with `subsetProd S ≤ U`
is at most `Real.log U + 1`. -/
lemma sum_inv_subsetProd_le {x δ : ℝ} {F : Finset (Finset ℕ)} {U : ℕ} (hU : 1 ≤ U)
    (hF : F ⊆ (hPa x δ).powerset) (hF_le : ∀ S ∈ F, subsetProd S ≤ U) :
    (∑ S ∈ F, (1 / (subsetProd S : ℝ))) ≤ Real.log (U : ℝ) + 1 := by
  have hinj : Set.InjOn subsetProd (F : Set (Finset ℕ)) :=
    (subsetProd_injOn_hPa x δ).mono (by exact_mod_cast hF)
  have hsub : F.image subsetProd ⊆ Finset.Icc 1 U := fun d hd => by
    obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_Icc.mpr ⟨subsetProd_pos_of_mem_powerset (hF hSF), hF_le S hSF⟩
  calc ∑ S ∈ F, (1 / (subsetProd S : ℝ))
      = ∑ d ∈ F.image subsetProd, (1 / (d : ℝ)) :=
        (Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (fun S₁ h1 S₂ h2 heq => hinj h1 h2 heq)).symm
    _ ≤ ∑ d ∈ Finset.Icc 1 U, (1 / (d : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ Real.log (U : ℝ) + 1 := sum_inv_Icc_le_log_add_one hU

/-- Count of `m ∈ Icc 1 M` having a prime factor in `Icc (P₁ + 1) P₂` is at most
`M * (P₂ - P₁) / P₁`. -/
lemma card_has_primeFactor_in_Icc_le (M P₁ P₂ : ℕ) (hP1 : 1 ≤ P₁) :
    (((Finset.Icc 1 M).filter (fun m : ℕ => ∃ q ∈ m.primeFactors, P₁ < q ∧ q ≤ P₂)).card : ℝ) ≤
      (M : ℝ) * ((P₂ - P₁ : ℕ) : ℝ) / (P₁ : ℝ) := by
  set S_bad := (Finset.Icc 1 M).filter (fun m : ℕ => ∃ q ∈ m.primeFactors, P₁ < q ∧ q ≤ P₂)
  have hsub : S_bad ⊆ (Finset.Icc (P₁ + 1) P₂).biUnion (fun q => (Finset.Icc 1 M).filter (fun m => q ∣ m)) := by
    intro m hm
    obtain ⟨hmI, q, hqpf, hqlo, hqhi⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨by omega, hqhi⟩,
      Finset.mem_filter.mpr ⟨hmI, (Nat.mem_primeFactors.mp hqpf).2.1⟩⟩
  have hcard_mul : ∀ q ∈ Finset.Icc (P₁ + 1) P₂,
      (((Finset.Icc 1 M).filter (fun m => q ∣ m)).card : ℝ) ≤ (M : ℝ) / (q : ℝ) := fun q hq => by
    have hqpos : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
    have hfilt : (Finset.Icc 1 M).filter (fun m => q ∣ m) ⊆ (Finset.Icc 1 (M / q)).image (fun k => q * k) := by
      intro m hm
      obtain ⟨hmI, hqm⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hmI
      exact Finset.mem_image.mpr ⟨m / q, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hqm) hqpos,
        (Nat.le_div_iff_mul_le hqpos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hqm]; exact hmM)⟩,
        Nat.mul_div_cancel' hqm⟩
    have hc : ((Finset.Icc 1 M).filter (fun m => q ∣ m)).card ≤ M / q :=
      (Finset.card_le_card hfilt).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
    exact (by exact_mod_cast hc : _ ≤ ((M / q : ℕ) : ℝ)).trans (Nat.cast_div_le)
  calc (S_bad.card : ℝ)
      ≤ (((Finset.Icc (P₁ + 1) P₂).biUnion (fun q => (Finset.Icc 1 M).filter (fun m => q ∣ m))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Finset.Icc (P₁ + 1) P₂, (((Finset.Icc 1 M).filter (fun m => q ∣ m)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ q ∈ Finset.Icc (P₁ + 1) P₂, ((M : ℝ) / (q : ℝ)) := Finset.sum_le_sum hcard_mul
    _ = (M : ℝ) * ∑ q ∈ Finset.Icc (P₁ + 1) P₂, (1 / (q : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (M : ℝ) * (((P₂ - P₁ : ℕ) : ℝ) / (P₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_narrow_Icc_le P₁ P₂ hP1) (Nat.cast_nonneg M)
    _ = (M : ℝ) * ((P₂ - P₁ : ℕ) : ℝ) / (P₁ : ℝ) := by ring

/-! ### 3. Parameter inequalities for large `x` (`Real.exp 1000 ≤ x`, `0 < δ ≤ 1e-8`) -/

/-- Convenience bundle of elementary scale inequalities once `x ≥ x₀(δ)` and `0 < δ ≤ 1e-8`. -/
structure HarmanParamsOk (x δ : ℝ) : Prop where
  hx_exp : Real.exp 100000 ≤ x
  hδ0 : 0 < δ
  hδ : δ ≤ 1e-8
  hZ0_ge : 10000 ≤ hZ0 x
  hZ0_le : (hZ0 x : ℝ) ≤ x ^ ((1 : ℝ) / 10)
  hZ0_gt_log6 : (Real.log x) ^ 6 ≤ (hZ0 x : ℝ)
  hZ0_lt_Ya : hZ0 x < hYa x δ
  hYa_lt_Ylo : hYa x δ < hYlo x δ
  hYlo_lt_sqrt : hYlo x δ < ⌊Real.sqrt x⌋₊
  hsqrt_lt_Yhi : ⌊Real.sqrt x⌋₊ < hYhi x δ
  hYhi_lt_Yb : hYhi x δ < hYb x δ
  hYb_lt_Nlo : hYb x δ < hNlo x
  hNlo_lt_Nhi : hNlo x < hNhi x
  hRsel_pos : 1 ≤ hRsel x
  hRsel_le_gap_min : hRsel x + 1 ≤ hYlo x δ / hYa x δ
  hRsel_le_Ylo : hRsel x ≤ hYlo x δ - 1
  hNlo_gt_Q : x ^ ((1 : ℝ) / 2 + δ) < (hNlo x : ℝ)
  hYa_cube_gt_Nhi : hNhi x < hYa x δ * hYa x δ * hYa x δ
  hNlo_div_Yb_ge : 10 ≤ hNlo x / hYb x δ
  hNlo_div_Yhi_ge : 100 ≤ hNlo x / hYhi x δ
  hNlo_div_Ylo_gt_Ylo : hYlo x δ < hNlo x / hYlo x δ

lemma eventually_harmanParamsOk (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → HarmanParamsOk x δ := by
  have hz_log6 := eventually_const_log_rpow_le_sqrt_harmanZ0 1 6
  have hlog2 := eventually_const_log_rpow_le_rpow 1000 2 δ hδ0
  have hall : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp 100000 ≤ x ∧
      1 * (Real.log x) ^ (6 : ℝ) ≤ Real.sqrt (harmanZ0 x : ℝ) ∧
      1000 * (Real.log x) ^ (2 : ℝ) ≤ x ^ δ :=
    (Filter.eventually_ge_atTop (Real.exp 100000)).and (hz_log6.and hlog2)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max X₀ 10000, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨hxe, hz6, hl2⟩ := hX₀ x (le_trans (le_max_left _ _) hx)
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : 1 ≤ x := by linarith only [Real.add_one_le_exp (100000 : ℝ), hxe]
  have hlogx : 100000 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hxδ_big : (1000 : ℝ) ≤ x ^ δ := by
    have h1 : (1 : ℝ) ≤ (Real.log x) ^ (2 : ℝ) := Real.one_le_rpow hlog1 (by norm_num)
    nlinarith only [hl2, h1]
  have hx001 : (1000 : ℝ) ≤ x ^ ((1 : ℝ) / 100) :=
    hxδ_big.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hZ0_gt_log6 : (Real.log x) ^ 6 ≤ (hZ0 x : ℝ) := by
    have h1 : (Real.log x) ^ 6 ≤ Real.sqrt (hZ0 x : ℝ) := by
      have h6 : (Real.log x) ^ (6 : ℝ) = (Real.log x) ^ 6 := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [one_mul, h6] at hz6; exact hz6
    have hge1 : 1 ≤ Real.sqrt (hZ0 x : ℝ) := le_trans (one_le_pow₀ hlog1) h1
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (hZ0 x)), h1, hge1]
  have hZ0_ge : 10000 ≤ hZ0 x := by
    have h1 : (10000 : ℝ) ≤ (Real.log x) ^ 6 := by
      calc (10000 : ℝ) ≤ (Real.log x) ^ 1 := by rw [pow_one]; linarith
        _ ≤ (Real.log x) ^ 6 := pow_le_pow_right₀ hlog1 (by norm_num)
    exact_mod_cast (h1.trans hZ0_gt_log6)
  have hZ0_le : (hZ0 x : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
    dsimp only [hZ0, harmanZ0]
    refine (Nat.floor_le (Real.exp_nonneg _)).trans ?_
    rw [Real.rpow_def_of_pos hxpos]
    refine Real.exp_le_exp.mpr ?_
    have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
    have hden : (10 : ℝ) ≤ 8000 * (Real.log (Real.log x) + 10) := by linarith only [hll]
    calc Real.log x / (8000 * (Real.log (Real.log x) + 10))
        ≤ Real.log x / 10 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hden
      _ = Real.log x * (1 / 10) := by ring
  have hgap_rpow : ∀ a b : ℝ, 0 ≤ a → a + δ ≤ b → ⌊x ^ a⌋₊ < ⌊x ^ b⌋₊ := fun a b ha hab => by
    have h1 : x ^ a + 1 < x ^ b := by
      have h2 : x ^ a * x ^ δ ≤ x ^ b := by
        rw [← Real.rpow_add hxpos]; exact Real.rpow_le_rpow_of_exponent_le hx1 hab
      have hxa1 : 1 ≤ x ^ a := Real.one_le_rpow hx1 ha
      nlinarith only [h2, hxa1, hxδ_big]
    have hfl := Nat.floor_le (Real.rpow_nonneg hxpos.le a)
    have hlt : (⌊x ^ a⌋₊ : ℝ) + 1 < x ^ b := by linarith only [h1, hfl]
    have : ⌊x ^ a⌋₊ + 1 ≤ ⌊x ^ b⌋₊ := Nat.le_floor (by push_cast; linarith only [hlt])
    omega
  have hlog2_le : (Real.log x) ^ 2 ≤ x ^ δ / 1000 := by
    have h2 : (Real.log x) ^ (2 : ℝ) = (Real.log x) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2] at hl2; linarith only [hl2]
  have hNlo_ge_rpow : 1000 * x ^ ((1 : ℝ) - δ) - 1 ≤ (hNlo x : ℝ) := by
    have h1 : 1000 * x ^ ((1 : ℝ) - δ) ≤ x / (Real.log x) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc 1000 * x ^ ((1 : ℝ) - δ) * (Real.log x) ^ 2
          ≤ 1000 * x ^ ((1 : ℝ) - δ) * (x ^ δ / 1000) := mul_le_mul_of_nonneg_left hlog2_le (by positivity)
        _ = x ^ ((1 : ℝ) - δ) * x ^ δ := by ring
        _ = x := by rw [← Real.rpow_add hxpos]; ring_nf; exact Real.rpow_one x
    unfold hNlo; linarith only [Nat.lt_floor_add_one (x / (Real.log x) ^ 2), h1]
  have hNlo_ge_500 : 500 * x ^ ((1 : ℝ) - δ) ≤ (hNlo x : ℝ) := by
    have : (1 : ℝ) ≤ x ^ ((1 : ℝ) - δ) := Real.one_le_rpow hx1 (by linarith)
    linarith only [hNlo_ge_rpow, this]
  have hZ0_lt_Ya : hZ0 x < hYa x δ :=
    lt_of_le_of_lt (Nat.le_floor hZ0_le) (hgap_rpow _ _ (by norm_num) (by linarith))
  have hYa_lt_Ylo : hYa x δ < hYlo x δ := hgap_rpow _ _ (by linarith) (by linarith)
  have hYlo_lt_sqrt : hYlo x δ < ⌊Real.sqrt x⌋₊ := by
    rw [Real.sqrt_eq_rpow]; exact hgap_rpow _ _ (by linarith) (by linarith)
  have hsqrt_lt_Yhi : ⌊Real.sqrt x⌋₊ < hYhi x δ := by
    rw [Real.sqrt_eq_rpow]; exact hgap_rpow _ _ (by norm_num) (by linarith)
  have hYhi_lt_Yb : hYhi x δ < hYb x δ := hgap_rpow _ _ (by linarith) (by linarith)
  have hYb_lt_Nlo : hYb x δ < hNlo x := by
    have h1 : (hYb x δ : ℝ) < (hNlo x : ℝ) := by
      calc (hYb x δ : ℝ) ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := Nat.floor_le (by positivity)
        _ ≤ x ^ ((1 : ℝ) - δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ < 500 * x ^ ((1 : ℝ) - δ) := by nlinarith [Real.rpow_pos_of_pos hxpos ((1 : ℝ) - δ)]
        _ ≤ (hNlo x : ℝ) := hNlo_ge_500
    exact_mod_cast h1
  have hNlo_lt_Nhi : hNlo x < hNhi x := by
    have h1 : x / (Real.log x) ^ 2 + 1 < x := by
      have h2 : x / (Real.log x) ^ 2 ≤ x / 100 :=
        div_le_div_of_nonneg_left hxpos.le (by norm_num) (by nlinarith only [hlogx])
      have h3 : (1000 : ℝ) ≤ x := by linarith only [Real.add_one_le_exp (100000 : ℝ), hxe]
      linarith only [h2, h3]
    have h2 : (hNlo x : ℝ) + 1 < x := by unfold hNlo; linarith only [Nat.floor_le (by positivity : 0 ≤ x / (Real.log x) ^ 2), h1]
    have : hNlo x + 1 ≤ hNhi x := Nat.le_floor (by push_cast; linarith only [h2])
    omega
  have hRsel_pos : 1 ≤ hRsel x := Nat.le_floor (Real.one_le_rpow hx1 (by norm_num))
  have hRsel_le_gap_min : hRsel x + 1 ≤ hYlo x δ / hYa x δ := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < hYa x δ)).mpr ?_
    have hreal : ((hRsel x + 1 : ℕ) : ℝ) * (hYa x δ : ℝ) ≤ (hYlo x δ : ℝ) := by
      have hR1 : ((hRsel x + 1 : ℕ) : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 200) := by
        unfold hRsel; push_cast; linarith only [Nat.floor_le (by positivity : 0 ≤ x ^ ((1 : ℝ) / 200)), Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 200)]
      have hYlo_ge : x ^ ((1 : ℝ) / 2 - 5 * δ) / 2 ≤ (hYlo x δ : ℝ) := by
        have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) :=
          (by linarith only [hx001] : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 100)).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
        unfold hYlo; linarith only [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2 - 5 * δ)), h2]
      calc ((hRsel x + 1 : ℕ) : ℝ) * (hYa x δ : ℝ)
          ≤ (2 * x ^ ((1 : ℝ) / 200)) * x ^ ((3 : ℝ) / 7 + 6 * δ) :=
            mul_le_mul hR1 (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
        _ = 2 * x ^ ((1 : ℝ) / 200 + (3 : ℝ) / 7 + 6 * δ) := by rw [mul_assoc 2, ← Real.rpow_add hxpos]; congr 2; ring
        _ = (4 * x ^ ((1 : ℝ) / 200 + (3 : ℝ) / 7 + 6 * δ)) / 2 := by ring
        _ ≤ (x ^ ((1 : ℝ) / 100) * x ^ ((1 : ℝ) / 200 + (3 : ℝ) / 7 + 6 * δ)) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hx001]) (by positivity)) (by norm_num)
        _ = x ^ ((1 : ℝ) / 100 + (1 : ℝ) / 200 + (3 : ℝ) / 7 + 6 * δ) / 2 := by rw [← Real.rpow_add hxpos]; congr 2; ring
        _ ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) / 2 :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)
        _ ≤ (hYlo x δ : ℝ) := hYlo_ge
    exact_mod_cast hreal
  have hRsel_le_Ylo : hRsel x ≤ hYlo x δ - 1 := by
    have : hRsel x + 1 ≤ hYlo x δ := hRsel_le_gap_min.trans (Nat.div_le_self _ _)
    omega
  have hNlo_gt_Q : x ^ ((1 : ℝ) / 2 + δ) < (hNlo x : ℝ) := by
    calc x ^ ((1 : ℝ) / 2 + δ) ≤ x ^ ((1 : ℝ) - δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ < 500 * x ^ ((1 : ℝ) - δ) := by nlinarith [Real.rpow_pos_of_pos hxpos ((1 : ℝ) - δ)]
      _ ≤ (hNlo x : ℝ) := hNlo_ge_500
  have hYa_cube_gt_Nhi : hNhi x < hYa x δ * hYa x δ * hYa x δ := by
    have hreal : (hNhi x : ℝ) < (hYa x δ : ℝ) * (hYa x δ : ℝ) * (hYa x δ : ℝ) := by
      have hYa_ge : x ^ ((3 : ℝ) / 7 + 6 * δ) / 2 ≤ (hYa x δ : ℝ) := by
        have h2 : (2 : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
          (by linarith only [hx001] : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 100)).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
        unfold hYa; linarith only [Nat.lt_floor_add_one (x ^ ((3 : ℝ) / 7 + 6 * δ)), h2]
      have hcube : x ^ ((9 : ℝ) / 7 + 18 * δ) / 8 ≤ (hYa x δ : ℝ) * (hYa x δ : ℝ) * (hYa x δ : ℝ) := by
        have h1 := mul_le_mul (mul_le_mul hYa_ge hYa_ge (by positivity) (by positivity)) hYa_ge (by positivity) (by positivity)
        have h2 : (x ^ ((3 : ℝ) / 7 + 6 * δ) / 2) * (x ^ ((3 : ℝ) / 7 + 6 * δ) / 2) * (x ^ ((3 : ℝ) / 7 + 6 * δ) / 2) =
            x ^ ((9 : ℝ) / 7 + 18 * δ) / 8 := by
          rw [div_mul_div_comm, div_mul_div_comm, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
        linarith only [h1, h2]
      have hlt : x < x ^ ((9 : ℝ) / 7 + 18 * δ) / 8 := by
        rw [lt_div_iff₀ (by norm_num)]
        calc x * 8 = 8 * x ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
          _ < x ^ ((1 : ℝ) / 100) * x ^ (1 : ℝ) := mul_lt_mul_of_pos_right (by linarith only [hx001]) (by positivity)
          _ = x ^ ((101 : ℝ) / 100) := by rw [← Real.rpow_add hxpos]; norm_num
          _ ≤ x ^ ((9 : ℝ) / 7 + 18 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      exact lt_of_le_of_lt (Nat.floor_le hxpos.le) (lt_of_lt_of_le hlt hcube)
    exact_mod_cast hreal
  have hNlo_div_Yb_ge : 10 ≤ hNlo x / hYb x δ := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < hYb x δ)).mpr ?_
    have hreal : (10 : ℝ) * (hYb x δ : ℝ) ≤ (hNlo x : ℝ) := by
      calc (10 : ℝ) * (hYb x δ : ℝ) ≤ 10 * x ^ ((4 : ℝ) / 7 - 6 * δ) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
        _ ≤ 10 * x ^ ((1 : ℝ) - δ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)
        _ ≤ 500 * x ^ ((1 : ℝ) - δ) := by nlinarith [Real.rpow_pos_of_pos hxpos ((1 : ℝ) - δ)]
        _ ≤ (hNlo x : ℝ) := hNlo_ge_500
    exact_mod_cast hreal
  have hNlo_div_Yhi_ge : 100 ≤ hNlo x / hYhi x δ := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < hYhi x δ)).mpr ?_
    have hreal : (100 : ℝ) * (hYhi x δ : ℝ) ≤ (hNlo x : ℝ) := by
      calc (100 : ℝ) * (hYhi x δ : ℝ) ≤ 100 * x ^ ((1 : ℝ) / 2 + 5 * δ) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
        _ ≤ 100 * x ^ ((1 : ℝ) - δ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)
        _ ≤ 500 * x ^ ((1 : ℝ) - δ) := by nlinarith [Real.rpow_pos_of_pos hxpos ((1 : ℝ) - δ)]
        _ ≤ (hNlo x : ℝ) := hNlo_ge_500
    exact_mod_cast hreal
  have hNlo_div_Ylo_gt_Ylo : hYlo x δ < hNlo x / hYlo x δ := by
    have hge : hYlo x δ + 1 ≤ hNlo x / hYlo x δ := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < hYlo x δ)).mpr ?_
      have hreal : ((hYlo x δ + 1 : ℕ) : ℝ) * (hYlo x δ : ℝ) ≤ (hNlo x : ℝ) := by
        have h1 : ((hYlo x δ + 1 : ℕ) : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 2 - 5 * δ) := by
          unfold hYlo; push_cast; linarith only [Nat.floor_le (by positivity : 0 ≤ x ^ ((1 : ℝ) / 2 - 5 * δ)),
            Real.one_le_rpow hx1 (by linarith : (0 : ℝ) ≤ (1 : ℝ) / 2 - 5 * δ)]
        calc ((hYlo x δ + 1 : ℕ) : ℝ) * (hYlo x δ : ℝ)
            ≤ (2 * x ^ ((1 : ℝ) / 2 - 5 * δ)) * x ^ ((1 : ℝ) / 2 - 5 * δ) :=
              mul_le_mul h1 (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
          _ = 2 * x ^ ((1 : ℝ) - 10 * δ) := by rw [mul_assoc 2, ← Real.rpow_add hxpos]; congr 2; ring
          _ ≤ 2 * x ^ ((1 : ℝ) - δ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)
          _ ≤ 500 * x ^ ((1 : ℝ) - δ) := by nlinarith [Real.rpow_pos_of_pos hxpos ((1 : ℝ) - δ)]
          _ ≤ (hNlo x : ℝ) := hNlo_ge_500
      exact_mod_cast hreal
    omega
  exact ⟨hxe, hδ0, hδ, hZ0_ge, hZ0_le, hZ0_gt_log6, hZ0_lt_Ya, hYa_lt_Ylo, hYlo_lt_sqrt,
    hsqrt_lt_Yhi, hYhi_lt_Yb, hYb_lt_Nlo, hNlo_lt_Nhi, hRsel_pos, hRsel_le_gap_min,
    hRsel_le_Ylo, hNlo_gt_Q, hYa_cube_gt_Nhi, hNlo_div_Yb_ge, hNlo_div_Yhi_ge, hNlo_div_Ylo_gt_Ylo⟩

/-! ### 4. Pointwise prime minorant and zero-loss coprime-sum shortcut -/

/-- For `n ∈ (N_lo, N_hi]` and `p ∈ (Y_a, Y_lo]` prime dividing `n`, `roughInd (p - 1) (n / p)`
equals `1` iff `n / p` is prime! -/
lemma roughInd_step1T2_eq_prime {x δ : ℝ} (hp : HarmanParamsOk x δ) {n p : ℕ}
    (hn : n ∈ Finset.Icc (hNlo x + 1) (hNhi x))
    (hp_mem : p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime) (hpn : p ∣ n) :
    roughInd (p - 1) (n / p) = if (n / p).Prime then 1 else 0 := by
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp_mem
  obtain ⟨hplo, hphi⟩ := Finset.mem_Icc.mp hpI
  have hm_gt_p : p < n / p := by
    have h1 : hYlo x δ < hNlo x / hYlo x δ := hp.hNlo_div_Ylo_gt_Ylo
    have h2 : hNlo x / hYlo x δ ≤ n / p := by
      calc hNlo x / hYlo x δ ≤ n / hYlo x δ := Nat.div_le_div_right (by omega)
        _ ≤ n / p := Nat.div_le_div_left hphi hp_pr.pos
    omega
  have hm_lt_p2 : n / p < p * p := by
    have h1 : hNhi x < hYa x δ * hYa x δ * hYa x δ := hp.hYa_cube_gt_Nhi
    have h2 : n < p * p * p := lt_of_le_of_lt hnhi (lt_of_lt_of_le h1 (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)))
    exact (Nat.div_lt_iff_lt_mul hp_pr.pos).mpr h2
  unfold roughInd
  refine if_congr ?_ rfl rfl
  constructor
  · intro hrough
    by_contra hnot_pr
    have hm2 : 2 ≤ n / p := by have := hp_pr.two_le; omega
    set q := (n / p).minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by omega)
    have hqm : q ∣ n / p := Nat.minFac_dvd _
    have hq2 : q * q ≤ n / p := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnot_pr
    have hq_gt : p - 1 < q := hrough q (Nat.mem_primeFactors.mpr ⟨hq_pr, hqm, by omega⟩)
    have hpq : p ≤ q := by omega
    have hsq : p * p ≤ q * q := Nat.mul_le_mul hpq hpq
    omega
  · intro hm_pr q hq
    have hq_eq : q = n / p := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primeFactors.mp hq).1 hm_pr).mp (Nat.mem_primeFactors.mp hq).2.1
    omega

/-- Helper: `hJgrid x` covers any `M ≤ hNhi x` from base `1 ≤ B`. -/
lemma hJgrid_covers {x : ℝ} {B : ℝ} (hxe : Real.exp 100000 ≤ x) (hB : 1 ≤ B) {M : ℕ} (hM1 : 1 ≤ M) (hM : M ≤ hNhi x) :
    M ≤ ⌊gPt B (hEta x) (hJgrid x)⌋₊ := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlogx : 100000 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hη : 0 < hEta x := by unfold hEta; positivity
  have h1 : ⌈1 / hEta x⌉₊ = ⌈(Real.log x) ^ 3⌉₊ := by unfold hEta; rw [one_div_one_div]
  have hle : ⌈1 / hEta x⌉₊ * (Nat.log 2 (2 * M) + 2) ≤ hJgrid x := by
    rw [h1]; unfold hJgrid
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2)
  exact (gGrid_cover_steps hB hη M hM1).trans (gLo_mono (by linarith) hη.le hle)

/-- Helper: `hJgap x` covers `hYhi x δ` from base `hYlo x δ`. -/
lemma hJgap_covers {x δ : ℝ} (hp : HarmanParamsOk x δ) :
    hYhi x δ ≤ ⌊gPt (hYlo x δ : ℝ) (1 / 10) (hJgap x)⌋₊ := by
  have hYlo1 : 1 ≤ (hYlo x δ : ℝ) := by
    have : 1 ≤ hYlo x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; omega
    exact_mod_cast this
  have hYhi1 : 1 ≤ hYhi x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; omega
  have hYhi_le : hYhi x δ ≤ hNhi x := by have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega
  have h10 : ⌈(1 : ℝ) / (1 / 10)⌉₊ = 10 := by norm_num
  have hle : ⌈(1 : ℝ) / (1 / 10)⌉₊ * (Nat.log 2 (2 * hYhi x δ) + 2) ≤ hJgap x := by
    rw [h10]; unfold hJgap
    exact Nat.mul_le_mul_left 10 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2)
  exact (gGrid_cover_steps hYlo1 (by norm_num) (hYhi x δ) hYhi1).trans (gLo_mono (by linarith) (by norm_num) hle)

/-- Pointwise Gap-1B smooth Selberg majorization on `n ∈ I_n`. -/
lemma exactGap_le_wGapSmooth {x δ : ℝ} (hp : HarmanParamsOk x δ)
    {P_all : Finset ℕ} (hP_sub : P_all ⊆ Finset.Icc (hYlo x δ + 1) (hYhi x δ))
    (z_p : ℕ → ℕ) (hz_p : ∀ p ∈ P_all, hRsel x ≤ z_p p)
    {n : ℕ} (hn : n ∈ Finset.Icc (hNlo x + 1) (hNhi x)) :
    (∑ p ∈ P_all, if p ∣ n then roughInd (z_p p) (n / p) else 0) ≤
      wGapSmooth x δ P_all n := by
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
  have hYlo_pos : (0 : ℝ) < (hYlo x δ : ℝ) := by
    have : 1 ≤ hYlo x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; omega
    exact_mod_cast this
  -- Partition `P_all` disjointly into `gapPbox x δ P_all j` (`j ∈ range (hJgap x)`):
  have hpart : P_all = (Finset.range (hJgap x)).biUnion (fun j => gapPbox x δ P_all j) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, gapPbox, Finset.mem_filter]
    constructor
    · intro hp_mem
      have hpI := Finset.mem_Icc.mp (hP_sub hp_mem)
      have hp_cov : p ∈ Finset.Icc (⌊(hYlo x δ : ℝ)⌋₊ + 1) (⌊gPt (hYlo x δ : ℝ) (1 / 10) (hJgap x)⌋₊) := by
        rw [Nat.floor_natCast]
        exact Finset.mem_Icc.mpr ⟨hpI.1, hpI.2.trans (hJgap_covers hp)⟩
      rw [← gGrid_biUnion_eq hYlo_pos.le (by norm_num)] at hp_cov
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp_cov
      exact ⟨j, Finset.mem_range.mp hj, hp_mem, Finset.mem_Icc.mp hpj⟩
    · rintro ⟨_, _, hp_mem, _⟩; exact hp_mem
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (hJgap x)) : Set ℕ) (fun j => gapPbox x δ P_all j) := by
    intro j₁ hj1 j₂ hj2 hne
    exact (gGrid_pairwiseDisjoint hYlo_pos.le (by norm_num) (hJgap x) hj1 hj2 hne).mono
      (fun p hp_m => Finset.mem_Icc.mpr (Finset.mem_filter.mp hp_m).2)
      (fun p hp_m => Finset.mem_Icc.mpr (Finset.mem_filter.mp hp_m).2)
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  unfold wGapSmooth
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p hp_box => ?_
  obtain ⟨hp_all, hp_lo, hp_hi⟩ := Finset.mem_filter.mp hp_box
  have hpI := Finset.mem_Icc.mp (hP_sub hp_all)
  by_cases hpn : p ∣ n
  · rw [ite_eq_left hpn, ite_eq_left hpn]
    have hm_ge1 : 1 ≤ n / p := by
      have : hYhi x δ < hNlo x := lt_trans hp.hYhi_lt_Yb hp.hYb_lt_Nlo
      exact Nat.div_pos (by omega) (by omega)
    have hrough_le : roughInd (z_p p) (n / p) ≤ selbergWeight (hRsel x) (n / p) :=
      roughInd_le_selbergWeight hp.hRsel_pos hm_ge1 (hz_p p hp_all)
    -- Show `Nat.log 2 (n / p) ∈ gapJset x δ j`:
    have hp_gt_pt : gPt (hYlo x δ : ℝ) (1 / 10) j < (p : ℝ) := by
      have h1 : (gLo (hYlo x δ : ℝ) (1 / 10) j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_lo
      unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (hYlo x δ : ℝ) (1 / 10) j), h1]
    have hp_le_pt : (p : ℝ) ≤ gPt (hYlo x δ : ℝ) (1 / 10) (j + 1) :=
      (by exact_mod_cast hp_hi : (p : ℝ) ≤ (gHi (hYlo x δ : ℝ) (1 / 10) j : ℝ)).trans
        (Nat.floor_le (gPt_pos hYlo_pos (by norm_num) _).le)
    have hm_ge_lo : ⌊(hNlo x : ℝ) / gPt (hYlo x δ : ℝ) (1 / 10) (j + 1)⌋₊ ≤ n / p := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ (gPt_pos hYlo_pos (by norm_num) _)]
      have hpm : ((n / p : ℕ) : ℝ) * (p : ℝ) = (n : ℝ) := by
        have := Nat.div_mul_cancel hpn; exact_mod_cast this
      have h1 : (hNlo x : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show hNlo x ≤ n by omega)
      calc (hNlo x : ℝ) ≤ (n : ℝ) := h1
        _ = ((n / p : ℕ) : ℝ) * (p : ℝ) := hpm.symm
        _ ≤ ((n / p : ℕ) : ℝ) * gPt (hYlo x δ : ℝ) (1 / 10) (j + 1) :=
            mul_le_mul_of_nonneg_left hp_le_pt (Nat.cast_nonneg _)
    have hm_le_hi : n / p ≤ ⌊(hNhi x : ℝ) / gPt (hYlo x δ : ℝ) (1 / 10) j⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (gPt_pos hYlo_pos (by norm_num) _)]
      have hpm : ((n / p : ℕ) : ℝ) * (p : ℝ) = (n : ℝ) := by
        have := Nat.div_mul_cancel hpn; exact_mod_cast this
      calc ((n / p : ℕ) : ℝ) * gPt (hYlo x δ : ℝ) (1 / 10) j
          ≤ ((n / p : ℕ) : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hp_gt_pt.le (Nat.cast_nonneg _)
        _ = (n : ℝ) := hpm
        _ ≤ (hNhi x : ℝ) := by exact_mod_cast hnhi
    have hlog_mem : Nat.log 2 (n / p) ∈ gapJset x δ j :=
      Finset.mem_Icc.mpr ⟨Nat.log_mono_right (max_le hm_ge1 hm_ge_lo),
        Nat.log_mono_right (hm_le_hi.trans (le_max_right _ _))⟩
    have h1_le_sc : 1 ≤ smoothCover (gapJset x δ j) (n / p) := one_le_smoothCover hm_ge1 hlog_mem
    calc roughInd (z_p p) (n / p) ≤ selbergWeight (hRsel x) (n / p) := hrough_le
      _ = selbergWeight (hRsel x) (n / p) * 1 := (mul_one _).symm
      _ ≤ selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) :=
          mul_le_mul_of_nonneg_left h1_le_sc (selbergWeight_nonneg _ _)
  · rw [ite_eq_right hpn, ite_eq_right hpn]

set_option maxHeartbeats 600000 in
/-- Pointwise lower bound on `harmanMinorant`: for EVERY `n : ℕ`,
`harmanMinorant x δ n ≤ if n ∈ Icc (hNlo x + 1) (hNhi x) ∧ n.Prime then 1 else 0`! -/
theorem harmanMinorant_le_prime {x δ : ℝ} (hp : HarmanParamsOk x δ) (n : ℕ) :
    harmanMinorant x δ n ≤ if n ∈ Finset.Icc (hNlo x + 1) (hNhi x) ∧ n.Prime then 1 else 0 := by
  have hYapos : (0 : ℝ) < (hYa x δ : ℝ) := by
    have : 1 ≤ hYa x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega
    exact_mod_cast this
  have hYhipos : (0 : ℝ) < (hYhi x δ : ℝ) := by
    have : 1 ≤ hYhi x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; omega
    exact_mod_cast this
  have hZ0pos : (0 : ℝ) < (hZ0 x : ℝ) := by have := hp.hZ0_ge; exact_mod_cast (show 1 ≤ hZ0 x by omega)
  have hη : 0 < hEta x := by
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
    have hlogx : 100000 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
    unfold hEta; positivity
  -- Helper: all subtracted weights are `≥ 0` everywhere:
  have hS1_nn : 0 ≤ wStep1T2 x δ n := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hG1_nn : 0 ≤ wGapSmooth x δ (pStep1Gap x δ) n := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs; exact mul_nonneg (selbergWeight_nonneg _ _) (smoothCover_nonneg _ _); norm_num
  have hG2_nn : 0 ≤ wGapSmooth x δ (pGapOdd x δ) n := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs; exact mul_nonneg (selbergWeight_nonneg _ _) (smoothCover_nonneg _ _); norm_num
  have hLoOdd_nn : 0 ≤ wT2LoOdd x δ n := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hHiOdd_nn : 0 ≤ wT2HiOdd x δ n := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  -- Helper: `wT2LoEven` and `wT2HiEven` vanish outside `I_n` (strict interior boxes!):
  have hLoEven_out : n ∉ Finset.Icc (hNlo x + 1) (hNhi x) → wT2LoEven x δ n = 0 := fun hnot => by
    unfold wT2LoEven
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun d hd => ?_
    refine ite_eq_right fun hmd => ?_
    rw [← hmd] at hnot
    refine hnot (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
    · obtain ⟨S, hSbox, rfl⟩ := Finset.mem_image.mp hd
      have hd_lo : gLo (hYa x δ : ℝ) (hEta x) j < subsetProd S := (mem_t2LoSbox.mp hSbox).2.2.2.2.2.1
      have hd_gt : gPt (hYa x δ : ℝ) (hEta x) j < (subsetProd S : ℝ) := by
        have h1 : (gLo (hYa x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (subsetProd S : ℝ) := by exact_mod_cast hd_lo
        unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (hYa x δ : ℝ) (hEta x) j), h1]
      have hm_lo : ⌊(hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j⌋₊ + 1 ≤ m :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hm_gt : (hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j < (m : ℝ) := by
        have h1 : (⌊(hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_lo
        linarith only [Nat.lt_floor_add_one ((hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j), h1]
      have hreal : (hNlo x : ℝ) < ((m * subsetProd S : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        calc (hNlo x : ℝ) = ((hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j) * gPt (hYa x δ : ℝ) (hEta x) j :=
              (div_mul_cancel₀ _ (gPt_pos hYapos hη.le j).ne').symm
          _ < (m : ℝ) * (subsetProd S : ℝ) :=
              mul_lt_mul'' hm_gt hd_gt (div_nonneg (Nat.cast_nonneg _) (gPt_pos hYapos hη.le j).le) (gPt_pos hYapos hη.le j).le
      have hlt : hNlo x < m * subsetProd S := by exact_mod_cast hreal
      omega
    · obtain ⟨S, hSbox, rfl⟩ := Finset.mem_image.mp hd
      have hd_hi : subsetProd S ≤ gHi (hYa x δ : ℝ) (hEta x) j :=
        (mem_t2LoSbox.mp hSbox).2.2.2.2.2.2.trans (min_le_right _ _)
      have hd_le : (subsetProd S : ℝ) ≤ gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
        (by exact_mod_cast hd_hi : (subsetProd S : ℝ) ≤ (gHi (hYa x δ : ℝ) (hEta x) j : ℝ)).trans
          (Nat.floor_le (gPt_pos hYapos hη.le _).le)
      have hm_hi : m ≤ ⌊(hNhi x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1)⌋₊ :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hm_le : (m : ℝ) ≤ (hNhi x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
        (by exact_mod_cast hm_hi : (m : ℝ) ≤ _).trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (gPt_pos hYapos hη.le _).le))
      have hreal : ((m * subsetProd S : ℕ) : ℝ) ≤ (hNhi x : ℝ) := by
        rw [Nat.cast_mul]
        calc (m : ℝ) * (subsetProd S : ℝ)
            ≤ ((hNhi x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1)) * gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
              mul_le_mul hm_le hd_le (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (gPt_pos hYapos hη.le _).le)
          _ = (hNhi x : ℝ) := div_mul_cancel₀ _ (gPt_pos hYapos hη.le _).ne'
      exact_mod_cast hreal
  have hHiEven_out : n ∉ Finset.Icc (hNlo x + 1) (hNhi x) → wT2HiEven x δ n = 0 := fun hnot => by
    unfold wT2HiEven
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun m hm => ?_
    refine ite_eq_right fun hdm => ?_
    rw [← hdm] at hnot
    refine hnot (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
    · obtain ⟨S, hSbox, rfl⟩ := Finset.mem_image.mp hd
      have hd_lo : gLo (hYhi x δ : ℝ) (hEta x) j < subsetProd S := (mem_t2HiSbox.mp hSbox).2.2.2.2.2.1
      have hd_gt : gPt (hYhi x δ : ℝ) (hEta x) j < (subsetProd S : ℝ) := by
        have h1 : (gLo (hYhi x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (subsetProd S : ℝ) := by exact_mod_cast hd_lo
        unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (hYhi x δ : ℝ) (hEta x) j), h1]
      have hm_lo : ⌊(hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) j⌋₊ + 1 ≤ m :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hm_gt : (hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) j < (m : ℝ) := by
        have h1 : (⌊(hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) j⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_lo
        linarith only [Nat.lt_floor_add_one ((hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) j), h1]
      have hreal : (hNlo x : ℝ) < ((subsetProd S * m : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        calc (hNlo x : ℝ) = gPt (hYhi x δ : ℝ) (hEta x) j * ((hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) j) :=
              (mul_div_cancel₀ _ (gPt_pos hYhipos hη.le j).ne').symm
          _ < (subsetProd S : ℝ) * (m : ℝ) :=
              mul_lt_mul'' hd_gt hm_gt (gPt_pos hYhipos hη.le j).le (div_nonneg (Nat.cast_nonneg _) (gPt_pos hYhipos hη.le j).le)
      have hlt : hNlo x < subsetProd S * m := by exact_mod_cast hreal
      omega
    · obtain ⟨S, hSbox, rfl⟩ := Finset.mem_image.mp hd
      have hd_hi : subsetProd S ≤ gHi (hYhi x δ : ℝ) (hEta x) j :=
        (mem_t2HiSbox.mp hSbox).2.2.2.2.2.2.trans (min_le_right _ _)
      have hd_le : (subsetProd S : ℝ) ≤ gPt (hYhi x δ : ℝ) (hEta x) (j + 1) :=
        (by exact_mod_cast hd_hi : (subsetProd S : ℝ) ≤ (gHi (hYhi x δ : ℝ) (hEta x) j : ℝ)).trans
          (Nat.floor_le (gPt_pos hYhipos hη.le _).le)
      have hm_hi : m ≤ ⌊(hNhi x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) (j + 1)⌋₊ :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hm_le : (m : ℝ) ≤ (hNhi x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) (j + 1) :=
        (by exact_mod_cast hm_hi : (m : ℝ) ≤ _).trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (gPt_pos hYhipos hη.le _).le))
      have hreal : ((subsetProd S * m : ℕ) : ℝ) ≤ (hNhi x : ℝ) := by
        rw [Nat.cast_mul]
        calc (subsetProd S : ℝ) * (m : ℝ)
            ≤ gPt (hYhi x δ : ℝ) (hEta x) (j + 1) * ((hNhi x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) (j + 1)) :=
              mul_le_mul hd_le hm_le (Nat.cast_nonneg _) (gPt_pos hYhipos hη.le _).le
          _ = (hNhi x : ℝ) := mul_div_cancel₀ _ (gPt_pos hYhipos hη.le _).ne'
      exact_mod_cast hreal
  -- Case 1: `n ∉ I_n`!
  by_cases hnI : n ∈ Finset.Icc (hNlo x + 1) (hNhi x)
  swap
  · rw [ite_eq_right (fun h => hnI h.1)]
    unfold harmanMinorant
    have hU0 : wUnf x δ n = 0 := by unfold wUnf; exact ite_eq_right hnI
    rw [hU0, hLoEven_out hnI, hHiEven_out hnI]
    linarith only [hS1_nn, hG1_nn, hG2_nn, hLoOdd_nn, hHiOdd_nn]
  -- Case 2: `n ∈ I_n`! Use `roughInd_sqrt_eq_prime`, `buchstab_step`, and `harman_tree_identity`!
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnI
  have hn1 : 1 ≤ n := by omega
  have hsqrt_lt_n : ⌊Real.sqrt x⌋₊ < n := by
    have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; omega
  have hx4 : 4 ≤ x := by linarith only [Real.add_one_le_exp (100000 : ℝ), hp.hx_exp]
  have hprime_eq : (if n ∈ Finset.Icc (hNlo x + 1) (hNhi x) ∧ n.Prime then (1 : ℝ) else 0) =
      roughInd ⌊Real.sqrt x⌋₊ n := by
    rw [roughInd_sqrt_eq_prime hx4 (Finset.mem_Icc.mpr ⟨by omega, hnhi⟩)]
    exact if_congr (by simp [hnI]) rfl rfl
  rw [hprime_eq]
  have hstep1 := buchstab_step (show hYa x δ ≤ ⌊Real.sqrt x⌋₊ by have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; omega) hn1
  have htree := harman_tree_identity (Y_b := hYb x δ) (show hZ0 x ≤ hYa x δ by have := hp.hZ0_lt_Ya; omega) hn1
  dsimp only at htree
  -- Split Step-1 primes `(Y_a, √x]` into `(Y_a, Y_lo]` + `(Y_lo, √x]`:
  have hsplit_s1 :
      (Finset.Icc (hYa x δ + 1) ⌊Real.sqrt x⌋₊).filter Nat.Prime =
        (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime ∪ pStep1Gap x δ := by
    ext p; simp only [pStep1Gap, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt
    by_cases hpr : p.Prime <;> simp [hpr]; omega
  have hdisj_s1 : Disjoint ((Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime) (pStep1Gap x δ) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
  -- Compare each component pointwise on `n ∈ I_n`!
  -- (a) `wUnf ≤ exactUnf`:
  have hUnf_le : wUnf x δ n ≤
      ∑ S ∈ hUnf x δ, (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then roughInd (hZ0 x) (n / subsetProd S) else 0) := by
    unfold wUnf; rw [ite_eq_left hnI]
    refine Finset.sum_le_sum fun S hS => ?_
    by_cases hdvd : subsetProd S ∣ n
    · rw [ite_eq_left hdvd, ite_eq_left hdvd]
      have hm1 : 1 ≤ n / subsetProd S := Nat.div_pos (Nat.le_of_dvd hn1 hdvd)
        (subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp hS).1)
      have hk1 : 1 ≤ hKbrun x := by unfold hKbrun; omega
      have hs := brunSieve_sandwich (z₀ := hZ0 x) hk1 hm1
      by_cases hev : Even S.card
      · rw [ite_eq_left hev, hev.neg_one_pow, one_mul, one_mul]; exact hs.1
      · rw [ite_eq_right hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; unfold roughInd; linarith only [hs.2]
    · rw [ite_eq_right hdvd, ite_eq_right hdvd]
  -- (b) `exactStep1T2 ≤ wStep1T2`:
  have hS1T2_le :
      (∑ p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime,
        if p ∣ n then roughInd (p - 1) (n / p) else 0) ≤ wStep1T2 x δ n := by
    have hpart : (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime =
        (Finset.range (hJgrid x)).biUnion (step1T2Nset x δ) := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_range, step1T2Nset, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hpr⟩
        have hcov := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hYa x δ by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega))
          (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; omega : 1 ≤ hYlo x δ)
          (by have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
        have hmem : p ∈ Finset.Icc (⌊(hYa x δ : ℝ)⌋₊ + 1) (⌊gPt (hYa x δ : ℝ) (hEta x) (hJgrid x)⌋₊) := by
          rw [Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨hlo, hhi.trans hcov⟩
        rw [← gGrid_biUnion_eq hYapos.le hη.le] at hmem
        obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hpj
        exact ⟨j, Finset.mem_range.mp hj, ⟨h1, le_min hhi h2⟩, hpr⟩
      · rintro ⟨j, _, ⟨h1, h2⟩, hpr⟩
        have h0 : hYa x δ ≤ gLo (hYa x δ : ℝ) (hEta x) j := by
          simpa [gLo, gPt] using gLo_mono hYapos.le hη.le (Nat.zero_le j)
        exact ⟨⟨by omega, h2.trans (min_le_left _ _)⟩, hpr⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ) (step1T2Nset x δ) := fun j₁ hj1 j₂ hj2 hne =>
      (gGrid_pairwiseDisjoint hYapos.le hη.le (hJgrid x) hj1 hj2 hne).mono
        (fun p hm => by obtain ⟨hI, _⟩ := Finset.mem_filter.mp hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI; exact Finset.mem_Icc.mpr ⟨h1, h2.trans (min_le_right _ _)⟩)
        (fun p hm => by obtain ⟨hI, _⟩ := Finset.mem_filter.mp hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI; exact Finset.mem_Icc.mpr ⟨h1, h2.trans (min_le_right _ _)⟩)
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
    unfold wStep1T2
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p hp_box => ?_
    have hp_all : p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime := by
      rw [hpart]; exact Finset.mem_biUnion.mpr ⟨j, hj, hp_box⟩
    by_cases hpn : p ∣ n
    · rw [ite_eq_left hpn, roughInd_step1T2_eq_prime hp hnI hp_all hpn]
      by_cases hm_pr : (n / p).Prime
      · rw [ite_eq_left hm_pr]
        -- Show `n / p ∈ step1T2Mset x δ j`!
        obtain ⟨hpI, _⟩ := Finset.mem_filter.mp hp_box
        obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Icc.mp hpI
        have hp_gt_pt : gPt (hYa x δ : ℝ) (hEta x) j < (p : ℝ) := by
          have h1 : (gLo (hYa x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_lo
          unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (hYa x δ : ℝ) (hEta x) j), h1]
        have hp_le_pt : (p : ℝ) ≤ gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
          (by exact_mod_cast (hp_hi.trans (min_le_right _ _)) : (p : ℝ) ≤ (gHi (hYa x δ : ℝ) (hEta x) j : ℝ)).trans
            (Nat.floor_le (gPt_pos hYapos hη.le _).le)
        have hpm : ((n / p : ℕ) : ℝ) * (p : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hpn
        have hm_in : n / p ∈ step1T2Mset x δ j := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨
          Nat.floor_le_of_le ((div_le_iff₀ (gPt_pos hYapos hη.le _)).mpr (by
            calc (hNlo x : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show hNlo x ≤ n by omega)
              _ = ((n / p : ℕ) : ℝ) * (p : ℝ) := hpm.symm
              _ ≤ ((n / p : ℕ) : ℝ) * gPt (hYa x δ : ℝ) (hEta x) (j + 1) := mul_le_mul_of_nonneg_left hp_le_pt (Nat.cast_nonneg _))),
          Nat.le_floor ((le_div_iff₀ (gPt_pos hYapos hη.le j)).mpr (by
            calc ((n / p : ℕ) : ℝ) * gPt (hYa x δ : ℝ) (hEta x) j
                ≤ ((n / p : ℕ) : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hp_gt_pt.le (Nat.cast_nonneg _)
              _ = (n : ℝ) := hpm
              _ ≤ (hNhi x : ℝ) := by exact_mod_cast hnhi))⟩, hm_pr⟩
        calc (1 : ℝ) = if (n / p) * p = n then (1 : ℝ) else 0 := by rw [Nat.div_mul_cancel hpn]; simp
          _ ≤ ∑ m ∈ step1T2Mset x δ j, if m * p = n then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun m => if m * p = n then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hm_in
      · rw [ite_eq_right hm_pr]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [ite_eq_right hpn]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  -- (c) `exactStep1Gap ≤ wGapSmooth (pStep1Gap)`:
  have hS1Gap_le :
      (∑ p ∈ pStep1Gap x δ, if p ∣ n then roughInd (p - 1) (n / p) else 0) ≤
        wGapSmooth x δ (pStep1Gap x δ) n := by
    refine exactGap_le_wGapSmooth hp (fun p hp_m => ?_) (fun p => p - 1) (fun p hp_m => ?_) hnI
    · have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp_m).1
      exact Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans hp.hsqrt_lt_Yhi.le⟩
    · have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_m).1).1
      have := hp.hRsel_le_Ylo; omega
  -- (d) Partition `hLeaves x δ` into `Drop`, `GapEven`, `GapOdd`, `T2LoEven`, `T2LoOdd`, `T2HiEven`, `T2HiOdd`!
  set L_drop := (hLeaves x δ).filter (fun S => hYb x δ < subsetProd S ∨
    (subsetProd S ≤ hYa x δ ∧ ∃ h : S.Nonempty, hYb x δ < subsetProd S * S.min' h))
  set L_gapEv := (hLeaves x δ).filter (fun S => Even S.card ∧ hYlo x δ < subsetProd S ∧ subsetProd S ≤ hYhi x δ)
  set L_gapOd := leavesGapOdd x δ
  set L_loEv := (hLeaves x δ).filter (fun S => Even S.card ∧ hYa x δ < subsetProd S ∧ subsetProd S ≤ hYlo x δ)
  set L_loOd := (hLeaves x δ).filter (fun S => Odd S.card ∧ hYa x δ < subsetProd S ∧ subsetProd S ≤ hYlo x δ)
  set L_hiEv := (hLeaves x δ).filter (fun S => Even S.card ∧ hYhi x δ < subsetProd S ∧ subsetProd S ≤ hYb x δ)
  set L_hiOd := (hLeaves x δ).filter (fun S => Odd S.card ∧ hYhi x δ < subsetProd S ∧ subsetProd S ≤ hYb x δ)
  let leafTerm : Finset ℕ → ℝ := fun S =>
    (-1 : ℝ) ^ S.card * (if h : S.Nonempty then
      if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0 else 0)
  -- Exhaustive disjointness of the 7 leaf buckets:
  have hleaves_split : (∑ S ∈ hLeaves x δ, leafTerm S) =
      (∑ S ∈ L_drop, leafTerm S) + (∑ S ∈ L_gapEv, leafTerm S) + (∑ S ∈ L_gapOd, leafTerm S) +
      (∑ S ∈ L_loEv, leafTerm S) + (∑ S ∈ L_loOd, leafTerm S) +
      (∑ S ∈ L_hiEv, leafTerm S) + (∑ S ∈ L_hiOd, leafTerm S) := by
    have hdisj7 : ∀ S ∈ hLeaves x δ,
        leafTerm S =
          (if S ∈ L_drop then leafTerm S else 0) + (if S ∈ L_gapEv then leafTerm S else 0) +
          (if S ∈ L_gapOd then leafTerm S else 0) + (if S ∈ L_loEv then leafTerm S else 0) +
          (if S ∈ L_loOd then leafTerm S else 0) + (if S ∈ L_hiEv then leafTerm S else 0) +
          (if S ∈ L_hiOd then leafTerm S else 0) := fun S hS => by
      have hLeaf : IsLeaf (hYa x δ) (hYb x δ) S := (Finset.mem_filter.mp hS).2
      have hne : S.Nonempty := hLeaf.1
      have hnot_unf_iff : hYa x δ < subsetProd S ∨ (Even S.card ∧ hYb x δ < subsetProd S * S.min' hne) := by
        by_contra h; push Not at h
        have hpar : IsUnfolded (hYa x δ) (hYb x δ) (subsetParent S) := hLeaf.2.1
        have hu : IsUnfolded (hYa x δ) (hYb x δ) S := (isUnfolded_nonempty_iff hne).mpr
          ⟨hpar, h.1, by by_cases ho : Odd S.card; exact Or.inl ho; exact Or.inr (h.2 (Nat.not_odd_iff_even.mp ho))⟩
        exact hLeaf.2.2 hu
      have h1 := hp.hYa_lt_Ylo; have h2 := hp.hYlo_lt_sqrt; have h3 := hp.hsqrt_lt_Yhi; have h4 := hp.hYhi_lt_Yb
      by_cases hD : hYb x δ < subsetProd S ∨ (subsetProd S ≤ hYa x δ ∧ ∃ h : S.Nonempty, hYb x δ < subsetProd S * S.min' h)
      · have hmD : S ∈ L_drop := Finset.mem_filter.mpr ⟨hS, hD⟩
        have hnot1 : S ∉ L_gapEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hnot2 : S ∉ L_gapOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hnot3 : S ∉ L_loEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hnot4 : S ∉ L_loOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hnot5 : S ∉ L_hiEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hnot6 : S ∉ L_hiOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
        simp [hmD, hnot1, hnot2, hnot3, hnot4, hnot5, hnot6]
      · have hnotD : S ∉ L_drop := fun h => hD (Finset.mem_filter.mp h).2
        have hgt_Ya : hYa x δ < subsetProd S := by
          rcases hnot_unf_iff with hgt | ⟨_, hmul⟩
          · exact hgt
          · by_contra hle; exact hD (Or.inr ⟨by omega, hne, hmul⟩)
        have hle_Yb : subsetProd S ≤ hYb x δ := by by_contra hgt; exact hD (Or.inl (by omega))
        by_cases hlo : subsetProd S ≤ hYlo x δ
        · by_cases hev : Even S.card
          · have hnotO : ¬ Odd S.card := Nat.not_odd_iff_even.mpr hev
            have hm : S ∈ L_loEv := Finset.mem_filter.mpr ⟨hS, hev, hgt_Ya, hlo⟩
            have h1' : S ∉ L_gapEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
            have h2' : S ∉ L_gapOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
            have h3' : S ∉ L_loOd := fun h => hnotO (Finset.mem_filter.mp h).2.1
            have h4' : S ∉ L_hiEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
            have h5' : S ∉ L_hiOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
            simp [hnotD, hm, h1', h2', h3', h4', h5']
          · have hod : Odd S.card := Nat.not_even_iff_odd.mp hev
            have hm : S ∈ L_loOd := Finset.mem_filter.mpr ⟨hS, hod, hgt_Ya, hlo⟩
            have h1' : S ∉ L_gapEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
            have h2' : S ∉ L_gapOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
            have h3' : S ∉ L_loEv := fun h => hev (Finset.mem_filter.mp h).2.1
            have h4' : S ∉ L_hiEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
            have h5' : S ∉ L_hiOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
            simp [hnotD, hm, h1', h2', h3', h4', h5']
        · by_cases hhi : subsetProd S ≤ hYhi x δ
          · by_cases hev : Even S.card
            · have hnotO : ¬ Odd S.card := Nat.not_odd_iff_even.mpr hev
              have hm : S ∈ L_gapEv := Finset.mem_filter.mpr ⟨hS, hev, by omega, hhi⟩
              have h1' : S ∉ L_gapOd := fun h => hnotO (Finset.mem_filter.mp h).2.1
              have h2' : S ∉ L_loEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h3' : S ∉ L_loOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h4' : S ∉ L_hiEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h5' : S ∉ L_hiOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              simp [hnotD, hm, h1', h2', h3', h4', h5']
            · have hod : Odd S.card := Nat.not_even_iff_odd.mp hev
              have hm : S ∈ L_gapOd := Finset.mem_filter.mpr ⟨hS, hod, by omega, hhi⟩
              have h1' : S ∉ L_gapEv := fun h => hev (Finset.mem_filter.mp h).2.1
              have h2' : S ∉ L_loEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h3' : S ∉ L_loOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h4' : S ∉ L_hiEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h5' : S ∉ L_hiOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              simp [hnotD, hm, h1', h2', h3', h4', h5']
          · by_cases hev : Even S.card
            · have hnotO : ¬ Odd S.card := Nat.not_odd_iff_even.mpr hev
              have hm : S ∈ L_hiEv := Finset.mem_filter.mpr ⟨hS, hev, by omega, hle_Yb⟩
              have h1' : S ∉ L_gapEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h2' : S ∉ L_gapOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h3' : S ∉ L_loEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h4' : S ∉ L_loOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h5' : S ∉ L_hiOd := fun h => hnotO (Finset.mem_filter.mp h).2.1
              simp [hnotD, hm, h1', h2', h3', h4', h5']
            · have hod : Odd S.card := Nat.not_even_iff_odd.mp hev
              have hm : S ∈ L_hiOd := Finset.mem_filter.mpr ⟨hS, hod, by omega, hle_Yb⟩
              have h1' : S ∉ L_gapEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h2' : S ∉ L_gapOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h3' : S ∉ L_loEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h4' : S ∉ L_loOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h5' : S ∉ L_hiEv := fun h => hev (Finset.mem_filter.mp h).2.1
              simp [hnotD, hm, h1', h2', h3', h4', h5']
    calc ∑ S ∈ hLeaves x δ, leafTerm S
        = ∑ S ∈ hLeaves x δ, ((if S ∈ L_drop then leafTerm S else 0) + (if S ∈ L_gapEv then leafTerm S else 0) +
            (if S ∈ L_gapOd then leafTerm S else 0) + (if S ∈ L_loEv then leafTerm S else 0) +
            (if S ∈ L_loOd then leafTerm S else 0) + (if S ∈ L_hiEv then leafTerm S else 0) +
            (if S ∈ L_hiOd then leafTerm S else 0)) := Finset.sum_congr rfl hdisj7
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          have hf : ∀ (A : Finset (Finset ℕ)), A ⊆ hLeaves x δ → (hLeaves x δ).filter (· ∈ A) = A := fun A hA => by
            ext S; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
          rw [hf L_drop (Finset.filter_subset _ _), hf L_gapEv (Finset.filter_subset _ _),
            hf L_gapOd (Finset.filter_subset _ _), hf L_loEv (Finset.filter_subset _ _),
            hf L_loOd (Finset.filter_subset _ _), hf L_hiEv (Finset.filter_subset _ _),
            hf L_hiOd (Finset.filter_subset _ _)]
  -- Drop nonnegative `L_drop` and `L_gapEv`!
  have hDrop_nn : 0 ≤ ∑ S ∈ L_drop, leafTerm S := Finset.sum_nonneg fun S hS => by
    obtain ⟨hSL, hDr⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSP, hLeaf⟩ := Finset.mem_filter.mp hSL
    have hDr' : hYb x δ < subsetProd S ∨ (subsetProd S ≤ hYa x δ ∧ hYb x δ < subsetProd S * S.min' hLeaf.1) := by
      rcases hDr with h1 | ⟨h1, _, h2⟩; exact Or.inl h1; exact Or.inr ⟨h1, h2⟩
    have hev := leaf_drop_even_and_card (Finset.mem_powerset.mp hSP) hLeaf hDr'
    dsimp only [leafTerm]; rw [hev.neg_one_pow, one_mul, dite_eq_left hLeaf.1]
    split_ifs; exact roughInd_nonneg _ _; exact le_rfl
  have hGapEv_nn : 0 ≤ ∑ S ∈ L_gapEv, leafTerm S := Finset.sum_nonneg fun S hS => by
    obtain ⟨hSL, hev, _, _⟩ := Finset.mem_filter.mp hS
    dsimp only [leafTerm]; rw [hev.neg_one_pow, one_mul]; split_ifs; exact roughInd_nonneg _ _; exact le_rfl; exact le_rfl
  -- Bound `- ∑ S ∈ L_gapOd, leafTerm S ≤ wGapSmooth (pGapOdd)`:
  have hGapOd_le : -(∑ S ∈ L_gapOd, leafTerm S) ≤ wGapSmooth x δ (pGapOdd x δ) n := by
    let z_of : ℕ → ℕ := fun d =>
      if h : ∃ S ∈ L_gapOd, subsetProd S = d then
        let S := Classical.choose h
        if hne : S.Nonempty then S.min' hne - 1 else 0
      else 0
    have hsum_eq : -(∑ S ∈ L_gapOd, leafTerm S) =
        ∑ d ∈ pGapOdd x δ, if d ∣ n then roughInd (z_of d) (n / d) else 0 := by
      rw [← Finset.sum_neg_distrib]
      unfold pGapOdd
      rw [Finset.sum_image (by exact (subsetProd_injOn_hPa x δ).mono (fun S hS => (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1))]
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨hSL, hod, _, _⟩ := Finset.mem_filter.mp hS
      have hne : S.Nonempty := (Finset.mem_filter.mp hSL).2.1
      dsimp only [leafTerm]; rw [hod.neg_one_pow, neg_one_mul, neg_neg, dite_eq_left hne]
      have hz_eq : z_of (subsetProd S) = S.min' hne - 1 := by
        have hex : ∃ S' ∈ L_gapOd, subsetProd S' = subsetProd S := ⟨S, hS, rfl⟩
        dsimp only [z_of]; rw [dite_eq_left hex]
        have hspec := Classical.choose_spec hex
        have hSeq : Classical.choose hex = S := subsetProd_injOn_hPa x δ
          (Finset.mem_filter.mp (Finset.mem_filter.mp hspec.1).1).1 (Finset.mem_filter.mp hSL).1 hspec.2
        simp only [hSeq, dite_eq_left hne]
      rw [hz_eq]
    rw [hsum_eq]
    refine exactGap_le_wGapSmooth hp (fun d hd => ?_) z_of (fun d hd => ?_) hnI
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
      have := (Finset.mem_filter.mp hS).2.2; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hSL, _, hlo, _⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSP, hLeaf⟩ := Finset.mem_filter.mp hSL
      have hne : S.Nonempty := hLeaf.1
      have hz_eq : z_of (subsetProd S) = S.min' hne - 1 := by
        have hex : ∃ S' ∈ L_gapOd, subsetProd S' = subsetProd S := ⟨S, hS, rfl⟩
        dsimp only [z_of]; rw [dite_eq_left hex]
        have hspec := Classical.choose_spec hex
        have hSeq : Classical.choose hex = S := subsetProd_injOn_hPa x δ
          (Finset.mem_filter.mp (Finset.mem_filter.mp hspec.1).1).1 hSP hspec.2
        simp only [hSeq, dite_eq_left hne]
      rw [hz_eq]
      -- Show `hYlo / hYa ≤ S.min' hne` (since `subsetParent S` is unfolded ⇒ `subsetProd (subsetParent S) ≤ hYa`)!
      have hpar_le : subsetProd (subsetParent S) ≤ hYa x δ := by
        by_cases hneP : (subsetParent S).Nonempty
        · exact ((isUnfolded_nonempty_iff hneP).mp hLeaf.2.1).2.1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hneP]; unfold subsetProd; simp
          have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega
      have hprod_eq : subsetProd S = subsetProd (subsetParent S) * S.min' hne := by
        unfold subsetProd subsetParent; rw [dite_eq_left hne, mul_comm]
        exact (Finset.mul_prod_erase S id (Finset.min'_mem S hne)).symm
      have hmin_ge : hYlo x δ / hYa x δ ≤ S.min' hne := by
        refine Nat.div_le_of_le_mul ?_
        have h1 : subsetProd (subsetParent S) * S.min' hne ≤ hYa x δ * S.min' hne :=
          Nat.mul_le_mul_right _ hpar_le
        omega
      have := hp.hRsel_le_gap_min; omega
  -- Helper: pointwise comparison for `T2LoEven`, `T2LoOdd`, `T2HiEven`, `T2HiOdd`!
  -- (e) `wT2LoEven ≤ ∑ S ∈ L_loEv, leafTerm S`:
  have hLoEv_le : wT2LoEven x δ n ≤ ∑ S ∈ L_loEv, leafTerm S := by
    have hpart : L_loEv = (Finset.range (hJgrid x)).biUnion fun i =>
        (Finset.range (hJgrid x)).biUnion fun j => t2LoSbox x δ (fun T => Odd T.card) i j := by
      ext S; simp only [Finset.mem_biUnion, Finset.mem_range, L_loEv, t2LoSbox, Finset.mem_filter]
      constructor
      · rintro ⟨hSL, hev, hlo, hhi⟩
        have hLeaf := (Finset.mem_filter.mp hSL).2
        have hSP := Finset.mem_powerset.mp (Finset.mem_filter.mp hSL).1
        have hne : S.Nonempty := hLeaf.1
        have hmin_mem := hSP (Finset.min'_mem S hne)
        have hminI := Finset.mem_Icc.mp (Finset.mem_filter.mp hmin_mem).1
        have hcovP := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hZ0 x by have := hp.hZ0_ge; omega))
          (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega : 1 ≤ hYa x δ)
          (by have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
        have hcovN := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hYa x δ by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega))
          (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; omega : 1 ≤ hYlo x δ)
          (by have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
        have hmP : S.min' hne ∈ (Finset.range (hJgrid x)).biUnion (fun i => Finset.Icc (gLo (hZ0 x : ℝ) (hEta x) i + 1) (gHi (hZ0 x : ℝ) (hEta x) i)) := by
          rw [gGrid_biUnion_eq hZ0pos.le hη.le, Nat.floor_natCast]
          exact Finset.mem_Icc.mpr ⟨hminI.1, hminI.2.trans hcovP⟩
        have hmN : subsetProd S ∈ (Finset.range (hJgrid x)).biUnion (fun j => Finset.Icc (gLo (hYa x δ : ℝ) (hEta x) j + 1) (gHi (hYa x δ : ℝ) (hEta x) j)) := by
          rw [gGrid_biUnion_eq hYapos.le hη.le, Nat.floor_natCast]
          exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans hcovN⟩
        obtain ⟨i, hi, hPi⟩ := Finset.mem_biUnion.mp hmP
        obtain ⟨j, hj, hNj⟩ := Finset.mem_biUnion.mp hmN
        refine ⟨i, Finset.mem_range.mp hi, j, Finset.mem_range.mp hj, hSL, (odd_parent_iff_even hne).mpr hev,
          fun h' => by rw [show S.min' h' = S.min' hne from rfl]; have := Finset.mem_Icc.mp hPi; exact ⟨by omega, le_min hminI.2 this.2⟩,
          hlo, hhi, by have := Finset.mem_Icc.mp hNj; omega, le_min hhi (Finset.mem_Icc.mp hNj).2⟩
      · rintro ⟨_, _, _, _, hSL, hpar, _, hlo, hhi, _, _⟩
        exact ⟨hSL, (odd_parent_iff_even (Finset.mem_filter.mp hSL).2.1).mp hpar, hlo, hhi⟩
    have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ)
        (fun i => (Finset.range (hJgrid x)).biUnion fun j => t2LoSbox x δ (fun T => Odd T.card) i j) := by
      intro i₁ hi1 i₂ hi2 hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      obtain ⟨_, _, hS1⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨_, _, hS2⟩ := Finset.mem_biUnion.mp h2
      have hneS := (Finset.mem_filter.mp (mem_t2LoSbox.mp hS1).1).2.1
      have h1m := (mem_t2LoSbox.mp hS1).2.2.1 hneS
      have h2m := (mem_t2LoSbox.mp hS2).2.2.1 hneS
      exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hZ0pos.le hη.le (hJgrid x) hi1 hi2 hne)
        (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
        (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
    have hdisj_j : ∀ i, Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ)
        (fun j => t2LoSbox x δ (fun T => Odd T.card) i j) := fun i j₁ hj1 j₂ hj2 hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      have h1m := (mem_t2LoSbox.mp h1).2.2.2.2.2
      have h2m := (mem_t2LoSbox.mp h2).2.2.2.2.2
      exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hYapos.le hη.le (hJgrid x) hj1 hj2 hne)
        (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
        (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
    conv_rhs => rw [hpart, Finset.sum_biUnion hdisj_i]
    unfold wT2LoEven
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_biUnion (hdisj_j i)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_comm]
    unfold t2LoNset
    rw [Finset.sum_image (by exact (subsetProd_injOn_hPa x δ).mono (fun S hS => (Finset.mem_filter.mp (mem_t2LoSbox.mp hS).1).1))]
    refine Finset.sum_le_sum fun S hS => ?_
    obtain ⟨hSL, hpar, hminP, _, _, _, _⟩ := mem_t2LoSbox.mp hS
    have hne : S.Nonempty := (Finset.mem_filter.mp hSL).2.1
    have hev : Even S.card := (odd_parent_iff_even hne).mp hpar
    have hd_pos : 1 ≤ subsetProd S := subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp hSL).1
    dsimp only [leafTerm]; rw [hev.neg_one_pow, one_mul, dite_eq_left hne]
    by_cases hdvd : subsetProd S ∣ n
    · rw [ite_eq_left hdvd]
      have hle1 : (∑ m ∈ t2LoMsetEven x δ i j, if m * subsetProd S = n then (1 : ℝ) else 0) ≤
          if n / subsetProd S ∈ t2LoMsetEven x δ i j then 1 else 0 := by
        by_cases hmem : n / subsetProd S ∈ t2LoMsetEven x δ i j
        · rw [ite_eq_left hmem, Finset.sum_eq_single (n / subsetProd S)]
          · rw [Nat.div_mul_cancel hdvd]; simp
          · intro m _ hne_m; refine ite_eq_right fun h => hne_m ?_; rw [← h, Nat.mul_div_cancel _ hd_pos]
          · intro hnot; exact absurd hmem hnot
        · rw [ite_eq_right hmem]
          exact le_of_eq (Finset.sum_eq_zero fun m hm => ite_eq_right fun h => hmem (by rw [← h, Nat.mul_div_cancel _ hd_pos]; exact hm))
      refine hle1.trans ?_
      split_ifs with hmem
      · have hrough_m := (Finset.mem_filter.mp hmem).2
        unfold roughInd; rw [ite_eq_left (fun p hp_m => by have := hrough_m p hp_m; have := (hminP hne).2; omega)]
      · exact roughInd_nonneg _ _
    · rw [ite_eq_right hdvd]
      exact le_of_eq (Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hdvd ⟨m, by rw [mul_comm, h]⟩)
  -- (f) `- ∑ S ∈ L_loOd, leafTerm S ≤ wT2LoOdd`:
  have hLoOd_le : -(∑ S ∈ L_loOd, leafTerm S) ≤ wT2LoOdd x δ n := by
    have hpart : L_loOd = (Finset.range (hJgrid x)).biUnion fun i =>
        (Finset.range (hJgrid x)).biUnion fun j => t2LoSbox x δ (fun T => Even T.card) i j := by
      ext S; simp only [Finset.mem_biUnion, Finset.mem_range, L_loOd, t2LoSbox, Finset.mem_filter]
      constructor
      · rintro ⟨hSL, hod, hlo, hhi⟩
        have hLeaf := (Finset.mem_filter.mp hSL).2
        have hSP := Finset.mem_powerset.mp (Finset.mem_filter.mp hSL).1
        have hne : S.Nonempty := hLeaf.1
        have hminI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hSP (Finset.min'_mem S hne))).1
        have hcovP := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hZ0 x by have := hp.hZ0_ge; omega))
          (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega : 1 ≤ hYa x δ)
          (by have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
        have hcovN := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hYa x δ by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega))
          (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; omega : 1 ≤ hYlo x δ)
          (by have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
        have hmP : S.min' hne ∈ (Finset.range (hJgrid x)).biUnion (fun i => Finset.Icc (gLo (hZ0 x : ℝ) (hEta x) i + 1) (gHi (hZ0 x : ℝ) (hEta x) i)) := by
          rw [gGrid_biUnion_eq hZ0pos.le hη.le, Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨hminI.1, hminI.2.trans hcovP⟩
        have hmN : subsetProd S ∈ (Finset.range (hJgrid x)).biUnion (fun j => Finset.Icc (gLo (hYa x δ : ℝ) (hEta x) j + 1) (gHi (hYa x δ : ℝ) (hEta x) j)) := by
          rw [gGrid_biUnion_eq hYapos.le hη.le, Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans hcovN⟩
        obtain ⟨i, hi, hPi⟩ := Finset.mem_biUnion.mp hmP
        obtain ⟨j, hj, hNj⟩ := Finset.mem_biUnion.mp hmN
        refine ⟨i, Finset.mem_range.mp hi, j, Finset.mem_range.mp hj, hSL, (even_parent_iff_odd hne).mpr hod,
          fun h' => by rw [show S.min' h' = S.min' hne from rfl]; have := Finset.mem_Icc.mp hPi; exact ⟨by omega, le_min hminI.2 this.2⟩,
          hlo, hhi, by have := Finset.mem_Icc.mp hNj; omega, le_min hhi (Finset.mem_Icc.mp hNj).2⟩
      · rintro ⟨_, _, _, _, hSL, hpar, _, hlo, hhi, _, _⟩
        exact ⟨hSL, (even_parent_iff_odd (Finset.mem_filter.mp hSL).2.1).mp hpar, hlo, hhi⟩
    have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ)
        (fun i => (Finset.range (hJgrid x)).biUnion fun j => t2LoSbox x δ (fun T => Even T.card) i j) := by
      intro i₁ hi1 i₂ hi2 hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      obtain ⟨_, _, hS1⟩ := Finset.mem_biUnion.mp h1; obtain ⟨_, _, hS2⟩ := Finset.mem_biUnion.mp h2
      have hneS := (Finset.mem_filter.mp (mem_t2LoSbox.mp hS1).1).2.1
      have h1m := (mem_t2LoSbox.mp hS1).2.2.1 hneS; have h2m := (mem_t2LoSbox.mp hS2).2.2.1 hneS
      exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hZ0pos.le hη.le (hJgrid x) hi1 hi2 hne)
        (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
        (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
    have hdisj_j : ∀ i, Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ)
        (fun j => t2LoSbox x δ (fun T => Even T.card) i j) := fun i j₁ hj1 j₂ hj2 hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      have h1m := (mem_t2LoSbox.mp h1).2.2.2.2.2; have h2m := (mem_t2LoSbox.mp h2).2.2.2.2.2
      exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hYapos.le hη.le (hJgrid x) hj1 hj2 hne)
        (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
        (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
    rw [← Finset.sum_neg_distrib, hpart, Finset.sum_biUnion hdisj_i]
    unfold wT2LoOdd
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_biUnion (hdisj_j i)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_comm]
    unfold t2LoNset
    rw [Finset.sum_image (by exact (subsetProd_injOn_hPa x δ).mono (fun S hS => (Finset.mem_filter.mp (mem_t2LoSbox.mp hS).1).1))]
    refine Finset.sum_le_sum fun S hS => ?_
    obtain ⟨hSL, hpar, hminP, _, _, hN1, hN2⟩ := mem_t2LoSbox.mp hS
    have hne : S.Nonempty := (Finset.mem_filter.mp hSL).2.1
    have hod : Odd S.card := (even_parent_iff_odd hne).mp hpar
    dsimp only [leafTerm]; rw [hod.neg_one_pow, neg_one_mul, neg_neg, dite_eq_left hne]
    by_cases hdvd : subsetProd S ∣ n
    · rw [ite_eq_left hdvd]
      unfold roughInd; split_ifs with hrough
      · have hd_gt : gPt (hYa x δ : ℝ) (hEta x) j < (subsetProd S : ℝ) := by
          have h1 : (gLo (hYa x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (subsetProd S : ℝ) := by exact_mod_cast hN1
          unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (hYa x δ : ℝ) (hEta x) j), h1]
        have hd_le : (subsetProd S : ℝ) ≤ gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
          (by exact_mod_cast (hN2.trans (min_le_right _ _)) : (subsetProd S : ℝ) ≤ _).trans
            (Nat.floor_le (gPt_pos hYapos hη.le _).le)
        have hdm : ((n / subsetProd S : ℕ) : ℝ) * (subsetProd S : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
        have hm_in : n / subsetProd S ∈ t2LoMsetOdd x δ i j := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨
          Nat.floor_le_of_le ((div_le_iff₀ (gPt_pos hYapos hη.le _)).mpr (by
            calc (hNlo x : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show hNlo x ≤ n by omega)
              _ = ((n / subsetProd S : ℕ) : ℝ) * (subsetProd S : ℝ) := hdm.symm
              _ ≤ ((n / subsetProd S : ℕ) : ℝ) * gPt (hYa x δ : ℝ) (hEta x) (j + 1) := mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg _))),
          Nat.le_floor ((le_div_iff₀ (gPt_pos hYapos hη.le j)).mpr (by
            calc ((n / subsetProd S : ℕ) : ℝ) * gPt (hYa x δ : ℝ) (hEta x) j
                ≤ ((n / subsetProd S : ℕ) : ℝ) * (subsetProd S : ℝ) := mul_le_mul_of_nonneg_left hd_gt.le (Nat.cast_nonneg _)
              _ = (n : ℝ) := hdm
              _ ≤ (hNhi x : ℝ) := by exact_mod_cast hnhi))⟩,
          fun p hp_m => by have := hrough p hp_m; have := (hminP hne).1; omega⟩
        calc (1 : ℝ) = if (n / subsetProd S) * subsetProd S = n then (1 : ℝ) else 0 := by rw [Nat.div_mul_cancel hdvd]; simp
          _ ≤ ∑ m ∈ t2LoMsetOdd x δ i j, if m * subsetProd S = n then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun m => if m * subsetProd S = n then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hm_in
      · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [ite_eq_right hdvd]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  -- (g) `wT2HiEven ≤ ∑ S ∈ L_hiEv, leafTerm S`:
  have hHiEv_le : wT2HiEven x δ n ≤ ∑ S ∈ L_hiEv, leafTerm S := by
    have hpart : L_hiEv = (Finset.range (hJgrid x)).biUnion fun i =>
        (Finset.range (hJgrid x)).biUnion fun j => t2HiSbox x δ (fun T => Odd T.card) i j := by
      ext S; simp only [Finset.mem_biUnion, Finset.mem_range, L_hiEv, t2HiSbox, Finset.mem_filter]
      constructor
      · rintro ⟨hSL, hev, hlo, hhi⟩
        have hLeaf := (Finset.mem_filter.mp hSL).2
        have hSP := Finset.mem_powerset.mp (Finset.mem_filter.mp hSL).1
        have hne : S.Nonempty := hLeaf.1
        have hminI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hSP (Finset.min'_mem S hne))).1
        have hcovP := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hZ0 x by have := hp.hZ0_ge; omega))
          (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega : 1 ≤ hYa x δ)
          (by have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
        have hcovM := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hYhi x δ by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; omega))
          (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; omega : 1 ≤ hYb x δ)
          (by have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
        have hmP : S.min' hne ∈ (Finset.range (hJgrid x)).biUnion (fun i => Finset.Icc (gLo (hZ0 x : ℝ) (hEta x) i + 1) (gHi (hZ0 x : ℝ) (hEta x) i)) := by
          rw [gGrid_biUnion_eq hZ0pos.le hη.le, Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨hminI.1, hminI.2.trans hcovP⟩
        have hmM : subsetProd S ∈ (Finset.range (hJgrid x)).biUnion (fun j => Finset.Icc (gLo (hYhi x δ : ℝ) (hEta x) j + 1) (gHi (hYhi x δ : ℝ) (hEta x) j)) := by
          rw [gGrid_biUnion_eq hYhipos.le hη.le, Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans hcovM⟩
        obtain ⟨i, hi, hPi⟩ := Finset.mem_biUnion.mp hmP
        obtain ⟨j, hj, hMj⟩ := Finset.mem_biUnion.mp hmM
        refine ⟨i, Finset.mem_range.mp hi, j, Finset.mem_range.mp hj, hSL, (odd_parent_iff_even hne).mpr hev,
          fun h' => by rw [show S.min' h' = S.min' hne from rfl]; have := Finset.mem_Icc.mp hPi; exact ⟨by omega, le_min hminI.2 this.2⟩,
          hlo, hhi, by have := Finset.mem_Icc.mp hMj; omega, le_min hhi (Finset.mem_Icc.mp hMj).2⟩
      · rintro ⟨_, _, _, _, hSL, hpar, _, hlo, hhi, _, _⟩
        exact ⟨hSL, (odd_parent_iff_even (Finset.mem_filter.mp hSL).2.1).mp hpar, hlo, hhi⟩
    have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ)
        (fun i => (Finset.range (hJgrid x)).biUnion fun j => t2HiSbox x δ (fun T => Odd T.card) i j) := by
      intro i₁ hi1 i₂ hi2 hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      obtain ⟨_, _, hS1⟩ := Finset.mem_biUnion.mp h1; obtain ⟨_, _, hS2⟩ := Finset.mem_biUnion.mp h2
      have hneS := (Finset.mem_filter.mp (mem_t2HiSbox.mp hS1).1).2.1
      have h1m := (mem_t2HiSbox.mp hS1).2.2.1 hneS; have h2m := (mem_t2HiSbox.mp hS2).2.2.1 hneS
      exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hZ0pos.le hη.le (hJgrid x) hi1 hi2 hne)
        (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
        (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
    have hdisj_j : ∀ i, Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ)
        (fun j => t2HiSbox x δ (fun T => Odd T.card) i j) := fun i j₁ hj1 j₂ hj2 hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      have h1m := (mem_t2HiSbox.mp h1).2.2.2.2.2; have h2m := (mem_t2HiSbox.mp h2).2.2.2.2.2
      exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hYhipos.le hη.le (hJgrid x) hj1 hj2 hne)
        (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
        (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
    conv_rhs => rw [hpart, Finset.sum_biUnion hdisj_i]
    unfold wT2HiEven
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_biUnion (hdisj_j i)]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold t2HiMset
    rw [Finset.sum_image (by exact (subsetProd_injOn_hPa x δ).mono (fun S hS => (Finset.mem_filter.mp (mem_t2HiSbox.mp hS).1).1))]
    refine Finset.sum_le_sum fun S hS => ?_
    obtain ⟨hSL, hpar, hminP, _, _, _, _⟩ := mem_t2HiSbox.mp hS
    have hne : S.Nonempty := (Finset.mem_filter.mp hSL).2.1
    have hev : Even S.card := (odd_parent_iff_even hne).mp hpar
    have hd_pos : 1 ≤ subsetProd S := subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp hSL).1
    dsimp only [leafTerm]; rw [hev.neg_one_pow, one_mul, dite_eq_left hne]
    by_cases hdvd : subsetProd S ∣ n
    · rw [ite_eq_left hdvd]
      have hle1 : (∑ m ∈ t2HiNsetEven x δ i j, if subsetProd S * m = n then (1 : ℝ) else 0) ≤
          if n / subsetProd S ∈ t2HiNsetEven x δ i j then 1 else 0 := by
        by_cases hmem : n / subsetProd S ∈ t2HiNsetEven x δ i j
        · rw [ite_eq_left hmem, Finset.sum_eq_single (n / subsetProd S)]
          · rw [Nat.mul_div_cancel' hdvd]; simp
          · intro m _ hne_m; refine ite_eq_right fun h => hne_m ?_; rw [← h, Nat.mul_div_cancel_left _ hd_pos]
          · intro hnot; exact absurd hmem hnot
        · rw [ite_eq_right hmem]
          exact le_of_eq (Finset.sum_eq_zero fun m hm => ite_eq_right fun h => hmem (by rw [← h, Nat.mul_div_cancel_left _ hd_pos]; exact hm))
      refine hle1.trans ?_
      split_ifs with hmem
      · have hrough_m := (Finset.mem_filter.mp hmem).2.2
        unfold roughInd; rw [ite_eq_left (fun p hp_m => by have := hrough_m p hp_m; have := (hminP hne).2; omega)]
      · exact roughInd_nonneg _ _
    · rw [ite_eq_right hdvd]
      exact le_of_eq (Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hdvd ⟨m, h.symm⟩)
  -- (h) `- ∑ S ∈ L_hiOd, leafTerm S ≤ wT2HiOdd`:
  have hHiOd_le : -(∑ S ∈ L_hiOd, leafTerm S) ≤ wT2HiOdd x δ n := by
    have hpart : L_hiOd = (Finset.range (hJgrid x)).biUnion fun i =>
        (Finset.range (hJgrid x)).biUnion fun j => t2HiSbox x δ (fun T => Even T.card) i j := by
      ext S; simp only [Finset.mem_biUnion, Finset.mem_range, L_hiOd, t2HiSbox, Finset.mem_filter]
      constructor
      · rintro ⟨hSL, hod, hlo, hhi⟩
        have hLeaf := (Finset.mem_filter.mp hSL).2
        have hSP := Finset.mem_powerset.mp (Finset.mem_filter.mp hSL).1
        have hne : S.Nonempty := hLeaf.1
        have hminI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hSP (Finset.min'_mem S hne))).1
        have hcovP := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hZ0 x by have := hp.hZ0_ge; omega))
          (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega : 1 ≤ hYa x δ)
          (by have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
        have hcovM := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hYhi x δ by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; omega))
          (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; omega : 1 ≤ hYb x δ)
          (by have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
        have hmP : S.min' hne ∈ (Finset.range (hJgrid x)).biUnion (fun i => Finset.Icc (gLo (hZ0 x : ℝ) (hEta x) i + 1) (gHi (hZ0 x : ℝ) (hEta x) i)) := by
          rw [gGrid_biUnion_eq hZ0pos.le hη.le, Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨hminI.1, hminI.2.trans hcovP⟩
        have hmM : subsetProd S ∈ (Finset.range (hJgrid x)).biUnion (fun j => Finset.Icc (gLo (hYhi x δ : ℝ) (hEta x) j + 1) (gHi (hYhi x δ : ℝ) (hEta x) j)) := by
          rw [gGrid_biUnion_eq hYhipos.le hη.le, Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans hcovM⟩
        obtain ⟨i, hi, hPi⟩ := Finset.mem_biUnion.mp hmP
        obtain ⟨j, hj, hMj⟩ := Finset.mem_biUnion.mp hmM
        refine ⟨i, Finset.mem_range.mp hi, j, Finset.mem_range.mp hj, hSL, (even_parent_iff_odd hne).mpr hod,
          fun h' => by rw [show S.min' h' = S.min' hne from rfl]; have := Finset.mem_Icc.mp hPi; exact ⟨by omega, le_min hminI.2 this.2⟩,
          hlo, hhi, by have := Finset.mem_Icc.mp hMj; omega, le_min hhi (Finset.mem_Icc.mp hMj).2⟩
      · rintro ⟨_, _, _, _, hSL, hpar, _, hlo, hhi, _, _⟩
        exact ⟨hSL, (even_parent_iff_odd (Finset.mem_filter.mp hSL).2.1).mp hpar, hlo, hhi⟩
    have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ)
        (fun i => (Finset.range (hJgrid x)).biUnion fun j => t2HiSbox x δ (fun T => Even T.card) i j) := by
      intro i₁ hi1 i₂ hi2 hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      obtain ⟨_, _, hS1⟩ := Finset.mem_biUnion.mp h1; obtain ⟨_, _, hS2⟩ := Finset.mem_biUnion.mp h2
      have hneS := (Finset.mem_filter.mp (mem_t2HiSbox.mp hS1).1).2.1
      have h1m := (mem_t2HiSbox.mp hS1).2.2.1 hneS; have h2m := (mem_t2HiSbox.mp hS2).2.2.1 hneS
      exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hZ0pos.le hη.le (hJgrid x) hi1 hi2 hne)
        (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
        (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
    have hdisj_j : ∀ i, Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ)
        (fun j => t2HiSbox x δ (fun T => Even T.card) i j) := fun i j₁ hj1 j₂ hj2 hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      have h1m := (mem_t2HiSbox.mp h1).2.2.2.2.2; have h2m := (mem_t2HiSbox.mp h2).2.2.2.2.2
      exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hYhipos.le hη.le (hJgrid x) hj1 hj2 hne)
        (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
        (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
    rw [← Finset.sum_neg_distrib, hpart, Finset.sum_biUnion hdisj_i]
    unfold wT2HiOdd
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_biUnion (hdisj_j i)]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold t2HiMset
    rw [Finset.sum_image (by exact (subsetProd_injOn_hPa x δ).mono (fun S hS => (Finset.mem_filter.mp (mem_t2HiSbox.mp hS).1).1))]
    refine Finset.sum_le_sum fun S hS => ?_
    obtain ⟨hSL, hpar, hminP, _, hYb_le, hM1, hM2⟩ := mem_t2HiSbox.mp hS
    have hne : S.Nonempty := (Finset.mem_filter.mp hSL).2.1
    have hod : Odd S.card := (even_parent_iff_odd hne).mp hpar
    have hd_pos : 1 ≤ subsetProd S := subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp hSL).1
    dsimp only [leafTerm]; rw [hod.neg_one_pow, neg_one_mul, neg_neg, dite_eq_left hne]
    by_cases hdvd : subsetProd S ∣ n
    · rw [ite_eq_left hdvd]
      unfold roughInd; split_ifs with hrough
      · have hd_gt : gPt (hYhi x δ : ℝ) (hEta x) j < (subsetProd S : ℝ) := by
          have h1 : (gLo (hYhi x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (subsetProd S : ℝ) := by exact_mod_cast hM1
          unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (hYhi x δ : ℝ) (hEta x) j), h1]
        have hd_le : (subsetProd S : ℝ) ≤ gPt (hYhi x δ : ℝ) (hEta x) (j + 1) :=
          (by exact_mod_cast (hM2.trans (min_le_right _ _)) : (subsetProd S : ℝ) ≤ _).trans
            (Nat.floor_le (gPt_pos hYhipos hη.le _).le)
        have hdm : ((n / subsetProd S : ℕ) : ℝ) * (subsetProd S : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
        have hm_ge2 : 2 ≤ n / subsetProd S := by
          have h1 : 10 ≤ hNlo x / hYb x δ := hp.hNlo_div_Yb_ge
          have h2 : hNlo x / hYb x δ ≤ n / subsetProd S :=
            (Nat.div_le_div_right (by omega)).trans (Nat.div_le_div_left hYb_le hd_pos)
          omega
        have hm_in : n / subsetProd S ∈ t2HiNsetOdd x δ i j := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨
          max_le hm_ge2 (Nat.floor_le_of_le ((div_le_iff₀ (gPt_pos hYhipos hη.le _)).mpr (by
            calc (hNlo x : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show hNlo x ≤ n by omega)
              _ = ((n / subsetProd S : ℕ) : ℝ) * (subsetProd S : ℝ) := hdm.symm
              _ ≤ ((n / subsetProd S : ℕ) : ℝ) * gPt (hYhi x δ : ℝ) (hEta x) (j + 1) := mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg _)))),
          Nat.le_floor ((le_div_iff₀ (gPt_pos hYhipos hη.le j)).mpr (by
            calc ((n / subsetProd S : ℕ) : ℝ) * gPt (hYhi x δ : ℝ) (hEta x) j
                ≤ ((n / subsetProd S : ℕ) : ℝ) * (subsetProd S : ℝ) := mul_le_mul_of_nonneg_left hd_gt.le (Nat.cast_nonneg _)
              _ = (n : ℝ) := hdm
              _ ≤ (hNhi x : ℝ) := by exact_mod_cast hnhi))⟩,
          hm_ge2, fun p hp_m => by have := hrough p hp_m; have := (hminP hne).1; omega⟩
        calc (1 : ℝ) = if subsetProd S * (n / subsetProd S) = n then (1 : ℝ) else 0 := by rw [Nat.mul_div_cancel' hdvd]; simp
          _ ≤ ∑ m ∈ t2HiNsetOdd x δ i j, if subsetProd S * m = n then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun m => if subsetProd S * m = n then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hm_in
      · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [ite_eq_right hdvd]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  -- Combine everything via `hstep1`, `htree`, `hsplit_s1`, `hleaves_split`!
  have hs1_eq : (∑ p ∈ (Finset.Icc (hYa x δ + 1) ⌊Real.sqrt x⌋₊).filter Nat.Prime,
        if p ∣ n then roughInd (p - 1) (n / p) else 0) =
      (∑ p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime,
        if p ∣ n then roughInd (p - 1) (n / p) else 0) +
      (∑ p ∈ pStep1Gap x δ, if p ∣ n then roughInd (p - 1) (n / p) else 0) := by
    rw [hsplit_s1, Finset.sum_union hdisj_s1]
  unfold harmanMinorant
  change _ ≤ roughInd ⌊Real.sqrt x⌋₊ n
  rw [hstep1, hs1_eq, htree]
  change _ ≤ (∑ S ∈ hUnf x δ, (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then roughInd (hZ0 x) (n / subsetProd S) else 0)) +
    (∑ S ∈ hLeaves x δ, leafTerm S) - _
  rw [hleaves_split]
  linarith only [hUnf_le, hS1T2_le, hS1Gap_le, hDrop_nn, hGapEv_nn, hGapOd_le, hLoEv_le, hLoOd_le, hHiEv_le, hHiOd_le]

/-- Zero-loss coprime-sum shortcut: for EVERY `1 ≤ q ≤ x^{1/2 + δ}`,
`∑ n ∈ Icc 1 (hNmax x), harmanMinorant x δ n ≤ ∑ n ∈ (Icc 1 (hNmax x)).filter (·.Coprime q), harmanMinorant x δ n`! -/
theorem harmanMinorant_coprime_sum_ge {x δ : ℝ} (hp : HarmanParamsOk x δ) {q : ℕ}
    (hq1 : 1 ≤ q) (hq_le : (q : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ)) :
    (∑ n ∈ Finset.Icc 1 (hNmax x), harmanMinorant x δ n) ≤
      ∑ n ∈ (Finset.Icc 1 (hNmax x)).filter (fun n : ℕ => n.Coprime q), harmanMinorant x δ n := by
  let primeInd : ℕ → ℝ := fun n => if n ∈ Finset.Icc (hNlo x + 1) (hNhi x) ∧ n.Prime then 1 else 0
  have hdiff_nn : ∀ n : ℕ, 0 ≤ primeInd n - harmanMinorant x δ n := fun n =>
    sub_nonneg.mpr (harmanMinorant_le_prime hp n)
  have hdrop : (∑ n ∈ (Finset.Icc 1 (hNmax x)).filter (fun n : ℕ => n.Coprime q), (primeInd n - harmanMinorant x δ n)) ≤
      ∑ n ∈ Finset.Icc 1 (hNmax x), (primeInd n - harmanMinorant x δ n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => hdiff_nn n)
  -- Every prime `p ∈ Icc (hNlo x + 1) (hNhi x)` satisfies `p > q`, hence `p.Coprime q`!
  have hprime_eq : (∑ n ∈ (Finset.Icc 1 (hNmax x)).filter (fun n : ℕ => n.Coprime q), primeInd n) =
      ∑ n ∈ Finset.Icc 1 (hNmax x), primeInd n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hcop : n.Coprime q
    · exact ite_eq_left hcop
    · rw [ite_eq_right hcop]; symm; dsimp only [primeInd]
      refine ite_eq_right fun ⟨hnI, hpr⟩ => hcop ?_
      have hq_lt_n : q < n := by
        have h1 : (q : ℝ) < (hNlo x : ℝ) := lt_of_le_of_lt hq_le hp.hNlo_gt_Q
        have h2 : q < hNlo x := by exact_mod_cast h1
        have h3 := (Finset.mem_Icc.mp hnI).1; omega
      exact (hpr.coprime_iff_not_dvd).mpr (fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hprime_eq] at hdrop
  linarith only [hdrop]

end
end MaynardPascadi.Part1MinorantMain
