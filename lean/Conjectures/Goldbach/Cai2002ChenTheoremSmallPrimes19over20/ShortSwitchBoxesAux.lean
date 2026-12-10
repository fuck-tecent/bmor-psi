import Mathlib
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Core
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Mertens
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.SmallCore
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ShortConvBVAux
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ShortConvBV

open scoped BigOperators Classical
open Finset Filter CaiChenCore CaiSmallCore CaiShortConvBV

namespace CaiShortSwitchBoxes

/-! ### 1. Positive-Weight Switching Occupancies and 1D Hyperbola Cover Definitions -/

/-- Positive-weight switching occupancy vectors in `CaiChenCore.allSwitchOccs`. -/
def posSwitchOccs : List (List ℕ) :=
  CaiChenCore.allSwitchOccs.filter (fun v => decide (0 < CaiChenCore.weightMilli v))

/-- Uniform lower endpoint `N^(126/1000)` for the cofactor `u = m / p_last`. -/
noncomputable def uLoR (N : ℕ) : ℝ :=
  (N : ℝ) ^ ((126 : ℝ) / 1000)

/-- Uniform upper endpoint `N^(883/1000)` for the cofactor `u = m / p_last`. -/
noncomputable def uHiR (N : ℕ) : ℝ :=
  (N : ℝ) ^ ((883 : ℝ) / 1000)

/-- Lower endpoint of the last prime bin `v.getLastD 0`. -/
noncomputable def pLoR (N : ℕ) (v : List ℕ) : ℝ :=
  (N : ℝ) ^ CaiChenCore.cutR (v.getLastD 0)

/-- Upper endpoint of the last prime bin `v.getLastD 0`. -/
noncomputable def pHiR (N : ℕ) (v : List ℕ) : ℝ :=
  (N : ℝ) ^ CaiChenCore.cutR (v.getLastD 0 + 1)

/-- Ordered prime tuples in bin intervals matching `ids` whose product equals `u`. -/
noncomputable def binPrimeTupleSet (N : ℕ) : List ℕ → ℕ → Finset (List ℕ)
  | [], u => if u = 1 then {[]} else ∅
  | i :: rest, u =>
      ((CaiChenMertens.primeBin N (CaiChenCore.cutR i) (CaiChenCore.cutR (i + 1))).filter
          (fun p => p ∣ u)).biUnion fun p =>
        (binPrimeTupleSet N rest (u / p)).image (fun tl => p :: tl)

/-- Number of ordered prime tuples in bin intervals matching `ids` whose product equals `u`. -/
noncomputable def countBinPrimes (N : ℕ) : List ℕ → ℕ → ℕ
  | [], u => if u = 1 then 1 else 0
  | i :: rest, u =>
      ∑ p ∈ CaiChenMertens.primeBin N (CaiChenCore.cutR i) (CaiChenCore.cutR (i + 1)),
        if p ∣ u then countBinPrimes N rest (u / p) else 0

/-- Bilinear weight of a single rectangle `(I, J)` with cofactor weight `b` at integer `m`. -/
noncomputable def rectWeight (I J : Finset ℕ) (b : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I, if p * u = m then b u else 0

/-- Normalized switching rectangle-cover weight for occupancy `v` at integer `m`. -/
noncomputable def shortSwitchWeight (N : ℕ) (v : List ℕ) (m : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (geomCount N (uLoR N) (uHiR N)),
    rectWeight (uInterval N (uLoR N) j)
      (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j)
      (fun u => (countBinPrimes N v.dropLast u : ℝ)) m) / (CaiChenCore.occFact v : ℝ)

/-- Combined positive-weight switching multiset weight at integer `m`. -/
noncomputable def totalShortSwitchWeight (N : ℕ) (m : ℕ) : ℝ :=
  (posSwitchOccs.map (fun v => CaiChenCore.weightW v * shortSwitchWeight N v m)).sum

/-- Total mass of the short-interval cover for occupancy `v`. -/
noncomputable def shortSwitchMass (N : ℕ) (v : List ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (2 * N), shortSwitchWeight N v m

/-- Combined positive-weight total mass. -/
noncomputable def totalShortSwitchMass (N : ℕ) : ℝ :=
  (posSwitchOccs.map (fun v => CaiChenCore.weightW v * shortSwitchMass N v)).sum

/-- Coprime-restricted mass of the short-interval cover for occupancy `v`. -/
noncomputable def shortSwitchCoprimeMass (N : ℕ) (v : List ℕ) (q : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then shortSwitchWeight N v m else 0

/-- Combined positive-weight coprime-restricted mass. -/
noncomputable def totalShortSwitchCoprimeMass (N : ℕ) (q : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then totalShortSwitchWeight N m else 0

/-- Bilinear AP error of the short-interval rectangle family for occupancy `v` at modulus `q`. -/
noncomputable def shortSwitchError (N : ℕ) (v : List ℕ) (q : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (geomCount N (uLoR N) (uHiR N)),
    rectAPError (uInterval N (uLoR N) j)
      (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j)
      (fun u => (countBinPrimes N v.dropLast u : ℝ)) q) / (CaiChenCore.occFact v : ℝ)

/-- Combined positive-weight bilinear AP error at modulus `q`. -/
noncomputable def shortSwitchErrorSum (N : ℕ) (q : ℕ) : ℝ :=
  (posSwitchOccs.map (fun v => CaiChenCore.weightW v * shortSwitchError N v q)).sum

/-- Summed switched bilinear remainder error up to level `N^θSw` (`θSw = 89/200`). -/
noncomputable def shortSwitchRemError (N : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊, shortSwitchErrorSum N q

/-! ### 2. Structural Properties of `posSwitchOccs` -/

lemma posSwitchOccs_mem_allSwitchOccs {v : List ℕ} (hv : v ∈ posSwitchOccs) :
    v ∈ CaiChenCore.allSwitchOccs :=
  (List.mem_filter.mp hv).1

lemma posSwitchOccs_weightMilli_pos {v : List ℕ} (hv : v ∈ posSwitchOccs) :
    0 < CaiChenCore.weightMilli v :=
  of_decide_eq_true (List.mem_filter.mp hv).2

lemma posSwitchOccs_weightW_pos {v : List ℕ} (hv : v ∈ posSwitchOccs) :
    0 < CaiChenCore.weightW v := by
  have hpos := posSwitchOccs_weightMilli_pos hv
  unfold CaiChenCore.weightW
  have hR : (0 : ℝ) < (CaiChenCore.weightMilli v : ℝ) := by exact_mod_cast hpos
  positivity

private lemma weightMilli_only01_nonpos :
    ∀ c0 ∈ List.range 16, ∀ c1 ∈ List.range 16, 9 ≤ c0 + c1 → c0 + c1 ≤ 15 →
      ((if c0 > 0 then (726 : ℤ) else 1000) -
        (508 * (c0 : ℤ) + 709 * (c1 : ℤ)) +
        (290 * (Nat.choose c0 2 : ℤ) + 491 * ((c0 : ℤ) * (c1 : ℤ)) + 418 * (Nat.choose c1 2 : ℤ)) -
        (109 * (Nat.choose c0 3 : ℤ) + 312 * ((Nat.choose c0 2 : ℤ) * (c1 : ℤ)) +
         240 * ((c0 : ℤ) * (Nat.choose c1 2 : ℤ)) + 201 * (Nat.choose c1 3 : ℤ))) ≤ 0 := by
  decide

private lemma list_getLastD_ge_all {l : List ℕ} (hl : l ≠ []) (hpw : l.Pairwise (· ≤ ·)) :
    ∀ x ∈ l, x ≤ l.getLastD 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a tl ih =>
    cases tl with
    | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx; simp
    | cons b rest =>
      intro x hx
      have hpw_tl : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
      have ha_le : ∀ y ∈ b :: rest, a ≤ y := (List.pairwise_cons.mp hpw).1
      have hlast : (a :: b :: rest).getLastD 0 = (b :: rest).getLastD 0 := by
        simp [List.getLastD]
      rw [hlast]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact (ha_le b List.mem_cons_self).trans (ih (by simp) hpw_tl b List.mem_cons_self)
      · exact ih (by simp) hpw_tl x hmem

private lemma getLastD_eq_getLast_sw {α : Type*} :
    ∀ (l : List α) (hl : l ≠ []) (d : α), l.getLastD d = l.getLast hl
  | [], hl, _ => absurd rfl hl
  | [a], _, _ => rfl
  | a :: b :: tl, _, d => by
    simp [List.getLastD]

private lemma markWaysList_eval_sw (v ids : List ℕ) :
    CaiChenCore.markWaysList v ids =
      Nat.choose (v.count 0) (ids.count 0) * Nat.choose (v.count 1) (ids.count 1) *
      Nat.choose (v.count 2) (ids.count 2) * Nat.choose (v.count 3) (ids.count 3) *
      Nat.choose (v.count 4) (ids.count 4) * Nat.choose (v.count 5) (ids.count 5) *
      Nat.choose (v.count 6) (ids.count 6) * Nat.choose (v.count 7) (ids.count 7) *
      Nat.choose (v.count 8) (ids.count 8) := by
  simp [CaiChenCore.markWaysList, List.range_succ]

private lemma weightMilli_expand_sw (v : List ℕ) :
    let c := fun i => v.count i
    CaiChenCore.weightMilli v =
      (726 + if v.contains 0 then 0 else 274)
      - (508 * (c 0 : ℤ) + 709 * (c 1 : ℤ) + 597 * (c 2 : ℤ) + 526 * (c 3 : ℤ)
         + 474 * (c 4 : ℤ) + 403 * (c 5 : ℤ) + 291 * (c 6 : ℤ) + 218 * (c 7 : ℤ))
      + (290 * (Nat.choose (c 0) 2 : ℤ) + 491 * ((c 0 : ℤ) * (c 1 : ℤ))
         + 379 * ((c 0 : ℤ) * (c 2 : ℤ)) + 308 * ((c 0 : ℤ) * (c 3 : ℤ))
         + 256 * ((c 0 : ℤ) * (c 4 : ℤ)) + 185 * ((c 0 : ℤ) * (c 5 : ℤ))
         + 17 * ((c 0 : ℤ) * (c 6 : ℤ)) + 418 * (Nat.choose (c 1) 2 : ℤ)
         + 306 * ((c 1 : ℤ) * (c 2 : ℤ)) + 235 * ((c 1 : ℤ) * (c 3 : ℤ))
         + 183 * ((c 1 : ℤ) * (c 4 : ℤ)) + 86 * ((c 1 : ℤ) * (c 5 : ℤ))
         + 194 * (Nat.choose (c 2) 2 : ℤ) + 123 * ((c 2 : ℤ) * (c 3 : ℤ)))
      - (109 * (Nat.choose (c 0) 3 : ℤ) + 312 * ((Nat.choose (c 0) 2 : ℤ) * (c 1 : ℤ))
         + 210 * ((Nat.choose (c 0) 2 : ℤ) * (c 2 : ℤ))
         + 121 * ((Nat.choose (c 0) 2 : ℤ) * (c 3 : ℤ))
         + 38 * ((Nat.choose (c 0) 2 : ℤ) * (c 4 : ℤ))
         + 240 * ((c 0 : ℤ) * (Nat.choose (c 1) 2 : ℤ))
         + 143 * ((c 0 : ℤ) * (c 1 : ℤ) * (c 2 : ℤ))
         + 83 * ((c 0 : ℤ) * (c 1 : ℤ) * (c 3 : ℤ))
         + 49 * ((c 0 : ℤ) * (Nat.choose (c 2) 2 : ℤ))
         + 201 * (Nat.choose (c 1) 3 : ℤ)
         + 82 * ((Nat.choose (c 1) 2 : ℤ) * (c 2 : ℤ))) := by
  dsimp only
  simp only [CaiChenCore.weightMilli, CaiChenCore.weightTable, List.foldl_cons, List.foldl_nil,
    markWaysList_eval_sw]
  cases v.contains 0 <;> simp <;> ring

private lemma count_zero_add_one_eq_length {l : List ℕ} (hl : ∀ x ∈ l, x ≤ 1) :
    l.count 0 + l.count 1 = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : a ≤ 1 := hl a List.mem_cons_self
    have htl := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
    have hcases : a = 0 ∨ a = 1 := by omega
    rcases hcases with rfl | rfl <;> simp <;> omega

private lemma count_eq_zero_of_all_le_one {l : List ℕ} (hl : ∀ x ∈ l, x ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    l.count k = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  have := hl k hmem
  omega

lemma posSwitchOccs_props {v : List ℕ} (hv : v ∈ posSwitchOccs) :
    3 ≤ v.length ∧ v.length ≤ 15 ∧ (∀ i ∈ v, i < 9) ∧ v.Pairwise (· ≤ ·) ∧
    2 ≤ v.getLastD 0 ∧ 117 ≤ CaiChenCore.cutsNat.getD (v.getLastD 0) 1000 ∧
    126 ≤ (v.dropLast.map (fun i => CaiChenCore.cutsNat.getD i 1000)).sum := by
  have hall := (CaiChenCore.mem_allSwitchOccs_iff v).mp (posSwitchOccs_mem_allSwitchOccs hv)
  rcases hall with ⟨hlen3, hlen15, hlt9, hpw, _, hhi⟩
  have hne : v ≠ [] := by intro h; subst h; simp at hlen3
  have hlast_ge2 : 2 ≤ v.getLastD 0 := by
    by_contra hlt2
    have hle1 : v.getLastD 0 ≤ 1 := by omega
    have hall1 : ∀ x ∈ v, x ≤ 1 := fun x hx => (list_getLastD_ge_all hne hpw x hx).trans hle1
    have hsum_hi_le : (v.map (fun i => CaiChenCore.cutsNat.getD (i + 1) 1000)).sum ≤ 117 * v.length := by
      have hgen : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 1) →
          (l.map (fun i => CaiChenCore.cutsNat.getD (i + 1) 1000)).sum ≤ 117 * l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a tl ih =>
          intro h
          have ha : a ≤ 1 := h a List.mem_cons_self
          have hacut : CaiChenCore.cutsNat.getD (a + 1) 1000 ≤ 117 := by
            have : a = 0 ∨ a = 1 := by omega
            rcases this with rfl | rfl <;> decide
          have htl := ih fun x hx => h x (List.mem_cons_of_mem a hx)
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      exact hgen v hall1
    have hlen9 : 9 ≤ v.length := by omega
    have hcnt01 : v.count 0 + v.count 1 = v.length := count_zero_add_one_eq_length hall1
    have hc2 : v.count 2 = 0 := count_eq_zero_of_all_le_one hall1 (by omega)
    have hc3 : v.count 3 = 0 := count_eq_zero_of_all_le_one hall1 (by omega)
    have hc4 : v.count 4 = 0 := count_eq_zero_of_all_le_one hall1 (by omega)
    have hc5 : v.count 5 = 0 := count_eq_zero_of_all_le_one hall1 (by omega)
    have hc6 : v.count 6 = 0 := count_eq_zero_of_all_le_one hall1 (by omega)
    have hc7 : v.count 7 = 0 := count_eq_zero_of_all_le_one hall1 (by omega)
    have hcont : (726 : ℤ) + (if v.contains 0 then 0 else 274) = if v.count 0 > 0 then 726 else 1000 := by
      by_cases h0 : 0 ∈ v
      · have h1 : v.contains 0 = true := by simp [h0]
        have h2 : v.count 0 > 0 := List.count_pos_iff.mpr h0
        rw [h1]; simp [h2]
      · have h1 : v.contains 0 = false := by simp [h0]
        have h2 : ¬ v.count 0 > 0 := by rw [not_lt, Nat.le_zero, List.count_eq_zero]; exact h0
        rw [h1]; simp [h2]
    have hw_eq := weightMilli_expand_sw v
    dsimp only at hw_eq
    rw [hc2, hc3, hc4, hc5, hc6, hc7] at hw_eq
    have hw_le : CaiChenCore.weightMilli v ≤ 0 := by
      have hbd := weightMilli_only01_nonpos (v.count 0) (List.mem_range.mpr (by omega))
        (v.count 1) (List.mem_range.mpr (by omega)) (by omega) (by omega)
      simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, add_zero] at hw_eq
      linarith
    linarith [posSwitchOccs_weightMilli_pos hv]
  have hlast_mem : v.getLastD 0 ∈ v := by
    rw [getLastD_eq_getLast_sw v hne]
    exact List.getLast_mem hne
  have hlast_lt9 : v.getLastD 0 < 9 := hlt9 _ hlast_mem
  have hlast_cut : 117 ≤ CaiChenCore.cutsNat.getD (v.getLastD 0) 1000 := by
    have h := hlast_lt9
    interval_cases (v.getLastD 0) <;> first | omega | decide
  have hdrop_len : 2 ≤ v.dropLast.length := by
    rw [List.length_dropLast]; omega
  have hdrop_sum : 126 ≤ (v.dropLast.map (fun i => CaiChenCore.cutsNat.getD i 1000)).sum := by
    have hge63 : ∀ l : List ℕ, 63 * l.length ≤ (l.map (fun i => CaiChenCore.cutsNat.getD i 1000)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        have ha63 : 63 ≤ CaiChenCore.cutsNat.getD a 1000 := by
          match a with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
          | a + 10 => simp [CaiChenCore.cutsNat, List.getD]
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    have := hge63 v.dropLast
    omega
  exact ⟨hlen3, hlen15, hlt9, hpw, hlast_ge2, hlast_cut, hdrop_sum⟩

lemma posSwitchOccs_last_cut_bounds {v : List ℕ} (hv : v ∈ posSwitchOccs) :
    v.getLastD 0 < 9 ∧
    (117 : ℝ) / 1000 ≤ CaiChenCore.cutR (v.getLastD 0) ∧
    CaiChenCore.cutR (v.getLastD 0) < CaiChenCore.cutR (v.getLastD 0 + 1) ∧
    CaiChenCore.cutR (v.getLastD 0 + 1) ≤ 1 := by
  have hp := posSwitchOccs_props hv
  have hne : v ≠ [] := by intro h; subst h; simp at hp
  have hlast_lt9 : v.getLastD 0 < 9 :=
    hp.2.2.1 _ (by rw [getLastD_eq_getLast_sw v hne]; exact List.getLast_mem hne)
  refine ⟨hlast_lt9, ?_, CaiChenCore.cutR_lt_succ hlast_lt9, CaiChenCore.cutR_le_one _⟩
  unfold CaiChenCore.cutR CaiChenCore.cutRat
  have hR : (117 : ℝ) ≤ (CaiChenCore.cutsNat.getD (v.getLastD 0) 1000 : ℝ) := by exact_mod_cast hp.2.2.2.2.2.1
  push_cast
  linarith

lemma posSwitchOccs_pLo_pHi_bounds {N : ℕ} {v : List ℕ} (hN : 1 ≤ N) (hv : v ∈ posSwitchOccs) :
    (N : ℝ) ^ ((117 : ℝ) / 1000) ≤ pLoR N v ∧ pLoR N v ≤ pHiR N v ∧ pHiR N v ≤ (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcut := posSwitchOccs_last_cut_bounds hv
  unfold pLoR pHiR
  refine ⟨Real.rpow_le_rpow_of_exponent_le hN1 hcut.2.1,
    Real.rpow_le_rpow_of_exponent_le hN1 hcut.2.2.1.le, ?_⟩
  calc (N : ℝ) ^ CaiChenCore.cutR (v.getLastD 0 + 1)
      ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hcut.2.2.2
    _ = (N : ℝ) := Real.rpow_one _

/-! ### 3. Nonnegativity Lemmas -/

lemma rectWeight_nonneg {I J : Finset ℕ} {b : ℕ → ℝ} (hb : ∀ u ∈ I, 0 ≤ b u) (m : ℕ) :
    0 ≤ rectWeight I J b m := by
  unfold rectWeight
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun u hu => ?_
  split_ifs
  · exact hb u hu
  · exact le_rfl

lemma shortSwitchWeight_nonneg (N : ℕ) (v : List ℕ) (m : ℕ) :
    0 ≤ shortSwitchWeight N v m := by
  unfold shortSwitchWeight
  refine div_nonneg (Finset.sum_nonneg fun _ _ => rectWeight_nonneg (fun _ _ => by positivity) m) ?_
  have := CaiChenCore.occFact_pos v
  positivity

lemma totalShortSwitchWeight_nonneg (N : ℕ) (m : ℕ) :
    0 ≤ totalShortSwitchWeight N m := by
  unfold totalShortSwitchWeight
  refine List.sum_nonneg fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
  exact mul_nonneg (posSwitchOccs_weightW_pos hv).le (shortSwitchWeight_nonneg N v m)

lemma shortSwitchError_nonneg (N : ℕ) (v : List ℕ) (q : ℕ) :
    0 ≤ shortSwitchError N v q := by
  unfold shortSwitchError
  refine div_nonneg (Finset.sum_nonneg fun _ _ => rectAPError_nonneg _ _ _ _) ?_
  have := CaiChenCore.occFact_pos v
  positivity

lemma shortSwitchErrorSum_nonneg (N : ℕ) (q : ℕ) :
    0 ≤ shortSwitchErrorSum N q := by
  unfold shortSwitchErrorSum
  refine List.sum_nonneg fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
  exact mul_nonneg (posSwitchOccs_weightW_pos hv).le (shortSwitchError_nonneg N v q)

lemma shortSwitchRemError_nonneg (N : ℕ) : 0 ≤ shortSwitchRemError N :=
  Finset.sum_nonneg fun _ _ => shortSwitchErrorSum_nonneg N _

/-! ### 4. Bin Prime Tuple Counting and Factorial Upper Bound -/

lemma card_binPrimeTupleSet (N : ℕ) (ids : List ℕ) (u : ℕ) :
    (binPrimeTupleSet N ids u).card = countBinPrimes N ids u := by
  induction ids generalizing u with
  | nil =>
    simp only [binPrimeTupleSet, countBinPrimes]
    split_ifs <;> simp
  | cons i rest ih =>
    simp only [binPrimeTupleSet, countBinPrimes]
    rw [Finset.card_biUnion]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      rcases Finset.mem_image.mp hl₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

lemma mem_binPrimeTupleSet_of_forall₂ {N : ℕ} {ids ps : List ℕ}
    (h : List.Forall₂ (fun p i => p ∈ CaiChenMertens.primeBin N (CaiChenCore.cutR i) (CaiChenCore.cutR (i + 1))) ps ids) :
    ps ∈ binPrimeTupleSet N ids ps.prod := by
  induction h with
  | nil => simp [binPrimeTupleSet]
  | @cons p i tl rest hpi hrest ih =>
    have hpP : p.Prime := (CaiChenMertens.mem_primeBin_iff.mp hpi).1
    simp only [binPrimeTupleSet, List.prod_cons, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨p, Finset.mem_filter.mpr ⟨hpi, dvd_mul_right p tl.prod⟩, tl, ?_, rfl⟩
    simpa [Nat.mul_div_cancel_left tl.prod hpP.pos] using ih

lemma countBinPrimes_support_props {N : ℕ} (hN : 2 ≤ N) :
    ∀ (ids : List ℕ) (u : ℕ), countBinPrimes N ids u ≠ 0 →
      u ≠ 0 ∧ u.primeFactorsList.length = ids.length ∧
      ∀ q ∈ u.primeFactors, (N : ℝ) ^ CaiChenCore.t0 ≤ (q : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  intro ids
  induction ids with
  | nil =>
    intro u hu
    simp only [countBinPrimes] at hu
    have hu1 : u = 1 := by by_contra hne; simp [hne] at hu
    subst hu1
    simp
  | cons i rest ih =>
    intro u hu
    simp only [countBinPrimes] at hu
    have hex : ∃ p ∈ CaiChenMertens.primeBin N (CaiChenCore.cutR i) (CaiChenCore.cutR (i + 1)),
        p ∣ u ∧ countBinPrimes N rest (u / p) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hu
      refine Finset.sum_eq_zero fun p hp => ?_
      split_ifs with hd
      · exact hnone p hp hd
      · rfl
    rcases hex with ⟨p, hpb, hpdu, hrest_ne⟩
    obtain ⟨hpP, hplo, _⟩ := CaiChenMertens.mem_primeBin_iff.mp hpb
    obtain ⟨hdiv_ne, hdiv_len, hdiv_rough⟩ := ih (u / p) hrest_ne
    have hu_ne : u ≠ 0 := by intro h0; subst h0; simp at hdiv_ne
    have hmul : p * (u / p) = u := Nat.mul_div_cancel' hpdu
    have hp_t0 : (N : ℝ) ^ CaiChenCore.t0 ≤ (p : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN1 (CaiChenCore.cutR_ge_t0 i)).trans hplo
    have hlen : u.primeFactorsList.length = (i :: rest).length := by
      rw [← hmul]
      have hperm := Nat.perm_primeFactorsList_mul hpP.ne_zero hdiv_ne
      rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hpP,
        List.length_singleton, hdiv_len, List.length_cons]
      omega
    refine ⟨hu_ne, hlen, fun q hq => ?_⟩
    rw [← hmul, Nat.primeFactors_mul hpP.ne_zero hdiv_ne, Finset.mem_union] at hq
    rcases hq with hqp | hqdiv
    · rw [hpP.primeFactors, Finset.mem_singleton] at hqp
      subst hqp; exact hp_t0
    · exact hdiv_rough q hqdiv

lemma countBinPrimes_le_factorial {N : ℕ} (hN : 2 ≤ N) :
    ∀ (ids : List ℕ) (u : ℕ), countBinPrimes N ids u ≤ ids.length.factorial := by
  intro ids
  induction ids with
  | nil =>
    intro u
    simp only [countBinPrimes, List.length_nil, Nat.factorial_zero]
    split_ifs <;> omega
  | cons i rest ih =>
    intro u
    by_cases h0 : countBinPrimes N (i :: rest) u = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨hu_ne, hlen, _⟩ := countBinPrimes_support_props hN (i :: rest) u h0
      simp only [countBinPrimes]
      rw [← Finset.sum_filter]
      set S := (CaiChenMertens.primeBin N (CaiChenCore.cutR i) (CaiChenCore.cutR (i + 1))).filter (fun p => p ∣ u)
      have hsub : S ⊆ u.primeFactors := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpb, hdvd⟩
        exact Nat.mem_primeFactors.mpr ⟨(CaiChenMertens.mem_primeBin_iff.mp hpb).1, hdvd, hu_ne⟩
      have hcard : S.card ≤ rest.length + 1 := by
        calc S.card ≤ u.primeFactors.card := Finset.card_le_card hsub
          _ = u.primeFactorsList.toFinset.card := by rw [Nat.toFinset_factors]
          _ ≤ u.primeFactorsList.length := List.toFinset_card_le _
          _ = rest.length + 1 := by rw [hlen, List.length_cons]
      calc ∑ p ∈ S, countBinPrimes N rest (u / p)
          ≤ ∑ _p ∈ S, rest.length.factorial := Finset.sum_le_sum fun p _ => ih (u / p)
        _ = S.card * rest.length.factorial := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (rest.length + 1) * rest.length.factorial := Nat.mul_le_mul_right _ hcard
        _ = (i :: rest).length.factorial := by rw [List.length_cons, Nat.factorial_succ]

lemma countBinPrimes_le_const {N : ℕ} (hN : 2 ≤ N) {v : List ℕ} (hv : v ∈ posSwitchOccs) (u : ℕ) :
    |(countBinPrimes N v.dropLast u : ℝ)| ≤ (Nat.factorial 14 : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hlen : v.dropLast.length ≤ 14 := by
    have := (posSwitchOccs_props hv).2.1
    rw [List.length_dropLast]; omega
  exact_mod_cast (countBinPrimes_le_factorial hN v.dropLast u).trans (Nat.factorial_le hlen)

/-! ### 5. Geometric Interval Partition, Support Bounds, and AP Sums -/

lemma uInterval_disjoint {N : ℕ} {U_lo : ℝ} (hN : 2 ≤ N) (hU : 0 < U_lo) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (uInterval N U_lo j₁) (uInterval N U_lo j₂) := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this hne.symm (by omega)).symm
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  have h1 : u ≤ uHiNat N U_lo j₁ := (Finset.mem_Ioc.mp hu₁).2
  have h2 : uLoNat N U_lo j₂ < u := (Finset.mem_Ioc.mp hu₂).1
  have hmono : uHiNat N U_lo j₁ ≤ uLoNat N U_lo j₂ := by
    unfold uHiNat uLoNat
    exact Nat.sub_le_sub_right (Nat.ceil_mono (geomPt_mono hN hU hlt)) 1
  omega

lemma uInterval_mem_bounds {N : ℕ} {U_lo : ℝ} (hN : 2 ≤ N) (hU : 0 < U_lo) {j u : ℕ}
    (hu : u ∈ uInterval N U_lo j) :
    geomPt N U_lo j ≤ (u : ℝ) ∧ (u : ℝ) < geomPt N U_lo (j + 1) := by
  rcases Finset.mem_Ioc.mp hu with ⟨hlo, hhi⟩
  have hc1 : 1 ≤ Nat.ceil (geomPt N U_lo j) := Nat.ceil_pos.mpr (geomPt_pos hN hU j)
  have hc2 : 1 ≤ Nat.ceil (geomPt N U_lo (j + 1)) := Nat.ceil_pos.mpr (geomPt_pos hN hU (j + 1))
  unfold uLoNat at hlo
  unfold uHiNat at hhi
  constructor
  · exact Nat.ceil_le.mp (by omega)
  · exact Nat.lt_ceil.mp (by omega)

lemma exists_uInterval_mem {N : ℕ} {U_lo U_hi : ℝ} (hN : 1048576 ≤ N)
    (hU_pos : 0 < U_lo) (hUle : U_lo ≤ U_hi)
    (hηU : 1 ≤ ηBox N * U_hi) {u : ℕ} (hlo : U_lo ≤ (u : ℝ)) (hhi : (u : ℝ) ≤ U_hi) :
    ∃ j < geomCount N U_lo U_hi, u ∈ uInterval N U_lo j := by
  set J := geomCount N U_lo U_hi
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hlog_pos : 0 < Real.log (1 + ηBox N) := Real.log_pos (by linarith)
  have hpt_top : U_hi * (1 + ηBox N) ≤ geomPt N U_lo J := by
    unfold geomPt J geomCount
    set k : ℕ := Nat.ceil (Real.log (U_hi / U_lo) / Real.log (1 + ηBox N))
    have hk : Real.log (U_hi / U_lo) ≤ (k : ℝ) * Real.log (1 + ηBox N) :=
      (div_le_iff₀ hlog_pos).mp (Nat.le_ceil _)
    have hpow : U_hi / U_lo ≤ (1 + ηBox N) ^ k := by
      have hexp := Real.exp_le_exp.mpr hk
      rw [Real.exp_log (div_pos (lt_of_lt_of_le hU_pos hUle) hU_pos),
        Real.exp_nat_mul, Real.exp_log (by linarith)] at hexp
      exact hexp
    have hmul : U_hi ≤ U_lo * (1 + ηBox N) ^ k := by
      have h1 := (div_le_iff₀ hU_pos).mp hpow
      linarith
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmul (by linarith)
  have hu_lt_top : (u : ℝ) < geomPt N U_lo J := by
    have : U_hi + 1 ≤ U_hi * (1 + ηBox N) := by linarith
    linarith
  have hex : ∃ j : ℕ, (u : ℝ) < geomPt N U_lo (j + 1) := ⟨J - 1, by
    have hJ1 : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le _)
    rwa [Nat.sub_add_cancel hJ1]⟩
  let j := Nat.find hex
  have hj_spec : (u : ℝ) < geomPt N U_lo (j + 1) := Nat.find_spec hex
  have hj_lt : j < J := by
    have hle : j ≤ J - 1 := Nat.find_min' hex (by
      have hJ1 : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le _)
      rwa [Nat.sub_add_cancel hJ1])
    have hJ1 : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le _)
    omega
  have hj_lo : geomPt N U_lo j ≤ (u : ℝ) := by
    cases hj : j with
    | zero => simpa [geomPt] using hlo
    | succ k =>
      have hnot := Nat.find_min hex (show k < Nat.find hex by change k < j; omega)
      exact not_lt.mp hnot
  refine ⟨j, hj_lt, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
  · unfold uLoNat
    have hc1 : 1 ≤ Nat.ceil (geomPt N U_lo j) := Nat.ceil_pos.mpr (geomPt_pos (by omega) hU_pos j)
    have hge : Nat.ceil (geomPt N U_lo j) ≤ u := Nat.ceil_le.mpr hj_lo
    omega
  · unfold uHiNat
    have hlt : u < Nat.ceil (geomPt N U_lo (j + 1)) := Nat.lt_ceil.mpr hj_spec
    omega

lemma rect_prod_bounds {N : ℕ} (hN : 1048576 ≤ N) {v : List ℕ} (_hv : v ∈ posSwitchOccs)
    {j u p : ℕ} (hu : u ∈ uInterval N (uLoR N) j)
    (hp : p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime) :
    1 ≤ p * u ∧ p * u ≤ 2 * N ∧
    N - 2 * XNat N - 4 ≤ p * u ∧ p * u ≤ N + XNat N + 2 ∧
    (N : ℝ) ^ CaiChenCore.t0 ≤ (p : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hUpos : 0 < uLoR N := by unfold uLoR; positivity
  have hub := uInterval_mem_bounds (by omega) hUpos hu
  have hpI := (Finset.mem_filter.mp hp).1
  have hpP := (Finset.mem_filter.mp hp).2
  rcases Finset.mem_Ioc.mp hpI with ⟨hplo, hphi⟩
  have hpt_pos := geomPt_pos (N := N) (by omega) hUpos j
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hη_le1 := ηBox_le_one hN
  have hX_pos := XReal_pos (N := N) (by omega)
  have hpt1_eq : geomPt N (uLoR N) (j + 1) = geomPt N (uLoR N) j * (1 + ηBox N) := by
    unfold geomPt; rw [pow_succ]; ring
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans (by exact_mod_cast (by omega : 4 ≤ N))))
  have hηN_le_X : ηBox N * (N : ℝ) ≤ XReal N := by
    unfold ηBox XReal
    have hmul : (N : ℝ) ^ ((19 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hlog4 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := one_le_pow₀ hlogN1
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    calc (N : ℝ) = (N : ℝ) ^ ((19 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) := hmul.symm
      _ ≤ (N : ℝ) ^ ((19 : ℝ) / 20) * ((Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 20)]) (by positivity)
  have hp_upper : (p : ℝ) ≤ (N : ℝ) / geomPt N (uLoR N) j :=
    (by exact_mod_cast (hphi.trans (min_le_right _ _)) : (p : ℝ) ≤
      (Nat.floor ((N : ℝ) / geomPt N (uLoR N) j) : ℝ)).trans (Nat.floor_le (by positivity))
  have hpu_upperR : ((p * u : ℕ) : ℝ) ≤ (N : ℝ) + XReal N := by
    push_cast
    calc (p : ℝ) * (u : ℝ)
        ≤ ((N : ℝ) / geomPt N (uLoR N) j) * geomPt N (uLoR N) (j + 1) :=
          mul_le_mul hp_upper hub.2.le (by positivity) (by positivity)
      _ = (N : ℝ) * (1 + ηBox N) := by rw [hpt1_eq]; field_simp [hpt_pos.ne']
      _ = (N : ℝ) + ηBox N * (N : ℝ) := by ring
      _ ≤ (N : ℝ) + XReal N := by linarith
  have hpu_upper : p * u ≤ N + XNat N + 2 := by
    have hXlt : XReal N < (XNat N : ℝ) + 1 := Nat.lt_floor_add_one (XReal N)
    have hR : ((p * u : ℕ) : ℝ) < ((N + XNat N + 2 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]; linarith
    exact le_of_lt (by exact_mod_cast hR)
  have hpu_2N : p * u ≤ 2 * N := by
    have := XNat_le_half hN
    omega
  have hp_lower : ((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1) < (p : ℝ) := by
    have h1 : Nat.floor (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1)) < p :=
      lt_of_le_of_lt (le_max_right _ _) hplo
    have h2 : (Nat.floor (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1)) : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast h1
    linarith [Nat.lt_floor_add_one (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1))]
  have hpu_lowerR : ((N - XNat N : ℕ) : ℝ) - XReal N ≤ ((p * u : ℕ) : ℝ) := by
    have hmul : ((N - XNat N : ℕ) : ℝ) / (1 + ηBox N) ≤ (p : ℝ) * (u : ℝ) := by
      calc ((N - XNat N : ℕ) : ℝ) / (1 + ηBox N)
          = (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1)) * geomPt N (uLoR N) j := by
            rw [hpt1_eq]; field_simp [hpt_pos.ne', show 1 + ηBox N ≠ 0 by linarith]
        _ ≤ (p : ℝ) * (u : ℝ) := mul_le_mul hp_lower.le hub.1 hpt_pos.le (by positivity)
    have hdiff : ((N - XNat N : ℕ) : ℝ) - ((N - XNat N : ℕ) : ℝ) / (1 + ηBox N) ≤ XReal N := by
      have hNX_le : ((N - XNat N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N (XNat N)
      have heq : ((N - XNat N : ℕ) : ℝ) - ((N - XNat N : ℕ) : ℝ) / (1 + ηBox N) =
          ηBox N * ((N - XNat N : ℕ) : ℝ) / (1 + ηBox N) := by
        field_simp [show 1 + ηBox N ≠ 0 by linarith]; ring
      rw [heq]
      calc ηBox N * ((N - XNat N : ℕ) : ℝ) / (1 + ηBox N)
          ≤ ηBox N * (N : ℝ) / 1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNX_le hη_pos.le) zero_lt_one (by linarith)
        _ ≤ XReal N := by linarith
    push_cast; linarith
  have hpu_lower : N - 2 * XNat N - 4 ≤ p * u := by
    have hXlt : XReal N < (XNat N : ℝ) + 1 := Nat.lt_floor_add_one (XReal N)
    have hXhalf := XNat_le_half hN
    by_cases hsub : 2 * XNat N + 4 ≤ N
    · have hR : ((N - 2 * XNat N - 4 : ℕ) : ℝ) < ((p * u : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
        rw [Nat.cast_sub (by omega)] at hpu_lowerR
        linarith
      exact le_of_lt (by exact_mod_cast hR)
    · omega
  have hu_pos : 0 < u := by
    have : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le hpt_pos hub.1
    exact_mod_cast this
  have hp_t0 : (N : ℝ) ^ CaiChenCore.t0 ≤ (p : ℝ) := by
    have hp_ge_plo : pLoR N v ≤ (p : ℝ) := by
      have h1 : Nat.ceil (pLoR N v) - 1 < p := lt_of_le_of_lt (le_max_left _ _) hplo
      have hc : 1 ≤ Nat.ceil (pLoR N v) := Nat.ceil_pos.mpr (by unfold pLoR; positivity)
      exact Nat.ceil_le.mp (by omega)
    have ht0_le : CaiChenCore.t0 ≤ CaiChenCore.cutR (v.getLastD 0) :=
      CaiChenCore.cutR_ge_t0 _
    exact (Real.rpow_le_rpow_of_exponent_le hN1.le ht0_le).trans hp_ge_plo
  exact ⟨Nat.mul_pos hpP.pos hu_pos, hpu_2N, hpu_lower, hpu_upper, hp_t0⟩

lemma sum_Icc_rectWeight_eq {I J : Finset ℕ} {b : ℕ → ℝ} {M : ℕ}
    (hbd : ∀ u ∈ I, ∀ p ∈ J.filter Nat.Prime, 1 ≤ p * u ∧ p * u ≤ M) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 M, f m * rectWeight I J b m =
      ∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I, f (p * u) * b u := by
  unfold rectWeight
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hmem : p * u ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr (hbd u hu p hp)
  have heq : ∑ m ∈ Finset.Icc 1 M, f m * (if p * u = m then b u else 0) =
      ∑ m ∈ Finset.Icc 1 M, if m = p * u then f (p * u) * b u else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : p * u = m
    · subst h; simp
    · have h' : m ≠ p * u := Ne.symm h
      simp [h, h']
  rw [heq, Finset.sum_ite_eq' _ _ (fun _ => f (p * u) * b u), ite_eq_left hmem]

lemma totalShortSwitchMass_eq_sum (N : ℕ) :
    totalShortSwitchMass N = ∑ m ∈ Finset.Icc 1 (2 * N), totalShortSwitchWeight N m := by
  unfold totalShortSwitchMass totalShortSwitchWeight shortSwitchMass
  have haux : ∀ l : List (List ℕ),
      (l.map (fun v => CaiChenCore.weightW v * ∑ m ∈ Finset.Icc 1 (2 * N), shortSwitchWeight N v m)).sum =
      ∑ m ∈ Finset.Icc 1 (2 * N), (l.map (fun v => CaiChenCore.weightW v * shortSwitchWeight N v m)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [Finset.mul_sum, ih]
  exact haux posSwitchOccs

lemma abs_totalShortSwitch_ap_sub_le {N q c : ℕ} (hN : 1048576 ≤ N)
    (hq : 1 ≤ q) (hc : c < q) (hcop : Nat.Coprime c q) :
    |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalShortSwitchWeight N m else 0) -
        totalShortSwitchMass N / (q.totient : ℝ)| ≤
      shortSwitchErrorSum N q +
        |totalShortSwitchMass N - totalShortSwitchCoprimeMass N q| / (q.totient : ℝ) := by
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htri :
      |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalShortSwitchWeight N m else 0) -
          totalShortSwitchMass N / (q.totient : ℝ)| ≤
      |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalShortSwitchWeight N m else 0) -
          totalShortSwitchCoprimeMass N q / (q.totient : ℝ)| +
      |(totalShortSwitchMass N - totalShortSwitchCoprimeMass N q) / (q.totient : ℝ)| := by
    have heq :
        (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalShortSwitchWeight N m else 0) -
          totalShortSwitchMass N / (q.totient : ℝ) =
        ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalShortSwitchWeight N m else 0) -
          totalShortSwitchCoprimeMass N q / (q.totient : ℝ)) +
        -((totalShortSwitchMass N - totalShortSwitchCoprimeMass N q) / (q.totient : ℝ)) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  rw [abs_div, abs_of_pos hphi_pos] at htri
  suffices hmain :
      |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalShortSwitchWeight N m else 0) -
          totalShortSwitchCoprimeMass N q / (q.totient : ℝ)| ≤ shortSwitchErrorSum N q by
    linarith
  have hper_v : ∀ v ∈ posSwitchOccs,
      |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then shortSwitchWeight N v m else 0) -
          shortSwitchCoprimeMass N v q / (q.totient : ℝ)| ≤ shortSwitchError N v q := by
    intro v hv
    unfold shortSwitchCoprimeMass shortSwitchWeight shortSwitchError
    set J := geomCount N (uLoR N) (uHiR N)
    set b : ℕ → ℝ := fun u => (countBinPrimes N v.dropLast u : ℝ)
    have hfac_pos : (0 : ℝ) < (CaiChenCore.occFact v : ℝ) := by exact_mod_cast CaiChenCore.occFact_pos v
    have hLHS :
        (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then
            (∑ j ∈ Finset.range J, rectWeight (uInterval N (uLoR N) j) (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j) b m) /
              (CaiChenCore.occFact v : ℝ) else 0) -
        (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
            (∑ j ∈ Finset.range J, rectWeight (uInterval N (uLoR N) j) (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j) b m) /
              (CaiChenCore.occFact v : ℝ) else 0) / (q.totient : ℝ) =
        (∑ j ∈ Finset.range J,
          ((∑ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
              ∑ u ∈ uInterval N (uLoR N) j, if Nat.mod (p * u) q = c then b u else 0) -
           (1 / (q.totient : ℝ)) *
            (∑ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
              ∑ u ∈ uInterval N (uLoR N) j, if Nat.Coprime (p * u) q then b u else 0))) /
          (CaiChenCore.occFact v : ℝ) := by
      have h1 : ∀ f : ℕ → ℝ,
          ∑ m ∈ Finset.Icc 1 (2 * N),
            f m * ((∑ j ∈ Finset.range J, rectWeight (uInterval N (uLoR N) j) (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j) b m) /
              (CaiChenCore.occFact v : ℝ)) =
          (∑ j ∈ Finset.range J, ∑ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
            ∑ u ∈ uInterval N (uLoR N) j, f (p * u) * b u) / (CaiChenCore.occFact v : ℝ) := by
        intro f
        have hrew : ∀ m, f m * ((∑ j ∈ Finset.range J, rectWeight (uInterval N (uLoR N) j)
              (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j) b m) / (CaiChenCore.occFact v : ℝ)) =
            (∑ j ∈ Finset.range J, f m * rectWeight (uInterval N (uLoR N) j)
              (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j) b m) / (CaiChenCore.occFact v : ℝ) := by
          intro m; rw [← mul_div_assoc, Finset.mul_sum]
        simp_rw [hrew, ← Finset.sum_div]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact sum_Icc_rectWeight_eq (fun u hu p hp =>
          let hr := rect_prod_bounds hN hv hu hp; ⟨hr.1, hr.2.1⟩) f
      have hmod_eq :
          (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then
              (∑ j ∈ Finset.range J, rectWeight (uInterval N (uLoR N) j) (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j) b m) /
                (CaiChenCore.occFact v : ℝ) else 0) =
          (∑ j ∈ Finset.range J, ∑ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
            ∑ u ∈ uInterval N (uLoR N) j, if Nat.mod (p * u) q = c then b u else 0) / (CaiChenCore.occFact v : ℝ) := by
        have h := h1 (fun m => if Nat.mod m q = c then (1 : ℝ) else 0)
        simpa only [ite_mul, one_mul, zero_mul] using h
      have hcop_eq :
          (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
              (∑ j ∈ Finset.range J, rectWeight (uInterval N (uLoR N) j) (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j) b m) /
                (CaiChenCore.occFact v : ℝ) else 0) =
          (∑ j ∈ Finset.range J, ∑ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
            ∑ u ∈ uInterval N (uLoR N) j, if Nat.Coprime (p * u) q then b u else 0) / (CaiChenCore.occFact v : ℝ) := by
        have h := h1 (fun m => if Nat.Coprime m q then (1 : ℝ) else 0)
        simpa only [ite_mul, one_mul, zero_mul] using h
      rw [hmod_eq, hcop_eq, div_right_comm, ← sub_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; ring
    rw [hLHS, abs_div, abs_of_pos hfac_pos]
    refine div_le_div_of_nonneg_right ?_ hfac_pos.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hq0 : q ≠ 0 := by omega
    unfold rectAPError
    rw [dite_eq_right hq0]
    exact Finset.le_sup' (f := fun r =>
      |(∑ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
          ∑ u ∈ uInterval N (uLoR N) j, if Nat.mod (p * u) q = r then b u else 0) -
       1 / (q.totient : ℝ) *
        (∑ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
          ∑ u ∈ uInterval N (uLoR N) j, if Nat.Coprime (p * u) q then b u else 0)|)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcop⟩)
  -- Sum the triangle inequality across `posSwitchOccs`
  have hlist : ∀ l : List (List ℕ), (∀ v ∈ l, v ∈ posSwitchOccs) →
      |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then
          (l.map (fun v => CaiChenCore.weightW v * shortSwitchWeight N v m)).sum else 0) -
       (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
          (l.map (fun v => CaiChenCore.weightW v * shortSwitchWeight N v m)).sum else 0) / (q.totient : ℝ)| ≤
      (l.map (fun v => CaiChenCore.weightW v * shortSwitchError N v q)).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons v vs ih =>
      intro hl
      have hv : v ∈ posSwitchOccs := hl v List.mem_cons_self
      have hvs : ∀ w ∈ vs, w ∈ posSwitchOccs := fun w hw => hl w (List.mem_cons_of_mem v hw)
      have hw_nn : 0 ≤ CaiChenCore.weightW v := (posSwitchOccs_weightW_pos hv).le
      simp only [List.map_cons, List.sum_cons]
      have hsplit_mod :
          (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then
              CaiChenCore.weightW v * shortSwitchWeight N v m +
                (vs.map (fun w => CaiChenCore.weightW w * shortSwitchWeight N w m)).sum else 0) =
          CaiChenCore.weightW v * (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then shortSwitchWeight N v m else 0) +
          (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then
              (vs.map (fun w => CaiChenCore.weightW w * shortSwitchWeight N w m)).sum else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      have hsplit_cop :
          (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
              CaiChenCore.weightW v * shortSwitchWeight N v m +
                (vs.map (fun w => CaiChenCore.weightW w * shortSwitchWeight N w m)).sum else 0) =
          CaiChenCore.weightW v * shortSwitchCoprimeMass N v q +
          (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
              (vs.map (fun w => CaiChenCore.weightW w * shortSwitchWeight N w m)).sum else 0) := by
        unfold shortSwitchCoprimeMass
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      rw [hsplit_mod, hsplit_cop]
      have heq :
          (CaiChenCore.weightW v * (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then shortSwitchWeight N v m else 0) +
            (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then
              (vs.map (fun w => CaiChenCore.weightW w * shortSwitchWeight N w m)).sum else 0)) -
          (CaiChenCore.weightW v * shortSwitchCoprimeMass N v q +
            (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
              (vs.map (fun w => CaiChenCore.weightW w * shortSwitchWeight N w m)).sum else 0)) / (q.totient : ℝ) =
          CaiChenCore.weightW v *
            ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then shortSwitchWeight N v m else 0) -
              shortSwitchCoprimeMass N v q / (q.totient : ℝ)) +
          ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then
              (vs.map (fun w => CaiChenCore.weightW w * shortSwitchWeight N w m)).sum else 0) -
            (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
              (vs.map (fun w => CaiChenCore.weightW w * shortSwitchWeight N w m)).sum else 0) / (q.totient : ℝ)) := by
        ring
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih hvs))
      rw [abs_mul, abs_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_left (hper_v v hv) hw_nn
  exact hlist posSwitchOccs (fun _ hv => hv)

/-! ### 6. Pointwise Covering Inequality (`max (weightW (occVec N m)) 0 ≤ totalShortSwitchWeight N m`) -/

private noncomputable def validOrderings (N : ℕ) : List ℕ → Finset ℕ → Finset (List ℕ)
  | [], S => if S = ∅ then {[]} else ∅
  | i :: rest, S =>
      (S.filter (fun p => CaiChenCore.binOf N p = i)).biUnion fun p =>
        (validOrderings N rest (S.erase p)).image (fun tl => p :: tl)

private lemma foldl_mul_range_sw (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc j => acc * f j) 1 = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.prod_range_succ, ih]

private lemma occFact_eq_finset_prod_sw (v : List ℕ) :
    CaiChenCore.occFact v = ∏ j ∈ Finset.range 9, Nat.factorial (v.count j) :=
  foldl_mul_range_sw (fun j => Nat.factorial (v.count j)) 9

private lemma occFact_cons_sw {i : ℕ} (hi : i < 9) (rest : List ℕ) :
    CaiChenCore.occFact (i :: rest) = (rest.count i + 1) * CaiChenCore.occFact rest := by
  rw [occFact_eq_finset_prod_sw, occFact_eq_finset_prod_sw]
  have hmem : i ∈ Finset.range 9 := Finset.mem_range.mpr hi
  rw [← Finset.mul_prod_erase (Finset.range 9) (fun j => Nat.factorial ((i :: rest).count j)) hmem,
      ← Finset.mul_prod_erase (Finset.range 9) (fun j => Nat.factorial (rest.count j)) hmem]
  have heq_other :
      ∏ j ∈ (Finset.range 9).erase i, Nat.factorial ((i :: rest).count j) =
      ∏ j ∈ (Finset.range 9).erase i, Nat.factorial (rest.count j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Ne.symm hne]
  rw [heq_other, List.count_cons_self, Nat.factorial_succ, mul_assoc]

private lemma card_validOrderings (N : ℕ) :
    ∀ (v : List ℕ) (S : Finset ℕ),
      (∀ x ∈ v, x < 9) → S.card = v.length →
      (∀ j, (S.filter (fun p => CaiChenCore.binOf N p = j)).card = v.count j) →
      (validOrderings N v S).card = CaiChenCore.occFact v := by
  intro v
  induction v with
  | nil =>
    intro S _ hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    subst hS
    simp [validOrderings, CaiChenCore.occFact]
  | cons i rest ih =>
    intro S hv hcard hcnt
    have hi : i < 9 := hv i List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 9 := fun x hx => hv x (List.mem_cons_of_mem i hx)
    simp only [validOrderings]
    rw [Finset.card_biUnion]
    · have hinner : ∀ p ∈ S.filter (fun p => CaiChenCore.binOf N p = i),
          ((validOrderings N rest (S.erase p)).image (fun tl => p :: tl)).card =
            CaiChenCore.occFact rest := by
        intro p hp
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hpbin : CaiChenCore.binOf N p = i := (Finset.mem_filter.mp hp).2
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        refine ih (S.erase p) hrest ?_ ?_
        · rw [Finset.card_erase_of_mem hpS, hcard]; simp
        · intro j
          by_cases hji : j = i
          · subst hji
            have hf : (S.erase p).filter (fun q => CaiChenCore.binOf N q = j) =
                (S.filter (fun q => CaiChenCore.binOf N q = j)).erase p := by
              ext q; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [hf, Finset.card_erase_of_mem hp, hcnt j, List.count_cons_self]; omega
          · have hf : (S.erase p).filter (fun q => CaiChenCore.binOf N q = j) =
                S.filter (fun q => CaiChenCore.binOf N q = j) := by
              ext q; simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hqS⟩, hqb⟩; exact ⟨hqS, hqb⟩
              · rintro ⟨hqS, hqb⟩
                exact ⟨⟨fun hqp => hji ((hqp ▸ hqb).symm.trans hpbin), hqS⟩, hqb⟩
            rw [hf, hcnt j, List.count_cons]
            have hne : (i == j) = false := beq_false_of_ne (Ne.symm hji)
            simp [hne]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcnt i,
        List.count_cons_self, occFact_cons_sw hi rest]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      rcases Finset.mem_image.mp hl₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private lemma validOrderings_spec (N : ℕ) :
    ∀ (v : List ℕ) (S : Finset ℕ) (ps : List ℕ),
      ps ∈ validOrderings N v S →
      ps.prod = ∏ q ∈ S, q ∧
      List.Forall₂ (fun p i => p ∈ S ∧ CaiChenCore.binOf N p = i) ps v := by
  intro v
  induction v with
  | nil =>
    intro S ps hps
    simp only [validOrderings] at hps
    split_ifs at hps with hS
    · subst hS
      have hnil : ps = [] := Finset.mem_singleton.mp hps
      subst hnil; simp
    · simp at hps
  | cons i rest ih =>
    intro S ps hps
    simp only [validOrderings, Finset.mem_biUnion, Finset.mem_image] at hps
    rcases hps with ⟨p, hp, tl, htl, rfl⟩
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hpbin : CaiChenCore.binOf N p = i := (Finset.mem_filter.mp hp).2
    obtain ⟨hprod, hfa⟩ := ih (S.erase p) tl htl
    refine ⟨?_, List.Forall₂.cons ⟨hpS, hpbin⟩ (hfa.imp fun q j hqj =>
      ⟨Finset.mem_of_mem_erase hqj.1, hqj.2⟩)⟩
    rw [List.prod_cons, hprod, Finset.mul_prod_erase S (fun q => q) hpS]

private lemma prod_primeFactors_eq_self_sqf {m : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m) :
    ∏ q ∈ m.primeFactors, q = m := by
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hpow1 : ∀ q ∈ m.primeFactors, q ^ (m.factorization q) = q := by
    intro q hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hle1 : m.factorization q ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ m.factorization q := by omega
      have hdvd : q ^ 2 ∣ m :=
        (Nat.pow_dvd_pow q hge2).trans (Nat.ordProj_dvd m q)
      have hunit : IsUnit q := hsq q (by simpa [sq] using hdvd)
      exact hqP.not_isUnit hunit
    have hge1 : 1 ≤ m.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((Nat.support_factorization m).symm ▸ hq))
    rw [le_antisymm hle1 hge1, pow_one]
  calc ∏ q ∈ m.primeFactors, q = ∏ q ∈ m.primeFactors, q ^ (m.factorization q) :=
        Finset.prod_congr rfl fun q hq => (hpow1 q hq).symm
    _ = m := hfac

private lemma list_forall₂_dropLast_last {α β : Type*} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → xs ≠ [] → ∀ (a₀ : α) (b₀ : β),
      xs = xs.dropLast ++ [xs.getLastD a₀] ∧
      ys = ys.dropLast ++ [ys.getLastD b₀] ∧
      List.Forall₂ R xs.dropLast ys.dropLast ∧
      R (xs.getLastD a₀) (ys.getLastD b₀)
  | [], _, _, hne, _, _ => absurd rfl hne
  | [x], ys, h, _, a₀, b₀ => by
    cases h with
    | cons hr hnil =>
      cases hnil
      exact ⟨rfl, rfl, List.Forall₂.nil, hr⟩
  | x :: x' :: xs, ys, h, _, a₀, b₀ => by
    cases h with
    | @cons _ y _ _ hr htl =>
      cases htl with
      | @cons _ y' _ _ hr' htl' =>
        obtain ⟨hx, hy, hfa, hlast⟩ :=
          list_forall₂_dropLast_last (List.Forall₂.cons hr' htl') (by simp) a₀ b₀
        refine ⟨?_, ?_, List.Forall₂.cons hr hfa, hlast⟩
        · simpa [List.dropLast, List.getLastD] using congrArg (List.cons x) hx
        · simpa [List.dropLast, List.getLastD] using congrArg (List.cons y) hy

private lemma list_count_map_eq_filter {α β : Type*} [BEq β] [LawfulBEq β]
    (f : α → β) (l : List α) (b : β) :
    (l.map f).count b = (l.filter (fun a => f a == b)).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons]
    by_cases h : f a = b
    · simp [h, ih]
    · simp [h, ih]

private lemma list_le_sum_of_mem_nonneg {α : Type*} {l : List α} {f : α → ℝ}
    (hf : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : 0 ≤ f x := hf x List.mem_cons_self
    have hxs_nn : 0 ≤ (xs.map f).sum := List.sum_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact hf z (List.mem_cons_of_mem x hz)
    rcases List.mem_cons.mp ha with rfl | hmem
    · linarith
    · have := ih (fun z hz => hf z (List.mem_cons_of_mem x hz)) hmem
      linarith

/-- Pointwise covering inequality: for all large `N` and every squarefree rough candidate
`m ∈ roughSqfreeGe3CandSmall N`, `max (weightW (occVec N m)) 0 ≤ totalShortSwitchWeight N m`. -/
theorem max_weightW_le_totalShortSwitchWeight :
    ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ m ∈ roughSqfreeGe3CandSmall N,
        max (CaiChenCore.weightW (CaiChenCore.occVec N m)) 0 ≤ totalShortSwitchWeight N m := by
  obtain ⟨N_occ, hN_occ_big, hOcc⟩ := occVec_mem_allSwitchOccs_of_small
  obtain ⟨N_log, _, hLog⟩ := exists_nat_log_pow_le_rpow
    (c := (1 : ℝ)) (α := (833 : ℝ) / 1000) (by norm_num) (by norm_num) 4
  set N₀ : ℕ := max N_occ N_log
  refine ⟨N₀, hN_occ_big.trans (le_max_left _ _), fun N hN m hm => ?_⟩
  have hNbig : 1048576 ≤ N := hN_occ_big.trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set v := CaiChenCore.occVec N m
  have hv_all : v ∈ CaiChenCore.allSwitchOccs := hOcc N ((le_max_left _ _).trans hN) m hm
  by_cases hwpos : 0 < CaiChenCore.weightMilli v
  · have hv_pos : v ∈ posSwitchOccs := List.mem_filter.mpr ⟨hv_all, decide_eq_true hwpos⟩
    have hWpos : 0 < CaiChenCore.weightW v := posSwitchOccs_weightW_pos hv_pos
    rw [max_eq_left hWpos.le]
    suffices hge1 : (1 : ℝ) ≤ shortSwitchWeight N v m by
      have hterm : CaiChenCore.weightW v ≤ CaiChenCore.weightW v * shortSwitchWeight N v m := by
        nlinarith
      exact hterm.trans (list_le_sum_of_mem_nonneg
        (fun w hw => mul_nonneg (posSwitchOccs_weightW_pos hw).le (shortSwitchWeight_nonneg N w m))
        hv_pos)
    -- Show `occFact v ≤ ∑ j, rectWeight I_j J_j b m` via `validOrderings`
    rcases Finset.mem_filter.mp hm with ⟨hmR, hsq, _⟩
    rcases Finset.mem_filter.mp hmR with ⟨hmsh, hrough⟩
    have hbd := shiftedCandSmall_mem_bounds hNbig hmsh
    have hm0 : m ≠ 0 := by omega
    have hvp := posSwitchOccs_props hv_pos
    have hUpos : 0 < uLoR N := by unfold uLoR; positivity
    have hUle : uLoR N ≤ uHiR N :=
      Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
    have hηU : 1 ≤ ηBox N * uHiR N := by
      unfold ηBox uHiR
      rw [one_div_mul_eq_div, one_le_div (by positivity)]
      have h1 : (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ^ ((833 : ℝ) / 1000) := by
        simpa using hLog N ((le_max_right _ _).trans hN)
      calc (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 20)
          ≤ (N : ℝ) ^ ((833 : ℝ) / 1000) * (N : ℝ) ^ ((1 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (N : ℝ) ^ ((883 : ℝ) / 1000) := by rw [← Real.rpow_add hNpos]; congr 1; norm_num
    set J := geomCount N (uLoR N) (uHiR N)
    let S_j (j : ℕ) : Finset (List ℕ) :=
      ((pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime).biUnion fun p =>
        ((uInterval N (uLoR N) j).filter (fun u => p * u = m)).biUnion fun u =>
          (binPrimeTupleSet N v.dropLast u).image (fun tl => tl ++ [p])
    have hsub_ord : validOrderings N v m.primeFactors ⊆ (Finset.range J).biUnion S_j := by
      intro ps hps
      obtain ⟨hprod_ps, hfa⟩ := validOrderings_spec N v m.primeFactors ps hps
      have hprod_m : ps.prod = m := hprod_ps.trans (prod_primeFactors_eq_self_sqf hm0 hsq)
      have hps_ne : ps ≠ [] := by
        intro h0; subst h0; have := hfa.length_eq; simp at this; omega
      obtain ⟨hps_eq, hv_eq, hfa_init, hlast_rel⟩ := list_forall₂_dropLast_last hfa hps_ne 0 0
      set p := ps.getLastD 0
      set ps_init := ps.dropLast
      set u := ps_init.prod
      have hmul_pm : p * u = m := by
        have h1 : ps.prod = u * p := by
          conv_lhs => rw [hps_eq]
          simp [u, p]
        linarith
      have hqspec : ∀ q ∈ m.primeFactors,
          q.Prime ∧ CaiChenCore.binOf N q < 9 ∧
          (N : ℝ) ^ CaiChenCore.cutR (CaiChenCore.binOf N q) ≤ (q : ℝ) ∧
          (q : ℝ) < (N : ℝ) ^ CaiChenCore.cutR (CaiChenCore.binOf N q + 1) := by
        intro q hq
        have hqP := Nat.prime_of_mem_primeFactors hq
        have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
        have hsp := binOf_spec_of_bounds (hrough q hq) (by exact_mod_cast lt_of_le_of_lt hqle hbd.2.2.2)
        exact ⟨hqP, hsp.1, hsp.2.1, hsp.2.2⟩
      have hp_spec := hqspec p hlast_rel.1
      have hpP : p.Prime := hp_spec.1
      have hp_lo : pLoR N v ≤ (p : ℝ) := by
        unfold pLoR; rw [← hlast_rel.2]; exact hp_spec.2.2.1
      have hp_hi : (p : ℝ) < pHiR N v := by
        unfold pHiR; rw [← hlast_rel.2]; exact hp_spec.2.2.2
      have hfa_bin : List.Forall₂
          (fun q i => q ∈ CaiChenMertens.primeBin N (CaiChenCore.cutR i) (CaiChenCore.cutR (i + 1)))
          ps_init v.dropLast := by
        refine hfa_init.imp fun q i hqi => ?_
        have hqs := hqspec q hqi.1
        rw [CaiChenMertens.mem_primeBin_iff, ← hqi.2]
        exact ⟨hqs.1, hqs.2.2.1, hqs.2.2.2⟩
      have hps_init_mem : ps_init ∈ binPrimeTupleSet N v.dropLast u :=
        mem_binPrimeTupleSet_of_forall₂ hfa_bin
      have hu_lo : uLoR N ≤ (u : ℝ) := by
        have hprod_ge : ∀ (xs is : List ℕ),
            List.Forall₂ (fun (q i : ℕ) => (N : ℝ) ^ CaiChenCore.cutR i ≤ (q : ℝ)) xs is →
            (N : ℝ) ^ (is.map CaiChenCore.cutR).sum ≤ (xs.prod : ℝ) := by
          intro xs is h
          induction h with
          | nil => simp
          | cons hhead _ ih =>
            simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_mul]
            rw [Real.rpow_add hNpos]
            exact mul_le_mul hhead ih (Real.rpow_nonneg hNpos.le _) (by positivity)
        have h1 := hprod_ge ps_init v.dropLast (List.Forall₂.imp (fun {q i} hqi =>
          (CaiChenMertens.mem_primeBin_iff.mp hqi).2.1) hfa_bin)
        have hsum_eq : (v.dropLast.map CaiChenCore.cutR).sum =
            ((v.dropLast.map (fun i => CaiChenCore.cutsNat.getD i 1000)).sum : ℝ) / 1000 := by
          have hgen : ∀ l : List ℕ, (l.map CaiChenCore.cutR).sum =
              ((l.map (fun i => CaiChenCore.cutsNat.getD i 1000)).sum : ℝ) / 1000 := by
            intro l
            induction l with
            | nil => simp
            | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
              unfold CaiChenCore.cutR CaiChenCore.cutRat; push_cast; ring
          exact hgen v.dropLast
        have hexp : (126 : ℝ) / 1000 ≤ (v.dropLast.map CaiChenCore.cutR).sum := by
          rw [hsum_eq]
          have hR : (126 : ℝ) ≤ ((v.dropLast.map (fun i => CaiChenCore.cutsNat.getD i 1000)).sum : ℝ) := by
            exact_mod_cast hvp.2.2.2.2.2.2
          linarith
        exact (Real.rpow_le_rpow_of_exponent_le hN1.le hexp).trans h1
      have hu_hi : (u : ℝ) ≤ uHiR N := by
        have hp_117 : (N : ℝ) ^ ((117 : ℝ) / 1000) ≤ (p : ℝ) :=
          (posSwitchOccs_pLo_pHi_bounds (by omega) hv_pos).1.trans hp_lo
        have hmulR : (p : ℝ) * (u : ℝ) ≤ (N : ℝ) := by
          have : p * u ≤ N := by omega
          exact_mod_cast this
        have hmul_117 : (N : ℝ) ^ ((117 : ℝ) / 1000) * (u : ℝ) ≤ (N : ℝ) :=
          (mul_le_mul_of_nonneg_right hp_117 (Nat.cast_nonneg _)).trans hmulR
        have hrpow_id : (N : ℝ) ^ ((117 : ℝ) / 1000) * uHiR N = (N : ℝ) := by
          unfold uHiR; rw [← Real.rpow_add hNpos]; norm_num
        have hpos117 : 0 < (N : ℝ) ^ ((117 : ℝ) / 1000) := Real.rpow_pos_of_pos hNpos _
        nlinarith
      obtain ⟨j, hj_lt, hu_I⟩ := exists_uInterval_mem hNbig hUpos hUle hηU hu_lo hu_hi
      have hub := uInterval_mem_bounds (by omega) hUpos hu_I
      have hp_J : p ∈ pInterval N (uLoR N) (pLoR N v) (pHiR N v) j := by
        refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
        · unfold pLoNat
          rw [max_lt_iff]
          constructor
          · have hc : 1 ≤ Nat.ceil (pLoR N v) := Nat.ceil_pos.mpr (by unfold pLoR; positivity)
            have hle : Nat.ceil (pLoR N v) ≤ p := Nat.ceil_le.mpr hp_lo
            omega
          · have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le (geomPt_pos (by omega) hUpos j) hub.1
            have hNX_le : ((N - XNat N : ℕ) : ℝ) ≤ (p : ℝ) * (u : ℝ) := by
              have : N - XNat N ≤ p * u := by omega
              exact_mod_cast this
            have hlt_p : ((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1) < (p : ℝ) := by
              rw [div_lt_iff₀ (geomPt_pos (by omega) hUpos (j + 1))]
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
              exact lt_of_le_of_lt hNX_le (mul_lt_mul_of_pos_left hub.2 hp_pos)
            exact (Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) (geomPt_pos (N := N) (by omega) hUpos (j + 1)).le)).mpr hlt_p
        · unfold pHiNat
          rw [le_min_iff]
          constructor
          · exact Nat.le_floor hp_hi.le
          · have hmulR : (p : ℝ) * (u : ℝ) ≤ (N : ℝ) := by
              have : p * u ≤ N := by omega
              exact_mod_cast this
            have hle_div : (p : ℝ) ≤ (N : ℝ) / geomPt N (uLoR N) j := by
              rw [le_div_iff₀ (geomPt_pos (by omega) hUpos j)]
              exact (mul_le_mul_of_nonneg_left hub.1 (Nat.cast_nonneg _)).trans hmulR
            exact Nat.le_floor hle_div
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_J, hpP⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu_I, hmul_pm⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨ps_init, hps_init_mem, hps_eq.symm⟩
    have hcard_ord : (validOrderings N v m.primeFactors).card = CaiChenCore.occFact v := by
      refine card_validOrderings N v m.primeFactors hvp.2.2.1 (by rw [CaiChenCore.occVec_length]) ?_
      intro j
      have hperm : List.Perm v (m.primeFactors.toList.map (CaiChenCore.binOf N)) :=
        List.mergeSort_perm _ _
      rw [hperm.count_eq, list_count_map_eq_filter]
      have h1 : (m.primeFactors.toList.filter (fun p => CaiChenCore.binOf N p == j)).length =
          (m.primeFactors.filter (fun p => CaiChenCore.binOf N p = j)).card := by
        rw [← Finset.length_toList]
        have hperm2 : List.Perm (m.primeFactors.filter (fun p => CaiChenCore.binOf N p = j)).toList
            (m.primeFactors.toList.filter (fun p => CaiChenCore.binOf N p == j)) := by
          refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
            ((Finset.nodup_toList _).filter _)).mpr fun q => ?_
          simp only [Finset.mem_toList, Finset.mem_filter, List.mem_filter, beq_iff_eq]
        exact hperm2.symm.length_eq
      exact h1.symm
    have hcard_S : ∀ j, ((S_j j).card : ℝ) ≤
        rectWeight (uInterval N (uLoR N) j) (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j)
          (fun u => (countBinPrimes N v.dropLast u : ℝ)) m := by
      intro j
      have hnat : (S_j j).card ≤
          ∑ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
            ∑ u ∈ uInterval N (uLoR N) j, if p * u = m then countBinPrimes N v.dropLast u else 0 := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)
        refine Finset.card_biUnion_le.trans ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum fun u _ => ?_
        exact Finset.card_image_le.trans (by rw [card_binPrimeTupleSet])
      have hR : ((S_j j).card : ℝ) ≤
          ∑ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
            ∑ u ∈ uInterval N (uLoR N) j,
              ((if p * u = m then countBinPrimes N v.dropLast u else 0 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      refine hR.trans_eq ?_
      unfold rectWeight
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    have htot_card : (CaiChenCore.occFact v : ℝ) ≤
        ∑ j ∈ Finset.range J, rectWeight (uInterval N (uLoR N) j)
          (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j)
          (fun u => (countBinPrimes N v.dropLast u : ℝ)) m := by
      have h1 : CaiChenCore.occFact v ≤ ∑ j ∈ Finset.range J, (S_j j).card := by
        rw [← hcard_ord]
        exact (Finset.card_le_card hsub_ord).trans Finset.card_biUnion_le
      calc (CaiChenCore.occFact v : ℝ) ≤ ∑ j ∈ Finset.range J, ((S_j j).card : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ j ∈ Finset.range J, _ := Finset.sum_le_sum fun j _ => hcard_S j
    unfold shortSwitchWeight
    have hfac_pos : (0 : ℝ) < (CaiChenCore.occFact v : ℝ) := by exact_mod_cast CaiChenCore.occFact_pos v
    exact (one_le_div hfac_pos).mpr htot_card
  · have hWle : CaiChenCore.weightW v ≤ 0 := by
      unfold CaiChenCore.weightW
      have hle : CaiChenCore.weightMilli v ≤ 0 := not_lt.mp hwpos
      have hR : (CaiChenCore.weightMilli v : ℝ) ≤ 0 := by exact_mod_cast hle
      linarith
    rw [max_eq_right hWle]
    exact totalShortSwitchWeight_nonneg N m

/-! ### 7. Uniform Support Bounds and Coprime Mass Replacement -/

lemma shortSwitchWeight_support_and_bound {N : ℕ} (hN : 1048576 ≤ N)
    {v : List ℕ} (hv : v ∈ posSwitchOccs) {m : ℕ} (hm : shortSwitchWeight N v m ≠ 0) :
    m ∈ Finset.Icc (N - 2 * XNat N - 4) (N + XNat N + 2) ∧
    (∀ q ∈ m.primeFactors, (N : ℝ) ^ CaiChenCore.t0 ≤ (q : ℝ)) ∧
    shortSwitchWeight N v m ≤ 15 * (Nat.factorial 14 : ℝ) := by
  set J := geomCount N (uLoR N) (uHiR N)
  set b : ℕ → ℝ := fun u => (countBinPrimes N v.dropLast u : ℝ)
  have hUpos : 0 < uLoR N := by unfold uLoR; positivity
  have hex : ∃ j ∈ Finset.range J, ∃ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
      ∃ u ∈ uInterval N (uLoR N) j, p * u = m ∧ countBinPrimes N v.dropLast u ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hm
    unfold shortSwitchWeight rectWeight
    rw [div_eq_zero_iff]
    left
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun u hu => ?_
    split_ifs with heq
    · simp [hnone j hj p hp u hu heq]
    · rfl
  rcases hex with ⟨j₀, _, p₀, hp₀, u₀, hu₀, hmul₀, hcnt₀⟩
  have hrb := rect_prod_bounds hN hv hu₀ hp₀
  have hmem_Icc : m ∈ Finset.Icc (N - 2 * XNat N - 4) (N + XNat N + 2) := by
    rw [← hmul₀]; exact Finset.mem_Icc.mpr ⟨hrb.2.2.1, hrb.2.2.2.1⟩
  have hu₀_props := countBinPrimes_support_props (by omega) v.dropLast u₀ hcnt₀
  have hp₀P : p₀.Prime := (Finset.mem_filter.mp hp₀).2
  have hm_ne : m ≠ 0 := by omega
  have hm_rough : ∀ q ∈ m.primeFactors, (N : ℝ) ^ CaiChenCore.t0 ≤ (q : ℝ) := by
    intro q hq
    rw [← hmul₀, Nat.primeFactors_mul hp₀P.ne_zero hu₀_props.1, Finset.mem_union] at hq
    rcases hq with hqp | hqu
    · rw [hp₀P.primeFactors, Finset.mem_singleton] at hqp
      subst hqp; exact hrb.2.2.2.2
    · exact hu₀_props.2.2 q hqu
  have hm_pf_le : m.primeFactors.card ≤ 15 := by
    have hperm := Nat.perm_primeFactorsList_mul hp₀P.ne_zero hu₀_props.1
    have hlen_m : m.primeFactorsList.length ≤ 15 := by
      rw [← hmul₀, hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp₀P,
        List.length_singleton, hu₀_props.2.1, List.length_dropLast]
      have := (posSwitchOccs_props hv).2.1; omega
    calc m.primeFactors.card = m.primeFactorsList.toFinset.card := by rw [Nat.toFinset_factors]
      _ ≤ m.primeFactorsList.length := List.toFinset_card_le _
      _ ≤ 15 := hlen_m
  have hsum_le :
      ∑ j ∈ Finset.range J, rectWeight (uInterval N (uLoR N) j)
          (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j) b m ≤
        15 * (Nat.factorial 14 : ℝ) := by
    have hper_j : ∀ j ∈ Finset.range J,
        rectWeight (uInterval N (uLoR N) j) (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j) b m ≤
        ∑ p ∈ m.primeFactors, if m / p ∈ uInterval N (uLoR N) j then (Nat.factorial 14 : ℝ) else 0 := by
      intro j _
      unfold rectWeight
      have hinner : ∀ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
          (∑ u ∈ uInterval N (uLoR N) j, if p * u = m then b u else 0) ≤
          if p ∈ m.primeFactors ∧ m / p ∈ uInterval N (uLoR N) j then (Nat.factorial 14 : ℝ) else 0 := by
        intro p hp
        have hpP : p.Prime := (Finset.mem_filter.mp hp).2
        by_cases hpm : p ∣ m
        · have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP, hpm, hm_ne⟩
          have heq : (∑ u ∈ uInterval N (uLoR N) j, if p * u = m then b u else 0) =
              if m / p ∈ uInterval N (uLoR N) j then b (m / p) else 0 := by
            have hiff : ∀ u, p * u = m ↔ u = m / p := fun u =>
              ⟨fun h => by rw [← h, Nat.mul_div_cancel_left u hpP.pos],
               fun h => by rw [h, Nat.mul_div_cancel' hpm]⟩
            simp_rw [hiff]
            rw [Finset.sum_ite_eq']
          rw [heq]
          by_cases hdiv : m / p ∈ uInterval N (uLoR N) j
          · simp only [hdiv, hpmem, and_self, ↓reduceIte]
            exact (le_abs_self _).trans (countBinPrimes_le_const (by omega) hv (m / p))
          · simp [hdiv]
        · have hzero : ∀ u, p * u ≠ m := fun u h => hpm ⟨u, h.symm⟩
          simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
          split_ifs <;> positivity
      refine (Finset.sum_le_sum hinner).trans ?_
      have hsub : ((pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime).filter
          (fun p => p ∈ m.primeFactors) ⊆ m.primeFactors := fun _ hp => (Finset.mem_filter.mp hp).2
      have heq1 :
          (∑ p ∈ (pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime,
            if p ∈ m.primeFactors ∧ m / p ∈ uInterval N (uLoR N) j then (Nat.factorial 14 : ℝ) else 0) =
          ∑ p ∈ ((pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime).filter
              (fun p => p ∈ m.primeFactors),
            if m / p ∈ uInterval N (uLoR N) j then (Nat.factorial 14 : ℝ) else 0 := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => by by_cases h1 : p ∈ m.primeFactors <;> simp [h1]
      rw [heq1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity
    refine (Finset.sum_le_sum hper_j).trans ?_
    rw [Finset.sum_comm]
    have hper_p : ∀ p ∈ m.primeFactors,
        (∑ j ∈ Finset.range J, if m / p ∈ uInterval N (uLoR N) j then (Nat.factorial 14 : ℝ) else 0) ≤
        (Nat.factorial 14 : ℝ) := by
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard1 : ((Finset.range J).filter (fun j => m / p ∈ uInterval N (uLoR N) j)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro j₁ hj₁ j₂ hj₂
        by_contra hne
        have hdisj := uInterval_disjoint (N := N) (by omega : 2 ≤ N) hUpos hne
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
      have hcardR : (((Finset.range J).filter (fun j => m / p ∈ uInterval N (uLoR N) j)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard1
      nlinarith [show (0 : ℝ) ≤ (Nat.factorial 14 : ℝ) by positivity]
    calc ∑ p ∈ m.primeFactors, _ ≤ ∑ _p ∈ m.primeFactors, (Nat.factorial 14 : ℝ) := Finset.sum_le_sum hper_p
      _ = (m.primeFactors.card : ℝ) * (Nat.factorial 14 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 15 * (Nat.factorial 14 : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm_pf_le) (by positivity)
  refine ⟨hmem_Icc, hm_rough, ?_⟩
  unfold shortSwitchWeight
  have hfac_ge1 : (1 : ℝ) ≤ (CaiChenCore.occFact v : ℝ) := by exact_mod_cast CaiChenCore.occFact_pos v
  exact (div_le_self (Finset.sum_nonneg fun _ _ => rectWeight_nonneg (fun _ _ => by positivity) m) hfac_ge1).trans hsum_le

private lemma exists_list_weightW_sum_bound (l : List (List ℕ)) (hl : ∀ v ∈ l, v ∈ posSwitchOccs) :
    ∃ W : ℝ, 0 ≤ W ∧ (l.map (fun v => CaiChenCore.weightW v)).sum ≤ W :=
  ⟨(l.map (fun v => CaiChenCore.weightW v)).sum,
    List.sum_nonneg (fun x hx => by
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact (posSwitchOccs_weightW_pos (hl v hv)).le),
    le_rfl⟩

private lemma totalShortSwitchWeight_le_of_bound {N : ℕ} (hN : 1048576 ≤ N) {W : ℝ}
    (hW : (posSwitchOccs.map (fun v => CaiChenCore.weightW v)).sum ≤ W) (m : ℕ) :
    totalShortSwitchWeight N m ≤ 1 + W * (15 * (Nat.factorial 14 : ℝ)) := by
  unfold totalShortSwitchWeight
  have haux : ∀ l : List (List ℕ), (∀ v ∈ l, v ∈ posSwitchOccs) →
      (l.map (fun v => CaiChenCore.weightW v * shortSwitchWeight N v m)).sum ≤
      (l.map (fun v => CaiChenCore.weightW v)).sum * (15 * (Nat.factorial 14 : ℝ)) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons v vs ih =>
      intro hl
      have hv := hl v List.mem_cons_self
      have hvs := ih fun w hw => hl w (List.mem_cons_of_mem v hw)
      have hsw : shortSwitchWeight N v m ≤ 15 * (Nat.factorial 14 : ℝ) := by
        by_cases h0 : shortSwitchWeight N v m = 0
        · rw [h0]; positivity
        · exact (shortSwitchWeight_support_and_bound hN hv h0).2.2
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hsw (posSwitchOccs_weightW_pos hv).le) hvs
  have h1 := haux posSwitchOccs fun _ hv => hv
  have h2 : (posSwitchOccs.map (fun v => CaiChenCore.weightW v)).sum * (15 * (Nat.factorial 14 : ℝ)) ≤
      W * (15 * (Nat.factorial 14 : ℝ)) :=
    mul_le_mul_of_nonneg_right hW (by positivity)
  linarith

private lemma card_primeFactors_ge_t0_le_15 {N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    (q.primeFactors.filter (fun (r : ℕ) => (N : ℝ) ^ CaiChenCore.t0 ≤ (r : ℝ))).card ≤ 15 := by
  set Qbig : Finset ℕ := q.primeFactors.filter (fun (r : ℕ) => (N : ℝ) ^ CaiChenCore.t0 ≤ (r : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hdvd : (∏ r ∈ Qbig, r) ∣ q :=
    (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd q)
  have hprod_le : (∏ r ∈ Qbig, (r : ℝ)) ≤ (N : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd (by omega) hdvd).trans hqN
  have hpow : ((N : ℝ) ^ CaiChenCore.t0) ^ Qbig.card ≤ ∏ r ∈ Qbig, (r : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r hr => (Finset.mem_filter.mp hr).2
  have hNpow : (N : ℝ) ^ (CaiChenCore.t0 * (Qbig.card : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one, Real.rpow_mul hNpos.le, Real.rpow_natCast]
    exact hpow.trans hprod_le
  have hexp : CaiChenCore.t0 * (Qbig.card : ℝ) ≤ 1 := (Real.rpow_le_rpow_left_iff hN1).mp hNpow
  unfold CaiChenCore.t0 at hexp
  have hR : (Qbig.card : ℝ) < 16 := by linarith
  have hnat : Qbig.card < 16 := by exact_mod_cast hR
  omega

private lemma card_notCoprime_supp_le {N q : ℕ} (hN : 1048576 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    (((Finset.Icc 1 (2 * N)).filter (fun m => ¬ Nat.Coprime m q ∧ totalShortSwitchWeight N m ≠ 0)).card : ℝ) ≤
      150 * (N : ℝ) ^ ((887 : ℝ) / 1000) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  set A : ℕ := N - 2 * XNat N - 4
  set B : ℕ := N + XNat N + 2
  set Qbig : Finset ℕ := q.primeFactors.filter (fun (r : ℕ) => (N : ℝ) ^ CaiChenCore.t0 ≤ (r : ℝ))
  have hsupp_sub : (Finset.Icc 1 (2 * N)).filter
      (fun m => ¬ Nat.Coprime m q ∧ totalShortSwitchWeight N m ≠ 0) ⊆
      Qbig.biUnion (fun r => (Finset.Icc A B).filter (fun m => r ∣ m)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨_, hncop, hne⟩
    have hex_v : ∃ v ∈ posSwitchOccs, shortSwitchWeight N v m ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hne
      unfold totalShortSwitchWeight
      have hzero : ∀ l : List (List ℕ), (∀ v ∈ l, shortSwitchWeight N v m = 0) →
          (l.map (fun v => CaiChenCore.weightW v * shortSwitchWeight N v m)).sum = 0 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons v vs ih =>
          intro h; simp [h v List.mem_cons_self, ih fun w hw => h w (List.mem_cons_of_mem v hw)]
      exact hzero posSwitchOccs hnone
    rcases hex_v with ⟨v, hv, hsw_ne⟩
    obtain ⟨hmAB, hm_rough, _⟩ := shortSwitchWeight_support_and_bound hN hv hsw_ne
    obtain ⟨r, hrP, hrdvd⟩ := Nat.exists_prime_and_dvd hncop
    have hrm : r ∣ m := hrdvd.trans (Nat.gcd_dvd_left m q)
    have hrq : r ∣ q := hrdvd.trans (Nat.gcd_dvd_right m q)
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
    have hrt0 : (N : ℝ) ^ CaiChenCore.t0 ≤ (r : ℝ) :=
      hm_rough r (Nat.mem_primeFactors.mpr ⟨hrP, hrm, hm0⟩)
    have hrQ : r ∈ Qbig := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrP, hrq, by omega⟩, hrt0⟩
    exact Finset.mem_biUnion.mpr ⟨r, hrQ, Finset.mem_filter.mpr ⟨hmAB, hrm⟩⟩
  have hQbig_card : Qbig.card ≤ 15 := card_primeFactors_ge_t0_le_15 (by omega) hq1 hqN
  have hBA_le : ((B - A : ℕ) : ℝ) ≤ 4 * XReal N := by
    have hXhalf := XNat_le_half hN
    have hnat : B - A ≤ 3 * XNat N + 6 := by omega
    have hXle : (XNat N : ℝ) ≤ XReal N := Nat.floor_le (XReal_pos (by omega)).le
    have hXge10 : (10 : ℝ) ≤ XReal N := by
      have h1 : (2 : ℝ) ^ (20 : ℕ) ≤ (N : ℝ) := by
        have : (1048576 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith [show (2 : ℝ) ^ (20 : ℕ) = 1048576 by norm_num]
      have h2 : (2 : ℝ) ^ (19 : ℕ) ≤ XReal N := by
        unfold XReal
        calc (2 : ℝ) ^ (19 : ℕ) = ((2 : ℝ) ^ (20 : ℕ)) ^ ((19 : ℝ) / 20) := by
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ ((19 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      linarith [show (10 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
    have hR : ((B - A : ℕ) : ℝ) ≤ 3 * (XNat N : ℝ) + 6 := by exact_mod_cast hnat
    linarith
  have hN887_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((887 : ℝ) / 1000) := Real.one_le_rpow hN1.le (by norm_num)
  have h1 : ((Finset.Icc 1 (2 * N)).filter (fun m => ¬ Nat.Coprime m q ∧ totalShortSwitchWeight N m ≠ 0)).card ≤
      ∑ r ∈ Qbig, ((Finset.Icc A B).filter (fun m => r ∣ m)).card :=
    (Finset.card_le_card hsupp_sub).trans Finset.card_biUnion_le
  calc (((Finset.Icc 1 (2 * N)).filter _).card : ℝ)
      ≤ ∑ r ∈ Qbig, (((Finset.Icc A B).filter (fun m => r ∣ m)).card : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _r ∈ Qbig, (10 * (N : ℝ) ^ ((887 : ℝ) / 1000)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrP : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
        have hrt0 : (N : ℝ) ^ CaiChenCore.t0 ≤ (r : ℝ) := (Finset.mem_filter.mp hr).2
        have hc := card_multiples_in_Icc_le A B r hrP.pos
        have hdiv : ((B - A : ℕ) : ℝ) / (r : ℝ) ≤ 4 * (N : ℝ) ^ ((887 : ℝ) / 1000) := by
          calc ((B - A : ℕ) : ℝ) / (r : ℝ)
              ≤ (4 * XReal N) / (N : ℝ) ^ CaiChenCore.t0 :=
                div_le_div₀ (mul_nonneg (by norm_num) (XReal_pos (N := N) (by omega)).le)
                  hBA_le (Real.rpow_pos_of_pos hNpos _) hrt0
            _ = 4 * (N : ℝ) ^ ((887 : ℝ) / 1000) := by
                unfold XReal CaiChenCore.t0
                rw [mul_div_assoc, ← Real.rpow_sub hNpos,
                  show (19 : ℝ) / 20 - 63 / 1000 = 887 / 1000 by norm_num]
        linarith
    _ = (Qbig.card : ℝ) * (10 * (N : ℝ) ^ ((887 : ℝ) / 1000)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 15 * (10 * (N : ℝ) ^ ((887 : ℝ) / 1000)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQbig_card) (by positivity)
    _ = 150 * (N : ℝ) ^ ((887 : ℝ) / 1000) := by ring

/-- Uniform coprime mass replacement bound with power saving `N^(887/1000) = N^(19/20 - 63/1000)`. -/
theorem shortSwitch_coprime_mass_replace :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1048576 ≤ N → ∀ q : ℕ, 1 ≤ q → q ≤ N →
      |totalShortSwitchMass N - totalShortSwitchCoprimeMass N q| ≤
        C * (N : ℝ) ^ ((887 : ℝ) / 1000) := by
  obtain ⟨W, hW_nn, hW_le⟩ := exists_list_weightW_sum_bound posSwitchOccs (fun _ hv => hv)
  set C_pt : ℝ := 1 + W * (15 * (Nat.factorial 14 : ℝ))
  have hCpt_pos : (0 : ℝ) < C_pt := by dsimp only [C_pt]; positivity
  refine ⟨(150 : ℝ) * C_pt, mul_pos (by norm_num) hCpt_pos, fun N hN q hq1 hqN => ?_⟩
  have hdiff_eq : totalShortSwitchMass N - totalShortSwitchCoprimeMass N q =
      ∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then totalShortSwitchWeight N m else 0 := by
    rw [totalShortSwitchMass_eq_sum]
    unfold totalShortSwitchCoprimeMass
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : Nat.Coprime m q
    · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), sub_self]
    · rw [ite_eq_right h, ite_eq_left h, sub_zero]
  have hdiff_nn : 0 ≤ totalShortSwitchMass N - totalShortSwitchCoprimeMass N q := by
    rw [hdiff_eq]
    refine Finset.sum_nonneg fun m _ => ?_
    by_cases h : Nat.Coprime m q
    · rw [ite_eq_right (not_not.mpr h)]
    · rw [ite_eq_left h]; exact totalShortSwitchWeight_nonneg N m
  rw [abs_of_nonneg hdiff_nn, hdiff_eq]
  have hsum_le :
      (∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then totalShortSwitchWeight N m else 0) ≤
      C_pt * (((Finset.Icc 1 (2 * N)).filter (fun m => ¬ Nat.Coprime m q ∧ totalShortSwitchWeight N m ≠ 0)).card : ℝ) := by
    have heq :
        (∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then totalShortSwitchWeight N m else 0) =
        ∑ m ∈ (Finset.Icc 1 (2 * N)).filter (fun m => ¬ Nat.Coprime m q ∧ totalShortSwitchWeight N m ≠ 0),
          totalShortSwitchWeight N m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h1 : ¬ Nat.Coprime m q <;> by_cases h2 : totalShortSwitchWeight N m = 0 <;> simp [h1, h2]
    rw [heq]
    calc ∑ m ∈ _, totalShortSwitchWeight N m ≤ ∑ _m ∈ _, C_pt :=
          Finset.sum_le_sum fun m _ => totalShortSwitchWeight_le_of_bound hN hW_le m
      _ = C_pt * _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc (∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then totalShortSwitchWeight N m else 0)
      ≤ C_pt * (150 * (N : ℝ) ^ ((887 : ℝ) / 1000)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left (card_notCoprime_supp_le hN hq1 hqN) hCpt_pos.le)
    _ = (150 : ℝ) * C_pt * (N : ℝ) ^ ((887 : ℝ) / 1000) := by ring

end CaiShortSwitchBoxes
