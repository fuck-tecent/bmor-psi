import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Harman

/-!
`Part1HarmanGridCore`: Pure-kernel integer grid verification (`drop2GridNatSum ≤ 780000`),
narrow-band Mertens upper bound, and the `D = 100` grid-box upper bound `drop2_grid_boxes_le`.
-/

namespace MaynardPascadi.Part1Harman

open Finset Filter Set Real Complex
open scoped BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Part1Fund

noncomputable section

/-! ### 1. Pure kernel integer grid sum (`D = 100`, `1011` steps) -/

/-- Simple recursion over `Ico lo (lo + len)` for fast kernel reduction (zero `Finset` overhead). -/
def sumNatIco (lo len : ℕ) (f : ℕ → ℕ) : ℕ :=
  match len with
  | 0 => 0
  | k + 1 => f (lo + k) + sumNatIco lo k f

lemma sumNatIco_eq_finset_sum (lo len : ℕ) (f : ℕ → ℕ) :
    sumNatIco lo len f = ∑ k ∈ Finset.Ico lo (lo + len), f k := by
  induction len with
  | zero => simp [sumNatIco]
  | succ k ih =>
    rw [sumNatIco, ih, show lo + (k + 1) = (lo + k) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega), add_comm]

/-- Ceiling integer division `⌈num / den⌉` (returns `0` if `den = 0`). -/
def ceilDivNat (num den : ℕ) : ℕ := (num + den - 1) / den

lemma div_le_ceilDivNat {num den : ℕ} (hden : 1 ≤ den) :
    (num : ℝ) / (den : ℝ) ≤ (ceilDivNat num den : ℝ) := by
  have hdenpos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  rw [div_le_iff₀ hdenpos]
  unfold ceilDivNat
  have h1 := Nat.div_add_mod (num + den - 1) den
  have h2 : (num + den - 1) % den < den := Nat.mod_lt _ hden
  have h3 : num ≤ den * ((num + den - 1) / den) := by omega
  have hcast : (num : ℝ) ≤ (den : ℝ) * (((num + den - 1) / den : ℕ) : ℝ) := by exact_mod_cast h3
  linarith only [hcast]

/-- Grid contribution for box `(i, j)` (`14 ≤ j ≤ i < 43`) in units of `10⁻⁶ * x / log x`,
using `D = 100`, trapezoid Mertens bound, and `1.04` safety factor. -/
def drop2BoxNat (i j : ℕ) : ℕ :=
  let in2A := 7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100
  let in2B := 7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400
  if in2A ∨ in2B then
    let sym := if i = j then 2 else 1
    let t1 :=
      let num1 := 104000000 * (2 * i + 1) * (2 * j + 1)
      let den1 := 4 * i * (i + 1) * j * (j + 1) * max j (100 - i - j - 2) * sym
      ceilDivNat num1 den1
    let t2 :=
      if i + 3 * j ≤ 100 then
        let kmax := (100 - i - j) / 2
        sumNatIco j (kmax + 1 - j) fun k =>
          if i + j + 2 * k ≤ 100 then
            let num2 := 104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1)
            let den2 := 8 * i * (i + 1) * j * (j + 1) * k * (k + 1) * max k (100 - i - j - k - 3) * sym
            ceilDivNat num2 den2
          else 0
      else 0
    let t3 :=
      if i + 4 * j ≤ 100 then
        let kmax := (100 - i - j) / 3
        sumNatIco j (kmax + 1 - j) fun k =>
          let lmax := (100 - i - j - k) / 2
          sumNatIco k (lmax + 1 - k) fun l =>
            if i + j + k + 2 * l ≤ 100 then
              let num3 := 104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1) * (2 * l + 1)
              let den3 := 16 * i * (i + 1) * j * (j + 1) * k * (k + 1) * l * (l + 1) *
                max l (100 - i - j - k - l - 4) * sym
              ceilDivNat num3 den3
            else 0
      else 0
    t1 + t2 + t3
  else 0

/-- Total scaled (`× 10⁶`) Drop 2A + Drop 2B grid bound over `14 ≤ j ≤ i < 43`. -/
def drop2GridNatSum : ℕ :=
  sumNatIco 14 29 fun i => sumNatIco 14 (i + 1 - 14) fun j => drop2BoxNat i j

/-- Pure kernel verification: `drop2GridNatSum ≤ 780000` (exact value: `776721`). -/
theorem drop2GridNatSum_le : drop2GridNatSum ≤ 780000 := by decide

/-! ### 2. Elementary factorization and grid-summation helpers -/

/-- Symmetry upper bound on strictly ordered pairs in a set: `∑_{p₂ < p₁ ∈ S} f p₁ * f p₂ ≤ (1/2) (∑ f)^2`. -/
lemma sum_lt_pairs_le_half_sq {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    (∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (· < p₁), f p₁ * f p₂) ≤ (1 / 2 : ℝ) * (∑ p ∈ S, f p) ^ 2 := by
  have hsq : (∑ p ∈ S, f p) ^ 2 =
      (∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (· < p₁), f p₁ * f p₂) +
      (∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (p₁ < ·), f p₁ * f p₂) +
      (∑ p ∈ S, f p ^ 2) := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    have hsplit : ∀ p₁ ∈ S, (∑ p₂ ∈ S, f p₁ * f p₂) =
        (∑ p₂ ∈ S, if p₂ < p₁ then f p₁ * f p₂ else 0) +
        (∑ p₂ ∈ S, if p₁ < p₂ then f p₁ * f p₂ else 0) + f p₁ ^ 2 := fun p₁ hp₁ => by
      have hdiag : f p₁ ^ 2 = ∑ p₂ ∈ S, if p₂ = p₁ then f p₁ * f p₂ else 0 := by
        rw [Finset.sum_ite_eq' S p₁, ite_eq_left hp₁, sq]
      rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rcases lt_trichotomy p₂ p₁ with hlt | rfl | hgt
      · have h1 : ¬ p₁ < p₂ := by omega
        have h2 : ¬ p₂ = p₁ := by omega
        simp [hlt, h1, h2]
      · simp
      · have h1 : ¬ p₂ < p₁ := by omega
        have h2 : ¬ p₂ = p₁ := by omega
        simp [hgt, h1, h2]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsym : (∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (p₁ < ·), f p₁ * f p₂) =
      ∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (· < p₁), f p₁ * f p₂ := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by
      split_ifs <;> ring
  have hdiag_nn : 0 ≤ ∑ p ∈ S, f p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hsq, hsym, hdiag_nn]

/-- Factoring any `m ≥ 2` with `∀ q ∈ m.primeFactors, p₂ ≤ q` into its sorted prime factors:
if `m.primeFactorsList.length = 1`, `m` is prime `≥ p₂`; if `= 2`, `m = q₁ * q₂` (`p₂ ≤ q₁ ≤ q₂`);
if `= 3`, `m = q₁ * q₂ * q₃` (`p₂ ≤ q₁ ≤ q₂ ≤ q₃`); if `= 4`, `m = q₁ * q₂ * q₃ * q₄` (`p₂ ≤ q₁ ≤ q₂ ≤ q₃ ≤ q₄`). -/
lemma rough_factor_cases {m p₂ : ℕ} (hm : 2 ≤ m) (hrough : ∀ q ∈ m.primeFactors, p₂ ≤ q)
    (hlen : m.primeFactorsList.length ≤ 4) :
    (m.Prime ∧ p₂ ≤ m) ∨
    (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ p₂ ≤ q₁ ∧ q₁ ≤ q₂ ∧ m = q₁ * q₂) ∨
    (∃ q₁ q₂ q₃ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ p₂ ≤ q₁ ∧ q₁ ≤ q₂ ∧ q₂ ≤ q₃ ∧ m = q₁ * q₂ * q₃) ∨
    (∃ q₁ q₂ q₃ q₄ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₄.Prime ∧
      p₂ ≤ q₁ ∧ q₁ ≤ q₂ ∧ q₂ ≤ q₃ ∧ q₃ ≤ q₄ ∧ m = q₁ * q₂ * q₃ * q₄) := by
  have hm0 : m ≠ 0 := by omega
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  have hpr : ∀ q ∈ m.primeFactorsList, q.Prime := fun q hq => Nat.prime_of_mem_primeFactorsList hq
  have hge : ∀ q ∈ m.primeFactorsList, p₂ ≤ q := fun q hq =>
    hrough q (Nat.mem_primeFactors.mpr ⟨hpr q hq, Nat.dvd_of_mem_primeFactorsList hq, hm0⟩)
  have hsort : List.Pairwise (· ≤ ·) m.primeFactorsList := (Nat.primeFactorsList_sorted m).pairwise
  match hL : m.primeFactorsList with
  | [] =>
    rw [hL] at hprod; simp at hprod; omega
  | [q₁] =>
    rw [hL] at hprod hpr hge; simp at hprod
    exact Or.inl ⟨hprod ▸ hpr q₁ (by simp), hprod ▸ hge q₁ (by simp)⟩
  | [q₁, q₂] =>
    rw [hL] at hprod hpr hge hsort; simp at hprod hsort
    exact Or.inr (Or.inl ⟨q₁, q₂, hpr q₁ (by simp), hpr q₂ (by simp), hge q₁ (by simp), hsort, hprod.symm⟩)
  | [q₁, q₂, q₃] =>
    rw [hL] at hprod hpr hge hsort; simp at hprod hsort
    exact Or.inr (Or.inr (Or.inl ⟨q₁, q₂, q₃, hpr q₁ (by simp), hpr q₂ (by simp), hpr q₃ (by simp),
      hge q₁ (by simp), hsort.1.1, hsort.2, by rw [← hprod]; ring⟩))
  | [q₁, q₂, q₃, q₄] =>
    rw [hL] at hprod hpr hge hsort; simp at hprod hsort
    exact Or.inr (Or.inr (Or.inr ⟨q₁, q₂, q₃, q₄, hpr q₁ (by simp), hpr q₂ (by simp), hpr q₃ (by simp),
      hpr q₄ (by simp), hge q₁ (by simp), hsort.1.1, hsort.2.1.1, hsort.2.2, by rw [← hprod]; ring⟩))
  | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hL] at hlen; simp at hlen; omega

/-- If `m ≥ 1` has `∀ q ∈ m.primeFactors, p₂ ≤ q`, then `p₂ ^ m.primeFactorsList.length ≤ m`. -/
lemma pow_primeFactorsList_length_le {m p₂ : ℕ} (hm : 1 ≤ m) (hrough : ∀ q ∈ m.primeFactors, p₂ ≤ q) :
    p₂ ^ m.primeFactorsList.length ≤ m := by
  have hm0 : m ≠ 0 := by omega
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  have hge : ∀ q ∈ m.primeFactorsList, p₂ ≤ q := fun q hq =>
    hrough q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hq, Nat.dvd_of_mem_primeFactorsList hq, hm0⟩)
  have haux : ∀ l : List ℕ, (∀ q ∈ l, p₂ ≤ q) → p₂ ^ l.length ≤ l.prod := fun l => by
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      simp only [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h a (by simp)) (ih fun q hq => h q (by simp [hq]))
  exact (haux m.primeFactorsList hge).trans_eq hprod

/-- Upper bound on a single prime-grid interval `I_r = (⌊x^{r/100}⌋₊, ⌊x^{(r+1)/100}⌋₊]`:
any prime `p` with `⌊x^{14/100}⌋₊ < p ≤ ⌊x^{43/100}⌋₊` belongs to a unique `I_r` (`14 ≤ r < 43`). -/
lemma exists_grid_idx {x : ℝ} (hx : 1 ≤ x) {p lo hi : ℕ}
    (hp_lo : ⌊x ^ ((lo : ℝ) / 100)⌋₊ < p) (hp_hi : p ≤ ⌊x ^ ((hi : ℝ) / 100)⌋₊) :
    ∃ r ∈ Finset.Ico lo hi,
      ⌊x ^ ((r : ℝ) / 100)⌋₊ < p ∧ p ≤ ⌊x ^ (((r + 1 : ℕ) : ℝ) / 100)⌋₊ := by
  have hne : ((Finset.Icc lo hi).filter (fun r : ℕ => p ≤ ⌊x ^ ((r : ℝ) / 100)⌋₊)).Nonempty :=
    ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
      by_contra hlt
      have hlt' : hi < lo := Nat.lt_of_not_le hlt
      have hmono : ⌊x ^ ((hi : ℝ) / 100)⌋₊ ≤ ⌊x ^ ((lo : ℝ) / 100)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx (by
          have hR : (hi : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlt'.le
          linarith))
      omega, le_rfl⟩, hp_hi⟩⟩
  set s := ((Finset.Icc lo hi).filter (fun r : ℕ => p ≤ ⌊x ^ ((r : ℝ) / 100)⌋₊)).min' hne
  have hs_mem : s ∈ (Finset.Icc lo hi).filter (fun r : ℕ => p ≤ ⌊x ^ ((r : ℝ) / 100)⌋₊) := Finset.min'_mem _ hne
  obtain ⟨hsI, hs_ge⟩ := Finset.mem_filter.mp hs_mem
  have hs_gt_lo : lo < s := by
    have h1 := (Finset.mem_Icc.mp hsI).1
    by_contra hle; have heq : s = lo := by omega
    rw [heq] at hs_ge; omega
  refine ⟨s - 1, Finset.mem_Ico.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hsI).2; omega⟩, ?_, ?_⟩
  · by_contra hle
    have hle' : p ≤ ⌊x ^ (((s - 1 : ℕ) : ℝ) / 100)⌋₊ := Nat.le_of_not_lt hle
    have hmem : s - 1 ∈ (Finset.Icc lo hi).filter (fun r : ℕ => p ≤ ⌊x ^ ((r : ℝ) / 100)⌋₊) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hsI).2; omega⟩, hle'⟩
    have hmin : s ≤ s - 1 := Finset.min'_le _ _ hmem
    omega
  · rwa [show s - 1 + 1 = s by omega]

/-- Helper bound on `∑_{p ∈ (⌊x^{u}⌋₊, ⌊x^{v}⌋₊] prime} 1/p` for narrow bands `0.12 ≤ u ≤ v ≤ 0.60`:
at most `2 * ((v - u) / u) + 1 / 1000000` for large `x`. -/
theorem mertens_narrow_upper :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ u v : ℝ, (1 / 10 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
        ∑ p ∈ (Finset.Icc (⌊x ^ u⌋₊ + 1) ⌊x ^ v⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
          (v - u) / u + 1 / 1000000 := by
  obtain ⟨C_M, hC_M, hMert⟩ := grh_mertens_Icc_upper
  have htend : Filter.Tendsto (fun x : ℝ => (C_M + 10) * (Real.log (2 * x)) ^ 2 / x ^ ((1 : ℝ) / 20))
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ ((1 : ℝ) / 20)) Filter.atTop (nhds 0) := by
      have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < (1 : ℝ) / 20)).tendsto_div_nhds_zero
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x _
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hbound : ∀ᶠ x : ℝ in Filter.atTop,
        0 ≤ (C_M + 10) * (Real.log (2 * x)) ^ 2 / x ^ ((1 : ℝ) / 20) ∧
        (C_M + 10) * (Real.log (2 * x)) ^ 2 / x ^ ((1 : ℝ) / 20) ≤
          4 * (C_M + 10) * ((Real.log x) ^ 2 / x ^ ((1 : ℝ) / 20)) := by
      filter_upwards [Filter.eventually_ge_atTop (10 : ℝ)] with x hx
      have hlogx : (1 : ℝ) ≤ Real.log x :=
        (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [hx, Real.exp_one_lt_d9])
      have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
        rw [Real.log_mul (by norm_num) (by positivity)]; linarith only [Real.log_two_lt_d9, hlogx]
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2x 2
      refine ⟨by positivity, ?_⟩
      calc (C_M + 10) * (Real.log (2 * x)) ^ 2 / x ^ ((1 : ℝ) / 20)
          ≤ (C_M + 10) * (2 * Real.log x) ^ 2 / x ^ ((1 : ℝ) / 20) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
        _ = 4 * (C_M + 10) * ((Real.log x) ^ 2 / x ^ ((1 : ℝ) / 20)) := by ring
    exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
      (by simpa using hsub.const_mul (4 * (C_M + 10)))
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp htend) (1 / 10000000) (by norm_num)
  refine ⟨max X₁ (Real.exp 20000), by
    have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h10 : (10000 : ℝ) ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (10000 : ℝ) ≤ (2.71 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
    exact (h10.trans (Real.exp_le_exp.mpr (by norm_num))).trans (le_max_right _ _), ?_⟩
  intro x hx u v hu huv hv1
  have hxe : Real.exp 20000 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : (1 : ℝ) ≤ x := by linarith only [Real.add_one_le_exp (20000 : ℝ), hxe]
  have hlogx : (20000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  set L : ℕ := ⌊x ^ u⌋₊; set U : ℕ := ⌊x ^ v⌋₊
  have hx10_ge : Real.exp 2000 ≤ x ^ ((1 : ℝ) / 10) := by
    rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr (by linarith)
  have hxu_ge : x ^ ((1 : ℝ) / 10) ≤ x ^ u := Real.rpow_le_rpow_of_exponent_le hx1 hu
  have hL3 : 3 ≤ L := Nat.le_floor (by push_cast; linarith only [Real.add_one_le_exp (2000 : ℝ), hx10_ge, hxu_ge])
  have hLU : L ≤ U := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 huv)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hL_ge : x ^ u / 2 ≤ (L : ℝ) := by
    have h1 := Nat.lt_floor_add_one (x ^ u)
    have h2 : (2 : ℝ) ≤ x ^ u := by linarith only [Real.add_one_le_exp (2000 : ℝ), hx10_ge, hxu_ge]
    linarith only [h1, h2]
  have hU_le : (U : ℝ) ≤ x ^ v := Nat.floor_le (by positivity)
  have hU_le_x : (U : ℝ) ≤ x := hU_le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hv1).trans_eq (Real.rpow_one x))
  have hlogU_le : Real.log (U : ℝ) ≤ v * Real.log x :=
    (Real.log_le_log hUpos hU_le).trans_eq (Real.log_rpow hxpos v)
  have hlogL_ge : u * Real.log x - 2 / x ^ ((1 : ℝ) / 10) ≤ Real.log (L : ℝ) := by
    have hL1 : x ^ u - 1 ≤ (L : ℝ) := by linarith only [Nat.lt_floor_add_one (x ^ u)]
    have hinv : Real.log (x ^ u) - Real.log (L : ℝ) ≤ 2 / x ^ ((1 : ℝ) / 10) := by
      rw [← Real.log_div (by positivity) hLpos.ne']
      have hle : x ^ u / (L : ℝ) ≤ 1 + 2 / x ^ ((1 : ℝ) / 10) := by
        rw [div_le_iff₀ hLpos]
        have h1 : x ^ u - (L : ℝ) ≤ 1 := by linarith only [hL1]
        have h2 : (1 : ℝ) ≤ (L : ℝ) * (2 / x ^ ((1 : ℝ) / 10)) := by
          have : x ^ ((1 : ℝ) / 10) / 2 ≤ (L : ℝ) := (div_le_div_of_nonneg_right hxu_ge (by norm_num)).trans hL_ge
          calc (1 : ℝ) = (x ^ ((1 : ℝ) / 10) / 2) * (2 / x ^ ((1 : ℝ) / 10)) := by field_simp [(by positivity : (0 : ℝ) < x ^ ((1 : ℝ) / 10)).ne']
            _ ≤ (L : ℝ) * (2 / x ^ ((1 : ℝ) / 10)) := mul_le_mul_of_nonneg_right this (by positivity)
        linarith only [h1, h2]
      exact (Real.log_le_log (by positivity) hle).trans
        (by linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 / x ^ ((1 : ℝ) / 10))])
    rw [Real.log_rpow hxpos] at hinv; linarith only [hinv]
  have hsmall := hX₁ x (le_trans (le_max_left _ _) hx)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have hsqrtL_ge : x ^ ((1 : ℝ) / 20) / 2 ≤ Real.sqrt (L : ℝ) := by
    rw [Real.le_sqrt (by positivity) hLpos.le]
    have h1 : (x ^ ((1 : ℝ) / 20)) ^ 2 = x ^ ((1 : ℝ) / 10) := by rw [sq, ← Real.rpow_add hxpos]; norm_num
    have h2 : (x ^ ((1 : ℝ) / 20) / 2) ^ 2 = x ^ ((1 : ℝ) / 10) / 4 := by rw [div_pow, h1]; norm_num
    linarith only [h2, hxu_ge, hL_ge, Real.rpow_pos_of_pos hxpos ((1 : ℝ) / 10)]
  have herr_M : C_M * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) ≤ 2 / 10000000 := by
    have hlog2U : Real.log (2 * (U : ℝ)) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith only [hU_le_x])
    have hU3 : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 3 ≤ U by omega)
    have hlog2U_nn : 0 ≤ Real.log (2 * (U : ℝ)) := Real.log_nonneg (by linarith only [hU3])
    have hsq := pow_le_pow_left₀ hlog2U_nn hlog2U 2
    calc C_M * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ)
        ≤ (C_M + 10) * (Real.log (2 * x)) ^ 2 / (x ^ ((1 : ℝ) / 20) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul (by linarith) hsq (by positivity) (by positivity)) (by positivity) hsqrtL_ge
      _ = 2 * ((C_M + 10) * (Real.log (2 * x)) ^ 2 / x ^ ((1 : ℝ) / 20)) := by ring
      _ ≤ 2 / 10000000 := by linarith only [hsmall]
  have hden_ge : u * Real.log x * (1 - 1 / 100000000 : ℝ) ≤ Real.log (L : ℝ) := by
    have h1 : 2 / x ^ ((1 : ℝ) / 10) ≤ (1 / 100000000 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h20 : (200000000 : ℝ) ≤ Real.exp 20 := by
        rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc (200000000 : ℝ) ≤ (2.71 : ℝ) ^ 20 := by norm_num
          _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he 20
      linarith only [(h20.trans (Real.exp_le_exp.mpr (by norm_num))).trans hx10_ge]
    have h2 : (1 : ℝ) ≤ u * Real.log x := by nlinarith only [hu, hlogx]
    nlinarith only [h1, h2, hlogL_ge]
  have hupos : (0 : ℝ) < u := by linarith only [hu]
  have hvpos : (0 : ℝ) < v := by linarith only [hu, huv]
  have hlogL_pos : 0 < Real.log (L : ℝ) := lt_of_lt_of_le (by nlinarith only [hu, hlogx]) hden_ge
  have hrat : Real.log (U : ℝ) / Real.log (L : ℝ) ≤ (v / u) * (1 + 2 / 100000000 : ℝ) := by
    calc Real.log (U : ℝ) / Real.log (L : ℝ)
        ≤ (v * Real.log x) / (u * Real.log x * (1 - 1 / 100000000 : ℝ)) :=
          div_le_div₀ (by positivity) hlogU_le (by positivity) hden_ge
      _ = (v / u) * (1 / (1 - 1 / 100000000 : ℝ)) := by field_simp [(by linarith : u ≠ 0), (by linarith : Real.log x ≠ 0)]
      _ ≤ (v / u) * (1 + 2 / 100000000 : ℝ) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hlog_rat : Real.log (Real.log (U : ℝ) / Real.log (L : ℝ)) ≤ (v - u) / u + 2 / 100000000 := by
    calc Real.log (Real.log (U : ℝ) / Real.log (L : ℝ))
        ≤ Real.log ((v / u) * (1 + 2 / 100000000 : ℝ)) :=
          Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (show 1 < U by omega))) hlogL_pos) hrat
      _ = Real.log (v / u) + Real.log (1 + 2 / 100000000 : ℝ) := Real.log_mul (by positivity) (by norm_num)
      _ ≤ (v / u - 1) + 2 / 100000000 := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < v / u)
          have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 2 / 100000000)
          linarith only [h1, h2]
      _ = (v - u) / u + 2 / 100000000 := by field_simp [(by linarith : u ≠ 0)]
  have hmain := hMert L U hL3 hLU
  linarith only [hmain, hlog_rat, herr_M]

/-! ### 3. Complete `q`-free upper bounds on Drop 2A+2B, Drop 4, Even Gap, and Gap 1B excess -/

/-! ### 3. Standalone `D = 100` grid-box upper bound (`drop2_grid_boxes_le`) -/

/-- Prime band `I_r = (⌊x^{r/100}⌋₊, ⌊x^{(r+1)/100}⌋₊]` used by the `D = 100` Drop-2 grid. -/
def gridPrimeBand (x : ℝ) (r : ℕ) : Finset ℕ :=
  (Finset.Icc (⌊x ^ ((r : ℝ) / 100)⌋₊ + 1) ⌊x ^ (((r + 1 : ℕ) : ℝ) / 100)⌋₊).filter Nat.Prime

private lemma drop2_grid_T1_le {x : ℝ} (hxpos : (0 : ℝ) < x) (hlogx : (20000 : ℝ) ≤ Real.log x)
    (hpi_d : ∀ (U d_int : ℕ), 14 ≤ d_int → d_int ≤ 100 → U ≤ ⌊x⌋₊ →
      x ^ ((d_int : ℝ) / 100) / 2 ≤ (U : ℝ) →
      (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) ≤
        (1007 / 1000 : ℝ) * (100 / (d_int : ℝ)) * ((U : ℝ) / Real.log x))
    {i j : ℕ} (hi14 : 14 ≤ i) (hi43 : i < 43) (hj14 : 14 ≤ j) (hji : j ≤ i)
    (hpair_mert : (∑ p₁ ∈ gridPrimeBand x i, ∑ p₂ ∈ (gridPrimeBand x j).filter (· < p₁), (1 / ((p₁ : ℝ) * (p₂ : ℝ)))) ≤
      (1002 / 1000 : ℝ) ^ 2 * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1))) *
        ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) * ((j : ℝ) + 1))) / ((if i = j then 2 else 1 : ℕ) : ℝ)) :
    (∑ p₁ ∈ gridPrimeBand x i, ∑ p₂ ∈ (gridPrimeBand x j).filter (· < p₁),
      (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂))).filter (fun m => m.Prime ∧ p₂ ≤ m)).card : ℝ)) ≤
    ((ceilDivNat (104000000 * (2 * i + 1) * (2 * j + 1))
      (4 * i * (i + 1) * j * (j + 1) * max j (100 - i - j - 2) * (if i = j then 2 else 1)) : ℝ) / 1000000) *
      (x / Real.log x) := by
  set I_g := gridPrimeBand x
  set sym : ℕ := if i = j then 2 else 1
  have hsym_pos : 1 ≤ sym := by dsimp only [sym]; split_ifs <;> omega
  set d1 := max j (100 - i - j - 2)
  have hd1_14 : 14 ≤ d1 := hj14.trans (le_max_left _ _)
  have hd1_100 : d1 ≤ 100 := max_le (by omega) (by omega)
  have hpt1 : ∀ p₁ ∈ I_g i, ∀ p₂ ∈ (I_g j).filter (· < p₁),
      (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂))).filter (fun m => m.Prime ∧ p₂ ≤ m)).card : ℝ) ≤
        (1007 / 1000 : ℝ) * (100 / (d1 : ℝ)) * (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * (x / Real.log x) := by
    intro p₁ hp1 p₂ hp2
    set U1 := ⌊x⌋₊ / (p₁ * p₂)
    by_cases hemp : U1 < p₂
    · have h0 : (Finset.Icc 1 U1).filter (fun m => m.Prime ∧ p₂ ≤ m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro m hm; have := (Finset.mem_Icc.mp hm).2; omega
      rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
    · have hemp' : p₂ ≤ U1 := Nat.le_of_not_lt hemp
      have hp1_le : (p₁ : ℝ) ≤ x ^ (((i + 1 : ℕ) : ℝ) / 100) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2).trans (Nat.floor_le (by positivity))
      have hp2_le : (p₂ : ℝ) ≤ x ^ (((j + 1 : ℕ) : ℝ) / 100) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).2).trans (Nat.floor_le (by positivity))
      have hp2_gt : x ^ ((j : ℝ) / 100) - 1 < (p₂ : ℝ) := by
        have h1 : (⌊x ^ ((j : ℝ) / 100)⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).1
        linarith only [h1, Nat.lt_floor_add_one (x ^ ((j : ℝ) / 100))]
      have hU1_ge : x ^ ((d1 : ℝ) / 100) / 2 ≤ (U1 : ℝ) := by
        rcases max_cases j (100 - i - j - 2) with ⟨hd, _⟩ | ⟨hd, _⟩
        · dsimp only [d1]; rw [hd]
          have h2 : (2 : ℝ) ≤ x ^ ((j : ℝ) / 100) := by
            rw [Real.rpow_def_of_pos hxpos]
            have hjR : (14 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj14
            exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans
              (Real.exp_le_exp.mpr (by nlinarith))
          have hle : (p₂ : ℝ) ≤ (U1 : ℝ) := by exact_mod_cast hemp'
          linarith only [hp2_gt, h2, hle]
        · dsimp only [d1]; rw [hd]
          have hpos_p12 : (0 : ℝ) < (p₁ : ℝ) * (p₂ : ℝ) := by
            have h1 := (Finset.mem_filter.mp hp1).2.pos
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.pos
            positivity
          have hprod_le : (p₁ : ℝ) * (p₂ : ℝ) ≤ x ^ (((i + j + 2 : ℕ) : ℝ) / 100) := by
            calc (p₁ : ℝ) * (p₂ : ℝ) ≤ x ^ (((i + 1 : ℕ) : ℝ) / 100) * x ^ (((j + 1 : ℕ) : ℝ) / 100) :=
                  mul_le_mul hp1_le hp2_le (Nat.cast_nonneg _) (by positivity)
              _ = x ^ (((i + j + 2 : ℕ) : ℝ) / 100) := by rw [← Real.rpow_add hxpos]; congr 1; push_cast; ring
          have hdiv_ge : x / ((p₁ : ℝ) * (p₂ : ℝ)) - 2 ≤ (U1 : ℝ) := by
            have h1 : (⌊x⌋₊ : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) - 1 < (U1 : ℝ) := by
              have hq := Nat.div_add_mod ⌊x⌋₊ (p₁ * p₂)
              have hrem : ⌊x⌋₊ % (p₁ * p₂) < p₁ * p₂ := Nat.mod_lt _ (by
                exact Nat.mul_pos (Finset.mem_filter.mp hp1).2.pos (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.pos)
              have hlt1 : (⌊x⌋₊ : ℝ) < ((p₁ * p₂ : ℕ) : ℝ) * ((U1 : ℝ) + 1) := by
                have : ⌊x⌋₊ < (p₁ * p₂) * (U1 + 1) := by dsimp only [U1]; nlinarith
                exact_mod_cast this
              push_cast at hlt1
              rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos_p12]; linarith only [hlt1]
            have h2 : (x - 1) / ((p₁ : ℝ) * (p₂ : ℝ)) ≤ (⌊x⌋₊ : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith only [Nat.lt_floor_add_one x]) hpos_p12.le
            have h3 : (1 : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) ≤ 1 := by
              rw [div_le_one hpos_p12]
              have h1' : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp1).2.pos
              have h2' : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.pos
              exact one_le_mul_of_one_le_of_one_le h1' h2'
            linarith only [h1, h2, h3, (show (x - 1) / ((p₁ : ℝ) * (p₂ : ℝ)) = x / ((p₁ : ℝ) * (p₂ : ℝ)) - 1 / ((p₁ : ℝ) * (p₂ : ℝ)) by ring)]
          have hx_div : x ^ (((100 - i - j - 2 : ℕ) : ℝ) / 100) ≤ x / ((p₁ : ℝ) * (p₂ : ℝ)) := by
            rw [le_div_iff₀ hpos_p12]
            calc x ^ (((100 - i - j - 2 : ℕ) : ℝ) / 100) * ((p₁ : ℝ) * (p₂ : ℝ))
                ≤ x ^ (((100 - i - j - 2 : ℕ) : ℝ) / 100) * x ^ (((i + j + 2 : ℕ) : ℝ) / 100) :=
                  mul_le_mul_of_nonneg_left hprod_le (by positivity)
              _ = x ^ (1 : ℝ) := by
                  rw [← Real.rpow_add hxpos]; congr 1
                  have hcast : ((100 - i - j - 2 : ℕ) : ℝ) + ((i + j + 2 : ℕ) : ℝ) = 100 := by
                    exact_mod_cast (show (100 - i - j - 2) + (i + j + 2) = 100 by omega)
                  linarith only [hcast]
              _ = x := Real.rpow_one x
          have h4 : (4 : ℝ) ≤ x ^ (((100 - i - j - 2 : ℕ) : ℝ) / 100) := by
            rw [Real.rpow_def_of_pos hxpos]
            have h14' : (14 : ℝ) ≤ ((100 - i - j - 2 : ℕ) : ℝ) := by exact_mod_cast (show 14 ≤ 100 - i - j - 2 by omega)
            exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (4 : ℝ) ≤ Real.exp 1000).trans
              (Real.exp_le_exp.mpr (by nlinarith))
          linarith only [hdiv_ge, hx_div, h4]
      have hsub : (Finset.Icc 1 U1).filter (fun m => m.Prime ∧ p₂ ≤ m) ⊆ (Finset.Icc 1 U1).filter Nat.Prime :=
        fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.1⟩
      have hU1_le : (U1 : ℝ) ≤ x / ((p₁ : ℝ) * (p₂ : ℝ)) := by
        have h1 := Nat.cast_div_le (m := ⌊x⌋₊) (n := p₁ * p₂) (α := ℝ)
        push_cast at h1
        exact h1.trans (div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) (by positivity))
      calc (((Finset.Icc 1 U1).filter (fun m => m.Prime ∧ p₂ ≤ m)).card : ℝ)
          ≤ (((Finset.Icc 1 U1).filter Nat.Prime).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ (1007 / 1000 : ℝ) * (100 / (d1 : ℝ)) * ((U1 : ℝ) / Real.log x) :=
            hpi_d U1 d1 hd1_14 hd1_100 (Nat.div_le_self _ _) hU1_ge
        _ ≤ (1007 / 1000 : ℝ) * (100 / (d1 : ℝ)) * ((x / ((p₁ : ℝ) * (p₂ : ℝ))) / Real.log x) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hU1_le (by linarith)) (by positivity)
        _ = _ := by ring
  have hden1_pos : 1 ≤ 4 * i * (i + 1) * j * (j + 1) * d1 * sym :=
    Nat.succ_le_of_lt (by positivity)
  calc ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), _
      ≤ ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁),
          ((1007 / 1000 : ℝ) * (100 / (d1 : ℝ)) * (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * (x / Real.log x)) :=
        Finset.sum_le_sum fun p₁ hp1 => Finset.sum_le_sum fun p₂ hp2 => hpt1 p₁ hp1 p₂ hp2
    _ = (1007 / 1000 : ℝ) * (100 / (d1 : ℝ)) * (x / Real.log x) *
          ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), (1 / ((p₁ : ℝ) * (p₂ : ℝ))) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ (1007 / 1000 : ℝ) * (100 / (d1 : ℝ)) * (x / Real.log x) *
          ((1002 / 1000 : ℝ) ^ 2 * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1))) *
            ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) * ((j : ℝ) + 1))) / (sym : ℝ)) :=
        mul_le_mul_of_nonneg_left hpair_mert (by positivity)
    _ ≤ (((104000000 * (2 * i + 1) * (2 * j + 1) : ℕ) : ℝ) /
          ((4 * i * (i + 1) * j * (j + 1) * d1 * sym : ℕ) : ℝ) / 1000000) * (x / Real.log x) := by
        have hconst : (1007 / 1000 : ℝ) * (1002 / 1000 : ℝ) ^ 2 ≤ 104 / 100 := by norm_num
        have hL : (1007 / 1000 : ℝ) * (100 / (d1 : ℝ)) * (x / Real.log x) *
              ((1002 / 1000 : ℝ) ^ 2 * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1))) *
                ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) * ((j : ℝ) + 1))) / (sym : ℝ)) =
            ((1007 / 1000 : ℝ) * (1002 / 1000 : ℝ) ^ 2) *
              ((100 * (2 * (i : ℝ) + 1) * (2 * (j : ℝ) + 1)) /
                (4 * (i : ℝ) * ((i : ℝ) + 1) * (j : ℝ) * ((j : ℝ) + 1) * (d1 : ℝ) * (sym : ℝ)) * (x / Real.log x)) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
        have hR : (((104000000 * (2 * i + 1) * (2 * j + 1) : ℕ) : ℝ) /
              ((4 * i * (i + 1) * j * (j + 1) * d1 * sym : ℕ) : ℝ) / 1000000) * (x / Real.log x) =
            (104 / 100 : ℝ) *
              ((100 * (2 * (i : ℝ) + 1) * (2 * (j : ℝ) + 1)) /
                (4 * (i : ℝ) * ((i : ℝ) + 1) * (j : ℝ) * ((j : ℝ) + 1) * (d1 : ℝ) * (sym : ℝ)) * (x / Real.log x)) := by
            push_cast; ring
        rw [hL, hR]; exact mul_le_mul_of_nonneg_right hconst (by positivity)
    _ ≤ ((ceilDivNat (104000000 * (2 * i + 1) * (2 * j + 1))
          (4 * i * (i + 1) * j * (j + 1) * d1 * sym) : ℝ) / 1000000) * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (div_le_ceilDivNat hden1_pos) (by norm_num)) (by positivity)

private lemma drop2_grid_T2_le {x : ℝ} (hxpos : (0 : ℝ) < x) (hlogx : (20000 : ℝ) ≤ Real.log x)
    (hI_mert : ∀ r : ℕ, 14 ≤ r → r ≤ 100 →
      (∑ p ∈ gridPrimeBand x r, (1 / (p : ℝ))) ≤ (1002 / 1000 : ℝ) * ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) * ((r : ℝ) + 1))))
    (hpi_d : ∀ (U d_int : ℕ), 14 ≤ d_int → d_int ≤ 100 → U ≤ ⌊x⌋₊ →
      x ^ ((d_int : ℝ) / 100) / 2 ≤ (U : ℝ) →
      (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) ≤
        (1007 / 1000 : ℝ) * (100 / (d_int : ℝ)) * ((U : ℝ) / Real.log x))
    {i j : ℕ} (hi14 : 14 ≤ i) (hi43 : i < 43) (hj14 : 14 ≤ j) (hji : j ≤ i)
    (hpair_mert : (∑ p₁ ∈ gridPrimeBand x i, ∑ p₂ ∈ (gridPrimeBand x j).filter (· < p₁), (1 / ((p₁ : ℝ) * (p₂ : ℝ)))) ≤
      (1002 / 1000 : ℝ) ^ 2 * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1))) *
        ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) * ((j : ℝ) + 1))) / ((if i = j then 2 else 1 : ℕ) : ℝ)) :
    (∑ p₁ ∈ gridPrimeBand x i, ∑ p₂ ∈ (gridPrimeBand x j).filter (· < p₁),
      if i + 3 * j ≤ 100 then
        ∑ k ∈ Finset.Ico j ((100 - i - j) / 2 + 1),
          if i + j + 2 * k ≤ 100 then
            ∑ q₁ ∈ gridPrimeBand x k, (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁))).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂)).card : ℝ)
          else 0
      else 0) ≤
    (((if i + 3 * j ≤ 100 then
      sumNatIco j ((100 - i - j) / 2 + 1 - j) fun k =>
        if i + j + 2 * k ≤ 100 then
          ceilDivNat (104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1))
            (8 * i * (i + 1) * j * (j + 1) * k * (k + 1) * max k (100 - i - j - k - 3) * (if i = j then 2 else 1))
        else 0
    else 0 : ℕ) : ℝ) / 1000000) * (x / Real.log x) := by
  set I_g := gridPrimeBand x
  set sym : ℕ := if i = j then 2 else 1
  have hsym_pos : 1 ≤ sym := by dsimp only [sym]; split_ifs <;> omega
  by_cases h3j : i + 3 * j ≤ 100
  · simp only [ite_eq_left h3j]
    rw [sumNatIco_eq_finset_sum, show j + ((100 - i - j) / 2 + 1 - j) = (100 - i - j) / 2 + 1 by omega,
      Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
    calc ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), ∑ k ∈ Finset.Ico j ((100 - i - j) / 2 + 1), _
        = ∑ p₁ ∈ I_g i, ∑ k ∈ Finset.Ico j ((100 - i - j) / 2 + 1),
            ∑ p₂ ∈ (I_g j).filter (· < p₁), _ :=
          Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.Ico j ((100 - i - j) / 2 + 1),
            ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), _ :=
          Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.Ico j ((100 - i - j) / 2 + 1), _ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk14 : 14 ≤ k := hj14.trans (Finset.mem_Ico.mp hk).1
          have hk_le : k ≤ 100 := by have := (Finset.mem_Ico.mp hk).2; omega
          by_cases h2k : i + j + 2 * k ≤ 100
          · simp only [ite_eq_left h2k]
            set d2 := max k (100 - i - j - k - 3)
            have hd2_14 : 14 ≤ d2 := hk14.trans (le_max_left _ _)
            have hd2_100 : d2 ≤ 100 := max_le (by omega) (by omega)
            have hpt2 : ∀ p₁ ∈ I_g i, ∀ p₂ ∈ (I_g j).filter (· < p₁), ∀ q₁ ∈ I_g k,
                (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁))).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂)).card : ℝ) ≤
                  (1007 / 1000 : ℝ) * (100 / (d2 : ℝ)) * (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * (1 / (q₁ : ℝ)) * (x / Real.log x) := by
              intro p₁ hp1 p₂ hp2 q₁ hq1
              set U2 := ⌊x⌋₊ / (p₁ * p₂ * q₁)
              by_cases hemp : U2 < q₁
              · have h0 : (Finset.Icc 1 U2).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro q₂ hq2; have := (Finset.mem_Icc.mp hq2).2; omega
                rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
              · have hemp' : q₁ ≤ U2 := Nat.le_of_not_lt hemp
                have hp1_le : (p₁ : ℝ) ≤ x ^ (((i + 1 : ℕ) : ℝ) / 100) :=
                  (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2).trans (Nat.floor_le (by positivity))
                have hp2_le : (p₂ : ℝ) ≤ x ^ (((j + 1 : ℕ) : ℝ) / 100) :=
                  (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).2).trans (Nat.floor_le (by positivity))
                have hq1_le : (q₁ : ℝ) ≤ x ^ (((k + 1 : ℕ) : ℝ) / 100) :=
                  (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).2).trans (Nat.floor_le (by positivity))
                have hq1_gt : x ^ ((k : ℝ) / 100) - 1 < (q₁ : ℝ) := by
                  have h1 : (⌊x ^ ((k : ℝ) / 100)⌋₊ : ℝ) + 1 ≤ (q₁ : ℝ) := by
                    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).1
                  linarith only [h1, Nat.lt_floor_add_one (x ^ ((k : ℝ) / 100))]
                have hU2_ge : x ^ ((d2 : ℝ) / 100) / 2 ≤ (U2 : ℝ) := by
                  rcases max_cases k (100 - i - j - k - 3) with ⟨hd, _⟩ | ⟨hd, _⟩
                  · dsimp only [d2]; rw [hd]
                    have h2 : (2 : ℝ) ≤ x ^ ((k : ℝ) / 100) := by
                      rw [Real.rpow_def_of_pos hxpos]
                      have hkR : (14 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk14
                      exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans
                        (Real.exp_le_exp.mpr (by nlinarith))
                    have hle : (q₁ : ℝ) ≤ (U2 : ℝ) := by exact_mod_cast hemp'
                    linarith only [hq1_gt, h2, hle]
                  · dsimp only [d2]; rw [hd]
                    have hpos_p : (0 : ℝ) < (p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) := by
                      have h1 := (Finset.mem_filter.mp hp1).2.pos
                      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.pos
                      have h3 := (Finset.mem_filter.mp hq1).2.pos
                      positivity
                    have hprod_le : (p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) ≤ x ^ (((i + j + k + 3 : ℕ) : ℝ) / 100) := by
                      calc _ ≤ x ^ (((i + 1 : ℕ) : ℝ) / 100) * x ^ (((j + 1 : ℕ) : ℝ) / 100) * x ^ (((k + 1 : ℕ) : ℝ) / 100) :=
                            mul_le_mul (mul_le_mul hp1_le hp2_le (Nat.cast_nonneg _) (by positivity)) hq1_le (Nat.cast_nonneg _) (by positivity)
                        _ = _ := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
                    have hdiv_ge : x / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ)) - 2 ≤ (U2 : ℝ) := by
                      have h1 : (⌊x⌋₊ : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ)) - 1 < (U2 : ℝ) := by
                        have hq := Nat.div_add_mod ⌊x⌋₊ (p₁ * p₂ * q₁)
                        have hrem : ⌊x⌋₊ % (p₁ * p₂ * q₁) < p₁ * p₂ * q₁ := Nat.mod_lt _ (by
                          exact Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp hp1).2.pos
                            (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.pos) (Finset.mem_filter.mp hq1).2.pos)
                        have hlt1 : (⌊x⌋₊ : ℝ) < ((p₁ * p₂ * q₁ : ℕ) : ℝ) * ((U2 : ℝ) + 1) := by
                          have : ⌊x⌋₊ < (p₁ * p₂ * q₁) * (U2 + 1) := by dsimp only [U2]; nlinarith
                          exact_mod_cast this
                        push_cast at hlt1
                        rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos_p]; linarith only [hlt1]
                      have h2 : (x - 1) / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ)) ≤ (⌊x⌋₊ : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ)) :=
                        div_le_div_of_nonneg_right (by linarith only [Nat.lt_floor_add_one x]) hpos_p.le
                      have h3 : (1 : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ)) ≤ 1 := by
                        rw [div_le_one hpos_p]
                        have h1' : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp1).2.pos
                        have h2' : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.pos
                        have h3' : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq1).2.pos
                        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1' h2') h3'
                      linarith only [h1, h2, h3, (show (x - 1) / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ)) =
                        x / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ)) - 1 / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ)) by ring)]
                    have hx_div : x ^ (((100 - i - j - k - 3 : ℕ) : ℝ) / 100) ≤ x / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ)) := by
                      rw [le_div_iff₀ hpos_p]
                      calc _ ≤ x ^ (((100 - i - j - k - 3 : ℕ) : ℝ) / 100) * x ^ (((i + j + k + 3 : ℕ) : ℝ) / 100) :=
                            mul_le_mul_of_nonneg_left hprod_le (by positivity)
                        _ = x ^ (1 : ℝ) := by
                            rw [← Real.rpow_add hxpos]; congr 1
                            have hcast : ((100 - i - j - k - 3 : ℕ) : ℝ) + ((i + j + k + 3 : ℕ) : ℝ) = 100 := by
                              exact_mod_cast (show (100 - i - j - k - 3) + (i + j + k + 3) = 100 by omega)
                            linarith only [hcast]
                        _ = x := Real.rpow_one x
                    have h4 : (4 : ℝ) ≤ x ^ (((100 - i - j - k - 3 : ℕ) : ℝ) / 100) := by
                      rw [Real.rpow_def_of_pos hxpos]
                      have h14' : (14 : ℝ) ≤ ((100 - i - j - k - 3 : ℕ) : ℝ) := by
                        exact_mod_cast (show 14 ≤ 100 - i - j - k - 3 by omega)
                      exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (4 : ℝ) ≤ Real.exp 1000).trans
                        (Real.exp_le_exp.mpr (by nlinarith))
                    linarith only [hdiv_ge, hx_div, h4]
                have hsub : (Finset.Icc 1 U2).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂) ⊆ (Finset.Icc 1 U2).filter Nat.Prime :=
                  fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.1⟩
                have hU2_le : (U2 : ℝ) ≤ x / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ)) := by
                  have h1 := Nat.cast_div_le (m := ⌊x⌋₊) (n := p₁ * p₂ * q₁) (α := ℝ)
                  push_cast at h1; exact h1.trans (div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) (by positivity))
                calc (((Finset.Icc 1 U2).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂)).card : ℝ)
                    ≤ (((Finset.Icc 1 U2).filter Nat.Prime).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
                  _ ≤ (1007 / 1000 : ℝ) * (100 / (d2 : ℝ)) * ((U2 : ℝ) / Real.log x) :=
                      hpi_d U2 d2 hd2_14 hd2_100 (Nat.div_le_self _ _) hU2_ge
                  _ ≤ (1007 / 1000 : ℝ) * (100 / (d2 : ℝ)) * ((x / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ))) / Real.log x) :=
                      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hU2_le (by linarith)) (by positivity)
                  _ = _ := by ring
            have hden2_pos : 1 ≤ 8 * i * (i + 1) * j * (j + 1) * k * (k + 1) * d2 * sym :=
              Nat.succ_le_of_lt (by positivity)
            have hmk := hI_mert k hk14 hk_le
            calc ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), ∑ q₁ ∈ I_g k, _
                ≤ (1007 / 1000 : ℝ) * (100 / (d2 : ℝ)) * (x / Real.log x) *
                    (∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), (1 / ((p₁ : ℝ) * (p₂ : ℝ)))) *
                    (∑ q₁ ∈ I_g k, (1 / (q₁ : ℝ))) := by
                  refine (Finset.sum_le_sum fun p₁ hp1 => Finset.sum_le_sum fun p₂ hp2 =>
                    Finset.sum_le_sum fun q₁ hq1 => hpt2 p₁ hp1 p₂ hp2 q₁ hq1).trans_eq ?_
                  have hrew : ∀ p₁ p₂ q₁ : ℕ,
                      (1007 / 1000 : ℝ) * (100 / (d2 : ℝ)) * (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * (1 / (q₁ : ℝ)) * (x / Real.log x) =
                      ((1007 / 1000 : ℝ) * (100 / (d2 : ℝ)) * (x / Real.log x)) *
                        ((1 / ((p₁ : ℝ) * (p₂ : ℝ))) * (1 / (q₁ : ℝ))) := fun _ _ _ => by ring
                  simp_rw [hrew, ← Finset.mul_sum]
                  simp_rw [← Finset.sum_mul]
                  ring
              _ ≤ (1007 / 1000 : ℝ) * (100 / (d2 : ℝ)) * (x / Real.log x) *
                    ((1002 / 1000 : ℝ) ^ 2 * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1))) *
                      ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) * ((j : ℝ) + 1))) / (sym : ℝ)) *
                    ((1002 / 1000 : ℝ) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpair_mert (by positivity)) hmk
                    (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
              _ ≤ (((104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1) : ℕ) : ℝ) /
                    ((8 * i * (i + 1) * j * (j + 1) * k * (k + 1) * d2 * sym : ℕ) : ℝ) / 1000000) * (x / Real.log x) := by
                  have hconst : (1007 / 1000 : ℝ) * (1002 / 1000 : ℝ) ^ 3 ≤ 104 / 100 := by norm_num
                  have hL : (1007 / 1000 : ℝ) * (100 / (d2 : ℝ)) * (x / Real.log x) *
                        ((1002 / 1000 : ℝ) ^ 2 * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1))) *
                          ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) * ((j : ℝ) + 1))) / (sym : ℝ)) *
                        ((1002 / 1000 : ℝ) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)))) =
                      ((1007 / 1000 : ℝ) * (1002 / 1000 : ℝ) ^ 3) *
                        ((100 * (2 * (i : ℝ) + 1) * (2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 1)) /
                          (8 * (i : ℝ) * ((i : ℝ) + 1) * (j : ℝ) * ((j : ℝ) + 1) * (k : ℝ) * ((k : ℝ) + 1) * (d2 : ℝ) * (sym : ℝ)) *
                          (x / Real.log x)) := by simp only [div_eq_mul_inv, mul_inv]; ring
                  have hR : (((104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1) : ℕ) : ℝ) /
                        ((8 * i * (i + 1) * j * (j + 1) * k * (k + 1) * d2 * sym : ℕ) : ℝ) / 1000000) * (x / Real.log x) =
                      (104 / 100 : ℝ) *
                        ((100 * (2 * (i : ℝ) + 1) * (2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 1)) /
                          (8 * (i : ℝ) * ((i : ℝ) + 1) * (j : ℝ) * ((j : ℝ) + 1) * (k : ℝ) * ((k : ℝ) + 1) * (d2 : ℝ) * (sym : ℝ)) *
                          (x / Real.log x)) := by push_cast; ring
                  rw [hL, hR]; exact mul_le_mul_of_nonneg_right hconst (by positivity)
              _ ≤ _ := mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (div_le_ceilDivNat hden2_pos) (by norm_num)) (by positivity)
          · simp only [ite_eq_right h2k]; simp
  · simp only [ite_eq_right h3j]; simp

private lemma drop2_grid_T3_le {x : ℝ} (hxpos : (0 : ℝ) < x) (hlogx : (20000 : ℝ) ≤ Real.log x)
    (hI_mert : ∀ r : ℕ, 14 ≤ r → r ≤ 100 →
      (∑ p ∈ gridPrimeBand x r, (1 / (p : ℝ))) ≤ (1002 / 1000 : ℝ) * ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) * ((r : ℝ) + 1))))
    (hpi_d : ∀ (U d_int : ℕ), 14 ≤ d_int → d_int ≤ 100 → U ≤ ⌊x⌋₊ →
      x ^ ((d_int : ℝ) / 100) / 2 ≤ (U : ℝ) →
      (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) ≤
        (1007 / 1000 : ℝ) * (100 / (d_int : ℝ)) * ((U : ℝ) / Real.log x))
    {i j : ℕ} (hi14 : 14 ≤ i) (hi43 : i < 43) (hj14 : 14 ≤ j) (hji : j ≤ i)
    (hpair_mert : (∑ p₁ ∈ gridPrimeBand x i, ∑ p₂ ∈ (gridPrimeBand x j).filter (· < p₁), (1 / ((p₁ : ℝ) * (p₂ : ℝ)))) ≤
      (1002 / 1000 : ℝ) ^ 2 * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1))) *
        ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) * ((j : ℝ) + 1))) / ((if i = j then 2 else 1 : ℕ) : ℝ)) :
    (∑ p₁ ∈ gridPrimeBand x i, ∑ p₂ ∈ (gridPrimeBand x j).filter (· < p₁),
      if i + 4 * j ≤ 100 then
        ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1),
          ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1),
            if i + j + k + 2 * l ≤ 100 then
              ∑ q₁ ∈ gridPrimeBand x k, ∑ q₂ ∈ gridPrimeBand x l,
                (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂))).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).card : ℝ)
            else 0
      else 0) ≤
    (((if i + 4 * j ≤ 100 then
      sumNatIco j ((100 - i - j) / 3 + 1 - j) fun k =>
        sumNatIco k ((100 - i - j - k) / 2 + 1 - k) fun l =>
          if i + j + k + 2 * l ≤ 100 then
            ceilDivNat (104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1) * (2 * l + 1))
              (16 * i * (i + 1) * j * (j + 1) * k * (k + 1) * l * (l + 1) * max l (100 - i - j - k - l - 4) * (if i = j then 2 else 1))
          else 0
    else 0 : ℕ) : ℝ) / 1000000) * (x / Real.log x) := by
  set I_g := gridPrimeBand x
  set sym : ℕ := if i = j then 2 else 1
  have hsym_pos : 1 ≤ sym := by dsimp only [sym]; split_ifs <;> omega
  by_cases h4j : i + 4 * j ≤ 100
  · simp only [ite_eq_left h4j]
    rw [sumNatIco_eq_finset_sum, show j + ((100 - i - j) / 3 + 1 - j) = (100 - i - j) / 3 + 1 by omega]
    simp_rw [sumNatIco_eq_finset_sum]
    rw [Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
    have hswap3 : (∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁),
          ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1),
            ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1),
              if i + j + k + 2 * l ≤ 100 then
                ∑ q₁ ∈ I_g k, ∑ q₂ ∈ I_g l,
                  (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂))).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).card : ℝ)
              else 0) =
        ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1),
          ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1),
            ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁),
              if i + j + k + 2 * l ≤ 100 then
                ∑ q₁ ∈ I_g k, ∑ q₂ ∈ I_g l,
                  (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂))).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).card : ℝ)
              else 0 := by
      calc ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁),
            ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1),
              ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1), _
          = ∑ p₁ ∈ I_g i, ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1),
              ∑ p₂ ∈ (I_g j).filter (· < p₁), ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1), ∑ p₁ ∈ I_g i,
              ∑ p₂ ∈ (I_g j).filter (· < p₁), ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1), _ :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1), ∑ p₁ ∈ I_g i,
              ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1), ∑ p₂ ∈ (I_g j).filter (· < p₁), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1),
              ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1),
                ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap3]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk14 : 14 ≤ k := hj14.trans (Finset.mem_Ico.mp hk).1
    have hk_hi : k ≤ (100 - i - j) / 3 := by have := (Finset.mem_Ico.mp hk).2; omega
    have hk_le : k ≤ 100 := by omega
    rw [show k + ((100 - i - j - k) / 2 + 1 - k) = (100 - i - j - k) / 2 + 1 by omega,
      Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl => ?_
    have hl14 : 14 ≤ l := hk14.trans (Finset.mem_Ico.mp hl).1
    have hl_le : l ≤ 100 := by have := (Finset.mem_Ico.mp hl).2; omega
    by_cases h2l : i + j + k + 2 * l ≤ 100
    · simp only [ite_eq_left h2l]
      set d3 := max l (100 - i - j - k - l - 4)
      have hd3_14 : 14 ≤ d3 := hl14.trans (le_max_left _ _)
      have hd3_100 : d3 ≤ 100 := max_le (by omega) (by omega)
      have hpt3 : ∀ p₁ ∈ I_g i, ∀ p₂ ∈ (I_g j).filter (· < p₁), ∀ q₁ ∈ I_g k, ∀ q₂ ∈ I_g l,
          (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂))).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).card : ℝ) ≤
            (1007 / 1000 : ℝ) * (100 / (d3 : ℝ)) * (1 / ((p₁ : ℝ) * (p₂ : ℝ))) *
              (1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ)) * (x / Real.log x) := by
        intro p₁ hp1 p₂ hp2 q₁ hq1 q₂ hq2
        set U3 := ⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂)
        by_cases hemp : U3 < q₂
        · have h0 : (Finset.Icc 1 U3).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro q₃ hq3; have := (Finset.mem_Icc.mp hq3).2; omega
          rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
        · have hemp' : q₂ ≤ U3 := Nat.le_of_not_lt hemp
          have hp1_le : (p₁ : ℝ) ≤ x ^ (((i + 1 : ℕ) : ℝ) / 100) :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2).trans (Nat.floor_le (by positivity))
          have hp2_le : (p₂ : ℝ) ≤ x ^ (((j + 1 : ℕ) : ℝ) / 100) :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).2).trans (Nat.floor_le (by positivity))
          have hq1_le : (q₁ : ℝ) ≤ x ^ (((k + 1 : ℕ) : ℝ) / 100) :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).2).trans (Nat.floor_le (by positivity))
          have hq2_le : (q₂ : ℝ) ≤ x ^ (((l + 1 : ℕ) : ℝ) / 100) :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1).2).trans (Nat.floor_le (by positivity))
          have hq2_gt : x ^ ((l : ℝ) / 100) - 1 < (q₂ : ℝ) := by
            have h1 : (⌊x ^ ((l : ℝ) / 100)⌋₊ : ℝ) + 1 ≤ (q₂ : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1).1
            linarith only [h1, Nat.lt_floor_add_one (x ^ ((l : ℝ) / 100))]
          have hU3_ge : x ^ ((d3 : ℝ) / 100) / 2 ≤ (U3 : ℝ) := by
            rcases max_cases l (100 - i - j - k - l - 4) with ⟨hd, _⟩ | ⟨hd, _⟩
            · dsimp only [d3]; rw [hd]
              have h2 : (2 : ℝ) ≤ x ^ ((l : ℝ) / 100) := by
                rw [Real.rpow_def_of_pos hxpos]
                have hlR : (14 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl14
                exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans
                  (Real.exp_le_exp.mpr (by nlinarith))
              have hle : (q₂ : ℝ) ≤ (U3 : ℝ) := by exact_mod_cast hemp'
              linarith only [hq2_gt, h2, hle]
            · dsimp only [d3]; rw [hd]
              have hP_posN : 0 < p₁ * p₂ * q₁ * q₂ :=
                Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp hp1).2.pos
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.pos)
                  (Finset.mem_filter.mp hq1).2.pos) (Finset.mem_filter.mp hq2).2.pos
              have hpos_p : (0 : ℝ) < (p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by
                have : (0 : ℝ) < ((p₁ * p₂ * q₁ * q₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hP_posN
                push_cast at this; exact this
              have hprod_le : (p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) ≤ x ^ (((i + j + k + l + 4 : ℕ) : ℝ) / 100) := by
                calc _ ≤ x ^ (((i + 1 : ℕ) : ℝ) / 100) * x ^ (((j + 1 : ℕ) : ℝ) / 100) *
                      x ^ (((k + 1 : ℕ) : ℝ) / 100) * x ^ (((l + 1 : ℕ) : ℝ) / 100) :=
                      mul_le_mul (mul_le_mul (mul_le_mul hp1_le hp2_le (Nat.cast_nonneg _) (by positivity))
                        hq1_le (Nat.cast_nonneg _) (by positivity)) hq2_le (Nat.cast_nonneg _) (by positivity)
                  _ = _ := by
                      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
                      congr 1; push_cast; ring
              have hdiv_ge : x / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) - 2 ≤ (U3 : ℝ) := by
                have h1 : (⌊x⌋₊ : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) - 1 < (U3 : ℝ) := by
                  have hq := Nat.div_add_mod ⌊x⌋₊ (p₁ * p₂ * q₁ * q₂)
                  have hrem := Nat.mod_lt ⌊x⌋₊ hP_posN
                  have hlt1 : (⌊x⌋₊ : ℝ) < ((p₁ * p₂ * q₁ * q₂ : ℕ) : ℝ) * ((U3 : ℝ) + 1) := by
                    have : ⌊x⌋₊ < (p₁ * p₂ * q₁ * q₂) * (U3 + 1) := by dsimp only [U3]; nlinarith
                    exact_mod_cast this
                  push_cast at hlt1
                  rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos_p]; linarith only [hlt1]
                have h2 : (x - 1) / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ≤
                    (⌊x⌋₊ : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) :=
                  div_le_div_of_nonneg_right (by linarith only [Nat.lt_floor_add_one x]) hpos_p.le
                have h3 : (1 : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ≤ 1 := by
                  rw [div_le_one hpos_p]
                  have : (1 : ℝ) ≤ ((p₁ * p₂ * q₁ * q₂ : ℕ) : ℝ) := by exact_mod_cast hP_posN
                  push_cast at this; exact this
                linarith only [h1, h2, h3, (show (x - 1) / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) =
                  x / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) - 1 / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) by ring)]
              have hx_div : x ^ (((100 - i - j - k - l - 4 : ℕ) : ℝ) / 100) ≤
                  x / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) := by
                rw [le_div_iff₀ hpos_p]
                calc _ ≤ x ^ (((100 - i - j - k - l - 4 : ℕ) : ℝ) / 100) *
                      x ^ (((i + j + k + l + 4 : ℕ) : ℝ) / 100) :=
                      mul_le_mul_of_nonneg_left hprod_le (by positivity)
                  _ = x ^ (1 : ℝ) := by
                      rw [← Real.rpow_add hxpos]; congr 1
                      have hcast : ((100 - i - j - k - l - 4 : ℕ) : ℝ) + ((i + j + k + l + 4 : ℕ) : ℝ) = 100 := by
                        exact_mod_cast (show (100 - i - j - k - l - 4) + (i + j + k + l + 4) = 100 by omega)
                      linarith only [hcast]
                  _ = x := Real.rpow_one x
              have h4 : (4 : ℝ) ≤ x ^ (((100 - i - j - k - l - 4 : ℕ) : ℝ) / 100) := by
                rw [Real.rpow_def_of_pos hxpos]
                have h14' : (14 : ℝ) ≤ ((100 - i - j - k - l - 4 : ℕ) : ℝ) := by
                  exact_mod_cast (show 14 ≤ 100 - i - j - k - l - 4 by omega)
                exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (4 : ℝ) ≤ Real.exp 1000).trans
                  (Real.exp_le_exp.mpr (by nlinarith))
              linarith only [hdiv_ge, hx_div, h4]
          have hsub : (Finset.Icc 1 U3).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃) ⊆ (Finset.Icc 1 U3).filter Nat.Prime :=
            fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.1⟩
          have hU3_le : (U3 : ℝ) ≤ x / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) := by
            have h1 := Nat.cast_div_le (m := ⌊x⌋₊) (n := p₁ * p₂ * q₁ * q₂) (α := ℝ)
            push_cast at h1; exact h1.trans (div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) (by positivity))
          calc (((Finset.Icc 1 U3).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).card : ℝ)
              ≤ (((Finset.Icc 1 U3).filter Nat.Prime).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
            _ ≤ (1007 / 1000 : ℝ) * (100 / (d3 : ℝ)) * ((U3 : ℝ) / Real.log x) :=
                hpi_d U3 d3 hd3_14 hd3_100 (Nat.div_le_self _ _) hU3_ge
            _ ≤ (1007 / 1000 : ℝ) * (100 / (d3 : ℝ)) * ((x / ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ))) / Real.log x) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hU3_le (by linarith)) (by positivity)
            _ = _ := by ring
      have hden3_pos : 1 ≤ 16 * i * (i + 1) * j * (j + 1) * k * (k + 1) * l * (l + 1) * d3 * sym :=
        Nat.succ_le_of_lt (by positivity)
      have hmk := hI_mert k hk14 hk_le
      have hml := hI_mert l hl14 hl_le
      calc ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), ∑ q₁ ∈ I_g k, ∑ q₂ ∈ I_g l, _
          ≤ (1007 / 1000 : ℝ) * (100 / (d3 : ℝ)) * (x / Real.log x) *
              (∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), (1 / ((p₁ : ℝ) * (p₂ : ℝ)))) *
              (∑ q₁ ∈ I_g k, (1 / (q₁ : ℝ))) * (∑ q₂ ∈ I_g l, (1 / (q₂ : ℝ))) := by
            refine (Finset.sum_le_sum fun p₁ hp1 => Finset.sum_le_sum fun p₂ hp2 =>
              Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 =>
                hpt3 p₁ hp1 p₂ hp2 q₁ hq1 q₂ hq2).trans_eq ?_
            have hrew : ∀ p₁ p₂ q₁ q₂ : ℕ,
                (1007 / 1000 : ℝ) * (100 / (d3 : ℝ)) * (1 / ((p₁ : ℝ) * (p₂ : ℝ))) *
                  (1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ)) * (x / Real.log x) =
                ((1007 / 1000 : ℝ) * (100 / (d3 : ℝ)) * (x / Real.log x)) *
                  ((1 / ((p₁ : ℝ) * (p₂ : ℝ))) * ((1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ)))) :=
              fun _ _ _ _ => by ring
            simp_rw [hrew, ← Finset.mul_sum]
            simp_rw [← Finset.sum_mul]
            ring
        _ ≤ (1007 / 1000 : ℝ) * (100 / (d3 : ℝ)) * (x / Real.log x) *
              ((1002 / 1000 : ℝ) ^ 2 * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1))) *
                ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) * ((j : ℝ) + 1))) / (sym : ℝ)) *
              ((1002 / 1000 : ℝ) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)))) *
              ((1002 / 1000 : ℝ) * ((2 * (l : ℝ) + 1) / (2 * (l : ℝ) * ((l : ℝ) + 1)))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpair_mert (by positivity)) hmk
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hml
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ ≤ (((104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1) * (2 * l + 1) : ℕ) : ℝ) /
              ((16 * i * (i + 1) * j * (j + 1) * k * (k + 1) * l * (l + 1) * d3 * sym : ℕ) : ℝ) / 1000000) *
              (x / Real.log x) := by
            have hconst : (1007 / 1000 : ℝ) * (1002 / 1000 : ℝ) ^ 4 ≤ 104 / 100 := by norm_num
            have hL : (1007 / 1000 : ℝ) * (100 / (d3 : ℝ)) * (x / Real.log x) *
                  ((1002 / 1000 : ℝ) ^ 2 * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1))) *
                    ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) * ((j : ℝ) + 1))) / (sym : ℝ)) *
                  ((1002 / 1000 : ℝ) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)))) *
                  ((1002 / 1000 : ℝ) * ((2 * (l : ℝ) + 1) / (2 * (l : ℝ) * ((l : ℝ) + 1)))) =
                ((1007 / 1000 : ℝ) * (1002 / 1000 : ℝ) ^ 4) *
                  ((100 * (2 * (i : ℝ) + 1) * (2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 1) * (2 * (l : ℝ) + 1)) /
                    (16 * (i : ℝ) * ((i : ℝ) + 1) * (j : ℝ) * ((j : ℝ) + 1) * (k : ℝ) * ((k : ℝ) + 1) *
                      (l : ℝ) * ((l : ℝ) + 1) * (d3 : ℝ) * (sym : ℝ)) * (x / Real.log x)) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
            have hR : (((104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1) * (2 * l + 1) : ℕ) : ℝ) /
                  ((16 * i * (i + 1) * j * (j + 1) * k * (k + 1) * l * (l + 1) * d3 * sym : ℕ) : ℝ) / 1000000) *
                  (x / Real.log x) =
                (104 / 100 : ℝ) *
                  ((100 * (2 * (i : ℝ) + 1) * (2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 1) * (2 * (l : ℝ) + 1)) /
                    (16 * (i : ℝ) * ((i : ℝ) + 1) * (j : ℝ) * ((j : ℝ) + 1) * (k : ℝ) * ((k : ℝ) + 1) *
                      (l : ℝ) * ((l : ℝ) + 1) * (d3 : ℝ) * (sym : ℝ)) * (x / Real.log x)) := by push_cast; ring
            rw [hL, hR]; exact mul_le_mul_of_nonneg_right hconst (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (div_le_ceilDivNat hden3_pos) (by norm_num)) (by positivity)
    · simp only [ite_eq_right h2l]; simp
  · simp only [ite_eq_right h4j]; simp

/-- Uniform `D = 100` grid-box upper bound on all `1/2/3`-prime Drop-2 terms,
dominated by `(drop2GridNatSum / 10⁶) * (x / log x)`. -/
theorem drop2_grid_boxes_le :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let I_g := gridPrimeBand x
      (∑ i ∈ Finset.Ico 14 43, ∑ j ∈ Finset.Ico 14 (i + 1),
        if (7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400) then
          ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁),
            ((((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂))).filter (fun m => m.Prime ∧ p₂ ≤ m)).card : ℝ) +
              (if i + 3 * j ≤ 100 then
                ∑ k ∈ Finset.Ico j ((100 - i - j) / 2 + 1),
                  if i + j + 2 * k ≤ 100 then
                    ∑ q₁ ∈ I_g k, (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁))).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂)).card : ℝ)
                  else 0
              else 0) +
              (if i + 4 * j ≤ 100 then
                ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1),
                  ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1),
                    if i + j + k + 2 * l ≤ 100 then
                      ∑ q₁ ∈ I_g k, ∑ q₂ ∈ I_g l,
                        (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂))).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).card : ℝ)
                    else 0
              else 0))
        else 0) ≤ ((drop2GridNatSum : ℝ) / 1000000) * (x / Real.log x) := by
  obtain ⟨X_pi, hX_pi, hPI⟩ := pi_Icc_upper_logU
  obtain ⟨X_mg, hX_mg, hMG⟩ := mertens_grid_upper
  refine ⟨max (max X_pi X_mg) (Real.exp 20000), by
    have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h10 : (10000 : ℝ) ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (10000 : ℝ) ≤ (2.71 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
    exact (h10.trans (Real.exp_le_exp.mpr (by norm_num))).trans (le_max_right _ _), ?_⟩
  intro x hx
  dsimp only
  have hx_pi : X_pi ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx_mg : X_mg ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 20000 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : (1 : ℝ) ≤ x := by linarith only [Real.add_one_le_exp (20000 : ℝ), hxe]
  have hlogx : (20000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  set I_g := gridPrimeBand x
  have hI_mert : ∀ r : ℕ, 14 ≤ r → r ≤ 100 →
      (∑ p ∈ I_g r, (1 / (p : ℝ))) ≤ (1002 / 1000 : ℝ) * ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) * ((r : ℝ) + 1))) :=
    fun r hr14 hr100 => hMG x hx_mg r hr14 hr100
  have hpi_d : ∀ (U d_int : ℕ), 14 ≤ d_int → d_int ≤ 100 → U ≤ ⌊x⌋₊ →
      x ^ ((d_int : ℝ) / 100) / 2 ≤ (U : ℝ) →
      (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) ≤
        (1007 / 1000 : ℝ) * (100 / (d_int : ℝ)) * ((U : ℝ) / Real.log x) := by
      intro U d_int hd14 hd100 hUhi hUlo
      have hU10 : ⌊x ^ ((1 : ℝ) / 10)⌋₊ ≤ U := by
        have h1 : x ^ ((1 : ℝ) / 10) ≤ x ^ ((d_int : ℝ) / 100) / 2 := by
          rw [le_div_iff₀ (by norm_num), Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hxpos]
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have hdR : (14 : ℝ) ≤ (d_int : ℝ) := by exact_mod_cast hd14
          calc Real.exp (Real.log x * ((1 : ℝ) / 10)) * 2
              ≤ Real.exp (Real.log x * ((1 : ℝ) / 10)) * Real.exp 1 := mul_le_mul_of_nonneg_left h2e (Real.exp_pos _).le
            _ = Real.exp (Real.log x * ((1 : ℝ) / 10) + 1) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (Real.log x * ((d_int : ℝ) / 100)) := Real.exp_le_exp.mpr (by nlinarith)
        have h2 : (⌊x ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ≤ (U : ℝ) := (Nat.floor_le (by positivity)).trans (h1.trans hUlo)
        exact_mod_cast h2
      have hpi1 := hPI x hx_pi U hU10 hUhi
      have hUpos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le (by positivity) hUlo
      have hdpos : (0 : ℝ) < (d_int : ℝ) := by exact_mod_cast (show 0 < d_int by omega)
      have hlogU_ge : ((d_int : ℝ) / 100) * Real.log x * (999 / 1000 : ℝ) ≤ Real.log (U : ℝ) := by
        have h1 : Real.log (x ^ ((d_int : ℝ) / 100) / 2) ≤ Real.log (U : ℝ) := Real.log_le_log (by positivity) hUlo
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos] at h1
        have hdR : (14 : ℝ) ≤ (d_int : ℝ) := by exact_mod_cast hd14
        have h2 : (2800 : ℝ) ≤ ((d_int : ℝ) / 100) * Real.log x := by nlinarith only [hdR, hlogx]
        linarith only [h1, h2, Real.log_two_lt_d9]
      calc (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ)
          ≤ (1005 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) := hpi1
        _ ≤ (1005 / 1000 : ℝ) * (U : ℝ) / (((d_int : ℝ) / 100) * Real.log x * (999 / 1000 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlogU_ge
        _ = ((1005 / 999 : ℝ) * (100 / (d_int : ℝ))) * ((U : ℝ) / Real.log x) := by
            field_simp [hdpos.ne', (by linarith : Real.log x ≠ 0)]
        _ ≤ (1007 / 1000 : ℝ) * (100 / (d_int : ℝ)) * ((U : ℝ) / Real.log x) := by
            have h1 : (1005 / 999 : ℝ) ≤ 1007 / 1000 := by norm_num
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 100 / (d_int : ℝ)))
              (by positivity : 0 ≤ (U : ℝ) / Real.log x)
            linarith only [h2]
  -- Bound each `(i, j)` term by `(drop2BoxNat i j : ℝ) / 1000000 * (x / Real.log x)`!
  have hbox : ∀ i ∈ Finset.Ico 14 43, ∀ j ∈ Finset.Ico 14 (i + 1),
      (if (7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400) then
        ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁),
          ((((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂))).filter (fun m => m.Prime ∧ p₂ ≤ m)).card : ℝ) +
            (if i + 3 * j ≤ 100 then
              ∑ k ∈ Finset.Ico j ((100 - i - j) / 2 + 1),
                if i + j + 2 * k ≤ 100 then
                  ∑ q₁ ∈ I_g k, (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁))).filter (fun q₂ => q₂.Prime ∧ q₁ ≤ q₂)).card : ℝ)
                else 0
            else 0) +
            (if i + 4 * j ≤ 100 then
              ∑ k ∈ Finset.Ico j ((100 - i - j) / 3 + 1),
                ∑ l ∈ Finset.Ico k ((100 - i - j - k) / 2 + 1),
                  if i + j + k + 2 * l ≤ 100 then
                    ∑ q₁ ∈ I_g k, ∑ q₂ ∈ I_g l,
                      (((Finset.Icc 1 (⌊x⌋₊ / (p₁ * p₂ * q₁ * q₂))).filter (fun q₃ => q₃.Prime ∧ q₂ ≤ q₃)).card : ℝ)
                  else 0
            else 0))
      else 0) ≤ ((drop2BoxNat i j : ℝ) / 1000000) * (x / Real.log x) := by
    intro i hi j hj
    have hi14 : 14 ≤ i := (Finset.mem_Ico.mp hi).1
    have hi43 : i < 43 := (Finset.mem_Ico.mp hi).2
    have hj14 : 14 ≤ j := (Finset.mem_Ico.mp hj).1
    have hji : j ≤ i := by have := (Finset.mem_Ico.mp hj).2; omega
    unfold drop2BoxNat; dsimp only
    by_cases hcond : (7 * (i + j + 2) > 400 ∧ i + 2 * j ≤ 100) ∨ (7 * (i + j) ≤ 300 ∧ 7 * (i + 2 * j + 3) > 400)
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      set sym : ℕ := if i = j then 2 else 1
      have hsym_pos : 1 ≤ sym := by dsimp only [sym]; split_ifs <;> omega
      -- Core pair-sum bound: `∑_{p₁ ∈ I_g i} ∑_{p₂ ∈ I_g j, p₂ < p₁} (1 / (p₁ * p₂)) ≤ (1002/1000)^2 * L(i) * L(j) / sym`!
      have hpair_mert : (∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), (1 / ((p₁ : ℝ) * (p₂ : ℝ)))) ≤
          (1002 / 1000 : ℝ) ^ 2 * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1))) *
            ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) * ((j : ℝ) + 1))) / (sym : ℝ) := by
        have h1 := hI_mert i hi14 (by omega)
        have h2 := hI_mert j hj14 (by omega)
        by_cases hij : i = j
        · subst hij
          have hsym2 : (sym : ℝ) = 2 := by dsimp only [sym]; simp
          rw [hsym2]
          have hlt_le := sum_lt_pairs_le_half_sq (S := I_g i) (f := fun p => 1 / (p : ℝ)) (fun _ _ => by positivity)
          have hrew : (∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g i).filter (· < p₁), (1 / ((p₁ : ℝ) * (p₂ : ℝ)))) =
              ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g i).filter (· < p₁), (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [hrew]
          refine hlt_le.trans ?_
          have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h1 2
          calc (1 / 2 : ℝ) * (∑ p ∈ I_g i, (1 / (p : ℝ))) ^ 2
              ≤ (1 / 2 : ℝ) * ((1002 / 1000 : ℝ) * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1)))) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ = _ := by ring
        · have hsym1 : (sym : ℝ) = 1 := by dsimp only [sym]; simp [hij]
          rw [hsym1, div_one]
          calc ∑ p₁ ∈ I_g i, ∑ p₂ ∈ (I_g j).filter (· < p₁), (1 / ((p₁ : ℝ) * (p₂ : ℝ)))
              ≤ ∑ p₁ ∈ I_g i, ∑ p₂ ∈ I_g j, (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) :=
                Finset.sum_le_sum fun p₁ _ => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => by positivity).trans_eq (Finset.sum_congr rfl fun _ _ => by ring)
            _ = (∑ p₁ ∈ I_g i, (1 / (p₁ : ℝ))) * (∑ p₂ ∈ I_g j, (1 / (p₂ : ℝ))) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            _ ≤ ((1002 / 1000 : ℝ) * ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1)))) *
                ((1002 / 1000 : ℝ) * ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) * ((j : ℝ) + 1)))) :=
                mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            _ = _ := by ring
      -- Split `∑ p₁, ∑ p₂, (A1 + A2 + A3)` into three sums and bound each by `t1, t2, t3`!
      simp_rw [Finset.sum_add_distrib]
      have hT1 := drop2_grid_T1_le hxpos hlogx hpi_d hi14 hi43 hj14 hji hpair_mert
      have hT2 := drop2_grid_T2_le hxpos hlogx hI_mert hpi_d hi14 hi43 hj14 hji hpair_mert
      have hT3 := drop2_grid_T3_le hxpos hlogx hI_mert hpi_d hi14 hi43 hj14 hji hpair_mert
      simp only [Nat.cast_add]
      have hsum_div : ((ceilDivNat (104000000 * (2 * i + 1) * (2 * j + 1))
            (4 * i * (i + 1) * j * (j + 1) * max j (100 - i - j - 2) * sym) : ℝ) +
          ((if i + 3 * j ≤ 100 then
            sumNatIco j ((100 - i - j) / 2 + 1 - j) fun k =>
              if i + j + 2 * k ≤ 100 then
                ceilDivNat (104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1))
                  (8 * i * (i + 1) * j * (j + 1) * k * (k + 1) * max k (100 - i - j - k - 3) * sym)
              else 0
          else 0 : ℕ) : ℝ) +
          ((if i + 4 * j ≤ 100 then
            sumNatIco j ((100 - i - j) / 3 + 1 - j) fun k =>
              sumNatIco k ((100 - i - j - k) / 2 + 1 - k) fun l =>
                if i + j + k + 2 * l ≤ 100 then
                  ceilDivNat (104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1) * (2 * l + 1))
                    (16 * i * (i + 1) * j * (j + 1) * k * (k + 1) * l * (l + 1) * max l (100 - i - j - k - l - 4) * sym)
                else 0
          else 0 : ℕ) : ℝ)) / 1000000 * (x / Real.log x) =
          ((ceilDivNat (104000000 * (2 * i + 1) * (2 * j + 1))
            (4 * i * (i + 1) * j * (j + 1) * max j (100 - i - j - 2) * sym) : ℝ) / 1000000) * (x / Real.log x) +
          (((if i + 3 * j ≤ 100 then
            sumNatIco j ((100 - i - j) / 2 + 1 - j) fun k =>
              if i + j + 2 * k ≤ 100 then
                ceilDivNat (104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1))
                  (8 * i * (i + 1) * j * (j + 1) * k * (k + 1) * max k (100 - i - j - k - 3) * sym)
              else 0
          else 0 : ℕ) : ℝ) / 1000000) * (x / Real.log x) +
          (((if i + 4 * j ≤ 100 then
            sumNatIco j ((100 - i - j) / 3 + 1 - j) fun k =>
              sumNatIco k ((100 - i - j - k) / 2 + 1 - k) fun l =>
                if i + j + k + 2 * l ≤ 100 then
                  ceilDivNat (104000000 * (2 * i + 1) * (2 * j + 1) * (2 * k + 1) * (2 * l + 1))
                    (16 * i * (i + 1) * j * (j + 1) * k * (k + 1) * l * (l + 1) * max l (100 - i - j - k - l - 4) * sym)
                else 0
          else 0 : ℕ) : ℝ) / 1000000) * (x / Real.log x) := by ring
      linarith only [hT1, hT2, hT3, hsum_div]
    · rw [ite_eq_right hcond, ite_eq_right hcond]; simp
  unfold drop2GridNatSum
  rw [sumNatIco_eq_finset_sum]
  simp_rw [sumNatIco_eq_finset_sum]
  have h43 : 14 + 29 = 43 := by norm_num
  rw [h43, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi14 : 14 ≤ i := (Finset.mem_Ico.mp hi).1
  rw [show 14 + (i + 1 - 14) = i + 1 by omega, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => hbox i hi j hj

end
end MaynardPascadi.Part1Harman
