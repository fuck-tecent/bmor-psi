import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit34
import Conjectures.Erdos.P408.Unit35
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit41
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit48
import Conjectures.Erdos.P408.Unit49
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit50
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit52
import Conjectures.Erdos.P408.Unit53
import Conjectures.Erdos.P408.Unit54
import Conjectures.Erdos.P408.Unit55
import Conjectures.Erdos.P408.Unit56
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
private theorem memoryDampDefect_mem_Icc {q: ℝ} (hq: 0 < q) (hq₁: q < 1) (N j: ℕ) :
    0 ≤ dampDefect q N j ∧ dampDefect q N j ≤ 1 := by
  have hs : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq₁.le
  unfold dampDefect
  split_ifs <;> constructor <;> linarith [Real.sqrt_nonneg q]
private theorem baseline_mem_Icc {q: ℝ} (hq: 0 < q) (hq₁: q < 1) {N p: ℕ} (hp: N < p) :
    0 ≤ baseline q N p ∧ baseline q N p ≤ 1 := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hsum₀ : 0 ≤ ∑ j ∈ range (N + 1), dampDefect q N j :=
    sum_nonneg fun j _ => (memoryDampDefect_mem_Icc hq hq₁ N j).1
  have hsum₁ : ∑ j ∈ range (N + 1), dampDefect q N j ≤ (p : ℝ) + 1 :=
    calc ∑ j ∈ range (N + 1), dampDefect q N j ≤ ∑ _j ∈ range (N + 1), (1 : ℝ) :=
          sum_le_sum fun j _ => (memoryDampDefect_mem_Icc hq hq₁ N j).2
      _ = (N : ℝ) + 1 := by simp
      _ ≤ (p : ℝ) + 1 := by gcongr
  have h₀ : 0 ≤ ((p : ℝ) + 1)⁻¹ * ∑ j ∈ range (N + 1), dampDefect q N j := by positivity
  have h₁ : ((p : ℝ) + 1)⁻¹ * ∑ j ∈ range (N + 1), dampDefect q N j ≤ 1 := by
    rw [inv_mul_le_iff₀ hp1, mul_one]
    exact hsum₁
  unfold baseline
  constructor <;> linarith
theorem two_le_rpow_half_of_four_le {L: ℝ} (hL: 4 ≤ L) :
    2 ≤ L ^ (1 / 2 : ℝ) ∧ 2 * L ^ (1 / 2 : ℝ) ≤ L := by
  set s := L ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hss : s * s = L := by
    rw [hs, ← Real.rpow_add (by linarith)]
    norm_num
  have hs2 : 2 ≤ s := by
    by_contra h
    push Not at h
    have : s * s < 2 * 2 := mul_lt_mul'' h h hs0 hs0
    linarith
  refine ⟨hs2, ?_⟩
  calc 2 * s ≤ s * s := mul_le_mul_of_nonneg_right hs2 hs0
    _ = L := hss
theorem two_mul_momentPower_bounds {x: ℝ} (hL: 0 < Real.log x) :
    2 ≤ ((2 * momentPower x : ℕ) : ℝ) ∧
      ((2 * momentPower x : ℕ) : ℝ) ≤ Real.log x ^ (1 / 2 : ℝ) + 2 := by
  have hpos : 0 < Real.log x ^ (1 / 2 : ℝ) / 2 := by positivity
  have hR : 1 ≤ momentPower x := Nat.ceil_pos.2 hpos
  have hR' : (momentPower x : ℝ) < Real.log x ^ (1 / 2 : ℝ) / 2 + 1 :=
    Nat.ceil_lt_add_one hpos.le
  push_cast
  constructor
  · have : (1 : ℝ) ≤ momentPower x := by exact_mod_cast hR
    linarith
  · linarith
private theorem two_mul_rpow_add_exp_le {E L n: ℝ} (hE: 0 < E) (hL: 8 * E + 16 ≤ L)
    (hn₂ : 2 ≤ n) (hn : n ≤ L ^ (1 / 2 : ℝ) + 2) :
    2 * L ^ (-((E + 2) * n)) + Real.exp (-(L ^ 2 / 2)) ≤ L ^ (-((E + 1) * n)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hs2, hsL⟩ := two_le_rpow_half_of_four_le (show 4 ≤ L by linarith)
  set a := L ^ (-((E + 1) * n)) with ha
  have hLn : L ^ (-n) ≤ 1 / 4 :=
    calc L ^ (-n) ≤ L ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = 1 / (L * L) := by
          rw [Real.rpow_neg hL0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          ring
      _ ≤ 1 / 4 := by
          gcongr
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ ≤ L * L := mul_le_mul (by linarith) (by linarith) (by norm_num) hL0.le
  have h₁ : 2 * L ^ (-((E + 2) * n)) ≤ a / 2 := by
    have hsplit : L ^ (-((E + 2) * n)) = a * L ^ (-n) := by
      rw [ha, ← Real.rpow_add hL0]
      ring_nf
    rw [hsplit]
    have ha0 : 0 ≤ a := by positivity
    calc 2 * (a * L ^ (-n)) ≤ 2 * (a * (1 / 4)) := by gcongr
      _ = a / 2 := by ring
  have hlog : Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div hL0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    linarith
  have hn' : n ≤ 2 * L ^ (1 / 2 : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hprod : (E + 1) * n * Real.log L ≤ 4 * (E + 1) * L :=
    calc (E + 1) * n * Real.log L ≤ (E + 1) * (2 * L ^ (1 / 2 : ℝ)) * (2 * L ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = 4 * (E + 1) * (L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) := by ring
      _ = 4 * (E + 1) * L := by
          rw [← Real.rpow_add hL0]
          norm_num
  have hquad : 4 * (E + 1) * L + L ≤ L ^ 2 / 2 := by
    have : 4 * (E + 1) + 1 ≤ L / 2 := by linarith
    calc 4 * (E + 1) * L + L = (4 * (E + 1) + 1) * L := by ring
      _ ≤ L / 2 * L := mul_le_mul_of_nonneg_right this hL0.le
      _ = L ^ 2 / 2 := by ring
  have h₂ : Real.exp (-(L ^ 2 / 2)) ≤ a / 2 := by
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have : a / 2 = Real.exp (Real.log L * (-((E + 1) * n)) - Real.log 2) := by
      rw [ha, Real.rpow_def_of_pos hL0, Real.exp_sub, Real.exp_log two_pos]
    rw [this]
    exact Real.exp_le_exp.2 (by linarith)
  linarith
theorem eventually_norm_lineAverage_le {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q)
    (hq₁ : q < 1) (hC : 0 < C) (hD : 0 < Dstar) (hCX : 1 ≤ CX) (halo : 1 / 10 < alo)
    (hahi : ahi < 1 / 5) (hK : bandThreshold Dstar C ≤ K) (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
        ‖lineAverage x d fun ℓ =>
            rootMoment q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r ℓ‖ ≤
          Real.log x ^ (-((momentPrec Dstar C + 1) * (2 * momentPower x : ℕ))) := by
  have hE : 0 < momentPrec Dstar C := by
    unfold momentPrec squarePrec
    linarith
  filter_upwards [eventually_distinctSum_truncation (CX := CX) (g := g) hq hq₁ hC hD halo
      hahi hK,
    eventually_norm_distinctSum_le hq hq₁ hC hD hCX halo hahi hK hg,
    eventually_band_disjoint hg, eventually_rpow_lt_of_mem_band (by linarith : 0 < alo) 1,
    eventually_harmonicMass_band halo.le,
    Real.tendsto_log_atTop.eventually_ge_atTop (8 * momentPrec Dstar C + 16)]
    with x htrunc hsum hdisj hbig hV hL d hd j k u v r hu₁ hu₂ hv₁ hv₂ hr₀ hr₁
  set L := Real.log x
  obtain ⟨hn₂, hn⟩ := two_mul_momentPower_bounds (show 0 < L by linarith)
  by_cases h₀ : ((1 : ℤ), (0 : ℤ)) ∈ rootPositions ((2 : ℝ) ^ k * 2 ^ j * d.Hm) d.Hn u v r
  swap
  · simp only [rootMoment, h₀, dite_false, lineAverage, sum_const_zero, mul_zero, norm_zero]
    exact Real.rpow_nonneg (by linarith) _
  have hdisj' : ∀ i i', i ≠ i' → Disjoint (band x (d.a i)) (band x (d.a i')) := by
    intro i i' hi
    rcases lt_or_gt_of_ne hi with h | h
    · exact hdisj _ _ (hd.gap i i' h)
    · exact (hdisj _ _ (hd.gap i' i h)).symm
  have hbig' : ∀ p ∈ bandPrimes x d, 2 * momentPower x < p := by
    intro p hp
    obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
    have hLp := hbig (d.a i) (hd.window i).1 p hpi
    rw [Real.rpow_one] at hLp
    have hsL := (two_le_rpow_half_of_four_le (show 4 ≤ L by linarith)).2
    exact_mod_cast (show ((2 * momentPower x : ℕ) : ℝ) < p by linarith)
  have hV' : ∀ i, 0 < harmonicMass (band x (d.a i)) := fun i =>
    lt_of_lt_of_le (by norm_num) (hV (d.a i) (hd.window i).1).1
  have hR : 0 < momentPower x := by
    have : 2 ≤ 2 * momentPower x := by exact_mod_cast hn₂
    omega
  rw [lineAverage_rootMoment_eq_chain q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r hq hR hdisj'
    hbig' hV']
  have hb : ‖∏ p ∈ bandPrimes x d, (baseline q (2 * momentPower x) p : ℂ)‖ ≤ 1 := by
    rw [norm_prod]
    refine prod_le_one₀ (fun p _ => norm_nonneg _) fun p hp => ?_
    obtain ⟨hb₀, hb₁⟩ := baseline_mem_Icc hq hq₁ (hbig' p hp)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb₀]
    exact hb₁
  have hS := hsum d hd j k u v r hu₁ hu₂ hv₁ hv₂ hr₀ hr₁
  have hT := htrunc d hd j k u v r hu₁ hu₂ hv₁ hv₂ hr₀ hr₁
  have hfin := two_mul_rpow_add_exp_le hE hL hn₂ hn
  calc ‖(∏ p ∈ bandPrimes x d, (baseline q (2 * momentPower x) p : ℂ)) *
        distinctSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r (memCap x d)
          (2 * momentPower x)‖
      ≤ 1 * ‖distinctSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r (memCap x d)
          (2 * momentPower x)‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ ≤ Real.exp (-(L ^ 2 / 2)) + 2 * L ^ (-((momentPrec Dstar C + 2) *
          (2 * momentPower x : ℕ))) := by
        rw [one_mul]
        have := norm_sub_norm_le
          (distinctSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r (memCap x d)
            (2 * momentPower x))
          (distinctSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r (truncCap x)
            (2 * momentPower x))
        linarith
    _ ≤ L ^ (-((momentPrec Dstar C + 1) * (2 * momentPower x : ℕ))) := by linarith
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
open scoped Matrix
variable {K: ℕ}
def rootSquare (U V: ℝ): Finset (ℤ × ℤ) :=
  Icc (-(rootBound U V : ℤ)) (rootBound U V) ×ˢ Icc (-(rootBound U V : ℤ)) (rootBound U V)
def squareModel (d: Data K) (Y d₀: ℝ): PosModel where
  Pos := ↥(rootSquare (d₀ * Y * d.Hm) d.Hn)
  det z z' := z.1.1 * z'.1.2 - z.1.2 * z'.1.1
  FirstDvd _ _ := True
  ratio _ := 0
abbrev Conf (x: ℝ) (d: Data K) (Y d₀: ℝ) :=
  Fin (2 * momentPower x + 1) → (squareModel d Y d₀).State x d
def confKernel (A₀ x: ℝ) (d: Data K) (Y d₀: ℝ) :
    Matrix ((squareModel d Y d₀).State x d) ((squareModel d Y d₀).State x d) ℂ :=
  (squareModel d Y d₀).symOp x d * (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ *
    (squareModel d Y d₀).symOp x d
def confCoeff (A₀ x: ℝ) (d: Data K) (Y d₀: ℝ) (ω: Conf x d Y d₀): ℂ :=
  (stateMass x d : ℂ) *
    (if (ω 0).1.1.1 = (1, 0) ∧ (ω (Fin.last _)).1.1.1 = (1, 0) then 1 else 0) *
    ∏ j : Fin (2 * momentPower x), confKernel A₀ x d Y d₀ (ω j.castSucc) (ω j.succ)
def rootRatioAt (r: ℝ) (z: ℤ × ℤ): ℝ := tau r (complement z) / tau r z
open scoped Classical in
def visitInd (x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (s: (squareModel d Y d₀).State x d): ℝ :=
  if s.1.1.1 ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r ∧
      GoodFirst Y d₀ (rootRatioAt r s.1.1.1) s.1.2 ∧
      GoodSecond x d d₀ (rootRatioAt r s.1.1.1) s.1.2 then 1
  else 0
def confInd (x: ℝ) (d: Data K) (Y d₀: ℝ) (ω: Conf x d Y d₀) (u v r: ℝ): ℝ :=
  ∏ j, visitInd x d Y d₀ u v r (ω j)
def confLines {x: ℝ} {d: Data K} {Y d₀: ℝ} (p: ℕ) (ω: Conf x d Y d₀) (j: ℕ): ℕ :=
  if h : j < 2 * momentPower x + 1 then lineOf p (ω ⟨j, h⟩).1.1.1 else 0
def confLineFactor {x: ℝ} {d: Data K} {Y d₀: ℝ} (q: ℝ) (p: ℕ) (ω: Conf x d Y d₀)
    (l : ℕ) : ℝ :=
  (∏ j ∈ activeSet p ω, if l = confLines p ω j then 1 else 0) *
    ∏ j ∈ (range (2 * momentPower x + 1)).filter (· ∉ activeSet p ω),
      (1 - dampDefect q (2 * momentPower x) j * if l = confLines p ω j then 1 else 0)
def confActive {x: ℝ} {d: Data K} {Y d₀: ℝ} (ω: Conf x d Y d₀): Finset ℕ :=
  univ.biUnion fun j => univ.biUnion fun i => univ.image fun h => (ω j).1.2 i h
def ConfLive {x: ℝ} {d: Data K} {Y d₀: ℝ} (ω: Conf x d Y d₀): Prop :=
  ∃ u v r : ℝ, d₀ * Y * d.Hm ≤ u ∧ u ≤ 16 * (d₀ * Y * d.Hm) ∧ d.Hn ≤ v ∧ v ≤ 2 * d.Hn ∧
    0 ≤ r ∧ r ≤ 1 ∧ confInd x d Y d₀ ω u v r ≠ 0
theorem visitInd_mem_Icc (x: ℝ) (d: Data K) (Y d₀ u v r: ℝ)
    (s : (squareModel d Y d₀).State x d) :
    0 ≤ visitInd x d Y d₀ u v r s ∧ visitInd x d Y d₀ u v r s ≤ 1 := by
  unfold visitInd
  split_ifs <;> norm_num
theorem confInd_mem_Icc (x: ℝ) (d: Data K) (Y d₀: ℝ) (ω: Conf x d Y d₀) (u v r: ℝ) :
    0 ≤ confInd x d Y d₀ ω u v r ∧ confInd x d Y d₀ ω u v r ≤ 1 :=
  ⟨prod_nonneg fun j _ => (visitInd_mem_Icc x d Y d₀ u v r (ω j)).1,
    prod_le_one₀ (fun j _ => (visitInd_mem_Icc x d Y d₀ u v r (ω j)).1)
      fun j _ => (visitInd_mem_Icc x d Y d₀ u v r (ω j)).2⟩
theorem dampDefect_mem_Icc {q: ℝ} (hq: 0 < q) (hq₁: q < 1) (N j: ℕ) :
    0 ≤ dampDefect q N j ∧ dampDefect q N j ≤ 1 := by
  unfold dampDefect
  have h₁ : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq₁.le
  have h₀ : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  split_ifs <;> constructor <;> linarith
theorem confLineFactor_mem_Icc {q: ℝ} (hq: 0 < q) (hq₁: q < 1) {x: ℝ} {d: Data K}
    {Y d₀ : ℝ} (p : ℕ) (ω : Conf x d Y d₀) (l : ℕ) :
    0 ≤ confLineFactor q p ω l ∧ confLineFactor q p ω l ≤ 1 := by
  have hind : ∀ j, (0 : ℝ) ≤ (if l = confLines p ω j then 1 else 0) ∧
      (if l = confLines p ω j then (1 : ℝ) else 0) ≤ 1 := fun j => by
    split_ifs <;> norm_num
  have hfac : ∀ j, 0 ≤ 1 - dampDefect q (2 * momentPower x) j *
        (if l = confLines p ω j then (1 : ℝ) else 0) ∧
      1 - dampDefect q (2 * momentPower x) j *
        (if l = confLines p ω j then (1 : ℝ) else 0) ≤ 1 := fun j => by
    obtain ⟨h₀, h₁⟩ := dampDefect_mem_Icc hq hq₁ (2 * momentPower x) j
    obtain ⟨i₀, i₁⟩ := hind j
    constructor <;> nlinarith
  unfold confLineFactor
  have hA := prod_le_one₀ (s := activeSet p ω) (fun j _ => (hind j).1) fun j _ => (hind j).2
  have hB := prod_le_one₀ (s := (range (2 * momentPower x + 1)).filter (· ∉ activeSet p ω))
    (fun j _ => (hfac j).1) fun j _ => (hfac j).2
  have hB₀ := prod_nonneg (s := (range (2 * momentPower x + 1)).filter (· ∉ activeSet p ω))
    fun j _ => (hfac j).1
  refine ⟨mul_nonneg (prod_nonneg fun j _ => (hind j).1) hB₀,
    (mul_le_mul_of_nonneg_right hA hB₀).trans (by rw [one_mul]; exact hB)⟩
section Square
variable {d: Data K} {Y d₀ u v r x: ℝ}
theorem rootPositions_subset_rootSquare (U V u v r: ℝ) :
    rootPositions U V u v r ⊆ rootSquare U V :=
  filter_subset _ _
def toSquare (s: (freeRootModel d Y d₀ u v r).State x d): (squareModel d Y d₀).State x d :=
  ⟨(⟨s.1.1.1, rootPositions_subset_rootSquare _ _ u v r s.1.1.2⟩, s.1.2), by
    classical
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, (mem_product.1 (mem_filter.1 s.2).1).2⟩,
      fun _ _ => trivial⟩⟩
theorem toSquare_injective :
    Function.Injective (toSquare (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x)) := fun _ _ h =>
  Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun t => t.1.1.1) h))
    (congrArg (fun t => t.1.2) h))
theorem mem_range_toSquare_iff (t: (squareModel d Y d₀).State x d) :
    t ∈ Set.range (toSquare (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x)) ↔ t.1.1.1 ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r := by
  classical
  constructor
  · rintro ⟨s, rfl⟩
    exact s.1.1.2
  · intro ht
    exact ⟨⟨(⟨t.1.1.1, ht⟩, t.1.2), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _,
      (mem_product.1 (mem_filter.1 t.2).1).2⟩, fun _ _ => trivial⟩⟩, rfl⟩
open scoped Classical in
def rootPosInd (u v r: ℝ) (t: (squareModel d Y d₀).State x d): ℂ :=
  if t.1.1.1 ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r then 1 else 0
theorem symOp_mul_rootPosInd :
    (squareModel d Y d₀).symOp x d * Matrix.diagonal (rootPosInd u v r) =
      Matrix.diagonal (rootPosInd u v r) * (squareModel d Y d₀).symOp x d := by
  classical
  ext t t'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : t.1.1 = t'.1.1 ∧
      ∃ σ : Fin K → Equiv.Perm (Fin (padCount x + 1)), ∀ i, t'.1.2 i = t.1.2 i ∘ σ i
  · have hw : rootPosInd u v r t' = rootPosInd u v r t := by
      simp only [rootPosInd, h.1]
    rw [hw, mul_comm]
  · simp only [PosModel.symOp, h, ite_false, zero_mul, mul_zero]
theorem symOp_toSquare (s s' : (freeRootModel d Y d₀ u v r).State x d) :
    (freeRootModel d Y d₀ u v r).symOp x d s s' =
      (squareModel d Y d₀).symOp x d (toSquare s) (toSquare s') := by
  refine if_congr (and_congr ⟨fun h => Subtype.ext ?_, fun h => Subtype.ext ?_⟩ Iff.rfl) rfl rfl
  · have h' := Subtype.ext_iff.1 h
    exact h'
  · have h' := Subtype.ext_iff.1 h
    exact h'
theorem rowOp_toSquare (A₀: ℝ) (s s' : (freeRootModel d Y d₀ u v r).State x d) :
    (freeRootModel d Y d₀ u v r).rowOp 1 A₀ x d Y d₀ s s' =
      (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ (toSquare s) (toSquare s') :=
  rfl
theorem goodOp_eq_diagonal_visitInd :
    (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ =
      Matrix.diagonal fun s => (visitInd x d Y d₀ u v r (toSquare s) : ℂ) := by
  classical
  refine congrArg Matrix.diagonal (funext fun s => ?_)
  have hmem : (toSquare s).1.1.1 ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r := s.1.1.2
  simp only [visitInd, hmem, true_and, apply_ite (fun t : ℝ => (t : ℂ)), Complex.ofReal_one,
    Complex.ofReal_zero]
  exact if_congr Iff.rfl rfl rfl
theorem freeRootModel_edgeOp_eq (A₀: ℝ) (s s' : (freeRootModel d Y d₀ u v r).State x d) :
    (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ s s' =
      (visitInd x d Y d₀ u v r (toSquare s) : ℂ) *
        confKernel A₀ x d Y d₀ (toSquare s) (toSquare s') *
        (visitInd x d Y d₀ u v r (toSquare s') : ℂ) := by
  classical
  have hι := toSquare_injective (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
    (x := x)
  have hv : ∀ s : (freeRootModel d Y d₀ u v r).State x d, rootPosInd u v r (toSquare s) = 1 :=
    fun s => ite_eq_left s.1.1.2
  have hv₀ : ∀ t ∉ Set.range (toSquare (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x)), rootPosInd u v r t = 0 := fun t ht =>
    ite_eq_right (mt (mem_range_toSquare_iff t).2 ht)
  have h₁ := mul_apply_eq_restrict hι hv hv₀ symOp_toSquare (rowOp_toSquare A₀)
  have h₂ := mul_apply_eq_restrict hι hv hv₀ h₁ symOp_toSquare
  have hk : (squareModel d Y d₀).symOp x d * Matrix.diagonal (rootPosInd u v r) *
      (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ * Matrix.diagonal (rootPosInd u v r) *
      (squareModel d Y d₀).symOp x d =
      Matrix.diagonal (rootPosInd u v r) * confKernel A₀ x d Y d₀ *
        Matrix.diagonal (rootPosInd u v r) := by
    rw [confKernel, symOp_mul_rootPosInd]
    simp only [mul_assoc]
    rw [← symOp_mul_rootPosInd]
  have he : (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ =
      (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ *
        ((freeRootModel d Y d₀ u v r).symOp x d *
          (freeRootModel d Y d₀ u v r).rowOp 1 A₀ x d Y d₀ *
          (freeRootModel d Y d₀ u v r).symOp x d) *
        (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ := by
    simp only [PosModel.edgeOp, mul_assoc]
  rw [he, goodOp_eq_diagonal_visitInd, Matrix.mul_diagonal, Matrix.diagonal_mul, h₂, hk,
    Matrix.mul_diagonal, Matrix.diagonal_mul, hv, hv, one_mul, mul_one]
theorem visitInd_eq_zero_of_ne_one {t: (squareModel d Y d₀).State x d}
    (ht : visitInd x d Y d₀ u v r t ≠ 1) : visitInd x d Y d₀ u v r t = 0 := by
  unfold visitInd at ht ⊢
  split_ifs at ht ⊢ with h
  · exact (ht rfl).elim
  · rfl
theorem pathWeight_eq_prod_confKernel {A₀: ℝ} {N: ℕ} (hN: 0 < N)
    (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d) :
    pathWeight A₀ x d Y d₀ u v r path =
      (∏ j : Fin N, confKernel A₀ x d Y d₀ (toSquare (path j.castSucc))
        (toSquare (path j.succ))) * ∏ j, (visitInd x d Y d₀ u v r (toSquare (path j)) : ℂ) := by
  simp only [pathWeight, freeRootModel_edgeOp_eq]
  by_cases h : ∀ j, visitInd x d Y d₀ u v r (toSquare (path j)) = 1
  · simp [h]
  push Not at h
  obtain ⟨k, hk⟩ := h
  have hk₀ := visitInd_eq_zero_of_ne_one hk
  rw [prod_eq_zero (mem_univ k) (by rw [hk₀, Complex.ofReal_zero]), mul_zero]
  by_cases hl : k = Fin.last N
  · have hk0 : k ≠ 0 := by
      rw [hl]
      exact Fin.ext_iff.not.2 (by simp; omega)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hk0
    exact prod_eq_zero (mem_univ j) (by rw [hk₀, Complex.ofReal_zero, mul_zero])
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hl
    exact prod_eq_zero (mem_univ j) (by rw [hk₀, Complex.ofReal_zero, zero_mul, zero_mul])
end Square
theorem rootMoment_eq_sum_conf {q A₀ x: ℝ} (hq: 0 < q) {d: Data K} {Y d₀: ℝ}
    (hR : 0 < momentPower x)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) (u v r : ℝ)
    (ℓ : ℕ → ℕ) :
    rootMoment q A₀ x d Y d₀ u v r ℓ =
      ∑ ω : Conf x d Y d₀, confCoeff A₀ x d Y d₀ ω * (confInd x d Y d₀ ω u v r : ℂ) *
        ∏ p ∈ bandPrimes x d, (confLineFactor q p ω (ℓ p) : ℂ) := by
  have hι := toSquare_injective (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
    (x := x)
  rw [rootMoment_eq_sum_lineFactor hq hR hdisj ℓ, mul_sum]
  refine Fintype.sum_of_injective (fun path => toSquare ∘ path)
    (fun _ _ h => funext fun j => hι (congrFun h j)) _ _ (fun ω hω => ?_) fun path => ?_
  ·
    obtain ⟨j, hj⟩ : ∃ j, ω j ∉ Set.range (toSquare (d := d) (Y := Y) (d₀ := d₀) (u := u)
        (v := v) (r := r) (x := x)) := by
      by_contra h
      push Not at h
      choose path hpath using h
      exact hω ⟨path, funext hpath⟩
    have h0 : visitInd x d Y d₀ u v r (ω j) = 0 :=
      ite_eq_right fun h => hj ((mem_range_toSquare_iff (ω j)).2 h.1)
    rw [confInd, prod_eq_zero (mem_univ j) h0, Complex.ofReal_zero, mul_zero, zero_mul]
  ·
    have hline : ∀ p, lineFactor q p path (ℓ p) = confLineFactor q p (toSquare ∘ path) (ℓ p) :=
      fun p => rfl
    have hends : (if ((toSquare ∘ path) 0).1.1.1 = (1, 0) ∧
        ((toSquare ∘ path) (Fin.last _)).1.1.1 = (1, 0) then (1 : ℂ) else 0) =
        if (path 0).1.1.1 = (1, 0) ∧ (path (Fin.last _)).1.1.1 = (1, 0) then 1 else 0 :=
      rfl
    rw [pathWeight_eq_prod_confKernel (by omega), confCoeff, hends, confInd, Complex.ofReal_prod]
    simp only [hline, Function.comp_apply]
    ring
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
theorem one_lt_of_dyadicBump_ne_zero {y: ℝ} (h: dyadicBump y ≠ 0): 1 < y := by
  by_contra hy
  push Not at hy
  exact h (by
    rw [dyadicBump, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero])
example {t : ℝ} (h : plateau t ≠ 0) : |t| < 5 := abs_lt_of_plateau_ne_zero h
example {J : ℕ} (p : Lists K J) : listProd p = padProd p * lastProd p := listProd_eq_padProd_mul_lastProd p
theorem listProd_comp_perm {J: ℕ} (p p' : Lists K J) (σ: Fin K → Equiv.Perm (Fin (J + 1)))
    (h : ∀ i, p' i = p i ∘ σ i) : listProd p' = listProd p := by
  refine prod_congr rfl fun i _ => ?_
  rw [h i]
  exact Equiv.prod_comp (σ i) (p i)
theorem PosModel.symOp_ne_zero_imp (M: PosModel) {x: ℝ} {d: Data K} {s s' : M.State x d}
    (h : M.symOp x d s s' ≠ 0) :
    s.1.1 = s'.1.1 ∧
      ∃ σ : Fin K → Equiv.Perm (Fin (padCount x + 1)), ∀ i, s'.1.2 i = s.1.2 i ∘ σ i := by
  unfold PosModel.symOp at h
  exact (ite_ne_right_iff.1 h).1
theorem PosModel.rowOp_ne_zero_imp (M: PosModel) {q A₀ x: ℝ} {d: Data K} {Y d₀: ℝ}
    (hY : 0 < Y) (hd₀ : 0 < d₀) {s s' : M.State x d} (h : M.rowOp q A₀ x d Y d₀ s s' ≠ 0) :
    d₀ ≤ (padProd s.1.2 : ℝ) ∧ |(M.det s.1.1 s'.1.1 : ℝ)| < 10 * d₀ * Y ∧
      Y < lastProd s.1.2 := by
  unfold PosModel.rowOp at h
  obtain ⟨⟨-, -, hD₀, hD₁, hdvd⟩, h⟩ := ite_ne_right_iff.1 h
  have hA := Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul h)
  have hpl := right_ne_zero_of_mul (left_ne_zero_of_mul hA)
  have hb := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hA)))
  have hlast := one_lt_of_dyadicBump_ne_zero hb
  rw [one_lt_div hY] at hlast
  have hk := abs_lt_of_plateau_ne_zero hpl
  rw [abs_div, abs_of_pos hY, div_lt_iff₀ hY] at hk
  set D := padProd s.1.2
  have hDpos : (0 : ℝ) < D := hd₀.trans_le hD₀
  obtain ⟨k, hkD⟩ := hdvd
  have hk' : M.det s.1.1 s'.1.1 / (D : ℤ) = k := by
    rw [hkD, Int.mul_ediv_cancel_left _ (by exact_mod_cast hDpos.ne')]
  rw [hk'] at hk
  refine ⟨hD₀, ?_, hlast⟩
  rw [hkD, Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hDpos]
  calc (D : ℝ) * |(k : ℝ)| ≤ D * (5 * Y) := by gcongr
    _ < 2 * d₀ * (5 * Y) := by gcongr
    _ = 10 * d₀ * Y := by ring
theorem exists_of_confKernel_ne_zero {A₀ x: ℝ} {d: Data K} {Y d₀: ℝ}
    {s s' : (squareModel d Y d₀).State x d} (h : confKernel A₀ x d Y d₀ s s' ≠ 0) :
    ∃ t t', (squareModel d Y d₀).symOp x d s t ≠ 0 ∧
      (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ t t' ≠ 0 ∧
      (squareModel d Y d₀).symOp x d t' s' ≠ 0 := by
  unfold confKernel at h
  rw [Matrix.mul_apply] at h
  obtain ⟨t', -, ht'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hST, hS'⟩ := mul_ne_zero_iff.1 ht'
  rw [Matrix.mul_apply] at hST
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hST
  obtain ⟨hS, hT⟩ := mul_ne_zero_iff.1 ht
  exact ⟨t, t', hS, hT, hS'⟩
theorem abs_det_le_of_consecutive {N: ℕ} {U H: ℝ} (hU: 0 < U) (hH: 0 ≤ H)
    (A B : Fin (N + 1) → ℝ) (hA : ∀ j, U ≤ A j ∧ A j ≤ 16 * U)
    (hdet : ∀ j : Fin N, |A j.castSucc * B j.succ - B j.castSucc * A j.succ| ≤ 10 * H)
    (j : Fin (N + 1)) : |A 0 * B j - B 0 * A j| ≤ 2560 * N * H := by
  have hApos : ∀ j, 0 < A j := fun j => hU.trans_le (hA j).1
  have hslope : ∀ n (hn : n < N + 1),
      |B ⟨n, hn⟩ / A ⟨n, hn⟩ - B 0 / A 0| ≤ n * (10 * H / U ^ 2) := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
      intro hn
      have ha := hApos ⟨n, by omega⟩
      have hb := hApos ⟨n + 1, hn⟩
      have hstep : |B ⟨n + 1, hn⟩ / A ⟨n + 1, hn⟩ - B ⟨n, by omega⟩ / A ⟨n, by omega⟩| ≤
          10 * H / U ^ 2 := by
        have hd : |A ⟨n, by omega⟩ * B ⟨n + 1, hn⟩ - B ⟨n, by omega⟩ * A ⟨n + 1, hn⟩| ≤
            10 * H := hdet ⟨n, by omega⟩
        have hUU : U ^ 2 ≤ A ⟨n + 1, hn⟩ * A ⟨n, by omega⟩ := by
          rw [sq]
          exact mul_le_mul (hA _).1 (hA _).1 hU.le hb.le
        rw [div_sub_div _ _ hb.ne' ha.ne', abs_div, abs_of_pos (mul_pos hb ha),
          div_le_div_iff₀ (mul_pos hb ha) (by positivity)]
        calc |B ⟨n + 1, hn⟩ * A ⟨n, by omega⟩ - A ⟨n + 1, hn⟩ * B ⟨n, by omega⟩| * U ^ 2
            ≤ 10 * H * U ^ 2 := by
              gcongr
              calc |B ⟨n + 1, hn⟩ * A ⟨n, by omega⟩ - A ⟨n + 1, hn⟩ * B ⟨n, by omega⟩|
                  = |A ⟨n, by omega⟩ * B ⟨n + 1, hn⟩ - B ⟨n, by omega⟩ * A ⟨n + 1, hn⟩| := by
                    congr 1
                    ring
                _ ≤ 10 * H := hd
          _ ≤ 10 * H * (A ⟨n + 1, hn⟩ * A ⟨n, by omega⟩) := by gcongr
      calc |B ⟨n + 1, hn⟩ / A ⟨n + 1, hn⟩ - B 0 / A 0|
          ≤ |B ⟨n + 1, hn⟩ / A ⟨n + 1, hn⟩ - B ⟨n, by omega⟩ / A ⟨n, by omega⟩| +
            |B ⟨n, by omega⟩ / A ⟨n, by omega⟩ - B 0 / A 0| := abs_sub_le _ _ _
        _ ≤ 10 * H / U ^ 2 + n * (10 * H / U ^ 2) := add_le_add hstep (ih (by omega))
        _ = ((n + 1 : ℕ) : ℝ) * (10 * H / U ^ 2) := by push_cast; ring
  have hj : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  have h0 := hApos 0
  have hjpos := hApos j
  have hid : A 0 * B j - B 0 * A j = A 0 * A j * (B j / A j - B 0 / A 0) := by
    field_simp
  rw [hid, abs_mul, abs_of_pos (mul_pos h0 hjpos)]
  have hs := hslope j j.isLt
  have hs₀ : 0 ≤ (j : ℝ) * (10 * H / U ^ 2) := by positivity
  calc A 0 * A j * |B j / A j - B 0 / A 0| ≤ (16 * U) * (16 * U) * (j * (10 * H / U ^ 2)) :=
        mul_le_mul (mul_le_mul (hA 0).2 (hA j).2 hjpos.le (by linarith)) hs (abs_nonneg _)
          (by positivity)
    _ = 2560 * j * H := by field_simp; ring
    _ ≤ 2560 * N * H := by gcongr
theorem confCoeff_ne_zero_imp {A₀ x: ℝ} {d: Data K} {Y d₀: ℝ} (hY: 0 < Y) (hd₀: 0 < d₀)
    (hR : 0 < momentPower x) {ω : Conf x d Y d₀} (hc : confCoeff A₀ x d Y d₀ ω ≠ 0) :
    (ω 0).1.1.1 = (1, 0) ∧
      (∀ j : Fin (2 * momentPower x),
        |(((ω j.castSucc).1.1.1.1 * (ω j.succ).1.1.1.2 -
            (ω j.castSucc).1.1.1.2 * (ω j.succ).1.1.1.1 : ℤ) : ℝ)| < 10 * d₀ * Y) ∧
      d₀ ≤ listProd (ω 0).1.2 ∧ Y < listProd (ω 0).1.2 := by
  unfold confCoeff at hc
  obtain ⟨hc', hker⟩ := mul_ne_zero_iff.1 hc
  have hend := (ite_ne_right_iff.1 (right_ne_zero_of_mul hc')).1
  rw [prod_ne_zero_iff] at hker
  have hedge : ∀ j : Fin (2 * momentPower x), ∃ t t' : (squareModel d Y d₀).State x d,
      (ω j.castSucc).1.1 = t.1.1 ∧ listProd t.1.2 = listProd (ω j.castSucc).1.2 ∧
      t'.1.1 = (ω j.succ).1.1 ∧ (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ t t' ≠ 0 := by
    intro j
    obtain ⟨t, t', hS, hT, hS'⟩ := exists_of_confKernel_ne_zero (hker j (mem_univ _))
    obtain ⟨hpos, σ, hσ⟩ := (squareModel d Y d₀).symOp_ne_zero_imp hS
    exact ⟨t, t', hpos, listProd_comp_perm _ _ σ hσ,
      ((squareModel d Y d₀).symOp_ne_zero_imp hS').1, hT⟩
  refine ⟨hend.1, fun j => ?_, ?_⟩
  · obtain ⟨t, t', hpos, -, hpos', hT⟩ := hedge j
    have h := ((squareModel d Y d₀).rowOp_ne_zero_imp hY hd₀ hT).2.1
    rw [← hpos, hpos'] at h
    exact_mod_cast h
  ·
    obtain ⟨t, t', -, hprod, -, hT⟩ := hedge ⟨0, by omega⟩
    obtain ⟨hD, -, hb⟩ := (squareModel d Y d₀).rowOp_ne_zero_imp hY hd₀ hT
    have hlp := listProd_eq_padProd_mul_lastProd t.1.2
    have hcast : (Fin.castSucc ⟨0, by omega⟩ : Fin (2 * momentPower x + 1)) = 0 := rfl
    rw [hcast] at hprod
    rw [← hprod, hlp, Nat.cast_mul]
    have hD₁ : (1 : ℝ) ≤ padProd t.1.2 := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
        rintro h0; rw [h0, Nat.cast_zero] at hD; linarith)
    have hb₁ : (1 : ℝ) ≤ lastProd t.1.2 := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
        rintro h0; rw [h0, Nat.cast_zero] at hb; linarith)
    constructor <;> nlinarith
theorem tube_of_live {A₀ x: ℝ} {d: Data K} {Y d₀: ℝ} (hY: 0 < Y) (hd₀: 0 < d₀)
    (hHm : 0 < d.Hm) (hR : 0 < momentPower x) {ω : Conf x d Y d₀}
    (hc : confCoeff A₀ x d Y d₀ ω ≠ 0) (hω : ConfLive ω) (j : Fin (2 * momentPower x + 1)) :
    |((ω j).1.1.1.2 : ℝ)| ≤ 2560 * (2 * momentPower x) * (d₀ * Y) ∧
      |((ω j).1.1.1.1 : ℝ)| ≤ 2560 * (2 * momentPower x) * (d₀ * Y) + 16 := by
  classical
  obtain ⟨hz₀, hdet, -⟩ := confCoeff_ne_zero_imp hY hd₀ hR hc
  obtain ⟨u, v, r, hu₁, hu₂, -, -, hr₀, hr₁, hind⟩ := hω
  have hU : 0 < d₀ * Y * d.Hm := by positivity
  have hu : 0 < u := hU.trans_le hu₁
  have hvis : ∀ i, d₀ * Y * d.Hm ≤ u * tau r (ω i).1.1.1 ∧
      u * tau r (ω i).1.1.1 ≤ 16 * (d₀ * Y * d.Hm) := by
    intro i
    have hi := (prod_ne_zero_iff.1 hind) i (mem_univ _)
    unfold visitInd at hi
    obtain ⟨-, h₁, h₂, -⟩ := (mem_filter.1 (ite_ne_right_iff.1 hi).1.1).2
    exact ⟨h₁, h₂⟩
  set A : Fin (2 * momentPower x + 1) → ℝ := fun i => u * tau r (ω i).1.1.1
  set B : Fin (2 * momentPower x + 1) → ℝ :=
    fun i => v * tau r (ω i).1.1.1 + ((ω i).1.1.1.2 : ℝ) / u
  have hid : ∀ i k, A i * B k - B i * A k =
      ((ω i).1.1.1.1 : ℝ) * (ω k).1.1.1.2 - ((ω i).1.1.1.2 : ℝ) * (ω k).1.1.1.1 := by
    intro i k
    simp only [A, B, tau]
    field_simp
    ring
  have h₂ := abs_det_le_of_consecutive hU (by positivity : 0 ≤ d₀ * Y) A B
    (fun i => ⟨(hvis i).1, by linarith [(hvis i).2]⟩) (fun i => by
      rw [hid]
      have := hdet i
      push_cast at this
      linarith) j
  rw [hid, hz₀] at h₂
  simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, sub_zero] at h₂
  have h₂' : |((ω j).1.1.1.2 : ℝ)| ≤ 2560 * (2 * momentPower x) * (d₀ * Y) := by
    push_cast at h₂
    linarith
  refine ⟨h₂', ?_⟩
  have hτ₀ : 0 < tau r (ω j).1.1.1 := pos_of_mul_pos_right (hU.trans_le (hvis j).1) hu.le
  have hτ₁ : tau r (ω j).1.1.1 ≤ 16 := by
    by_contra h
    push Not at h
    have := (hvis j).2
    nlinarith
  have hrz : |r * ((ω j).1.1.1.2 : ℝ)| ≤ |((ω j).1.1.1.2 : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hr₀]
    exact mul_le_of_le_one_left (abs_nonneg _) hr₁
  have heq : ((ω j).1.1.1.1 : ℝ) = tau r (ω j).1.1.1 - r * (ω j).1.1.1.2 := by
    simp only [tau]
    ring
  rw [heq]
  calc |tau r (ω j).1.1.1 - r * ((ω j).1.1.1.2 : ℝ)|
      ≤ |tau r (ω j).1.1.1| + |r * ((ω j).1.1.1.2 : ℝ)| := abs_sub _ _
    _ ≤ 16 + 2560 * (2 * momentPower x) * (d₀ * Y) := by
        rw [abs_of_pos hτ₀]
        linarith
    _ = 2560 * (2 * momentPower x) * (d₀ * Y) + 16 := by ring
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
theorem eq_one_or_mem_band_of_mem_freshDraws {x: ℝ} {d: Data K} {I: Finset (Fin K)}
    {T : Fin K → ℕ} (hT : T ∈ freshDraws x d I) (j : Fin K) :
    T j = 1 ∨ T j ∈ band x (d.a j) := by
  have h := Fintype.mem_piFinset.1 hT j
  split_ifs at h
  · exact Or.inl (mem_singleton.1 h)
  · exact Or.inr h
theorem abs_le_of_mem_goodAtoms {x: ℝ} {d: Data K} {Y: ℝ} {J: ℕ} {p: Lists K J}
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hp : ∀ i h, (p i h : ℝ) ≤ Λ)
    (hband : ∀ i, ∀ q ∈ band x (d.a i), (q : ℝ) ≤ Λ) (hY₁ : 1 ≤ Y)
    (hY : Y ≤ Λ ^ (K * (J + 1))) {a : ℤ × ℝ} (ha : a ∈ goodAtoms x d Y p) :
    |(a.1 : ℝ)| ≤ (Λ ^ (K * (J + 2))) ^ 2 := by
  classical
  have hMS : Λ ^ (K * (J + 1)) * Λ ^ K = Λ ^ (K * (J + 2)) := by
    rw [← pow_add, show K * (J + 1) + K = K * (J + 2) by ring]
  have hM₁ : 1 ≤ Λ ^ (K * (J + 1)) := one_le_pow₀ hΛ
  have hK₁ : 1 ≤ Λ ^ K := one_le_pow₀ hΛ
  have hMle : Λ ^ (K * (J + 1)) ≤ Λ ^ (K * (J + 2)) := by rw [← hMS]; nlinarith
  have hKle : Λ ^ K ≤ Λ ^ (K * (J + 2)) := by rw [← hMS]; nlinarith
  unfold goodAtoms at ha
  rcases mem_union.1 ha with ha | ha
  ·
    obtain ⟨⟨o, l⟩, hl, rfl⟩ := mem_image.1 ha
    have hl' : (l : ℝ) ≤ Y := by
      have := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hl).2)
      calc (l : ℝ) ≤ ⌊Y ^ (1 / 5 : ℝ)⌋₊ := by exact_mod_cast this
        _ ≤ Y ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
        _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY₁ (by norm_num)
        _ = Y := Real.rpow_one Y
    have hD := omitProd_le hΛ hp o
    push_cast
    rw [abs_of_nonneg (by positivity), sq]
    exact mul_le_mul ((hl'.trans hY).trans hMle) (hD.trans hMle) (by positivity) (by positivity)
  ·
    obtain ⟨⟨I, i⟩, -, ha⟩ := mem_biUnion.1 ha
    obtain ⟨T, hT, ha⟩ := mem_biUnion.1 ha
    obtain ⟨⟨⟨o, o'⟩, ⟨Z, Z'⟩⟩, hb, rfl⟩ := mem_image.1 ha
    simp only [mem_product] at hb
    have hZb : ((∏ j, Z j : ℕ) : ℝ) ≤ Λ ^ K :=
      prod_le_pow_of_forall hΛ hband (eq_one_or_mem_band_of_mem_selections hb.2.1)
    have hZb' : ((∏ j, Z' j : ℕ) : ℝ) ≤ Λ ^ K :=
      prod_le_pow_of_forall hΛ hband (eq_one_or_mem_band_of_mem_selections hb.2.2)
    have hTb : ((∏ j, T j : ℕ) : ℝ) ≤ Λ ^ K :=
      prod_le_pow_of_forall hΛ hband (eq_one_or_mem_band_of_mem_freshDraws hT)
    have hA : ((omitProd p o * ∏ j, Z j : ℕ) : ℝ) ≤ Λ ^ (K * (J + 2)) := by
      rw [Nat.cast_mul, ← hMS]
      exact mul_le_mul (omitProd_le hΛ hp o) hZb (Nat.cast_nonneg _) (by positivity)
    have hB : ((omitProd p o' * ∏ j, Z' j : ℕ) : ℝ) ≤ Λ ^ (K * (J + 2)) := by
      rw [Nat.cast_mul, ← hMS]
      exact mul_le_mul (omitProd_le hΛ hp o') hZb' (Nat.cast_nonneg _) (by positivity)
    have hAB : |((omitProd p o * ∏ j, Z j : ℕ) : ℝ) - ((omitProd p o' * ∏ j, Z' j : ℕ) : ℝ)|
        ≤ Λ ^ (K * (J + 2)) := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (omitProd p o * ∏ j, Z j),
        Nat.cast_nonneg (α := ℝ) (omitProd p o' * ∏ j, Z' j)]
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (∏ j, T j)), sq]
    exact mul_le_mul hAB (hTb.trans hKle) (Nat.cast_nonneg _) (by positivity)
theorem card_goodAtoms_le {x: ℝ} {d: Data K} {Y: ℝ} {J: ℕ} (p: Lists K J) {Λ: ℝ}
    (hΛ : 2 ≤ Λ) (hcard : ∀ i, ((band x (d.a i)).card : ℝ) ≤ Λ) (hJ : (J : ℝ) + 1 ≤ Λ)
    (hY₁ : 1 ≤ Y) (hY : Y ≤ Λ ^ (K * (J + 1))) :
    ((goodAtoms x d Y p).card : ℝ) ≤ 3 * (Λ ^ (K * (J + 2))) ^ 7 := by
  classical
  have hΛ₁ : 1 ≤ Λ := by linarith
  have hMS : Λ ^ (K * (J + 1)) * Λ ^ K = Λ ^ (K * (J + 2)) := by
    rw [← pow_add, show K * (J + 1) + K = K * (J + 2) by ring]
  have hM₁ : 1 ≤ Λ ^ (K * (J + 1)) := one_le_pow₀ hΛ₁
  have hK₁ : 1 ≤ Λ ^ K := one_le_pow₀ hΛ₁
  have hMle : Λ ^ (K * (J + 1)) ≤ Λ ^ (K * (J + 2)) := by rw [← hMS]; nlinarith
  have hKle : Λ ^ K ≤ Λ ^ (K * (J + 2)) := by rw [← hMS]; nlinarith
  have hS₁ : 1 ≤ Λ ^ (K * (J + 2)) := hM₁.trans hMle
  have hJK : ((J : ℝ) + 1) ^ K ≤ Λ ^ K := pow_le_pow_left₀ (by positivity) hJ K
  have hfirst : (((univ ×ˢ range (⌊Y ^ (1 / 5 : ℝ)⌋₊ + 1) :
      Finset ((Fin K → Fin (J + 1)) × ℕ))).card : ℝ) ≤ 2 * (Λ ^ (K * (J + 2))) ^ 2 := by
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      card_range]
    push_cast
    have h₂ : (⌊Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) + 1 ≤ 2 * Λ ^ (K * (J + 2)) := by
      have : (⌊Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) ≤ Y :=
        (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hY₁
          (by norm_num : (1 / 5 : ℝ) ≤ 1)).trans (Real.rpow_one Y).le)
      linarith
    calc ((J : ℝ) + 1) ^ K * ((⌊Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) + 1)
        ≤ Λ ^ (K * (J + 2)) * (2 * Λ ^ (K * (J + 2))) :=
          mul_le_mul (hJK.trans hKle) h₂ (by positivity) (by positivity)
      _ = 2 * (Λ ^ (K * (J + 2))) ^ 2 := by ring
  have hsecond : ∀ Ii : Finset (Fin K) × Fin K,
      (((freshDraws x d Ii.1).biUnion fun T =>
        ((univ ×ˢ univ) ×ˢ (selections x d Ii.1 Ii.2 ×ˢ selections x d Ii.1 Ii.2)).image
          fun b : ((Fin K → Fin (J + 1)) × (Fin K → Fin (J + 1))) ×
              ((Fin K → ℕ) × (Fin K → ℕ)) =>
            ((((omitProd p b.1.1 * ∏ j, b.2.1 j : ℕ) : ℤ) -
                ((omitProd p b.1.2 * ∏ j, b.2.2 j : ℕ) : ℤ)) * ((∏ j, T j : ℕ) : ℤ),
              100 * Real.exp (-Real.log x ^ d.a Ii.2))).card : ℝ) ≤ (Λ ^ K) ^ 5 := by
    intro Ii
    have hsel : ((selections x d Ii.1 Ii.2).card : ℝ) ≤ Λ ^ K :=
      card_piFinset_le hΛ₁ hcard _ fun j => by
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
    have hfresh : ((freshDraws x d Ii.1).card : ℝ) ≤ Λ ^ K :=
      card_piFinset_le hΛ₁ hcard _ fun j => by
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    calc ∑ T ∈ freshDraws x d Ii.1, ((((univ ×ˢ univ) ×ˢ (selections x d Ii.1 Ii.2 ×ˢ
          selections x d Ii.1 Ii.2)).image _).card : ℝ)
        ≤ ∑ _T ∈ freshDraws x d Ii.1, (Λ ^ K) ^ 4 := by
          refine sum_le_sum fun T _ => (Nat.cast_le.2 card_image_le).trans ?_
          rw [card_product, card_product, card_product, card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin]
          push_cast
          calc ((J : ℝ) + 1) ^ K * ((J : ℝ) + 1) ^ K *
                ((selections x d Ii.1 Ii.2).card * (selections x d Ii.1 Ii.2).card)
              ≤ Λ ^ K * Λ ^ K * (Λ ^ K * Λ ^ K) := by gcongr
            _ = (Λ ^ K) ^ 4 := by ring
      _ ≤ Λ ^ K * (Λ ^ K) ^ 4 := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hfresh (by positivity)
      _ = (Λ ^ K) ^ 5 := by ring
  have hpairs : ((univ : Finset (Finset (Fin K) × Fin K)).card : ℝ) ≤ (Λ ^ K) ^ 2 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    push_cast
    have h₂ : (2 : ℝ) ^ K ≤ Λ ^ K := pow_le_pow_left₀ (by norm_num) hΛ K
    have hK : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (2 : ℝ) ^ K * K ≤ Λ ^ K * Λ ^ K :=
          mul_le_mul h₂ (hK.trans h₂) (Nat.cast_nonneg _) (by positivity)
      _ = (Λ ^ K) ^ 2 := by ring
  have h7 : (Λ ^ K) ^ 2 * (Λ ^ K) ^ 5 ≤ (Λ ^ (K * (J + 2))) ^ 7 := by
    rw [← pow_add]
    exact pow_le_pow_left₀ (by positivity) hKle 7
  have h27 : (Λ ^ (K * (J + 2))) ^ 2 ≤ (Λ ^ (K * (J + 2))) ^ 7 :=
    pow_le_pow_right₀ hS₁ (by norm_num)
  have hprod : ((univ : Finset (Finset (Fin K) × Fin K)).card : ℝ) * (Λ ^ K) ^ 5 ≤
      (Λ ^ K) ^ 2 * (Λ ^ K) ^ 5 := mul_le_mul_of_nonneg_right hpairs (by positivity)
  unfold goodAtoms
  refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine le_trans (b := 2 * (Λ ^ (K * (J + 2))) ^ 2 + (Λ ^ (K * (J + 2))) ^ 7)
    (add_le_add ((Nat.cast_le.2 card_image_le).trans hfirst)
      ((Nat.cast_le.2 card_biUnion_le).trans ?_)) (by linarith)
  rw [Nat.cast_sum]
  refine (sum_le_sum fun Ii _ => hsecond Ii).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact hprod.trans h7
theorem sum_goodAtoms_le {x: ℝ} {d: Data K} {Y: ℝ} {J: ℕ} {p: Lists K J} {Λ: ℝ}
    (hΛ : 2 ≤ Λ) (hp : ∀ i h, (p i h : ℝ) ≤ Λ) (hband : ∀ i, ∀ q ∈ band x (d.a i), (q : ℝ) ≤ Λ)
    (hcard : ∀ i, ((band x (d.a i)).card : ℝ) ≤ Λ) (hJ : (J : ℝ) + 1 ≤ Λ) (hY₁ : 1 ≤ Y)
    (hY : Y ≤ Λ ^ (K * (J + 1))) :
    ∑ a ∈ goodAtoms x d Y p, 2 * (256 * |(a.1 : ℝ)| + 1) ≤
      1542 * (Λ ^ (K * (J + 2))) ^ 9 := by
  have hΛ₁ : 1 ≤ Λ := by linarith
  have hS₁ : 1 ≤ Λ ^ (K * (J + 2)) := one_le_pow₀ hΛ₁
  have hS2 : 1 ≤ (Λ ^ (K * (J + 2))) ^ 2 := one_le_pow₀ hS₁
  calc ∑ a ∈ goodAtoms x d Y p, 2 * (256 * |(a.1 : ℝ)| + 1)
      ≤ ∑ _a ∈ goodAtoms x d Y p, 514 * (Λ ^ (K * (J + 2))) ^ 2 := by
        refine sum_le_sum fun a ha => ?_
        have := abs_le_of_mem_goodAtoms hΛ₁ hp hband hY₁ hY ha
        linarith
    _ = (goodAtoms x d Y p).card * (514 * (Λ ^ (K * (J + 2))) ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * (Λ ^ (K * (J + 2))) ^ 7 * (514 * (Λ ^ (K * (J + 2))) ^ 2) :=
        mul_le_mul_of_nonneg_right (card_goodAtoms_le p hΛ hcard hJ hY₁ hY) (by positivity)
    _ = 1542 * (Λ ^ (K * (J + 2))) ^ 9 := by ring
open scoped Classical in
theorem card_filter_visitBad_le_pow {x: ℝ} {d: Data K} {Y U V: ℝ} (hU: 0 < U) (hV: 0 < V)
    (hUV : 1 ≤ U * V) {J : ℕ} {p : Lists K J} {Λ : ℝ} (hΛ : 2 ≤ Λ) (hp : ∀ i h, (p i h : ℝ) ≤ Λ)
    (hband : ∀ i, ∀ q ∈ band x (d.a i), (q : ℝ) ≤ Λ)
    (hcard : ∀ i, ((band x (d.a i)).card : ℝ) ≤ Λ) (hJ : (J : ℝ) + 1 ≤ Λ) (hY₁ : 1 ≤ Y)
    (hY : Y ≤ Λ ^ (K * (J + 1))) {n : ℕ} (hn : 1 ≤ n) {z : ℤ × ℤ} {N : ℝ} (hN : 1 ≤ N)
    (hz : |(z.2 : ℝ)| ≤ 2560 * N * (Λ ^ (K * (J + 2))) ^ 2) :
    (((range (15 * n) ×ˢ range n ×ˢ range n).filter (VisitBad x d Y U V p n z)).card : ℝ) ≤
      (n : ℝ) ^ 2 * (10 ^ 7 * N * (Λ ^ (K * (J + 2))) ^ 9) := by
  have hS₁ : 1 ≤ Λ ^ (K * (J + 2)) := one_le_pow₀ (by linarith)
  have h29 : (Λ ^ (K * (J + 2))) ^ 2 ≤ (Λ ^ (K * (J + 2))) ^ 9 :=
    pow_le_pow_right₀ hS₁ (by norm_num)
  have hS9 : 1 ≤ (Λ ^ (K * (J + 2))) ^ 9 := one_le_pow₀ hS₁
  have hsum := sum_goodAtoms_le hΛ hp hband hcard hJ hY₁ hY
  refine (card_filter_visitBad_le (by linarith) hU hV hUV p hn z).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hNS : N * (Λ ^ (K * (J + 2))) ^ 2 ≤ N * (Λ ^ (K * (J + 2))) ^ 9 :=
    mul_le_mul_of_nonneg_left h29 (by linarith)
  have hN9 : (Λ ^ (K * (J + 2))) ^ 9 ≤ N * (Λ ^ (K * (J + 2))) ^ 9 := by nlinarith
  nlinarith [abs_nonneg (z.2 : ℝ)]
theorem eventually_visits_le (K: ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ((2 * momentPower x : ℕ) + 1 : ℝ) * (10 ^ 7 * (2 * momentPower x : ℕ) *
          (Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) ^ (K * (padCount x + 2))) ^ 9) ≤
        Real.exp (Real.log x ^ (1 / 2 : ℝ)) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
    Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop (108 * K + 10 ^ 10),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
  set t := Real.log x ^ (1 / 100 : ℝ) with ht_def
  have hx' : 108 * K + 10 ^ 10 ≤ t := hx
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have ht₁ : 1 ≤ t := by linarith
  have hpow : ∀ k : ℕ, Real.log x ^ ((k : ℝ) / 100) = t ^ k := fun k => by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    ring
  have h50 : Real.log x ^ (1 / 2 : ℝ) = t ^ 50 := by
    rw [← hpow]
    norm_num
  have h20 : Real.log x ^ (1 / 5 : ℝ) = t ^ 20 := by
    rw [← hpow]
    norm_num
  have hR : (momentPower x : ℝ) < Real.log x ^ (1 / 2 : ℝ) / 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hN : ((2 * momentPower x : ℕ) : ℝ) ≤ t ^ 50 + 2 := by
    push_cast
    rw [h50] at hR
    linarith
  have hJ : (padCount x : ℝ) ≤ t := Nat.floor_le (by positivity)
  have hN0 : (0 : ℝ) ≤ ((2 * momentPower x : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht50 : 1 ≤ t ^ 50 := one_le_pow₀ ht₁
  have hexp : (Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) ^ (K * (padCount x + 2))) ^ 9 ≤
      Real.exp (t ^ 50 / 2) := by
    rw [← pow_mul, ← Real.exp_nat_mul, h20]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have h21 : t ^ 21 ≤ t ^ 50 / (108 * K + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h29 : 108 * K + 1 ≤ t ^ 29 :=
        (by linarith : 108 * (K : ℝ) + 1 ≤ t).trans (le_self_pow₀ ht₁ (by norm_num))
      calc t ^ 21 * (108 * K + 1) ≤ t ^ 21 * t ^ 29 :=
            mul_le_mul_of_nonneg_left h29 (by positivity)
        _ = t ^ 50 := by ring
    have h21' : 108 * K * t ^ 21 ≤ t ^ 50 := by
      have := mul_le_mul_of_nonneg_left h21 (by positivity : (0 : ℝ) ≤ 108 * K + 1)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith [pow_pos (by linarith : (0 : ℝ) < t) 21]
    have hJ2 : (padCount x : ℝ) + 2 ≤ 3 * t := by linarith
    calc ((K : ℝ) * (padCount x + 2) * 9) * (2 * t ^ 20)
        ≤ (K * (3 * t) * 9) * (2 * t ^ 20) := by gcongr
      _ = 54 * K * t ^ 21 := by ring
      _ ≤ t ^ 50 / 2 := by linarith
  have hpoly : ((2 * momentPower x : ℕ) + 1 : ℝ) * (10 ^ 7 * (2 * momentPower x : ℕ)) ≤
      Real.exp (t ^ 50 / 2) := by
    have hfac := Real.pow_div_factorial_le_exp (t ^ 50 / 2) (by positivity) 3
    have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h3] at hfac
    have hbig : 10 ^ 10 ≤ t ^ 50 := (by linarith : (10 : ℝ) ^ 10 ≤ t).trans
      (le_self_pow₀ ht₁ (by norm_num))
    have hy : (t ^ 50) ^ 2 * (4 * 10 ^ 7 * 48) ≤ (t ^ 50) ^ 2 * t ^ 50 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    calc ((2 * momentPower x : ℕ) + 1 : ℝ) * (10 ^ 7 * (2 * momentPower x : ℕ))
        ≤ (2 * t ^ 50) * (10 ^ 7 * (2 * t ^ 50)) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 4 * 10 ^ 7 * (t ^ 50) ^ 2 := by ring
      _ ≤ (t ^ 50 / 2) ^ 3 / 6 := by nlinarith
      _ ≤ Real.exp (t ^ 50 / 2) := hfac
  rw [h50]
  calc ((2 * momentPower x : ℕ) + 1 : ℝ) * (10 ^ 7 * (2 * momentPower x : ℕ) *
        (Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) ^ (K * (padCount x + 2))) ^ 9)
      = (((2 * momentPower x : ℕ) + 1 : ℝ) * (10 ^ 7 * (2 * momentPower x : ℕ))) *
          (Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) ^ (K * (padCount x + 2))) ^ 9 := by ring
    _ ≤ Real.exp (t ^ 50 / 2) * Real.exp (t ^ 50 / 2) :=
        mul_le_mul hpoly hexp (by positivity) (by positivity)
    _ = Real.exp (t ^ 50) := by rw [← Real.exp_add]; ring_nf
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
open scoped Classical in
def badCubes (x: ℝ) (d: Data K) (Y d₀: ℝ) (n: ℕ) (ω: Conf x d Y d₀) :
    Finset (ℕ × ℕ × ℕ) :=
  (cubeIndices n).filter fun i => ∃ P₀ ∈ cubeRoots (d₀ * Y * d.Hm) d.Hn n i,
    confInd x d Y d₀ ω P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) ≠
      confInd x d Y d₀ ω (d₀ * Y * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n)
theorem inCube_of_mem_cubeRoots {U V: ℝ} {n: ℕ} {i: ℕ × ℕ × ℕ} {P₀: ℕ × ℕ}
    (hP₀ : P₀ ∈ cubeRoots U V n i) :
    InCube U V n i P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) := by
  unfold cubeRoots boxRoots at hP₀
  obtain ⟨hmem, -, h₂, h₄, h₅, h₆⟩ := mem_filter.1 hP₀
  obtain ⟨h₁, h₃⟩ := mem_product.1 hmem
  exact ⟨Nat.ceil_le.1 (mem_Icc.1 h₁).1, h₂, Nat.ceil_le.1 (mem_Icc.1 h₃).1, h₄, h₅, h₆⟩
theorem inCube_corner {U V: ℝ} (hU: 0 < U) (hV: 0 < V) {n: ℕ} (hn: 1 ≤ n)
    (i : ℕ × ℕ × ℕ) :
    InCube U V n i (U * (1 + i.1 / n)) (V * (1 + i.2.1 / n)) (i.2.2 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∀ a : ℝ, a / n < (a + 1) / n := fun a => div_lt_div_of_pos_right (by linarith) hn'
  refine ⟨by rw [mul_comm], ?_, by rw [mul_comm], ?_, le_rfl, h _⟩
  · rw [mul_comm]
    exact mul_lt_mul_of_pos_right (by linarith [h i.1]) hU
  · rw [mul_comm]
    exact mul_lt_mul_of_pos_right (by linarith [h i.2.1]) hV
open scoped Classical in
theorem badCubes_subset (x: ℝ) (d: Data K) {Y d₀: ℝ} (hU: 0 < d₀ * Y * d.Hm)
    (hV : 0 < d.Hn) {n : ℕ} (hn : 1 ≤ n) (ω : Conf x d Y d₀) :
    badCubes x d Y d₀ n ω ⊆ univ.biUnion fun j => (cubeIndices n).filter
      (VisitBad x d Y (d₀ * Y * d.Hm) d.Hn (ω j).1.2 n (ω j).1.1.1) := by
  intro i hi
  unfold badCubes at hi
  obtain ⟨hi, P₀, hP₀, hne⟩ := mem_filter.1 hi
  obtain ⟨j, hj⟩ : ∃ j, visitInd x d Y d₀ P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) (ω j) ≠
      visitInd x d Y d₀ (d₀ * Y * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n)
        (ω j) := by
    by_contra h
    push Not at h
    exact hne (prod_congr rfl fun j _ => h j)
  have hiff := fun h => hj (by unfold visitInd; exact if_congr h rfl rfl)
  obtain ⟨hi₁, hi₂, hi₃⟩ : i.1 < 15 * n ∧ i.2.1 < n ∧ i.2.2 < n := by
    simp only [cubeIndices, mem_product, mem_range] at hi
    exact hi
  exact mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨hi, visitBad_of_ne hU hV hn hi₁ hi₂ hi₃ _
    (inCube_of_mem_cubeRoots hP₀) (inCube_corner hU hV hn i) hiff⟩⟩
theorem eventually_card_badCubes_le {C CX alo ahi g: ℝ} (hahi: ahi < 1 / 5) (A₀: ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ n : ℕ, 1 ≤ n → ∀ ω : Conf x d (2 ^ j) (2 ^ k), ConfLive ω →
        confCoeff A₀ x d (2 ^ j) (2 ^ k) ω ≠ 0 →
        ((badCubes x d (2 ^ j) (2 ^ k) n ω).card : ℝ) ≤
          (n : ℝ) ^ 2 * Real.exp (Real.log x ^ (1 / 2 : ℝ)) := by
  classical
  filter_upwards [eventually_visits_le K, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with x hvis hL hx d hd j k n hn ω hω hc
  have hY₁ : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hd₁ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hγ : 0 ≤ d.γ := (Real.rpow_pos_of_pos (by linarith) _).le.trans hd.γ_ge
  have hHm : 1 ≤ d.Hm := (Real.one_le_rpow hx hγ).trans hd.Hm_ge
  have hHn : 1 ≤ d.Hn := (Real.one_le_rpow hx hγ).trans hd.Hn_ge
  have hU₁ : 1 ≤ 2 ^ k * 2 ^ j * d.Hm := by
    have := mul_le_mul hd₁ hY₁ zero_le_one (by positivity)
    nlinarith
  have hU : 0 < (2 : ℝ) ^ k * 2 ^ j * d.Hm := by linarith
  have hV : 0 < d.Hn := by linarith
  have hUV : 1 ≤ 2 ^ k * 2 ^ j * d.Hm * d.Hn := by nlinarith
  have hR : 0 < momentPower x := Nat.ceil_pos.2 (by positivity)
  set Λ := Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) with hΛ_def
  have hL5 : 1 ≤ Real.log x ^ (1 / 5 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hΛ : 2 ≤ Λ := by linarith [Real.add_one_le_exp (2 * Real.log x ^ (1 / 5 : ℝ))]
  have hexp : ∀ i, Real.exp (2 * Real.log x ^ d.a i) ≤ Λ := fun i =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL
      (((hd.window i).2.trans hahi.le))) zero_le_two)
  have hband : ∀ i, ∀ q ∈ band x (d.a i), (q : ℝ) ≤ Λ := fun i q hq =>
    (le_exp_of_mem_band hq).trans (hexp i)
  have hcard : ∀ i, ((band x (d.a i)).card : ℝ) ≤ Λ := fun i =>
    (card_band_le x (d.a i)).trans (hexp i)
  have hJ : (padCount x : ℝ) + 1 ≤ Λ := by
    have hJL : (padCount x : ℝ) ≤ Real.log x ^ (1 / 5 : ℝ) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
    linarith [Real.add_one_le_exp (2 * Real.log x ^ (1 / 5 : ℝ))]
  have hlab : ∀ (s : (squareModel d (2 ^ j) (2 ^ k)).State x d) i h,
      (s.1.2 i h : ℝ) ≤ Λ := fun s i h => by
    have hs := (mem_product.1 (mem_filter.1 s.2).1).2
    exact hband i _ (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (mem_filter.1 hs).1 i) h)
  obtain ⟨-, -, hd₀le, hYle⟩ := confCoeff_ne_zero_imp (by positivity) (by positivity) hR hc
  have hM := listProd_le_pow (hlab (ω 0))
  have hY : (2 : ℝ) ^ j ≤ Λ ^ (K * (padCount x + 1)) := hYle.le.trans hM
  have hd₀ : (2 : ℝ) ^ k ≤ Λ ^ (K * (padCount x + 1)) := hd₀le.trans hM
  have hMS : Λ ^ (K * (padCount x + 1)) ≤ Λ ^ (K * (padCount x + 2)) :=
    pow_le_pow_right₀ (by linarith) (by gcongr; omega)
  have hN : (1 : ℝ) ≤ ((2 * momentPower x : ℕ) : ℝ) := by
    have : 1 ≤ 2 * momentPower x := by omega
    exact_mod_cast this
  have hz : ∀ j', |((ω j').1.1.1.2 : ℝ)| ≤
      2560 * ((2 * momentPower x : ℕ) : ℝ) * (Λ ^ (K * (padCount x + 2))) ^ 2 := by
    intro j'
    have ht := (tube_of_live (by positivity) (by positivity) (by linarith) hR hc hω j').1
    have hdY : (2 : ℝ) ^ k * 2 ^ j ≤ (Λ ^ (K * (padCount x + 2))) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hd₀.trans hMS) (hY.trans hMS) (by positivity) (by positivity)
    push_cast
    calc |((ω j').1.1.1.2 : ℝ)| ≤ 2560 * (2 * momentPower x) * (2 ^ k * 2 ^ j) := ht
      _ ≤ 2560 * (2 * momentPower x) * (Λ ^ (K * (padCount x + 2))) ^ 2 := by gcongr
  have hvisit : ∀ j' : Fin (2 * momentPower x + 1),
      (((cubeIndices n).filter (VisitBad x d (2 ^ j) (2 ^ k * 2 ^ j * d.Hm) d.Hn (ω j').1.2 n
        (ω j').1.1.1)).card : ℝ) ≤
        (n : ℝ) ^ 2 * (10 ^ 7 * ((2 * momentPower x : ℕ) : ℝ) *
          (Λ ^ (K * (padCount x + 2))) ^ 9) := fun j' =>
    card_filter_visitBad_le_pow hU hV hUV hΛ (hlab (ω j')) hband hcard hJ hY₁ hY hn hN (hz j')
  calc ((badCubes x d (2 ^ j) (2 ^ k) n ω).card : ℝ)
      ≤ ((univ.biUnion fun j' => (cubeIndices n).filter (VisitBad x d (2 ^ j)
          (2 ^ k * 2 ^ j * d.Hm) d.Hn (ω j').1.2 n (ω j').1.1.1)).card : ℝ) :=
        Nat.cast_le.2 (card_le_card (badCubes_subset x d hU hV hn ω))
    _ ≤ ∑ j' : Fin (2 * momentPower x + 1), (((cubeIndices n).filter (VisitBad x d (2 ^ j)
          (2 ^ k * 2 ^ j * d.Hm) d.Hn (ω j').1.2 n (ω j').1.1.1)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _j' : Fin (2 * momentPower x + 1), (n : ℝ) ^ 2 * (10 ^ 7 *
          ((2 * momentPower x : ℕ) : ℝ) * (Λ ^ (K * (padCount x + 2))) ^ 9) :=
        sum_le_sum fun j' _ => hvisit j'
    _ = (n : ℝ) ^ 2 * ((((2 * momentPower x : ℕ) : ℝ) + 1) * (10 ^ 7 *
          ((2 * momentPower x : ℕ) : ℝ) * (Λ ^ (K * (padCount x + 2))) ^ 9)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (n : ℝ) ^ 2 * Real.exp (Real.log x ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hvis (by positivity)
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
theorem mem_lists_of_state {x: ℝ} {d: Data K} {Y d₀: ℝ}
    (s : (squareModel d Y d₀).State x d) : s.1.2 ∈ lists x d (padCount x) := by
  classical
  exact (mem_product.1 (mem_filter.1 s.2).1).2
theorem one_sub_prod_one_sub_le_sum {ι: Type*} (s: Finset ι) (a: ι → ℝ)
    (h : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1) : 1 - ∏ j ∈ s, (1 - a j) ≤ ∑ j ∈ s, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj]
    have hP : ∏ k ∈ s, (1 - a k) ≤ 1 :=
      prod_le_one₀ (fun k hk => by linarith [(h k (mem_insert_of_mem hk)).2])
        fun k hk => by linarith [(h k (mem_insert_of_mem hk)).1]
    have ih' := ih fun k hk => h k (mem_insert_of_mem hk)
    have h₀ := (h j (mem_insert_self j s)).1
    nlinarith [mul_le_mul_of_nonneg_left hP h₀]
theorem sum_biUnion_le_sum_sum {ι α: Type*} [DecidableEq α] (s: Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h₀ : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := sum_nonneg fun a _ => hf a
    linarith
theorem confActive_subset {x: ℝ} {d: Data K} {Y d₀: ℝ} (ω: Conf x d Y d₀) :
    confActive ω ⊆ bandPrimes x d := by
  intro p hp
  simp only [confActive, mem_biUnion, mem_image, mem_univ, true_and] at hp
  obtain ⟨j, i, h, rfl⟩ := hp
  exact mem_biUnion.2 ⟨i, mem_univ _, mem_band_of_mem_lists (mem_lists_of_state (ω j)) i h⟩
theorem card_confActive_le {x: ℝ} {d: Data K} {Y d₀: ℝ} (ω: Conf x d Y d₀) :
    (confActive ω).card ≤ (2 * momentPower x + 1) * (K * (padCount x + 1)) := by
  unfold confActive
  refine (card_biUnion_le_card_mul _ _ (K * (padCount x + 1)) fun j _ => ?_).trans (by simp)
  refine (card_biUnion_le_card_mul _ _ (padCount x + 1) fun i _ => ?_).trans (by simp)
  exact card_image_le.trans (by simp)
theorem sum_one_sub_confLineFactor_le {q: ℝ} (hq: 0 < q) (hq₁: q < 1) {x: ℝ}
    {d : Data K} {Y d₀ : ℝ} (ω : Conf x d Y d₀) {p : ℕ} (hp : p ∉ confActive ω) :
    ∑ l ∈ range (p + 1), (1 - confLineFactor q p ω l) ≤ 2 * momentPower x + 1 := by
  have hact : activeSet p ω = ∅ := by
    refine eq_empty_of_forall_notMem fun j hj => hp ?_
    obtain ⟨j', hj', rfl⟩ := mem_map.1 hj
    obtain ⟨i, h, hih⟩ := (mem_filter.1 hj').2
    simp only [confActive, mem_biUnion, mem_image, mem_univ, true_and]
    exact ⟨j', i, h, hih⟩
  have hlam : ∀ l, 1 - confLineFactor q p ω l ≤
      ∑ j ∈ range (2 * momentPower x + 1),
        if l = confLines p ω j then (1 : ℝ) else 0 := by
    intro l
    unfold confLineFactor
    rw [hact, prod_empty, one_mul, filter_true_of_mem fun j _ => notMem_empty j]
    refine (one_sub_prod_one_sub_le_sum _ _ fun j _ => ?_).trans (sum_le_sum fun j _ => ?_)
    · obtain ⟨h₀, h₁⟩ := dampDefect_mem_Icc hq hq₁ (2 * momentPower x) j
      split_ifs <;> constructor <;> linarith
    · obtain ⟨h₀, h₁⟩ := dampDefect_mem_Icc hq hq₁ (2 * momentPower x) j
      split_ifs <;> linarith
  calc ∑ l ∈ range (p + 1), (1 - confLineFactor q p ω l)
      ≤ ∑ l ∈ range (p + 1), ∑ j ∈ range (2 * momentPower x + 1),
          if l = confLines p ω j then (1 : ℝ) else 0 := sum_le_sum fun l _ => hlam l
    _ = ∑ j ∈ range (2 * momentPower x + 1), ∑ l ∈ range (p + 1),
          if l = confLines p ω j then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ j ∈ range (2 * momentPower x + 1), (1 : ℝ) := sum_le_sum fun j _ => by
          rw [sum_ite_eq']
          split_ifs <;> norm_num
    _ = 2 * momentPower x + 1 := by simp
theorem eventually_dampMass_le {q alo ahi: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (halo : 1 / 10 < alo) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, (∀ i, alo ≤ d.a i ∧ d.a i ≤ ahi) → ∀ Y d₀ : ℝ,
      ∀ ω : Conf x d Y d₀,
        dampMass x d (confActive ω) (fun p l => confLineFactor q p ω l) ≤
          K * (2 * momentPower x + 1) := by
  filter_upwards [eventually_harmonicMass_band halo.le] with x hx d hd Y d₀ ω
  have hterm : ∀ p ∈ bandPrimes x d \ confActive ω,
      ((p : ℝ) + 1)⁻¹ * ∑ l ∈ range (p + 1), (1 - confLineFactor q p ω l) ≤
        (2 * momentPower x + 1) * (1 / (p : ℝ)) := by
    intro p hp
    obtain ⟨hpb, hpa⟩ := mem_sdiff.1 hp
    obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hpb
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem_band hpi).pos
    have hinv : ((p : ℝ) + 1)⁻¹ ≤ 1 / (p : ℝ) := by
      rw [one_div]
      exact inv_anti₀ hp₀ (by linarith)
    have hs := sum_one_sub_confLineFactor_le hq hq₁ ω hpa
    have hs₀ : 0 ≤ ∑ l ∈ range (p + 1), (1 - confLineFactor q p ω l) :=
      sum_nonneg fun l _ => sub_nonneg.2 (confLineFactor_mem_Icc hq hq₁ p ω l).2
    calc ((p : ℝ) + 1)⁻¹ * ∑ l ∈ range (p + 1), (1 - confLineFactor q p ω l)
        ≤ (1 / (p : ℝ)) * (2 * momentPower x + 1) := mul_le_mul hinv hs hs₀ (by positivity)
      _ = (2 * momentPower x + 1) * (1 / (p : ℝ)) := mul_comm _ _
  have hharm : ∑ p ∈ bandPrimes x d, 1 / (p : ℝ) ≤ K := by
    calc ∑ p ∈ bandPrimes x d, 1 / (p : ℝ)
        ≤ ∑ i, ∑ p ∈ band x (d.a i), 1 / (p : ℝ) :=
          sum_biUnion_le_sum_sum _ _ _ fun p => by positivity
      _ ≤ ∑ _i : Fin K, (1 : ℝ) := sum_le_sum fun i _ => (hx (d.a i) (hd i).1).2
      _ = K := by simp
  calc dampMass x d (confActive ω) (fun p l => confLineFactor q p ω l)
      ≤ ∑ p ∈ bandPrimes x d \ confActive ω, (2 * momentPower x + 1) * (1 / (p : ℝ)) :=
        sum_le_sum hterm
    _ ≤ ∑ p ∈ bandPrimes x d, (2 * momentPower x + 1) * (1 / (p : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ => by positivity
    _ = (2 * momentPower x + 1) * ∑ p ∈ bandPrimes x d, 1 / (p : ℝ) := by rw [mul_sum]
    _ ≤ (2 * momentPower x + 1) * K := by gcongr
    _ = K * (2 * momentPower x + 1) := mul_comm _ _
theorem PosModel.norm_symOp_le (M: PosModel) {x: ℝ} {d: Data K} (s t: M.State x d) :
    ‖M.symOp x d s t‖ ≤ 1 := by
  unfold PosModel.symOp
  split_ifs
  · rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
  · simp
open scoped Classical in
theorem PosModel.card_filter_pos_le (M: PosModel) (x: ℝ) (d: Data K) (P: M.Pos) :
    (univ.filter fun t : M.State x d => t.1.1 = P).card ≤ (lists x d (padCount x)).card := by
  refine card_le_card_of_injOn (fun t => t.1.2) (fun t _ => ?_) fun t ht t' ht' h => ?_
  · exact (mem_product.1 (mem_filter.1 t.2).1).2
  · have hpos : t.1.1 = t'.1.1 := (mem_filter.1 ht).2.trans (mem_filter.1 ht').2.symm
    exact Subtype.ext (Prod.ext hpos h)
theorem PosModel.sum_norm_symOp_le (M: PosModel) {x: ℝ} {d: Data K} (s: M.State x d) :
    ∑ t, ‖M.symOp x d s t‖ ≤ (lists x d (padCount x)).card := by
  classical
  rw [← sum_filter_of_ne (p := fun t : M.State x d => t.1.1 = s.1.1) fun t _ h =>
    ((M.symOp_ne_zero_imp (norm_ne_zero_iff.1 h)).1).symm]
  calc ∑ t ∈ univ.filter (fun t : M.State x d => t.1.1 = s.1.1), ‖M.symOp x d s t‖
      ≤ ∑ t ∈ univ.filter (fun t : M.State x d => t.1.1 = s.1.1), (1 : ℝ) :=
        sum_le_sum fun t _ => M.norm_symOp_le s t
    _ ≤ (lists x d (padCount x)).card := by
        rw [sum_const, nsmul_one]
        exact_mod_cast M.card_filter_pos_le x d s.1.1
theorem PosModel.sum_norm_symOp_le' (M: PosModel) {x: ℝ} {d: Data K} (s: M.State x d) :
    ∑ t, ‖M.symOp x d t s‖ ≤ (lists x d (padCount x)).card := by
  classical
  rw [← sum_filter_of_ne (p := fun t : M.State x d => t.1.1 = s.1.1) fun t _ h =>
    (M.symOp_ne_zero_imp (norm_ne_zero_iff.1 h)).1]
  calc ∑ t ∈ univ.filter (fun t : M.State x d => t.1.1 = s.1.1), ‖M.symOp x d t s‖
      ≤ ∑ t ∈ univ.filter (fun t : M.State x d => t.1.1 = s.1.1), (1 : ℝ) :=
        sum_le_sum fun t _ => M.norm_symOp_le t s
    _ ≤ (lists x d (padCount x)).card := by
        rw [sum_const, nsmul_one]
        exact_mod_cast M.card_filter_pos_le x d s.1.1
theorem norm_arcIntegral_le_cube {A₀ x Y: ℝ} (hL: 0 ≤ Real.log x) (hY: 0 < Y) (n: ℤ) :
    ‖arcIntegral A₀ x Y n‖ ≤
      Real.log x ^ A₀ * Real.log x ^ A₀ * (4 * Real.log x ^ A₀ / Y) := by
  unfold arcIntegral
  set Λ := Real.log x ^ A₀
  have hΛ : 0 ≤ Λ := Real.rpow_nonneg hL A₀
  have hF : (⌊Λ⌋₊ : ℝ) ≤ Λ := Nat.floor_le hΛ
  have hint : ∀ k h : ℕ, ‖∫ θ in (-(2 * Λ / Y))..(2 * Λ / Y),
      Complex.exp (2 * π * Complex.I * ((((h : ℝ) / k + θ) * n : ℝ) : ℂ))‖ ≤ 4 * Λ / Y := by
    intro k h
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun θ _ => ?_).trans ?_
    · have he : 2 * π * Complex.I * ((((h : ℝ) / k + θ) * n : ℝ) : ℂ) =
          ((2 * π * (((h : ℝ) / k + θ) * n) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [he, Complex.norm_exp_ofReal_mul_I]
    · have h₀ : 0 ≤ 2 * Λ / Y := by positivity
      rw [one_mul, abs_of_nonneg (by linarith)]
      exact le_of_eq (by ring)
  calc ‖∑ k ∈ Icc 1 ⌊Λ⌋₊, ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k),
        ∫ θ in (-(2 * Λ / Y))..(2 * Λ / Y),
          Complex.exp (2 * π * Complex.I * ((((h : ℝ) / k + θ) * n : ℝ) : ℂ))‖
      ≤ ∑ k ∈ Icc 1 ⌊Λ⌋₊, ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k), 4 * Λ / Y :=
        (norm_sum_le _ _).trans (sum_le_sum fun k _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun h _ => hint k h))
    _ ≤ ∑ k ∈ Icc 1 ⌊Λ⌋₊, Λ * (4 * Λ / Y) := sum_le_sum fun k hk => by
        rw [sum_const, nsmul_eq_mul]
        have hk : ((((range k).filter fun h => Nat.Coprime h k).card : ℕ) : ℝ) ≤ Λ := by
          refine le_trans ?_ hF
          exact_mod_cast (card_filter_le _ _).trans ((card_range k).le.trans (mem_Icc.1 hk).2)
        gcongr
    _ ≤ Λ * Λ * (4 * Λ / Y) := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_assoc]
        gcongr
theorem abs_dyadicBump_le (y: ℝ): |dyadicBump y| ≤ 1 := by
  unfold dyadicBump
  have h₁ := Real.smoothTransition.nonneg (y - 1)
  have h₂ := Real.smoothTransition.le_one (y - 1)
  have h₃ := Real.smoothTransition.nonneg (y / 2 - 1)
  have h₄ := Real.smoothTransition.le_one (y / 2 - 1)
  rw [abs_le]
  constructor <;> linarith
theorem abs_plateau_le (t: ℝ): |plateau t| ≤ 1 := by
  unfold plateau
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _
theorem PosModel.norm_rowOp_one_le (M: PosModel) {A₀ x: ℝ} {d: Data K} {Y d₀ Ar: ℝ}
    (hd₀ : 0 < d₀) (hb : 0 < d.bandMass x) (hAr : ∀ n, ‖arcIntegral A₀ x Y n‖ ≤ Ar)
    (s s' : M.State x d) :
    ‖M.rowOp 1 A₀ x d Y d₀ s s'‖ ≤ (d.bandMass x)⁻¹ * (1 + Ar) := by
  have hAr₀ : 0 ≤ Ar := (norm_nonneg _).trans (hAr 0)
  unfold PosModel.rowOp
  by_cases hc : (∀ i (h : Fin (padCount x)), s'.1.2 i h.castSucc = s.1.2 i h.castSucc) ∧
      (∀ i i' h', s'.1.2 i (Fin.last _) ≠ s.1.2 i' h') ∧
      d₀ ≤ (padProd s.1.2 : ℝ) ∧ (padProd s.1.2 : ℝ) < 2 * d₀ ∧
      (padProd s.1.2 : ℤ) ∣ M.det s.1.1 s'.1.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    obtain ⟨-, -, hD₀, -, -⟩ := hc
    have hD : (0 : ℝ) < padProd s.1.2 := hd₀.trans_le hD₀
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [Real.one_rpow, mul_one, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (inv_pos.2 hb), abs_of_pos (div_pos hd₀ hD)]
      have hdD : d₀ / padProd s.1.2 ≤ 1 := (div_le_one hD).2 hD₀
      calc (d.bandMass x)⁻¹ * (d₀ / padProd s.1.2) * |dyadicBump (lastProd s.1.2 / Y)| *
            |dyadicBump (lastProd s'.1.2 / Y)| *
            |plateau ((M.det s.1.1 s'.1.1 / padProd s.1.2 : ℤ) / Y)|
          ≤ (d.bandMass x)⁻¹ * 1 * 1 * 1 * 1 := by
            gcongr
            exacts [abs_dyadicBump_le _, abs_dyadicBump_le _, abs_plateau_le _]
        _ = (d.bandMass x)⁻¹ := by ring
    · refine (norm_sub_le _ _).trans (add_le_add ?_ (hAr _))
      split_ifs <;> simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), norm_zero]
    positivity
theorem norm_confKernel_le {A₀ x: ℝ} {d: Data K} {Y d₀ Tm: ℝ}
    (hT : ∀ t t', ‖(squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ t t'‖ ≤ Tm)
    (s s' : (squareModel d Y d₀).State x d) :
    ‖confKernel A₀ x d Y d₀ s s'‖ ≤ ((lists x d (padCount x)).card : ℝ) ^ 2 * Tm := by
  have hTm : 0 ≤ Tm := (norm_nonneg _).trans (hT s s)
  have hrow : ∀ t', ‖∑ t, (squareModel d Y d₀).symOp x d s t *
      (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ t t'‖ ≤
        Tm * ∑ t, ‖(squareModel d Y d₀).symOp x d s t‖ := fun t' => by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
    rw [norm_mul, mul_comm Tm]
    exact mul_le_mul_of_nonneg_left (hT t t') (norm_nonneg _)
  have hS := (squareModel d Y d₀).sum_norm_symOp_le s
  have hS' := (squareModel d Y d₀).sum_norm_symOp_le' s'
  calc ‖confKernel A₀ x d Y d₀ s s'‖
      = ‖∑ t', (∑ t, (squareModel d Y d₀).symOp x d s t *
          (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ t t') *
          (squareModel d Y d₀).symOp x d t' s'‖ := by
        rw [confKernel, Matrix.mul_apply]
        simp only [Matrix.mul_apply]
    _ ≤ ∑ t', ‖∑ t, (squareModel d Y d₀).symOp x d s t *
          (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ t t'‖ *
          ‖(squareModel d Y d₀).symOp x d t' s'‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_mul _ _).le)
    _ ≤ ∑ t', Tm * (∑ t, ‖(squareModel d Y d₀).symOp x d s t‖) *
          ‖(squareModel d Y d₀).symOp x d t' s'‖ :=
        sum_le_sum fun t' _ => mul_le_mul_of_nonneg_right (hrow t') (norm_nonneg _)
    _ = Tm * (∑ t, ‖(squareModel d Y d₀).symOp x d s t‖) *
          ∑ t', ‖(squareModel d Y d₀).symOp x d t' s'‖ := by rw [← mul_sum]
    _ ≤ Tm * (lists x d (padCount x)).card * (lists x d (padCount x)).card :=
        mul_le_mul (mul_le_mul_of_nonneg_left hS hTm) hS' (sum_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg hTm (Nat.cast_nonneg _))
    _ = ((lists x d (padCount x)).card : ℝ) ^ 2 * Tm := by ring
theorem card_lists_le {x: ℝ} {d: Data K} {J: ℕ} {E: ℝ}
    (hE : ∀ i, ((band x (d.a i)).card : ℝ) ≤ E) :
    ((lists x d J).card : ℝ) ≤ E ^ (K * (J + 1)) := by
  classical
  have h := card_filter_le (Fintype.piFinset fun i =>
    Fintype.piFinset fun _ : Fin (J + 1) => band x (d.a i))
    (fun p => ∀ i, Function.Injective (p i))
  calc ((lists x d J).card : ℝ)
      ≤ ((Fintype.piFinset fun i =>
          Fintype.piFinset fun _ : Fin (J + 1) => band x (d.a i)).card : ℝ) := by
        unfold lists
        exact_mod_cast h
    _ = ∏ i : Fin K, ∏ _h : Fin (J + 1), ((band x (d.a i)).card : ℝ) := by
        simp [Fintype.card_piFinset]
    _ ≤ ∏ _i : Fin K, ∏ _h : Fin (J + 1), E :=
        prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _) fun i _ =>
          prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun _ _ => hE i
    _ = E ^ (K * (J + 1)) := by
        rw [prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul, mul_comm]
theorem listProd_le {x: ℝ} {d: Data K} {J: ℕ} {E: ℝ}
    (hE : ∀ i, ∀ p ∈ band x (d.a i), (p : ℝ) ≤ E) {p : Lists K J} (hp : p ∈ lists x d J) :
    (listProd p : ℝ) ≤ E ^ (K * (J + 1)) := by
  unfold listProd
  push_cast
  calc ∏ i, ∏ h, (p i h : ℝ) ≤ ∏ _i : Fin K, ∏ _h : Fin (J + 1), E :=
        prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _) fun i _ =>
          prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun h _ =>
            hE i _ (mem_band_of_mem_lists hp i h)
    _ = E ^ (K * (J + 1)) := by
        rw [prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul, mul_comm]
open scoped Classical in
theorem sum_norm_confCoeff_le_of_bounds {A₀ x: ℝ} {d: Data K} {Y d₀ W Tm B: ℝ}
    (hY : 0 < Y) (hd₀ : 0 < d₀) (hHm : 0 < d.Hm) (hR : 0 < momentPower x)
    (hW : 1 ≤ W) (hcard : ((lists x d (padCount x)).card : ℝ) ≤ W)
    (hprod : ∀ p ∈ lists x d (padCount x), (listProd p : ℝ) ≤ W)
    (hT : ∀ t t', ‖(squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ t t'‖ ≤ Tm)
    (hB : 2560 * (2 * momentPower x) * W ^ 2 + 16 ≤ B) :
    ∑ ω ∈ univ.filter (fun ω : Conf x d Y d₀ => ConfLive ω), ‖confCoeff A₀ x d Y d₀ ω‖ ≤
      ((2 * B + 1) ^ 2 * W) ^ (2 * momentPower x + 1) *
        (stateMass x d * (W ^ 2 * Tm) ^ (2 * momentPower x)) := by
  have hB₀ : 0 ≤ B := by
    have : 0 ≤ 2560 * (2 * (momentPower x : ℝ)) * W ^ 2 := by positivity
    linarith
  set T := univ.filter fun s : (squareModel d Y d₀).State x d =>
    |(s.1.1.1.1 : ℝ)| ≤ B ∧ |(s.1.1.1.2 : ℝ)| ≤ B
  set I := Icc (-⌊B⌋) ⌊B⌋
  have hI : (I.card : ℝ) ≤ 2 * B + 1 := by
    have hfl := Int.floor_nonneg.2 hB₀
    have h₁ : (I.card : ℤ) = ⌊B⌋ + 1 - -⌊B⌋ := Int.card_Icc_of_le _ _ (by omega)
    have h₂ : ((I.card : ℤ) : ℝ) = (I.card : ℝ) := Int.cast_natCast _
    rw [← h₂, h₁]
    push_cast
    linarith [Int.floor_le B]
  have hmemI : ∀ a : ℤ, |(a : ℝ)| ≤ B → a ∈ I := fun a ha => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 ha
    have h₃ := Int.le_floor.2 (show ((-a : ℤ) : ℝ) ≤ B by push_cast; linarith)
    exact mem_Icc.2 ⟨by omega, Int.le_floor.2 h₂⟩
  have hcardT : (T.card : ℝ) ≤ (2 * B + 1) ^ 2 * W := by
    have hle : T.card ≤ ((I ×ˢ I) ×ˢ lists x d (padCount x)).card := by
      refine card_le_card_of_injOn (fun s => (s.1.1.1, s.1.2)) (fun s hs => ?_)
        fun s _ s' _ h => ?_
      · obtain ⟨h₁, h₂⟩ := (mem_filter.1 hs).2
        exact mem_product.2 ⟨mem_product.2 ⟨hmemI _ h₁, hmemI _ h₂⟩, mem_lists_of_state s⟩
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
        exact Subtype.ext (Prod.ext (Subtype.ext h₁) h₂)
    rw [card_product, card_product] at hle
    calc (T.card : ℝ) ≤ ((I.card * I.card * (lists x d (padCount x)).card : ℕ) : ℝ) := by
          exact_mod_cast hle
      _ = I.card * I.card * (lists x d (padCount x)).card := by push_cast; ring
      _ ≤ (2 * B + 1) * (2 * B + 1) * W := by gcongr
      _ = (2 * B + 1) ^ 2 * W := by ring
  have hsub : (univ.filter fun ω : Conf x d Y d₀ => ConfLive ω).filter
      (fun ω => ‖confCoeff A₀ x d Y d₀ ω‖ ≠ 0) ⊆ Fintype.piFinset fun _ => T := by
    intro ω hω
    obtain ⟨hω₁, hω₂⟩ := mem_filter.1 hω
    have hlive := (mem_filter.1 hω₁).2
    have hc := norm_ne_zero_iff.1 hω₂
    obtain ⟨-, -, hd₀l, hYl⟩ := confCoeff_ne_zero_imp hY hd₀ hR hc
    have hl := hprod _ (mem_lists_of_state (ω 0))
    have hH : d₀ * Y ≤ W ^ 2 := by
      rw [sq]
      exact mul_le_mul (hd₀l.trans hl) (hYl.le.trans hl) hY.le (by linarith)
    refine Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨mem_univ _, ?_⟩
    obtain ⟨h₂, h₁⟩ := tube_of_live hY hd₀ hHm hR hc hlive j
    have hNH : 2560 * (2 * (momentPower x : ℝ)) * (d₀ * Y) ≤
        2560 * (2 * momentPower x) * W ^ 2 := by gcongr
    constructor <;> linarith
  have hcardS : (((univ.filter fun ω : Conf x d Y d₀ => ConfLive ω).filter
      (fun ω => ‖confCoeff A₀ x d Y d₀ ω‖ ≠ 0)).card : ℝ) ≤
        ((2 * B + 1) ^ 2 * W) ^ (2 * momentPower x + 1) := by
    have h := card_le_card hsub
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at h
    calc _ ≤ ((T.card ^ (2 * momentPower x + 1) : ℕ) : ℝ) := by exact_mod_cast h
      _ = (T.card : ℝ) ^ (2 * momentPower x + 1) := by push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hcardT _
  have hsm : 0 ≤ stateMass x d := by
    unfold stateMass Data.bandMass harmonicMass
    positivity
  have hcoef : ∀ ω : Conf x d Y d₀,
      ‖confCoeff A₀ x d Y d₀ ω‖ ≤ stateMass x d * (W ^ 2 * Tm) ^ (2 * momentPower x) := by
    intro ω
    have hTm : 0 ≤ Tm := (norm_nonneg _).trans (hT (ω 0) (ω 0))
    have hκ : ∀ j : Fin (2 * momentPower x),
        ‖confKernel A₀ x d Y d₀ (ω j.castSucc) (ω j.succ)‖ ≤ W ^ 2 * Tm := fun j =>
      (norm_confKernel_le hT _ _).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hTm)
    have hite : ‖(if (ω 0).1.1.1 = (1, 0) ∧ (ω (Fin.last _)).1.1.1 = (1, 0) then (1 : ℂ)
        else 0)‖ ≤ 1 := by
      split_ifs <;> simp
    unfold confCoeff
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsm, norm_prod]
    calc stateMass x d *
          ‖(if (ω 0).1.1.1 = (1, 0) ∧ (ω (Fin.last _)).1.1.1 = (1, 0) then (1 : ℂ) else 0)‖ *
          ∏ j : Fin (2 * momentPower x), ‖confKernel A₀ x d Y d₀ (ω j.castSucc) (ω j.succ)‖
        ≤ stateMass x d * 1 * ∏ _j : Fin (2 * momentPower x), W ^ 2 * Tm :=
          mul_le_mul (mul_le_mul_of_nonneg_left hite hsm)
            (prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hκ j)
            (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = stateMass x d * (W ^ 2 * Tm) ^ (2 * momentPower x) := by
          rw [prod_const, card_univ, Fintype.card_fin, mul_one]
  have hmax : 0 ≤ stateMass x d * (W ^ 2 * Tm) ^ (2 * momentPower x) :=
    mul_nonneg hsm ((even_two_mul _).pow_nonneg _)
  rw [← sum_filter_ne_zero]
  calc _ ≤ ((univ.filter fun ω : Conf x d Y d₀ => ConfLive ω).filter
          (fun ω => ‖confCoeff A₀ x d Y d₀ ω‖ ≠ 0)).card •
          (stateMass x d * (W ^ 2 * Tm) ^ (2 * momentPower x)) :=
        sum_le_card_nsmul _ _ _ fun ω _ => hcoef ω
    _ = _ := nsmul_eq_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hcardS hmax
theorem eventually_mul_rpow_le_exp (c A: ℝ) :
    ∀ᶠ x : ℝ in atTop, c * Real.log x ^ A ≤ Real.exp (Real.log x ^ (1 / 5 : ℝ)) := by
  have hexp := (tendsto_exp_div_rpow_atTop (5 * A)).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp Real.tendsto_log_atTop)
  filter_upwards [hexp.eventually_ge_atTop c, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hL
  have hx' : c ≤ Real.exp (Real.log x ^ (1 / 5 : ℝ)) / (Real.log x ^ (1 / 5 : ℝ)) ^ (5 * A) :=
    hx
  rw [← Real.rpow_mul (by linarith), show 1 / 5 * (5 * A) = A by ring,
    le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) A)] at hx'
  exact hx'
theorem budget_exponent_le {L: ℝ} (hL: 1 ≤ L) (K R J: ℕ)
    (hR : (R : ℝ) ≤ L ^ (1 / 2 : ℝ) / 2 + 1) (hJ : (J : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (hK : 8 * (16 * (K : ℝ) + 3) ≤ L ^ (3 / 100 : ℝ)) :
    (((2 + 10 * (K * (J + 1))) * (2 * R + 1) +
        (K * (J + 1) + (4 * (K * (J + 1)) + K + 1) * (2 * R)) : ℕ) : ℝ) *
        L ^ (1 / 5 : ℝ) ≤ L ^ (74 / 100 : ℝ) := by
  have hL₀ : 0 < L := by linarith
  have ha := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hb := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have hc := Real.rpow_nonneg hL₀.le (1 / 5 : ℝ)
  have hK₀ : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hR₀ : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hJ₀ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  push_cast
  have hZ : (2 + 10 * (K * (J + 1 : ℝ))) * (2 * R + 1) +
      (K * (J + 1) + (4 * (K * (J + 1)) + K + 1) * (2 * R)) ≤
        (2 * R + 1) * (J + 1) * (16 * K + 3) := by
    nlinarith [mul_nonneg (mul_nonneg hK₀ hR₀) hJ₀, mul_nonneg hR₀ hJ₀, mul_nonneg hK₀ hJ₀,
      mul_nonneg hK₀ hR₀]
  have hN : (2 * R + 1 : ℝ) ≤ 4 * L ^ (1 / 2 : ℝ) := by linarith
  have hM : (J + 1 : ℝ) ≤ 2 * L ^ (1 / 100 : ℝ) := by linarith
  have hpow : L ^ (1 / 2 : ℝ) * L ^ (1 / 100 : ℝ) * L ^ (1 / 5 : ℝ) * L ^ (3 / 100 : ℝ) =
      L ^ (74 / 100 : ℝ) := by
    rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
    norm_num
  calc ((2 + 10 * (K * (J + 1 : ℝ))) * (2 * R + 1) +
        (K * (J + 1) + (4 * (K * (J + 1)) + K + 1) * (2 * R))) * L ^ (1 / 5 : ℝ)
      ≤ ((2 * R + 1) * (J + 1) * (16 * K + 3)) * L ^ (1 / 5 : ℝ) := by gcongr
    _ ≤ (4 * L ^ (1 / 2 : ℝ) * (2 * L ^ (1 / 100 : ℝ)) * (16 * K + 3)) * L ^ (1 / 5 : ℝ) := by
        gcongr
    _ = L ^ (1 / 2 : ℝ) * L ^ (1 / 100 : ℝ) * L ^ (1 / 5 : ℝ) * (8 * (16 * K + 3)) := by ring
    _ ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 100 : ℝ) * L ^ (1 / 5 : ℝ) * L ^ (3 / 100 : ℝ) := by
        gcongr
    _ = L ^ (74 / 100 : ℝ) := hpow
open scoped Classical in
theorem eventually_sum_norm_confCoeff_le {C CX alo ahi g: ℝ} (halo: 1 / 10 < alo)
    (hahi : ahi < 1 / 5) (A₀ : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∑ ω ∈ univ.filter (fun ω : Conf x d (2 ^ j) (2 ^ k) => ConfLive ω),
          ‖confCoeff A₀ x d (2 ^ j) (2 ^ k) ω‖ ≤
        Real.exp (Real.log x ^ (74 / 100 : ℝ)) := by
  have hK3 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 100)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop (8 * (16 * (K : ℝ) + 3))
  filter_upwards [eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_harmonicMass_band halo.le, eventually_mul_rpow_le_exp 20000 (1 / 2),
    eventually_mul_rpow_le_exp 8 (3 * A₀), hK3] with x hx hL hmass hNP hAP hK d hd j k
  have hK' : 8 * (16 * (K : ℝ) + 3) ≤ Real.log x ^ (3 / 100 : ℝ) := hK
  have hL₀ : 0 < Real.log x := by linarith
  set P := Real.exp (Real.log x ^ (1 / 5 : ℝ)) with hPdef
  have hP₂ : 2 ≤ P := by
    have := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1 / 5)
    linarith [Real.add_one_le_exp (Real.log x ^ (1 / 5 : ℝ))]
  have hP₁ : 1 ≤ P := by linarith
  have hexp : ∀ i, Real.exp (2 * Real.log x ^ d.a i) ≤ P ^ 2 := fun i => by
    have := Real.rpow_le_rpow_of_exponent_le hL ((hd.window i).2.trans hahi.le)
    rw [sq, hPdef, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hband : ∀ i, ∀ p ∈ band x (d.a i), (p : ℝ) ≤ P ^ 2 := fun i p hp =>
    (le_exp_of_mem_band hp).trans (hexp i)
  have hcardb : ∀ i, ((band x (d.a i)).card : ℝ) ≤ P ^ 2 := fun i =>
    (card_band_le x (d.a i)).trans (hexp i)
  set M := padCount x + 1
  set W := (P ^ 2) ^ (K * M)
  have hW : 1 ≤ W := one_le_pow₀ (by nlinarith)
  have hb : (1 / 2 : ℝ) ^ K ≤ d.bandMass x := by
    calc (1 / 2 : ℝ) ^ K = ∏ _i : Fin K, (1 / 2 : ℝ) := by simp
      _ ≤ d.bandMass x := prod_le_prod₀ (fun _ _ => by norm_num) fun i _ =>
          (hmass (d.a i) (hd.window i).1).1
  have hbpos : 0 < d.bandMass x := lt_of_lt_of_le (by positivity) hb
  have hbinv : (d.bandMass x)⁻¹ ≤ P ^ K := by
    calc (d.bandMass x)⁻¹ ≤ ((1 / 2 : ℝ) ^ K)⁻¹ := inv_anti₀ (by positivity) hb
      _ = 2 ^ K := by rw [one_div, inv_pow, inv_inv]
      _ ≤ P ^ K := pow_le_pow_left₀ (by norm_num) hP₂ K
  have hY : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hd₀ : (0 : ℝ) < 2 ^ k := by positivity
  set Λ := Real.log x ^ A₀
  have hΛ : 0 ≤ Λ := Real.rpow_nonneg hL₀.le A₀
  have hΛ3 : Λ * Λ * Λ = Real.log x ^ (3 * A₀) := by
    rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
    ring_nf
  have hAr : Λ * Λ * (4 * Λ / 2 ^ j) ≤ 4 * Real.log x ^ (3 * A₀) := by
    rw [← hΛ3]
    have : 4 * Λ / 2 ^ j ≤ 4 * Λ := div_le_self (by positivity) hY
    calc Λ * Λ * (4 * Λ / 2 ^ j) ≤ Λ * Λ * (4 * Λ) := by gcongr
      _ = 4 * (Λ * Λ * Λ) := by ring
  have hT := fun t t' => (squareModel d (2 ^ j) (2 ^ k)).norm_rowOp_one_le hd₀ hbpos
    (fun n => norm_arcIntegral_le_cube (A₀ := A₀) hL₀.le (by positivity : (0 : ℝ) < 2 ^ j) n) t t'
  have hTm₀ : 0 ≤ (d.bandMass x)⁻¹ * (1 + Λ * Λ * (4 * Λ / 2 ^ j)) := by positivity
  have hTm : (d.bandMass x)⁻¹ * (1 + Λ * Λ * (4 * Λ / 2 ^ j)) ≤ P ^ K * P := by
    have : 1 + Λ * Λ * (4 * Λ / 2 ^ j) ≤ P := by linarith
    exact mul_le_mul hbinv this (by positivity) (by positivity)
  have hR : 0 < momentPower x := Nat.ceil_pos.2 (by positivity)
  have hHm : 0 < d.Hm := (Real.rpow_pos_of_pos hx _).trans_le hd.Hm_ge
  have hmain := sum_norm_confCoeff_le_of_bounds (A₀ := A₀) (by positivity) hd₀ hHm hR hW
    (card_lists_le hcardb) (fun p hp => listProd_le hband hp) hT
    (B := (2560 * (2 * momentPower x) + 16) * W ^ 2) (by nlinarith)
  refine hmain.trans ?_
  have hmp : (momentPower x : ℝ) ≤ Real.log x ^ (1 / 2 : ℝ) / 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hsqrt := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hW2 : 1 ≤ W ^ 2 := one_le_pow₀ hW
  have h2B : 2 * ((2560 * (2 * momentPower x) + 16) * W ^ 2) + 1 ≤ P * W ^ 2 := by
    have : 10240 * (momentPower x : ℝ) + 33 ≤ P := by linarith
    nlinarith
  have hsm : stateMass x d ≤ (P ^ K) ^ M :=
    pow_le_pow_left₀ (inv_nonneg.2 hbpos.le) hbinv M
  have hZ : ((P * W ^ 2) ^ 2 * W) ^ (2 * momentPower x + 1) *
      ((P ^ K) ^ M * (W ^ 2 * (P ^ K * P)) ^ (2 * momentPower x)) =
        P ^ ((2 + 10 * (K * M)) * (2 * momentPower x + 1) +
          (K * M + (4 * (K * M) + K + 1) * (2 * momentPower x))) := by
    simp only [W]
    ring
  calc ((2 * ((2560 * (2 * momentPower x) + 16) * W ^ 2) + 1) ^ 2 * W) ^
        (2 * momentPower x + 1) * (stateMass x d *
          (W ^ 2 * ((d.bandMass x)⁻¹ * (1 + Λ * Λ * (4 * Λ / 2 ^ j)))) ^ (2 * momentPower x))
      ≤ ((P * W ^ 2) ^ 2 * W) ^ (2 * momentPower x + 1) *
          ((P ^ K) ^ M * (W ^ 2 * (P ^ K * P)) ^ (2 * momentPower x)) := by
        have hsm₀ : 0 ≤ stateMass x d := pow_nonneg (inv_nonneg.2 hbpos.le) _
        gcongr
    _ = P ^ ((2 + 10 * (K * M)) * (2 * momentPower x + 1) +
          (K * M + (4 * (K * M) + K + 1) * (2 * momentPower x))) := hZ
    _ = Real.exp (((2 + 10 * (K * M)) * (2 * momentPower x + 1) +
          (K * M + (4 * (K * M) + K + 1) * (2 * momentPower x)) : ℕ) *
            Real.log x ^ (1 / 5 : ℝ)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log x ^ (74 / 100 : ℝ)) :=
        Real.exp_le_exp.2 (budget_exponent_le hL K (momentPower x) (padCount x) hmp
          (Nat.floor_le (by positivity)) hK')
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
theorem lineAverage_sum (x: ℝ) (d: Data K) {ι: Type*} (s: Finset ι)
    (F : ι → (ℕ → ℕ) → ℂ) :
    lineAverage x d (fun ℓ => ∑ i ∈ s, F i ℓ) = ∑ i ∈ s, lineAverage x d (F i) := by
  simp only [lineAverage, mul_sum]
  rw [sum_comm]
theorem lineAverage_const_mul (x: ℝ) (d: Data K) (c: ℂ) (F: (ℕ → ℕ) → ℂ) :
    lineAverage x d (fun ℓ => c * F ℓ) = c * lineAverage x d F := by
  simp only [lineAverage, ← mul_sum]
  ring
def confDiff (q x: ℝ) (d: Data K) (Y d₀: ℝ) (n: ℕ) (ω: Conf x d Y d₀): ℂ :=
  ((d₀ * Y * d.Hm * d.Hn : ℝ) : ℂ)⁻¹ * ∑ P₀ ∈ positions d Y d₀,
      (confInd x d Y d₀ ω P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) : ℂ) *
        ∏ p ∈ bandPrimes x d, (confLineFactor q p ω (rootLines P₀ p) : ℂ) -
    (primitiveDensity : ℂ) * (((n : ℂ) ^ 3)⁻¹ * ∑ i ∈ cubeIndices n,
      (confInd x d Y d₀ ω (d₀ * Y * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n))
        (i.2.2 / n) : ℂ) *
        lineAverage x d (fun ℓ => ∏ p ∈ bandPrimes x d, (confLineFactor q p ω (ℓ p) : ℂ)))
theorem sub_eq_sum_confDiff {q A₀ x: ℝ} (hq: 0 < q) {d: Data K} {Y d₀: ℝ}
    (hU : 0 < d₀ * Y * d.Hm) (hV : 0 ≤ d.Hn) (hR : 0 < momentPower x)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) (n : ℕ) :
    ((d₀ * Y * d.Hm * d.Hn : ℝ) : ℂ)⁻¹ * detMoment q A₀ x d Y d₀ -
        (primitiveDensity : ℂ) * (((n : ℂ) ^ 3)⁻¹ * ∑ i ∈ cubeIndices n,
          lineAverage x d fun ℓ => rootMoment q A₀ x d Y d₀ (d₀ * Y * d.Hm * (1 + i.1 / n))
            (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n) ℓ) =
      ∑ ω : Conf x d Y d₀, confCoeff A₀ x d Y d₀ ω * confDiff q x d Y d₀ n ω := by
  rw [detMoment_eq_sum_rootMoment q A₀ x hU hV]
  simp only [rootMoment_eq_sum_conf hq hR hdisj, lineAverage_sum, lineAverage_const_mul]
  simp only [confDiff, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem confDiff_eq_zero_of_not_live (q x: ℝ) (d: Data K) {Y d₀: ℝ}
    (hU : 0 < d₀ * Y * d.Hm) (hV : 0 < d.Hn) {n : ℕ} (hn : 1 ≤ n) (ω : Conf x d Y d₀)
    (hω : ¬ ConfLive ω) : confDiff q x d Y d₀ n ω = 0 := by
  simp only [ConfLive, not_exists, not_and, not_not] at hω
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ P₀ ∈ positions d Y d₀,
      (confInd x d Y d₀ ω P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) : ℂ) *
        ∏ p ∈ bandPrimes x d, (confLineFactor q p ω (rootLines P₀ p) : ℂ) = 0 := by
    intro P₀ hP₀
    obtain ⟨-, hP₁, hP₁', hP₂, hP₂'⟩ := (Reindex.mem_positions_iff hU hV.le).1 hP₀
    have hu : (0 : ℝ) < P₀.1 := by exact_mod_cast Reindex.pos_of_mem hU hV.le hP₀
    have hc : (rootC P₀.1 P₀.2 : ℝ) < P₀.1 := by
      exact_mod_cast RootResidue.rootC_lt (Reindex.pos_of_mem hU hV.le hP₀) P₀.2
    rw [hω _ _ _ hP₁ hP₁' hP₂ hP₂' (by positivity) ((div_le_one hu).2 hc.le),
      Complex.ofReal_zero, zero_mul]
  have hcube : ∀ i ∈ cubeIndices n,
      (confInd x d Y d₀ ω (d₀ * Y * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n))
        (i.2.2 / n) : ℂ) *
        lineAverage x d (fun ℓ => ∏ p ∈ bandPrimes x d, (confLineFactor q p ω (ℓ p) : ℂ)) =
        0 := by
    intro i hi
    obtain ⟨hi₁, hi₂, hi₃⟩ : i.1 < 15 * n ∧ i.2.1 < n ∧ i.2.2 < n := by
      simpa [cubeIndices] using hi
    have h₁ : (i.1 : ℝ) / n ≤ 15 := (div_le_iff₀ hn₀).2 (by exact_mod_cast hi₁.le)
    have h₂ : (i.2.1 : ℝ) / n ≤ 1 := (div_le_one hn₀).2 (by exact_mod_cast hi₂.le)
    have h₃ : (i.2.2 : ℝ) / n ≤ 1 := (div_le_one hn₀).2 (by exact_mod_cast hi₃.le)
    have h₁₀ : (0 : ℝ) ≤ i.1 / n := by positivity
    have h₂₀ : (0 : ℝ) ≤ i.2.1 / n := by positivity
    rw [hω _ _ _ (le_mul_of_one_le_right hU.le (by linarith))
      (by rw [mul_comm 16]; exact mul_le_mul_of_nonneg_left (by linarith) hU.le)
      (le_mul_of_one_le_right hV.le (by linarith))
      (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (by linarith) hV.le)
      (by positivity) h₃, Complex.ofReal_zero, zero_mul]
  rw [confDiff, sum_eq_zero hpos, sum_eq_zero hcube, mul_zero, mul_zero, mul_zero, sub_zero]
open scoped Classical in
theorem norm_sub_le_of_conf {q A₀ x: ℝ} (hq: 0 < q) {d: Data K} {Y d₀: ℝ}
    (hU : 0 < d₀ * Y * d.Hm) (hV : 0 < d.Hn) (hR : 0 < momentPower x)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) {n : ℕ} (hn : 1 ≤ n)
    {M ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∑ ω ∈ univ.filter (fun ω : Conf x d Y d₀ => ConfLive ω),
      ‖confCoeff A₀ x d Y d₀ ω‖ ≤ M)
    (hD : ∀ ω : Conf x d Y d₀, ConfLive ω → confCoeff A₀ x d Y d₀ ω ≠ 0 →
      ‖confDiff q x d Y d₀ n ω‖ ≤ ε) :
    ‖((d₀ * Y * d.Hm * d.Hn : ℝ) : ℂ)⁻¹ * detMoment q A₀ x d Y d₀ -
        (primitiveDensity : ℂ) * (((n : ℂ) ^ 3)⁻¹ * ∑ i ∈ cubeIndices n,
          lineAverage x d fun ℓ => rootMoment q A₀ x d Y d₀ (d₀ * Y * d.Hm * (1 + i.1 / n))
            (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n) ℓ)‖ ≤ M * ε := by
  rw [sub_eq_sum_confDiff hq hU hV.le hR hdisj n]
  calc ‖∑ ω : Conf x d Y d₀, confCoeff A₀ x d Y d₀ ω * confDiff q x d Y d₀ n ω‖
      ≤ ∑ ω : Conf x d Y d₀, ‖confCoeff A₀ x d Y d₀ ω‖ * ‖confDiff q x d Y d₀ n ω‖ :=
        (norm_sum_le _ _).trans_eq (sum_congr rfl fun ω _ => norm_mul _ _)
    _ = ∑ ω ∈ univ.filter (fun ω : Conf x d Y d₀ => ConfLive ω),
          ‖confCoeff A₀ x d Y d₀ ω‖ * ‖confDiff q x d Y d₀ n ω‖ := by
        rw [sum_filter]
        refine sum_congr rfl fun ω _ => ?_
        split_ifs with hω
        · rfl
        · rw [confDiff_eq_zero_of_not_live q x d hU hV hn ω hω, norm_zero, mul_zero]
    _ ≤ ∑ ω ∈ univ.filter (fun ω : Conf x d Y d₀ => ConfLive ω),
          ‖confCoeff A₀ x d Y d₀ ω‖ * ε := by
        refine sum_le_sum fun ω hω => ?_
        by_cases hc : confCoeff A₀ x d Y d₀ ω = 0
        · rw [hc, norm_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hD ω (mem_filter.1 hω).2 hc) (norm_nonneg _)
    _ ≤ M * ε := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hM hε
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Real
theorem mul_exp_le_exp_neg_div_four {c y τ: ℝ} (hc: 0 ≤ c)
    (h : y + τ + Real.log (4 * c + 1) ≤ 0) : c * Real.exp y ≤ Real.exp (-τ) / 4 := by
  have h1 : (4 * c + 1) * Real.exp y ≤ Real.exp (-τ) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * c + 1), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : 0 < Real.exp y := Real.exp_pos y
  nlinarith
theorem add_mul_pow_le_pow_div {ℓ A B: ℝ} (hA: 0 ≤ A) (hℓ: 1 ≤ ℓ)
    (h : 40 * (A + B) ≤ ℓ) : A + B * ℓ ^ 96 ≤ ℓ ^ 99 / 40 := by
  have h96 : 1 ≤ ℓ ^ 96 := one_le_pow₀ hℓ
  have h3 : ℓ ≤ ℓ ^ 3 := le_self_pow₀ hℓ (by norm_num)
  have h1 : 40 * (A + B) * ℓ ^ 96 ≤ ℓ ^ 3 * ℓ ^ 96 :=
    mul_le_mul_of_nonneg_right (h.trans h3) (by positivity)
  have h2 : A * 1 ≤ A * ℓ ^ 96 := mul_le_mul_of_nonneg_left h96 hA
  have h4 : ℓ ^ 99 = ℓ ^ 3 * ℓ ^ 96 := by ring
  rw [h4]
  linarith
set_option maxRecDepth 4096 in
theorem budget_gap (K: ℕ) {ℓ σ: ℝ} (hℓK: 4 * Real.exp 4 * K ≤ ℓ) (hℓ241: 241 ≤ ℓ)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ K * (ℓ ^ 50 + 3)) :
    Real.exp (ℓ ^ 74) * (15 * (4 * σ ^ ⌈ℓ ^ 76⌉₊ / ((⌈ℓ ^ 76⌉₊).factorial : ℝ))) ≤
      Real.exp (-ℓ ^ 76) / 4 := by
  have hℓ : 1 ≤ ℓ := by linarith
  set τ := ℓ ^ 76 with hτ
  set T := ⌈τ⌉₊ with hT
  have hτT : τ ≤ T := Nat.le_ceil τ
  have hℓτ : ℓ ≤ τ := le_self_pow₀ hℓ (by norm_num)
  have h74 : ℓ ^ 74 ≤ τ := pow_le_pow_right₀ hℓ (by norm_num)
  have hT0 : (0 : ℝ) < T := by linarith
  have h1 : σ ^ T / (T.factorial : ℝ) ≤ (Real.exp 1 * σ / T) ^ T := by
    have hf := Real.pow_div_factorial_le_exp (x := (T : ℝ)) hT0.le T
    calc σ ^ T / (T.factorial : ℝ) = (σ / T) ^ T * ((T : ℝ) ^ T / T.factorial) := by
          rw [div_pow]; field_simp
      _ ≤ (σ / T) ^ T * Real.exp T :=
          mul_le_mul_of_nonneg_left hf (pow_nonneg (div_nonneg hσ0 hT0.le) T)
      _ = (Real.exp 1 * σ / T) ^ T := by
          rw [← Real.exp_one_pow, ← mul_pow]
          exact congrArg (fun z : ℝ => z ^ T) (show σ / T * Real.exp 1 = Real.exp 1 * σ / T by ring)
  have h2 : Real.exp 1 * σ / T ≤ Real.exp (-3) := by
    rw [div_le_iff₀ hT0]
    have hσ4 : σ ≤ K * (4 * ℓ ^ 50) := by
      have : (1 : ℝ) ≤ ℓ ^ 50 := one_le_pow₀ hℓ
      calc σ ≤ K * (ℓ ^ 50 + 3) := hσ
        _ ≤ K * (4 * ℓ ^ 50) := by gcongr; linarith
    have h51 : ℓ * ℓ ^ 50 ≤ τ := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hℓ (by norm_num)
    have he : Real.exp 1 = Real.exp (-3) * Real.exp 4 := by
      rw [← Real.exp_add]; norm_num
    calc Real.exp 1 * σ ≤ Real.exp 1 * (K * (4 * ℓ ^ 50)) := by gcongr
      _ = Real.exp (-3) * ((4 * Real.exp 4 * K) * ℓ ^ 50) := by rw [he]; ring
      _ ≤ Real.exp (-3) * (ℓ * ℓ ^ 50) := by gcongr
      _ ≤ Real.exp (-3) * τ := by gcongr
      _ ≤ Real.exp (-3) * T := by gcongr
  have h3 : σ ^ T / (T.factorial : ℝ) ≤ Real.exp (T * (-3)) := by
    rw [Real.exp_nat_mul]
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2 T)
  have hlog : Real.log (4 * 60 + 1) ≤ 240 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 * 60 + 1)
    linarith
  calc Real.exp (ℓ ^ 74) * (15 * (4 * σ ^ T / (T.factorial : ℝ))) =
        60 * (Real.exp (ℓ ^ 74) * (σ ^ T / (T.factorial : ℝ))) := by ring
    _ ≤ 60 * (Real.exp (ℓ ^ 74) * Real.exp (T * (-3))) := by gcongr
    _ = 60 * Real.exp (ℓ ^ 74 + T * (-3)) := by rw [Real.exp_add]
    _ ≤ Real.exp (-τ) / 4 := mul_exp_le_exp_neg_div_four (by norm_num) (by linarith)
theorem budget_faces {ℓ m U V: ℝ} (hℓ: 1 ≤ ℓ) (hm: Real.exp (ℓ ^ 99) ≤ m) (hU: m ≤ U)
    (hV : m ≤ V) (h : 2 * ℓ ^ 96 + Real.log 81 ≤ ℓ ^ 99) :
    Real.exp (ℓ ^ 74) * ((16 * U + 2 * V + 2) / (U * V)) ≤ Real.exp (-ℓ ^ 76) / 4 := by
  have hm1 : 1 ≤ m := (Real.one_le_exp (by positivity)).trans hm
  have hU1 : 1 ≤ U := hm1.trans hU
  have hV1 : 1 ≤ V := hm1.trans hV
  have hmexp : 1 / m ≤ Real.exp (-ℓ ^ 99) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hm
  have h1 : (16 * U + 2 * V + 2) / (U * V) ≤ 20 * (1 / m) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ U) (by linarith : (0 : ℝ) ≤ V - m),
      mul_nonneg (by linarith : (0 : ℝ) ≤ V) (by linarith : (0 : ℝ) ≤ U - m),
      mul_nonneg (by linarith : (0 : ℝ) ≤ V) (by linarith : (0 : ℝ) ≤ U - 1)]
  have h74 : ℓ ^ 74 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ (by norm_num)
  have h76 : ℓ ^ 76 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ (by norm_num)
  calc Real.exp (ℓ ^ 74) * ((16 * U + 2 * V + 2) / (U * V)) ≤
        Real.exp (ℓ ^ 74) * (20 * Real.exp (-ℓ ^ 99)) := by gcongr; exact h1.trans (by gcongr)
    _ = 20 * Real.exp (ℓ ^ 74 + -ℓ ^ 99) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (-ℓ ^ 76) / 4 :=
        mul_exp_le_exp_neg_div_four (by norm_num) (by norm_num; linarith)
theorem budget_discrepancy (K: ℕ) {ℓ s n μ C₀ nP pmax: ℝ} (a T: ℕ) (hℓ: 1 ≤ ℓ)
    (hC₀ : 0 ≤ C₀) (hs : Real.exp (ℓ ^ 99 / 40) ≤ s) (hns : n ≤ 2 * s) (hn0 : 0 ≤ n)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / s ^ 8) (hnP0 : 0 ≤ nP) (hnP : nP ≤ K * Real.exp (2 * ℓ ^ 20))
    (hp1 : 1 ≤ pmax) (hp : pmax ≤ Real.exp (2 * ℓ ^ 20))
    (ha : (a : ℝ) ≤ (ℓ ^ 50 + 3) * (K * (ℓ + 1))) (hT : (T : ℝ) ≤ ℓ ^ 76 + 1)
    (h : (98 * K + 30) * ℓ ^ 96 + Real.log (480 * C₀ + 1) ≤ ℓ ^ 99 / 40) :
    Real.exp (ℓ ^ 74) * (15 * (n ^ 3 * (nP + 1) ^ T * C₀ * pmax ^ (6 * (a + T)) * μ)) ≤
      Real.exp (-ℓ ^ 76) / 4 := by
  have hs1 : 1 ≤ s := (Real.one_le_exp (by positivity)).trans hs
  have hs0 : 0 < s := by linarith
  have hsexp : 1 / s ≤ Real.exp (-(ℓ ^ 99 / 40)) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hs
  have h1 : n ^ 3 * μ ≤ 8 * Real.exp (-(ℓ ^ 99 / 40)) := by
    have e1 : (2 * s) ^ 3 * (1 / s ^ 8) = 8 / s ^ 5 := by field_simp; ring
    calc n ^ 3 * μ ≤ (2 * s) ^ 3 * (1 / s ^ 8) :=
          mul_le_mul (pow_le_pow_left₀ hn0 hns 3) hμ hμ0 (by positivity)
      _ = 8 / s ^ 5 := e1
      _ ≤ 8 / s := div_le_div_of_nonneg_left (by norm_num) hs0 (le_self_pow₀ hs1 (by norm_num))
      _ = 8 * (1 / s) := by ring
      _ ≤ 8 * Real.exp (-(ℓ ^ 99 / 40)) := by gcongr
  have h2 : nP + 1 ≤ Real.exp (K + 2 * ℓ ^ 20) := by
    have : 1 ≤ Real.exp (2 * ℓ ^ 20) := Real.one_le_exp (by positivity)
    calc nP + 1 ≤ (K + 1) * Real.exp (2 * ℓ ^ 20) := by linarith
      _ ≤ Real.exp K * Real.exp (2 * ℓ ^ 20) := by gcongr; exact Real.add_one_le_exp _
      _ = Real.exp (K + 2 * ℓ ^ 20) := (Real.exp_add _ _).symm
  have h3 : Real.exp (ℓ ^ 74) *
        (15 * (n ^ 3 * (nP + 1) ^ T * C₀ * pmax ^ (6 * (a + T)) * μ)) ≤
      120 * C₀ * Real.exp (ℓ ^ 74 + -(ℓ ^ 99 / 40) + T * (K + 2 * ℓ ^ 20) +
        ((6 * (a + T) : ℕ) : ℝ) * (2 * ℓ ^ 20)) := by
    calc Real.exp (ℓ ^ 74) *
          (15 * (n ^ 3 * (nP + 1) ^ T * C₀ * pmax ^ (6 * (a + T)) * μ)) =
          15 * C₀ * Real.exp (ℓ ^ 74) * ((n ^ 3 * μ) * ((nP + 1) ^ T * pmax ^ (6 * (a + T)))) := by
          ring
      _ ≤ 15 * C₀ * Real.exp (ℓ ^ 74) * ((8 * Real.exp (-(ℓ ^ 99 / 40))) *
          (Real.exp (K + 2 * ℓ ^ 20) ^ T * Real.exp (2 * ℓ ^ 20) ^ (6 * (a + T)))) := by
          gcongr
      _ = 120 * C₀ * Real.exp (ℓ ^ 74 + -(ℓ ^ 99 / 40) + T * (K + 2 * ℓ ^ 20) +
          ((6 * (a + T) : ℕ) : ℝ) * (2 * ℓ ^ 20)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_add, Real.exp_add, Real.exp_add]
          ring
  have h96 : 1 ≤ ℓ ^ 96 := one_le_pow₀ hℓ
  have h74 : ℓ ^ 74 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ (by norm_num)
  have h76 : ℓ ^ 76 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ (by norm_num)
  have h761 : 1 ≤ ℓ ^ 76 := one_le_pow₀ hℓ
  have hT2 : (T : ℝ) ≤ 2 * ℓ ^ 76 := by linarith
  have ha8 : (a : ℝ) ≤ 8 * K * ℓ ^ 76 := by
    have h50 : 1 ≤ ℓ ^ 50 := one_le_pow₀ hℓ
    have h51 : ℓ ^ 50 * ℓ ≤ ℓ ^ 76 := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hℓ (by norm_num)
    calc (a : ℝ) ≤ (ℓ ^ 50 + 3) * (K * (ℓ + 1)) := ha
      _ ≤ (4 * ℓ ^ 50) * (K * (2 * ℓ)) := by gcongr <;> linarith
      _ = 8 * K * (ℓ ^ 50 * ℓ) := by ring
      _ ≤ 8 * K * ℓ ^ 76 := by gcongr
  have e96 : ℓ ^ 76 * ℓ ^ 20 = ℓ ^ 96 := by ring
  have hTK : (T : ℝ) * K ≤ 2 * K * ℓ ^ 96 := by
    calc (T : ℝ) * K ≤ (2 * ℓ ^ 76) * K := by gcongr
      _ ≤ (2 * ℓ ^ 96) * K := by gcongr
      _ = 2 * K * ℓ ^ 96 := by ring
  have hTl : (T : ℝ) * ℓ ^ 20 ≤ 2 * ℓ ^ 96 := by
    calc (T : ℝ) * ℓ ^ 20 ≤ (2 * ℓ ^ 76) * ℓ ^ 20 := by gcongr
      _ = 2 * ℓ ^ 96 := by rw [mul_assoc, e96]
  have hal : (a : ℝ) * ℓ ^ 20 ≤ 8 * K * ℓ ^ 96 := by
    calc (a : ℝ) * ℓ ^ 20 ≤ (8 * K * ℓ ^ 76) * ℓ ^ 20 := by gcongr
      _ = 8 * K * ℓ ^ 96 := by rw [mul_assoc, e96]
  have hlog : 4 * (120 * C₀) + 1 = 480 * C₀ + 1 := by ring
  refine h3.trans (mul_exp_le_exp_neg_div_four (by positivity) ?_)
  rw [hlog]
  push_cast
  linarith
theorem budget_boundary {ℓ s n b μ C₀: ℝ} (hℓ: 1 ≤ ℓ) (hC₀: 0 ≤ C₀)
    (hs : Real.exp (ℓ ^ 99 / 40) ≤ s) (hsn : s ≤ n) (hns : n ≤ 2 * s) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 1 / s ^ 8) (hb : b ≤ n ^ 2 * Real.exp (ℓ ^ 50))
    (h : 3 * ℓ ^ 96 + Real.log (16 * C₀ + 17) ≤ ℓ ^ 99 / 40) :
    Real.exp (ℓ ^ 74) * (b * (4 / n ^ 3 + C₀ * μ)) ≤ Real.exp (-ℓ ^ 76) / 4 := by
  have hs1 : 1 ≤ s := (Real.one_le_exp (by positivity)).trans hs
  have hs0 : 0 < s := by linarith
  have hn0 : 0 < n := by linarith
  have hsexp : 1 / s ≤ Real.exp (-(ℓ ^ 99 / 40)) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hs
  have h1 : n ^ 2 * (4 / n ^ 3 + C₀ * (1 / s ^ 8)) ≤ (4 + 4 * C₀) * (1 / s) := by
    have e1 : n ^ 2 * (4 / n ^ 3 + C₀ * (1 / s ^ 8)) = 4 / n + C₀ * (n ^ 2 / s ^ 8) := by
      field_simp
    have h4 : 4 / n ≤ 4 / s := div_le_div_of_nonneg_left (by norm_num) hs0 hsn
    have hn2 : n ^ 2 / s ^ 8 ≤ 4 / s := by
      rw [div_le_div_iff₀ (by positivity) hs0]
      have : n ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ hn0.le hns 2
      have : s ^ 3 ≤ s ^ 8 := pow_le_pow_right₀ hs1 (by norm_num)
      nlinarith
    rw [e1]
    calc 4 / n + C₀ * (n ^ 2 / s ^ 8) ≤ 4 / s + C₀ * (4 / s) := by gcongr
      _ = (4 + 4 * C₀) * (1 / s) := by ring
  have h2 : b * (4 / n ^ 3 + C₀ * μ) ≤
      Real.exp (ℓ ^ 50) * ((4 + 4 * C₀) * Real.exp (-(ℓ ^ 99 / 40))) := by
    calc b * (4 / n ^ 3 + C₀ * μ) ≤
          (n ^ 2 * Real.exp (ℓ ^ 50)) * (4 / n ^ 3 + C₀ * (1 / s ^ 8)) := by
          apply mul_le_mul hb _ (by positivity) (by positivity)
          gcongr
      _ = Real.exp (ℓ ^ 50) * (n ^ 2 * (4 / n ^ 3 + C₀ * (1 / s ^ 8))) := by ring
      _ ≤ Real.exp (ℓ ^ 50) * ((4 + 4 * C₀) * Real.exp (-(ℓ ^ 99 / 40))) := by
          exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by positivity)
  have h74 : ℓ ^ 74 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ (by norm_num)
  have h76 : ℓ ^ 76 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ (by norm_num)
  have h50 : ℓ ^ 50 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ (by norm_num)
  have hlog : 4 * (4 + 4 * C₀) + 1 = 16 * C₀ + 17 := by ring
  calc Real.exp (ℓ ^ 74) * (b * (4 / n ^ 3 + C₀ * μ)) ≤
        Real.exp (ℓ ^ 74) * (Real.exp (ℓ ^ 50) * ((4 + 4 * C₀) * Real.exp (-(ℓ ^ 99 / 40)))) := by
        gcongr
    _ = (4 + 4 * C₀) * Real.exp (ℓ ^ 74 + ℓ ^ 50 + -(ℓ ^ 99 / 40)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp (-ℓ ^ 76) / 4 :=
        mul_exp_le_exp_neg_div_four (by positivity) (by rw [hlog]; linarith)
theorem eventually_budget (K: ℕ) {C₀: ℝ} (hC₀: 0 ≤ C₀) :
    ∀ᶠ x : ℝ in atTop, ∀ (n a : ℕ) (m U V σ nP pmax b : ℝ), 1 ≤ n →
      (n : ℝ) ≤ 2 * m ^ (1 / 40 : ℝ) → m ^ (1 / 40 : ℝ) ≤ n →
      Real.exp (Real.log x ^ (99 / 100 : ℝ)) ≤ m → m ≤ U → m ≤ V →
      0 ≤ σ → σ ≤ K * (Real.log x ^ (1 / 2 : ℝ) + 3) →
      0 ≤ nP → nP ≤ K * Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) →
      1 ≤ pmax → pmax ≤ Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) →
      (a : ℝ) ≤ (Real.log x ^ (1 / 2 : ℝ) + 3) * (K * (Real.log x ^ (1 / 100 : ℝ) + 1)) →
      0 ≤ b → b ≤ (n : ℝ) ^ 2 * Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      Real.exp (Real.log x ^ (74 / 100 : ℝ)) *
          (15 * (4 * σ ^ ⌈Real.log x ^ (76 / 100 : ℝ)⌉₊ /
                (⌈Real.log x ^ (76 / 100 : ℝ)⌉₊).factorial +
              (n : ℝ) ^ 3 * (nP + 1) ^ ⌈Real.log x ^ (76 / 100 : ℝ)⌉₊ * C₀ *
                pmax ^ (6 * (a + ⌈Real.log x ^ (76 / 100 : ℝ)⌉₊)) * min U V ^ (-(1 / 5 : ℝ))) +
            b * (4 / (n : ℝ) ^ 3 + C₀ * min U V ^ (-(1 / 5 : ℝ))) +
            (16 * U + 2 * V + 2) / (U * V)) ≤
        Real.exp (-Real.log x ^ (76 / 100 : ℝ)) := by
  set A : ℝ := Real.log 81 + Real.log (16 * C₀ + 17) + Real.log (480 * C₀ + 1) with hA
  set M : ℝ := 241 + 4 * Real.exp 4 * K + 40 * (A + (98 * K + 30)) with hM
  have hlog81 : 0 ≤ Real.log 81 := Real.log_nonneg (by norm_num)
  have hlog16 : 0 ≤ Real.log (16 * C₀ + 17) := Real.log_nonneg (by linarith)
  have hlog480 : 0 ≤ Real.log (480 * C₀ + 1) := Real.log_nonneg (by linarith)
  have hA0 : 0 ≤ A := by positivity
  have hlim : Tendsto (fun x => Real.log x ^ (1 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually_ge_atTop M, eventually_ge_atTop 1] with x hxM hx1
  intro n a m U V σ nP pmax b hn1 hn2 hn3 hm hmU hmV hσ0 hσ hnP0 hnP hp1 hp ha hb0 hb
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  set ℓ := Real.log x ^ (1 / 100 : ℝ) with hℓ
  have hpow : ∀ k : ℕ, Real.log x ^ ((k : ℝ) / 100) = ℓ ^ k := fun k => by
    rw [hℓ, ← Real.rpow_mul_natCast hL0]; congr 1; ring
  have h20 : Real.log x ^ (1 / 5 : ℝ) = ℓ ^ 20 := by
    rw [show (1 / 5 : ℝ) = ((20 : ℕ) : ℝ) / 100 by norm_num, hpow]
  have h50 : Real.log x ^ (1 / 2 : ℝ) = ℓ ^ 50 := by
    rw [show (1 / 2 : ℝ) = ((50 : ℕ) : ℝ) / 100 by norm_num, hpow]
  have h74 : Real.log x ^ (74 / 100 : ℝ) = ℓ ^ 74 := by
    rw [show (74 / 100 : ℝ) = ((74 : ℕ) : ℝ) / 100 by norm_num, hpow]
  have h76 : Real.log x ^ (76 / 100 : ℝ) = ℓ ^ 76 := by
    rw [show (76 / 100 : ℝ) = ((76 : ℕ) : ℝ) / 100 by norm_num, hpow]
  have h99 : Real.log x ^ (99 / 100 : ℝ) = ℓ ^ 99 := by
    rw [show (99 / 100 : ℝ) = ((99 : ℕ) : ℝ) / 100 by norm_num, hpow]
  rw [h74, h76]
  rw [h99] at hm
  rw [h50] at hσ hb ha
  rw [h20] at hnP hp
  have hexp4 : 0 ≤ 4 * Real.exp 4 * K := by positivity
  have hℓ241 : 241 ≤ ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓK : 4 * Real.exp 4 * K ≤ ℓ := by linarith
  have hdom := add_mul_pow_le_pow_div (B := 98 * K + 30) hA0 hℓ1 (by linarith)
  have hKℓ : 0 ≤ (K : ℝ) * ℓ ^ 96 := by positivity
  have hℓ96 : 0 ≤ ℓ ^ 96 := by positivity
  have hℓ99 : 0 ≤ ℓ ^ 99 := by positivity
  have hm0 : 0 < m := (Real.exp_pos _).trans_le hm
  have hs : Real.exp (ℓ ^ 99 / 40) ≤ m ^ (1 / 40 : ℝ) := by
    rw [div_eq_mul_one_div, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hm (by norm_num)
  have hμ0 : 0 ≤ min U V ^ (-(1 / 5 : ℝ)) :=
    Real.rpow_nonneg (le_min (hm0.le.trans hmU) (hm0.le.trans hmV)) _
  have hμ : min U V ^ (-(1 / 5 : ℝ)) ≤ 1 / (m ^ (1 / 40 : ℝ)) ^ 8 := by
    calc min U V ^ (-(1 / 5 : ℝ)) ≤ m ^ (-(1 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hm0 (le_min hmU hmV) (by norm_num)
      _ = 1 / (m ^ (1 / 40 : ℝ)) ^ 8 := by
          rw [Real.rpow_neg hm0.le, ← Real.rpow_mul_natCast hm0.le, one_div]; norm_num
  have hT : ((⌈ℓ ^ 76⌉₊ : ℕ) : ℝ) ≤ ℓ ^ 76 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hgap := budget_gap K hℓK hℓ241 hσ0 hσ
  have hdisc := budget_discrepancy K a ⌈ℓ ^ 76⌉₊ hℓ1 hC₀ hs hn2 (by positivity) hμ0 hμ hnP0
    hnP hp1 hp ha hT (by linarith)
  have hbd := budget_boundary hℓ1 hC₀ hs hn3 hn2 hμ0 hμ hb (by linarith)
  have hfaces := budget_faces hℓ1 hm hmU hmV (by linarith)
  linarith
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
def gridSteps (d: Data K): ℕ := ⌈min d.Hm d.Hn ^ (1 / 40: ℝ)⌉₊
def rootRiemannSum (q A₀ x: ℝ) (d: Data K) (Y d₀: ℝ): ℂ :=
  ((gridSteps d : ℂ) ^ 3)⁻¹ * ∑ i₁ ∈ range (15 * gridSteps d), ∑ i₂ ∈ range (gridSteps d),
    ∑ i₃ ∈ range (gridSteps d),
      lineAverage x d fun ℓ => rootMoment q A₀ x d Y d₀
        (d₀ * Y * d.Hm * (1 + i₁ / gridSteps d)) (d.Hn * (1 + i₂ / gridSteps d))
        (i₃ / gridSteps d) ℓ
theorem eventually_root_replacement {q C CX alo ahi g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hg : 0 < g) (A₀ : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ‖(((2 : ℝ) ^ k * 2 ^ j * d.X : ℝ) : ℂ)⁻¹ * detMoment q A₀ x d (2 ^ j) (2 ^ k) -
          (primitiveDensity : ℂ) * rootRiemannSum q A₀ x d (2 ^ j) (2 ^ k)‖ ≤
        Real.exp (-Real.log x ^ (76 / 100 : ℝ)) := by
  obtain ⟨C₀, hC₀, hE⟩ := exists_rootEquidist K
  filter_upwards [eventually_sum_norm_confCoeff_le (K := K) (C := C) (CX := CX) (g := g)
      halo hahi A₀,
    eventually_card_badCubes_le (K := K) (C := C) (CX := CX) (alo := alo) (g := g) hahi A₀,
    eventually_dampMass_le (K := K) (ahi := ahi) hq hq₁ halo, eventually_budget K hC₀,
    eventually_band_disjoint hg, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with x hmass hbad hdamp hbud hdisj hL hx0 d hd j k
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hdisj' : ∀ i i', i ≠ i' → Disjoint (band x (d.a i)) (band x (d.a i')) := by
    intro i i' h
    rcases lt_or_gt_of_ne h with h | h
    · exact hdisj _ _ (hd.gap i i' h)
    · exact (hdisj _ _ (hd.gap i' i h)).symm
  have hR : 0 < momentPower x := Nat.ceil_pos.2 (by positivity)
  have hxγ : Real.exp (L ^ (99 / 100 : ℝ)) ≤ x ^ d.γ := by
    rw [Real.rpow_def_of_pos hx0]
    refine Real.exp_le_exp.2 ?_
    have h1 : L ^ (99 / 100 : ℝ) = L * L ^ (-(1 / 100 : ℝ)) := by
      rw [← Real.rpow_one_add' hL0.le (by norm_num)]
      norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_left hd.γ_ge hL0.le
  set m := min d.Hm d.Hn with hmdef
  have hm : Real.exp (L ^ (99 / 100 : ℝ)) ≤ m :=
    le_min (hxγ.trans hd.Hm_ge) (hxγ.trans hd.Hn_ge)
  have hm2 : 2 ≤ m := by
    have h1 : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have h2 := Real.add_one_le_exp (L ^ (99 / 100 : ℝ))
    linarith
  have hY1 : (1 : ℝ) ≤ 2 ^ k * 2 ^ j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hmU : m ≤ 2 ^ k * 2 ^ j * d.Hm :=
    (min_le_left _ _).trans (le_mul_of_one_le_left (by linarith [min_le_left d.Hm d.Hn]) hY1)
  have hmV : m ≤ d.Hn := min_le_right _ _
  have hU2 : 2 ≤ (2 : ℝ) ^ k * 2 ^ j * d.Hm := hm2.trans hmU
  have hV2 : 2 ≤ d.Hn := hm2.trans hmV
  set n := gridSteps d with hndef
  have hm40 : 1 ≤ m ^ (1 / 40 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hn₁ : m ^ (1 / 40 : ℝ) ≤ n := Nat.le_ceil _
  have hn₂ : (n : ℝ) ≤ 2 * m ^ (1 / 40 : ℝ) :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hn : 1 ≤ n := by exact_mod_cast hm40.trans hn₁
  set pmax := Real.exp (2 * L ^ (1 / 5 : ℝ)) with hpmaxdef
  have hpmax₁ : 1 ≤ pmax := Real.one_le_exp (by positivity)
  have hexp_le : ∀ i, Real.exp (2 * L ^ d.a i) ≤ pmax := fun i => by
    have := Real.rpow_le_rpow_of_exponent_le hL ((hd.window i).2.trans hahi.le)
    exact Real.exp_le_exp.2 (by linarith)
  have hpmax : ∀ p ∈ bandPrimes x d, (p : ℝ) ≤ pmax := fun p hp => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hp
    exact (le_exp_of_mem_band hi).trans (hexp_le i)
  have hnP : ((bandPrimes x d).card : ℝ) ≤ K * pmax := by
    calc ((bandPrimes x d).card : ℝ) ≤ ∑ i, ((band x (d.a i)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i : Fin K, pmax := sum_le_sum fun i _ => (card_band_le x (d.a i)).trans (hexp_le i)
      _ = K * pmax := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : ((2 * momentPower x + 1 : ℕ) : ℝ) ≤ L ^ (1 / 2 : ℝ) + 3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L ^ (1 / 2 : ℝ) / 2 by positivity)
    push_cast
    unfold momentPower at *
    linarith
  have hJ : ((padCount x + 1 : ℕ) : ℝ) ≤ L ^ (1 / 100 : ℝ) + 1 := by
    unfold padCount
    push_cast
    linarith [Nat.floor_le (show 0 ≤ L ^ (1 / 100 : ℝ) by positivity)]
  have hX : (2 : ℝ) ^ k * 2 ^ j * d.X = 2 ^ k * 2 ^ j * d.Hm * d.Hn := by
    rw [Data.X]
    ring
  have hRS : rootRiemannSum q A₀ x d (2 ^ j) (2 ^ k) = ((n : ℂ) ^ 3)⁻¹ *
      ∑ i ∈ cubeIndices n, lineAverage x d fun ℓ => rootMoment q A₀ x d (2 ^ j) (2 ^ k)
        (2 ^ k * 2 ^ j * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n) ℓ := by
    rw [rootRiemannSum, cubeIndices, sum_product]
    congr 1
    refine sum_congr rfl fun i₁ _ => ?_
    rw [sum_product]
  have hexp : 0 < Real.exp (L ^ (74 / 100 : ℝ)) := Real.exp_pos _
  rw [hX, hRS]
  refine (norm_sub_le_of_conf hq (by positivity) (by positivity) hR hdisj' hn
    (div_nonneg (Real.exp_pos _).le hexp.le) (hmass d hd j k) fun ω hω hc => ?_).trans_eq
    (mul_div_cancel₀ _ hexp.ne')
  rw [le_div_iff₀' hexp]
  have hlam : ∀ p ∈ bandPrimes x d, ∀ l, 0 ≤ confLineFactor q p ω l ∧ confLineFactor q p ω l ≤ 1 :=
    fun p _ l => confLineFactor_mem_Icc hq hq₁ p ω l
  have hgrid := norm_sum_positions_sub_le hC₀ hE x d hU2 hV2 hn (confInd x d (2 ^ j) (2 ^ k) ω)
    (fun u v r => by
      obtain ⟨h₀, h₁⟩ := confInd_mem_Icc x d (2 ^ j) (2 ^ k) ω u v r
      rw [abs_le]
      constructor <;> linarith)
    (fun p l => confLineFactor q p ω l) hlam (confActive ω) (confActive_subset ω)
    ⌈L ^ (76 / 100 : ℝ)⌉₊ hpmax₁ hpmax (badCubes x d (2 ^ j) (2 ^ k) n ω)
    (fun i hi hib P₀ hP₀ => by
      by_contra hne
      exact hib (mem_filter.2 ⟨hi, P₀, hP₀, hne⟩))
  refine (mul_le_mul_of_nonneg_left hgrid hexp.le).trans ?_
  have hσ := hdamp d hd.window (2 ^ j) (2 ^ k) ω
  have ha := card_confActive_le ω
  refine hbud n (confActive ω).card m _ _ _ _ pmax _ hn hn₂ hn₁ hm hmU hmV
    (dampMass_nonneg fun p hp l => (hlam p hp l).2) (hσ.trans ?_) (Nat.cast_nonneg _)
    (hnP.trans_eq (by rw [hpmaxdef])) hpmax₁ le_rfl ?_ (Nat.cast_nonneg _)
    (hbad d hd j k n hn ω hω hc)
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (Nat.cast_nonneg _)
  · calc ((confActive ω).card : ℝ) ≤ ((2 * momentPower x + 1) * (K * (padCount x + 1)) : ℕ) := by
          exact_mod_cast ha
      _ ≤ (L ^ (1 / 2 : ℝ) + 3) * (K * (L ^ (1 / 100 : ℝ) + 1)) := by
          rw [Nat.cast_mul, Nat.cast_mul]
          exact mul_le_mul hN (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _))
            (by positivity) (by positivity)
end Erdos408.OneSided
end
end

section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
theorem eventually_goodness_removal {q C CX alo ahi g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hg : 0 < g) (A₀ D' : ℝ) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ‖rowPairing q A₀ x d (2 ^ j) (2 ^ k) - pairing q A₀ x d (2 ^ j) (2 ^ k)‖ ≤
        C₀ * (2 ^ k * 2 ^ j * d.X) * Real.log x ^ (-D') := by
  obtain ⟨C₀, hC₀⟩ := eventually_badMass_le (K := K) (C := C) hq hq₁ hCX halo hahi hg A₀
  set E := 4 * C + 3 * A₀ + D'
  have halo₀ : 0 < alo := by linarith
  have hexp := (tendsto_exp_div_rpow_atTop (E / alo)).comp
    (((tendsto_rpow_atTop halo₀).comp Real.tendsto_log_atTop).atTop_div_const
      (by norm_num : (0 : ℝ) < 8))
  refine ⟨max C₀ 0, ?_⟩
  filter_upwards [hC₀, hexp.eventually_gt_atTop ((8 : ℝ) ^ (E / alo)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with x hx hxE hL hx0 d hd j k
  have hL0 : 0 < Real.log x := by linarith
  have hX : 0 < d.X := lt_of_lt_of_le (div_pos hx0 (by linarith)) hd.X_ge
  have hx1 : 1 ≤ x := by
    by_contra h
    have := Real.log_lt_log hx0 (not_le.1 h)
    rw [Real.log_one] at this
    linarith
  have hz : 0 < Real.log x ^ alo / 8 := by positivity
  have hLE : Real.log x ^ E ≤ Real.exp (Real.log x ^ alo / 8) := by
    have h₁ : (8 : ℝ) ^ (E / alo) * (Real.log x ^ alo / 8) ^ (E / alo) = Real.log x ^ E := by
      rw [← Real.mul_rpow (by norm_num) hz.le, mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0),
        ← Real.rpow_mul hL0.le, mul_div_cancel₀ _ halo₀.ne']
    have h₂ := (lt_div_iff₀ (Real.rpow_pos_of_pos hz _)).1 hxE
    rw [← h₁]
    exact h₂.le
  calc ‖rowPairing q A₀ x d (2 ^ j) (2 ^ k) - pairing q A₀ x d (2 ^ j) (2 ^ k)‖
      ≤ stateMass x d * Real.log x ^ (4 * C) * badMass q A₀ x d (2 ^ j) (2 ^ k) :=
        norm_rowPairing_sub_pairing_le hd hx1 A₀ _ _
    _ = Real.log x ^ (4 * C) * (stateMass x d * badMass q A₀ x d (2 ^ j) (2 ^ k)) := by ring
    _ ≤ Real.log x ^ (4 * C) * (max C₀ 0 * (2 ^ k * 2 ^ j * d.X) * Real.log x ^ (3 * A₀) *
          Real.exp (-Real.log x ^ alo / 8)) := by
        refine mul_le_mul_of_nonneg_left ((hx d hd j k).trans ?_) (by positivity)
        gcongr
        exact le_max_left _ _
    _ = max C₀ 0 * (2 ^ k * 2 ^ j * d.X) * Real.log x ^ (-D') *
          (Real.log x ^ E * Real.exp (-(Real.log x ^ alo / 8))) := by
        rw [show E = 4 * C + 3 * A₀ + D' from rfl, Real.rpow_add hL0, Real.rpow_add hL0,
          Real.rpow_neg hL0.le, neg_div]
        field_simp
    _ ≤ max C₀ 0 * (2 ^ k * 2 ^ j * d.X) * Real.log x ^ (-D') * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact hLE
    _ = _ := mul_one _
private theorem exp_add_thirty_mul_rpow_le {E L n: ℝ} (hE: 0 < E) (hL: 8 ≤ L)
    (hLE : 8 * E + 1 ≤ L ^ (1 / 100 : ℝ)) (hn₂ : 2 ≤ n) (hn : n ≤ L ^ (1 / 2 : ℝ) + 2) :
    Real.exp (-L ^ (76 / 100 : ℝ)) + 30 * L ^ (-((E + 1) * n)) ≤ L ^ (-(E * n)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hs2, -⟩ := two_le_rpow_half_of_four_le (show 4 ≤ L by linarith)
  set a := L ^ (-(E * n)) with ha
  have hLn : L ^ (-n) ≤ 1 / 64 :=
    calc L ^ (-n) ≤ L ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = 1 / (L * L) := by
          rw [Real.rpow_neg hL0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          ring
      _ ≤ 1 / 64 := by
          gcongr
          calc (64 : ℝ) = 8 * 8 := by norm_num
            _ ≤ L * L := mul_le_mul hL hL (by norm_num) hL0.le
  have h₁ : 30 * L ^ (-((E + 1) * n)) ≤ a / 2 := by
    have hsplit : L ^ (-((E + 1) * n)) = a * L ^ (-n) := by
      rw [ha, ← Real.rpow_add hL0]
      ring_nf
    rw [hsplit]
    have ha0 : 0 ≤ a := by positivity
    calc 30 * (a * L ^ (-n)) ≤ 30 * (a * (1 / 64)) := by gcongr
      _ ≤ a / 2 := by linarith
  have hlog : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hL0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith
  have hn' : n ≤ 2 * L ^ (1 / 2 : ℝ) := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hprod : E * n * Real.log L ≤ 8 * E * L ^ (3 / 4 : ℝ) :=
    calc E * n * Real.log L ≤ E * (2 * L ^ (1 / 2 : ℝ)) * (4 * L ^ (1 / 4 : ℝ)) := by
          gcongr
      _ = 8 * E * (L ^ (1 / 2 : ℝ) * L ^ (1 / 4 : ℝ)) := by ring
      _ = 8 * E * L ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hL0]
          norm_num
  have hbig : 8 * E * L ^ (3 / 4 : ℝ) + 1 ≤ L ^ (76 / 100 : ℝ) := by
    have h34 : 1 ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    calc 8 * E * L ^ (3 / 4 : ℝ) + 1 ≤ L ^ (3 / 4 : ℝ) * (8 * E + 1) := by linarith
      _ ≤ L ^ (3 / 4 : ℝ) * L ^ (1 / 100 : ℝ) := by gcongr
      _ = L ^ (76 / 100 : ℝ) := by
          rw [← Real.rpow_add hL0]
          norm_num
  have h₂ : Real.exp (-L ^ (76 / 100 : ℝ)) ≤ a / 2 := by
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have : a / 2 = Real.exp (Real.log L * (-(E * n)) - Real.log 2) := by
      rw [ha, Real.rpow_def_of_pos hL0, Real.exp_sub, Real.exp_log two_pos]
    rw [this]
    exact Real.exp_le_exp.2 (by linarith)
  linarith
theorem eventually_detMoment {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (hC : 0 < C) (hD : 0 < Dstar) (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5)
    (hK : bandThreshold Dstar C ≤ K) (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ‖detMoment q (arcExp Dstar C) x d (2 ^ j) (2 ^ k)‖ ≤
        2 ^ k * 2 ^ j * d.X *
          Real.log x ^ (-(momentPrec Dstar C * (2 * momentPower x : ℕ))) := by
  have hE : 0 < momentPrec Dstar C := by
    unfold momentPrec squarePrec
    linarith
  filter_upwards [eventually_root_replacement (C := C) (CX := CX) hq hq₁ halo hahi hg
      (arcExp Dstar C),
    eventually_norm_lineAverage_le hq hq₁ hC hD hCX halo hahi hK hg,
    Real.tendsto_log_atTop.eventually_ge_atTop 8,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
      Real.tendsto_log_atTop).eventually_ge_atTop (8 * momentPrec Dstar C + 1),
    eventually_gt_atTop 0] with x hroot hline hL hLE hx0 d hd j k
  set L := Real.log x
  have hLE' : 8 * momentPrec Dstar C + 1 ≤ L ^ (1 / 100 : ℝ) := hLE
  have hHm : 0 < d.Hm := (Real.rpow_pos_of_pos hx0 _).trans_le hd.Hm_ge
  have hHn : 0 < d.Hn := (Real.rpow_pos_of_pos hx0 _).trans_le hd.Hn_ge
  have hX : 0 < d.X := mul_pos hHm hHn
  obtain ⟨hn₂, hn⟩ := two_mul_momentPower_bounds (show 0 < L by linarith)
  set B := L ^ (-((momentPrec Dstar C + 1) * ((2 * momentPower x : ℕ) : ℝ)))
  have hB : 0 ≤ B := Real.rpow_nonneg (by linarith) _
  have hRS : ‖rootRiemannSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k)‖ ≤ 15 * B := by
    unfold rootRiemannSum
    set n := gridSteps d
    have hU : 0 ≤ (2 : ℝ) ^ k * 2 ^ j * d.Hm := by positivity
    have hterm : ∀ i₁ ∈ range (15 * n), ∀ i₂ ∈ range n, ∀ i₃ ∈ range n,
        ‖lineAverage x d fun ℓ => rootMoment q (arcExp Dstar C) x d (2 ^ j) (2 ^ k)
          (2 ^ k * 2 ^ j * d.Hm * (1 + i₁ / n)) (d.Hn * (1 + i₂ / n)) (i₃ / n) ℓ‖ ≤ B := by
      intro i₁ hi₁ i₂ hi₂ i₃ hi₃
      rw [mem_range] at hi₁ hi₂ hi₃
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have h₁ : (i₁ : ℝ) / n ≤ 15 := by
        rw [div_le_iff₀ hn0]
        exact_mod_cast hi₁.le
      have h₂ : (i₂ : ℝ) / n ≤ 1 := by
        rw [div_le_iff₀ hn0, one_mul]
        exact_mod_cast hi₂.le
      have h₃ : (i₃ : ℝ) / n ≤ 1 := by
        rw [div_le_iff₀ hn0, one_mul]
        exact_mod_cast hi₃.le
      refine hline d hd j k _ _ _ ?_ ?_ ?_ ?_ (by positivity) h₃
      · exact le_mul_of_one_le_right hU (le_add_of_nonneg_right (by positivity))
      · calc (2 : ℝ) ^ k * 2 ^ j * d.Hm * (1 + i₁ / n) ≤ (2 : ℝ) ^ k * 2 ^ j * d.Hm * 16 :=
              mul_le_mul_of_nonneg_left (by linarith) hU
          _ = 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) := by ring
      · exact le_mul_of_one_le_right hHn.le (le_add_of_nonneg_right (by positivity))
      · calc d.Hn * (1 + i₂ / n) ≤ d.Hn * 2 := mul_le_mul_of_nonneg_left (by linarith) hHn.le
          _ = 2 * d.Hn := mul_comm _ _
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc ((n : ℝ) ^ 3)⁻¹ * ‖∑ i₁ ∈ range (15 * n), ∑ i₂ ∈ range n, ∑ i₃ ∈ range n,
          lineAverage x d fun ℓ => rootMoment q (arcExp Dstar C) x d (2 ^ j) (2 ^ k)
            (2 ^ k * 2 ^ j * d.Hm * (1 + i₁ / n)) (d.Hn * (1 + i₂ / n)) (i₃ / n) ℓ‖
        ≤ ((n : ℝ) ^ 3)⁻¹ * ∑ _i₁ ∈ range (15 * n), ∑ _i₂ ∈ range n, ∑ _i₃ ∈ range n, B := by
          gcongr
          exact norm_sum_le_of_le _ fun i₁ hi₁ => norm_sum_le_of_le _ fun i₂ hi₂ =>
            norm_sum_le_of_le _ fun i₃ hi₃ => hterm i₁ hi₁ i₂ hi₂ i₃ hi₃
      _ = ((n : ℝ) ^ 3)⁻¹ * (15 * n ^ 3) * B := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 15 * B := by
          by_cases hn0 : n = 0
          · simp [hn0, hB]
          · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
            field_simp
            rfl
  set UV := (2 : ℝ) ^ k * 2 ^ j * d.X
  have hUV : 0 < UV := by positivity
  set RS := rootRiemannSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k)
  set M := detMoment q (arcExp Dstar C) x d (2 ^ j) (2 ^ k)
  have hR := hroot d hd j k
  have hfin := exp_add_thirty_mul_rpow_le hE hL hLE' hn₂ hn
  calc ‖M‖ = UV * ‖(UV : ℂ)⁻¹ * M‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hUV.le,
          mul_inv_cancel_left₀ hUV.ne']
    _ ≤ UV * (‖(UV : ℂ)⁻¹ * M - (primitiveDensity : ℂ) * RS‖ +
          ‖(primitiveDensity : ℂ) * RS‖) := by
        gcongr
        have := norm_sub_norm_le ((UV : ℂ)⁻¹ * M) ((primitiveDensity : ℂ) * RS)
        linarith
    _ ≤ UV * (Real.exp (-L ^ (76 / 100 : ℝ)) + 2 * (15 * B)) := by
        gcongr
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul RootResidue.abs_primitiveDensity_le hRS (norm_nonneg _) (by norm_num)
    _ = UV * (Real.exp (-L ^ (76 / 100 : ℝ)) + 30 * B) := by ring
    _ ≤ UV * L ^ (-(momentPrec Dstar C * ((2 * momentPower x : ℕ) : ℝ))) := by gcongr
end Erdos408.OneSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
