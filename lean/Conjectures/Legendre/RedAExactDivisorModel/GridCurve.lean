import Conjectures.Legendre.RedAExactDivisorModel.GridKernel
import Conjectures.Legendre.RedAExactDivisorModel.GridPacked
import Conjectures.Legendre.RedAExactDivisorModel.GridTable
import Conjectures.Legendre.RichertWeightFloor.ProfileCenterNumber

section PartGridCurveDefs

namespace LegendreFloor.RedGrid

open Pack

def lowerPoint (a b x : ℕ) : ℕ :=
  56145948356 * (S*b-a*x) / (10*a*S)

def upperPoint (a b x : ℕ) : ℕ :=
  56145948357 * (S*b+a*x) / (10*a*S) + 1

def lo (i : ℕ) := lowerPoint 9 100 (digit 65 dataEarlyL i)

def hi (i : ℕ) := upperPoint 9 100 (digit 65 dataEarlyU i)

def reserve (i : ℕ) := lowerPoint 2001 10000
  (lateVal (digit 65 dataLastL) (digit 65 dataLastP) i)

end LegendreFloor.RedGrid

end PartGridCurveDefs

section PartGridCurveBounds

namespace LegendreFloor.RedGrid

open Sieve
noncomputable section

variable {ι : Type} [Fintype ι] {P : ι → ℝ}
variable {a b x : ℕ}

private theorem lower_floor (ha : 0 < a) (hx : a*x ≤ S*b) :
    (lowerPoint a b x : ℝ) / T ≤ (56145948356/100000000000 : ℝ) * ((b:ℝ)/a-(x:ℝ)/S) := by
  have h : lowerPoint a b x * (10*a*S) ≤ 56145948356 * (S*b-a*x) :=
    Nat.div_mul_le_self _ _
  have hr : (lowerPoint a b x : ℝ) * (10*a*S) ≤
      56145948356 * ((S*b-a*x : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub hx, Nat.cast_mul, Nat.cast_mul] at hr
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  norm_num [T,S] at hr ⊢
  field_simp
  linarith

private theorem upper_ceil (ha : 0 < a) (b x : ℕ) :
    (56145948357/100000000000 : ℝ) * ((b:ℝ)/a+(x:ℝ)/S) ≤ (upperPoint a b x : ℝ) / T := by
  have h : 56145948357 * (S*b+a*x) < upperPoint a b x * (10*a*S) :=
    by simpa only [Nat.mul_comm (10*a*S),upperPoint] using
      (Nat.lt_mul_div_succ (56145948357 * (S*b+a*x)) (show 0 < 10*a*S by unfold S; positivity))
  have hr : (56145948357 : ℝ) * ((S:ℝ)*b+(a:ℝ)*x) <
      (upperPoint a b x : ℝ) * (10*a*S) := by exact_mod_cast h
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  norm_num [T,S] at hr ⊢
  field_simp
  linarith

theorem lower_of_error (ha : 0 < a) (hb : 0 < b)
    (h : Grid.E P ((a:ℝ)/b) (-1) x) :
    Bound P ((a:ℝ)/b) (-1) (-((lowerPoint a b x : ℝ) / T)) := by
  by_cases hx : a*x ≤ S*b
  · apply Bound.mono h
    have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
    have h0 : 0 ≤ (b:ℝ)/a-(x:ℝ)/S := by
      apply sub_nonneg.mpr
      rw [div_le_div_iff₀ (by norm_num [S]) ha']
      exact_mod_cast (show x*a ≤ b*S by rw [Nat.mul_comm, Nat.mul_comm b]; exact hx)
    have h1 := (lower_floor ha hx).trans (mul_le_mul_of_nonneg_right center_lower h0)
    rw [neg_div,one_div,inv_div]
    linarith
  · have hz : lowerPoint a b x = 0 := by
      simp [lowerPoint,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hx)]
    have h0 := error_trivial P ((a:ℝ)/b)
    rw [ErrorBound,neg_div,neg_add_cancel,mul_zero] at h0
    simpa [hz] using h0

theorem upper_of_error (ha : 0 < a) (hb : 0 < b)
    (h : Grid.E P ((a:ℝ)/b) 1 x) :
    Bound P ((a:ℝ)/b) 1 ((upperPoint a b x : ℝ)/T) := by
  apply Bound.mono h
  rw [one_div,inv_div]
  exact (mul_le_mul_of_nonneg_right center_upper (by positivity)).trans (upper_ceil ha b x)

end
end LegendreFloor.RedGrid

end PartGridCurveBounds

section PartGridReadback

namespace LegendreFloor.RedGrid

open Pack

def earlyPair := run (9*K/100-2)
def fullPair := run (M-2)

private theorem pair_fit (r i : ℕ) : (run r).1 i ≤ top K ∧ (run r).2 i ≤ top K := by
  cases r with
  | zero => exact ⟨first_le_top i,first_le_top i⟩
  | succ r => exact ⟨min_le_left _ _, (min_le_left _ _).trans (late_cap_fit _)⟩

private theorem read_start {u : ℕ} {U : Vec} (h : Holds 65 N u U) :
    Holds 65 H (sectionBits 65 0 H u) U := by
  simpa only [zero_add] using h.slice 0 H (by decide)

theorem data_correct :
    Holds 65 H dataEarlyU earlyPair.1 ∧ Holds 65 H dataEarlyL earlyPair.2 ∧
    Holds 65 H dataMidU fullPair.1 ∧ Holds 65 H dataMidL fullPair.2 ∧
    Holds 65 H dataLastL (lateLast fullPair.1 fullPair.2).1 ∧
    Holds 65 H dataLastP (lateLast fullPair.1 fullPair.2).2 := by
  have h := tableTest_ok
  simp only [tableTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hu,hl⟩,hU⟩,hL⟩,hp⟩,hq⟩ := h
  have e := holds_vRun (r := 9*K/100-2) (by decide)
  have f := holds_vRun (r := M-2) (by decide)
  have z := holds_vLateLast f.1 f.2 (fun i _ => (pair_fit _ i).1)
    (fun i _ => (pair_fit _ i).2)
  rw [← hu, ← hl, ← hU, ← hL, ← hp, ← hq]
  exact ⟨read_start e.1, read_start e.2, read_start f.1, read_start f.2, z⟩

private def earlyCheck : Bool :=
  (List.range H).all (fun i => decide (digit 65 dataEarlyU i < top K))

set_option maxRecDepth 600000 in
set_option maxHeartbeats 100000000 in
private theorem early_ok : earlyCheck = true := by decide +kernel

theorem early_lt {i : ℕ} (h : i < H) : earlyPair.1 i < top K := by
  have ht := early_ok
  simp only [earlyCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  rw [← data_correct.1.digit_eq h]
  exact ht i h

end LegendreFloor.RedGrid

end PartGridReadback

section PartGridPrimeCheck

open Finset

namespace LegendreFloor.RedGrid

def primeT : ℕ := 2 ^ 48

def primeStop : ℕ := 23 * K / 100

def primeLo (i : ℕ) : ℕ := 2 * primeT / (2 * i + 1)

def primeHi (i : ℕ) : ℕ :=
  primeT * Sieve.gridRatNum i / Sieve.gridRatDen i + 1

def primePair (U : ℕ → ℕ) (i j : ℕ) : ℕ := 8 * S + max (U (i + j)) (U (i + j + 1))

def primeDebit (U : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Icc M i, (if i = j then 1 else 2) * primePair U i j * primeHi j

def primeRaw (U L : ℕ → ℕ) (i : ℕ) : ℕ :=
  2 * (8 * S) * primeT - (2 * L i * primeT + primeDebit U i)

def primeSaving (U L : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Ico M primeStop, primeRaw U L i * primeLo i

def primeNumerator (U L : ℕ → ℕ) : ℕ :=
  2 * (8 * S + U 0) * primeT ^ 2 - primeSaving U L

def primeDenominator : ℕ := 2 * S * primeT ^ 2

def primeCheck (U L : ℕ → ℕ) : Bool :=
  decide (U 0 < top K) &&
    (List.range (2 * primeStop - 2 * M)).all (fun j => decide (U (j + 2 * M) < top K)) &&
    decide (100000 * 56145948357 * primeNumerator U L ≤ 292259 * 100000000000 * primeDenominator)

end LegendreFloor.RedGrid

end PartGridPrimeCheck

section PartGridPrimeShift

open Set MeasureTheory
open LegendreFloor.Sieve

namespace LegendreFloor.RedGrid

noncomputable section

theorem prime_log_integral {a b A B : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (A + B * (Real.log t - Real.log a)) / t) volume a b ∧
      (∫ t in a..b, (A + B * (Real.log t - Real.log a)) / t) =
        (Real.log b - Real.log a) * (A + B * (Real.log b - Real.log a) / 2) := by
  let h (t : ℝ) := Real.log t - Real.log a
  let F (t : ℝ) := A * h t + B / 2 * h t ^ 2
  have hn (t : ℝ) (ht : t ∈ Icc a b) : t ≠ 0 := (ha.trans_le ht.1).ne'
  have hc : ContinuousOn h (Icc a b) := (continuousOn_id.log hn).sub continuousOn_const
  have hG : ContinuousOn (fun t => (A + B * h t) / t) (Icc a b) :=
    (continuousOn_const.add (continuousOn_const.mul hc)).div continuousOn_id hn
  have hi := hG.intervalIntegrable_of_Icc hab (μ := volume)
  refine ⟨hi, ?_⟩
  have hF (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt F ((A + B * h t) / t) t := by
    rw [uIcc_of_le hab] at ht
    have hd : HasDerivAt h t⁻¹ t := (Real.hasDerivAt_log (hn t ht)).sub_const _
    apply ((hd.const_mul A).fun_add ((hd.fun_pow 2).const_mul (B / 2))).congr_deriv
    norm_num
    field_simp [hn t ht]
  change (∫ t in a..b, (A + B * h t) / t) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]
  unfold F h
  ring

theorem prime_lower_log_shift {ι : Type} [Fintype ι] {P : ι → ℝ} {a b F C : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hP : Bound P a (-1) F)
    (hchild : ∀ x ∈ Icc a b, Bound (addPrime P x) x 1 C) :
    Bound P b (-1) (F + C * (Real.log b - Real.log a)) := by
  obtain ⟨hi, he⟩ := prime_log_integral (A := C) (B := 0) ha hab
  simp only [zero_mul, add_zero, zero_div] at hi he
  have h := bound_shift (C := fun _ => C) (Or.inr rfl) ha hab hb hP
    (by simpa only [neg_neg] using hchild) hi
  rw [he, mul_comm (Real.log b - Real.log a) C] at h
  exact h

/-- Integrate a logarithmically affine bound using values strictly below the right endpoint. -/
theorem prime_upper_log_shift {ι : Type} [Fintype ι] {P : ι → ℝ} {a b F A B : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hP : Bound P a 1 F)
    (hchild : ∀ x ∈ Ico a b, Bound (addPrime P x) x (-1)
      (A + B * (Real.log x - Real.log a))) :
    Bound P b 1 (F + (Real.log b - Real.log a) *
      (A + B * (Real.log b - Real.log a) / 2)) := by
  let g (x : ℝ) := (Real.log x - Real.log a) * (A + B * (Real.log x - Real.log a) / 2)
  have hcont : ContinuousAt g b := by
    have h : ContinuousAt Real.log b := Real.continuousAt_log (ha.trans hab).ne'
    unfold g
    fun_prop
  apply Bound.of_relax
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let w := max a (b - δ / 2)
  have haw : a ≤ w := le_max_left _ _
  have hwb : w < b := max_lt hab (by linarith only [hδ])
  have hwnear : dist w b < δ := by
    have hwd : b - δ / 2 ≤ w := le_max_right _ _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hwd, hδ], by linarith only [hwb, hδ]⟩
  have hg := hnear hwnear
  rw [Real.dist_eq, abs_lt] at hg
  obtain ⟨hi, he⟩ := prime_log_integral (A := A) (B := B) ha haw
  have h := bound_shift (C := fun t => A + B * (Real.log t - Real.log a))
    (Or.inl rfl) ha haw (hwb.trans hb) hP
    (fun t ht => hchild t ⟨ht.1, ht.2.trans_lt hwb⟩) hi
  rw [he] at h
  apply (h.raise hwb.le).mono
  change F + g w ≤ F + g b + ε
  linarith only [hg.2]

end

end LegendreFloor.RedGrid

end PartGridPrimeShift

section PartGridPrimeBounds

open Finset
open LegendreFloor.Sieve

namespace LegendreFloor.RedGrid

/-- The normalized errors certified on the row with no short factors. -/
def PrimeTables (U L : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {d : ℕ}, d < H →
    AtCell K d 0 P → (U d < top K → Grid.E P (1 / 8) 1 (U d)) ∧ Grid.E P (1 / 8) (-1) (L d)

theorem primeCheck_top {U L : ℕ → ℕ} (hc : primeCheck U L = true) :
    U 0 < top K ∧ ∀ d ∈ Ico (2 * M) (2 * primeStop), U d < top K := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  refine ⟨hc.1.1, ?_⟩
  intro d hd
  obtain ⟨hl, hh⟩ := mem_Ico.mp hd
  have he := hc.1.2 (d - 2 * M) (by omega)
  simpa only [Nat.sub_add_cancel hl] using he

theorem primeCheck_num {U L : ℕ → ℕ} (hc : primeCheck U L = true) :
    100000 * 56145948357 * primeNumerator U L ≤ 292259 * 100000000000 * primeDenominator := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.2

noncomputable section

def primeCut (i : ℕ) : ℝ := (i : ℝ) / (K : ℝ)

theorem primeCut_M : primeCut M = 1 / 8 := by norm_num [primeCut, K, M]

theorem primeCut_stop : primeCut primeStop = 23 / 100 := by norm_num [primeCut, primeStop, K]

theorem primeCut_pos {i : ℕ} (hi : 0 < i) : 0 < primeCut i := by
  unfold primeCut
  exact div_pos (by exact_mod_cast hi) (by norm_num [K])

theorem primeCut_mono : Monotone primeCut := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by norm_num [K])

theorem primeCut_lt {i j : ℕ} (hij : i < j) : primeCut i < primeCut j := by
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by norm_num [K])

theorem primeT_pos : 0 < (primeT : ℝ) := by norm_num [primeT]

theorem primeS_pos : 0 < (S : ℝ) := by norm_num [Grid.S]

private theorem log_step_ratio {i : ℕ} (hi : 0 < i) :
    Real.log (primeCut (i + 1)) - Real.log (primeCut i) = Real.log (((i : ℝ) + 1) / i) := by
  have hin : (i : ℝ) ≠ 0 := (Nat.cast_pos.mpr hi).ne'
  have hK : (K : ℝ) ≠ 0 := by norm_num [K]
  have hin' : (i : ℝ) + 1 ≠ 0 := by positivity
  simp only [primeCut, Nat.cast_add, Nat.cast_one, Real.log_div hin hK, Real.log_div hin' hK,
    Real.log_div hin' hin]
  ring

theorem primeLo_step {i : ℕ} (hi : 0 < i) :
    (primeLo i : ℝ) / primeT ≤ Real.log (primeCut (i + 1)) - Real.log (primeCut i) := by
  rw [log_step_ratio hi]
  let z : ℝ := 1 / (2 * (i : ℝ) + 1)
  have hiR : 0 < (i : ℝ) := by exact_mod_cast hi
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz₁ : z < 1 := by dsimp [z]; rw [div_lt_one (by positivity)]; linarith only [hiR]
  have harg : (1 + z) / (1 - z) = ((i : ℝ) + 1) / i := by
    dsimp [z]
    field_simp
    ring
  have h := Real.sum_range_le_log_div hz hz₁ 1
  rw [harg] at h
  norm_num at h
  have hm : (primeLo i : ℝ) ≤ (2 * (primeT : ℝ)) / (2 * (i : ℝ) + 1) := by
    unfold primeLo
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := 2 * primeT) (n := 2 * i + 1))
  calc
    _ ≤ (2 * (primeT : ℝ) / (2 * (i : ℝ) + 1)) / primeT :=
      div_le_div_of_nonneg_right hm primeT_pos.le
    _ = 2 * z := by dsimp [z]; field_simp [primeT_pos.ne']
    _ ≤ _ := by linarith only [h]

theorem primeHi_step {i : ℕ} (hi : 0 < i) :
    Real.log (primeCut (i + 1)) - Real.log (primeCut i) ≤ (primeHi i : ℝ) / primeT := by
  rw [log_step_ratio hi]
  have hd : 0 < gridRatDen i := by unfold gridRatDen; positivity
  have hdR : (0 : ℝ) < gridRatDen i := by exact_mod_cast hd
  have hnat : primeT * gridRatNum i < primeHi i * gridRatDen i := by
    apply (Nat.div_lt_iff_lt_mul hd).mp
    unfold primeHi
    omega
  have hR : (primeT : ℝ) * (gridRatNum i : ℝ) ≤ (primeHi i : ℝ) * (gridRatDen i : ℝ) := by
    exact_mod_cast hnat.le
  refine (grid_ratio_upper hi).trans ?_
  apply (div_le_div_iff₀ hdR primeT_pos).mpr
  simpa only [mul_comm (gridRatNum i : ℝ)] using hR

def primeEarlier (U : ℕ → ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Ico M k, primePair U i j * primeHi j

theorem primeEarlier_succ (U : ℕ → ℕ) (i k : ℕ) (hk : M ≤ k) :
    primeEarlier U i (k + 1) = primeEarlier U i k + primePair U i k * primeHi k := by
  unfold primeEarlier
  rw [show Ico M (k + 1) = insert k (Ico M k) by ext j; simp only [mem_Ico, mem_insert]; omega,
    sum_insert (by simp)]
  exact add_comm _ _

theorem primeDebit_eq (U : ℕ → ℕ) (i : ℕ) (hi : M ≤ i) :
    primeDebit U i = 2 * primeEarlier U i i + primePair U i i * primeHi i := by
  unfold primeDebit primeEarlier
  rw [show Icc M i = insert i (Ico M i) by ext j; simp only [mem_Icc, mem_Ico, mem_insert]; omega,
    sum_insert (by simp)]
  simp only [ite_true, one_mul, mul_sum]
  rw [add_comm]
  apply congrArg (fun t => t + primePair U i i * primeHi i)
  apply sum_congr rfl
  intro j hj
  rw [ite_eq_right (by have := (mem_Ico.mp hj).2; omega), mul_assoc]

theorem primeRaw_cast {U L : ℕ → ℕ} {i : ℕ} (hpos : 0 < primeRaw U L i) :
    (primeRaw U L i : ℝ) =
      2 * (8 * (S : ℝ)) * primeT - (2 * (L i : ℝ) * primeT + (primeDebit U i : ℝ)) := by
  have hle : 2 * L i * primeT + primeDebit U i ≤ 2 * (8 * S) * primeT := by
    unfold primeRaw at hpos
    omega
  unfold primeRaw
  rw [Nat.cast_sub hle]
  push_cast
  rfl

end

end LegendreFloor.RedGrid

end PartGridPrimeBounds

section PartGridPrimeCell

open Finset LegendreFloor.Sieve

namespace LegendreFloor.RedGrid

noncomputable section

private theorem positive_cell_index {i : ℕ} (hi : M ≤ i) : 0 < i := by
  exact (by norm_num [M] : 0 < M).trans_le hi

private theorem primeCut_upper {i : ℕ} (hi : i ≤ primeStop) : primeCut i < 1 := by
  have h := primeCut_mono hi
  rw [primeCut_stop] at h
  linarith only [h]

private theorem prime_pair_bound {U L : ℕ → ℕ}
    (htab : PrimeTables U L) (hc : primeCheck U L = true)
    {i j : ℕ} (hi : i ∈ Ico M primeStop) (hj : j ∈ Icc M i)
    {p q : ℝ} (hp : p ∈ Set.Ico (primeCut i) (primeCut (i + 1)))
    (hq : q ∈ Set.Icc (primeCut j) (primeCut (j + 1))) :
    Bound (addPrime (fun _ : PUnit => p) q) q 1 (center * ((primePair U i j : ℝ) / S)) := by
  obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  have hp₀ := (primeCut_pos (positive_cell_index hi₁)).trans_le hp.1
  have hP := atCell_mark hp₀ hp.1 (by simpa only [primeCut, Nat.cast_add, Nat.cast_one] using hp.2)
  have hA : AtCell K (i + j) 0 (addPrime (fun _ : PUnit => p) q) ∨
      AtCell K (i + j + 1) 0 (addPrime (fun _ : PUnit => p) q) := by
    have hj₀ : 3 ≤ j + 1 := by unfold M at hj₁; omega
    have hh := hP.left (by norm_num [K] : 0 < K) hj₀
      (t := q) (by simpa only [primeCut, Nat.add_sub_cancel] using hq)
    simpa only [← Nat.add_assoc, Nat.add_sub_cancel] using hh
  have hU d (hd : d = i + j ∨ d = i + j + 1)
      (hP' : AtCell K d 0 (addPrime (fun _ : PUnit => p) q)) :
      Bound (addPrime (fun _ : PUnit => p) q) q 1 (center * ((primePair U i j : ℝ) / S)) := by
    have hm : d ∈ Ico (2 * M) (2 * primeStop) := mem_Ico.mpr ⟨by omega, by omega⟩
    have hH : d < H := by
      have := (mem_Ico.mp hm).2
      norm_num [H, primeStop, K] at *
      omega
    have hg := (htab hH hP').1 ((primeCheck_top hc).2 d hm)
    have hq₁ : (1 / 8 : ℝ) ≤ q := by
      rw [← primeCut_M]
      exact (primeCut_mono hj₁).trans hq.1
    have hUd : (U d : ℝ) ≤ max (U (i + j) : ℝ) (U (i + j + 1) : ℝ) := by
      rcases hd with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hm' : (8 : ℝ) + (U d : ℝ) / S ≤ (primePair U i j : ℝ) / S := by
      unfold primePair
      push_cast
      rw [add_div, mul_div_cancel_right₀ _ primeS_pos.ne']
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hUd primeS_pos.le)
    unfold Grid.E ErrorBound at hg
    have h := hg.raise hq₁
    apply h.mono
    apply mul_le_mul_of_nonneg_left _ center_pos.le
    norm_num at hm' ⊢
    exact hm'
  exact hA.elim (hU (i + j) (Or.inl rfl)) (hU (i + j + 1) (Or.inr rfl))

private theorem prime_child_lower_at_cut {U L : ℕ → ℕ}
    (htab : PrimeTables U L) (hc : primeCheck U L = true)
    {i : ℕ} (hi : i ∈ Ico M primeStop) {p : ℝ}
    (hp : p ∈ Set.Ico (primeCut i) (primeCut (i + 1)))
    {k : ℕ} (hk : M ≤ k) (hki : k ≤ i) :
    Bound (fun _ : PUnit => p) (primeCut k) (-1)
      (center * (-8 + (L i : ℝ) / S + (primeEarlier U i k : ℝ) / ((S : ℝ) * primeT))) := by
  obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
  induction k, hk using Nat.le_induction with
  | base =>
    have hH : i < H := by norm_num [H, primeStop, K] at *; omega
    have hp₀ := (primeCut_pos (positive_cell_index hi₁)).trans_le hp.1
    have hg := (htab hH (atCell_mark hp₀ hp.1 (by simpa only [primeCut, Nat.cast_add, Nat.cast_one] using hp.2))).2
    unfold Grid.E ErrorBound at hg
    simpa [primeCut_M, primeEarlier] using hg
  | succ k hk ih =>
    have hk' : k < i := by omega
    have hpair (q : ℝ) (hq : q ∈ Set.Icc (primeCut k) (primeCut (k + 1))) :
        Bound (addPrime (fun _ : PUnit => p) q) q 1 (center * ((primePair U i k : ℝ) / S)) :=
      prime_pair_bound htab hc hi (mem_Icc.mpr ⟨hk, hk'.le⟩) hp hq
    have hK := prime_lower_log_shift (primeCut_pos (positive_cell_index hk))
      (primeCut_mono (Nat.le_succ k)) (primeCut_upper (by omega))
      (ih hk'.le) hpair
    apply hK.mono
    have hlog := primeHi_step (positive_cell_index hk)
    have hnon : 0 ≤ center * ((primePair U i k : ℝ) / S) :=
      mul_nonneg center_pos.le (div_nonneg (Nat.cast_nonneg _) primeS_pos.le)
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog hnon)).trans_eq
    rw [primeEarlier_succ U i k hk]
    push_cast
    ring

private theorem prime_child_lower {U L : ℕ → ℕ}
    (htab : PrimeTables U L) (hc : primeCheck U L = true)
    {i : ℕ} (hi : i ∈ Ico M primeStop) {p : ℝ}
    (hp : p ∈ Set.Ico (primeCut i) (primeCut (i + 1))) :
    Bound (fun _ : PUnit => p) p (-1)
      (center * (-8 + (L i : ℝ) / S + (primeEarlier U i i : ℝ) / ((S : ℝ) * primeT)) +
        (center * ((primePair U i i : ℝ) / S)) * (Real.log p - Real.log (primeCut i))) := by
  obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
  have hp₁ := hp.2.trans (primeCut_upper (by omega))
  exact prime_lower_log_shift (primeCut_pos (positive_cell_index hi₁)) hp.1 hp₁
    (prime_child_lower_at_cut htab hc hi hp hi₁ le_rfl)
    (fun q hq => prime_pair_bound htab hc hi (mem_Icc.mpr ⟨hi₁, le_rfl⟩) hp
      ⟨hq.1, hq.2.trans hp.2.le⟩)

theorem prime_cell_upper {U L : ℕ → ℕ} (htab : PrimeTables U L) (hc : primeCheck U L = true)
    {i : ℕ} (hi : i ∈ Ico M primeStop) {F : ℝ}
    (hF : Bound (fun z : Fin 0 => Fin.elim0 z) (primeCut i) 1 F) :
    Bound (fun z : Fin 0 => Fin.elim0 z) (primeCut (i + 1)) 1
      (F - center * ((primeRaw U L i * primeLo i : ℕ) : ℝ) / (primeDenominator : ℝ)) := by
  obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
  by_cases hraw : 0 < primeRaw U L i
  · let A := center * (-8 + (L i : ℝ) / S + (primeEarlier U i i : ℝ) / ((S : ℝ) * primeT))
    let B := center * ((primePair U i i : ℝ) / S)
    let D := Real.log (primeCut (i + 1)) - Real.log (primeCut i)
    have hB : 0 ≤ B := mul_nonneg center_pos.le (div_nonneg (Nat.cast_nonneg _) primeS_pos.le)
    have hchild (p : ℝ) (hp : p ∈ Set.Ico (primeCut i) (primeCut (i + 1))) :
        Bound (addPrime (fun z : Fin 0 => Fin.elim0 z) p) p (-1)
          (A + B * (Real.log p - Real.log (primeCut i))) := by
      have h := prime_child_lower htab hc hi hp
      intro ε hε
      obtain ⟨δ, hδ, hh⟩ := h ε hε
      refine ⟨δ, hδ, fun f hf a ha => ?_⟩
      let g : Family PUnit := fun n _ => f n none
      have hg : Regular (fun _ : PUnit => p) δ g := by
        obtain ⟨c, hc₀, hreg⟩ := hf
        refine ⟨c, hc₀, ?_⟩
        filter_upwards [hreg] with n hn
        refine ⟨fun _ => hn.1 none, ?_⟩
        simpa only [g, Fintype.prod_unique, Fintype.prod_option, Fintype.prod_empty, mul_one, show (default : Option (Fin 0)) = none from rfl] using hn.2
      filter_upwards [hh g hg a ha] with n hn
      simpa only [score, g, Fintype.prod_unique, Fintype.prod_option, Fintype.prod_empty, mul_one, show (default : Option (Fin 0)) = none from rfl] using hn
    have h := prime_upper_log_shift (primeCut_pos (positive_cell_index hi₁))
      (primeCut_lt (Nat.lt_succ_self i)) (primeCut_upper (by omega)) hF hchild
    apply h.mono
    change F + D * (A + B * D / 2) ≤ _
    have hDlo : (primeLo i : ℝ) / primeT ≤ D := primeLo_step (positive_cell_index hi₁)
    have hDhi : D ≤ (primeHi i : ℝ) / primeT := primeHi_step (positive_cell_index hi₁)
    have hD₀ : 0 ≤ D := (by positivity : 0 ≤ (primeLo i : ℝ) / primeT).trans hDlo
    let R := -(center * (primeRaw U L i : ℝ) / (2 * (S : ℝ) * primeT))
    have hR : R ≤ 0 := neg_nonpos.mpr
      (div_nonneg (mul_nonneg center_pos.le (Nat.cast_nonneg _)) (by positivity))
    have hR_eq : A + B * ((primeHi i : ℝ) / primeT) / 2 = R := by
      dsimp [A, B, R]
      rw [primeRaw_cast hraw, primeDebit_eq U i hi₁]
      push_cast
      field_simp [primeS_pos.ne', primeT_pos.ne']
      ring
    have hhalf : A + B * D / 2 ≤ R := by
      rw [← hR_eq]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDhi hB) (by norm_num))
    calc
      _ ≤ F + D * R := add_le_add le_rfl (mul_le_mul_of_nonneg_left hhalf hD₀)
      _ ≤ F + ((primeLo i : ℝ) / primeT) * R := add_le_add le_rfl (mul_le_mul_of_nonpos_right hDlo hR)
      _ = _ := by
        dsimp [R, primeDenominator]
        push_cast
        ring
  · have hz : primeRaw U L i = 0 := by omega
    simpa only [hz, zero_mul, Nat.cast_zero, mul_zero, zero_div, sub_zero] using
      hF.raise (primeCut_mono (Nat.le_succ i))

end

end LegendreFloor.RedGrid

end PartGridPrimeCell

section PartGridPrime

open Finset Filter LegendreFloor.Sieve
open scoped Topology

namespace LegendreFloor.RedGrid

noncomputable section

private theorem prime_upper_at_cut {U L : ℕ → ℕ}
    (htab : PrimeTables U L) (hc : primeCheck U L = true)
    {k : ℕ} (hk : M ≤ k) (hks : k ≤ primeStop) :
    Bound (fun z : Fin 0 => Fin.elim0 z) (primeCut k) 1
      (center * (8 + (U 0 : ℝ) / S) -
        center * ((∑ i ∈ Ico M k, primeRaw U L i * primeLo i : ℕ) : ℝ) /
          (primeDenominator : ℝ)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hP := atCell_empty (K := K) (by norm_num [K])
    have h := (htab (by norm_num [H] : 0 < H) hP).1 (primeCheck_top hc).1
    unfold Grid.E ErrorBound at h
    simpa [primeCut_M] using h
  | succ k hk ih =>
    have hki : k ∈ Ico M primeStop := mem_Ico.mpr ⟨hk, by omega⟩
    have h := prime_cell_upper htab hc hki (ih (by omega))
    apply h.mono
    rw [show Ico M (k + 1) = insert k (Ico M k) by ext j; simp only [mem_Ico, mem_insert]; omega,
      sum_insert (by simp)]
    push_cast
    ring_nf
    exact le_rfl

private theorem real_sub_le_nat_sub (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge h))

private theorem prime_fraction (c s t u v : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    c * (8 + u / s) - c * v / (2 * s * t ^ 2) =
      c * ((2 * (8 * s + u) * t ^ 2 - v) / (2 * s * t ^ 2)) := by
  field_simp [hs, ht]

private theorem prime_upper_normalized {U L : ℕ → ℕ}
    (htab : PrimeTables U L) (hc : primeCheck U L = true) :
    Bound (fun z : Fin 0 => Fin.elim0 z) (23 / 100) 1 (292259 / 100000) := by
  have h := prime_upper_at_cut htab hc (show M ≤ primeStop by norm_num [M, primeStop, K]) le_rfl
  rw [primeCut_stop] at h
  apply h.mono
  have hDen : 0 < (primeDenominator : ℝ) := by
    unfold primeDenominator
    push_cast
    exact mul_pos (mul_pos (by norm_num) primeS_pos) (pow_pos primeT_pos _)
  have hsubR : (2 : ℝ) * (8 * (S : ℝ) + (U 0 : ℝ)) * (primeT : ℝ) ^ 2 -
      (primeSaving U L : ℝ) ≤ (primeNumerator U L : ℝ) := by
    have hh := real_sub_le_nat_sub (2 * (8 * S + U 0) * primeT ^ 2) (primeSaving U L)
    change _ ≤ (primeNumerator U L : ℝ) at hh
    push_cast at hh
    exact hh
  have hCert : (100000 : ℝ) * 56145948357 * (primeNumerator U L : ℝ) ≤
      292259 * 100000000000 * (primeDenominator : ℝ) := by exact_mod_cast primeCheck_num hc
  have hNum : ((56145948357 : ℝ) / 100000000000) * ((primeNumerator U L : ℝ) / primeDenominator)
      ≤ 292259 / 100000 := by
    rw [← mul_div_assoc, div_le_iff₀ hDen, div_mul_eq_mul_div,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 100000000000)]
    linarith only [hCert]
  change _ - center * (primeSaving U L : ℝ) / (primeDenominator : ℝ) ≤ _
  have hEq : center * (8 + (U 0 : ℝ) / S) - center * (primeSaving U L : ℝ) / (primeDenominator : ℝ) =
      center * ((2 * (8 * (S : ℝ) + (U 0 : ℝ)) * (primeT : ℝ) ^ 2 -
        (primeSaving U L : ℝ)) / (primeDenominator : ℝ)) := by
    unfold primeDenominator
    push_cast
    exact prime_fraction _ _ _ _ _ primeS_pos.ne' primeT_pos.ne'
  rw [hEq]
  exact ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsubR hDen.le) center_pos.le).trans
    (mul_le_mul_of_nonneg_right center_upper (by positivity))).trans hNum

private theorem primeWindow_le_sift {n : ℕ} (hn : 2 ≤ n) :
    (((Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter Nat.Prime).card : ℝ) ≤
      sift n ⌈X n ^ (23 / 100 : ℝ)⌉₊ (1 : AF) := by
  let w := ⌈X n ^ (23 / 100 : ℝ)⌉₊
  have hw (p : ℕ) (hp : p ∈ window n) : w ≤ p := by
    apply Nat.ceil_le.mpr
    have hs := Real.rpow_le_rpow_of_exponent_le (x_gt hn).le
      (by norm_num : (23 / 100 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hs
    apply hs.trans
    have hh := (mem_Ioc.mp hp).1.le
    unfold X
    exact_mod_cast hh
  have hsum : (((window n).filter Nat.Prime).card : ℝ) =
      ∑ p ∈ window n, (if p.Prime then 1 else 0 : ℝ) := by simp
  change (((window n).filter Nat.Prime).card : ℝ) ≤ sift n w (1 : AF)
  rw [hsum]
  unfold sift
  simp only [one_mul]
  apply sum_le_sum
  intro p hp
  rw [sieveCond_apply (window_ne_zero hp)]
  by_cases hp' : p.Prime
  · have hc : Nat.Coprime p (IwaniecLaborde.primorial w) := by
      apply IwaniecLaborde.coprime_primorial_iff.mpr
      intro q hq hqp
      rw [(Nat.prime_dvd_prime_iff_eq hq hp').mp hqp]
      exact hw p hp
    simp only [ite_eq_left hp', ite_eq_left hc, le_rfl]
  · simp only [ite_eq_right hp']
    split <;> norm_num

theorem prime_upper_of_check {U L : ℕ → ℕ} (htab : PrimeTables U L) (hc : primeCheck U L = true) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (((Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter Nat.Prime).card : ℝ) ≤
        (292259 / 100000 + ε) * n / Real.log n := by
  intro ε hε
  obtain ⟨δ, hδ, hBound⟩ := prime_upper_normalized htab hc ε hε
  let F : Family (Fin 0) := fun _ j => Fin.elim0 j
  have hF : Regular (fun j : Fin 0 => Fin.elim0 j) δ F := by
    refine ⟨1, one_pos, Filter.Eventually.of_forall fun _ => ⟨fun j => Fin.elim0 j, ?_⟩⟩
    simp
  have hbound := hBound F hF (23 / 100) (by simpa using hδ)
  filter_upwards [hbound, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : (0 : ℝ) < n := by linarith only [hnR]
  have hlog := Real.log_pos hnR
  have hsift := primeWindow_le_sift hn₂
  simp only [score, Fintype.prod_empty, mul_one, one_mul, log_square] at hn
  have hscaled :
      (2 * Real.log n) * (((Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter Nat.Prime).card : ℝ) ≤
        (292259 / 100000 + ε) * (2 * n) :=
    (mul_le_mul_of_nonneg_left hsift (by positivity)).trans ((div_le_iff₀ (by positivity)).mp hn)
  apply (le_div_iff₀ hlog).mpr
  linarith only [hscaled]

end

end LegendreFloor.RedGrid

end PartGridPrime

section PartGridPrimeFast

open Finset

namespace LegendreFloor.RedGrid

private def primeFold (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => primeFold f n + f (M + n)

private theorem primeFold_eq_sum (f : ℕ → ℕ) (n : ℕ) :
    primeFold f n = ∑ i ∈ range n, f (M + i) := by
  induction n with
  | zero => simp [primeFold]
  | succ n ih => rw [primeFold, sum_range_succ, ih]

private theorem primeFold_eq_Ico (f : ℕ → ℕ) (n : ℕ) :
    primeFold f (n - M) = ∑ i ∈ Ico M n, f i := by
  rw [primeFold_eq_sum, sum_Ico_eq_sum_range]

private def primeFastDebit (U : ℕ → ℕ) (i : ℕ) : ℕ :=
  primeFold (fun j => (if i = j then 1 else 2) * primePair U i j * primeHi j) (i + 1 - M)

private theorem primeFastDebit_eq (U : ℕ → ℕ) (i : ℕ) :
    primeFastDebit U i = primeDebit U i := by
  rw [primeFastDebit, primeFold_eq_Ico, primeDebit]
  congr 1

private def primeFastSaving (U L : ℕ → ℕ) : ℕ :=
  primeFold (fun i =>
    (2 * (8 * S) * primeT - (2 * L i * primeT + primeFastDebit U i)) * primeLo i)
    (primeStop - M)

private theorem primeFastSaving_eq (U L : ℕ → ℕ) :
    primeFastSaving U L = primeSaving U L := by
  rw [primeFastSaving, primeFold_eq_Ico, primeSaving]
  simp only [primeFastDebit_eq, primeRaw]

/-- The prime certificate with both sums evaluated by recursion on natural numbers. -/
def primeFast (U L : ℕ → ℕ) : Bool :=
  decide (U 0 < top K) &&
    (List.range (2 * primeStop - 2 * M)).all (fun j => decide (U (j + 2 * M) < top K)) &&
    decide (100000 * 56145948357 * (2 * (8 * S + U 0) * primeT ^ 2 - primeFastSaving U L) ≤
      292259 * 100000000000 * primeDenominator)

theorem primeFast_eq (U L : ℕ → ℕ) : primeFast U L = primeCheck U L := by
  exact congrArg (fun z : ℕ =>
    decide (U 0 < top K) &&
    (List.range (2 * primeStop - 2 * M)).all (fun j => decide (U (j + 2 * M) < top K)) &&
    decide (100000 * 56145948357 * (2 * (8 * S + U 0) * primeT ^ 2 - z) ≤
      292259 * 100000000000 * primeDenominator)) (primeFastSaving_eq U L)

theorem primeCheck_of_fast {U L : ℕ → ℕ} (h : primeFast U L = true) :
    primeCheck U L = true := (primeFast_eq U L).symm.trans h

end LegendreFloor.RedGrid

end PartGridPrimeFast

section PartGridPrimeCost

namespace LegendreFloor.RedGrid

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem prime_cost : primeCheck (Pack.digit 65 dataMidU) (Pack.digit 65 dataMidL) = true := by
  apply primeCheck_of_fast
  decide +kernel

end LegendreFloor.RedGrid

end PartGridPrimeCost

section PartGridCurve

namespace LegendreFloor.RedGrid

open Sieve Pack Filter

noncomputable section

private theorem grid_row {i : ℕ} (hi : i < H) : i < N ∧ col i = i ∧ row i = 0 := by
  have h : inside i 0 := ⟨hi, by decide, .inl rfl⟩
  simpa only [slot,zero_mul,add_zero] using
    And.intro h.slot_lt (And.intro h.col_slot h.row_slot)

private theorem full_good : FullGood fullPair.1 fullPair.2 := by
  intro ι _ _ P d hd hp
  exact grid_proof hd hp

theorem curve {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {i : ℕ}
    (hi' : i < K/2) (hp : AtCell K i 0 P) :
    Bound P (9/100) (-1) (-((lo i : ℝ)/T)) ∧
      Bound P (9/100) 1 ((hi i : ℝ)/T) ∧
      Bound P (2001/10000) (-1) (-((reserve i : ℝ)/T)) := by
  have h : i < H := hi'
  obtain ⟨hd,hc,hr⟩ := grid_row h
  have hP : AtCell K (col i) (row i) P := by rw [hc,hr]; exact hp
  obtain ⟨hu,hl,_,_,hL,hQ⟩ := data_correct
  have e : (earlyPair.1 i < top K → Grid.E P (9/100) 1 (earlyPair.1 i)) ∧
      Grid.E P (9/100) (-1) (earlyPair.2 i) := early_proof hd hP
  have z := late_proof full_good h hp
  refine ⟨?_,?_,?_⟩
  · rw [lo,hl.digit_eq h]
    exact lower_of_error (a := 9) (b := 100) (by decide) (by decide) e.2
  · rw [hi,hu.digit_eq h]
    exact upper_of_error (a := 9) (b := 100) (by decide) (by decide) (e.1 (early_lt h))
  · rw [reserve,lateVal,hL.digit_eq h,hQ.digit_eq h]
    exact lower_of_error (a := 2001) (b := 10000) (by decide) (by decide) z

theorem prime_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (((Finset.Ioc (n^2) (n^2+2*n)).filter Nat.Prime).card : ℝ) ≤
      (292259/100000+ε)*n/Real.log n := by
  refine prime_upper_of_check ?_ prime_cost
  intro ι _ _ P d hd hp
  obtain ⟨_,_,hu,hl,_⟩ := data_correct
  rw [hu.digit_eq hd,hl.digit_eq hd]
  obtain ⟨h,hc,hr⟩ := grid_row hd
  apply full_good h
  rw [hc,hr]
  exact hp

end
end LegendreFloor.RedGrid

end PartGridCurve

section PartProjectionCurves

open Finset

namespace LegendreFloor.RedA

def curveStart (grade : ℕ) : ℕ := 12*grade/7

def curveStop (degr grade : ℕ) : ℕ :=
  (300*(grade+degr)+42*min degr (grade/279))/175 + 1

private def curveScan (combine : ℕ → ℕ → ℕ) (value : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => value start
  | n+1 => combine (curveScan combine value start n) (value (start+n+1))

private def curveExtremum (combine : ℕ → ℕ → ℕ) (value : ℕ → ℕ) (degr grade : ℕ) : ℕ :=
  let start := curveStart grade
  let stop := curveStop degr grade
  if start < stop ∧ stop ≤ RedGrid.K/2 then curveScan combine value start (stop-start-1) else 0

def pilotLo (degr grade : ℕ) : ℕ := curveExtremum min RedGrid.lo degr grade
def pilotHi (degr grade : ℕ) : ℕ := curveExtremum max RedGrid.hi degr grade
def curveReserve (degr grade : ℕ) : ℕ := curveExtremum min RedGrid.reserve degr grade

private theorem curveScan_le_of_rel (combine : ℕ → ℕ → ℕ) (value : ℕ → ℕ)
    (rel : ℕ → ℕ → Prop) (hrefl : ∀ u, rel u u) (htrans : ∀ {u v w}, rel u v → rel v w → rel u w)
    (hcombine : ∀ u v, rel (combine u v) u ∧ rel (combine u v) v)
    (start n : ℕ) {i : ℕ} (hstart : start ≤ i) (hi : i ≤ start+n) :
    rel (curveScan combine value start n) (value i) := by
  induction n with
  | zero =>
    obtain rfl : i = start := by omega
    exact hrefl _
  | succ n ih =>
    rw [curveScan]
    by_cases h : i ≤ start+n
    · exact htrans (hcombine _ _).1 (ih h)
    · obtain rfl : i = start+n+1 := by omega
      exact (hcombine _ _).2

private theorem curveExtremum_rel (combine : ℕ → ℕ → ℕ) (value : ℕ → ℕ)
    (rel : ℕ → ℕ → Prop) (hrefl : ∀ u, rel u u) (htrans : ∀ {u v w}, rel u v → rel v w → rel u w)
    (hcombine : ∀ u v, rel (combine u v) u ∧ rel (combine u v) v)
    {degr grade i : ℕ} (hstart : curveStart grade ≤ i) (hi : i < curveStop degr grade)
    (hstop : curveStop degr grade ≤ RedGrid.K/2) :
    rel (curveExtremum combine value degr grade) (value i) := by
  rw [curveExtremum, ite_eq_left ⟨hstart.trans_lt hi,hstop⟩]
  exact curveScan_le_of_rel combine value rel hrefl htrans hcombine _ _ hstart (by omega)

theorem pilotLo_le {degr grade i : ℕ} (hstart : curveStart grade ≤ i)
    (hi : i < curveStop degr grade) (hstop : curveStop degr grade ≤ RedGrid.K/2) :
    pilotLo degr grade ≤ RedGrid.lo i :=
  curveExtremum_rel min RedGrid.lo (· ≤ ·) (fun _ => le_rfl) le_trans
    (fun _ _ => ⟨min_le_left _ _,min_le_right _ _⟩) hstart hi hstop

theorem le_pilotHi {degr grade i : ℕ} (hstart : curveStart grade ≤ i)
    (hi : i < curveStop degr grade) (hstop : curveStop degr grade ≤ RedGrid.K/2) :
    RedGrid.hi i ≤ pilotHi degr grade :=
  curveExtremum_rel max RedGrid.hi (· ≥ ·) (fun _ => le_rfl) (fun h₁ h₂ => h₂.trans h₁)
    (fun _ _ => ⟨le_max_left _ _,le_max_right _ _⟩) hstart hi hstop

theorem curveReserve_le {degr grade i : ℕ} (hstart : curveStart grade ≤ i)
    (hi : i < curveStop degr grade) (hstop : curveStop degr grade ≤ RedGrid.K/2) :
    curveReserve degr grade ≤ RedGrid.reserve i :=
  curveExtremum_rel min RedGrid.reserve (· ≤ ·) (fun _ => le_rfl) le_trans
    (fun _ _ => ⟨min_le_left _ _,min_le_right _ _⟩) hstart hi hstop

theorem pilotLo_le_pilotHi (degr grade : ℕ) : pilotLo degr grade ≤ pilotHi degr grade := by
  by_cases h : curveStart grade < curveStop degr grade ∧ curveStop degr grade ≤ RedGrid.K/2
  · refine (pilotLo_le le_rfl h.1 h.2).trans
      (le_trans ?_ (le_pilotHi le_rfl h.1 h.2))
    unfold RedGrid.lo RedGrid.hi RedGrid.lowerPoint RedGrid.upperPoint
    apply Nat.le_succ_of_le
    exact Nat.div_le_div_right (Nat.mul_le_mul (by decide)
      ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)))
  · simp only [pilotLo, pilotHi, curveExtremum, h, ite_false, le_refl]

theorem curveReserve_le_constant (degr grade : ℕ) : curveReserve degr grade ≤ 2^38 := by
  have hv (i : ℕ) : RedGrid.reserve i ≤ 2^38 := by
    unfold RedGrid.reserve RedGrid.lowerPoint
    have h : (10 * 2001 * RedGrid.S) * 2^38 ≥ 56145948356 * (RedGrid.S * 10000) := by
      norm_num [RedGrid.S]
    exact Nat.div_le_of_le_mul ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans h)
  unfold curveReserve curveExtremum
  dsimp only
  split
  · generalize curveStart grade = start
    generalize curveStop degr grade - start - 1 = n
    cases n with
    | zero => exact hv _
    | succ n => exact (min_le_right _ _).trans (hv _)
  · exact Nat.zero_le _

theorem pilotHi_le_constant (degr grade : ℕ) : pilotHi degr grade ≤ 2^73 := by
  have hv (i : ℕ) : RedGrid.hi i ≤ 2^73 := by
    have hx : Pack.digit 65 RedGrid.dataEarlyU i ≤ 2^65 :=
      (Nat.mod_lt _ (by decide)).le
    have hn := Nat.mul_le_mul_left 56145948357
      (Nat.add_le_add_left (Nat.mul_le_mul_left 9 hx) (RedGrid.S*100))
    exact (Nat.add_le_add_right (Nat.div_le_div_right hn) 1).trans (by decide)
  unfold pilotHi curveExtremum
  dsimp only
  split
  · generalize curveStart grade = start
    generalize curveStop degr grade - start - 1 = n
    induction n with
    | zero => exact hv _
    | succ n ih => exact max_le ih (hv _)
  · exact Nat.zero_le _

noncomputable section

def InCurveBand (degr grade : ℕ) (x : ℝ) : Prop :=
  (grade : ℝ)/1400 ≤ x ∧
    x ≤ ((grade : ℝ)+degr)/1400 + (min degr (grade/279) : ℕ)/10000

theorem isCompact_curveBand (degr grade : ℕ) : IsCompact {x | InCurveBand degr grade x} :=
  isCompact_Icc

private theorem scaled_start_le (grade : ℕ) :
    (curveStart grade : ℝ) ≤ (RedGrid.K : ℝ)*((grade : ℝ)/1400) := by
  have hnat : curveStart grade * 7 ≤ 12*grade := Nat.div_mul_le_self _ _
  have hr : (curveStart grade : ℝ) * 7 ≤ 12*(grade : ℝ) := by exact_mod_cast hnat
  norm_num [RedGrid.K]
  linarith

private theorem scaled_stop_lt (degr grade : ℕ) :
    (RedGrid.K : ℝ) * (((grade : ℝ)+degr)/1400 + (min degr (grade/279) : ℕ)/10000) <
       (curveStop degr grade : ℝ) := by
  let a := 300*(grade+degr)+42*min degr (grade/279)
  have hn : a < (a/175+1)*175 := by
    have hr := Nat.mod_lt a (by decide : 0 < 175)
    have hh := Nat.div_add_mod a 175
    omega
  have hr : (a : ℝ) < (curveStop degr grade : ℝ) * (175 : ℝ) := by exact_mod_cast hn
  push_cast [a] at hr
  norm_num [RedGrid.K]
  linarith

theorem curveCell {degr grade : ℕ} {x : ℝ} (hx : InCurveBand degr grade x) :
    ∃ i : ℕ, curveStart grade ≤ i ∧ i < curveStop degr grade ∧
      (i : ℝ)/RedGrid.K ≤ x ∧ x < ((i : ℝ)+1)/RedGrid.K := by
  have hx₀ : 0 ≤ x := (by positivity : 0 ≤ (grade : ℝ)/1400).trans hx.1
  have hK : (0 : ℝ) < RedGrid.K := by norm_num [RedGrid.K]
  have h₀ : 0 ≤ (RedGrid.K : ℝ)*x := mul_nonneg hK.le hx₀
  let i := ⌊(RedGrid.K : ℝ) * x⌋₊
  refine ⟨i, ?_, ?_, ?_, ?_⟩
  · apply Nat.le_floor
    exact (scaled_start_le grade).trans (mul_le_mul_of_nonneg_left hx.1 hK.le)
  · exact (Nat.floor_lt h₀).mpr ((mul_le_mul_of_nonneg_left hx.2 hK.le).trans_lt (scaled_stop_lt degr grade))
  · apply (div_le_iff₀ hK).mpr
    rw [mul_comm]
    exact Nat.floor_le h₀
  · apply (lt_div_iff₀ hK).mpr
    rw [mul_comm]
    have hi := (Nat.floor_lt h₀).mp (Nat.lt_succ_self i)
    exact_mod_cast hi

theorem curveBand_unit {degr grade : ℕ} {x : ℝ} (hx : InCurveBand degr grade x)
    (hstop : curveStop degr grade ≤ RedGrid.K/2) : 0 ≤ x ∧ x < 1 := by
  obtain ⟨i, _, hi, hlo, hhi⟩ := curveCell hx
  refine ⟨(by positivity : 0 ≤ (i : ℝ)/RedGrid.K).trans hlo, hhi.trans_le ?_⟩
  have hi' : i+1 ≤ 1200 := by
    have h := hi.trans_le hstop
    norm_num [RedGrid.K] at h
    omega
  have hc : (i : ℝ)+1 ≤ 1200 := by exact_mod_cast hi'
  norm_num [RedGrid.K]
  linarith

open Sieve

theorem projection_curves {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ}
    {degr grade : ℕ} (hP : ∀ j, 0 < P j)
    (hx : InCurveBand degr grade (∑ j, P j))
    (hstop : curveStop degr grade ≤ RedGrid.K/2) :
    Bound P (9/100) (-1) (-((pilotLo degr grade : ℝ)/RedGrid.T)) ∧
    Bound P (9/100) 1 ((pilotHi degr grade : ℝ)/RedGrid.T) ∧
    Bound P (2001/10000) (-1) (-((curveReserve degr grade : ℝ)/RedGrid.T)) := by
  obtain ⟨i, his, hie, hlo, hhi⟩ := curveCell hx
  have hcell : AtCell RedGrid.K i 0 P := by
    refine ⟨hP, ⊤, ?_⟩
    simpa [InColumnBox] using And.intro hlo hhi
  obtain ⟨hL,hU,hR⟩ := RedGrid.curve (hie.trans_le hstop) hcell
  have hT : (0 : ℝ) ≤ RedGrid.T := by positivity
  refine ⟨hL.mono (neg_le_neg (div_le_div_of_nonneg_right ?_ hT)),
    hU.mono (div_le_div_of_nonneg_right ?_ hT),
    hR.mono (neg_le_neg (div_le_div_of_nonneg_right ?_ hT))⟩
  · exact_mod_cast pilotLo_le his hie hstop
  · exact_mod_cast le_pilotHi his hie hstop
  · exact_mod_cast curveReserve_le his hie hstop

end
end LegendreFloor.RedA

end PartProjectionCurves

section PartCertCurveCacheBase

namespace LegendreFloor.RedA.Cert

/-- Validate the packed row at each grade covered by the cache. -/
def curveCacheRowValid (word : ℕ) (f : ℕ → ℕ) (limit : ℕ := 396) : Bool :=
  (List.range limit).all fun t => decide (Pack.digit 44 word t = f t)

theorem curveCacheRow_eq {word limit : ℕ} {f : ℕ → ℕ} (h : curveCacheRowValid word f limit = true)
    {t : ℕ} (ht : t < limit) : Pack.digit 44 word t = f t := by
  simp only [curveCacheRowValid, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h t ht

end LegendreFloor.RedA.Cert

end PartCertCurveCacheBase
