import Mathlib
import Conjectures.Cuts.Refute82904f2da4fcd91b9fbb1f81.Defs

/-!
Lower bound on |Eset M| via 2-prime and 3-prime N^(1/7)-rough composites across a
24-block uniform exponent grid in (1/7, 1/2), giving H / (M * |E|) <= 14/100 eventually.
-/

namespace RefuteLa5

open Filter Finset Real MeasureTheory
open scoped Topology

/-! #### Computable rational grid check -/

def e2TermQ (i : ℕ) : ℚ :=
  ((1 : ℚ) / (10 + i : ℕ) - 1 / (2 * ((10 + i : ℕ) : ℚ) ^ 2)) / (1 - ((10 + i : ℕ) : ℚ) / 70)

def e3TermQ (i j : ℕ) : ℚ :=
  if i < j ∧ i + 2 * j ≤ 36 then
    (((1 : ℚ) / (10 + i : ℕ) - 1 / (2 * ((10 + i : ℕ) : ℚ) ^ 2)) *
     ((1 : ℚ) / (10 + j : ℕ) - 1 / (2 * ((10 + j : ℕ) : ℚ) ^ 2))) /
    (1 - ((10 + i : ℕ) : ℚ) / 70 - ((10 + j : ℕ) : ℚ) / 70)
  else 0

def gridPairs : Finset (ℕ × ℕ) :=
  (Finset.range 24 ×ˢ Finset.range 24).filter fun ij =>
    ij.1 < ij.2 ∧ ij.1 + 2 * ij.2 ≤ 36

def e2SumQ : ℚ := ∑ i ∈ Finset.range 24, e2TermQ i

def e3SumQ : ℚ :=
  ∑ ij ∈ gridPairs,
    (((1 : ℚ) / (10 + ij.1 : ℕ) - 1 / (2 * ((10 + ij.1 : ℕ) : ℚ) ^ 2)) *
     ((1 : ℚ) / (10 + ij.2 : ℕ) - 1 / (2 * ((10 + ij.2 : ℕ) : ℚ) ^ 2))) /
    (1 - ((10 + ij.1 : ℕ) : ℚ) / 70 - ((10 + ij.2 : ℕ) : ℚ) / 70)

def e2Num (i : ℕ) : ℕ :=
  (100000 * (2 * (10 + i) - 1) * 70) / (2 * (10 + i) ^ 2 * (60 - i))

def e3Num (i j : ℕ) : ℕ :=
  if i < j ∧ i + 2 * j ≤ 36 then
    (100000 * (2 * (10 + i) - 1) * (2 * (10 + j) - 1) * 70) /
      (4 * (10 + i) ^ 2 * (10 + j) ^ 2 * (50 - i - j))
  else 0

lemma sum_range_eq_list_nat (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

lemma e2Num_sum_ge : 171470 ≤ ∑ i ∈ Finset.range 24, e2Num i := by
  rw [sum_range_eq_list_nat]
  decide

lemma e3Num_sum_ge : 80150 ≤ ∑ i ∈ Finset.range 24, ∑ j ∈ Finset.range 24, e3Num i j := by
  have h1 : ∀ i : ℕ, (∑ j ∈ Finset.range 24, e3Num i j) =
      ((List.range 24).map fun j => e3Num i j).sum := fun i => sum_range_eq_list_nat 24 (e3Num i)
  simp only [h1]
  rw [sum_range_eq_list_nat]
  decide

lemma e2Num_le_e2TermQ {i : ℕ} (hi : i < 24) : (e2Num i : ℚ) / 100000 ≤ e2TermQ i := by
  unfold e2Num e2TermQ
  have hden_pos : 0 < 2 * (10 + i) ^ 2 * (60 - i) :=
    Nat.mul_pos (by positivity) (by omega)
  have hdiv : ((100000 * (2 * (10 + i) - 1) * 70) / (2 * (10 + i) ^ 2 * (60 - i))) *
      (2 * (10 + i) ^ 2 * (60 - i)) ≤ 100000 * (2 * (10 + i) - 1) * 70 :=
    Nat.div_mul_le_self _ _
  have hdivQ : (((100000 * (2 * (10 + i) - 1) * 70) / (2 * (10 + i) ^ 2 * (60 - i)) : ℕ) : ℚ) *
      ((2 * (10 + i) ^ 2 * (60 - i) : ℕ) : ℚ) ≤ ((100000 * (2 * (10 + i) - 1) * 70 : ℕ) : ℚ) := by
    exact_mod_cast hdiv
  have h60 : ((60 - i : ℕ) : ℚ) = 60 - (i : ℚ) := by rw [Nat.cast_sub (by omega)]; norm_num
  have h21 : ((2 * (10 + i) - 1 : ℕ) : ℚ) = 2 * (10 + (i : ℚ)) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hpos1 : (0 : ℚ) < (10 + (i : ℚ)) := by positivity
  have hpos2 : (0 : ℚ) < 60 - (i : ℚ) := by
    have : (i : ℚ) < 24 := by exact_mod_cast hi
    linarith
  have hrew : ((1 : ℚ) / (10 + i : ℕ) - 1 / (2 * ((10 + i : ℕ) : ℚ) ^ 2)) /
      (1 - ((10 + i : ℕ) : ℚ) / 70) =
      (2 * (10 + (i : ℚ)) - 1) * 70 / (2 * (10 + (i : ℚ)) ^ 2 * (60 - (i : ℚ))) := by
    push_cast
    have h1 : (1 - (10 + (i : ℚ)) / 70) = (60 - (i : ℚ)) / 70 := by ring
    rw [h1]
    field_simp [hpos1.ne', hpos2.ne']
  rw [hrew, div_le_div_iff₀ (by norm_num) (by positivity)]
  push_cast at hdivQ
  rw [h60, h21] at hdivQ
  linarith

lemma e3Num_le_e3TermQ {i j : ℕ} (hi : i < 24) (hj : j < 24) :
    (e3Num i j : ℚ) / 100000 ≤ e3TermQ i j := by
  unfold e3Num e3TermQ
  split_ifs with h
  · have h50 : i + j < 50 := by omega
    have hden_pos : 0 < 4 * (10 + i) ^ 2 * (10 + j) ^ 2 * (50 - i - j) := by
      have : 0 < 50 - i - j := by omega
      have h1 : 0 < 4 * (10 + i) ^ 2 := by positivity
      have h2 : 0 < (10 + j) ^ 2 := by positivity
      exact Nat.mul_pos (Nat.mul_pos h1 h2) this
    have hdiv : ((100000 * (2 * (10 + i) - 1) * (2 * (10 + j) - 1) * 70) /
        (4 * (10 + i) ^ 2 * (10 + j) ^ 2 * (50 - i - j))) *
        (4 * (10 + i) ^ 2 * (10 + j) ^ 2 * (50 - i - j)) ≤
        100000 * (2 * (10 + i) - 1) * (2 * (10 + j) - 1) * 70 :=
      Nat.div_mul_le_self _ _
    have hdivQ : (((100000 * (2 * (10 + i) - 1) * (2 * (10 + j) - 1) * 70) /
        (4 * (10 + i) ^ 2 * (10 + j) ^ 2 * (50 - i - j)) : ℕ) : ℚ) *
        ((4 * (10 + i) ^ 2 * (10 + j) ^ 2 * (50 - i - j) : ℕ) : ℚ) ≤
        ((100000 * (2 * (10 + i) - 1) * (2 * (10 + j) - 1) * 70 : ℕ) : ℚ) := by
      exact_mod_cast hdiv
    have h50Q : ((50 - i - j : ℕ) : ℚ) = 50 - (i : ℚ) - (j : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    have h2i : ((2 * (10 + i) - 1 : ℕ) : ℚ) = 2 * (10 + (i : ℚ)) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2j : ((2 * (10 + j) - 1 : ℕ) : ℚ) = 2 * (10 + (j : ℚ)) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hpi : (0 : ℚ) < 10 + (i : ℚ) := by positivity
    have hpj : (0 : ℚ) < 10 + (j : ℚ) := by positivity
    have hp50 : (0 : ℚ) < 50 - (i : ℚ) - (j : ℚ) := by
      have : (i : ℚ) + (j : ℚ) < 50 := by exact_mod_cast h50
      linarith
    have hrew : (((1 : ℚ) / (10 + i : ℕ) - 1 / (2 * ((10 + i : ℕ) : ℚ) ^ 2)) *
        ((1 : ℚ) / (10 + j : ℕ) - 1 / (2 * ((10 + j : ℕ) : ℚ) ^ 2))) /
        (1 - ((10 + i : ℕ) : ℚ) / 70 - ((10 + j : ℕ) : ℚ) / 70) =
        (2 * (10 + (i : ℚ)) - 1) * (2 * (10 + (j : ℚ)) - 1) * 70 /
          (4 * (10 + (i : ℚ)) ^ 2 * (10 + (j : ℚ)) ^ 2 * (50 - (i : ℚ) - (j : ℚ))) := by
      push_cast
      have h1 : 1 - (10 + (i : ℚ)) / 70 - (10 + (j : ℚ)) / 70 = (50 - (i : ℚ) - (j : ℚ)) / 70 := by ring
      rw [h1]
      field_simp [hpi.ne', hpj.ne', hp50.ne']
      ring
    rw [hrew, div_le_div_iff₀ (by norm_num) (by positivity)]
    push_cast at hdivQ
    rw [h50Q, h2i, h2j] at hdivQ
    linarith
  · simp

lemma grid_const_check :
    (715 : ℚ) / 100 * (1001 / 1000 * (69315 / 100000)) ≤
      2 * ((199 / 200) ^ 2 * e2SumQ + (199 / 200) ^ 3 * e3SumQ) := by
  have he2 : (171470 : ℚ) / 100000 ≤ e2SumQ := by
    have h1 : (171470 : ℚ) ≤ ((∑ i ∈ Finset.range 24, e2Num i : ℕ) : ℚ) := by
      exact_mod_cast e2Num_sum_ge
    rw [Nat.cast_sum] at h1
    calc (171470 : ℚ) / 100000 ≤ (∑ i ∈ Finset.range 24, (e2Num i : ℚ)) / 100000 := by
          exact div_le_div_of_nonneg_right h1 (by norm_num)
      _ = ∑ i ∈ Finset.range 24, (e2Num i : ℚ) / 100000 := Finset.sum_div _ _ _
      _ ≤ ∑ i ∈ Finset.range 24, e2TermQ i :=
          Finset.sum_le_sum fun i hi => e2Num_le_e2TermQ (Finset.mem_range.mp hi)
  have he3 : (80150 : ℚ) / 100000 ≤ e3SumQ := by
    have h1 : (80150 : ℚ) ≤ ((∑ i ∈ Finset.range 24, ∑ j ∈ Finset.range 24, e3Num i j : ℕ) : ℚ) := by
      exact_mod_cast e3Num_sum_ge
    simp only [Nat.cast_sum] at h1
    have hrew : e3SumQ = ∑ i ∈ Finset.range 24, ∑ j ∈ Finset.range 24, e3TermQ i j := by
      unfold e3SumQ gridPairs
      rw [Finset.sum_filter, Finset.sum_product]
      rfl
    rw [hrew]
    calc (80150 : ℚ) / 100000
        ≤ (∑ i ∈ Finset.range 24, ∑ j ∈ Finset.range 24, (e3Num i j : ℚ)) / 100000 := by
          exact div_le_div_of_nonneg_right h1 (by norm_num)
      _ = ∑ i ∈ Finset.range 24, ∑ j ∈ Finset.range 24, (e3Num i j : ℚ) / 100000 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_div _ _ _
      _ ≤ ∑ i ∈ Finset.range 24, ∑ j ∈ Finset.range 24, e3TermQ i j :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            e3Num_le_e3TermQ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  linarith

/-! #### Noncomputable analytic prime-counting and Abel summation -/

noncomputable section

lemma log_one_add_ge {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hcont : ContinuousOn g (Set.Icc 0 x) := by
    have h1 : ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Set.Icc 0 x) :=
      (continuousOn_const.add continuousOn_id).log fun t ht => by
        change 1 + t ≠ 0; linarith [ht.1]
    have h2 : ContinuousOn (fun t : ℝ => t - t ^ 2 / 2) (Set.Icc 0 x) :=
      continuousOn_id.sub ((continuousOn_pow 2).div_const 2)
    exact h1.sub h2
  have hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log ht1
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - 2 * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
    convert h1.sub h2 using 1
    field_simp [ht1]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont ?_ ?_
    · intro t ht
      exact (hderiv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo 0 x := by simpa [interior_Icc] using ht
      rw [(hderiv t ht').deriv]
      have : 0 < 1 + t := by linarith [ht'.1]
      positivity
  have h0 : g 0 = 0 := by simp [g]
  have hle := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  dsimp only [g] at hle h0
  linarith

def pUpto (X : ℝ) : Finset ℕ := (Ioc 0 ⌊X⌋₊).filter Nat.Prime
def pSample (X c : ℝ) : Finset ℕ := (Ioc ⌊X⌋₊ ⌊c * X⌋₊).filter Nat.Prime
def pCount (x : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime then 1 else 0

lemma pCount_eq (x : ℝ) : pCount x = ((pUpto x).card : ℝ) := by
  have h : Icc 0 ⌊x⌋₊ = insert 0 (Ioc 0 ⌊x⌋₊) := by ext; simp
  rw [pCount, h, sum_insert (by simp)]
  simp [pUpto, sum_boole, Nat.not_prime_zero]

lemma pUpto_lim : Tendsto (fun X : ℝ => ((pUpto X).card : ℝ) * Real.log X / X) atTop (𝓝 1) := by
  have h := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 1) (a := 0) (by simp)
  simpa only [pUpto, Nat.modEq_one, and_true, Nat.totient_one, Nat.cast_one, inv_one] using h

lemma split_pCount {X c : ℝ} (hx : 0 ≤ X) (hc : 1 ≤ c) :
    (pUpto (c * X)).card = (pUpto X).card + (pSample X c).card := by
  have hd : Disjoint (pUpto X) (pSample X c) := by
    simp only [pUpto, pSample, disjoint_left, mem_filter, mem_Ioc]
    omega
  have he : pUpto (c * X) = pUpto X ∪ pSample X c := by
    unfold pUpto pSample
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _)
      (Nat.floor_le_floor (le_mul_of_one_le_left hx hc))]
  rw [he, card_union_of_disjoint hd]

lemma pSample_two_lim :
    Tendsto (fun X : ℝ => ((pSample X 2).card : ℝ) * Real.log X / X) atTop (𝓝 1) := by
  have h2 : Tendsto (fun X : ℝ => (2 : ℝ) * X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have t : Tendsto (fun X : ℝ => 1 - Real.log 2 / Real.log (2 * X)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp h2))
  have w := ((pUpto_lim.comp h2).mul t).const_mul (2 : ℝ)
  have y := w.sub pUpto_lim
  rw [show (2 : ℝ) * (1 * (1 - 0)) - 1 = 1 by ring] at y
  apply y.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
  have hp : 0 < X := by linarith
  have hl : Real.log (2 * X) ≠ 0 := (Real.log_pos (by linarith)).ne'
  simp only [Function.comp_apply, split_pCount hp.le (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_add]
  have hl' : Real.log (2 * X) = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hp.ne'
  field_simp
  rw [hl']
  ring

lemma pSample_two_lower :
    ∀ᶠ X : ℝ in atTop, 1 < X ∧ (199 : ℝ) / 200 * X ≤ ((pSample X 2).card : ℝ) * Real.log X := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    pSample_two_lim.eventually (lt_mem_nhds (show (199 : ℝ) / 200 < 1 by norm_num))] with X hx hX
  have hp : 0 < X := by linarith
  refine ⟨hx, ?_⟩
  have h1 := (lt_div_iff₀ hp).mp hX
  linarith

lemma pCount_range :
    ∀ᶠ t : ℝ in atTop, 1 < t ∧ (999 : ℝ) / 1000 * t ≤ pCount t * Real.log t ∧
      pCount t ≤ t / 100000 := by
  have h : Tendsto (fun t : ℝ => pCount t * Real.log t / t) atTop (𝓝 1) := by
    simpa only [pCount_eq] using pUpto_lim
  filter_upwards [h.eventually (lt_mem_nhds (show (999 : ℝ) / 1000 < 1 by norm_num)),
    h.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    tendsto_log_atTop.eventually (eventually_gt_atTop (200000 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with t hl hu ht hp
  have ht0 : 0 < t := by linarith
  have hl' := (lt_div_iff₀ ht0).mp hl
  have hu' := (div_lt_iff₀ ht0).mp hu
  refine ⟨hp, hl'.le, ?_⟩
  by_contra h'
  push Not at h'
  nlinarith

lemma lower_abel {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hc : ∀ t ∈ Set.Icc a b, (999 : ℝ) / 1000 * t ≤ pCount t * Real.log t)
    (he : pCount a ≤ a / 100000) :
    (999 : ℝ) / 1000 * (Real.log (Real.log b) - Real.log (Real.log a)) - 1 / 100000 ≤
      ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
  have ha' : 0 < a := by linarith
  let c : ℕ → ℝ := fun p => if p.Prime then 1 else 0
  have hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x => x⁻¹) t :=
    fun t ht => differentiableAt_inv (ha'.trans_le ht.1).ne'
  have hi : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) volume := by
    rw [deriv_inv']
    refine ContinuousOn.integrableOn_Icc ?_
    intro t ht
    have : t ≠ 0 := (ha'.trans_le ht.1).ne'
    fun_prop (disch := positivity)
  have hi' : IntervalIntegrable (fun t : ℝ => -(t ^ 2)⁻¹ * pCount t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    rw [deriv_inv'] at hi
    exact integrableOn_mul_sum_Icc c ha'.le hi
  have hj : IntervalIntegrable (fun t : ℝ => -((999 : ℝ) / 1000) * (t⁻¹ / Real.log t)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro t ht
    have : t ≠ 0 := (ha'.trans_le ht.1).ne'
    have : Real.log t ≠ 0 := (Real.log_pos (ha.trans_le ht.1)).ne'
    fun_prop
  have hineq := intervalIntegral.integral_mono_on hab hi' hj (by
    intro t ht
    have t0 := ha'.trans_le ht.1
    have htL := Real.log_pos (ha.trans_le ht.1)
    have := hc t ht
    field_simp
    linarith)
  have hcomp : (∫ t in a..b, -((999 : ℝ) / 1000) * (t⁻¹ / Real.log t)) =
      -((999 : ℝ) / 1000) * Real.log (Real.log b) - -((999 : ℝ) / 1000) * Real.log (Real.log a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -((999 : ℝ) / 1000) * Real.log (Real.log t)) ?_ hj
    rw [Set.uIcc_of_le hab]
    exact fun t ht => ((hasDerivAt_log (ha'.trans_le ht.1).ne').log
      (Real.log_pos (ha.trans_le ht.1)).ne').const_mul _
  have h := sum_mul_eq_sub_sub_integral_mul c ha'.le hab hd hi
  rw [deriv_inv', ← intervalIntegral.integral_of_le hab] at h
  have hh : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) =
      b⁻¹ * pCount b - a⁻¹ * pCount a - ∫ t in a..b, -(t ^ 2)⁻¹ * pCount t := by
    refine Eq.trans ?_ h
    simp [sum_filter, c]
  rw [hh]
  have hb : 0 ≤ b := ha'.le.trans hab
  have hc' : 0 ≤ pCount b := by rw [pCount_eq]; positivity
  have hu : a⁻¹ * pCount a ≤ 1 / 100000 := by
    rw [inv_mul_le_iff₀ ha']
    linarith
  linarith [mul_nonneg (inv_nonneg.mpr hb) hc']

def expPt (i : ℕ) : ℝ := ((10 + i : ℕ) : ℝ) / 70
def logLB (i : ℕ) : ℝ := (1 : ℝ) / (10 + i : ℕ) - 1 / (2 * ((10 + i : ℕ) : ℝ) ^ 2)

def blockP (N : ℝ) (i : ℕ) : Finset ℕ :=
  (Ioc ⌊N ^ (expPt i)⌋₊ ⌊N ^ (expPt (i + 1))⌋₊).filter Nat.Prime

lemma expPt_pos (i : ℕ) : 0 < expPt i := by unfold expPt; positivity
lemma expPt_lt_succ (i : ℕ) : expPt i < expPt (i + 1) := by
  unfold expPt; push_cast; linarith

lemma log_expPt_ratio (i : ℕ) : logLB i ≤ Real.log (expPt (i + 1) / expPt i) := by
  have hpos : (0 : ℝ) < (10 + i : ℕ) := by positivity
  have hratio : expPt (i + 1) / expPt i = 1 + (1 : ℝ) / (10 + i : ℕ) := by
    unfold expPt
    push_cast
    field_simp
    ring
  rw [hratio]
  have h := log_one_add_ge (x := (1 : ℝ) / (10 + i : ℕ)) (by positivity)
  convert h using 1
  unfold logLB
  ring

lemma blockP_recip_lower (i : ℕ) (hi : i < 24) :
    ∀ᶠ N : ℝ in atTop, (199 : ℝ) / 200 * logLB i ≤ ∑ p ∈ blockP N i, (p : ℝ)⁻¹ := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 pCount_range
  have hlim : Tendsto (fun N : ℝ => N ^ (expPt i)) atTop atTop :=
    tendsto_rpow_atTop (expPt_pos i)
  filter_upwards [hlim.eventually (eventually_ge_atTop (max T 2)),
    eventually_gt_atTop (1 : ℝ)] with N hN hN1
  have hN0 : 0 < N := by linarith
  have hNaT : T ≤ N ^ (expPt i) := le_trans (le_max_left _ _) hN
  have hNa1 : 1 < N ^ (expPt i) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hN)
  have hab : N ^ (expPt i) ≤ N ^ (expPt (i + 1)) :=
    rpow_le_rpow_of_exponent_le hN1.le (expPt_lt_succ i).le
  have habel := lower_abel hNa1 hab
    (fun t ht => (hT t (hNaT.trans ht.1)).2.1) (hT _ hNaT).2.2
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hdiff : Real.log (Real.log (N ^ (expPt (i + 1)))) - Real.log (Real.log (N ^ (expPt i))) =
      Real.log (expPt (i + 1) / expPt i) := by
    rw [Real.log_rpow hN0, Real.log_rpow hN0, ← Real.log_div
      (mul_pos (expPt_pos (i + 1)) hlogN).ne' (mul_pos (expPt_pos i) hlogN).ne']
    congr 1
    field_simp
  rw [hdiff] at habel
  have hlog_ge := log_expPt_ratio i
  have hlogLB_ge : (1 : ℝ) / 40 ≤ logLB i := by
    unfold logLB
    have h1 : ((10 + i : ℕ) : ℝ) ≤ 33 := by exact_mod_cast show 10 + i ≤ 33 by omega
    have h2 : (10 : ℝ) ≤ ((10 + i : ℕ) : ℝ) := by exact_mod_cast show 10 ≤ 10 + i by omega
    have hsq : 0 < ((10 + i : ℕ) : ℝ) ^ 2 := by positivity
    have hrew : (1 : ℝ) / (10 + i : ℕ) - 1 / (2 * ((10 + i : ℕ) : ℝ) ^ 2) =
        (2 * ((10 + i : ℕ) : ℝ) - 1) / (2 * ((10 + i : ℕ) : ℝ) ^ 2) := by
      field_simp
    rw [hrew, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hstep : (199 : ℝ) / 200 * logLB i ≤ (999 : ℝ) / 1000 * logLB i - 1 / 100000 := by
    linarith
  exact le_trans hstep (le_trans (by linarith) habel)

lemma all_blockP_recip_lower :
    ∀ᶠ N : ℝ in atTop, ∀ i ∈ Finset.range 24,
      (199 : ℝ) / 200 * logLB i ≤ ∑ p ∈ blockP N i, (p : ℝ)⁻¹ := by
  rw [eventually_all_finset]
  intro i hi
  exact blockP_recip_lower i (Finset.mem_range.mp hi)

lemma prod_two_minFac {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p * q).minFac = p ∧ ¬ (p * q).Prime ∧ ((p * q) / (p * q).minFac).Prime := by
  have hne : p * q ≠ 1 := by nlinarith [hp.two_le, hq.two_le]
  have hm : (p * q).minFac = p := by
    have hmp := Nat.minFac_prime hne
    have hle : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)
    rcases hmp.dvd_mul.mp (Nat.minFac_dvd (p * q)) with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp h
    · have := (Nat.prime_dvd_prime_iff_eq hmp hq).mp h
      omega
  refine ⟨hm, ?_, ?_⟩
  · intro hpr
    have := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (dvd_mul_right _ _)
    nlinarith [hp.two_le, hq.two_le]
  · rw [hm, Nat.mul_div_right _ hp.pos]
    exact hq

lemma prod_three_minFac {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    (p * q * r).minFac = p ∧ ((p * q * r) / p).minFac = q ∧
    ¬ (p * q * r).Prime ∧ ¬ ((p * q * r) / (p * q * r).minFac).Prime := by
  have hqr_mf := prod_two_minFac hq hr hqr
  have hpq4 : 4 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have hne : p * q * r ≠ 1 := by nlinarith [hr.two_le]
  have hdiv : (p * q * r) / p = q * r := by
    rw [mul_assoc, Nat.mul_div_right _ hp.pos]
  have hm : (p * q * r).minFac = p := by
    have hmp := Nat.minFac_prime hne
    have hle : (p * q * r).minFac ≤ p :=
      Nat.minFac_le_of_dvd hp.two_le (by rw [mul_assoc]; exact dvd_mul_right _ _)
    have hdvd : (p * q * r).minFac ∣ p * (q * r) := by
      rw [← mul_assoc]; exact Nat.minFac_dvd _
    rcases hmp.dvd_mul.mp hdvd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp h
    · rcases hmp.dvd_mul.mp h with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hmp hq).mp h1; omega
      · have := (Nat.prime_dvd_prime_iff_eq hmp hr).mp h2; omega
  refine ⟨hm, by rw [hdiv]; exact hqr_mf.1, ?_, ?_⟩
  · intro hpr
    have hpeq := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (by rw [mul_assoc]; exact dvd_mul_right _ _)
    have hqr4 : 4 ≤ q * r := by nlinarith [hq.two_le, hr.two_le]
    have : p * q * r = p * (q * r) := mul_assoc p q r
    nlinarith [hp.two_le]
  · rw [hm, hdiv]; exact hqr_mf.2.1

lemma e2SumQ_cast :
    (e2SumQ : ℝ) = ∑ i ∈ Finset.range 24, logLB i / (1 - expPt i) := by
  unfold e2SumQ e2TermQ logLB expPt
  push_cast
  rfl

lemma e3SumQ_cast :
    (e3SumQ : ℝ) = ∑ ij ∈ gridPairs, (logLB ij.1 * logLB ij.2) / (1 - expPt ij.1 - expPt ij.2) := by
  unfold e3SumQ logLB expPt
  push_cast
  rfl

def E2i (N : ℝ) (i : ℕ) : Finset ℕ :=
  (blockP N i).biUnion fun p => (pSample (N / (2 * p)) 2).image fun r => p * r

def E2set (N : ℝ) : Finset ℕ := (Finset.range 24).biUnion (E2i N)

def E3ij (N : ℝ) (ij : ℕ × ℕ) : Finset ℕ :=
  (blockP N ij.1).biUnion fun p =>
    (blockP N ij.2).biUnion fun q =>
      (pSample (N / (2 * (p * q))) 2).image fun r => p * q * r

def E3set (N : ℝ) : Finset ℕ := gridPairs.biUnion (E3ij N)

lemma blockP_mem_prop {N : ℝ} (hN_gt1 : 1 < N) (hN17 : 2 < N ^ ((1 : ℝ) / 7))
    {i p : ℕ} (hp : p ∈ blockP N i) :
    p.Prime ∧ N ^ (expPt i) < p ∧ (p : ℝ) ≤ N ^ (expPt (i + 1)) ∧ (2 : ℝ) < p := by
  have hN_pos : 0 < N := by linarith
  simp only [blockP, mem_filter, mem_Ioc] at hp
  have hlo : N ^ (expPt i) < (p : ℝ) := (Nat.floor_lt (Real.rpow_nonneg hN_pos.le _)).mp hp.1.1
  have hhi : (p : ℝ) ≤ N ^ (expPt (i + 1)) :=
    (Nat.le_floor_iff (Real.rpow_nonneg hN_pos.le _)).mp hp.1.2
  have h17 : (1 : ℝ) / 7 ≤ expPt i := by
    unfold expPt
    have : (10 : ℝ) ≤ (10 + i : ℕ) := by exact_mod_cast show 10 ≤ 10 + i by omega
    linarith
  have hge17 : N ^ ((1 : ℝ) / 7) ≤ N ^ (expPt i) :=
    Real.rpow_le_rpow_of_exponent_le hN_gt1.le h17
  exact ⟨hp.2, hlo, hhi, by linarith⟩

lemma blockP_disj {N : ℝ} (hN_gt1 : 1 < N) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (blockP N i) (blockP N j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (by omega)).symm
  rw [Finset.disjoint_left]
  intro p hpi hpj
  simp only [blockP, mem_filter, mem_Ioc] at hpi hpj
  have h1 : expPt (i + 1) ≤ expPt j := by
    unfold expPt
    have : (10 + (i + 1) : ℕ) ≤ 10 + j := by omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num)
  have h2 : ⌊N ^ (expPt (i + 1))⌋₊ ≤ ⌊N ^ (expPt j)⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hN_gt1.le h1)
  omega

lemma E2_mem_prop {M i p r : ℕ}
    (hN_gt1 : (1 : ℝ) < (Nval M : ℝ))
    (hN17 : (2 : ℝ) < (Nval M : ℝ) ^ ((1 : ℝ) / 7))
    (hN70 : (2 : ℝ) ≤ (Nval M : ℝ) ^ ((1 : ℝ) / 70))
    (hi : i < 24) (hp : p ∈ blockP (Nval M : ℝ) i)
    (hr : r ∈ pSample ((Nval M : ℝ) / (2 * p)) 2) :
    p < r ∧ r.Prime ∧ Odd (p * r) ∧ (2 * H M : ℝ) < (p * r : ℕ) ∧
    ((p * r : ℕ) : ℝ) ≤ 4 * H M ∧ (Nval M : ℝ) < ((p * r).minFac : ℝ) ^ (7 : ℕ) ∧
    ¬ (p * r).Prime ∧ ((p * r) / (p * r).minFac).Prime ∧ (p * r).minFac = p := by
  let N : ℝ := (Nval M : ℝ)
  have hN_pos : 0 < N := by linarith
  obtain ⟨hp_pr, hp_lo, hp_hi, hp_gt2⟩ := blockP_mem_prop hN_gt1 hN17 hp
  have hp_pos : (0 : ℝ) < p := by linarith
  simp only [pSample, mem_filter, mem_Ioc] at hr
  have hr_lo : N / (2 * (p : ℝ)) < (r : ℝ) := (Nat.floor_lt (by positivity)).mp hr.1.1
  have hr_hi : (r : ℝ) ≤ 2 * (N / (2 * (p : ℝ))) := (Nat.le_floor_iff (by positivity)).mp hr.1.2
  have h2p2 : 2 * (p : ℝ) ^ 2 ≤ N := by
    have hexp : expPt (i + 1) * 2 ≤ 68 / 70 := by
      unfold expPt
      have : ((10 + (i + 1) : ℕ) : ℝ) ≤ 34 := by exact_mod_cast show 10 + (i + 1) ≤ 34 by omega
      linarith
    have h1 : (p : ℝ) ^ 2 ≤ N ^ ((68 : ℝ) / 70) := by
      calc (p : ℝ) ^ 2 = (p : ℝ) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
        _ ≤ (N ^ (expPt (i + 1))) ^ ((2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow hp_pos.le hp_hi (by positivity)
        _ = N ^ (expPt (i + 1) * 2) := by rw [← Real.rpow_mul hN_pos.le, Nat.cast_ofNat]
        _ ≤ N ^ ((68 : ℝ) / 70) := Real.rpow_le_rpow_of_exponent_le hN_gt1.le hexp
    have h2 : (2 : ℝ) ≤ N ^ ((2 : ℝ) / 70) :=
      le_trans hN70 (Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by norm_num))
    calc 2 * (p : ℝ) ^ 2 ≤ N ^ ((2 : ℝ) / 70) * N ^ ((68 : ℝ) / 70) := by gcongr
      _ = N ^ ((2 : ℝ) / 70 + 68 / 70) := (Real.rpow_add hN_pos _ _).symm
      _ = N := by rw [show (2 : ℝ) / 70 + 68 / 70 = 1 by norm_num, Real.rpow_one]
  have hpr_lt : p < r := by
    have h1 : (p : ℝ) ≤ N / (2 * (p : ℝ)) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    exact_mod_cast h1.trans_lt hr_lo
  have hmf := prod_two_minFac hp_pr hr.2 hpr_lt
  have hp_odd : Odd p := hp_pr.odd_of_ne_two (by intro h; rw [h] at hp_gt2; norm_num at hp_gt2)
  have hr_odd : Odd r := hr.2.odd_of_ne_two (by intro h; rw [h] at hpr_lt; have := hp_pr.two_le; omega)
  have hmul_lo : (2 * H M : ℝ) < ((p * r : ℕ) : ℝ) := by
    have h1 : N / 2 < (p : ℝ) * (r : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * p)).mp hr_lo; linarith
    have hN2 : N / 2 = (2 * H M : ℝ) := by dsimp only [N]; unfold Nval; push_cast; ring
    push_cast; linarith
  have hmul_hi : ((p * r : ℕ) : ℝ) ≤ 4 * H M := by
    have h1 : (p : ℝ) * (r : ℝ) ≤ N := by
      have hrew : 2 * (N / (2 * (p : ℝ))) = N / (p : ℝ) := by field_simp
      rw [hrew] at hr_hi
      have := (le_div_iff₀ hp_pos).mp hr_hi; linarith
    have hN4 : N = (4 * H M : ℝ) := by dsimp only [N]; unfold Nval; push_cast; ring
    push_cast; linarith
  have hp7 : N < (p : ℝ) ^ (7 : ℕ) := by
    have h17 : (1 : ℝ) / 7 ≤ expPt i := by
      unfold expPt; have : (10 : ℝ) ≤ (10 + i : ℕ) := by exact_mod_cast show 10 ≤ 10 + i by omega
      linarith
    have hlo17 : N ^ ((1 : ℝ) / 7) < (p : ℝ) :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hN_gt1.le h17) hp_lo
    calc N = (N ^ ((1 : ℝ) / 7)) ^ (7 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
            show (1 : ℝ) / 7 * ((7 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      _ < (p : ℝ) ^ (7 : ℕ) := by gcongr
  refine ⟨hpr_lt, hr.2, hp_odd.mul hr_odd, hmul_lo, hmul_hi, ?_, hmf.2.1, hmf.2.2, hmf.1⟩
  rw [hmf.1]; exact hp7

lemma E3_mem_prop {M p q r : ℕ} {ij : ℕ × ℕ}
    (hN_gt1 : (1 : ℝ) < (Nval M : ℝ))
    (hN17 : (2 : ℝ) < (Nval M : ℝ) ^ ((1 : ℝ) / 7))
    (hN70 : (2 : ℝ) ≤ (Nval M : ℝ) ^ ((1 : ℝ) / 70))
    (hij : ij ∈ gridPairs) (hp : p ∈ blockP (Nval M : ℝ) ij.1) (hq : q ∈ blockP (Nval M : ℝ) ij.2)
    (hr : r ∈ pSample ((Nval M : ℝ) / (2 * (p * q))) 2) :
    p < q ∧ q < r ∧ r.Prime ∧ Odd (p * q * r) ∧ (2 * H M : ℝ) < (p * q * r : ℕ) ∧
    ((p * q * r : ℕ) : ℝ) ≤ 4 * H M ∧ (Nval M : ℝ) < ((p * q * r).minFac : ℝ) ^ (7 : ℕ) ∧
    ¬ (p * q * r).Prime ∧ ¬ ((p * q * r) / (p * q * r).minFac).Prime ∧
    (p * q * r).minFac = p ∧ ((p * q * r) / p).minFac = q := by
  let N : ℝ := (Nval M : ℝ)
  have hN_pos : 0 < N := by linarith
  have hij_f := Finset.mem_filter.mp hij
  have hij_lt := hij_f.2.1
  have hsum36 := hij_f.2.2
  obtain ⟨hp_pr, hp_lo, hp_hi, hp_gt2⟩ := blockP_mem_prop hN_gt1 hN17 hp
  obtain ⟨hq_pr, hq_lo, hq_hi, hq_gt2⟩ := blockP_mem_prop hN_gt1 hN17 hq
  have hp_pos : (0 : ℝ) < p := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hpq_lt : p < q := by
    have h1 : expPt (ij.1 + 1) ≤ expPt ij.2 := by
      unfold expPt; have : (10 + (ij.1 + 1) : ℕ) ≤ 10 + ij.2 := by omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num)
    have h2 : (p : ℝ) < (q : ℝ) :=
      lt_of_le_of_lt (hp_hi.trans (Real.rpow_le_rpow_of_exponent_le hN_gt1.le h1)) hq_lo
    exact_mod_cast h2
  simp only [pSample, mem_filter, mem_Ioc] at hr
  have hr_lo : N / (2 * ((p : ℝ) * (q : ℝ))) < (r : ℝ) := (Nat.floor_lt (by positivity)).mp hr.1.1
  have hr_hi : (r : ℝ) ≤ 2 * (N / (2 * ((p : ℝ) * (q : ℝ)))) := (Nat.le_floor_iff (by positivity)).mp hr.1.2
  have h2pq2 : 2 * (p : ℝ) * (q : ℝ) ^ 2 ≤ N := by
    have hexp : expPt (ij.1 + 1) + expPt (ij.2 + 1) * 2 ≤ 69 / 70 := by
      unfold expPt
      have : ((10 + (ij.1 + 1) : ℕ) : ℝ) + ((10 + (ij.2 + 1) : ℕ) : ℝ) * 2 ≤ 69 := by
        exact_mod_cast show 10 + (ij.1 + 1) + (10 + (ij.2 + 1)) * 2 ≤ 69 by omega
      linarith
    have h1 : (p : ℝ) * (q : ℝ) ^ 2 ≤ N ^ ((69 : ℝ) / 70) := by
      have hq2 : (q : ℝ) ^ 2 ≤ N ^ (expPt (ij.2 + 1) * 2) := by
        calc (q : ℝ) ^ 2 = (q : ℝ) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
          _ ≤ (N ^ (expPt (ij.2 + 1))) ^ ((2 : ℕ) : ℝ) :=
              Real.rpow_le_rpow hq_pos.le hq_hi (by positivity)
          _ = N ^ (expPt (ij.2 + 1) * 2) := by rw [← Real.rpow_mul hN_pos.le, Nat.cast_ofNat]
      calc (p : ℝ) * (q : ℝ) ^ 2 ≤ N ^ (expPt (ij.1 + 1)) * N ^ (expPt (ij.2 + 1) * 2) := by gcongr
        _ = N ^ (expPt (ij.1 + 1) + expPt (ij.2 + 1) * 2) := (Real.rpow_add hN_pos _ _).symm
        _ ≤ N ^ ((69 : ℝ) / 70) := Real.rpow_le_rpow_of_exponent_le hN_gt1.le hexp
    calc 2 * (p : ℝ) * (q : ℝ) ^ 2 = 2 * ((p : ℝ) * (q : ℝ) ^ 2) := by ring
      _ ≤ N ^ ((1 : ℝ) / 70) * N ^ ((69 : ℝ) / 70) := by gcongr
      _ = N ^ ((1 : ℝ) / 70 + 69 / 70) := (Real.rpow_add hN_pos _ _).symm
      _ = N := by rw [show (1 : ℝ) / 70 + 69 / 70 = 1 by norm_num, Real.rpow_one]
  have hqr_lt : q < r := by
    have h1 : (q : ℝ) ≤ N / (2 * ((p : ℝ) * (q : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact_mod_cast h1.trans_lt hr_lo
  have hmf := prod_three_minFac hp_pr hq_pr hr.2 hpq_lt hqr_lt
  have hp_odd : Odd p := hp_pr.odd_of_ne_two (by intro h; rw [h] at hp_gt2; norm_num at hp_gt2)
  have hq_odd : Odd q := hq_pr.odd_of_ne_two (by intro h; rw [h] at hq_gt2; norm_num at hq_gt2)
  have hr_odd : Odd r := hr.2.odd_of_ne_two (by intro h; rw [h] at hqr_lt; have := hq_pr.two_le; omega)
  have hmul_lo : (2 * H M : ℝ) < ((p * q * r : ℕ) : ℝ) := by
    have h1 : N / 2 < (p : ℝ) * (q : ℝ) * (r : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (p * q))).mp hr_lo; linarith
    have hN2 : N / 2 = (2 * H M : ℝ) := by dsimp only [N]; unfold Nval; push_cast; ring
    push_cast; linarith
  have hmul_hi : ((p * q * r : ℕ) : ℝ) ≤ 4 * H M := by
    have h1 : (p : ℝ) * (q : ℝ) * (r : ℝ) ≤ N := by
      have hrew : 2 * (N / (2 * ((p : ℝ) * (q : ℝ)))) = N / ((p : ℝ) * (q : ℝ)) := by field_simp
      rw [hrew] at hr_hi
      have := (le_div_iff₀ (mul_pos hp_pos hq_pos)).mp hr_hi; linarith
    have hN4 : N = (4 * H M : ℝ) := by dsimp only [N]; unfold Nval; push_cast; ring
    push_cast; linarith
  have hp7 : N < (p : ℝ) ^ (7 : ℕ) := by
    have h17 : (1 : ℝ) / 7 ≤ expPt ij.1 := by
      unfold expPt; have : (10 : ℝ) ≤ (10 + ij.1 : ℕ) := by exact_mod_cast show 10 ≤ 10 + ij.1 by omega
      linarith
    have hlo17 : N ^ ((1 : ℝ) / 7) < (p : ℝ) :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hN_gt1.le h17) hp_lo
    calc N = (N ^ ((1 : ℝ) / 7)) ^ (7 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
            show (1 : ℝ) / 7 * ((7 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      _ < (p : ℝ) ^ (7 : ℕ) := by gcongr
  refine ⟨hpq_lt, hqr_lt, hr.2, (hp_odd.mul hq_odd).mul hr_odd, hmul_lo, hmul_hi, ?_,
    hmf.2.2.1, hmf.2.2.2, hmf.1, hmf.2.1⟩
  rw [hmf.1]; exact hp7

lemma E2_card_lb {M : ℕ} {Y₀ : ℝ}
    (hY₀ : ∀ b : ℝ, Y₀ ≤ b → 1 < b ∧ (199 : ℝ) / 200 * b ≤ ((pSample b 2).card : ℝ) * Real.log b)
    (hrecip : ∀ i ∈ Finset.range 24, (199 : ℝ) / 200 * logLB i ≤ ∑ p ∈ blockP (Nval M : ℝ) i, (p : ℝ)⁻¹)
    (hN_gt1 : (1 : ℝ) < (Nval M : ℝ))
    (hN17 : (2 : ℝ) < (Nval M : ℝ) ^ ((1 : ℝ) / 7))
    (hN70 : (2 : ℝ) ≤ (Nval M : ℝ) ^ ((1 : ℝ) / 70))
    (hY_ge : Y₀ ≤ (Nval M : ℝ) ^ ((1 : ℝ) / 70) / 2) :
    ((199 : ℝ) / 200) ^ 2 * ((Nval M : ℝ) / (2 * Real.log (Nval M : ℝ))) * (e2SumQ : ℝ) ≤
      ((E2set (Nval M : ℝ)).card : ℝ) := by
  let N : ℝ := (Nval M : ℝ)
  have hN_pos : 0 < N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN_gt1
  have hcard1 : (E2set N).card = ∑ i ∈ Finset.range 24, (E2i N i).card := by
    apply Finset.card_biUnion
    intro i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [E2i, mem_biUnion, mem_image] at hm₁ hm₂
    rcases hm₁ with ⟨p₁, hp₁, r₁, hr₁, rfl⟩
    rcases hm₂ with ⟨p₂, hp₂, r₂, hr₂, heq⟩
    have hmf1 := (E2_mem_prop hN_gt1 hN17 hN70 (Finset.mem_range.mp hi₁) hp₁ hr₁).2.2.2.2.2.2.2.2
    have hmf2 := (E2_mem_prop hN_gt1 hN17 hN70 (Finset.mem_range.mp hi₂) hp₂ hr₂).2.2.2.2.2.2.2.2
    have hp_eq : p₁ = p₂ := by rw [← hmf1, ← hmf2, heq]
    rw [hp_eq] at hp₁
    exact Finset.disjoint_left.mp (blockP_disj hN_gt1 hne) hp₁ hp₂
  have hcard2 : ∀ i ∈ Finset.range 24, (E2i N i).card =
      ∑ p ∈ blockP N i, (pSample (N / (2 * p)) 2).card := by
    intro i hi
    unfold E2i
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pos : 0 < p := (blockP_mem_prop hN_gt1 hN17 hp).1.pos
      exact Finset.card_image_of_injective _ (mul_right_injective₀ hp_pos.ne')
    · intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      simp only [mem_image] at hm₁ hm₂
      rcases hm₁ with ⟨r₁, hr₁, rfl⟩
      rcases hm₂ with ⟨r₂, hr₂, heq⟩
      have hmf1 := (E2_mem_prop hN_gt1 hN17 hN70 (Finset.mem_range.mp hi) hp₁ hr₁).2.2.2.2.2.2.2.2
      have hmf2 := (E2_mem_prop hN_gt1 hN17 hN70 (Finset.mem_range.mp hi) hp₂ hr₂).2.2.2.2.2.2.2.2
      exact hne (by rw [← hmf1, ← hmf2, heq])
  have hE2_card : ((E2set N).card : ℝ) = ∑ i ∈ Finset.range 24, ∑ p ∈ blockP N i,
      ((pSample (N / (2 * p)) 2).card : ℝ) := by
    rw [hcard1, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => by rw [hcard2 i hi, Nat.cast_sum]
  rw [hE2_card, e2SumQ_cast, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have h1a_pos : 0 < 1 - expPt i := by
    unfold expPt
    have : ((10 + i : ℕ) : ℝ) ≤ 33 := by exact_mod_cast show 10 + i ≤ 33 by omega
    linarith
  have hsum_p := hrecip i hi
  have hterm : ∀ p ∈ blockP N i,
      (199 : ℝ) / 200 * (N / (2 * Real.log N)) * (1 / (1 - expPt i)) * (p : ℝ)⁻¹ ≤
      ((pSample (N / (2 * p)) 2).card : ℝ) := by
    intro p hp
    obtain ⟨_, hp_lo, hp_hi, hp_gt2⟩ := blockP_mem_prop hN_gt1 hN17 hp
    have hp_pos : (0 : ℝ) < p := by linarith
    have hY_lb : Y₀ ≤ N / (2 * (p : ℝ)) := by
      have hp_le : (p : ℝ) ≤ N ^ ((69 : ℝ) / 70) := by
        have : expPt (i + 1) ≤ 69 / 70 := by
          unfold expPt
          have : ((10 + (i + 1) : ℕ) : ℝ) ≤ 34 := by exact_mod_cast show 10 + (i + 1) ≤ 34 by omega
          linarith
        exact hp_hi.trans (Real.rpow_le_rpow_of_exponent_le hN_gt1.le this)
      have hdiv : N ^ ((1 : ℝ) / 70) / 2 ≤ N / (2 * (p : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        calc N ^ ((1 : ℝ) / 70) * (2 * (p : ℝ)) = 2 * (N ^ ((1 : ℝ) / 70) * (p : ℝ)) := by ring
          _ ≤ 2 * (N ^ ((1 : ℝ) / 70) * N ^ ((69 : ℝ) / 70)) := by gcongr
          _ = 2 * N ^ ((1 : ℝ) / 70 + 69 / 70) := by rw [← Real.rpow_add hN_pos]
          _ = N * 2 := by rw [show (1 : ℝ) / 70 + 69 / 70 = 1 by norm_num, Real.rpow_one]; ring
      exact hY_ge.trans hdiv
    obtain ⟨_, hYp⟩ := hY₀ (N / (2 * (p : ℝ))) hY_lb
    have hlog_le : Real.log (N / (2 * (p : ℝ))) ≤ (1 - expPt i) * Real.log N := by
      have hlt : N / (2 * (p : ℝ)) ≤ N ^ (1 - expPt i) := by
        rw [div_le_iff₀ (by positivity)]
        calc N = N ^ ((1 - expPt i) + expPt i) := by rw [sub_add_cancel, Real.rpow_one]
          _ = N ^ (1 - expPt i) * N ^ (expPt i) := Real.rpow_add hN_pos _ _
          _ ≤ N ^ (1 - expPt i) * (2 * (p : ℝ)) := by gcongr; linarith
      calc Real.log (N / (2 * (p : ℝ))) ≤ Real.log (N ^ (1 - expPt i)) :=
            Real.log_le_log (by positivity) hlt
        _ = (1 - expPt i) * Real.log N := Real.log_rpow hN_pos _
    have hcard_ge : (199 : ℝ) / 200 * (N / (2 * (p : ℝ))) / ((1 - expPt i) * Real.log N) ≤
        ((pSample (N / (2 * p)) 2).card : ℝ) := by
      rw [div_le_iff₀ (mul_pos h1a_pos hlogN_pos)]
      calc (199 : ℝ) / 200 * (N / (2 * (p : ℝ))) ≤
            ((pSample (N / (2 * p)) 2).card : ℝ) * Real.log (N / (2 * (p : ℝ))) := hYp
        _ ≤ ((pSample (N / (2 * p)) 2).card : ℝ) * ((1 - expPt i) * Real.log N) := by gcongr
    convert hcard_ge using 1
    field_simp
  calc ((199 : ℝ) / 200) ^ 2 * (N / (2 * Real.log N)) * (logLB i / (1 - expPt i))
      = (199 : ℝ) / 200 * (N / (2 * Real.log N)) * (1 / (1 - expPt i)) *
          ((199 : ℝ) / 200 * logLB i) := by ring
    _ ≤ (199 : ℝ) / 200 * (N / (2 * Real.log N)) * (1 / (1 - expPt i)) *
          (∑ p ∈ blockP N i, (p : ℝ)⁻¹) := by gcongr
    _ = ∑ p ∈ blockP N i, (199 : ℝ) / 200 * (N / (2 * Real.log N)) *
          (1 / (1 - expPt i)) * (p : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ blockP N i, ((pSample (N / (2 * p)) 2).card : ℝ) :=
          Finset.sum_le_sum hterm

lemma E3_card_lb {M : ℕ} {Y₀ : ℝ}
    (hY₀ : ∀ b : ℝ, Y₀ ≤ b → 1 < b ∧ (199 : ℝ) / 200 * b ≤ ((pSample b 2).card : ℝ) * Real.log b)
    (hrecip : ∀ i ∈ Finset.range 24, (199 : ℝ) / 200 * logLB i ≤ ∑ p ∈ blockP (Nval M : ℝ) i, (p : ℝ)⁻¹)
    (hN_gt1 : (1 : ℝ) < (Nval M : ℝ))
    (hN17 : (2 : ℝ) < (Nval M : ℝ) ^ ((1 : ℝ) / 7))
    (hN70 : (2 : ℝ) ≤ (Nval M : ℝ) ^ ((1 : ℝ) / 70))
    (hY_ge : Y₀ ≤ (Nval M : ℝ) ^ ((1 : ℝ) / 70) / 2) :
    ((199 : ℝ) / 200) ^ 3 * ((Nval M : ℝ) / (2 * Real.log (Nval M : ℝ))) * (e3SumQ : ℝ) ≤
      ((E3set (Nval M : ℝ)).card : ℝ) := by
  let N : ℝ := (Nval M : ℝ)
  have hN_pos : 0 < N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN_gt1
  have hcard1 : (E3set N).card = ∑ ij ∈ gridPairs, (E3ij N ij).card := by
    apply Finset.card_biUnion
    intro ij₁ hij₁ ij₂ hij₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [E3ij, mem_biUnion, mem_image] at hm₁ hm₂
    rcases hm₁ with ⟨p₁, hp₁, q₁, hq₁, r₁, hr₁, rfl⟩
    rcases hm₂ with ⟨p₂, hp₂, q₂, hq₂, r₂, hr₂, heq⟩
    have hp1 := E3_mem_prop hN_gt1 hN17 hN70 hij₁ hp₁ hq₁ hr₁
    have hp2 := E3_mem_prop hN_gt1 hN17 hN70 hij₂ hp₂ hq₂ hr₂
    have hp_eq : p₁ = p₂ := by rw [← hp1.2.2.2.2.2.2.2.2.2.1, ← hp2.2.2.2.2.2.2.2.2.2.1, heq]
    have hq_eq : q₁ = q₂ := by
      have h1 := hp1.2.2.2.2.2.2.2.2.2.2
      have h2 := hp2.2.2.2.2.2.2.2.2.2.2
      rw [← h1, ← h2, ← heq, hp_eq]
    have h1_eq : ij₁.1 = ij₂.1 := by
      by_contra h
      rw [hp_eq] at hp₁
      exact Finset.disjoint_left.mp (blockP_disj hN_gt1 h) hp₁ hp₂
    have h2_eq : ij₁.2 = ij₂.2 := by
      by_contra h
      rw [hq_eq] at hq₁
      exact Finset.disjoint_left.mp (blockP_disj hN_gt1 h) hq₁ hq₂
    exact hne (Prod.ext h1_eq h2_eq)
  have hcard2 : ∀ ij ∈ gridPairs, (E3ij N ij).card =
      ∑ p ∈ blockP N ij.1, ∑ q ∈ blockP N ij.2, (pSample (N / (2 * (p * q))) 2).card := by
    intro ij hij
    unfold E3ij
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hp_pos : 0 < p := (blockP_mem_prop hN_gt1 hN17 hp).1.pos
        have hq_pos : 0 < q := (blockP_mem_prop hN_gt1 hN17 hq).1.pos
        exact Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.mul_pos hp_pos hq_pos).ne')
      · intro q₁ hq₁ q₂ hq₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro m hm₁ hm₂
        simp only [mem_image] at hm₁ hm₂
        rcases hm₁ with ⟨r₁, hr₁, rfl⟩
        rcases hm₂ with ⟨r₂, hr₂, heq⟩
        have h1 := (E3_mem_prop hN_gt1 hN17 hN70 hij hp hq₁ hr₁).2.2.2.2.2.2.2.2.2.2
        have h2 := (E3_mem_prop hN_gt1 hN17 hN70 hij hp hq₂ hr₂).2.2.2.2.2.2.2.2.2.2
        exact hne (by rw [← h1, ← h2, heq])
    · intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      simp only [mem_biUnion, mem_image] at hm₁ hm₂
      rcases hm₁ with ⟨q₁, hq₁, r₁, hr₁, rfl⟩
      rcases hm₂ with ⟨q₂, hq₂, r₂, hr₂, heq⟩
      have h1 := (E3_mem_prop hN_gt1 hN17 hN70 hij hp₁ hq₁ hr₁).2.2.2.2.2.2.2.2.2.1
      have h2 := (E3_mem_prop hN_gt1 hN17 hN70 hij hp₂ hq₂ hr₂).2.2.2.2.2.2.2.2.2.1
      exact hne (by rw [← h1, ← h2, heq])
  have hE3_card : ((E3set N).card : ℝ) = ∑ ij ∈ gridPairs, ∑ p ∈ blockP N ij.1,
      ∑ q ∈ blockP N ij.2, ((pSample (N / (2 * (p * q))) 2).card : ℝ) := by
    rw [hcard1, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ij hij => by rw [hcard2 ij hij, Nat.cast_sum]; simp
  rw [hE3_card, e3SumQ_cast, Finset.mul_sum]
  refine Finset.sum_le_sum fun ij hij => ?_
  have hij' := Finset.mem_filter.mp hij
  have hi_mem := (Finset.mem_product.mp hij'.1).1
  have hj_mem := (Finset.mem_product.mp hij'.1).2
  have hsum36 := hij'.2.2
  have h1ab_pos : 0 < 1 - expPt ij.1 - expPt ij.2 := by
    unfold expPt
    have : ((10 + ij.1 : ℕ) : ℝ) + ((10 + ij.2 : ℕ) : ℝ) ≤ 56 := by
      exact_mod_cast show (10 + ij.1) + (10 + ij.2) ≤ 56 by omega
    linarith
  have hsum_p := hrecip ij.1 hi_mem
  have hsum_q := hrecip ij.2 hj_mem
  have hlogLB_nn : ∀ k : ℕ, 0 ≤ logLB k := fun k => by
    unfold logLB
    have h10 : (10 : ℝ) ≤ (10 + k : ℕ) := by exact_mod_cast show 10 ≤ 10 + k by omega
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [h10]
  have hterm : ∀ p ∈ blockP N ij.1, ∀ q ∈ blockP N ij.2,
      (199 : ℝ) / 200 * (N / (2 * Real.log N)) * (1 / (1 - expPt ij.1 - expPt ij.2)) *
        ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) ≤
      ((pSample (N / (2 * (p * q))) 2).card : ℝ) := by
    intro p hp q hq
    obtain ⟨_, hp_lo, hp_hi, hp_gt2⟩ := blockP_mem_prop hN_gt1 hN17 hp
    obtain ⟨_, hq_lo, hq_hi, hq_gt2⟩ := blockP_mem_prop hN_gt1 hN17 hq
    have hp_pos : (0 : ℝ) < p := by linarith
    have hq_pos : (0 : ℝ) < q := by linarith
    have hY_lb : Y₀ ≤ N / (2 * ((p : ℝ) * (q : ℝ))) := by
      have hpq_le : (p : ℝ) * (q : ℝ) ≤ N ^ ((69 : ℝ) / 70) := by
        have : expPt (ij.1 + 1) + expPt (ij.2 + 1) ≤ 69 / 70 := by
          unfold expPt
          have : ((10 + (ij.1 + 1) : ℕ) : ℝ) + ((10 + (ij.2 + 1) : ℕ) : ℝ) ≤ 58 := by
            exact_mod_cast show (10 + (ij.1 + 1)) + (10 + (ij.2 + 1)) ≤ 58 by omega
          linarith
        calc (p : ℝ) * (q : ℝ) ≤ N ^ (expPt (ij.1 + 1)) * N ^ (expPt (ij.2 + 1)) := by gcongr
          _ = N ^ (expPt (ij.1 + 1) + expPt (ij.2 + 1)) := (Real.rpow_add hN_pos _ _).symm
          _ ≤ N ^ ((69 : ℝ) / 70) := Real.rpow_le_rpow_of_exponent_le hN_gt1.le this
      have hdiv : N ^ ((1 : ℝ) / 70) / 2 ≤ N / (2 * ((p : ℝ) * (q : ℝ))) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        calc N ^ ((1 : ℝ) / 70) * (2 * ((p : ℝ) * (q : ℝ)))
            = 2 * (N ^ ((1 : ℝ) / 70) * ((p : ℝ) * (q : ℝ))) := by ring
          _ ≤ 2 * (N ^ ((1 : ℝ) / 70) * N ^ ((69 : ℝ) / 70)) := by gcongr
          _ = 2 * N ^ ((1 : ℝ) / 70 + 69 / 70) := by rw [← Real.rpow_add hN_pos]
          _ = N * 2 := by rw [show (1 : ℝ) / 70 + 69 / 70 = 1 by norm_num, Real.rpow_one]; ring
      exact hY_ge.trans hdiv
    obtain ⟨_, hYp⟩ := hY₀ (N / (2 * ((p : ℝ) * (q : ℝ)))) hY_lb
    have hlog_le : Real.log (N / (2 * ((p : ℝ) * (q : ℝ)))) ≤
        (1 - expPt ij.1 - expPt ij.2) * Real.log N := by
      have hlt : N / (2 * ((p : ℝ) * (q : ℝ))) ≤ N ^ (1 - expPt ij.1 - expPt ij.2) := by
        rw [div_le_iff₀ (by positivity)]
        have hpq_ge : N ^ (expPt ij.1 + expPt ij.2) ≤ 2 * ((p : ℝ) * (q : ℝ)) := by
          rw [Real.rpow_add hN_pos]
          have : N ^ (expPt ij.1) * N ^ (expPt ij.2) ≤ (p : ℝ) * (q : ℝ) := by gcongr
          linarith [mul_pos hp_pos hq_pos]
        have h1exp : (1 - expPt ij.1 - expPt ij.2) + (expPt ij.1 + expPt ij.2) = 1 := by ring
        calc N = N ^ ((1 - expPt ij.1 - expPt ij.2) + (expPt ij.1 + expPt ij.2)) := by
              rw [h1exp, Real.rpow_one]
          _ = N ^ (1 - expPt ij.1 - expPt ij.2) * N ^ (expPt ij.1 + expPt ij.2) :=
              Real.rpow_add hN_pos _ _
          _ ≤ N ^ (1 - expPt ij.1 - expPt ij.2) * (2 * ((p : ℝ) * (q : ℝ))) := by gcongr
      calc Real.log (N / (2 * ((p : ℝ) * (q : ℝ)))) ≤
            Real.log (N ^ (1 - expPt ij.1 - expPt ij.2)) :=
            Real.log_le_log (by positivity) hlt
        _ = (1 - expPt ij.1 - expPt ij.2) * Real.log N := Real.log_rpow hN_pos _
    have hcard_ge : (199 : ℝ) / 200 * (N / (2 * ((p : ℝ) * (q : ℝ)))) /
          ((1 - expPt ij.1 - expPt ij.2) * Real.log N) ≤
        ((pSample (N / (2 * (p * q))) 2).card : ℝ) := by
      rw [div_le_iff₀ (mul_pos h1ab_pos hlogN_pos)]
      calc (199 : ℝ) / 200 * (N / (2 * ((p : ℝ) * (q : ℝ)))) ≤
            ((pSample (N / (2 * (p * q))) 2).card : ℝ) *
              Real.log (N / (2 * ((p : ℝ) * (q : ℝ)))) := hYp
        _ ≤ ((pSample (N / (2 * (p * q))) 2).card : ℝ) *
              ((1 - expPt ij.1 - expPt ij.2) * Real.log N) := by gcongr
    convert hcard_ge using 1
    field_simp
  have hnn1 : 0 ≤ (199 : ℝ) / 200 * logLB ij.1 := mul_nonneg (by norm_num) (hlogLB_nn ij.1)
  have hnn2 : 0 ≤ (199 : ℝ) / 200 * logLB ij.2 := mul_nonneg (by norm_num) (hlogLB_nn ij.2)
  have hprod_sum : ((199 : ℝ) / 200 * logLB ij.1) * ((199 : ℝ) / 200 * logLB ij.2) ≤
      (∑ p ∈ blockP N ij.1, (p : ℝ)⁻¹) * (∑ q ∈ blockP N ij.2, (q : ℝ)⁻¹) :=
    mul_le_mul hsum_p hsum_q hnn2 (le_trans hnn1 hsum_p)
  calc ((199 : ℝ) / 200) ^ 3 * (N / (2 * Real.log N)) *
        (logLB ij.1 * logLB ij.2 / (1 - expPt ij.1 - expPt ij.2))
      = (199 : ℝ) / 200 * (N / (2 * Real.log N)) * (1 / (1 - expPt ij.1 - expPt ij.2)) *
          (((199 : ℝ) / 200 * logLB ij.1) * ((199 : ℝ) / 200 * logLB ij.2)) := by ring
    _ ≤ (199 : ℝ) / 200 * (N / (2 * Real.log N)) * (1 / (1 - expPt ij.1 - expPt ij.2)) *
          ((∑ p ∈ blockP N ij.1, (p : ℝ)⁻¹) * (∑ q ∈ blockP N ij.2, (q : ℝ)⁻¹)) := by gcongr
    _ = ∑ p ∈ blockP N ij.1, ∑ q ∈ blockP N ij.2,
          (199 : ℝ) / 200 * (N / (2 * Real.log N)) * (1 / (1 - expPt ij.1 - expPt ij.2)) *
            ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ blockP N ij.1, ∑ q ∈ blockP N ij.2,
          ((pSample (N / (2 * (p * q))) 2).card : ℝ) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p hp q hq

lemma E_card_lower :
    ∀ᶠ M : ℕ in atTop,
      0 < (Eset M).card ∧ (H M : ℝ) / ((M : ℝ) * ((Eset M).card : ℝ)) ≤ 14 / 100 := by
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 pSample_two_lower
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 all_blockP_recip_lower
  have hN_atTop : Tendsto (fun M : ℕ => (Nval M : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun M : ℕ => (2 : ℝ) ^ M) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have h4 : Tendsto (fun M : ℕ => (4 : ℝ) * (2 : ℝ) ^ M) atTop atTop :=
      hpow.const_mul_atTop (by norm_num)
    exact h4.congr fun M => by unfold Nval H; push_cast; ring
  have hY_atTop : Tendsto (fun M : ℕ => (Nval M : ℝ) ^ ((1 : ℝ) / 70) / 2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 70)).comp hN_atTop).atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop 2000,
    hN_atTop.eventually (eventually_ge_atTop (max N₀ ((2 : ℝ) ^ (70 : ℝ)))),
    hY_atTop.eventually (eventually_ge_atTop (max Y₀ 2))] with M hM hNM hYM
  have hN_ge : N₀ ≤ (Nval M : ℝ) := le_trans (le_max_left _ _) hNM
  have hN_big : (2 : ℝ) ^ (70 : ℝ) ≤ (Nval M : ℝ) := le_trans (le_max_right _ _) hNM
  have h2pow70_gt1 : (1 : ℝ) < (2 : ℝ) ^ (70 : ℝ) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ < (2 : ℝ) ^ (70 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hN_gt1 : (1 : ℝ) < (Nval M : ℝ) := lt_of_lt_of_le h2pow70_gt1 hN_big
  have hlogN_pos : 0 < Real.log (Nval M : ℝ) := Real.log_pos hN_gt1
  have hY_ge : Y₀ ≤ (Nval M : ℝ) ^ ((1 : ℝ) / 70) / 2 := le_trans (le_max_left _ _) hYM
  have hN17_gt2 : (2 : ℝ) < (Nval M : ℝ) ^ ((1 : ℝ) / 7) := by
    have h7lt70 : (2 : ℝ) ^ (7 : ℝ) < (2 : ℝ) ^ (70 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have h27 : (2 : ℝ) ^ (7 : ℝ) < (Nval M : ℝ) := lt_of_lt_of_le h7lt70 hN_big
    calc (2 : ℝ) = ((2 : ℝ) ^ (7 : ℝ)) ^ ((1 : ℝ) / 7) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ < (Nval M : ℝ) ^ ((1 : ℝ) / 7) := Real.rpow_lt_rpow (by positivity) h27 (by norm_num)
  have hN70_ge2 : (2 : ℝ) ≤ (Nval M : ℝ) ^ ((1 : ℝ) / 70) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (70 : ℝ)) ^ ((1 : ℝ) / 70) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (Nval M : ℝ) ^ ((1 : ℝ) / 70) := Real.rpow_le_rpow (by positivity) hN_big (by norm_num)
  let N : ℝ := (Nval M : ℝ)
  have mem_E_of_odd : ∀ m : ℕ, Odd m → (2 * H M : ℝ) < m → (m : ℝ) ≤ 4 * H M →
      N < (m.minFac : ℝ) ^ (7 : ℕ) → ¬ m.Prime →
      (m - (2 * H M + 1)) / 2 ∈ Eset M ∧ nval M ((m - (2 * H M + 1)) / 2) = m := by
    intro m hodd hlo hhi hmf hnp
    have hlo' : 2 * H M < m := by
      have : ((2 * H M : ℕ) : ℝ) < (m : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hhi' : m ≤ 4 * H M := by
      have : (m : ℝ) ≤ ((4 * H M : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨k, hk⟩ := hodd
    have hdec : nval M ((m - (2 * H M + 1)) / 2) = m := by rw [nval_eq]; omega
    have hltH : (m - (2 * H M + 1)) / 2 < H M := by omega
    refine ⟨?_, hdec⟩
    simp only [Eset, G, mem_filter, mem_range, hdec]
    refine ⟨hltH, ?_, hnp⟩
    have hmf' : ((Nval M : ℕ) : ℝ) < ((m.minFac ^ 7 : ℕ) : ℝ) := by push_cast; exact hmf
    exact_mod_cast hmf'
  have hE2_sub : ∀ m ∈ E2set N, (m - (2 * H M + 1)) / 2 ∈ Eset M ∧
      nval M ((m - (2 * H M + 1)) / 2) = m ∧ (m / m.minFac).Prime := by
    intro m hm
    simp only [E2set, E2i, mem_biUnion, mem_image] at hm
    rcases hm with ⟨i, hi, p, hp, r, hr, rfl⟩
    obtain ⟨_, _, hodd, hlo, hhi, hmf, hnp, hqpr, _⟩ :=
      E2_mem_prop hN_gt1 hN17_gt2 hN70_ge2 (Finset.mem_range.mp hi) hp hr
    obtain ⟨hmem, hdec⟩ := mem_E_of_odd (p * r) hodd hlo hhi hmf hnp
    exact ⟨hmem, hdec, hqpr⟩
  have hE3_sub : ∀ m ∈ E3set N, (m - (2 * H M + 1)) / 2 ∈ Eset M ∧
      nval M ((m - (2 * H M + 1)) / 2) = m ∧ ¬ (m / m.minFac).Prime := by
    intro m hm
    simp only [E3set, E3ij, mem_biUnion, mem_image] at hm
    rcases hm with ⟨ij, hij, p, hp, q, hq, r, hr, rfl⟩
    obtain ⟨_, _, _, hodd, hlo, hhi, hmf, hnp, hqnp, _, _⟩ :=
      E3_mem_prop hN_gt1 hN17_gt2 hN70_ge2 hij hp hq hr
    obtain ⟨hmem, hdec⟩ := mem_E_of_odd (p * q * r) hodd hlo hhi hmf hnp
    exact ⟨hmem, hdec, hqnp⟩
  have hdisj23 : Disjoint (E2set N) (E3set N) := by
    rw [Finset.disjoint_left]
    intro m hm2 hm3
    exact (hE3_sub m hm3).2.2 (hE2_sub m hm2).2.2
  have hcard_le : (E2set N).card + (E3set N).card ≤ (Eset M).card := by
    rw [← Finset.card_union_of_disjoint hdisj23]
    apply Finset.card_le_card_of_injOn (fun m => (m - (2 * H M + 1)) / 2)
    · intro m hm
      simp only [mem_coe, mem_union] at hm
      exact hm.elim (fun h => (hE2_sub m h).1) (fun h => (hE3_sub m h).1)
    · intro m₁ hm₁ m₂ hm₂ heq
      dsimp only at heq
      simp only [mem_coe, mem_union] at hm₁ hm₂
      have hd1 : nval M ((m₁ - (2 * H M + 1)) / 2) = m₁ :=
        hm₁.elim (fun h => (hE2_sub m₁ h).2.1) (fun h => (hE3_sub m₁ h).2.1)
      have hd2 : nval M ((m₂ - (2 * H M + 1)) / 2) = m₂ :=
        hm₂.elim (fun h => (hE2_sub m₂ h).2.1) (fun h => (hE3_sub m₂ h).2.1)
      rw [← hd1, ← hd2, heq]
  have hE2_lb := E2_card_lb hY₀ (hN₀ N hN_ge) hN_gt1 hN17_gt2 hN70_ge2 hY_ge
  have hE3_lb := E3_card_lb hY₀ (hN₀ N hN_ge) hN_gt1 hN17_gt2 hN70_ge2 hY_ge
  have hlogN_ub : Real.log N ≤ (1001 : ℝ) / 1000 * (69315 / 100000) * (M : ℝ) := by
    have hNeq : N = (2 : ℝ) ^ (M + 2) := by dsimp only [N]; rw [Nval_eq]; push_cast; rfl
    rw [hNeq, Real.log_pow]
    have hlog2 : Real.log 2 < (69315 : ℝ) / 100000 := by linarith [Real.log_two_lt_d9]
    have hM_ge : (2000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM2 : ((M + 2 : ℕ) : ℝ) ≤ (1001 : ℝ) / 1000 * (M : ℝ) := by push_cast; linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc ((M + 2 : ℕ) : ℝ) * Real.log 2 ≤ ((1001 : ℝ) / 1000 * (M : ℝ)) * (69315 / 100000) := by gcongr
      _ = (1001 : ℝ) / 1000 * (69315 / 100000) * (M : ℝ) := by ring
  have hconst_R : (715 : ℝ) / 100 * (1001 / 1000 * (69315 / 100000)) ≤
      2 * (((199 : ℝ) / 200) ^ 2 * (e2SumQ : ℝ) + ((199 : ℝ) / 200) ^ 3 * (e3SumQ : ℝ)) := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr grid_const_check
    push_cast at h1
    exact h1
  have hE_ge : (715 : ℝ) / 100 * (H M : ℝ) / (M : ℝ) ≤ ((Eset M).card : ℝ) := by
    have hsum_ge : (N / (2 * Real.log N)) *
        (((199 : ℝ) / 200) ^ 2 * (e2SumQ : ℝ) + ((199 : ℝ) / 200) ^ 3 * (e3SumQ : ℝ)) ≤
        ((Eset M).card : ℝ) := by
      have hcast : (((E2set N).card : ℝ) + ((E3set N).card : ℝ)) ≤ ((Eset M).card : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hH_pos : (0 : ℝ) < (H M : ℝ) := H_real_pos M
    have hfac : (715 : ℝ) / 100 * (H M : ℝ) / (M : ℝ) ≤
        ((H M : ℝ) / Real.log N) *
          (2 * (((199 : ℝ) / 200) ^ 2 * (e2SumQ : ℝ) + ((199 : ℝ) / 200) ^ 3 * (e3SumQ : ℝ))) := by
      conv_rhs => rw [div_mul_eq_mul_div]
      rw [div_le_div_iff₀ hM_pos hlogN_pos]
      calc (715 : ℝ) / 100 * (H M : ℝ) * Real.log N
          ≤ (715 : ℝ) / 100 * (H M : ℝ) * ((1001 : ℝ) / 1000 * (69315 / 100000) * (M : ℝ)) := by gcongr
        _ = (H M : ℝ) * ((715 : ℝ) / 100 * (1001 / 1000 * (69315 / 100000))) * (M : ℝ) := by ring
        _ ≤ (H M : ℝ) * (2 * (((199 : ℝ) / 200) ^ 2 * (e2SumQ : ℝ) +
              ((199 : ℝ) / 200) ^ 3 * (e3SumQ : ℝ))) * (M : ℝ) := by gcongr
    have hrew : (N / (2 * Real.log N)) *
        (((199 : ℝ) / 200) ^ 2 * (e2SumQ : ℝ) + ((199 : ℝ) / 200) ^ 3 * (e3SumQ : ℝ)) =
        ((H M : ℝ) / Real.log N) *
          (2 * (((199 : ℝ) / 200) ^ 2 * (e2SumQ : ℝ) + ((199 : ℝ) / 200) ^ 3 * (e3SumQ : ℝ))) := by
      have : N = 4 * (H M : ℝ) := by dsimp only [N]; unfold Nval; push_cast; ring
      rw [this]; field_simp; ring
    linarith
  have hE_pos_R : (0 : ℝ) < ((Eset M).card : ℝ) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hH_pos : (0 : ℝ) < (H M : ℝ) := H_real_pos M
    have h1 : (0 : ℝ) < (715 : ℝ) / 100 * (H M : ℝ) / (M : ℝ) := by positivity
    linarith
  refine ⟨by exact_mod_cast hE_pos_R, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [div_le_iff₀ (mul_pos hM_pos hE_pos_R)]
  have hmul : (715 : ℝ) / 100 * (H M : ℝ) ≤ (M : ℝ) * ((Eset M).card : ℝ) := by
    have := (div_le_iff₀ hM_pos).mp hE_ge
    linarith
  linarith [H_real_pos M]

end
end RefuteLa5
