import Mathlib

theorem Conjectures.TwinPrimes.SignedCumulativeCosineEnergy : (by
  classical
  exact
    ∀ (n : ℕ) (t w : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) → (∑ i, w i) = 0 →
    let F := fun x : ℝ => ∑ i, if t i ≤ x then w i else 0
    let V := ∑ i, ∑ j, w i*w j*(1-max (t i) (t j))
    let Q := ∑ i, w i*Real.cos (4*Real.pi*t i)
    (∫ x in (0:ℝ)..1, (F x)^2) = V ∧
    Q = 4*Real.pi*(∫ x in (0:ℝ)..1, F x*Real.sin (4*Real.pi*x)) ∧
    Q^2 ≤ 8*Real.pi^2*V) := by
  classical
  intro n t w ht hw F V Q
  let k := 4 * Real.pi
  let S := fun x : ℝ => Real.sin (k * x)
  have hk : k ≠ 0 := by unfold k; positivity
  have hs : Continuous S := by unfold S; fun_prop
  have cut (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable ((Set.Ici a).indicator g) MeasureTheory.volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, (Set.Ici a).indicator g x) = ∫ x in a..1, g x := by
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact hg.integrableOn_Icc.indicator measurableSet_Ici
    · have he : Set.Icc (0 : ℝ) 1 ∩ Set.Ici a = Set.Icc a 1 := by
        ext x
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha.1.trans h.1, h.2⟩, h.1⟩⟩
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.setIntegral_indicator measurableSet_Ici, he,
        MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ha.2]
  have sums (f : Fin n → ℝ → ℝ)
      (h : ∀ i, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
      IntervalIntegrable (fun x => ∑ i, f i x) MeasureTheory.volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, ∑ i, f i x) = ∑ i, ∫ x in (0 : ℝ)..1, f i x := by
    constructor
    · have he : (fun x => ∑ i, f i x) = ∑ i, f i := by
        funext x
        rw [Finset.sum_apply]
      rw [he]
      exact IntervalIntegrable.sum Finset.univ (f := f) fun i _ => h i
    · exact intervalIntegral.integral_finsetSum (f := f) fun i _ => h i
  let A := fun (i j : Fin n) => (Set.Ici (max (t i) (t j))).indicator
    (fun _ : ℝ => w i * w j)
  have hA (i j : Fin n) := cut (max (t i) (t j))
    ⟨(ht i).1.trans (le_max_left _ _), max_le (ht i).2 (ht j).2⟩
    (fun _ => w i * w j) continuous_const
  have row (i : Fin n) := sums (A i) fun j => (hA i j).1
  have allA := sums (fun i x => ∑ j, A i j x) fun i => (row i).1
  have eA : (fun x => F x ^ 2) = fun x => ∑ i, ∑ j, A i j x := by
    funext x
    unfold F
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_mul, zero_mul, mul_ite, mul_zero]
    simp only [A, Set.indicator, Set.mem_Ici, max_le_iff, ite_and]
  have hFF : IntervalIntegrable (fun x => F x ^ 2) MeasureTheory.volume 0 1 := by
    rw [eA]
    exact allA.1
  have hV : (∫ x in (0 : ℝ)..1, F x ^ 2) = V := by
    rw [eA, allA.2]
    unfold V
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(row i).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold A
    rw [(hA i j).2, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  let B := fun i : Fin n => (Set.Ici (t i)).indicator (fun x => w i * S x)
  have hB (i : Fin n) := cut (t i) (ht i) (fun x => w i * S x) (continuous_const.mul hs)
  have allB := sums B fun i => (hB i).1
  have eB : (fun x => F x * S x) = fun x => ∑ i, B i x := by
    funext x
    unfold F
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B, Set.indicator, Set.mem_Ici, ite_mul, zero_mul]
  have hFS : IntervalIntegrable (fun x => F x * S x) MeasureTheory.volume 0 1 := by
    rw [eB]
    exact allB.1
  let D := ∫ x in (0 : ℝ)..1, F x * S x
  have hQ : Q = k * D := by
    unfold D
    rw [eB, allB.2, Finset.mul_sum]
    calc
      Q = ∑ i, (w i * Real.cos (k * t i) - w i * Real.cos k) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
          hw, zero_mul, sub_zero]
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold B
        rw [(hB i).2, intervalIntegral.integral_const_mul]
        unfold S
        rw [intervalIntegral.integral_comp_mul_left Real.sin hk, smul_eq_mul,
          integral_sin, mul_one, mul_left_comm k (w i), ← mul_assoc k,
          mul_inv_cancel₀ hk, one_mul, mul_sub]
  refine ⟨hV, hQ, ?_⟩
  have hsk : Real.sin k = 0 := by
    rw [show k = 2 * (2 * Real.pi) by unfold k; ring, Real.sin_two_mul,
      Real.sin_two_pi, mul_zero, zero_mul]
  have hS : (∫ x in (0 : ℝ)..1, S x ^ 2) = 1 / 2 := by
    unfold S
    apply mul_left_cancel₀ hk
    rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left
      (fun y => Real.sin y ^ 2) k, integral_sin_sq, mul_zero, mul_one, Real.sin_zero, hsk]
    ring
  have hSS : IntervalIntegrable (fun x => S x ^ 2) MeasureTheory.volume 0 1 :=
    (hs.pow 2).intervalIntegrable _ _
  have hn : 0 ≤ ∫ x in (0 : ℝ)..1,
      F x ^ 2 - (4 * D) * (F x * S x) + (4 * D ^ 2) * S x ^ 2 := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x _
    nlinarith only [sq_nonneg (F x - 2 * D * S x)]
  rw [intervalIntegral.integral_add (hFF.sub (hFS.const_mul _)) (hSS.const_mul _),
    intervalIntegral.integral_sub hFF (hFS.const_mul _), hV,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hS] at hn
  change 0 ≤ V - 4 * D * D + 4 * D ^ 2 * (1 / 2) at hn
  have hd : 2 * D ^ 2 ≤ V := by linarith
  rw [hQ]
  unfold k
  nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg Real.pi)]
