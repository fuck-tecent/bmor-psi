import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityAssemblyCompPrime
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxSmoothSequence
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanComparisonTerm4
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.SelbergStripBound

/-!
# Box-Matched Comparison Sequence `boxModel`

Defines the smooth box-matched comparison sequence
  `boxModel X z₀ n := (rhoCM n / C2Const) * boxProfileWeight X z₀ n`
whose `n`-profile matches `boxRoughCount X z₀ n` with shared Type I main term
  `boxRoughMainTerm X z₀ := boxK X * |boxRoughs X z₀|`.

Proves:
1. Basic support & positivity: `boxModel_nonneg`, `boxModel_eq_zero_of_even`,
   `boxModel_eq_zero_of_lt_boxP1_pow4`.
2. Elementary telescoping Riemann sum for `1 / (4 * sqrt(d * m - b^4))` and discrete
   Abel summation for antitone weights.
3. `boxModel_typeI_error_sum_bound` and `boxModel_typeI_74_bound`: Type I L1 remainder bound
   up to `D = floor(X^(74/100))` with error `≤ (100 / (log X)^3) * boxRoughMainTerm X z₀`.
4. `boxModel_sift_lower`: sharp prime lower bound
   `(885 / 1000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ ≤ S(boxModel X z₀, sqrt X + 1)`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section Definitions

/-- Lower `k`-cutoff `boxK0 X = max 1 (min (boxK X) ⌊X^(48/100)⌋₊)` giving power saving
`X^(-1/100)` in Type I remainder bounds up to `D = X^(74/100)`. -/
noncomputable def boxK0 (X : ℕ) : ℕ :=
  max 1 (min (boxK X) (Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100))))

/-- Box-matched profile weight
`∑_{b ∈ boxRoughs X z₀} 1_{(2 K₀)^2 + b^4 < n ≤ (2 K)^2 + b^4} / (4 √(n - b^4))`. -/
noncomputable def boxProfileWeight (X z₀ n : ℕ) : ℝ :=
  ∑ b ∈ boxRoughs X z₀,
    if (2 * boxK0 X) ^ 2 + b ^ 4 < n ∧ n ≤ (2 * boxK X) ^ 2 + b ^ 4 then
      1 / (4 * Real.sqrt ((n - b ^ 4 : ℕ) : ℝ))
    else 0

/-- Box-matched comparison sequence with exact density `rho(d) / d`. -/
noncomputable def boxModel (X z₀ n : ℕ) : ℝ :=
  ((rhoCM n : ℝ) / C2Const) * boxProfileWeight X z₀ n

/-- Shared unrescaled main term mass of `boxRoughCount X z₀` and `boxModel X z₀`. -/
noncomputable def boxRoughMainTerm (X z₀ : ℕ) : ℝ :=
  (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)

lemma boxK0_pos (X : ℕ) : 1 ≤ boxK0 X := le_max_left _ _

lemma boxK0_le_boxK {X : ℕ} (hX : 100000 ≤ X) : boxK0 X ≤ boxK X := by
  have hK : 1 ≤ boxK X := by
    unfold boxK
    have : 100 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
    omega
  unfold boxK0
  exact max_le hK (min_le_left _ _)

lemma boxProfileWeight_nonneg (X z₀ n : ℕ) : 0 ≤ boxProfileWeight X z₀ n :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma boxModel_nonneg (X z₀ n : ℕ) : 0 ≤ boxModel X z₀ n := by
  unfold boxModel
  have hC2 : 0 < C2Const := by linarith [C2Const_bounds.1]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hC2.le) (boxProfileWeight_nonneg X z₀ n)

lemma rhoCM_eq_zero_of_even {n : ℕ} (hn : 2 ∣ n) : rhoCM n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; exact rhoCM_zero
  · unfold rhoCM
    rw [ite_eq_right hn0]
    have hnot : ¬ ∀ q ∈ n.primeFactors, q % 4 = 1 := by
      intro h
      have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn, hn0⟩
      have := h 2 h2
      omega
    exact ite_eq_right hnot

lemma boxModel_eq_zero_of_even {X z₀ n : ℕ} (hn : 2 ∣ n) : boxModel X z₀ n = 0 := by
  unfold boxModel
  rw [rhoCM_eq_zero_of_even hn]; simp

lemma boxModel_eq_zero_of_lt_boxP1_pow4 {X z₀ n : ℕ} (hn : n < (boxP1 X) ^ 4) :
    boxModel X z₀ n = 0 := by
  unfold boxModel boxProfileWeight
  suffices h0 : (∑ b ∈ boxRoughs X z₀,
      if (2 * boxK0 X) ^ 2 + b ^ 4 < n ∧ n ≤ (2 * boxK X) ^ 2 + b ^ 4 then
        1 / (4 * Real.sqrt ((n - b ^ 4 : ℕ) : ℝ)) else 0) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb1 : boxP1 X ≤ b := (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1).1
  have hb4 : (boxP1 X) ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hb1 4
  exact ite_eq_right (by omega)

lemma boxRoughMainTerm_nonneg (X z₀ : ℕ) : 0 ≤ boxRoughMainTerm X z₀ := by
  unfold boxRoughMainTerm; positivity

private lemma boxU_le_X_aux {X b : ℕ} (hb_le : b ≤ boxP2 X) :
    (2 * boxK X) ^ 2 + b ^ 4 ≤ X := by
  have hK_sq : (2 * boxK X) ^ 2 ≤ X / 4 := by
    unfold boxK
    have h1 : 2 * (Nat.sqrt X / 4) ≤ Nat.sqrt X / 2 := by omega
    calc (2 * (Nat.sqrt X / 4)) ^ 2 ≤ (Nat.sqrt X / 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (Nat.sqrt X / 2) * (Nat.sqrt X / 2) := sq _
      _ ≤ (Nat.sqrt X * Nat.sqrt X) / 4 := by
          rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
          have h2 : 2 * (Nat.sqrt X / 2) ≤ Nat.sqrt X := by omega
          calc Nat.sqrt X / 2 * (Nat.sqrt X / 2) * 4
              = (2 * (Nat.sqrt X / 2)) * (2 * (Nat.sqrt X / 2)) := by ring
            _ ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul h2 h2
      _ ≤ X / 4 := Nat.div_le_div_right (Nat.sqrt_le X)
  have hb4_le : b ^ 4 ≤ X / 16 := by
    have hfl_le : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Nat.floor_le (by positivity)
    have hbR : (b : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
      have : 2 * b ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := by unfold boxP2 at hb_le; omega
      have : (2 : ℝ) * (b : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast this
      linarith
    have h4 : (b : ℝ) ^ 4 ≤ (X : ℝ) / 16 := by
      calc (b : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbR 4
        _ = ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) / 16 := by ring
        _ = (X : ℝ) / 16 := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (Nat.cast_nonneg X)]; norm_num
    have : 16 * b ^ 4 ≤ X := by exact_mod_cast (by linarith : (16 : ℝ) * (b : ℝ) ^ 4 ≤ (X : ℝ))
    omega
  omega

private lemma boxK_lo_aux {X : ℕ} (hX : 100000 ≤ X) :
    (X : ℝ) ^ ((1 : ℝ) / 2) / 8 ≤ (boxK X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  unfold boxK
  have hsq_ge : (X : ℝ) ^ ((1 : ℝ) / 2) - 1 ≤ (Nat.sqrt X : ℝ) := by
    have h1 : X < (Nat.sqrt X + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt X
    have h2 : (X : ℝ) < ((Nat.sqrt X : ℝ) + 1) ^ 2 := by exact_mod_cast h1
    have h3 : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (Nat.sqrt X : ℝ) + 1 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt h2.le).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  have hdiv : (Nat.sqrt X : ℝ) / 4 - 1 ≤ ((Nat.sqrt X / 4 : ℕ) : ℝ) := by
    have h1 : 4 * (Nat.sqrt X / 4) + 4 > Nat.sqrt X := by omega
    have h2 : (4 : ℝ) * ((Nat.sqrt X / 4 : ℕ) : ℝ) + 4 ≥ (Nat.sqrt X : ℝ) := by
      exact_mod_cast (by omega : Nat.sqrt X ≤ 4 * (Nat.sqrt X / 4) + 4)
    linarith
  have hX12 : (100 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hXpos.le]
    have : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 10000 ≤ X)
    linarith
  linarith

lemma boxK0_pow_bounds {X : ℕ} (hX : 100000 ≤ X)
    (h16 : (16 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 100)) :
    (X : ℝ) ^ ((48 : ℝ) / 100) / 2 ≤ (boxK0 X : ℝ) ∧
    (boxK0 X : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hK_lo := boxK_lo_aux hX
  have hpow_le_K : (X : ℝ) ^ ((48 : ℝ) / 100) ≤ (boxK X : ℝ) := by
    have hmul : (X : ℝ) ^ ((48 : ℝ) / 100) * 8 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (X : ℝ) ^ ((48 : ℝ) / 100) * 8
          ≤ (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((2 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hXpos]; norm_num
    linarith
  have hfl_le_K : Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100)) ≤ boxK X := by
    have : (Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100)) : ℝ) ≤ (boxK X : ℝ) :=
      (Nat.floor_le (by positivity)).trans hpow_le_K
    exact_mod_cast this
  have hpow_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := by
    calc (2 : ℝ) ≤ 16 := by norm_num
      _ ≤ (X : ℝ) ^ ((2 : ℝ) / 100) := h16
      _ ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hfl_ge1 : 1 ≤ Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100)) :=
    Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have heq : boxK0 X = Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100)) := by
    unfold boxK0
    rw [min_eq_right hfl_le_K, max_eq_right hfl_ge1]
  rw [heq]
  constructor
  · have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((48 : ℝ) / 100))
    linarith
  · exact Nat.floor_le (by positivity)

end Definitions

section ElementarySummation

/-- Discrete Abel summation bound for antitone nonnegative weights `g` against a cumulative sum
`S m = ∑ k ∈ Icc 1 m, a k` satisfying `|S m - c * m| ≤ E` on `m ∈ [A, B]`. -/
lemma abs_abel_sum_antitone_le {A B : ℕ} {a g : ℕ → ℝ} {c E : ℝ}
    (hE : 0 ≤ E)
    (hg_nn : ∀ m, A + 1 ≤ m → m ≤ B → 0 ≤ g m)
    (hg_anti : ∀ m, A + 1 ≤ m → m + 1 ≤ B → g (m + 1) ≤ g m)
    (hS : ∀ m, A ≤ m → m ≤ B → |(∑ k ∈ Finset.Icc 1 m, a k) - c * (m : ℝ)| ≤ E) :
    |(∑ m ∈ Finset.Icc (A + 1) B, a m * g m) - c * (∑ m ∈ Finset.Icc (A + 1) B, g m)| ≤
      if A + 1 ≤ B then 2 * E * g (A + 1) else 0 := by
  by_cases hAB : A + 1 ≤ B
  · rw [ite_eq_left hAB]
    let r : ℕ → ℝ := fun m => (∑ k ∈ Finset.Icc 1 m, a k) - c * (m : ℝ)
    have hr_step : ∀ m, 1 ≤ m → a m - c = r m - r (m - 1) := by
      intro m hm
      dsimp only [r]
      have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, Nat.cast_sub hm, Nat.cast_one]; ring
    have hrewrite : (∑ m ∈ Finset.Icc (A + 1) B, a m * g m) -
        c * (∑ m ∈ Finset.Icc (A + 1) B, g m) =
        ∑ m ∈ Finset.Icc (A + 1) B, (r m - r (m - 1)) * g m := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      rw [← hr_step m hm1]; ring
    have hsbp : (∑ m ∈ Finset.Icc (A + 1) B, (r m - r (m - 1)) * g m) =
        r B * g B - r A * g (A + 1) +
        ∑ m ∈ Finset.Icc (A + 1) (B - 1), r m * (g m - g (m + 1)) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hAB
      rw [hk]
      clear hk hAB hg_nn hg_anti hS
      induction k with
      | zero =>
        simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel]
        have hemp : Finset.Icc (A + 1) A = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty]; ring
      | succ k ih =>
        have hIcc1 : Finset.Icc (A + 1) (A + 1 + (k + 1)) =
            insert (A + 1 + (k + 1)) (Finset.Icc (A + 1) (A + 1 + k)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : A + 1 + (k + 1) ∉ Finset.Icc (A + 1) (A + 1 + k) := by
          simp only [Finset.mem_Icc]; omega
        have hIcc2 : Finset.Icc (A + 1) (A + 1 + (k + 1) - 1) =
            insert (A + 1 + k) (Finset.Icc (A + 1) (A + 1 + k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : A + 1 + k ∉ Finset.Icc (A + 1) (A + 1 + k - 1) := by
          simp only [Finset.mem_Icc]; omega
        rw [hIcc1, Finset.sum_insert hnot1, ih, hIcc2, Finset.sum_insert hnot2]
        have hsub : A + 1 + (k + 1) - 1 = A + 1 + k := by omega
        rw [hsub]; ring
    rw [hrewrite, hsbp]
    have htele : ∑ m ∈ Finset.Icc (A + 1) (B - 1), (g m - g (m + 1)) = g (A + 1) - g B := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hAB
      rw [hk]
      clear hk hAB hg_nn hg_anti hS
      induction k with
      | zero =>
        simp only [Nat.add_zero, Nat.add_sub_cancel]
        have hemp : Finset.Icc (A + 1) A = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty]; ring
      | succ k ih =>
        have hIcc2 : Finset.Icc (A + 1) (A + 1 + (k + 1) - 1) =
            insert (A + 1 + k) (Finset.Icc (A + 1) (A + 1 + k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : A + 1 + k ∉ Finset.Icc (A + 1) (A + 1 + k - 1) := by
          simp only [Finset.mem_Icc]; omega
        rw [hIcc2, Finset.sum_insert hnot2, ih]; ring
    have hB_le : |r B * g B| ≤ E * g B := by
      rw [abs_mul, abs_of_nonneg (hg_nn B hAB le_rfl)]
      exact mul_le_mul_of_nonneg_right (hS B (by omega) le_rfl) (hg_nn B hAB le_rfl)
    have hA_le : |r A * g (A + 1)| ≤ E * g (A + 1) := by
      rw [abs_mul, abs_of_nonneg (hg_nn (A + 1) le_rfl hAB)]
      exact mul_le_mul_of_nonneg_right (hS A le_rfl (by omega)) (hg_nn (A + 1) le_rfl hAB)
    have hmid_le : |∑ m ∈ Finset.Icc (A + 1) (B - 1), r m * (g m - g (m + 1))| ≤
        E * (g (A + 1) - g B) := by
      calc |∑ m ∈ Finset.Icc (A + 1) (B - 1), r m * (g m - g (m + 1))|
          ≤ ∑ m ∈ Finset.Icc (A + 1) (B - 1), |r m * (g m - g (m + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Icc (A + 1) (B - 1), E * (g m - g (m + 1)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm' := Finset.mem_Icc.mp hm
            have hdiff_nn : 0 ≤ g m - g (m + 1) := sub_nonneg.mpr (hg_anti m hm'.1 (by omega))
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_right (hS m (by omega) (by omega)) hdiff_nn
        _ = E * ∑ m ∈ Finset.Icc (A + 1) (B - 1), (g m - g (m + 1)) := by rw [← Finset.mul_sum]
        _ = E * (g (A + 1) - g B) := by rw [htele]
    have htri1 := abs_add_le (r B * g B - r A * g (A + 1))
      (∑ m ∈ Finset.Icc (A + 1) (B - 1), r m * (g m - g (m + 1)))
    have htri2 := abs_sub (r B * g B) (r A * g (A + 1))
    linarith
  · rw [ite_eq_right hAB]
    have hemp : Finset.Icc (A + 1) B = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [hemp]

private lemma sqrt_sub_bounds {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v - u) / (2 * Real.sqrt v) ≤ Real.sqrt v - Real.sqrt u ∧
    Real.sqrt v - Real.sqrt u ≤ (v - u) / (2 * Real.sqrt u) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsle : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
  have hid : (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) = v - u := by
    nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · rw [le_div_iff₀ (by positivity)]; nlinarith

/-- Elementary telescoping estimate for the Riemann sum
`∑_{L_b/d < m ≤ U_b/d} 1 / (4 √(d m - b^4))`. Accurate to `≤ 1 / (2 K₀)` uniformly for all `d ≥ 1`. -/
lemma abs_sum_inv_four_sqrt_sub_main_le {K₀ K b d : ℕ} (hK₀ : 1 ≤ K₀) (hKK : K₀ ≤ K) (hd : 1 ≤ d) :
    let L := (2 * K₀) ^ 2 + b ^ 4
    let U := (2 * K) ^ 2 + b ^ 4
    |(∑ m ∈ Finset.Icc (L / d + 1) (U / d),
        1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ)))) -
      ((K - K₀ : ℕ) : ℝ) / (d : ℝ)| ≤ 1 / (2 * (K₀ : ℝ)) := by
  dsimp only
  set L := (2 * K₀) ^ 2 + b ^ 4
  set U := (2 * K) ^ 2 + b ^ 4
  set A := L / d
  set B := U / d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (by omega : 0 < K₀)
  have hLA : L < d * (A + 1) := Nat.lt_mul_div_succ L (by omega : 0 < d)
  have hLA_le : d * A ≤ L := Nat.mul_div_le L d
  have hUB_le : d * B ≤ U := Nat.mul_div_le U d
  have hUB_lt : U < d * (B + 1) := Nat.lt_mul_div_succ U (by omega : 0 < d)
  clear_value A B
  by_cases hAB : A + 1 ≤ B
  · let F : ℕ → ℝ := fun m => Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ)) / (2 * (d : ℝ))
    have hgt_b4 : ∀ m, A + 1 ≤ m → (2 * K₀) ^ 2 < d * m - b ^ 4 := by
      intro m hm
      have h1 : d * (A + 1) ≤ d * m := Nat.mul_le_mul_left d hm
      omega
    have hstep : ∀ m, A + 1 ≤ m →
        1 / (4 * Real.sqrt (((d * (m + 1) - b ^ 4 : ℕ) : ℝ))) ≤ F (m + 1) - F m ∧
        F (m + 1) - F m ≤ 1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ))) := by
      intro m hm
      have h1 : (2 * K₀) ^ 2 < d * m - b ^ 4 := hgt_b4 m hm
      have hu : (0 : ℝ) < (((d * m - b ^ 4 : ℕ) : ℝ)) := by exact_mod_cast (by omega : 0 < d * m - b ^ 4)
      have hv_eq : (((d * (m + 1) - b ^ 4 : ℕ) : ℝ)) = (((d * m - b ^ 4 : ℕ) : ℝ)) + (d : ℝ) := by
        have hdm_ge : b ^ 4 ≤ d * m := by
          have : d * (A + 1) ≤ d * m := Nat.mul_le_mul_left d hm
          omega
        have hmul_add : d * (m + 1) = d * m + d := by ring
        have hnat : d * (m + 1) - b ^ 4 = (d * m - b ^ 4) + d := by rw [hmul_add]; omega
        exact_mod_cast hnat
      have huv : (((d * m - b ^ 4 : ℕ) : ℝ)) ≤ (((d * (m + 1) - b ^ 4 : ℕ) : ℝ)) := by
        rw [hv_eq]; linarith
      have hsb := sqrt_sub_bounds hu huv
      rw [hv_eq] at hsb
      have hsub : (((d * m - b ^ 4 : ℕ) : ℝ) + (d : ℝ)) - ((d * m - b ^ 4 : ℕ) : ℝ) = (d : ℝ) := by ring
      rw [hsub] at hsb
      dsimp only [F]
      rw [← sub_div, hv_eq]
      constructor
      · have h1' := div_le_div_of_nonneg_right hsb.1 (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
        have heq : (d : ℝ) / (2 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ) + (d : ℝ))) / (2 * (d : ℝ)) =
            1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ) + (d : ℝ))) := by
          field_simp [hd_pos.ne']; ring
        linarith
      · have h2' := div_le_div_of_nonneg_right hsb.2 (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
        have heq : (d : ℝ) / (2 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ))) / (2 * (d : ℝ)) =
            1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ))) := by
          field_simp [hd_pos.ne']; ring
        linarith
    have htele : ∑ m ∈ Finset.Icc (A + 1) (B - 1), (F (m + 1) - F m) = F B - F (A + 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hAB
      rw [hk]
      clear hk hAB hgt_b4 hstep
      induction k with
      | zero =>
        simp only [Nat.add_zero, Nat.add_sub_cancel]
        have hemp : Finset.Icc (A + 1) A = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty]; ring
      | succ k ih =>
        have hIcc : Finset.Icc (A + 1) (A + 1 + (k + 1) - 1) =
            insert (A + 1 + k) (Finset.Icc (A + 1) (A + 1 + k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : A + 1 + k ∉ Finset.Icc (A + 1) (A + 1 + k - 1) := by
          intro h; simp only [Finset.mem_Icc] at h; omega
        rw [hIcc, Finset.sum_insert hnot, ih]; ring
    have hsum_up : (∑ m ∈ Finset.Icc (A + 1) B, 1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ)))) ≤
        1 / (4 * Real.sqrt (((d * (A + 1) - b ^ 4 : ℕ) : ℝ))) + (F B - F (A + 1)) := by
      have hIcc : Finset.Icc (A + 1) B = insert (A + 1) (Finset.Icc (A + 2) B) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : A + 1 ∉ Finset.Icc (A + 2) B := by intro h; simp only [Finset.mem_Icc] at h; omega
      rw [hIcc, Finset.sum_insert hnot]
      refine add_le_add le_rfl ?_
      rw [← htele]
      have hshift : ∑ m ∈ Finset.Icc (A + 2) B, 1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Icc (A + 1) (B - 1), 1 / (4 * Real.sqrt (((d * (m + 1) - b ^ 4 : ℕ) : ℝ))) := by
        refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; simp only [Finset.mem_Icc] at hm
          have : m - 1 + 1 = m := by omega
          rw [this]
      rw [hshift]
      exact Finset.sum_le_sum fun m hm => (hstep m (Finset.mem_Icc.mp hm).1).1
    have hsum_lo : F B - F (A + 1) ≤
        ∑ m ∈ Finset.Icc (A + 1) B, 1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ))) := by
      rw [← htele]
      have h1 : ∑ m ∈ Finset.Icc (A + 1) (B - 1), (F (m + 1) - F m) ≤
          ∑ m ∈ Finset.Icc (A + 1) (B - 1), 1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun m hm => (hstep m (Finset.mem_Icc.mp hm).1).2
      have hsub : Finset.Icc (A + 1) (B - 1) ⊆ Finset.Icc (A + 1) B := by
        intro m hm; simp only [Finset.mem_Icc] at hm ⊢; exact ⟨hm.1, hm.2.trans (Nat.sub_le B 1)⟩
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    have hFA_lo : (K₀ : ℝ) / (d : ℝ) ≤ F (A + 1) := by
      dsimp only [F]
      have hge : (2 * (K₀ : ℝ)) ^ 2 ≤ ((d * (A + 1) - b ^ 4 : ℕ) : ℝ) := by
        have := hgt_b4 (A + 1) le_rfl
        exact_mod_cast (by omega : (2 * K₀) ^ 2 ≤ d * (A + 1) - b ^ 4)
      have hsq : 2 * (K₀ : ℝ) ≤ Real.sqrt (((d * (A + 1) - b ^ 4 : ℕ) : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]; exact hge
      rw [div_le_div_iff₀ hd_pos (by positivity)]; nlinarith
    have hFA_hi : F (A + 1) ≤ (K₀ : ℝ) / (d : ℝ) + 1 / (4 * (K₀ : ℝ)) := by
      dsimp only [F]
      have hu : (0 : ℝ) < (2 * (K₀ : ℝ)) ^ 2 := by positivity
      have hv_ge : (2 * (K₀ : ℝ)) ^ 2 ≤ ((d * (A + 1) - b ^ 4 : ℕ) : ℝ) := by
        have := hgt_b4 (A + 1) le_rfl; exact_mod_cast (by omega : (2 * K₀) ^ 2 ≤ d * (A + 1) - b ^ 4)
      have hv_le : ((d * (A + 1) - b ^ 4 : ℕ) : ℝ) - (2 * (K₀ : ℝ)) ^ 2 ≤ (d : ℝ) := by
        have hnat : d * (A + 1) - b ^ 4 ≤ (2 * K₀) ^ 2 + d := by
          have : d * (A + 1) = d * A + d := by ring
          omega
        have : ((d * (A + 1) - b ^ 4 : ℕ) : ℝ) ≤ (2 * (K₀ : ℝ)) ^ 2 + (d : ℝ) := by exact_mod_cast hnat
        linarith
      have hsb := (sqrt_sub_bounds hu hv_ge).2
      rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (K₀ : ℝ))] at hsb
      have hdiff : Real.sqrt (((d * (A + 1) - b ^ 4 : ℕ) : ℝ)) - 2 * (K₀ : ℝ) ≤
          (d : ℝ) / (4 * (K₀ : ℝ)) := by
        calc _ ≤ (((d * (A + 1) - b ^ 4 : ℕ) : ℝ) - (2 * (K₀ : ℝ)) ^ 2) / (2 * (2 * (K₀ : ℝ))) := hsb
          _ ≤ (d : ℝ) / (4 * (K₀ : ℝ)) := by
              rw [show 2 * (2 * (K₀ : ℝ)) = 4 * (K₀ : ℝ) by ring]
              exact div_le_div_of_nonneg_right hv_le (by positivity)
      have h1 := div_le_div_of_nonneg_right (show Real.sqrt (((d * (A + 1) - b ^ 4 : ℕ) : ℝ)) ≤
          2 * (K₀ : ℝ) + (d : ℝ) / (4 * (K₀ : ℝ)) by linarith) (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
      have heq : (2 * (K₀ : ℝ) + (d : ℝ) / (4 * (K₀ : ℝ))) / (2 * (d : ℝ)) =
          (K₀ : ℝ) / (d : ℝ) + 1 / (8 * (K₀ : ℝ)) := by field_simp [hd_pos.ne', hK0_pos.ne']; ring
      have h18 : (1 : ℝ) / (8 * (K₀ : ℝ)) ≤ 1 / (4 * (K₀ : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hFB_hi : F B ≤ (K : ℝ) / (d : ℝ) := by
      dsimp only [F]
      have hle : ((d * B - b ^ 4 : ℕ) : ℝ) ≤ (2 * (K : ℝ)) ^ 2 := by
        exact_mod_cast (by omega : d * B - b ^ 4 ≤ (2 * K) ^ 2)
      have hsq : Real.sqrt (((d * B - b ^ 4 : ℕ) : ℝ)) ≤ 2 * (K : ℝ) := by
        calc Real.sqrt (((d * B - b ^ 4 : ℕ) : ℝ))
            ≤ Real.sqrt ((2 * (K : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle
          _ = 2 * (K : ℝ) := Real.sqrt_sq (by positivity)
      rw [div_le_div_iff₀ (by positivity) hd_pos]; nlinarith
    have hFB_lo : (K : ℝ) / (d : ℝ) - 1 / (4 * (K₀ : ℝ)) ≤ F B := by
      dsimp only [F]
      have hu : (0 : ℝ) < ((d * B - b ^ 4 : ℕ) : ℝ) := by
        have := hgt_b4 B hAB; exact_mod_cast (by omega : 0 < d * B - b ^ 4)
      have huv : ((d * B - b ^ 4 : ℕ) : ℝ) ≤ (2 * (K : ℝ)) ^ 2 := by
        exact_mod_cast (by omega : d * B - b ^ 4 ≤ (2 * K) ^ 2)
      have hdiff_le : (2 * (K : ℝ)) ^ 2 - ((d * B - b ^ 4 : ℕ) : ℝ) ≤ (d : ℝ) := by
        have hnat : (2 * K) ^ 2 ≤ (d * B - b ^ 4) + d := by
          have : d * (B + 1) = d * B + d := by ring
          have := hgt_b4 B hAB
          omega
        have : (2 * (K : ℝ)) ^ 2 ≤ ((d * B - b ^ 4 : ℕ) : ℝ) + (d : ℝ) := by exact_mod_cast hnat
        linarith
      have hsb := (sqrt_sub_bounds hu huv).2
      rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))] at hsb
      have hsq_ge : 2 * (K₀ : ℝ) ≤ Real.sqrt (((d * B - b ^ 4 : ℕ) : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
        have := hgt_b4 B hAB
        exact_mod_cast (by omega : (2 * K₀) ^ 2 ≤ d * B - b ^ 4)
      have hdiff : 2 * (K : ℝ) - Real.sqrt (((d * B - b ^ 4 : ℕ) : ℝ)) ≤ (d : ℝ) / (4 * (K₀ : ℝ)) := by
        calc _ ≤ ((2 * (K : ℝ)) ^ 2 - ((d * B - b ^ 4 : ℕ) : ℝ)) /
              (2 * Real.sqrt (((d * B - b ^ 4 : ℕ) : ℝ))) := hsb
          _ ≤ (d : ℝ) / (2 * (2 * (K₀ : ℝ))) := by
              refine (div_le_div_of_nonneg_right hdiff_le (by positivity)).trans ?_
              exact div_le_div_of_nonneg_left hd_pos.le (by positivity) (by linarith)
          _ = (d : ℝ) / (4 * (K₀ : ℝ)) := by ring
      have h1 := div_le_div_of_nonneg_right (show 2 * (K : ℝ) - (d : ℝ) / (4 * (K₀ : ℝ)) ≤
          Real.sqrt (((d * B - b ^ 4 : ℕ) : ℝ)) by linarith) (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
      have heq : (2 * (K : ℝ) - (d : ℝ) / (4 * (K₀ : ℝ))) / (2 * (d : ℝ)) =
          (K : ℝ) / (d : ℝ) - 1 / (8 * (K₀ : ℝ)) := by field_simp [hd_pos.ne', hK0_pos.ne']; ring
      have h18 : (1 : ℝ) / (8 * (K₀ : ℝ)) ≤ 1 / (4 * (K₀ : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hfirst_le : 1 / (4 * Real.sqrt (((d * (A + 1) - b ^ 4 : ℕ) : ℝ))) ≤ 1 / (8 * (K₀ : ℝ)) := by
      have hsq : 2 * (K₀ : ℝ) ≤ Real.sqrt (((d * (A + 1) - b ^ 4 : ℕ) : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
        have := hgt_b4 (A + 1) le_rfl
        exact_mod_cast (by omega : (2 * K₀) ^ 2 ≤ d * (A + 1) - b ^ 4)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hmain_eq : ((K - K₀ : ℕ) : ℝ) / (d : ℝ) = (K : ℝ) / (d : ℝ) - (K₀ : ℝ) / (d : ℝ) := by
      rw [Nat.cast_sub hKK, sub_div]
    rw [hmain_eq, abs_le]
    have h18 : (1 : ℝ) / (8 * (K₀ : ℝ)) ≤ 1 / (2 * (K₀ : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h14 : (1 : ℝ) / (4 * (K₀ : ℝ)) + 1 / (4 * (K₀ : ℝ)) = 1 / (2 * (K₀ : ℝ)) := by
      field_simp [hK0_pos.ne']; ring
    exact ⟨by linarith, by linarith⟩
  · have hemp : Finset.Icc (A + 1) B = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hUL_lt : U - L < d := by
      have : d * (B + 1) ≤ d * (A + 1) := Nat.mul_le_mul_left d (by omega)
      have : d * (A + 1) = d * A + d := by ring
      omega
    have hUL_eq : (U : ℝ) - (L : ℝ) = 4 * ((K - K₀ : ℕ) : ℝ) * ((K : ℝ) + (K₀ : ℝ)) := by
      dsimp only [U, L]; rw [Nat.cast_sub hKK]; push_cast; ring
    have hUL_le : 4 * ((K - K₀ : ℕ) : ℝ) * ((K : ℝ) + (K₀ : ℝ)) ≤ (d : ℝ) := by
      have hLU : L ≤ U := by dsimp only [L, U]; gcongr
      have h1 : ((U - L : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hUL_lt.le
      rw [Nat.cast_sub hLU] at h1; linarith
    rw [div_le_div_iff₀ hd_pos (by positivity)]
    have hK_ge : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKK
    nlinarith [Nat.cast_nonneg (α := ℝ) (K - K₀)]

end ElementarySummation

section TypeIModel

private lemma sum_rho_oddSqf_div_rpow_le {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ oddSqfModuli D, (rho d : ℝ) / (d : ℝ)) ≤ (Real.log (D : ℝ) + 1) ^ 2 ∧
    (∑ d ∈ oddSqfModuli D, (rho d : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4)) ≤
      (D : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (D : ℝ) + 1) ^ 2 ∧
    (∑ d ∈ oddSqfModuli D, (rho d : ℝ)) ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 := by
  have h1 := sum_rho_div_oddSqf_le hD
  have hlog1 : 1 ≤ Real.log (D : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hD : (1 : ℝ) ≤ (D : ℝ))]
  have h3 : ∑ d ∈ oddSqfModuli D, (rho d : ℝ) ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 := by
    refine (sum_rho_oddSqf_le hD).trans ?_
    have hsq : Real.log (D : ℝ) + 1 ≤ (Real.log (D : ℝ) + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
  have h2 : ∑ d ∈ oddSqfModuli D, (rho d : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4) ≤
      (D : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (D : ℝ) + 1) ^ 2 := by
    calc ∑ d ∈ oddSqfModuli D, (rho d : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4)
        = ∑ d ∈ oddSqfModuli D, (d : ℝ) ^ ((1 : ℝ) / 4) * ((rho d : ℝ) / (d : ℝ)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := by
            simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
            exact_mod_cast (by omega : 0 < d)
          have hmul : (d : ℝ) ^ ((1 : ℝ) / 4) * (d : ℝ) ^ ((3 : ℝ) / 4) = (d : ℝ) := by
            rw [← Real.rpow_add hd_pos]; norm_num
          field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos _).ne']
          linear_combination (rho d : ℝ) * hmul.symm
      _ ≤ ∑ d ∈ oddSqfModuli D, (D : ℝ) ^ ((1 : ℝ) / 4) * ((rho d : ℝ) / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hdD : (d : ℝ) ≤ (D : ℝ) := by
            simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
            exact_mod_cast hd.1.2
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hdD (by norm_num)
      _ = (D : ℝ) ^ ((1 : ℝ) / 4) * ∑ d ∈ oddSqfModuli D, (rho d : ℝ) / (d : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (D : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (D : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  exact ⟨h1, h2, h3⟩

/-- Pointwise Type I discrepancy for `boxModel X z₀` at a single odd squarefree modulus `d`. -/
lemma boxModel_typeI_single_d {X z₀ d : ℕ} (hX : 100000 ≤ X)
    (hd1 : 1 ≤ d) (hodd : Odd d) (hsqf : Squarefree d) :
    |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxModel X z₀ n) -
      ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀| ≤
      ((boxRoughs X z₀).card : ℝ) * (
        ((rho d : ℝ) / (d : ℝ)) * (boxK0 X : ℝ) +
        (rho d : ℝ) * (9000 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) / (boxK0 X : ℝ) +
          1 / (2 * (boxK0 X : ℝ)))) := by
  have hK0_pos : 1 ≤ boxK0 X := boxK0_pos X
  have hK0_le : boxK0 X ≤ boxK X := boxK0_le_boxK hX
  have hC2_lo : (1 : ℝ) / 6 ≤ C2Const := C2Const_bounds.1
  have hC2_pos : 0 < C2Const := by linarith
  have hswap : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxModel X z₀ n) =
      ∑ b ∈ boxRoughs X z₀,
        ((rho d : ℝ) / C2Const) *
          ∑ m ∈ Finset.Icc (((2 * boxK0 X) ^ 2 + b ^ 4) / d + 1) (((2 * boxK X) ^ 2 + b ^ 4) / d),
            (rhoCM m : ℝ) * (1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ)))) := by
    unfold boxModel boxProfileWeight
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hU_le_X : (2 * boxK X) ^ 2 + b ^ 4 ≤ X :=
      boxU_le_X_aux (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1).2
    have hfilt_eq :
        (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n),
          ((rhoCM n : ℝ) / C2Const) *
            if (2 * boxK0 X) ^ 2 + b ^ 4 < n ∧ n ≤ (2 * boxK X) ^ 2 + b ^ 4 then
              1 / (4 * Real.sqrt ((n - b ^ 4 : ℕ) : ℝ)) else 0) =
        ∑ n ∈ ((Finset.Icc 2 X).filter (fun n => d ∣ n)).filter
            (fun n => (2 * boxK0 X) ^ 2 + b ^ 4 < n ∧ n ≤ (2 * boxK X) ^ 2 + b ^ 4),
          ((rhoCM n : ℝ) / C2Const) * (1 / (4 * Real.sqrt ((n - b ^ 4 : ℕ) : ℝ))) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> ring
    rw [hfilt_eq]
    refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hn.1.2
      refine ⟨?_, Nat.div_le_div_right hn.2.2⟩
      have hle : d * (((2 * boxK0 X) ^ 2 + b ^ 4) / d) ≤ (2 * boxK0 X) ^ 2 + b ^ 4 := Nat.mul_div_le _ _
      by_contra h0; push Not at h0
      have : n / d ≤ ((2 * boxK0 X) ^ 2 + b ^ 4) / d := by omega
      have := Nat.mul_le_mul_left d this; omega
    · intro n₁ hn₁ n₂ hn₂ h
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₂).1).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, h]
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hdm_gt : (2 * boxK0 X) ^ 2 + b ^ 4 < d * m := by
        have h1 := Nat.lt_mul_div_succ ((2 * boxK0 X) ^ 2 + b ^ 4) (by omega : 0 < d)
        have h2 : d * (((2 * boxK0 X) ^ 2 + b ^ 4) / d + 1) ≤ d * m := Nat.mul_le_mul_left d hm.1
        omega
      have hdm_le : d * m ≤ (2 * boxK X) ^ 2 + b ^ 4 :=
        (Nat.mul_le_mul_left d hm.2).trans (Nat.mul_div_le _ _)
      refine ⟨d * m, ?_, Nat.mul_div_cancel_left m (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨by have h4 : 4 ≤ (2 * boxK0 X) ^ 2 := by nlinarith [hK0_pos]
                  omega,
        hdm_le.trans hU_le_X⟩, ⟨m, rfl⟩⟩, hdm_gt, hdm_le⟩
    · intro n hn
      have hdn : d ∣ n := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hrho : rhoCM n = rho d * rhoCM (n / d) := by
        conv_lhs => rw [← hmul]
        rw [rhoCM_mul, rhoCM_eq_rho_of_odd_sqf hodd hsqf]
      rw [hrho, hmul, Nat.cast_mul]; ring
  rw [hswap]
  have hmain_split : ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ =
      ∑ _b ∈ boxRoughs X z₀, ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) := by
    unfold boxRoughMainTerm; rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hmain_split, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_b : ∀ b ∈ boxRoughs X z₀,
      |((rho d : ℝ) / C2Const) *
          (∑ m ∈ Finset.Icc (((2 * boxK0 X) ^ 2 + b ^ 4) / d + 1) (((2 * boxK X) ^ 2 + b ^ 4) / d),
            (rhoCM m : ℝ) * (1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ))))) -
        ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ)| ≤
      ((rho d : ℝ) / (d : ℝ)) * (boxK0 X : ℝ) +
      (rho d : ℝ) * (9000 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) / (boxK0 X : ℝ) +
        1 / (2 * (boxK0 X : ℝ))) := by
    intro b hb
    set L := (2 * boxK0 X) ^ 2 + b ^ 4
    set U := (2 * boxK X) ^ 2 + b ^ 4
    set A := L / d
    set B := U / d
    set g : ℕ → ℝ := fun m => 1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ)))
    have hU_le_X : U ≤ X := boxU_le_X_aux (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1).2
    have hE_def : ∀ m, A ≤ m → m ≤ B →
        |(∑ k ∈ Finset.Icc 1 m, (rhoCM k : ℝ)) - C2Const * (m : ℝ)| ≤
          6000 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) := by
      intro m _ hmB
      by_cases hm0 : m = 0
      · subst hm0; simp; positivity
      · refine (sum_rhoCM_asymptotic (by omega : 1 ≤ m)).trans ?_
        have hm_le : (m : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
          have : d * m ≤ X := (Nat.mul_le_mul_left d hmB).trans ((Nat.mul_div_le U d).trans hU_le_X)
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
          exact_mod_cast (by rw [mul_comm]; exact this)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le (by norm_num)) (by norm_num)
    have habel := abs_abel_sum_antitone_le (A := A) (B := B) (a := fun m => (rhoCM m : ℝ)) (g := g)
      (c := C2Const) (E := 6000 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4)) (by positivity)
      (fun _ _ _ => by dsimp only [g]; positivity)
      (fun m hm _ => by
        dsimp only [g]
        have hdm_gt : (2 * boxK0 X) ^ 2 + b ^ 4 < d * m := by
          have h1 := Nat.lt_mul_div_succ L (by omega : 0 < d)
          have h2 : d * (A + 1) ≤ d * m := Nat.mul_le_mul_left d hm
          dsimp only [L, A] at h1 h2; omega
        have hpos : (0 : ℝ) < Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ)) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d * m - b ^ 4))
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
        exact_mod_cast (show d * m - b ^ 4 ≤ d * (m + 1) - b ^ 4 by
          have : d * m ≤ d * (m + 1) := Nat.mul_le_mul_left d (Nat.le_succ m); omega))
      hE_def
    have hgA1_le : g (A + 1) ≤ 1 / (8 * (boxK0 X : ℝ)) := by
      dsimp only [g]
      have hgt : (2 * boxK0 X) ^ 2 < d * (A + 1) - b ^ 4 := by
        have h1 := Nat.lt_mul_div_succ L (by omega : 0 < d)
        dsimp only [L, A] at h1 ⊢; omega
      have hsq : 2 * (boxK0 X : ℝ) ≤ Real.sqrt (((d * (A + 1) - b ^ 4 : ℕ) : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : (2 * boxK0 X) ^ 2 ≤ d * (A + 1) - b ^ 4)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have habel' : |(∑ m ∈ Finset.Icc (A + 1) B, (rhoCM m : ℝ) * g m) -
        C2Const * (∑ m ∈ Finset.Icc (A + 1) B, g m)| ≤
        1500 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) / (boxK0 X : ℝ) := by
      refine habel.trans ?_
      split_ifs
      · calc 2 * (6000 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4)) * g (A + 1)
            ≤ 2 * (6000 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4)) * (1 / (8 * (boxK0 X : ℝ))) :=
              mul_le_mul_of_nonneg_left hgA1_le (by positivity)
          _ = 1500 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) / (boxK0 X : ℝ) := by ring
      · positivity
    have hriem := abs_sum_inv_four_sqrt_sub_main_le (b := b) hK0_pos hK0_le hd1
    have hid : ((rho d : ℝ) / C2Const) * (∑ m ∈ Finset.Icc (A + 1) B, (rhoCM m : ℝ) * g m) -
        ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) =
        ((rho d : ℝ) / C2Const) * ((∑ m ∈ Finset.Icc (A + 1) B, (rhoCM m : ℝ) * g m) -
          C2Const * (∑ m ∈ Finset.Icc (A + 1) B, g m)) +
        (rho d : ℝ) * ((∑ m ∈ Finset.Icc (A + 1) B, g m) - ((boxK X - boxK0 X : ℕ) : ℝ) / (d : ℝ)) -
        ((rho d : ℝ) / (d : ℝ)) * (boxK0 X : ℝ) := by
      rw [Nat.cast_sub hK0_le]; field_simp [hC2_pos.ne']; ring
    rw [hid]
    have h1 : |((rho d : ℝ) / C2Const) * ((∑ m ∈ Finset.Icc (A + 1) B, (rhoCM m : ℝ) * g m) -
          C2Const * (∑ m ∈ Finset.Icc (A + 1) B, g m))| ≤
        (rho d : ℝ) * (9000 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) / (boxK0 X : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((rho d : ℝ) / C2Const) * |(∑ m ∈ Finset.Icc (A + 1) B, (rhoCM m : ℝ) * g m) -
            C2Const * (∑ m ∈ Finset.Icc (A + 1) B, g m)|
          ≤ ((rho d : ℝ) / ((1 : ℝ) / 6)) * (1500 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) / (boxK0 X : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hC2_lo) habel'
              (abs_nonneg _) (by positivity)
        _ = (rho d : ℝ) * (9000 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) / (boxK0 X : ℝ)) := by ring
    have h2 : |(rho d : ℝ) * ((∑ m ∈ Finset.Icc (A + 1) B, g m) - ((boxK X - boxK0 X : ℕ) : ℝ) / (d : ℝ))| ≤
        (rho d : ℝ) * (1 / (2 * (boxK0 X : ℝ))) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left hriem (Nat.cast_nonneg _)
    have h3 : |((rho d : ℝ) / (d : ℝ)) * (boxK0 X : ℝ)| = ((rho d : ℝ) / (d : ℝ)) * (boxK0 X : ℝ) :=
      abs_of_nonneg (by positivity)
    have ht1 := abs_sub (((rho d : ℝ) / C2Const) * ((∑ m ∈ Finset.Icc (A + 1) B, (rhoCM m : ℝ) * g m) -
          C2Const * (∑ m ∈ Finset.Icc (A + 1) B, g m)) +
        (rho d : ℝ) * ((∑ m ∈ Finset.Icc (A + 1) B, g m) - ((boxK X - boxK0 X : ℕ) : ℝ) / (d : ℝ)))
      (((rho d : ℝ) / (d : ℝ)) * (boxK0 X : ℝ))
    have ht2 := abs_add_le (((rho d : ℝ) / C2Const) * ((∑ m ∈ Finset.Icc (A + 1) B, (rhoCM m : ℝ) * g m) -
          C2Const * (∑ m ∈ Finset.Icc (A + 1) B, g m)))
      ((rho d : ℝ) * ((∑ m ∈ Finset.Icc (A + 1) B, g m) - ((boxK X - boxK0 X : ℕ) : ℝ) / (d : ℝ)))
    linarith
  calc ∑ b ∈ boxRoughs X z₀,
        |((rho d : ℝ) / C2Const) *
          (∑ m ∈ Finset.Icc (((2 * boxK0 X) ^ 2 + b ^ 4) / d + 1) (((2 * boxK X) ^ 2 + b ^ 4) / d),
            (rhoCM m : ℝ) * (1 / (4 * Real.sqrt (((d * m - b ^ 4 : ℕ) : ℝ))))) -
        ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ)|
      ≤ ∑ _b ∈ boxRoughs X z₀,
          (((rho d : ℝ) / (d : ℝ)) * (boxK0 X : ℝ) +
          (rho d : ℝ) * (9000 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) / (boxK0 X : ℝ) +
            1 / (2 * (boxK0 X : ℝ)))) := Finset.sum_le_sum hper_b
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Total L1 Type I error bound for `boxModel X z₀` over `oddSqfModuli D` for any `1 ≤ D`. -/
theorem boxModel_typeI_error_sum_bound {X z₀ D : ℕ} (hX : 100000 ≤ X) (hD : 1 ≤ D) :
    (∑ d ∈ oddSqfModuli D,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxModel X z₀ n) -
        ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) ≤
      ((boxRoughs X z₀).card : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
        ((boxK0 X : ℝ) +
          9000 * (X : ℝ) ^ ((3 : ℝ) / 4) * (D : ℝ) ^ ((1 : ℝ) / 4) / (boxK0 X : ℝ) +
          (D : ℝ) / (2 * (boxK0 X : ℝ))) := by
  have hsum := sum_rho_oddSqf_div_rpow_le hD
  have hK0_pos : (0 : ℝ) < (boxK0 X : ℝ) := by exact_mod_cast boxK0_pos X
  calc ∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxModel X z₀ n) -
          ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|
      ≤ ∑ d ∈ oddSqfModuli D,
          ((boxRoughs X z₀).card : ℝ) * (
            ((rho d : ℝ) / (d : ℝ)) * (boxK0 X : ℝ) +
            (rho d : ℝ) * (9000 * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) / (boxK0 X : ℝ) +
              1 / (2 * (boxK0 X : ℝ)))) := by
        refine Finset.sum_le_sum fun d hd => ?_
        simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
        exact boxModel_typeI_single_d hX hd.1.1 hd.2.1 hd.2.2
    _ = ((boxRoughs X z₀).card : ℝ) * (
          (boxK0 X : ℝ) * (∑ d ∈ oddSqfModuli D, (rho d : ℝ) / (d : ℝ)) +
          (9000 * (X : ℝ) ^ ((3 : ℝ) / 4) / (boxK0 X : ℝ)) *
            (∑ d ∈ oddSqfModuli D, (rho d : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4)) +
          (1 / (2 * (boxK0 X : ℝ))) * (∑ d ∈ oddSqfModuli D, (rho d : ℝ))) := by
        rw [← Finset.mul_sum]; congr 1
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := by
          simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
          exact_mod_cast (by omega : 0 < d)
        rw [Real.div_rpow (Nat.cast_nonneg X) hd_pos.le]; ring
    _ ≤ ((boxRoughs X z₀).card : ℝ) * (
          (boxK0 X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 +
          (9000 * (X : ℝ) ^ ((3 : ℝ) / 4) / (boxK0 X : ℝ)) *
            ((D : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (D : ℝ) + 1) ^ 2) +
          (1 / (2 * (boxK0 X : ℝ))) * ((D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left hsum.1 hK0_pos.le
        · exact mul_le_mul_of_nonneg_left hsum.2.1 (by positivity)
        · exact mul_le_mul_of_nonneg_left hsum.2.2 (by positivity)
    _ = _ := by ring

/-- Power-saving Type I error bound for `boxModel X z₀` for any `1 ≤ D ≤ ⌊X^(74/100)⌋`:
`≤ X^(-1/100) * boxRoughMainTerm X z₀` for all sufficiently large `X`. -/
theorem boxModel_typeI_power_bound :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ z₀ D : ℕ,
      1 ≤ D → D ≤ Nat.floor ((X : ℝ) ^ ((74 : ℝ) / 100)) →
      (∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxModel X z₀ n) -
          ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) ≤
        (X : ℝ) ^ (-(1 : ℝ) / 100) * boxRoughMainTerm X z₀ := by
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (100000 : ℝ) ≤ x ∧
      (16 : ℝ) ≤ x ^ ((2 : ℝ) / 100) ∧
      (Real.log x + 1) ^ 2 ≤ x ^ ((5 : ℝ) / 1000) ∧
      (600000 : ℝ) ≤ x ^ ((5 : ℝ) / 1000) := by
    have h1 := Filter.eventually_ge_atTop (100000 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (2 : ℝ) / 100)).eventually_ge_atTop (16 : ℝ)
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x + 1) ^ 2 ≤ x ^ ((5 : ℝ) / 1000) := by
      have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (5 : ℝ) / 2000)).bound
        (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
      filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ),
        Filter.eventually_ge_atTop (2 : ℝ)] with x hx hlog2 hx2
      have hlog_nn : 0 ≤ Real.log x := by linarith
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hx
      calc (Real.log x + 1) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ ≤ (x ^ ((5 : ℝ) / 2000)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = x ^ ((5 : ℝ) / 1000) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
    have h4 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (5 : ℝ) / 1000)).eventually_ge_atTop (600000 : ℝ)
    filter_upwards [h1, h2, h3, h4] with x a b c d using ⟨a, b, c, d⟩
  rcases Filter.eventually_atTop.mp hev with ⟨X_r, hXr⟩
  refine ⟨max 100000 (Nat.ceil X_r + 1), le_max_left _ _, fun X hX z₀ D hD_pos hD_le => ?_⟩
  have hX100 : 100000 ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge : X_r ≤ (X : ℝ) := (Nat.le_ceil X_r).trans (by
    have : Nat.ceil X_r + 1 ≤ X := le_trans (le_max_right _ _) hX; exact_mod_cast (by omega : Nat.ceil X_r ≤ X))
  obtain ⟨_, h16, hlog_sq, h600k⟩ := hXr (X : ℝ) hX_ge
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hD_le_pow : (D : ℝ) ≤ (X : ℝ) ^ ((74 : ℝ) / 100) :=
    (by exact_mod_cast hD_le : (D : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((74 : ℝ) / 100)) : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hD_le_X : (D : ℝ) ≤ (X : ℝ) := hD_le_pow.trans (by
    calc (X : ℝ) ^ ((74 : ℝ) / 100) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _)
  have hlogD_le : Real.log (D : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by exact_mod_cast hD_pos) hD_le_X
  have hlogD_sq : (Real.log (D : ℝ) + 1) ^ 2 ≤ (X : ℝ) ^ ((5 : ℝ) / 1000) :=
    (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hD_pos : (1 : ℝ) ≤ (D : ℝ))])
      (by linarith) 2).trans hlog_sq
  have hK_lo := boxK_lo_aux hX100
  obtain ⟨hK0_lo, hK0_hi⟩ := boxK0_pow_bounds hX100 h16
  refine (boxModel_typeI_error_sum_bound (z₀ := z₀) hX100 hD_pos).trans ?_
  unfold boxRoughMainTerm
  suffices hscalar : (Real.log (D : ℝ) + 1) ^ 2 *
      ((boxK0 X : ℝ) +
        9000 * (X : ℝ) ^ ((3 : ℝ) / 4) * (D : ℝ) ^ ((1 : ℝ) / 4) / (boxK0 X : ℝ) +
        (D : ℝ) / (2 * (boxK0 X : ℝ))) ≤
      (X : ℝ) ^ (-(1 : ℝ) / 100) * (boxK X : ℝ) by
    have hmul := mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg (boxRoughs X z₀).card)
    linarith
  have hD_pow14 : (D : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((74 : ℝ) / 400) := by
    calc (D : ℝ) ^ ((1 : ℝ) / 4) ≤ ((X : ℝ) ^ ((74 : ℝ) / 100)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le_pow (by norm_num)
      _ = (X : ℝ) ^ ((74 : ℝ) / 400) := by rw [← Real.rpow_mul hXpos.le]; norm_num
  have hT2 : 9000 * (X : ℝ) ^ ((3 : ℝ) / 4) * (D : ℝ) ^ ((1 : ℝ) / 4) / (boxK0 X : ℝ) ≤
      18000 * (X : ℝ) ^ ((48 : ℝ) / 100) := by
    calc 9000 * (X : ℝ) ^ ((3 : ℝ) / 4) * (D : ℝ) ^ ((1 : ℝ) / 4) / (boxK0 X : ℝ)
        ≤ 9000 * (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((74 : ℝ) / 400) / ((X : ℝ) ^ ((48 : ℝ) / 100) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hD_pow14 (by positivity))
            (by positivity) hK0_lo
      _ = 18000 * ((X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((74 : ℝ) / 400) / (X : ℝ) ^ ((48 : ℝ) / 100)) := by ring
      _ = 18000 * (X : ℝ) ^ ((455 : ℝ) / 1000) := by
          congr 1; rw [← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]; congr 1; norm_num
      _ ≤ 18000 * (X : ℝ) ^ ((48 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by norm_num)
  have hT3 : (D : ℝ) / (2 * (boxK0 X : ℝ)) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := by
    calc (D : ℝ) / (2 * (boxK0 X : ℝ))
        ≤ (X : ℝ) ^ ((74 : ℝ) / 100) / (2 * ((X : ℝ) ^ ((48 : ℝ) / 100) / 2)) :=
          div_le_div₀ (by positivity) hD_le_pow (by positivity) (by linarith)
      _ = (X : ℝ) ^ ((26 : ℝ) / 100) := by
          have : 2 * ((X : ℝ) ^ ((48 : ℝ) / 100) / 2) = (X : ℝ) ^ ((48 : ℝ) / 100) := by ring
          rw [this, ← Real.rpow_sub hXpos]; congr 1; norm_num
      _ ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hsum_le : (boxK0 X : ℝ) +
      9000 * (X : ℝ) ^ ((3 : ℝ) / 4) * (D : ℝ) ^ ((1 : ℝ) / 4) / (boxK0 X : ℝ) +
      (D : ℝ) / (2 * (boxK0 X : ℝ)) ≤ 18002 * (X : ℝ) ^ ((48 : ℝ) / 100) := by linarith
  calc (Real.log (D : ℝ) + 1) ^ 2 *
        ((boxK0 X : ℝ) +
          9000 * (X : ℝ) ^ ((3 : ℝ) / 4) * (D : ℝ) ^ ((1 : ℝ) / 4) / (boxK0 X : ℝ) +
          (D : ℝ) / (2 * (boxK0 X : ℝ)))
      ≤ (X : ℝ) ^ ((5 : ℝ) / 1000) * (18002 * (X : ℝ) ^ ((48 : ℝ) / 100)) :=
        mul_le_mul hlogD_sq hsum_le (by positivity) (by positivity)
    _ = 18002 * ((X : ℝ) ^ ((5 : ℝ) / 1000) * (X : ℝ) ^ ((48 : ℝ) / 100)) := by ring
    _ = 18002 * (X : ℝ) ^ ((485 : ℝ) / 1000) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
    _ ≤ ((X : ℝ) ^ ((5 : ℝ) / 1000) / 8) * (X : ℝ) ^ ((485 : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (X : ℝ) ^ (-(1 : ℝ) / 100) * ((X : ℝ) ^ ((1 : ℝ) / 2) / 8) := by
        rw [div_mul_eq_mul_div, mul_div_assoc', ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        congr 2; norm_num
    _ ≤ (X : ℝ) ^ (-(1 : ℝ) / 100) * (boxK X : ℝ) :=
        mul_le_mul_of_nonneg_left hK_lo (by positivity)

/-- Asymptotic Type I error bound for `boxModel X z₀` up to `D = floor(X^(74/100))`:
`≤ (100 / (Real.log X)^3) * boxRoughMainTerm X z₀` for all sufficiently large `X`. -/
theorem boxModel_typeI_74_bound :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ z₀ : ℕ,
      let D := Nat.floor ((X : ℝ) ^ ((74 : ℝ) / 100))
      (∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxModel X z₀ n) -
          ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) ≤
        (100 / (Real.log (X : ℝ)) ^ 3) * boxRoughMainTerm X z₀ := by
  obtain ⟨X₁, hX₁, hpow⟩ := boxModel_typeI_power_bound
  have hev : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ 3 ≤ 100 * x ^ ((1 : ℝ) / 100) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 300)).bound
      (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity), one_mul] at hx
    calc (Real.log x) ^ 3 ≤ (x ^ ((1 : ℝ) / 300)) ^ 3 := pow_le_pow_left₀ hlog_nn hx 3
      _ = x ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ 100 * x ^ ((1 : ℝ) / 100) := by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) ((1 : ℝ) / 100)]
  rcases Filter.eventually_atTop.mp hev with ⟨X_r, hXr⟩
  refine ⟨max X₁ (Nat.ceil X_r + 1), hX₁.trans (le_max_left _ _), fun X hX z₀ => ?_⟩
  intro D
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX100 : 100000 ≤ X := hX₁.trans hX1
  have hX_ge : X_r ≤ (X : ℝ) := (Nat.le_ceil X_r).trans (by
    have : Nat.ceil X_r + 1 ≤ X := le_trans (le_max_right _ _) hX; exact_mod_cast (by omega : Nat.ceil X_r ≤ X))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hD_pos : 1 ≤ D := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
  refine (hpow X hX1 z₀ D hD_pos le_rfl).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (boxRoughMainTerm_nonneg X z₀)
  have hlog3 := hXr (X : ℝ) hX_ge
  rw [show (-(1 : ℝ) / 100) = -((1 : ℝ) / 100) by ring, Real.rpow_neg hXpos.le,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end TypeIModel

section PrimeLowerBound

private lemma boxModel_per_b_prime_lower {X b : ℕ} {K_th : ℝ}
    (hX100 : 100000 ≤ X) (hKth_pos : 0 < K_th)
    (hX14_100 : 100 ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    (hKth_bd : 10000 * (K_th + 1) ≤ (X : ℝ) ^ ((159 : ℝ) / 800))
    (h8000 : (8000 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 100))
    (hK0_lo : (X : ℝ) ^ ((48 : ℝ) / 100) / 2 ≤ (boxK0 X : ℝ))
    (hK0_hi : (boxK0 X : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100))
    (hth : ∀ m : ℕ, 1 ≤ m → |2 * thetaAP 4 1 (m : ℝ) - (m : ℝ)| ≤ K_th * (m : ℝ) ^ ((25 : ℝ) / 32))
    (hb_le : b ≤ boxP2 X) :
    ((998 : ℝ) / 1000) * (boxK X : ℝ) ≤
      ∑ p ∈ (Finset.Icc ((2 * boxK0 X) ^ 2 + b ^ 4 + 1) ((2 * boxK X) ^ 2 + b ^ 4)).filter
        (fun p => Nat.Prime p ∧ p % 4 = 1),
        (2 * Real.log (p : ℝ)) * (1 / (4 * Real.sqrt ((p - b ^ 4 : ℕ) : ℝ))) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hK0_pos : 1 ≤ boxK0 X := boxK0_pos X
  have hK0_le : boxK0 X ≤ boxK X := boxK0_le_boxK hX100
  have hK_lo := boxK_lo_aux hX100
  set L := (2 * boxK0 X) ^ 2 + b ^ 4
  set U := (2 * boxK X) ^ 2 + b ^ 4
  set a : ℕ → ℝ := fun n => if Nat.Prime n ∧ n % 4 = 1 then 2 * Real.log (n : ℝ) else 0
  set g : ℕ → ℝ := fun n => 1 / (4 * Real.sqrt ((n - b ^ 4 : ℕ) : ℝ))
  have hU_le_X : U ≤ X := boxU_le_X_aux hb_le
  have hsum_eq : (∑ p ∈ (Finset.Icc (L + 1) U).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
        (2 * Real.log (p : ℝ)) * g p) = ∑ m ∈ Finset.Icc (L + 1) U, a m * g m := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ => ?_; dsimp only [a]; split_ifs <;> ring
  rw [hsum_eq]
  have hS_eq : ∀ m, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, a k = 2 * thetaAP 4 1 (m : ℝ) := by
    intro m _
    unfold thetaAP; rw [Nat.floor_natCast, Finset.mul_sum, Finset.sum_filter]
  have hS_bd : ∀ m, L ≤ m → m ≤ U →
      |(∑ k ∈ Finset.Icc 1 m, a k) - 1 * (m : ℝ)| ≤ K_th * (X : ℝ) ^ ((25 : ℝ) / 32) := by
    intro m hmL hmU
    have hm1 : 1 ≤ m := by
      have h1 : 1 ≤ (2 * boxK0 X) ^ 2 := by nlinarith [hK0_pos]
      dsimp only [L] at hmL; omega
    rw [hS_eq m hm1, one_mul]
    exact (hth m hm1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmU.trans hU_le_X) (by norm_num)) hKth_pos.le)
  have habel := abs_abel_sum_antitone_le (A := L) (B := U) (a := a) (g := g) (c := 1)
    (E := K_th * (X : ℝ) ^ ((25 : ℝ) / 32)) (by positivity)
    (fun _ _ _ => by dsimp only [g]; positivity)
    (fun m hm _ => by
      dsimp only [g]
      have hm_gt : (2 * boxK0 X) ^ 2 + b ^ 4 < m := by dsimp only [L] at hm; omega
      have hpos : (0 : ℝ) < Real.sqrt ((m - b ^ 4 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m - b ^ 4))
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
      exact_mod_cast (by omega : m - b ^ 4 ≤ m + 1 - b ^ 4))
    hS_bd
  have hgL1 : g (L + 1) ≤ 1 / (8 * (boxK0 X : ℝ)) := by
    dsimp only [g, L]
    have hsq : 2 * (boxK0 X : ℝ) ≤ Real.sqrt ((((2 * boxK0 X) ^ 2 + b ^ 4 + 1 - b ^ 4 : ℕ) : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : (2 * boxK0 X) ^ 2 ≤ (2 * boxK0 X) ^ 2 + b ^ 4 + 1 - b ^ 4)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hriem := abs_sum_inv_four_sqrt_sub_main_le (b := b) (d := 1) hK0_pos hK0_le le_rfl
  simp only [Nat.div_one, one_mul, Nat.cast_one, div_one] at hriem
  have habel_num : |(∑ m ∈ Finset.Icc (L + 1) U, a m * g m) - (∑ m ∈ Finset.Icc (L + 1) U, g m)| ≤
      K_th * (X : ℝ) ^ ((25 : ℝ) / 32) / (4 * (boxK0 X : ℝ)) := by
    rw [one_mul] at habel
    refine habel.trans ?_
    split_ifs
    · calc 2 * (K_th * (X : ℝ) ^ ((25 : ℝ) / 32)) * g (L + 1)
          ≤ 2 * (K_th * (X : ℝ) ^ ((25 : ℝ) / 32)) * (1 / (8 * (boxK0 X : ℝ))) :=
            mul_le_mul_of_nonneg_left hgL1 (by positivity)
        _ = K_th * (X : ℝ) ^ ((25 : ℝ) / 32) / (4 * (boxK0 X : ℝ)) := by ring
    · positivity
  have herr1 : K_th * (X : ℝ) ^ ((25 : ℝ) / 32) / (4 * (boxK0 X : ℝ)) ≤ ((1 : ℝ) / 2000) * (boxK X : ℝ) := by
    calc K_th * (X : ℝ) ^ ((25 : ℝ) / 32) / (4 * (boxK0 X : ℝ))
        ≤ K_th * (X : ℝ) ^ ((25 : ℝ) / 32) / (4 * ((X : ℝ) ^ ((48 : ℝ) / 100) / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hK0_lo (by norm_num))
      _ = (K_th / 2) * ((X : ℝ) ^ ((25 : ℝ) / 32) / (X : ℝ) ^ ((48 : ℝ) / 100)) := by ring
      _ = (K_th / 2) * (X : ℝ) ^ ((241 : ℝ) / 800) := by
          congr 1; rw [← Real.rpow_sub hXpos]; congr 1; norm_num
      _ ≤ ((1 : ℝ) / 2000) * ((X : ℝ) ^ ((1 : ℝ) / 2) / 8) := by
          have h1 : 8000 * K_th * (X : ℝ) ^ ((241 : ℝ) / 800) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
            calc 8000 * K_th * (X : ℝ) ^ ((241 : ℝ) / 800)
                ≤ (X : ℝ) ^ ((159 : ℝ) / 800) * (X : ℝ) ^ ((241 : ℝ) / 800) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hXpos]; norm_num
          linarith
      _ ≤ ((1 : ℝ) / 2000) * (boxK X : ℝ) := mul_le_mul_of_nonneg_left hK_lo (by norm_num)
  have herr2 : 1 / (2 * (boxK0 X : ℝ)) ≤ ((1 : ℝ) / 2000) * (boxK X : ℝ) := by
    have h1 : 1 / (2 * (boxK0 X : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by linarith [show (1 : ℝ) ≤ (boxK0 X : ℝ) by exact_mod_cast hK0_pos])
    have hX12 : (10000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (10000 : ℝ) = 100 ^ 2 := by norm_num
        _ ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (by norm_num) hX14_100 2
        _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; norm_num
    linarith
  have hK0_small : (boxK0 X : ℝ) ≤ ((1 : ℝ) / 1000) * (boxK X : ℝ) := by
    have hmul : (X : ℝ) ^ ((48 : ℝ) / 100) * 8000 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (X : ℝ) ^ ((48 : ℝ) / 100) * 8000
          ≤ (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((2 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_left h8000 (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hXpos]; norm_num
    linarith
  have hdiff_lo := (abs_le.mp habel_num).1
  have hriem_lo := (abs_le.mp hriem).1
  rw [Nat.cast_sub hK0_le] at hriem_lo
  linarith

/-- Sharp prime lower bound for `boxModel X z₀` over `siftSet X (Nat.sqrt X + 1)`:
`(885 / 1000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ ≤ ∑ n ∈ siftSet X (√X + 1), boxModel X z₀ n`
for all sufficiently large `X` (uniformly in `z₀`). -/
theorem boxModel_sift_lower :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ z₀ : ℕ,
      ((885 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ ≤
        ∑ n ∈ siftSet X (Nat.sqrt X + 1), boxModel X z₀ n := by
  obtain ⟨Z₀, _, hC2_sieve⟩ := C2Const_mul_sieveProd_le
  obtain ⟨C_th, hCth_pos, hth⟩ := thetaAP_grh_bound
  set K_th : ℝ := 2 * C_th * (Real.log 4 + 1)
  have hKth_pos : 0 < K_th := by
    have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num); positivity
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (100000 : ℝ) ≤ x ∧
      (Z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 2) - 1 ∧
      (10 : ℝ) ≤ Real.log x ∧
      (10000 : ℝ) * (K_th + 1) ≤ x ^ ((159 : ℝ) / 800) ∧
      (8000 : ℝ) ≤ x ^ ((2 : ℝ) / 100) ∧
      (100 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 := Filter.eventually_ge_atTop (100000 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).eventually_ge_atTop ((Z₀ : ℝ) + 1)
    have h3 := Real.tendsto_log_atTop.eventually_ge_atTop (10 : ℝ)
    have h4 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (159 : ℝ) / 800)).eventually_ge_atTop (10000 * (K_th + 1))
    have h5 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (2 : ℝ) / 100)).eventually_ge_atTop (8000 : ℝ)
    have h6 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).eventually_ge_atTop (100 : ℝ)
    filter_upwards [h1, h2, h3, h4, h5, h6] with x a b c d e f
    exact ⟨a, by linarith, c, d, e, f⟩
  rcases Filter.eventually_atTop.mp hev with ⟨X_r, hXr⟩
  refine ⟨max 100000 (Nat.ceil X_r + 1), le_max_left _ _, fun X hX z₀ => ?_⟩
  have hX100 : 100000 ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge : X_r ≤ (X : ℝ) := (Nat.le_ceil X_r).trans (by
    have : Nat.ceil X_r + 1 ≤ X := le_trans (le_max_right _ _) hX; exact_mod_cast (by omega : Nat.ceil X_r ≤ X))
  obtain ⟨_, hZ0_le, hlog10, hKth_bd, h8000, hX14_100⟩ := hXr (X : ℝ) hX_ge
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hC2_pos : 0 < C2Const := by linarith [C2Const_bounds.1]
  have hsqrt_ge_Z0 : Z₀ ≤ Nat.sqrt X + 1 := by
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ ((Nat.sqrt X + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hlt : X < (Nat.sqrt X + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt X
      exact (Real.sqrt_le_sqrt (by exact_mod_cast hlt.le)).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
    exact_mod_cast (by linarith : (Z₀ : ℝ) ≤ ((Nat.sqrt X + 1 : ℕ) : ℝ))
  set P1 := (Finset.Icc (Nat.sqrt X + 1) X).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  have hP1_sub : P1 ⊆ siftSet X (Nat.sqrt X + 1) := by
    intro p hp
    simp only [P1, siftSet, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨by omega, hp.1.2⟩, fun q hq hq_lt hqp => ?_⟩
    rcases (Nat.dvd_prime hp.2.1).mp hqp with rfl | rfl
    · exact hq.ne_one rfl
    · omega
  have hdrop : ∑ p ∈ P1, boxModel X z₀ p ≤ ∑ n ∈ siftSet X (Nat.sqrt X + 1), boxModel X z₀ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hP1_sub fun n _ _ => boxModel_nonneg X z₀ n
  have hlog_step :
      (1 / (C2Const * Real.log (X : ℝ))) *
        (∑ b ∈ boxRoughs X z₀,
          ∑ p ∈ (Finset.Icc ((2 * boxK0 X) ^ 2 + b ^ 4 + 1) ((2 * boxK X) ^ 2 + b ^ 4)).filter
            (fun p => Nat.Prime p ∧ p % 4 = 1),
            (2 * Real.log (p : ℝ)) * (1 / (4 * Real.sqrt ((p - b ^ 4 : ℕ) : ℝ)))) ≤
      ∑ p ∈ P1, boxModel X z₀ p := by
    rw [Finset.mul_sum]
    unfold boxModel boxProfileWeight
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b hb => ?_
    have hb_ge : boxP1 X ≤ b := (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1).1
    have hb_le : b ≤ boxP2 X := (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1).2
    have hL_gt_sqrt : Nat.sqrt X + 1 ≤ (2 * boxK0 X) ^ 2 + b ^ 4 + 1 := by
      have hb1_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (b : ℝ) := by
        have hfl : (X : ℝ) ^ ((1 : ℝ) / 4) - 1 ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
          linarith [Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 4))]
        have hdiv : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) / 4 - 1 ≤ (boxP1 X : ℝ) := by
          unfold boxP1
          have hnat : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) ≤ 4 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4) + 4 := by omega
          have : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤
              4 * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast hnat
          linarith
        have hbR : (boxP1 X : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge
        linarith
      have hb4_ge : (X : ℝ) / 4096 ≤ (b : ℝ) ^ 4 := by
        calc (X : ℝ) / 4096 = ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) ^ 4 := by
              rw [div_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hXpos.le]; norm_num
          _ ≤ (b : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hb1_ge 4
      have hsq_le : (Nat.sqrt X : ℝ) ≤ (X : ℝ) / 4096 := by
        have h1 : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
        have h2 : (4096 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
          calc (4096 : ℝ) ≤ 100 ^ 2 := by norm_num
            _ ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (by norm_num) hX14_100 2
            _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; norm_num
        have h3 : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        nlinarith
      have hb4_nat : Nat.sqrt X ≤ b ^ 4 := by exact_mod_cast (hsq_le.trans hb4_ge)
      omega
    have hU_le_X : (2 * boxK X) ^ 2 + b ^ 4 ≤ X := boxU_le_X_aux hb_le
    have hP1_filt :
        (Finset.Icc ((2 * boxK0 X) ^ 2 + b ^ 4 + 1) ((2 * boxK X) ^ 2 + b ^ 4)).filter
          (fun p => Nat.Prime p ∧ p % 4 = 1) =
        P1.filter (fun p => (2 * boxK0 X) ^ 2 + b ^ 4 < p ∧ p ≤ (2 * boxK X) ^ 2 + b ^ 4) := by
      ext p; simp only [P1, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨by omega, h2.trans hU_le_X⟩, hp⟩, by omega, h2⟩
      · rintro ⟨⟨_, hp⟩, h1, h2⟩; exact ⟨⟨by omega, h2⟩, hp⟩
    rw [hP1_filt]
    have hrew : (∑ p ∈ P1, ((rhoCM p : ℝ) / C2Const) *
        if (2 * boxK0 X) ^ 2 + b ^ 4 < p ∧ p ≤ (2 * boxK X) ^ 2 + b ^ 4 then
          1 / (4 * Real.sqrt ((p - b ^ 4 : ℕ) : ℝ)) else 0) =
        ∑ p ∈ P1.filter (fun p => (2 * boxK0 X) ^ 2 + b ^ 4 < p ∧ p ≤ (2 * boxK X) ^ 2 + b ^ 4),
          ((2 : ℝ) / C2Const) * (1 / (4 * Real.sqrt ((p - b ^ 4 : ℕ) : ℝ))) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := (Finset.mem_filter.mp hp).2
      rw [rhoCM_prime hp'.1, ite_eq_left hp'.2]
      split_ifs <;> norm_num
    refine (Finset.sum_le_sum fun p hp => ?_).trans_eq hrew.symm
    have hpP1 := (Finset.mem_filter.mp hp).1
    have hp_le_X : p ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP1).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpP1).2.1.pos
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hp_pos (by exact_mod_cast hp_le_X)
    have hfac : 1 / (C2Const * Real.log (X : ℝ)) * (2 * Real.log (p : ℝ)) ≤ 2 / C2Const := by
      rw [show 1 / (C2Const * Real.log (X : ℝ)) * (2 * Real.log (p : ℝ)) =
          (2 / C2Const) * (Real.log (p : ℝ) / Real.log (X : ℝ)) by ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hlogX_pos).mpr hlogp_le)
    calc 1 / (C2Const * Real.log (X : ℝ)) * (2 * Real.log (p : ℝ) * (1 / (4 * Real.sqrt ((p - b ^ 4 : ℕ) : ℝ))))
        = (1 / (C2Const * Real.log (X : ℝ)) * (2 * Real.log (p : ℝ))) *
            (1 / (4 * Real.sqrt ((p - b ^ 4 : ℕ) : ℝ))) := by ring
      _ ≤ (2 / C2Const) * (1 / (4 * Real.sqrt ((p - b ^ 4 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
  obtain ⟨hK0_lo, hK0_hi⟩ := boxK0_pow_bounds hX100 (by linarith)
  have hth_clean : ∀ m : ℕ, 1 ≤ m → |2 * thetaAP 4 1 (m : ℝ) - (m : ℝ)| ≤ K_th * (m : ℝ) ^ ((25 : ℝ) / 32) := by
    intro m hm
    have hth_m := hth 4 1 (by norm_num) (by decide) (m : ℝ) (by exact_mod_cast hm)
    have htot4 : (Nat.totient 4 : ℝ) = 2 := by
      have : Nat.totient 4 = 2 := by decide
      exact_mod_cast this
    rw [htot4] at hth_m
    have hid : 2 * thetaAP 4 1 (m : ℝ) - (m : ℝ) = 2 * (thetaAP 4 1 (m : ℝ) - (m : ℝ) / 2) := by ring
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |thetaAP 4 1 (m : ℝ) - (m : ℝ) / 2|
        ≤ 2 * (C_th * (Real.log (4 : ℝ) + 1) * (m : ℝ) ^ ((25 : ℝ) / 32)) :=
          mul_le_mul_of_nonneg_left hth_m (by norm_num)
      _ = K_th * (m : ℝ) ^ ((25 : ℝ) / 32) := by dsimp only [K_th]; ring
  have hsum_b : ((998 : ℝ) / 1000) * boxRoughMainTerm X z₀ ≤
      ∑ b ∈ boxRoughs X z₀,
        ∑ p ∈ (Finset.Icc ((2 * boxK0 X) ^ 2 + b ^ 4 + 1) ((2 * boxK X) ^ 2 + b ^ 4)).filter
          (fun p => Nat.Prime p ∧ p % 4 = 1),
          (2 * Real.log (p : ℝ)) * (1 / (4 * Real.sqrt ((p - b ^ 4 : ℕ) : ℝ))) := by
    calc ((998 : ℝ) / 1000) * boxRoughMainTerm X z₀
        = ∑ _b ∈ boxRoughs X z₀, ((998 : ℝ) / 1000) * (boxK X : ℝ) := by
          unfold boxRoughMainTerm; rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun b hb => boxModel_per_b_prime_lower hX100 hKth_pos
          hX14_100 hKth_bd h8000 hK0_lo hK0_hi hth_clean
          (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1).2
  have h1 := (mul_le_mul_of_nonneg_left hsum_b (by positivity : (0 : ℝ) ≤ 1 / (C2Const * Real.log (X : ℝ)))).trans
    (hlog_step.trans hdrop)
  have hC2_bd := hC2_sieve (Nat.sqrt X + 1) hsqrt_ge_Z0
  have hlog_sqrt_ge : ((1 : ℝ) / 2) * Real.log (X : ℝ) ≤ Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) := by
    have h1' : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ ((Nat.sqrt X + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hlt : X < (Nat.sqrt X + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt X
      exact (Real.sqrt_le_sqrt (by exact_mod_cast hlt.le)).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
    have h2' := Real.log_le_log (by positivity) h1'
    rwa [Real.log_rpow hXpos] at h2'
  have hlog_sqrt_pos : 0 < Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) := by linarith
  have hC2_logX : C2Const * sieveProd (Nat.sqrt X + 1) * Real.log (X : ℝ) ≤ (1127 : ℝ) / 1000 := by
    rw [le_div_iff₀ hlog_sqrt_pos] at hC2_bd
    have hW_pos : 0 < sieveProd (Nat.sqrt X + 1) := sieveProd_pos _
    have hmul := mul_le_mul_of_nonneg_left hlog_sqrt_ge
      (show (0 : ℝ) ≤ C2Const * sieveProd (Nat.sqrt X + 1) by positivity)
    linarith
  have hsieve_le_inv : ((885 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) ≤
      (998 / 1000 : ℝ) * (1 / (C2Const * Real.log (X : ℝ))) := by
    rw [show (998 / 1000 : ℝ) * (1 / (C2Const * Real.log (X : ℝ))) =
        (998 / 1000 : ℝ) / (C2Const * Real.log (X : ℝ)) by ring,
      le_div_iff₀ (by positivity)]
    have : ((885 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * (C2Const * Real.log (X : ℝ)) =
        ((885 : ℝ) / 1000) * (C2Const * sieveProd (Nat.sqrt X + 1) * Real.log (X : ℝ)) := by ring
    rw [this]
    have : ((885 : ℝ) / 1000) * ((1127 : ℝ) / 1000) ≤ (998 : ℝ) / 1000 := by norm_num
    nlinarith [sieveProd_pos (Nat.sqrt X + 1)]
  calc ((885 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀
      ≤ ((998 / 1000 : ℝ) * (1 / (C2Const * Real.log (X : ℝ)))) * boxRoughMainTerm X z₀ :=
        mul_le_mul_of_nonneg_right hsieve_le_inv (boxRoughMainTerm_nonneg X z₀)
    _ = 1 / (C2Const * Real.log (X : ℝ)) * (((998 : ℝ) / 1000) * boxRoughMainTerm X z₀) := by ring
    _ ≤ _ := h1

end PrimeLowerBound

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
