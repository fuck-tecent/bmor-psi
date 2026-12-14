import Conjectures.Goldbach.KcOmegaNestedSieveBound.WindowMass

namespace KcNestedSieve

open Finset Filter
open scoped BigOperators Topology Classical

noncomputable section

private lemma zero_degree_mass (b : ℤ) (r : ℕ) (hb : b ≠ 0) (hr : evenShiftFactor b ≤ r)
    (hm : r - evenShiftFactor b = 0) :
    ∀ᶠ x : ℝ in atTop, ∀ (Y : ℝ) (K : ℕ) (W Wp : ℕ → Finset ℕ), Y ≤ 3 * x →
      (∑ d ∈ countingRows r K b Y W Wp, rho d / (d : ℝ)) ≤ harmonicScale b 0 x := by
  obtain ⟨A, hA, X₀, hX₀⟩ := KcOMS.main_mertens_sums r 1 (1 / 4) (1 / 100) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  filter_upwards [eventually_ge_atTop (max 1 (max (X₀ / 3) (b.natAbs : ℝ))),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with x hx hL
  simp only [Function.comp_apply] at hL
  intro Y K W Wp hY
  have hx₁ : (1 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx₀ : X₀ / 3 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxb : (b.natAbs : ℝ) ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hLpos : 0 < Real.log x := by
    by_contra! hn
    have hz := le_antisymm hn (Real.log_nonneg hx₁)
    rw [hz, Real.log_zero] at hL
    norm_num at hL
  have hL3 : 1 ≤ Real.log (Real.log (3 * x)) := hL.trans
    (Real.log_le_log hLpos
      (Real.log_le_log (by linarith : (0 : ℝ) < x) (by linarith : x ≤ 3 * x)))
  have hlog₃ : 0 ≤ Real.log (Real.log (Real.log (3 * x))) := Real.log_nonneg hL3
  have hraw := hX₀ (3 * x) (by linarith) b hb (by linarith) ∅ ∅ (by simp) (by simp)
    (empty_subset _) (by simpa using hlog₃) hr 0 le_rfl (by norm_num) (by simpa using hlog₃)
  have hfull : KcOMS.MrDef r b (range (⌊3 * x⌋₊ + 1)) ≤
      harmonicScale b 0 x := by
    have he := (abs_le.mp hraw.1).2
    change KcOMS.MrDef r b (range (⌊3 * x⌋₊ + 1)) -
      1 / (2 : ℝ) ^ evenShiftFactor b * Real.log (Real.log (3 * x)) ^ (r - evenShiftFactor b) /
        ((r - evenShiftFactor b).factorial : ℝ) ≤
      (if r - evenShiftFactor b = 0 then 0 else
        A * Real.log (Real.log (3 * x)) ^ (r - evenShiftFactor b - 1) *
          Real.log (Real.log (Real.log (3 * x)))) at he
    simp only [hm, if_true, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at he
    simpa only [harmonicScale, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] using
      (sub_nonpos.mp he)
  rw [countingRows_mertens]
  refine le_trans ?_ hfull
  unfold KcOMS.MrDef
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro d hd
    exact mem_range.mpr ((mem_range.mp (mem_filter.mp hd).1).trans_le
      (Nat.succ_le_succ (Nat.floor_mono hY)))
  · intro d _ _
    split_ifs
    · exact div_nonneg (KcOMS.rfunDef_nonneg b d) (Nat.cast_nonneg _)
    · exact le_rfl

theorem harmonic_mass_bound (b : ℤ) (r K : ℕ) {C ε : ℝ}
    (hb : b ≠ 0) (hr : evenShiftFactor b ≤ r)
    (hK : 7 ≤ K) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (Y : ℝ) (W Wp : ℕ → Finset ℕ) (v : ℕ → ℝ), Y ≤ 3 * x →
        WindowHyp b K x C W Wp v →
        (∑ d ∈ countingRows r K b Y W Wp, rho d / (d : ℝ)) ≤
          (1 - trueBeta (r - evenShiftFactor b) K v + ε) *
            harmonicScale b (r - evenShiftFactor b) x := by
  let m := r - evenShiftFactor b
  change ∀ᶠ x : ℝ in atTop,
    ∀ (Y : ℝ) (W Wp : ℕ → Finset ℕ) (v : ℕ → ℝ), Y ≤ 3 * x →
      WindowHyp b K x C W Wp v →
      (∑ d ∈ countingRows r K b Y W Wp, rho d / (d : ℝ)) ≤
        (1 - trueBeta m K v + ε) * harmonicScale b m x
  by_cases hm : m = 0
  · rw [hm]
    filter_upwards [zero_degree_mass b r hb hr hm] with x hx
    intro Y W Wp v hY _
    have hz : trueBeta 0 K v = 0 := by
      unfold trueBeta
      exact sum_eq_zero fun n _ => if_neg (fun h => no_cross_short (h.2.trans (by omega)) h.1)
    rw [hz, sub_zero]
    refine (hx Y K W Wp hY).trans (le_mul_of_one_le_left ?_ (by linarith))
    simp only [harmonicScale, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    positivity
  have hm₁ : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  obtain ⟨δ, hδ, hPoly⟩ := complementPolynomial_close m K (show 0 < ε / 2 by positivity)
  let t := min δ (1 / 2)
  let A : ℝ := 2 * C + 1
  let B : ℝ := 10 * 2 ^ (2 * m) + 1403 * 2 ^ (m - 1)
  have ht : 0 < t := lt_min hδ (by norm_num)
  have hA : 0 < A := by unfold A; linarith
  have hB : 0 < B := by unfold B; positivity
  have hL2 := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlog := Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop
    (show 0 < t / (2 * A) by positivity)
  filter_upwards [eventually_ge_atTop (max (Real.exp 100) (b.natAbs : ℝ)),
    hL2.eventually_ge_atTop (max 1 (max (6448 / t) (2 * B * (m.factorial : ℝ) / ε))),
    hL2.eventually hlog] with x hx hL' hlog'
  intro Y W Wp v hY hW
  let L := Real.log (Real.log x)
  let N := ⌊3 * x⌋₊
  let P := harmonicPrimes b N
  let z (i : Option (Box K)) := colorMass (windowColor W) P i / L
  have hL : 1 ≤ L := (le_max_left _ _).trans hL'
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hLogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hbudget : A * Real.log L + 1612 < t * L := by
    change ‖Real.log L‖ ≤ t / (2 * A) * ‖L‖ at hlog'
    rw [Real.norm_of_nonneg hLogL, Real.norm_of_nonneg hLp.le] at hlog'
    have hlog'' := mul_le_mul_of_nonneg_left hlog' hA.le
    have heq : A * (t / (2 * A) * L) = t * L / 2 := by field_simp [hA.ne'] <;> ring
    rw [heq] at hlog''
    have hL'' : 6448 / t ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL')
    have hconst := (div_le_iff₀ ht).mp hL''
    linarith only [hlog'', hconst]
  have hmass := harmonicPrimes_mass b hb ((le_max_left _ _).trans hx) ((le_max_right _ _).trans hx)
  have hP₂ : ∑ p ∈ insert 2 P, 1 / (p : ℝ) ≤ 2 * L := by
    have hmass₀ := (abs_le.mp hmass).2
    have hBudget₂ := hbudget.trans_le (mul_le_mul_of_nonneg_right (min_le_right δ (1 / 2)) hLp.le)
    have hSP : (∑ p ∈ P, 1 / (p : ℝ)) ≤ L + L / 2 := by
      change _ - L ≤ Real.log L + 1612 at hmass₀
      have hC₀ : 0 ≤ (2 * C) * Real.log L := mul_nonneg (by linarith) hLogL
      unfold A at hBudget₂
      linarith only [hmass₀, hC₀, hBudget₂]
    by_cases h₂ : 2 ∈ P
    · rw [insert_eq_of_mem h₂]
      linarith
    · rw [sum_insert h₂]
      change (1 : ℝ) / 2 + (∑ p ∈ P, 1 / (p : ℝ)) ≤ 2 * L
      linarith only [hL, hSP]
  have hnorm (i : Option (Box K)) : 0 ≤ z i ∧ z i ≤ 2 := by
    unfold z colorMass colorFiber
    refine ⟨div_nonneg (sum_nonneg fun _ _ => by positivity) hLp.le, (div_le_iff₀ hLp).mpr ?_⟩
    exact (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (subset_insert 2 P))
      (fun _ _ _ => by positivity)).trans hP₂
  have htarget (i : Option (Box K)) : 0 ≤ targetMass v i ∧ targetMass v i ≤ 2 := by
    have hK' := hW.nonneg K (mem_Icc.mpr ⟨hK, le_rfl⟩)
    have hv := hW.last_le_half
    cases i with
    | none => change 0 ≤ 1 - v K ∧ 1 - v K ≤ 2; constructor <;> linarith
    | some i =>
      change 0 ≤ increment v i ∧ increment v i ≤ 2
      have hs := single_le_sum (s := (univ : Finset (Box K)))
        (f := fun j : Box K => increment v j) (fun j _ => hW.increment_nonneg j) (mem_univ i)
      rw [sum_increment hK v] at hs
      exact ⟨hW.increment_nonneg i, by linarith⟩
  have hclose (i : Option (Box K)) : |z i - targetMass v i| < δ := by
    have hraw := window_color_error hW hK hC
      (hW.windows_subset_harmonicPrimes ((le_max_left _ _).trans hx)) hmass hL i
    have heq : z i - targetMass v i =
        (colorMass (windowColor W) P i - targetMass v i * L) / L := by
      unfold z
      field_simp [hLp.ne']
    rw [heq, abs_div, abs_of_pos hLp, div_lt_iff₀ hLp]
    exact hraw.trans_lt (hbudget.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hLp.le))
  have hMain := hPoly z (targetMass v) hnorm htarget hclose
  rw [complementPolynomial_target hK] at hMain
  have hLower := harmonic_finite_bound b r K N W Wp v hK hW hr hm₁ (Nat.floor_mono hY) hL hP₂
  have hP := mul_le_mul_of_nonneg_right hMain
    (div_nonneg (pow_nonneg hLp.le m) (Nat.cast_nonneg m.factorial))
  have he : B * L ^ (m - 1) ≤ ε / 2 * (L ^ m / (m.factorial : ℝ)) := by
    have hml : 2 * B * (m.factorial : ℝ) ≤ L * ε :=
      (div_le_iff₀ hε).mp ((le_max_right (6448 / t) _).trans ((le_max_right _ _).trans hL'))
    have hmPow : L ^ m = L ^ (m - 1) * L := by
      conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
    rw [← mul_div_assoc, le_div_iff₀ (show 0 < (m.factorial : ℝ) by positivity), hmPow]
    have hmul := mul_le_mul_of_nonneg_right hml (pow_nonneg hLp.le (m - 1))
    linarith only [hmul]
  refine hLower.trans ?_
  calc
    _ ≤ (1 / (2 : ℝ) ^ evenShiftFactor b) *
      ((1 - trueBeta m K v + ε / 2) * (L ^ m / (m.factorial : ℝ)) +
        ε / 2 * (L ^ m / (m.factorial : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_div_assoc]
      exact add_le_add hP he
    _ = _ := by unfold harmonicScale L; ring

end
end KcNestedSieve
