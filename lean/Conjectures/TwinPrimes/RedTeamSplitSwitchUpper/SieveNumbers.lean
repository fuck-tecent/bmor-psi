import Mathlib

section PartSieveShape

namespace TwinSwitch.Sieve

/-- Exponent conditions for the two or three independent modulus factors. -/
structure AnalyticShape (margin t q r s : ℝ) : Prop where
  q_nonneg : 0 ≤ q
  r_nonneg : 0 ≤ r
  s_nonneg : 0 ≤ s
  short : q + margin ≤ t
  third : s + margin ≤ 1 - 2 * t
  firstSpectral : t / 2 + q / 2 + 4 * (r + s) - s / 2 + margin ≤ 1
  secondSpectral : t + q / 2 + (5 / 2 : ℝ) * (r + s) - s / 4 + margin ≤ 1

noncomputable def binLo (i : Fin 160) : ℝ := 9 / 20 + (i.val : ℝ) / 4000
noncomputable def binHi (i : Fin 160) : ℝ := binLo i + 1 / 4000
noncomputable def base (i : Fin 160) : ℝ := 2 / 5 + 2 / 5 * binLo i
noncomputable def upgrade (i : Fin 160) : ℝ :=
  if i.val < 80 then 224 / 100000 - 133 / 2000 * (binLo i - 9 / 20) else 0
noncomputable def theta (i : Fin 160) : ℝ := base i + upgrade i - 2 / 10^6
noncomputable def stop (i : Fin 160) : ℝ := base i - binHi i - 10 * upgrade i - 25 / 10^6
noncomputable def charge (i : Fin 160) : ℝ :=
  if i.val < 80 then theta i * (max 0 (theta i - 5 * stop i))^4 / (480 * (stop i)^5) else 0

end TwinSwitch.Sieve

end PartSieveShape

section PartSieveNumbers

namespace TwinSwitch.Sieve

noncomputable def binSlack : ℝ := 1 / 10^7
noncomputable def binMinCap (i : Fin 160) : ℝ := 1 - 2 * binHi i - 1 / 10^6
noncomputable def binNear (i : Fin 160) : ℝ := base i - 4 * upgrade i - 1 / 10^5
noncomputable def binMaxV (i : Fin 160) : ℝ := theta i - binLo i + 2 * binSlack
noncomputable def binGap (i : Fin 160) : ℝ := max 0 (theta i - 5 * stop i)

/-- Uniform numerical margins for the exponent bins. -/
structure BinGeometry (i : Fin 160) : Prop where
  theta_pos : 0 < theta i
  lo_lt_hi : binLo i < binHi i
  hi_le : binHi i ≤ 49 / 100
  lo_ge : 9 / 20 ≤ binLo i
  upgrade_pos : i.val < 80 → 0 < upgrade i
  upgrade_eq_zero : 80 ≤ i.val → upgrade i = 0
  charge_nonneg : 0 ≤ charge i
  max_v_lt_twice_min_cap : i.val < 80 → binMaxV i < 2 * binMinCap i
  upgrade_budget : i.val < 80 → 20 * upgrade i + 32 * binSlack < binMinCap i
  near_gap : i.val < 80 → theta i - binNear i + 2 * binSlack < 12 / 1000
  near_above_hi : i.val < 80 → 11 / 100 < binNear i - binHi i
  theta_sub_twice_min_cap : i.val < 80 → theta i - 2 * binMinCap i < binLo i - 2 * binSlack
  near_below : i.val < 80 → theta i / 3 + 2 * binMaxV i < 49 / 100
  hiBand_lt_near : i.val < 80 → (49 / 100 : ℝ) < binNear i
  first_spectral : i.val < 80 → 4 * theta i - 3 * binLo i + 7 * binSlack < 1
  stop_pos : i.val < 80 → 0 < stop i
  gap_lt_twice_stop : i.val < 80 → binGap i < 2 * stop i

theorem bin_geometry (i : Fin 160) : BinGeometry i := by
  have hnonneg : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hupper : (i.val : ℝ) ≤ 159 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hsmall : i.val < 80 → (i.val : ℝ) ≤ 79 := fun h => by
    exact_mod_cast Nat.le_of_lt_succ h
  have hupgrade : i.val < 80 → 0 < upgrade i := by
    intro h
    have hsmall' := hsmall h
    simp only [upgrade, ite_eq_left h, binLo]
    linarith
  have hzero : 80 ≤ i.val → upgrade i = 0 := fun h => by
    simp only [upgrade, ite_eq_right (Nat.not_lt_of_ge h)]
  have htheta : 0 < theta i := by
    have hη : 0 ≤ upgrade i := by
      rcases lt_or_ge i.val 80 with h | h
      · exact (hupgrade h).le
      · rw [hzero h]
    unfold theta base binLo
    linarith
  have hstop : i.val < 80 → 0 < stop i := by
    intro h
    have hsmall' := hsmall h
    simp only [stop, base, binHi, upgrade, ite_eq_left h, binLo]
    linarith
  refine ⟨htheta, ?_, ?_, ?_, hupgrade, hzero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hstop, ?_⟩
  · unfold binHi
    linarith
  · unfold binHi binLo
    linarith
  · unfold binLo
    linarith
  · by_cases h : i.val < 80
    · simp only [charge, ite_eq_left h]
      have hp := hstop h
      positivity
    · simp only [charge, ite_eq_right h, le_refl]
  all_goals
    intro h
    have hsmall' := hsmall h
    simp only [binGap, binMaxV, binMinCap, binNear, binSlack, theta, stop, base, binHi,
      upgrade, ite_eq_left h, binLo]
    first | linarith | exact max_lt (by linarith) (by linarith)

private def cubic {R : Type*} [Field R] (x : R) : R := x - x^2 / 2 + x^3 / 3

private theorem log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ cubic x := by
  let f : ℝ → ℝ := fun t => cubic t - Real.log (1 + t)
  have hd (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
      HasDerivAt f (t^3 / (1 + t)) t := by
    have h₀ : 0 ≤ t := ht
    have hp : 0 < 1 + t := by positivity
    have hid := hasDerivAt_id' t
    have hc := (hid.sub ((hid.pow 2).div_const 2)).add ((hid.pow 3).div_const 3)
    have hl := (hid.const_add 1).log hp.ne'
    convert hc.sub hl using 1
    · rfl
    · norm_num
      field_simp [hp.ne']
      ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have h₀ : 0 ≤ t := interior_subset ht
      positivity
  have ht := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hz : f 0 = 0 := by norm_num [f, cubic]
  rw [hz] at ht
  exact sub_nonneg.mp ht

private noncomputable def ratio (i : Fin 160) : ℝ :=
  binHi i * (1 - binLo i) / (binLo i * (1 - binHi i))

theorem bin_ratio_bounds (i : Fin 160) :
    let r := binHi i * (1 - binLo i) / (binLo i * (1 - binHi i))
    1 ≤ r ∧ r ≤ 21 / 20 := by
  have h := bin_geometry i
  have hlo : 0 < binLo i := (by norm_num : (0 : ℝ) < 9 / 20).trans_le h.lo_ge
  have hhi : 0 < 1 - binHi i := by linarith [h.hi_le]
  dsimp only
  constructor
  · apply (le_div_iff₀ (mul_pos hlo hhi)).2
    nlinarith [h.lo_lt_hi]
  · apply (div_le_iff₀ (mul_pos hlo hhi)).2
    have hden : (459 / 2000 : ℝ) ≤ binLo i * (1 - binHi i) := by
      have hh : (51 / 100 : ℝ) ≤ 1 - binHi i := by linarith [h.hi_le]
      have hm := mul_le_mul h.lo_ge hh (by norm_num) hlo.le
      norm_num at hm ⊢
      exact hm
    have hstep : binHi i - binLo i = 1 / 4000 := by unfold binHi; ring
    calc
      binHi i * (1 - binLo i) =
        binLo i * (1 - binHi i) + (binHi i - binLo i) := by ring
      _ = binLo i * (1 - binHi i) + 1 / 4000 := by rw [hstep]
      _ ≤ 21 / 20 * (binLo i * (1 - binHi i)) := by linarith

private def loQ (i : Fin 160) : ℚ := 9 / 20 + (i.val : ℚ) / 4000
private def hiQ (i : Fin 160) : ℚ := loQ i + 1 / 4000
private def baseQ (i : Fin 160) : ℚ := 2 / 5 + 2 / 5 * loQ i
private def upgradeQ (i : Fin 160) : ℚ :=
  if i.val < 80 then 224 / 100000 - 133 / 2000 * (loQ i - 9 / 20) else 0
private def thetaQ (i : Fin 160) : ℚ := baseQ i + upgradeQ i - 2 / 10^6
private def stopQ (i : Fin 160) : ℚ := baseQ i - hiQ i - 10 * upgradeQ i - 25 / 10^6
private def chargeQ (i : Fin 160) : ℚ :=
  if i.val < 80 then thetaQ i * (max 0 (thetaQ i - 5 * stopQ i))^4 / (480 * (stopQ i)^5) else 0
private def ratioQ (i : Fin 160) : ℚ := hiQ i * (1 - loQ i) / (loQ i * (1 - hiQ i))
private def upperQ (i : Fin 160) : ℚ :=
  (1 + chargeQ i) / (3 * thetaQ i) * cubic (ratioQ i - 1)

private theorem upperQ_cast (i : Fin 160) :
    (upperQ i : ℝ) = (1 + charge i) / (3 * theta i) * cubic (ratio i - 1) := by
  by_cases h : i.val < 80 <;>
    simp [upperQ, chargeQ, thetaQ, stopQ, ratioQ, baseQ, upgradeQ, hiQ, loQ,
      charge, theta, stop, ratio, base, upgrade, binHi, binLo, cubic, h, Rat.cast_max]

private def rounded (i : Fin 160) : ℤ := ⌈upperQ i * 10^13⌉

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem rounded_sum : (∑ i : Fin 160, rounded i) = 909878556305 := by
  decide +kernel

theorem coefficient_bound :
    (∑ i : Fin 160, (1 + charge i) / (3 * theta i) *
      Real.log (binHi i * (1 - binLo i) / (binLo i * (1 - binHi i)))) ≤
        (909878556305 : ℝ) / 10^13 := by
  have hsum : (∑ i : Fin 160, (rounded i : ℝ)) = (909878556305 : ℝ) := by
    exact_mod_cast rounded_sum
  change (∑ i : Fin 160, (1 + charge i) / (3 * theta i) * Real.log (ratio i)) ≤
    (909878556305 : ℝ) / 10^13
  calc
    _ ≤ ∑ i : Fin 160, (1 + charge i) / (3 * theta i) * cubic (ratio i - 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hg := bin_geometry i
      apply mul_le_mul_of_nonneg_left _ (by positivity [hg.charge_nonneg, hg.theta_pos])
      have hr : 1 ≤ ratio i := (bin_ratio_bounds i).1
      have hl := log_one_add_le_cubic (sub_nonneg.mpr hr)
      rwa [show 1 + (ratio i - 1) = ratio i by ring] at hl
    _ ≤ ∑ i : Fin 160, (rounded i : ℝ) / 10^13 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← upperQ_cast]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 10^13)).2
      have hceil : upperQ i * (10 : ℚ)^13 ≤ (rounded i : ℚ) := Int.le_ceil _
      exact_mod_cast hceil
    _ = _ := by rw [← Finset.sum_div, hsum]

end TwinSwitch.Sieve

end PartSieveNumbers
