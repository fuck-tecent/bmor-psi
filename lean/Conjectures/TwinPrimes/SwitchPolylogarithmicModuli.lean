import Conjectures.TwinPrimes.SwitchPolylogarithmicModuli.Pairs

open Finset Filter Real ChenSwitch

theorem Conjectures.TwinPrimes.SwitchPolylogarithmicModuli : (by
  classical
  exact
    let B (X : ℕ) := ((Finset.Icc 2 X).product (Finset.Icc 2 X)).filter (fun v =>
      v.1.Prime ∧ v.2.Prime ∧ v.1 < v.2 ∧ X < 2*(v.1*v.2) ∧ v.1*v.2 ≤ X ∧
      X^47 ≤ v.1^100 ∧ v.1^100 ≤ X^49)
    ∀ A B₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X ≥ X₀,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun (d : ℕ) => Odd d ∧ Squarefree d ∧ (d : ℝ) ≤ (Real.log (X : ℝ))^B₀),
        |(((B X).filter (fun v => (v.1*v.2) % d = 2 % d)).card : ℝ) -
          (((B X).filter (fun v => Nat.Coprime (v.1*v.2) d)).card : ℝ) / Nat.totient d|) ≤
        C*(X : ℝ)/(Real.log X)^A) := by
  classical
  dsimp only
  intro A B₀
  obtain ⟨K,hK,h⟩ := modulus_discrepancy
  refine ⟨10*K, by positivity, ?_⟩
  let m := B₀ + 2 + A
  have hsmall := (isLittleO_log_rpow_rpow_atTop (m:ℝ) (show (0:ℝ) < 1/8 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  have hlarge : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log (X:ℝ) ∧ (Real.log (X:ℝ))^m ≤ (X:ℝ)^(1/8:ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and hsmall)] with X hX
    refine ⟨hX.1,?_⟩
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [hX.1] : 0 ≤ Real.log (X:ℝ)) m),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _), one_mul] using hX.2
  obtain ⟨X₁,hX₁⟩ := eventually_atTop.mp hlarge
  refine ⟨max 4 X₁, le_max_left _ _, ?_⟩
  intro X hX₀
  have h4 : 4 ≤ X := (le_max_left _ _).trans hX₀
  have hX : 1 ≤ X := by omega
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  obtain ⟨hl,hpow⟩ := hX₁ X ((le_max_right _ _).trans hX₀)
  let D := (Icc 1 X).filter fun d : ℕ => Odd d ∧ Squarefree d ∧ (d:ℝ) ≤ Real.log (X:ℝ)^B₀
  have hc : (D.card : ℝ) ≤ Real.log (X:ℝ)^B₀ := by
    have hs : D ⊆ Icc 1 ⌊Real.log (X:ℝ)^B₀⌋₊ := by
      intro d hd
      obtain ⟨hi,_,_,hm⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, Nat.le_floor hm⟩
    have hcard := card_le_card hs
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (pow_nonneg (by linarith) _))
  let L := 1 + Real.log (2*(X:ℝ)*X)^2
  have hL : L ≤ 10 * Real.log (X:ℝ)^2 := by
    have hl2 : Real.log 2 ≤ Real.log (X:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ X by omega))
    have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [L]
    rw [Real.log_mul (by positivity) hx.ne', Real.log_mul (by norm_num) hx.ne']
    nlinarith [sq_nonneg (Real.log (X:ℝ) - 1), mul_nonneg (sub_nonneg.mpr hl2)
      (show 0 ≤ 5*Real.log (X:ℝ) + Real.log 2 by linarith), (show 1 ≤ Real.log (X:ℝ)^2 by nlinarith [sq_nonneg (Real.log (X:ℝ)-1)])]
  change (∑ d ∈ D, |(((pairs X).filter (fun v => (v.1*v.2) % d = 2 % d)).card : ℝ) -
      (((pairs X).filter (fun v => Nat.Coprime (v.1*v.2) d)).card : ℝ) / d.totient|) ≤ _
  have hsum := sum_le_sum (s := D) (fun d hd => h X d hX (mem_Icc.mp (mem_filter.mp hd).1).1
    (mem_Icc.mp (mem_filter.mp hd).1).2 (mem_filter.mp hd).2.1)
  apply hsum.trans
  rw [sum_const, nsmul_eq_mul, le_div_iff₀ (pow_pos (by linarith : 0 < Real.log (X:ℝ)) A)]
  have hp : (X:ℝ)^(7/8:ℝ) * (X:ℝ)^(1/8:ℝ) = X := by
    rw [← Real.rpow_add hx]
    norm_num
  change (D.card : ℝ) * (K * (X:ℝ)^(7/8:ℝ) * L) * Real.log (X:ℝ)^A ≤ _
  calc
    _ ≤ Real.log (X:ℝ)^B₀ * (K * (X:ℝ)^(7/8:ℝ) * (10*Real.log (X:ℝ)^2)) * Real.log (X:ℝ)^A := by
      have hlog : 0 ≤ Real.log (X:ℝ) := by linarith
      have hz : 0 ≤ L := by dsimp [L]; positivity
      gcongr
    _ = 10*K * ((X:ℝ)^(7/8:ℝ) * Real.log (X:ℝ)^m) := by dsimp [m]; rw [pow_add, pow_add]; ring
    _ ≤ 10*K * ((X:ℝ)^(7/8:ℝ) * (X:ℝ)^(1/8:ℝ)) := by gcongr
    _ = _ := by rw [hp]
