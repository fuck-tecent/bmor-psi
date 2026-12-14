import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APPeriod
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APWrap
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineDefs

/-! Pair correlations of normalized Selberg weights on distinct translates
of a line. The zeroth mode is absorbed using the growth of the level. -/
noncomputable section
open Finset Filter GBLin.ShiftDisp GBLin.ShiftSel GBLin.Fiber
open scoped ContDiff BigOperators
namespace Five.AP

private theorem shift_size {i j l : ℕ} (hi : i < l) (hj : j < l) :
    (((2:ℤ)^(i+1) - 2^(j+1)).natAbs:ℝ) ≤ (2:ℝ)^l := by
  have step (a : ℕ) (ha : a < l) :
      0 ≤ (2:ℤ)^(a+1) ∧ (2:ℤ)^(a+1) ≤ (↑(2^l:ℕ):ℤ) := by
    refine ⟨by positivity, ?_⟩
    push_cast
    exact pow_le_pow_right₀ (by norm_num) ha
  have h₁ := step i hi
  have h₂ := step j hj
  have h : ((2:ℤ)^(i+1) - 2^(j+1)).natAbs ≤ 2^l := by omega
  exact_mod_cast h

private theorem bound_main {u : ℝ → ℝ} {M R : ℕ} {h : ℤ}
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hf : folded u M R 1 ^ 2 ≤ 1 + ε/10) :
    (1+ε/10) * (folded u M R 1 ^ 2 +
      ∑ q ∈ active M R, folded u M R q ^ 2 * (ramSum q h.natAbs:ℝ)) + ε/10 ≤
      1 + ε + 2 * ∑ q ∈ active M R, folded u M R q ^ 2 * |(ramSum q h.natAbs:ℝ)| := by
  rw [mul_add, add_right_comm]
  apply add_le_add
  · have hprod := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 1+ε/10)
    nlinarith [mul_le_mul_of_nonneg_left he' he.le]
  · rw [mul_sum, mul_sum]
    refine sum_le_sum fun q _ => ?_
    exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))
        (by positivity : 0 ≤ 1 + ε/10)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem pair_bound {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ (0.28568 : ℝ) / 0.2857 → u x = 1)
    {M : ℕ} (hM : Squarefree M) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (R l : ℕ) (I : Finset ℕ) (r : ℕ → ℕ)
      (v : ℕ → ZMod T), Five.Line.Family M T l I r v →
      (2:ℝ)^l ≤ ((M*T:ℕ):ℝ)^(0.2805:ℝ) →
      ((M*T:ℕ):ℝ)^(0.28:ℝ) ≤ R →
      (R:ℝ)^2*M ≤ ((M*T:ℕ):ℝ)^(0.5714:ℝ) → 1 ≤ G u R 2 →
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (𝔼 t : ZMod T, (normW M * F u R ((r i:ℤ)+M*(t+v i).val)) *
          (normW M * F u R ((r j:ℤ)+M*(t+v j).val))) ≤
      1 + ε + 2*(∑ q ∈ active M R, folded u M R q ^ 2 *
        |(ramSum q ((2:ℤ)^(i+1)-2^(j+1)).natAbs:ℝ)|) := by
  have hM' := Nat.pos_of_ne_zero hM.ne_zero
  have hf : Tendsto (fun R => folded u M R 1 ^ 2) atTop (nhds 1) := by
    simpa only [one_pow] using (folded_one hu hc h01 h0 h1 hM).pow 2
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp
    (hf.eventually (gt_mem_nhds (show (1:ℝ) < 1+ε/10 by linarith)))
  have ht : Tendsto (fun T : ℕ => (T:ℝ)^(0.28:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.28)).comp tendsto_natCast_atTop_atTop
  filter_upwards [wrap hu hc h01 h0 hM (show 0 < ε/10 by positivity),
    ht.eventually (eventually_ge_atTop (↑(max 2 R₀):ℝ))] with T hw hT
  intro _ R l I r v fam hl hr hr' hg i hi j hj hij
  have hm : T ≤ M*T := Nat.le_mul_of_pos_left T hM'
  have hm' : (1:ℝ) ≤ ((M*T:ℕ):ℝ) := by exact_mod_cast (NeZero.pos T).trans_le hm
  have hmax : max 2 R₀ ≤ R := by
    have hle : (T:ℝ)^(0.28:ℝ) ≤ ((M*T:ℕ):ℝ)^(0.28:ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by norm_num)
    exact_mod_cast hT.trans (hle.trans hr)
  obtain ⟨hR,hR'⟩ := max_le_iff.mp hmax
  let h := (2:ℤ)^(i+1) - 2^(j+1)
  have hd : (r j : ZMod (M*T)) + M * (v j).val =
      (r i : ZMod (M*T)) + M * (v i).val + h := by
    rw [fam.delta i hi j hj]
    simp [h, add_sub_assoc]
  have hmj := congrArg (ZMod.castHom (dvd_mul_right M T) (ZMod M)) hd
  have hmi : (r j : ZMod M) = (r i : ZMod M) + h := by
    simpa only [map_add, map_mul, map_natCast, map_intCast, ZMod.natCast_self, zero_mul, add_zero]
      using hmj
  have hh : IsUnit ((r i : ZMod M) + h) := by
    rw [← hmi, ZMod.isUnit_iff_coprime]
    exact fam.unit j hj
  have hn : h ≠ 0 := by
    apply sub_ne_zero.mpr
    exact (pow_right_strictMono₀ (by norm_num : (1:ℤ) < 2)).injective.ne
      (by omega : i+1 ≠ j+1)
  have hb : (h.natAbs:ℝ) ≤ ((M*T:ℕ):ℝ)^(0.281:ℝ) :=
    (shift_size (mem_range.mp (fam.subset hi)) (mem_range.mp (fam.subset hj))).trans
      (hl.trans (Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)))
  let U := (R^2).factorial*M
  have hU : 1 ≤ U := Nat.mul_pos (Nat.factorial_pos _) hM'
  have hp (d : ℕ) (hd : d ∈ Icc 1 (R^2)) : d*M ∣ U :=
    Nat.mul_dvd_mul_right (Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) M
  have hwrap := hw R (r i) (r j) (v i) (v j) h U
    (fam.rpos i hi) (fam.rlt i hi) (fam.unit i hi)
    (fam.rpos j hj) (fam.rlt j hj) (fam.unit j hj) hd hn hb hR hr' hg hU hp
  apply hwrap.trans
  rw [mul_assoc (1+ε/10) (M:ℝ), mul_assoc (1+ε/10),
      period_corr hM h0 hR hg hU hp (fam.unit i hi) hh]
  exact bound_main (h:=h) he he' (hR₀ R hR').le

end Five.AP
