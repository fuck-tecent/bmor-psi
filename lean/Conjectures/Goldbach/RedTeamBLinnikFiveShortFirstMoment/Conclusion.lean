import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineStrong
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeLimit
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeCRT
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.PrimeWheel

/-!
Choose the two auxiliary odd moduli after fixing the density threshold.
Their contribution to the reciprocal density is bounded independently
of P. A single sufficiently large P thus controls all exceptional costs.
-/
open Filter
open scoped Topology
namespace Five.Line

private theorem price (C A : ℝ) :
    ∀ᶠ P : ℕ in atTop,
      C*(2*(A*Real.log P))^6*(P:ℝ)^(-(1:ℝ)/8) ≤ 1/10^14 := by
  have ht : Tendsto (fun P : ℕ => Real.log (P:ℝ)^6 / (P:ℝ)^((1:ℝ)/8)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop ((6:ℕ):ℝ)
        (show (0:ℝ)<1/8 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht' := ht.const_mul (C*(2*A)^6)
  rw [mul_zero] at ht'
  filter_upwards [ht'.eventually_le_const (by norm_num : (0:ℝ) < 1/10^14)] with P hp
  rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _)]
  convert hp using 1
  ring

theorem first : Five.Target := by
  obtain ⟨Z,C,hZ,hC,hw⟩ := wheel_strong
  obtain ⟨C₀,hC₀,hw₀⟩ := prime_wheel
  obtain ⟨K,hK,hKZ⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 0.000000005)
      ).eventually_ge_atTop Z)).exists
  obtain ⟨P,hP,⟨Q,d,hQ,hd,ho,hs,hp,hsmall,hbig,hu⟩,hx,hbnd⟩ :=
    ((eventually_ge_atTop (2:ℕ)).and (hw₀.and ((extend_wheel hK C₀).and
      (price C (C₀*Real.exp (4*(K+1))))))).exists
  obtain ⟨A,e,B,f,P',hA,hB,ha,hb,hφ⟩ := hx d Q hd hQ hbig hu
  let : NeZero Q := ⟨hQ.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero A := ⟨hA.bpos.ne'⟩
  let : NeZero B := ⟨hB.bpos.ne'⟩
  let : NeZero e := ⟨hA.dpos.ne'⟩
  let : NeZero f := ⟨hB.dpos.ne'⟩
  have odd := (ho.mul hA.odd).mul hB.odd
  have sf : Squarefree (Q*A*B) := (Nat.squarefree_mul hb).mpr
    ⟨(Nat.squarefree_mul ha).mpr ⟨hs,hA.sf⟩,hB.sf⟩
  have period := Aux.period_prod hb (Aux.period_prod ha hp hA.period) hB.period
  have primes : ∀ p : ℕ, p.Prime → p ≤ P → p ∣ 2*(Q*A*B) := by
    intro p hpr hle
    rw [← mul_assoc, ← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hsmall p hpr hle) A) B
  have cost : C*(((2*(Q*A*B):ℕ):ℝ)/(2*(Q*A*B)).totient)^6*
      (P:ℝ)^(-(1:ℝ)/8) ≤ 1/10^14 := by
    rw [double_ratio odd]
    refine le_trans ?_ hbnd
    gcongr
  have hsw := hw P (Q*A*B) (d*e*f) hP odd sf period primes cost
  apply target_of_fitted odd period
  apply fitted ho hs hp hA hB ha hb
  filter_upwards [hsw] with T ht
  intro _ m _ hal hl x h
  exact ht m hal hl x (hKZ.trans h)

end Five.Line
