import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.AnalyticCore
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.ZetaAqGamma
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.CertInfra
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.PowersSmall
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.PowersPrimes
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.MainTermA

open scoped BigOperators

namespace Conjectures.Goldbach.AlpogeQ13

noncomputable def gTerm (u₀ : ℝ) (k : ℕ) : ℂ :=
  (((u₀ + (k : ℝ)) : ℂ) + Complex.I * ((1 / 8 : ℝ) : ℂ)) /
    (((u₀ + (k : ℝ)) : ℂ) - Complex.I * ((1 / 8 : ℝ) : ℂ))

lemma gammaShift_e0_p1 : InBall (gTerm ((1 : ℝ) / 4) 0 * gTerm ((1 : ℝ) / 4) 1 * gTerm ((1 : ℝ) / 4) 2 * gTerm ((1 : ℝ) / 4) 3 * gTerm ((1 : ℝ) / 4) 4 * gTerm ((1 : ℝ) / 4) 5 * gTerm ((1 : ℝ) / 4) 6 * gTerm ((1 : ℝ) / 4) 7 * gTerm ((1 : ℝ) / 4) 8 * gTerm ((1 : ℝ) / 4) 9) (mkC ((1129 : ℝ) / 62500) ((249959 : ℝ) / 250000)) ((9 : ℝ) / 1000000) := by
  have ht_0 : InBall (gTerm ((1 : ℝ) / 4) 0) (mkC ((3 : ℝ) / 5) ((4 : ℝ) / 5)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 0 = (mkC ((3 : ℝ) / 5) ((4 : ℝ) / 5)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this
    rw [heq, sub_self, norm_zero]
  have ht_1 : InBall (gTerm ((1 : ℝ) / 4) 1) (mkC ((99 : ℝ) / 101) ((20 : ℝ) / 101)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 1 = (mkC ((99 : ℝ) / 101) ((20 : ℝ) / 101)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_2 : InBall (gTerm ((1 : ℝ) / 4) 2) (mkC ((323 : ℝ) / 325) ((36 : ℝ) / 325)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 2 = (mkC ((323 : ℝ) / 325) ((36 : ℝ) / 325)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_3 : InBall (gTerm ((1 : ℝ) / 4) 3) (mkC ((675 : ℝ) / 677) ((52 : ℝ) / 677)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 3 = (mkC ((675 : ℝ) / 677) ((52 : ℝ) / 677)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_4 : InBall (gTerm ((1 : ℝ) / 4) 4) (mkC ((1155 : ℝ) / 1157) ((68 : ℝ) / 1157)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 4 = (mkC ((1155 : ℝ) / 1157) ((68 : ℝ) / 1157)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_5 : InBall (gTerm ((1 : ℝ) / 4) 5) (mkC ((1763 : ℝ) / 1765) ((84 : ℝ) / 1765)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 5 = (mkC ((1763 : ℝ) / 1765) ((84 : ℝ) / 1765)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_6 : InBall (gTerm ((1 : ℝ) / 4) 6) (mkC ((2499 : ℝ) / 2501) ((100 : ℝ) / 2501)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 6 = (mkC ((2499 : ℝ) / 2501) ((100 : ℝ) / 2501)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_7 : InBall (gTerm ((1 : ℝ) / 4) 7) (mkC ((3363 : ℝ) / 3365) ((116 : ℝ) / 3365)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 7 = (mkC ((3363 : ℝ) / 3365) ((116 : ℝ) / 3365)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_8 : InBall (gTerm ((1 : ℝ) / 4) 8) (mkC ((4355 : ℝ) / 4357) ((132 : ℝ) / 4357)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 8 = (mkC ((4355 : ℝ) / 4357) ((132 : ℝ) / 4357)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_9 : InBall (gTerm ((1 : ℝ) / 4) 9) (mkC ((5475 : ℝ) / 5477) ((148 : ℝ) / 5477)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 9 = (mkC ((5475 : ℝ) / 5477) ((148 : ℝ) / 5477)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have hp := ht_0
  have hp := (mkC_mul_round hp ht_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((3 : ℝ) / 10000000)) (x₃ := ((429703 : ℝ) / 1000000)) (y₃ := ((90297 : ℝ) / 100000)) (r₃ := ((1 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((41 : ℝ) / 100000000)) (x₃ := ((327037 : ℝ) / 1000000)) (y₃ := ((945011 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 500000)))
  have hp := (mkC_mul_round hp ht_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((1 : ℝ) / 4000000)) (x₃ := ((50697 : ℝ) / 200000)) (y₃ := ((967339 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((33 : ℝ) / 100000000)) (x₃ := ((98097 : ℝ) / 500000)) (y₃ := ((196113 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 250000)))
  have hp := (mkC_mul_round hp ht_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((23 : ℝ) / 50000000)) (x₃ := ((29861 : ℝ) / 200000)) (y₃ := ((988791 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hp := (mkC_mul_round hp ht_6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((1 : ℝ) / 4000000)) (x₃ := ((2193 : ℝ) / 20000)) (y₃ := ((99397 : ℝ) / 100000)) (r₃ := ((3 : ℝ) / 500000)))
  have hp := (mkC_mul_round hp ht_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((3 : ℝ) / 12500000)) (x₃ := ((1883 : ℝ) / 25000)) (y₃ := ((997159 : ℝ) / 1000000)) (r₃ := ((7 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((23 : ℝ) / 50000000)) (x₃ := ((1803 : ℝ) / 40000)) (y₃ := ((998983 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 125000)))
  have hp := (mkC_mul_round hp ht_9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((3 : ℝ) / 12500000)) (x₃ := ((1129 : ℝ) / 62500)) (y₃ := ((249959 : ℝ) / 250000)) (r₃ := ((9 : ℝ) / 1000000)))
  exact hp

lemma gammaShift_e0_p2 : InBall (gTerm ((1 : ℝ) / 4) 10 * gTerm ((1 : ℝ) / 4) 11 * gTerm ((1 : ℝ) / 4) 12 * gTerm ((1 : ℝ) / 4) 13 * gTerm ((1 : ℝ) / 4) 14 * gTerm ((1 : ℝ) / 4) 15 * gTerm ((1 : ℝ) / 4) 16 * gTerm ((1 : ℝ) / 4) 17 * gTerm ((1 : ℝ) / 4) 18 * gTerm ((1 : ℝ) / 4) 19) (mkC ((196897 : ℝ) / 200000) ((175471 : ℝ) / 1000000)) ((9 : ℝ) / 1000000) := by
  have ht_10 : InBall (gTerm ((1 : ℝ) / 4) 10) (mkC ((6723 : ℝ) / 6725) ((164 : ℝ) / 6725)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 10 = (mkC ((6723 : ℝ) / 6725) ((164 : ℝ) / 6725)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_11 : InBall (gTerm ((1 : ℝ) / 4) 11) (mkC ((8099 : ℝ) / 8101) ((180 : ℝ) / 8101)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 11 = (mkC ((8099 : ℝ) / 8101) ((180 : ℝ) / 8101)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_12 : InBall (gTerm ((1 : ℝ) / 4) 12) (mkC ((9603 : ℝ) / 9605) ((196 : ℝ) / 9605)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 12 = (mkC ((9603 : ℝ) / 9605) ((196 : ℝ) / 9605)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_13 : InBall (gTerm ((1 : ℝ) / 4) 13) (mkC ((11235 : ℝ) / 11237) ((212 : ℝ) / 11237)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 13 = (mkC ((11235 : ℝ) / 11237) ((212 : ℝ) / 11237)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_14 : InBall (gTerm ((1 : ℝ) / 4) 14) (mkC ((12995 : ℝ) / 12997) ((228 : ℝ) / 12997)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 14 = (mkC ((12995 : ℝ) / 12997) ((228 : ℝ) / 12997)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_15 : InBall (gTerm ((1 : ℝ) / 4) 15) (mkC ((14883 : ℝ) / 14885) ((244 : ℝ) / 14885)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 15 = (mkC ((14883 : ℝ) / 14885) ((244 : ℝ) / 14885)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_16 : InBall (gTerm ((1 : ℝ) / 4) 16) (mkC ((16899 : ℝ) / 16901) ((260 : ℝ) / 16901)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 16 = (mkC ((16899 : ℝ) / 16901) ((260 : ℝ) / 16901)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_17 : InBall (gTerm ((1 : ℝ) / 4) 17) (mkC ((19043 : ℝ) / 19045) ((276 : ℝ) / 19045)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 17 = (mkC ((19043 : ℝ) / 19045) ((276 : ℝ) / 19045)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_18 : InBall (gTerm ((1 : ℝ) / 4) 18) (mkC ((21315 : ℝ) / 21317) ((292 : ℝ) / 21317)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 18 = (mkC ((21315 : ℝ) / 21317) ((292 : ℝ) / 21317)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_19 : InBall (gTerm ((1 : ℝ) / 4) 19) (mkC ((23715 : ℝ) / 23717) ((308 : ℝ) / 23717)) 0 := by
    rw [InBall]
    have heq : gTerm ((1 : ℝ) / 4) 19 = (mkC ((23715 : ℝ) / 23717) ((308 : ℝ) / 23717)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have hp := ht_10
  have hp := (mkC_mul_round hp ht_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((3 : ℝ) / 6250000)) (x₃ := ((499457 : ℝ) / 500000)) (y₃ := ((46593 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((29 : ℝ) / 100000000)) (x₃ := ((199551 : ℝ) / 200000)) (y₃ := ((66967 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 500000)))
  have hp := (mkC_mul_round hp ht_13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((3 : ℝ) / 100000000)) (x₃ := ((498157 : ℝ) / 500000)) (y₃ := ((85779 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((37 : ℝ) / 100000000)) (x₃ := ((31083 : ℝ) / 31250)) (y₃ := ((25811 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 250000)))
  have hp := (mkC_mul_round hp ht_15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((3 : ℝ) / 20000000)) (x₃ := ((99283 : ℝ) / 100000)) (y₃ := ((23907 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 200000)))
  have hp := (mkC_mul_round hp ht_16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((23 : ℝ) / 50000000)) (x₃ := ((495437 : ℝ) / 500000)) (y₃ := ((67397 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 500000)))
  have hp := (mkC_mul_round hp ht_17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((13 : ℝ) / 20000000)) (x₃ := ((988817 : ℝ) / 1000000)) (y₃ := ((7457 : ℝ) / 50000)) (r₃ := ((7 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((37 : ℝ) / 100000000)) (x₃ := ((986681 : ℝ) / 1000000)) (y₃ := ((162671 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 125000)))
  have hp := (mkC_mul_round hp ht_19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((9 : ℝ) / 25000000)) (x₃ := ((196897 : ℝ) / 200000)) (y₃ := ((175471 : ℝ) / 1000000)) (r₃ := ((9 : ℝ) / 1000000)))
  exact hp

lemma Xqe_0_ball :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    InBall (((13 : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - a) * Complex.Gamma ((1 - a + (0 : ℂ)) / 2) / Complex.Gamma ((a + (0 : ℂ)) / 2))
      (mkC ((812699 : ℝ) / 1000000) ((582677 : ℝ) / 1000000)) ((1849 : ℝ) / 125000) := by
  intro a
  have h12 : (1 / 2 : ℂ) - a = -(Complex.I / 4) := by simp [a]
  have hgm : (1 - a + (0 : ℂ)) / 2 = ((((1 : ℝ) / 4) : ℝ) : ℂ) - Complex.I * ((1 / 8 : ℝ) : ℂ) := by simp [a]; push_cast; ring
  have hgp : (a + (0 : ℂ)) / 2 = ((((1 : ℝ) / 4) : ℝ) : ℂ) + Complex.I * ((1 / 8 : ℝ) : ℂ) := by simp [a]; push_cast; ring
  rw [mul_div_assoc, h12, hgm, hgp, gamma_ratio_shift20 ((1 : ℝ) / 4) (by norm_num) (1 / 8)]
  rw [show (((1 : ℝ) / 4) : ℝ) + 20 = ((81 : ℝ) / 4) by norm_num]
  have ho1u := gamma_ratio_o1u (((81 : ℝ) / 4)) (by norm_num) (1 / 8) (by norm_num)
  have hu_pow : ((((81 : ℝ) / 4) : ℝ) : ℂ) ^ (-2 * Complex.I * ((1 / 8 : ℝ) : ℂ)) = ((((81 : ℝ) / 4) : ℝ) : ℂ) ^ (-(Complex.I / 4)) := by
    congr 1; push_cast; ring
  have hu_tot : InBall (Complex.Gamma (((((81 : ℝ) / 4) : ℝ) : ℂ) - Complex.I * ((1 / 8 : ℝ) : ℂ)) /
      Complex.Gamma (((((81 : ℝ) / 4) : ℝ) : ℂ) + Complex.I * ((1 / 8 : ℝ) : ℂ))) (mkC ((1460591 : ℝ) / 2000000) (-(3415633 : ℝ) / 5000000)) ((923 : ℝ) / 62500) := by
    rw [InBall]
    calc ‖_ - (mkC ((1460591 : ℝ) / 2000000) (-(3415633 : ℝ) / 5000000))‖ = ‖(Complex.Gamma (((((81 : ℝ) / 4) : ℝ) : ℂ) - Complex.I * ((1 / 8 : ℝ) : ℂ)) / Complex.Gamma (((((81 : ℝ) / 4) : ℝ) : ℂ) + Complex.I * ((1 / 8 : ℝ) : ℂ)) - ((((81 : ℝ) / 4) : ℝ) : ℂ) ^ (-2 * Complex.I * ((1 / 8 : ℝ) : ℂ))) + (((((81 : ℝ) / 4) : ℝ) : ℂ) ^ (-(Complex.I / 4)) - (mkC ((1460591 : ℝ) / 2000000) (-(3415633 : ℝ) / 5000000)))‖ := by rw [hu_pow]; ring_nf
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ ((7381 : ℝ) / 500000) + ((3 : ℝ) / 500000) := add_le_add (ho1u.trans (by norm_num)) (by simpa [InBall] using cpow_i_81_4)
      _ = ((923 : ℝ) / 62500) := by norm_num
  have hrew_p : (∏ k ∈ Finset.range 20, (((((1 : ℝ) / 4) : ℝ) : ℂ) + (((k : ℕ) : ℝ) : ℂ) + Complex.I * ((1 / 8 : ℝ) : ℂ)) / (((((1 : ℝ) / 4) : ℝ) : ℂ) + (((k : ℕ) : ℝ) : ℂ) - Complex.I * ((1 / 8 : ℝ) : ℂ))) =
      ∏ k ∈ Finset.range 20, gTerm ((1 : ℝ) / 4) k :=
    Finset.prod_congr rfl fun k _ => by dsimp [gTerm]
  rw [hrew_p]
  have hp20 : InBall (∏ k ∈ Finset.range 20, gTerm ((1 : ℝ) / 4) k) (mkC (-(78829 : ℝ) / 500000) ((987493 : ℝ) / 1000000)) ((19 : ℝ) / 1000000) := by
    have hsplit : ∏ k ∈ Finset.range 20, gTerm ((1 : ℝ) / 4) k = (gTerm ((1 : ℝ) / 4) 0 * gTerm ((1 : ℝ) / 4) 1 * gTerm ((1 : ℝ) / 4) 2 * gTerm ((1 : ℝ) / 4) 3 * gTerm ((1 : ℝ) / 4) 4 * gTerm ((1 : ℝ) / 4) 5 * gTerm ((1 : ℝ) / 4) 6 * gTerm ((1 : ℝ) / 4) 7 * gTerm ((1 : ℝ) / 4) 8 * gTerm ((1 : ℝ) / 4) 9) * (gTerm ((1 : ℝ) / 4) 10 * gTerm ((1 : ℝ) / 4) 11 * gTerm ((1 : ℝ) / 4) 12 * gTerm ((1 : ℝ) / 4) 13 * gTerm ((1 : ℝ) / 4) 14 * gTerm ((1 : ℝ) / 4) 15 * gTerm ((1 : ℝ) / 4) 16 * gTerm ((1 : ℝ) / 4) 17 * gTerm ((1 : ℝ) / 4) 18 * gTerm ((1 : ℝ) / 4) 19) := by
      repeat rw [Finset.prod_range_succ]
      simp only [Finset.range_zero, Finset.prod_empty, one_mul]; ring
    rw [hsplit]
    exact (mkC_mul_round gammaShift_e0_p1 gammaShift_e0_p2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := ((1000001 : ℝ) / 1000000)) (d := ((11 : ℝ) / 20000000)) (x₃ := (-(78829 : ℝ) / 500000)) (y₃ := ((987493 : ℝ) / 1000000)) (r₃ := ((19 : ℝ) / 1000000)))
  have hg := (mkC_mul_round hp20 hu_tot (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := ((999997 : ℝ) / 1000000)) (d := ((21 : ℝ) / 100000000)) (x₃ := ((279723 : ℝ) / 500000)) (y₃ := ((414431 : ℝ) / 500000)) (r₃ := ((3697 : ℝ) / 250000)))
  exact (mkC_mul_round cpow_i_13pi hg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := ((999997 : ℝ) / 1000000)) (d := ((1 : ℝ) / 25000000)) (x₃ := ((812699 : ℝ) / 1000000)) (y₃ := ((582677 : ℝ) / 1000000)) (r₃ := ((1849 : ℝ) / 125000)))

lemma gammaShift_e1_p1 : InBall (gTerm ((3 : ℝ) / 4) 0 * gTerm ((3 : ℝ) / 4) 1 * gTerm ((3 : ℝ) / 4) 2 * gTerm ((3 : ℝ) / 4) 3 * gTerm ((3 : ℝ) / 4) 4 * gTerm ((3 : ℝ) / 4) 5 * gTerm ((3 : ℝ) / 4) 6 * gTerm ((3 : ℝ) / 4) 7 * gTerm ((3 : ℝ) / 4) 8 * gTerm ((3 : ℝ) / 4) 9) (mkC ((82499 : ℝ) / 125000) ((375637 : ℝ) / 500000)) ((9 : ℝ) / 1000000) := by
  have ht_0 : InBall (gTerm ((3 : ℝ) / 4) 0) (mkC ((35 : ℝ) / 37) ((12 : ℝ) / 37)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 0 = (mkC ((35 : ℝ) / 37) ((12 : ℝ) / 37)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this
    rw [heq, sub_self, norm_zero]
  have ht_1 : InBall (gTerm ((3 : ℝ) / 4) 1) (mkC ((195 : ℝ) / 197) ((28 : ℝ) / 197)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 1 = (mkC ((195 : ℝ) / 197) ((28 : ℝ) / 197)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_2 : InBall (gTerm ((3 : ℝ) / 4) 2) (mkC ((483 : ℝ) / 485) ((44 : ℝ) / 485)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 2 = (mkC ((483 : ℝ) / 485) ((44 : ℝ) / 485)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_3 : InBall (gTerm ((3 : ℝ) / 4) 3) (mkC ((899 : ℝ) / 901) ((60 : ℝ) / 901)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 3 = (mkC ((899 : ℝ) / 901) ((60 : ℝ) / 901)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_4 : InBall (gTerm ((3 : ℝ) / 4) 4) (mkC ((1443 : ℝ) / 1445) ((76 : ℝ) / 1445)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 4 = (mkC ((1443 : ℝ) / 1445) ((76 : ℝ) / 1445)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_5 : InBall (gTerm ((3 : ℝ) / 4) 5) (mkC ((2115 : ℝ) / 2117) ((92 : ℝ) / 2117)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 5 = (mkC ((2115 : ℝ) / 2117) ((92 : ℝ) / 2117)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_6 : InBall (gTerm ((3 : ℝ) / 4) 6) (mkC ((2915 : ℝ) / 2917) ((108 : ℝ) / 2917)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 6 = (mkC ((2915 : ℝ) / 2917) ((108 : ℝ) / 2917)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_7 : InBall (gTerm ((3 : ℝ) / 4) 7) (mkC ((3843 : ℝ) / 3845) ((124 : ℝ) / 3845)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 7 = (mkC ((3843 : ℝ) / 3845) ((124 : ℝ) / 3845)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_8 : InBall (gTerm ((3 : ℝ) / 4) 8) (mkC ((4899 : ℝ) / 4901) ((140 : ℝ) / 4901)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 8 = (mkC ((4899 : ℝ) / 4901) ((140 : ℝ) / 4901)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_9 : InBall (gTerm ((3 : ℝ) / 4) 9) (mkC ((6083 : ℝ) / 6085) ((156 : ℝ) / 6085)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 9 = (mkC ((6083 : ℝ) / 6085) ((156 : ℝ) / 6085)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have hp := ht_0
  have hp := (mkC_mul_round hp ht_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((9 : ℝ) / 20000000)) (x₃ := ((445123 : ℝ) / 500000)) (y₃ := ((455481 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((17 : ℝ) / 50000000)) (x₃ := ((845253 : ℝ) / 1000000)) (y₃ := ((534367 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 500000)))
  have hp := (mkC_mul_round hp ht_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((53 : ℝ) / 100000000)) (x₃ := ((50487 : ℝ) / 62500)) (y₃ := ((147367 : ℝ) / 250000)) (r₃ := ((3 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((23 : ℝ) / 100000000)) (x₃ := ((775671 : ℝ) / 1000000)) (y₃ := ((315569 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 250000)))
  have hp := (mkC_mul_round hp ht_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((53 : ℝ) / 100000000)) (x₃ := ((74751 : ℝ) / 100000)) (y₃ := ((664251 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hp := (mkC_mul_round hp ht_6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((19 : ℝ) / 50000000)) (x₃ := ((180601 : ℝ) / 250000)) (y₃ := ((43217 : ℝ) / 62500)) (r₃ := ((3 : ℝ) / 500000)))
  have hp := (mkC_mul_round hp ht_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((31 : ℝ) / 50000000)) (x₃ := ((43733 : ℝ) / 62500)) (y₃ := ((71441 : ℝ) / 100000)) (r₃ := ((7 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((1 : ℝ) / 2500000)) (x₃ := ((135807 : ℝ) / 200000)) (y₃ := ((734107 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 125000)))
  have hp := (mkC_mul_round hp ht_9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((7 : ℝ) / 20000000)) (x₃ := ((82499 : ℝ) / 125000)) (y₃ := ((375637 : ℝ) / 500000)) (r₃ := ((9 : ℝ) / 1000000)))
  exact hp

lemma gammaShift_e1_p2 : InBall (gTerm ((3 : ℝ) / 4) 10 * gTerm ((3 : ℝ) / 4) 11 * gTerm ((3 : ℝ) / 4) 12 * gTerm ((3 : ℝ) / 4) 13 * gTerm ((3 : ℝ) / 4) 14 * gTerm ((3 : ℝ) / 4) 15 * gTerm ((3 : ℝ) / 4) 16 * gTerm ((3 : ℝ) / 4) 17 * gTerm ((3 : ℝ) / 4) 18 * gTerm ((3 : ℝ) / 4) 19) (mkC ((492781 : ℝ) / 500000) ((84661 : ℝ) / 500000)) ((9 : ℝ) / 1000000) := by
  have ht_10 : InBall (gTerm ((3 : ℝ) / 4) 10) (mkC ((7395 : ℝ) / 7397) ((172 : ℝ) / 7397)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 10 = (mkC ((7395 : ℝ) / 7397) ((172 : ℝ) / 7397)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_11 : InBall (gTerm ((3 : ℝ) / 4) 11) (mkC ((8835 : ℝ) / 8837) ((188 : ℝ) / 8837)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 11 = (mkC ((8835 : ℝ) / 8837) ((188 : ℝ) / 8837)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_12 : InBall (gTerm ((3 : ℝ) / 4) 12) (mkC ((10403 : ℝ) / 10405) ((204 : ℝ) / 10405)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 12 = (mkC ((10403 : ℝ) / 10405) ((204 : ℝ) / 10405)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_13 : InBall (gTerm ((3 : ℝ) / 4) 13) (mkC ((12099 : ℝ) / 12101) ((220 : ℝ) / 12101)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 13 = (mkC ((12099 : ℝ) / 12101) ((220 : ℝ) / 12101)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_14 : InBall (gTerm ((3 : ℝ) / 4) 14) (mkC ((13923 : ℝ) / 13925) ((236 : ℝ) / 13925)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 14 = (mkC ((13923 : ℝ) / 13925) ((236 : ℝ) / 13925)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_15 : InBall (gTerm ((3 : ℝ) / 4) 15) (mkC ((15875 : ℝ) / 15877) ((252 : ℝ) / 15877)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 15 = (mkC ((15875 : ℝ) / 15877) ((252 : ℝ) / 15877)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_16 : InBall (gTerm ((3 : ℝ) / 4) 16) (mkC ((17955 : ℝ) / 17957) ((268 : ℝ) / 17957)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 16 = (mkC ((17955 : ℝ) / 17957) ((268 : ℝ) / 17957)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_17 : InBall (gTerm ((3 : ℝ) / 4) 17) (mkC ((20163 : ℝ) / 20165) ((284 : ℝ) / 20165)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 17 = (mkC ((20163 : ℝ) / 20165) ((284 : ℝ) / 20165)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_18 : InBall (gTerm ((3 : ℝ) / 4) 18) (mkC ((22499 : ℝ) / 22501) ((300 : ℝ) / 22501)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 18 = (mkC ((22499 : ℝ) / 22501) ((300 : ℝ) / 22501)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have ht_19 : InBall (gTerm ((3 : ℝ) / 4) 19) (mkC ((24963 : ℝ) / 24965) ((316 : ℝ) / 24965)) 0 := by
    rw [InBall]
    have heq : gTerm ((3 : ℝ) / 4) 19 = (mkC ((24963 : ℝ) / 24965) ((316 : ℝ) / 24965)) := by
      dsimp [gTerm]; rw [div_eq_iff]
      · simp only [mkC]; apply Complex.ext <;> (simp; norm_num)
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [heq, sub_self, norm_zero]
  have hp := ht_10
  have hp := (mkC_mul_round hp ht_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((9 : ℝ) / 25000000)) (x₃ := ((999009 : ℝ) / 1000000)) (y₃ := ((11129 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((1 : ℝ) / 5000000)) (x₃ := ((124743 : ℝ) / 125000)) (y₃ := ((32047 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 500000)))
  have hp := (mkC_mul_round hp ht_13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((1 : ℝ) / 2500000)) (x₃ := ((498307 : ℝ) / 500000)) (y₃ := ((41113 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((1 : ℝ) / 2500000)) (x₃ := ((995077 : ℝ) / 1000000)) (y₃ := ((19821 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 250000)))
  have hp := (mkC_mul_round hp ht_15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((53 : ℝ) / 100000000)) (x₃ := ((993379 : ℝ) / 1000000)) (y₃ := ((57443 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 200000)))
  have hp := (mkC_mul_round hp ht_16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((27 : ℝ) / 100000000)) (x₃ := ((495777 : ℝ) / 500000)) (y₃ := ((129699 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 500000)))
  have hp := (mkC_mul_round hp ht_17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((1 : ℝ) / 100000000)) (x₃ := ((989629 : ℝ) / 1000000)) (y₃ := ((143651 : ℝ) / 1000000)) (r₃ := ((7 : ℝ) / 1000000)))
  have hp := (mkC_mul_round hp ht_18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((19 : ℝ) / 50000000)) (x₃ := ((493813 : ℝ) / 500000)) (y₃ := ((156833 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 125000)))
  have hp := (mkC_mul_round hp ht_19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((11 : ℝ) / 20000000)) (x₃ := ((492781 : ℝ) / 500000)) (y₃ := ((84661 : ℝ) / 500000)) (r₃ := ((9 : ℝ) / 1000000)))
  exact hp

lemma Xqe_1_ball :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    InBall (((13 : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - a) * Complex.Gamma ((1 - a + (1 : ℂ)) / 2) / Complex.Gamma ((a + (1 : ℂ)) / 2))
      (mkC ((995671 : ℝ) / 1000000) (-(92927 : ℝ) / 1000000)) ((2883 : ℝ) / 200000) := by
  intro a
  have h12 : (1 / 2 : ℂ) - a = -(Complex.I / 4) := by simp [a]
  have hgm : (1 - a + (1 : ℂ)) / 2 = ((((3 : ℝ) / 4) : ℝ) : ℂ) - Complex.I * ((1 / 8 : ℝ) : ℂ) := by simp [a]; push_cast; ring
  have hgp : (a + (1 : ℂ)) / 2 = ((((3 : ℝ) / 4) : ℝ) : ℂ) + Complex.I * ((1 / 8 : ℝ) : ℂ) := by simp [a]; push_cast; ring
  rw [mul_div_assoc, h12, hgm, hgp, gamma_ratio_shift20 ((3 : ℝ) / 4) (by norm_num) (1 / 8)]
  rw [show (((3 : ℝ) / 4) : ℝ) + 20 = ((83 : ℝ) / 4) by norm_num]
  have ho1u := gamma_ratio_o1u (((83 : ℝ) / 4)) (by norm_num) (1 / 8) (by norm_num)
  have hu_pow : ((((83 : ℝ) / 4) : ℝ) : ℂ) ^ (-2 * Complex.I * ((1 / 8 : ℝ) : ℂ)) = ((((83 : ℝ) / 4) : ℝ) : ℂ) ^ (-(Complex.I / 4)) := by
    congr 1; push_cast; ring
  have hu_tot : InBall (Complex.Gamma (((((83 : ℝ) / 4) : ℝ) : ℂ) - Complex.I * ((1 / 8 : ℝ) : ℂ)) /
      Complex.Gamma (((((83 : ℝ) / 4) : ℝ) : ℂ) + Complex.I * ((1 / 8 : ℝ) : ℂ))) (mkC ((7261157 : ℝ) / 10000000) (-(6875673 : ℝ) / 10000000)) ((14391 : ℝ) / 1000000) := by
    rw [InBall]
    calc ‖_ - (mkC ((7261157 : ℝ) / 10000000) (-(6875673 : ℝ) / 10000000))‖ = ‖(Complex.Gamma (((((83 : ℝ) / 4) : ℝ) : ℂ) - Complex.I * ((1 / 8 : ℝ) : ℂ)) / Complex.Gamma (((((83 : ℝ) / 4) : ℝ) : ℂ) + Complex.I * ((1 / 8 : ℝ) : ℂ)) - ((((83 : ℝ) / 4) : ℝ) : ℂ) ^ (-2 * Complex.I * ((1 / 8 : ℝ) : ℂ))) + (((((83 : ℝ) / 4) : ℝ) : ℂ) ^ (-(Complex.I / 4)) - (mkC ((7261157 : ℝ) / 10000000) (-(6875673 : ℝ) / 10000000)))‖ := by rw [hu_pow]; ring_nf
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ ((899 : ℝ) / 62500) + ((7 : ℝ) / 1000000) := add_le_add (ho1u.trans (by norm_num)) (by simpa [InBall] using cpow_i_83_4)
      _ = ((14391 : ℝ) / 1000000) := by norm_num
  have hrew_p : (∏ k ∈ Finset.range 20, (((((3 : ℝ) / 4) : ℝ) : ℂ) + (((k : ℕ) : ℝ) : ℂ) + Complex.I * ((1 / 8 : ℝ) : ℂ)) / (((((3 : ℝ) / 4) : ℝ) : ℂ) + (((k : ℕ) : ℝ) : ℂ) - Complex.I * ((1 / 8 : ℝ) : ℂ))) =
      ∏ k ∈ Finset.range 20, gTerm ((3 : ℝ) / 4) k :=
    Finset.prod_congr rfl fun k _ => by dsimp [gTerm]
  rw [hrew_p]
  have hp20 : InBall (∏ k ∈ Finset.range 20, gTerm ((3 : ℝ) / 4) k) (mkC ((65407 : ℝ) / 125000) ((426089 : ℝ) / 500000)) ((19 : ℝ) / 1000000) := by
    have hsplit : ∏ k ∈ Finset.range 20, gTerm ((3 : ℝ) / 4) k = (gTerm ((3 : ℝ) / 4) 0 * gTerm ((3 : ℝ) / 4) 1 * gTerm ((3 : ℝ) / 4) 2 * gTerm ((3 : ℝ) / 4) 3 * gTerm ((3 : ℝ) / 4) 4 * gTerm ((3 : ℝ) / 4) 5 * gTerm ((3 : ℝ) / 4) 6 * gTerm ((3 : ℝ) / 4) 7 * gTerm ((3 : ℝ) / 4) 8 * gTerm ((3 : ℝ) / 4) 9) * (gTerm ((3 : ℝ) / 4) 10 * gTerm ((3 : ℝ) / 4) 11 * gTerm ((3 : ℝ) / 4) 12 * gTerm ((3 : ℝ) / 4) 13 * gTerm ((3 : ℝ) / 4) 14 * gTerm ((3 : ℝ) / 4) 15 * gTerm ((3 : ℝ) / 4) 16 * gTerm ((3 : ℝ) / 4) 17 * gTerm ((3 : ℝ) / 4) 18 * gTerm ((3 : ℝ) / 4) 19) := by
      repeat rw [Finset.prod_range_succ]
      simp only [Finset.range_zero, Finset.prod_empty, one_mul]; ring
    rw [hsplit]
    exact (mkC_mul_round gammaShift_e1_p1 gammaShift_e1_p2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((500001 : ℝ) / 500000)) (m₂ := ((500001 : ℝ) / 500000)) (d := ((33 : ℝ) / 100000000)) (x₃ := ((65407 : ℝ) / 125000)) (y₃ := ((426089 : ℝ) / 500000)) (r₃ := ((19 : ℝ) / 1000000)))
  have hg := (mkC_mul_round hp20 hu_tot (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000003 : ℝ) / 1000000)) (m₂ := ((999997 : ℝ) / 1000000)) (d := ((17 : ℝ) / 100000000)) (x₃ := ((482937 : ℝ) / 500000)) (y₃ := ((129503 : ℝ) / 500000)) (r₃ := ((14411 : ℝ) / 1000000)))
  exact (mkC_mul_round cpow_i_13pi hg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := ((999999 : ℝ) / 1000000)) (d := ((17 : ℝ) / 50000000)) (x₃ := ((995671 : ℝ) / 1000000)) (y₃ := (-(92927 : ℝ) / 1000000)) (r₃ := ((2883 : ℝ) / 200000)))

lemma Hq_ball :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    InBall ((5 : ℂ) * Xqe 13 0 a * Xqe 13 0 a + (6 : ℂ) * Xqe 13 1 a * Xqe 13 1 a) (mkC ((1500237 : ℝ) / 200000) ((906279 : ℝ) / 250000)) ((323249 : ℝ) / 1000000) := by
  intro a Xqe
  have hfive : InBall (5 : ℂ) (mkC 5 0) 0 := by simp [InBall, mkC]
  have hsix : InBall (6 : ℂ) (mkC 6 0) 0 := by simp [InBall, mkC]
  have hx0 : InBall (Xqe 13 0 a) (mkC ((812699 : ℝ) / 1000000) ((582677 : ℝ) / 1000000)) ((1849 : ℝ) / 125000) := Xqe_0_ball
  have hx1 : InBall (Xqe 13 1 a) (mkC ((995671 : ℝ) / 1000000) (-(92927 : ℝ) / 1000000)) ((2883 : ℝ) / 200000) := Xqe_1_ball
  have hx02 := (mkC_mul_round hx0 hx0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((999997 : ℝ) / 1000000)) (m₂ := ((999997 : ℝ) / 1000000)) (d := ((19 : ℝ) / 100000000)) (x₃ := ((320967 : ℝ) / 1000000)) (y₃ := ((473541 : ℝ) / 500000)) (r₃ := ((29803 : ℝ) / 1000000)))
  have hx12 := (mkC_mul_round hx1 hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((999999 : ℝ) / 1000000)) (m₂ := ((999999 : ℝ) / 1000000)) (d := ((27 : ℝ) / 50000000)) (x₃ := ((39309 : ℝ) / 40000)) (y₃ := (-(185049 : ℝ) / 1000000)) (r₃ := ((29039 : ℝ) / 1000000)))
  have h5 := (mkC_mul_round hfive hx02 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (5 : ℝ)) (m₂ := ((999993 : ℝ) / 1000000)) (d := (0 : ℝ)) (x₃ := ((320967 : ℝ) / 200000)) (y₃ := ((473541 : ℝ) / 100000)) (r₃ := ((29803 : ℝ) / 200000)))
  have h6 := (mkC_mul_round hsix hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (6 : ℝ)) (m₂ := ((249999 : ℝ) / 250000)) (d := (0 : ℝ)) (x₃ := ((117927 : ℝ) / 20000)) (y₃ := (-(555147 : ℝ) / 500000)) (r₃ := ((87117 : ℝ) / 500000)))
  have hsum := (mkC_add_round h5 h6 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((1500237 : ℝ) / 200000)) (y₃ := ((906279 : ℝ) / 250000)) (r₃ := ((323249 : ℝ) / 1000000)))
  rw [show (5 : ℂ) * Xqe 13 0 a * Xqe 13 0 a + (6 : ℂ) * Xqe 13 1 a * Xqe 13 1 a =
      (5 : ℂ) * (Xqe 13 0 a * Xqe 13 0 a) + (6 : ℂ) * (Xqe 13 1 a * Xqe 13 1 a) by ring]
  exact hsum

open Classical in
lemma regularMain_norm_ge :
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) => ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t + Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    335 ≤ ‖regularMain 13 a a s s‖ := by
  intro ζq Aq prim Me Xqe Hq invq Bq regularMain a s
  have hpf : (13 : ℕ).primeFactors = {13} := Nat.Prime.primeFactors (by norm_num)
  have hζq : ∀ z : ℂ, ζq 13 z = riemannZeta z * (1 - (13 : ℂ) ^ (-z)) := fun z => by
    simp [ζq, hpf]
  have hcard : (prim 13).card = 11 := prim13_card
  have hme0 : Me 13 0 = 5 := by simpa [Me, prim] using Me13_val 0 (Or.inl rfl)
  have hme1 : Me 13 1 = 6 := by simpa [Me, prim] using Me13_val 1 (Or.inr rfl)
  have has_ne1 : a + s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [a, s] at this
  have has2_ne1 : 1 - a + s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [a, s] at this
  have h1a : 1 - a = star a := by apply Complex.ext <;> (simp [a]; norm_num)
  have hst_s : star s = s := by apply Complex.ext <;> simp [s]
  have h2ab : 2 - a - a = star (a + a) := by rw [star_add, ← h1a]; ring
  have h1as : 1 - a + s = star (a + s) := by rw [star_add, hst_s, ← h1a]
  have hζ_2a : ζq 13 (2 - a - a) = star (ζq 13 (a + a)) := by
    rw [h2ab, hζq, hζq]; exact zetaq13_conj_eq (a + a) (by simp [a]) (by simp [a])
  have hζ_as : ζq 13 (1 - a + s) = star (ζq 13 (a + s)) := by
    rw [h1as, hζq, hζq]; exact zetaq13_conj_eq (a + s) (by simp [a, s]; norm_num) (by simp [a, s])
  have hζ_2s : star (ζq 13 (s + s)) = ζq 13 (s + s) := by
    have hss : s + s = ((513 / 512 : ℝ) : ℂ) := by dsimp [s]; push_cast; ring
    rw [hζq, hss]
    have him0 : (riemannZeta ((513 / 512 : ℝ) : ℂ)).im = 0 := zeta_2s_real_bounds.2.2
    have hzr : star (riemannZeta ((513 / 512 : ℝ) : ℂ)) = riemannZeta ((513 / 512 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp only [Complex.star_def, Complex.conj_im, him0, neg_zero]
    have h13r : star (1 - (13 : ℂ) ^ (-((513 / 512 : ℝ) : ℂ))) = 1 - (13 : ℂ) ^ (-((513 / 512 : ℝ) : ℂ)) := by
      have hre : (13 : ℂ) ^ (-((513 / 512 : ℝ) : ℂ)) = (((13 : ℝ) ^ (-(513 / 512 : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, show (13 : ℂ) = ((13 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num)]
      rw [hre]; apply Complex.ext <;> simp
    rw [star_mul, hzr, h13r, mul_comm]
  have hAq_conj : Aq 13 (1 - a) (1 - a) s s = star (Aq 13 a a s s) := by
    change ∏' p : ℕ, aqTerm (1 - a) (1 - a) s s p = star (∏' p : ℕ, aqTerm a a s s p)
    exact aqTerm_conj_eq
  let Z : ℂ := ζq 13 (a + a) * ζq 13 (s + s) / (ζq 13 (a + s) * ζq 13 (a + s)) * Aq 13 a a s s
  have hZ1 : ζq 13 (a + a) * Bq 13 a a s s = Z := by
    simp only [Bq, invq, has_ne1, ↓reduceIte, Z, div_eq_mul_inv, mul_inv]; ring
  have hZ2 : ζq 13 (2 - a - a) * Bq 13 (1 - a) (1 - a) s s = star Z := by
    simp only [Bq, invq, has2_ne1, ↓reduceIte, hζ_2a, hζ_as, hAq_conj, Z, div_eq_mul_inv, mul_inv, star_mul, star_inv₀, hζ_2s]; ring
  have hreg_eq : regularMain 13 a a s s = (11 : ℂ) * Z + Hq 13 a a * star Z := by
    dsimp [regularMain]; rw [hcard, mul_assoc ((11 : ℕ) : ℂ), hZ1, mul_assoc (Hq 13 a a), hZ2]; simp only [Nat.cast_ofNat]; rfl
  have hZ_ball : InBall Z (mkC ((5127001 : ℝ) / 1000000) ((35275159 : ℝ) / 500000)) ((1512993 : ℝ) / 500000) := by
    dsimp only [Z]; simp only [hζq]; exact Z_ball
  have hZstar : InBall (star Z) (mkC ((5127001 : ℝ) / 1000000) (-(35275159 : ℝ) / 500000)) ((1512993 : ℝ) / 500000) := by
    rw [neg_div, ← mkC_star]; exact InBall_star hZ_ball
  have hHq : InBall (Hq 13 a a) (mkC ((1500237 : ℝ) / 200000) ((906279 : ℝ) / 250000)) ((323249 : ℝ) / 1000000) := by
    dsimp [Hq]; rw [hme0, hme1]; simp only [Nat.cast_ofNat]; exact Hq_ball
  have heleven : InBall (11 : ℂ) (mkC 11 0) 0 := by simp [InBall, mkC]
  have ht1 := (mkC_mul_round heleven hZ_ball (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (11 : ℝ)) (m₂ := ((70736367 : ℝ) / 1000000)) (d := (0 : ℝ)) (x₃ := ((56397011 : ℝ) / 1000000)) (y₃ := ((388026749 : ℝ) / 500000)) (r₃ := ((16642923 : ℝ) / 500000)))
  have ht2 := (mkC_mul_round hHq hZstar (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((8331221 : ℝ) / 1000000)) (m₂ := ((70736367 : ℝ) / 1000000)) (d := ((3 : ℝ) / 6250000)) (x₃ := ((29421167 : ℝ) / 100000)) (y₃ := (-(255312507 : ℝ) / 500000)) (r₃ := ((24526883 : ℝ) / 500000)))
  have hreg_ball : InBall (regularMain 13 a a s s) (mkC ((350608681 : ℝ) / 1000000) ((66357121 : ℝ) / 250000)) ((20584903 : ℝ) / 250000) := by
    rw [hreg_eq]; exact (mkC_add_round ht1 ht2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((350608681 : ℝ) / 1000000)) (y₃ := ((66357121 : ℝ) / 250000)) (r₃ := ((20584903 : ℝ) / 250000)))
  exact le_mkC_norm (d := ((1099371 : ℝ) / 2500)) hreg_ball (by norm_num) (by norm_num) (by norm_num : (335 : ℝ) ≤ ((1099371 : ℝ) / 2500) - ((20584903 : ℝ) / 250000))

lemma final_norm_sub_bound (x y : ℂ) (hx : ‖x‖ ≤ 25) (hy : 335 ≤ ‖y‖) : 300 < ‖x - y‖ := by
  have h := norm_sub_norm_le y x
  rw [norm_sub_rev] at h
  linarith


end Conjectures.Goldbach.AlpogeQ13
