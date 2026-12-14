import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part005

/-!
Pointwise prime lower bounds for the Selberg majorant and upper bounds for the
truncated W-tricked prime weight at level six.

Uses `GreenTao.selbergNu_of_prime` and `GreenTao.selbergG_nonneg` from the contributors of
`Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights`,
`TZPS.sqfHarmonic_approx` from the contributors of
`Conjectures.Goldbach.R32TaoZieglerPartialSumsets.HarmonicSquarefree`, and
`PrimeHalfGap.PrimeCube.level_bounds` from the contributors of
`Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part005`; the level-comparison step
follows `PrimeHalfGap.Dispersion.RowForms.row_log_mass` by the contributors of
`Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part033`.
-/

namespace GBDiag

open Finset GreenTao Filter

private theorem delta_log_le_selbergG (w : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop,
      1 ≤ level m ∧ 4 * level m < m ∧
        delta (gtW w) * Real.log (m : ℝ) ≤ 12288 * selbergG (gtW w) (level m) := by
  have hW : 0 < gtW w := TZPS.primorial_pos w
  obtain ⟨C, _, hC⟩ := TZPS.sqfHarmonic_approx hW
  let d := delta (gtW w)
  have hd : 0 < d :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_pos.mpr hW)
  let a : ℝ := 1 / (gtExpo 6 : ℝ)
  have ha : 0 < a := by norm_num [a, gtExpo]
  have ha' : a < 1 := by norm_num [a, gtExpo]
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [PrimeHalfGap.PrimeCube.level_bounds ha ha',
    hlog.eventually_ge_atTop (2 * (C + d * Real.log 2) / (d * a))] with m hlevel hm
  obtain ⟨hr, h4, hrlog⟩ := hlevel
  refine ⟨hr, h4, ?_⟩
  have hmass : -C ≤ selbergG (gtW w) (level m) - d * Real.log (level m : ℝ) :=
    (abs_le.mp (hC _ hr)).1
  have he : 2 * (C + d * Real.log 2) ≤ Real.log (m : ℝ) * (d * a) :=
    (div_le_iff₀ (mul_pos hd ha)).mp hm
  have hlog' : d * (a * Real.log (m : ℝ)) ≤ d * (Real.log 2 + Real.log (level m : ℝ)) :=
    mul_le_mul_of_nonneg_left hrlog hd.le
  have ha1 : a = 1 / 6144 := by norm_num [a, gtExpo]
  rw [ha1] at hlog' he
  change d * Real.log (m : ℝ) ≤ 12288 * selbergG (gtW w) (level m)
  linarith only [hmass, hlog', he]

private theorem truncTheta_nonneg (m n : ℕ) : 0 ≤ truncTheta m n := by
  unfold truncTheta theta
  split_ifs
  · exact Real.log_natCast_nonneg n
  all_goals exact le_rfl

private theorem truncTheta_le_six_log {w m b : ℕ} {x : ℤ}
    (hm : 3 ≤ m) (hW : gtW w ≤ m) (hb : b ∈ unitsOf (gtW w)) (hx : x ∈ seg (H w m)) :
    truncTheta m (gtW w * x.toNat + b) ≤ 6 * Real.log (m : ℝ) := by
  have hxIcc := mem_Icc.mp hx
  have hxle : x.toNat ≤ H w m := by omega
  have hblt : b < gtW w := mem_range.mp (mem_filter.mp hb).1
  have hnle : gtW w * x.toNat + b ≤ m ^ 6 := by
    have h1 : gtW w * x.toNat ≤ 2 * m ^ 5 :=
      (Nat.mul_le_mul_left _ hxle).trans (Nat.mul_div_le (2 * X m) (gtW w))
    have h2 : m ≤ m ^ 5 := Nat.le_self_pow (by decide) m
    have h3 : 3 * m ^ 5 ≤ m ^ 6 :=
      (Nat.mul_le_mul_right (m ^ 5) hm).trans_eq (pow_succ' m 5).symm
    omega
  unfold truncTheta theta
  split_ifs with _ hp
  · have hn_pos : (0 : ℝ) < ((gtW w * x.toNat + b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hp.pos
    have hle : ((gtW w * x.toNat + b : ℕ) : ℝ) ≤ (m : ℝ) ^ 6 := by
      exact_mod_cast hnle
    simpa [Real.log_pow] using Real.log_le_log hn_pos hle
  all_goals
    have hmlog : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
    linarith

theorem nu_prime_lower (w₀ : ℕ) : ∀ᶠ m : ℕ in Filter.atTop, ∀ r ∈ primeMods m,
    delta (gtW w₀) * Real.log (m : ℝ) ≤ 10 ^ 8 * nu (gtW w₀) (level m) (r : ℤ) := by
  filter_upwards [delta_log_le_selbergG w₀, eventually_ge_atTop (1 : ℕ)] with m hm hm1 r hr
  obtain ⟨_, h4, hG⟩ := hm
  obtain ⟨hIoc, hrp⟩ := mem_filter.mp hr
  have hRlt : R m < r := (mem_Ioc.mp hIoc).1
  have hmlt : m ≤ R m := by
    unfold R
    exact Nat.le_self_pow (by decide) m
  have hZlt : level m < r := by omega
  have hnu : nu (gtW w₀) (level m) (r : ℤ) = selbergG (gtW w₀) (level m) := by
    have hprime : (gtW w₀ * 0 + r).Prime := by simpa using hrp
    have hlt : level m < gtW w₀ * 0 + r := by simpa using hZlt
    have h := selbergNu_of_prime (gtW w₀) (level m) r 0 hprime hlt
    simpa [nu, selbergNu] using h
  rw [hnu]
  have hGnn : 0 ≤ selbergG (gtW w₀) (level m) := selbergG_nonneg _ _
  linarith only [hG, hGnn]

theorem bal_log (w : ℕ) : ∀ᶠ m : ℕ in Filter.atTop, ∀ b ∈ unitsOf (gtW w),
    ∀ x, |bal w b m x| ≤ 100 * Real.log (m : ℝ) := by
  filter_upwards [eventually_ge_atTop (max 3 (gtW w))] with m hm b hb x
  have hm3 : 3 ≤ m := (le_max_left _ _).trans hm
  have hW : gtW w ≤ m := (le_max_right _ _).trans hm
  have hlog1 : (1 : ℝ) ≤ 100 * Real.log (m : ℝ) := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hlog2 : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) h2
    linarith [Real.log_two_gt_d9]
  unfold bal
  split_ifs with hx
  · have hd0 : 0 ≤ delta (gtW w) := by unfold delta; positivity
    have hd1 : delta (gtW w) ≤ 1 := by
      unfold delta
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le (gtW w)) (Nat.cast_nonneg _)
    have ht0 : 0 ≤ truncTheta m (gtW w * x.toNat + b) := truncTheta_nonneg _ _
    have ht6 : truncTheta m (gtW w * x.toNat + b) ≤ 6 * Real.log (m : ℝ) :=
      truncTheta_le_six_log hm3 hW hb hx
    have hprod0 : 0 ≤ delta (gtW w) * truncTheta m (gtW w * x.toNat + b) := mul_nonneg hd0 ht0
    have hprod6 : delta (gtW w) * truncTheta m (gtW w * x.toNat + b) ≤ 6 * Real.log (m : ℝ) :=
      calc
        delta (gtW w) * truncTheta m (gtW w * x.toNat + b)
            ≤ 1 * truncTheta m (gtW w * x.toNat + b) := mul_le_mul_of_nonneg_right hd1 ht0
        _ = truncTheta m (gtW w * x.toNat + b) := one_mul _
        _ ≤ 6 * Real.log (m : ℝ) := ht6
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_zero]
    linarith

theorem gt_bal_le_selberg : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ b ∈ unitsOf (gtW w), ∀ x ∈ seg (H w m),
    delta (gtW w) * truncTheta m (gtW w * x.toNat + b) ≤ C * selbergG (gtW w) (level m) := by
  refine ⟨73728, by norm_num, Filter.Eventually.of_forall fun w => ?_⟩
  filter_upwards [delta_log_le_selbergG w, eventually_ge_atTop (max 3 (gtW w))] with m hm hmW b hb x hx
  have hm3 : 3 ≤ m := (le_max_left _ _).trans hmW
  have hW : gtW w ≤ m := (le_max_right _ _).trans hmW
  have hd0 : 0 ≤ delta (gtW w) := by unfold delta; positivity
  have ht6 : truncTheta m (gtW w * x.toNat + b) ≤ 6 * Real.log (m : ℝ) :=
    truncTheta_le_six_log hm3 hW hb hx
  have hG : delta (gtW w) * Real.log (m : ℝ) ≤ 12288 * selbergG (gtW w) (level m) := hm.2.2
  calc
    delta (gtW w) * truncTheta m (gtW w * x.toNat + b)
        ≤ delta (gtW w) * (6 * Real.log (m : ℝ)) := mul_le_mul_of_nonneg_left ht6 hd0
    _ = 6 * (delta (gtW w) * Real.log (m : ℝ)) := by ring
    _ ≤ 6 * (12288 * selbergG (gtW w) (level m)) := mul_le_mul_of_nonneg_left hG (by norm_num)
    _ = 73728 * selbergG (gtW w) (level m) := by ring

end GBDiag
