import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctTail
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part005

/-!
Comparison with the level-ten Green--Tao majorant. We keep the factor
independent of the primorial: the approximation to the squarefree harmonic
sum has a factor φ(W)/W, exactly the normalizer of the truncated prime weight.
-/

namespace GBDiag.Oct
open GreenTao Filter Finset

theorem H_large (w : ℕ) :
    ∀ᶠ m : ℕ in atTop, m ≤ m ^ 2 ∧ m ^ 2 ≤ H w m ∧ gtW w ≤ m ∧ 40 ≤ m := by
  filter_upwards [eventually_ge_atTop (gtW w), eventually_ge_atTop 40] with m hW hm
  refine ⟨Nat.le_self_pow (by decide) m, ?_, hW, hm⟩
  unfold H X
  apply (Nat.le_div_iff_mul_le (TZPS.primorial_pos w)).mpr
  calc
    _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ hW
    _ = m ^ 3 := (pow_succ _ _).symm
    _ ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

theorem eventually_H (w : ℕ) : Tendsto (H w) atTop atTop :=
  tendsto_atTop_mono' _ ((H_large w).mono fun _ h => h.1.trans h.2.1) tendsto_id

private theorem level_le_m {w P m : ℕ} (hm : 40 ≤ m) (hP : P ≤ 20 * H w m) :
    gtR 10 P ≤ m := by
  have hP' : P ≤ m ^ gtExpo 10 := by
    calc
      _ ≤ 20 * H w m := hP
      _ ≤ 20 * (2 * m ^ 5) := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ = 40 * m ^ 5 := by ring
      _ ≤ m * m ^ 5 := Nat.mul_le_mul_right _ hm
      _ = m ^ 6 := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hE : 0 < (gtExpo 10 : ℝ) := by norm_num [gtExpo]
  apply (Nat.cast_le (α := ℝ)).mp
  unfold gtR
  refine (Nat.floor_le (by positivity)).trans ?_
  calc
    _ ≤ ((m : ℝ) ^ (gtExpo 10 : ℕ)) ^ ((1:ℝ) / (gtExpo 10 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hP') (by positivity)
    _ = (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hE.ne', Real.rpow_one]

private theorem scale_log (w : ℕ) :
    ∀ᶠ P : ℕ in atTop, delta (gtW w) * (2 * Real.log P) ≤
      655360 * selbergG (gtW w) (gtR 10 P) := by
  have hW : 0 < gtW w := TZPS.primorial_pos w
  obtain ⟨C, _, hC⟩ := TZPS.sqfHarmonic_approx hW
  let d := delta (gtW w)
  have hd : 0 < d := div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_pos.mpr hW)
  let a : ℝ := 1 / (gtExpo 10 : ℝ)
  have ha : 0 < a := by norm_num [a, gtExpo]
  have ha' : a < 1 := by norm_num [a, gtExpo]
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [PrimeHalfGap.PrimeCube.level_bounds ha ha',
    hlog.eventually_ge_atTop (2 * (C + d * Real.log 2) / (d * a))] with P hlevel hP
  obtain ⟨hr, _, hrlog⟩ := hlevel
  have hmass : -C ≤ selbergG (gtW w) (gtR 10 P) - d * Real.log (gtR 10 P : ℝ) :=
    (abs_le.mp (hC _ hr)).1
  have he : 2 * (C + d * Real.log 2) ≤ Real.log P * (d * a) :=
    (div_le_iff₀ (mul_pos hd ha)).mp hP
  have hlog' : d * (a * Real.log P) ≤ d * (Real.log 2 + Real.log (gtR 10 P : ℝ)) :=
    mul_le_mul_of_nonneg_left hrlog hd.le
  have ha1 : a = 1 / 163840 := by norm_num [a, gtExpo]
  rw [ha1] at hlog' he
  change d * _ ≤ _
  linarith only [hmass, hlog', he]

private theorem dominate_prime {w P b m : ℕ} [NeZero P] (x : ZMod P)
    (hW : gtW w ≤ P) (hb : b < gtW w) (hr : gtR 10 P ≤ m)
    (hlog : delta (gtW w) * (2 * Real.log P) ≤ 655360 * selbergG (gtW w) (gtR 10 P)) :
    |delta (gtW w) * truncTheta m (gtW w * x.val + b)| ≤ 655360 * gtNu 10 w P b x := by
  let n := gtW w * x.val + b
  have hν : 0 ≤ gtNu 10 w P b x := selbergNu_nonneg _ _ _ _
  have hd : 0 ≤ delta (gtW w) := by unfold delta; positivity
  change |delta (gtW w) * truncTheta m n| ≤ _
  unfold truncTheta theta
  split_ifs with h hp
  · have hn : (n : ℝ) ≤ (P : ℝ) ^ 2 := by
      have hsq : n ≤ P ^ 2 :=
        (progression_bound hb x).trans ((Nat.mul_le_mul_right _ hW).trans_eq (sq P).symm)
      exact_mod_cast hsq
    have hpn : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hp.one_lt.le
    have hle := Real.log_le_log (zero_lt_one.trans_le hpn) hn
    rw [Real.log_pow, Nat.cast_ofNat] at hle
    rw [abs_of_nonneg (mul_nonneg hd (Real.log_nonneg hpn)), gtNu,
      selbergNu_of_prime _ _ _ _ hp (hr.trans_lt h)]
    exact (mul_le_mul_of_nonneg_left hle hd).trans hlog
  all_goals rw [mul_zero, abs_zero]; positivity

theorem dominate (w : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (P : ℕ) [NeZero P], 10 * H w m < P → P ≤ 20 * H w m →
      ∀ b ∈ unitsOf (gtW w), ∀ x : ZMod P, |bal w b m (x.val : ℤ)| ≤
        1310720 * ((gtNu 10 w P b x + 1) / 2) := by
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.1 (scale_log w)
  filter_upwards [H_large w, (eventually_H w).eventually_ge_atTop P₀] with m hm hlarge
  intro P _ hlo hhi b hb x
  have hν : 0 ≤ gtNu 10 w P b x := selbergNu_nonneg _ _ _ _
  unfold bal
  split
  · rw [Int.toNat_natCast]
    have hW := hm.2.2.1.trans (hm.1.trans hm.2.1)
    have hprime := dominate_prime x (by omega : gtW w ≤ P)
      (mem_range.mp (mem_filter.mp hb).1) (level_le_m hm.2.2.2 hhi) (hP₀ P (by omega))
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    linarith only [hprime]
  · rw [abs_zero]
    positivity

end GBDiag.Oct
