import Mathlib
import Conjectures.TriangleLogSaving.D02aV2

/- Take U=Y^4 comparable to R. The exponentially damped, two-sided
   zero sum has mass O(U log U), and has squared L² norm O(U log² U)
   on the interval [-log Y,log Y]. At low frequencies use unit cells;
   at higher frequencies use the smoothed explicit formula and the
   squared L² norm of the individual von Mangoldt peaks.

   For L = min(log X,log Y), the integral of the fourth power at t-s
   over [0,L]² gives a positive kernel on every ordered quadruple.
   Near-resonant terms contribute at least L²/4 apiece before weights,
   whereas the upper bound costs only L times the one-dimensional
   integral. This is the source of the factor 1/L. -/

section
noncomputable section
namespace ZFour
open ArithmeticFunction Finset TriSD3Proof

lemma mang_fold (k : ℕ) :
    (∑ n ∈ Ico 1 (2^k), vonMangoldt n / (n:ℝ)) ≤ 24*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : Ico ((2:ℕ)^k) (2^(k+1)) ⊆ Icc 1 ⌊3*((2:ℝ)^k)⌋₊ := by
      intro n hn
      obtain ⟨hl,hu⟩ := mem_Ico.mp hn
      rw [pow_succ] at hu
      exact mem_Icc.mpr ⟨(Nat.one_le_two_pow (n:=k)).trans hl,
        Nat.le_floor (by exact_mod_cast (show n ≤ 3*2^k by omega))⟩
    have h₁ : (∑ n ∈ Ico (2^k) (2^(k+1)), vonMangoldt n) ≤ 24*((2:ℝ)^k) :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans
        (dens_psi (by positivity))
    have h₂ : (∑ n ∈ Ico (2^k) (2^(k+1)), vonMangoldt n / (n:ℝ)) ≤ 24 := by
      calc
        _ ≤ ∑ n ∈ Ico (2^k) (2^(k+1)), vonMangoldt n / (2:ℝ)^k := by
          apply sum_le_sum
          intro n hn
          exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity)
            (by exact_mod_cast (mem_Ico.mp hn).1)
        _ ≤ _ := by
          rw [← sum_div, div_le_iff₀ (by positivity)]
          exact h₁
    rw [← sum_Ico_consecutive _ (Nat.one_le_two_pow (n:=k))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)), Nat.cast_succ]
    linarith

theorem mangoldt : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    (∑ n ∈ Finset.Icc 1 ⌊3*(X:ℝ)⌋₊, ArithmeticFunction.vonMangoldt n ^ 2 / (n:ℝ)) ≤
      C*Real.log X^2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨144 / Real.log 2,by positivity,?_⟩
  intro X hx
  have hx' : 3 ≤ (X:ℝ) := by exact_mod_cast hx
  have hxp : 0 < Real.log X := Real.log_pos (by linarith)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by linarith : (1:ℝ) ≤ 3*X) (by norm_num : (1:ℝ)<2)
  have hlog : Real.log (3*X) ≤ 2*Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num) hx']
  have hκ : (↑(k+1:ℕ) : ℝ) * Real.log 2 ≤ 3*Real.log X := by
    have h := Real.log_le_log (by positivity) hk
    rw [Real.log_pow] at h
    rw [Nat.cast_succ]
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ X by linarith)]
  have hsub : Icc 1 ⌊3*(X:ℝ)⌋₊ ⊆ Ico 1 (2^(k+1)) := by
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    have hu : (n:ℝ) ≤ 3*X := (Nat.le_floor_iff (by positivity)).mp hn₂
    exact mem_Ico.mpr ⟨hn₁,by exact_mod_cast hu.trans_lt hk'⟩
  have hp : (∑ n ∈ Icc 1 ⌊3*(X:ℝ)⌋₊, vonMangoldt n / (n:ℝ)) ≤ 24*↑(k+1:ℕ) :=
    (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))).trans (mang_fold (k+1))
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊3*(X:ℝ)⌋₊, 2*Real.log X * (vonMangoldt n / (n:ℝ)) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
      have hu : (n:ℝ) ≤ 3*X := (Nat.le_floor_iff (by positivity)).mp hn₂
      have hΛ : vonMangoldt n ≤ 2*Real.log X := vonMangoldt_le_log.trans
        ((Real.log_le_log (by positivity) hu).trans hlog)
      rw [sq,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ vonMangoldt_nonneg)
        (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*Real.log X)).trans ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ hl]
      linarith [mul_le_mul_of_nonneg_left hκ hxp.le]

end ZFour
end
end

section
noncomputable section
namespace ZFour
open ArithmeticFunction TriSD3Proof MeasureTheory
open Finset hiding dens

private def peaks (U x : ℝ) (n : ℕ) : ℝ := vonMangoldt n * dens_cauchy U n x
private def mass (U x : ℝ) (n : ℕ) : ℝ := (vonMangoldt n ^ 2 / (n:ℝ)) * dens_cauchy U n x
private def pool (X : ℝ) := Finset.Icc 1 ⌊3*X⌋₊
private def near (X x : ℝ) := (pool X).filter (fun n : ℕ => |x - n| < 1/2)

private lemma mild {U n x : ℝ} (hU : 0 < U) (hn : 0 < n) (hfar : 1/2 ≤ |x - n|) :
    dens_cauchy U n x ≤ 324 * n / U := by
  let y := U / (3 * n)
  have hy : 0 < y := by unfold y; positivity
  have hd : 1/4 ≤ (x - n)^2 := by
    have hp := pow_le_pow_left₀ (by norm_num) hfar 2
    rw [sq_abs] at hp
    linarith
  have hw : y / (1 + (y*(x-n))^2) ≤ 4/y := by
    rw [div_le_div_iff₀ (by positivity) hy, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg y)]
  calc
    _ ≤ 27 * (4/y) := mul_le_mul_of_nonneg_left hw (by norm_num)
    _ = _ := by unfold y; field_simp; ring

private lemma mass_nonneg {U : ℝ} (hu : 0 < U) (x : ℝ) {n : ℕ} (hn : 0 < n) :
    0 ≤ mass U x n :=
  mul_nonneg (by positivity) (dens_cauchy_nonneg hu (by exact_mod_cast hn) x)

private lemma peak_sq {U : ℝ} (hu : 0 < U) (x : ℝ) {n : ℕ} (hn : 0 < n) :
    (peaks U x n)^2 ≤ 9 * U * mass U x n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : dens_cauchy U n x ≤ 9*U/n := by
    let y := U / (3 * (n:ℝ))
    have hy : 0 < y := by unfold y; positivity
    calc
      _ ≤ 27*y := mul_le_mul_of_nonneg_left
        (div_le_self hy.le (by linarith [sq_nonneg (y*(x-n))])) (by norm_num)
      _ = _ := by unfold y; ring
  have hm := dens_cauchy_nonneg hu hp x
  unfold peaks mass
  rw [mul_pow,sq (dens_cauchy U n x)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hm)
    (sq_nonneg (vonMangoldt n))).trans_eq
  ring

private lemma near_unique {X x : ℝ} {a b : ℕ}
    (ha : a ∈ near X x) (hb : b ∈ near X x) : a = b := by
  have hl := abs_lt.mp (mem_filter.mp ha).2
  have hr := abs_lt.mp (mem_filter.mp hb).2
  have h1 : (a : ℝ) < (b:ℝ) + 1 := by linarith
  have h2 : (b : ℝ) < (a:ℝ) + 1 := by linarith
  have p : a < b+1 := by exact_mod_cast h1
  have q : b < a+1 := by exact_mod_cast h2
  omega

private lemma near_sq {U : ℝ} (hu : 0 < U) (X x : ℝ) :
    (∑ n ∈ near X x, peaks U x n)^2 ≤ 9*U*(∑ n ∈ pool X, mass U x n) := by
  have hpo : ∀ n ∈ pool X, 0 ≤ mass U x n :=
    fun n hn => mass_nonneg hu x (mem_Icc.mp hn).1
  by_cases h : (near X x).Nonempty
  · obtain ⟨n,hn⟩ := h
    have hn' := (mem_filter.mp hn).1
    rw [sum_eq_single_of_mem n hn (fun j hj hne => (hne (near_unique hj hn)).elim)]
    exact (peak_sq hu x (mem_Icc.mp hn').1).trans
      (mul_le_mul_of_nonneg_left (single_le_sum hpo hn') (by positivity))
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty,zero_pow (by norm_num : 2 ≠ (0:ℕ))]
  exact mul_nonneg (by positivity) (sum_nonneg hpo)

private lemma far_sum {X : ℝ} (hx : 3 ≤ X) (x : ℝ) :
    (∑ n ∈ (pool X).filter (fun n : ℕ => ¬ |x - n| < 1/2), peaks (X^4) x n) ≤ 23328 := by
  have hx0 : 0 < X := by linarith
  have hv := dens_psi hx0.le
  calc
    _ ≤ ∑ n ∈ (pool X).filter (fun n : ℕ => ¬ |x - n| < 1/2),
          vonMangoldt n * (972*X/X^4) := by
      refine sum_le_sum fun n h => ?_
      obtain ⟨hn,hs⟩ := mem_filter.mp h
      have h1 : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      have h2 : (n:ℝ) ≤ 3*X :=
        le_trans (Nat.cast_le.mpr (mem_Icc.mp hn).2) (Nat.floor_le (by positivity))
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      apply (mild (by positivity : 0 < X^4) h1 (le_of_not_gt hs)).trans
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ ∑ n ∈ pool X, vonMangoldt n * (972*X/X^4) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => mul_nonneg vonMangoldt_nonneg (by positivity))
    _ ≤ 24*X * (972*X/X^4) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hv (by positivity)
    _ = 23328 / X^2 := by field_simp; ring
    _ ≤ 23328 := div_le_self (by norm_num) (by nlinarith)

private lemma density_pt {X C : ℝ} (hx : 3 ≤ X) (hc : |bg (X^4)| ≤ C)
    (N : ℕ) {x : ℝ} (h : x ∈ Set.Ioc 2 X) :
    (dens (X^4) N x)^2 ≤ (2*C^2+4*23328^2) +
      36*X^4*(∑ n ∈ pool X, mass (X^4) x n) := by
  have hx0 : 0 < X := by linarith
  have hU : 0 < X^4 := by positivity
  let a := ∑ n ∈ near X x, peaks (X^4) x n
  have hs : |densN (X^4) N x| ≤ a + 23328 := by
    rw [← Real.norm_eq_abs]
    apply (dens_maj hU N (by linarith [h.1] : 0 < x) h.2).trans
    change (∑ n ∈ pool X, peaks (X^4) x n) ≤ a + 23328
    rw [← sum_filter_add_sum_filter_not (pool X) (fun n : ℕ => |x-n|<1/2)]
    exact add_le_add_right (far_sum hx x) a
  have hu : |densN (X^4) N x|^2 ≤ (a+23328)^2 :=
    pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hu hb
  have hz : a^2 ≤ 9*X^4*(∑ n ∈ pool X, mass (X^4) x n) := near_sq hU X x
  unfold dens
  nlinarith only [hu,hb,hz,sq_nonneg (a-23328),sq_nonneg (densN (X^4) N x + bg (X^4))]

theorem density_square : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    let U := (X:ℝ)^4
    IntegrableOn (fun x : ℝ => (dens U (2*X) x)^2) (Set.Ioc 2 X) ∧
    (∫ x in Set.Ioc (2:ℝ) X, (dens U (2*X) x)^2) ≤ C*U*Real.log X^2 := by
  obtain ⟨A,ha,hm⟩ := mangoldt
  obtain ⟨D,hd,hbg⟩ := bg_bound
  let B := 2*D^2+4*23328^2
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B + 36*108*A, by positivity,?_⟩
  intro X hX U
  let I := Set.Ioc (2:ℝ) (X:ℝ)
  let f := fun x : ℝ => ∑ n ∈ pool X, mass U x n
  have hx : 3 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx0 : 0 < (X:ℝ) := by linarith
  have hx1 : 1 ≤ (X:ℝ) := by linarith
  have hU : 1 ≤ U := one_le_pow₀ hx1
  have hu0 : 0 < U := by linarith
  have hi (n : ℕ) (_ : n ∈ pool X) :
      Integrable (fun x => mass U x n) (volume.restrict I) :=
    (dens_cauchy_cont U n).integrableOn_Ioc.const_mul _
  have hf : IntegrableOn f I := integrable_finsetSum _ hi
  have hfi : (∫ x in I, f x) ≤ 108 * (A * Real.log X ^ 2) := by
    unfold f
    rw [integral_finsetSum _ hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm X hX) (by norm_num))
    rw [Finset.mul_sum]
    refine sum_le_sum (fun n _ => ?_)
    unfold mass
    rw [integral_const_mul,mul_comm (108:ℝ)]
    exact mul_le_mul_of_nonneg_left (dens_cauchy_int _ _ (by linarith)) (by positivity)
  have hb' : IntegrableOn (fun _ => B) I := continuous_const.integrableOn_Ioc
  have hg : IntegrableOn (fun x => B + 36*U*f x) I := hb'.add (hf.const_mul (36*U))
  have hpt : ∀ x ∈ I, (dens U (2*X) x)^2 ≤ B + 36*U*f x :=
    fun _ h => density_pt hx (hbg U hU) _ h
  have hgi : IntegrableOn (fun x => dens U (2*X) x ^ 2) I := by
    refine hg.mono' ?_ ?_
    · have hdens : Measurable (dens U (2*X)) :=
        (densN_meas U (2*X)).sub measurable_const
      exact (hdens.pow_const 2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with x h
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hpt x h
  refine ⟨hgi, (setIntegral_mono_on hgi hg measurableSet_Ioc hpt).trans ?_⟩
  have hl : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hscale : (X:ℝ)-2 ≤ U*Real.log X^2 := by
    have h1 : (X:ℝ) ≤ U := by
      unfold U
      simpa using pow_le_pow_right₀ hx1 (by norm_num : (1:ℕ) ≤ 4)
    exact (show (X:ℝ)-2 ≤ U by linarith).trans (le_mul_of_one_le_right hu0.le (one_le_pow₀ hl))
  rw [integral_add hb' (hf.const_mul _),setIntegral_const,integral_const_mul,
    Real.volume_real_Ioc_of_le (by linarith : 2 ≤ (X:ℝ)),smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right hscale hb.le)
    (mul_le_mul_of_nonneg_left hfi (by positivity : 0 ≤ 36*U))).trans_eq (by ring)

end ZFour
end
end

section
noncomputable section
namespace ZFour
open TriSD3Proof StripGrid MeasureTheory

private lemma high_identity (U : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖comb (alpha U) (Real.log u)‖^2 * u⁻¹ = ‖TriSD3Proof.Z U u‖ ^ 2 := by
  have hc : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have he : TriSD3Proof.Z U u = liftWave (alpha U) u / (u:ℂ) := by
    unfold TriSD3Proof.Z liftWave
    rw [← tsum_div_const]
    apply tsum_congr
    intro y
    rw [Complex.cpow_sub _ _ hc,Complex.cpow_one,mul_div_assoc]
  rw [he,lift_eq hu,norm_div,norm_mul,div_pow,mul_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,Real.sq_sqrt hu.le]
  field_simp

private lemma high_pt {A : ℝ} (ha : 0 < A) {X : ℕ} (hx : 3 ≤ X)
    {t : ℝ} (ht : t ∈ Set.Ioc 2 (X:ℝ))
    (h : ‖(dens ((X:ℝ)^4) (2*X) t:ℂ) + TriSD3Proof.Z ((X:ℝ)^4) t‖ ≤
      A * (t/(X:ℝ)^4 + 1/t^2)) :
    ‖comb (alpha ((X:ℝ)^4)) (Real.log t)‖^2 * t⁻¹ ≤
    8*A^2 + 2*dens ((X:ℝ)^4) (2*X) t ^ 2 := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hx4 : (X:ℝ) ≤ (X:ℝ)^4 := by
    simpa using pow_le_pow_right₀ hx1 (by norm_num : (1:ℕ) ≤ 4)
  have ht4 : t / (X:ℝ)^4 ≤ 1 := (div_le_one (by positivity)).mpr (ht.2.trans hx4)
  have hti : 1/t^2 ≤ 1 := div_le_self (by norm_num) (by nlinarith [ht.1])
  let z := TriSD3Proof.Z ((X:ℝ)^4) t
  let d := dens ((X:ℝ)^4) (2*X) t
  have hn : ‖z‖ ≤ 2*A+|d| := by
    have hu : ‖(d:ℂ)+z‖ ≤ 2*A :=
      h.trans (by nlinarith)
    have hq := norm_sub_le ((d:ℂ)+z) (d:ℂ)
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs] at hq
    exact hq.trans (add_le_add_left hu _)
  rw [high_identity _ ht0]
  change ‖z‖ ^ 2 ≤ 8*A^2 + 2*d^2
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  nlinarith [sq_nonneg (2*A-|d|),sq_abs d]

theorem wave_high (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    let U := (X:ℝ)^4
    (∫ t in Real.log 2..Real.log X, ‖comb (alpha U) t‖^2) ≤ C * U * Real.log (2*U)^2 := by
  obtain ⟨A,ha,hp⟩ := point_approx hRH
  obtain ⟨B,hb,hd⟩ := density_square
  refine ⟨8*A^2+2*B,by positivity,?_⟩
  intro X hx U
  have hx3 : 3 ≤ (X:ℝ) := by exact_mod_cast hx
  have hx2 : 2 ≤ (X:ℝ) := by linarith
  have hx1 : 1 ≤ (X:ℝ) := by linarith
  have hx0 : 0 < (X:ℝ) := by linarith
  have hU : 1 ≤ U := one_le_pow₀ hx1
  have hxu : (X:ℝ) ≤ U := by
    unfold U
    simpa using pow_le_pow_right₀ hx1 (by norm_num : (1:ℕ) ≤ 4)
  have hl : 1 ≤ Real.log (X:ℝ) := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hlo := Real.log_le_log hx0 (show (X:ℝ) ≤ 2*U by linarith)
  let f := fun t => ‖comb (alpha U) t‖ ^ 2
  have hf : Continuous f := (comb_cont (alpha_summable hU)).norm.pow 2
  have hn (u : ℝ) (hu : u ∈ Set.uIcc 2 (X:ℝ)) : u ≠ 0 := by
    rw [Set.uIcc_of_le hx2] at hu
    linarith [hu.1]
  have hi : ContinuousOn (fun u => u⁻¹) (Set.uIcc 2 (X:ℝ)) := continuousOn_id.inv₀ hn
  have hm := intervalIntegral.integral_comp_mul_deriv
    (fun u hu => Real.hasDerivAt_log (hn u hu)) hi hf
  have hk : ContinuousOn (fun t => (f ∘ Real.log) t * t⁻¹) (Set.uIcc 2 (X:ℝ)) :=
    (hf.comp_continuousOn (Real.continuousOn_log.mono (fun u hu => hn u hu))).mul hi
  obtain ⟨hdi,hdb⟩ := hd X hx
  have hca : IntegrableOn (fun _ => 8*A^2) (Set.Ioc (2:ℝ) X) := continuous_const.integrableOn_Ioc
  change (∫ t in Real.log 2..Real.log (X:ℝ), f t) ≤ _
  rw [← hm,intervalIntegral.integral_of_le hx2]
  calc
    _ ≤ ∫ t in Set.Ioc (2:ℝ) X, 8*A^2 + 2*dens U (2*X) t^2 := by
      apply setIntegral_mono_on hk.intervalIntegrable.1 (hca.add (hdi.const_mul 2)) measurableSet_Ioc
      intro t ht
      apply high_pt ha hx ht
      exact hp X (2*X) t hx ht.1.le (by push_cast; linarith [ht.2])
    _ ≤ U * Real.log X^2 * (8*A^2) + 2*(B * U * Real.log X ^ 2) := by
      rw [integral_add hca (hdi.const_mul _),integral_const_mul (2:ℝ),setIntegral_const,
        Real.volume_real_Ioc_of_le hx2,smul_eq_mul]
      have hsc : (X:ℝ)-2 ≤ U*Real.log X^2 :=
        (show (X:ℝ)-2 ≤ U by linarith).trans
          (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hl))
      exact add_le_add (mul_le_mul_of_nonneg_right hsc (show 0 ≤ 8*A^2 by positivity))
        (mul_le_mul_of_nonneg_left hdb (show (0:ℝ) ≤ 2 by norm_num))
    _ = (8*A^2+2*B)*U*Real.log X^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlo 2)
      (by have : 0 < U := by linarith
          positivity)

end ZFour
end
end

section
noncomputable section
namespace ZFour
open Finset TriSD3Local TriSD3Proof StripGrid

lemma log_high {U : ℝ} (hu : 2 ≤ U) : 1 ≤ Real.log (2*U) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma damp_log {U : ℝ} (hu : 2 ≤ U) (n : ℕ) :
    Real.log ((n:ℝ)+2)*Real.exp (-(n:ℝ)/U) ≤
      Real.log (2*U)*Real.exp (-(n:ℝ)/(2*U)) := by
  have hp : 0 < U := by linarith
  let v := (n:ℝ)/(2*U)
  have hv : 0 ≤ v := by unfold v; positivity
  have hs : Real.log ((n:ℝ)+2) ≤ Real.log (2*U) + v := by
    have hd := Real.log_le_sub_one_of_pos
      (by positivity : 0 < ((n:ℝ)+2)/(2*U))
    rw [Real.log_div (by positivity) (by positivity)] at hd
    have hA : ((n:ℝ)+2)/(2*U) ≤ 1 + v := by
      unfold v
      rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
      linarith
    linarith
  have ht : Real.log ((n:ℝ)+2) ≤ Real.log (2*U) * Real.exp v := by
    have hl := log_high hu
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp v)
      (show 0 ≤ Real.log (2*U) by linarith))
    nlinarith
  apply (mul_le_mul_of_nonneg_right ht (Real.exp_pos (-(n:ℝ)/U)).le).trans_eq
  rw [mul_assoc,← Real.exp_add]
  congr 2
  unfold v
  ring

def CM := 2600 + 4 * (∑' y : ℝ, wt y/(1+|y|)^2)

lemma CM_ge : 2600 ≤ CM := by
  unfold CM
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (tsum_nonneg (fun y => div_nonneg (wt_nonneg y) (by positivity))))

lemma CM_pos : 0 < CM := by linarith [CM_ge]

lemma zero_bin (T : Finset ℝ) (h : ∀ y ∈ T, |y| < 1) :
    ∑ y ∈ T, wt y ≤ CM := by
  have hs := weight_square.sum_le_tsum T (fun y _ => div_nonneg (wt_nonneg y) (by positivity))
  have hh : (∑ y ∈ T, wt y) ≤ 4 * ∑ y ∈ T, wt y/(1+|y|)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm 4]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [abs_nonneg y,h y hy] : (1+|y|)^2 ≤ 4) (wt_nonneg y)
  unfold CM
  linarith

lemma bin_alpha (T : Finset ℝ) {U : ℝ} (hu : 2 ≤ U) (n : ℕ) :
    block T (alpha U) n ≤ CM * Real.log (2*U) * Real.exp (-(n:ℝ)/(2*U)) := by
  have hp : 0 < U := by linarith
  let S := T.filter (fun y => cell y = n)
  have hs (y : ℝ) (hy : y ∈ S) : (n:ℝ) ≤ |y| ∧ |y| < (n:ℝ)+1 :=
    (Nat.floor_eq_iff (abs_nonneg y)).mp (mem_filter.mp hy).2
  have hb : block T (alpha U) n ≤ (∑ y ∈ S, wt y) * Real.exp (-(n:ℝ)/U) := by
    rw [sum_mul]
    apply sum_le_sum
    intro y hy
    rw [alpha_norm]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hs y hy).1) hp.le))
      (wt_nonneg y)
  cases n with
  | zero =>
    have hzero := zero_bin S (fun y hy => by simpa using (hs y hy).2)
    simp only [Nat.cast_zero,neg_zero,zero_div,Real.exp_zero,mul_one] at hb ⊢
    exact hb.trans (hzero.trans (le_mul_of_one_le_right CM_pos.le (log_high hu)))
  | succ n =>
    have hb' := bin_mass S (Nat.succ_pos n) hs
    apply (hb.trans (mul_le_mul_of_nonneg_right hb' (Real.exp_pos _).le)).trans
    rw [mul_assoc,mul_assoc]
    refine mul_le_mul CM_ge (damp_log hu (n+1)) ?_ CM_pos.le
    exact mul_nonneg (Real.log_nonneg (by norm_cast;omega)) (Real.exp_pos _).le

lemma geom_cut {U : ℝ} (hu : 2 ≤ U) (T : Finset ℕ) :
    (∑ n ∈ T, Real.exp (-(n:ℝ)/(2*U))) ≤ 3*U := by
  have hp : 0 < U := by linarith
  let q := Real.exp (-(1/(2*U)))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))
  have he (n : ℕ) : Real.exp (-(n:ℝ)/(2*U)) = q^n := by
    rw [show -(n:ℝ)/(2*U) = (n:ℝ)*(-(1/(2*U))) by ring, Real.exp_nat_mul]
  simp_rw [he]
  apply ((summable_geometric_of_lt_one hq.le hq').sum_le_tsum T
        (fun _ _ => by positivity)).trans
  rw [tsum_geometric_of_lt_one hq.le hq']
  have h₀ : (1/(2*U)+1)*q ≤ 1 := by
    unfold q
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact Real.add_one_le_exp _
  have h₁ : (2*U+1)*q ≤ 2*U := by
    convert mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 2*U) using 1
    · field_simp
      ring
    · ring
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma total_alpha {U : ℝ} (hu : 2 ≤ U) (T : Finset ℝ) :
    (∑ y ∈ T, ‖alpha U y‖) ≤ 3*CM*U*Real.log (2*U) := by
  have hL : 0 < Real.log (2*U) := lt_of_lt_of_le zero_lt_one (log_high hu)
  have hm : (∑ n ∈ T.image cell, block T (alpha U) n) = (∑ y ∈ T, ‖alpha U y‖) :=
    sum_fiberwise_of_maps_to (fun y hy => mem_image_of_mem cell hy) _
  rw [← hm]
  apply (sum_le_sum (fun n _ => bin_alpha T hu n)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (geom_cut hu _)
    (show 0 ≤ CM*Real.log (2*U) from mul_nonneg CM_pos.le hL.le)).trans_eq (by ring)

lemma energy_alpha {U : ℝ} (hu : 2 ≤ U) (T : Finset ℝ) :
    (∑ n ∈ T.image cell, (block T (alpha U) n)^2) ≤ 3*CM^2*U*Real.log (2*U)^2 := by
  have hL : 0 < Real.log (2*U) := lt_of_lt_of_le zero_lt_one (log_high hu)
  have hc := CM_pos
  have hp : 0 < U := by linarith
  have hm : (∑ n ∈ T.image cell, block T (alpha U) n) = (∑ y ∈ T, ‖alpha U y‖) :=
    sum_fiberwise_of_maps_to (fun y hy => mem_image_of_mem cell hy) _
  have he (n : ℕ) : block T (alpha U) n ^ 2 ≤ CM*Real.log (2*U)*block T (alpha U) n := by
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => norm_nonneg _)
    apply (bin_alpha T hu n).trans
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))
  apply (sum_le_sum (fun n _ => he n)).trans
  rw [← mul_sum, hm]
  exact (mul_le_mul_of_nonneg_left (total_alpha hu T)
      (show 0 ≤ CM*Real.log (2*U) by positivity)).trans_eq (by ring)

end ZFour
end
end

section
noncomputable section
namespace ZFour
open Finset TriSD3Local TriSD3Proof StripGrid MeasureTheory

/- Grouping the damped frequencies into unit cells, as in the proof of
   Z01bV2, gives the local bound without any pair-correlation assumption. -/
lemma smooth_local : ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ) (S : Finset ℝ), 2 ≤ U →
    (∑ y ∈ S, ∑ z ∈ S, ‖alpha U y‖ * ‖alpha U z‖ / (1 + |y-z|)^4) ≤
      C * U * Real.log (2*U)^2 := by
  let C := ∑' j : ℤ, StripGrid.Z j
  have hc := CM_pos
  have hC : 0 < C := by
    have h0 : 0 < StripGrid.Z 0 := by unfold StripGrid.Z; rw [ite_eq_left rfl]; positivity
    exact h0.trans_le (Z_sum.le_tsum 0 fun j _ => Z_nonneg _)
  refine ⟨C * (3*CM^2), by positivity, ?_⟩
  intro U S hu
  let w := alpha U
  let r := fun y : ℝ => (cell y : ℤ)
  let T := S.image r
  let B := fun i : ℤ => ∑ y ∈ S with r y = i, ‖w y‖
  have he : ∑ i ∈ T, B i^2 = ∑ n ∈ S.image cell, (block S w n)^2 := by
    have ht : T = (S.image cell).image (fun i : ℕ => (i:ℤ)) := by
      rw [image_image]; rfl
    rw [ht,sum_image (by intro x _ y _ he; exact Int.ofNat_injective he)]
    simp [B,r,block]
  calc
    _ ≤ ∑ y ∈ S, ∑ z ∈ S, ‖w y‖ * ‖w z‖ * StripGrid.Z (r y-r z) := by
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro z _
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he' (a : ℝ) : r a = ⌊|a|⌋ := Int.natCast_floor_eq_floor (abs_nonneg a)
      rw [he',he']
      apply le_trans _ (Z_le |y| |z|)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (abs_abs_sub_abs_le y z) _) 4)
    _ = ∑ i ∈ T, ∑ j ∈ T, B i * B j * StripGrid.Z (i-j) :=
      rebin S (fun y => ‖w y‖) r (fun i j => StripGrid.Z (i-j))
    _ ≤ C * (∑ i ∈ T, B i^2) := StripGrid.convolution T B
    _ ≤ _ := by
      rw [he]
      exact (mul_le_mul_of_nonneg_left (energy_alpha hu S) hC.le).trans_eq (by ring)

lemma wave_low : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
    (∫ t in (0:ℝ)..Real.log 2, ‖comb (alpha U) t‖^2) ≤ C * U * Real.log (2*U)^2 := by
  let χ : ContDiffBump (0:ℝ) := ⟨2,3, by norm_num, by norm_num⟩
  obtain ⟨B,hB,hdiag⟩ := StripTones.diag χ (fun _ => χ.contDiff) χ.hasCompactSupport
  obtain ⟨A,hA,ha⟩ := smooth_local
  refine ⟨B*A, by positivity, ?_⟩
  intro U hU
  have hs := alpha_summable (U:=U) (by linarith)
  have hS (S : Finset ℝ) :
      (∫ t : ℝ, χ t * ‖∑ y ∈ S, alpha U y * phase y t‖^2) ≤ B * (A * U * Real.log (2*U)^2) := by
    have hd := hdiag (alpha U) id 0 S
    simp only [StripTones.tone,zero_add,id_eq] at hd
    apply hd.trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha U S hU) hB.le)
    rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  have hsum : (∫ t : ℝ, χ t * ‖comb (alpha U) t‖^2) ≤ B * (A * U * Real.log (2*U)^2) :=
    (packet_limit χ χ.hasCompactSupport χ.continuous (alpha U) id _ hs hS).2
  have hi : Integrable (fun t : ℝ => χ t * ‖comb (alpha U) t‖^2) volume :=
    (χ.continuous.mul ((comb_cont hs).norm.pow 2)).integrable_of_hasCompactSupport
      (χ.hasCompactSupport.mul_right)
  have hsub : Set.EqOn (fun t => ‖comb (alpha U) t‖^2)
      (fun t : ℝ => χ t * ‖comb (alpha U) t‖^2) (Set.Ioc 0 (Real.log 2)) := by
    intro t ht
    have hχ : χ t = 1 := by
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos ht.1]
      change t ≤ 2
      linarith [ht.2,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    simp only [hχ,one_mul]
  rw [intervalIntegral.integral_of_le (Real.log_nonneg (by norm_num)),
      setIntegral_congr_fun measurableSet_Ioc hsub]
  exact (setIntegral_le_integral hi (Filter.Eventually.of_forall
    fun t => mul_nonneg χ.nonneg (sq_nonneg _))).trans (hsum.trans_eq (by ring))

end ZFour
end
end

section
noncomputable section
namespace ZFour
open Finset MeasureTheory StripGrid
open scoped ComplexConjugate

def probe (L d : ℝ) : ℂ := ∫ t in Set.Ioc 0 L, phase d t

lemma phase_cont (d : ℝ) : Continuous (phase d) := by unfold phase; fun_prop

lemma phase_conj (d t : ℝ) : conj (phase d t) = phase d (-t) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp

lemma phase_diff (a b t : ℝ) : phase a t * conj (phase b t) = phase (a-b) t := by
  rw [phase_conj]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_shift (d t s : ℝ) : phase d (t-s) = phase d t * conj (phase d s) := by
  rw [phase_conj,sub_eq_add_neg,phase_add]

lemma probe_large {L d : ℝ} (hL : 0 < L) (hd : |d| * L ≤ 1) :
    L^2/4 ≤ ‖probe L d‖^2 := by
  have hi : Integrable (phase d) (volume.restrict (Set.Ioc 0 L)) :=
    (phase_cont d).integrableOn_Ioc
  have hr : (∫ t in Set.Ioc 0 L, (phase d t).re) = (probe L d).re := integral_re hi
  have hb : L/2 ≤ (probe L d).re := by
    rw [← hr]
    have he : (∫ _t in Set.Ioc 0 L, (1/2:ℝ)) = L/2 := by
      rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hL.le,smul_eq_mul]
      ring
    rw [← he]
    apply setIntegral_mono_on continuous_const.integrableOn_Ioc
      (Complex.continuous_re.comp (phase_cont d)).integrableOn_Ioc measurableSet_Ioc
    intro t ht
    have hh : |d*t| ≤ 1 := by
      rw [abs_mul,abs_of_pos ht.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg d)).trans hd
    have hp : (d*t)^2 ≤ 1 := by
      nlinarith [sq_abs (d*t),abs_nonneg (d*t)]
    simp only [Function.comp_apply, phase]
    rw [mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]
    linarith [Real.one_sub_sq_div_two_le_cos (x:=d*t)]
  nlinarith [Complex.re_le_norm (probe L d)]

lemma c_integral (L : ℝ) (f : ℝ → ℝ) :
    (((∫ t in Set.Ioc 0 L, f t):ℝ):ℂ) = ∫ t in Set.Ioc 0 L, (f t:ℂ) :=
  (integral_ofReal (f:=f) (μ:=volume.restrict (Set.Ioc 0 L)) (𝕜:=ℂ)).symm

lemma double_phase {ι : Type} (S : Finset ι) (c v : ι → ℝ) (L : ℝ) :
    (∫ s in Set.Ioc 0 L, ∫ t in Set.Ioc 0 L,
       ∑ i ∈ S, (c i:ℂ) * phase (v i) (t-s)) =
      ∑ i ∈ S, ((c i * ‖probe L (v i)‖^2 : ℝ):ℂ) := by
  have hinner (s : ℝ) : (∫ t in Set.Ioc 0 L, ∑ i ∈ S, (c i:ℂ) * phase (v i) (t-s)) =
      ∑ i ∈ S, (c i:ℂ) * (probe L (v i) * conj (phase (v i) s)) := by
    have hc (i : ι) : Continuous (fun t => (c i:ℂ) * phase (v i) (t-s)) := by
      unfold phase
      fun_prop
    rw [integral_finsetSum S (fun i _ => (hc i).integrableOn_Ioc)]
    apply sum_congr rfl
    intro i _
    simp_rw [phase_shift]
    rw [integral_const_mul,integral_mul_const]
    rfl
  simp_rw [hinner]
  have hc (i : ι) : Continuous (fun s => (c i:ℂ) * (probe L (v i) * conj (phase (v i) s))) := by
    have := phase_cont (v i)
    fun_prop
  rw [integral_finsetSum S (fun i _ => (hc i).integrableOn_Ioc)]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_const_mul,integral_conj,Complex.ofReal_mul,Complex.ofReal_pow]
  exact congrArg (fun z => (c i:ℂ)*z) (Complex.mul_conj' (probe L (v i)))

def series {ι : Type} (S : Finset ι) (c v : ι → ℝ) (t : ℝ) :=
  ∑ i ∈ S, (c i:ℂ) * phase (v i) t

lemma series_norm {ι : Type} (S : Finset ι) (c v : ι → ℝ) (t : ℝ) :
    ((‖series S c v t‖^2:ℝ):ℂ) =
      ∑ p ∈ S ×ˢ S, ((c p.1*c p.2:ℝ):ℂ) * phase (v p.1-v p.2) t := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',series,map_sum,sum_mul,sum_product]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,← phase_diff]
  ring

theorem fejer {ι : Type} (S : Finset ι) (c v : ι → ℝ) (L : ℝ) :
    (∫ s in Set.Ioc 0 L, ∫ t in Set.Ioc 0 L, ‖series S c v (t-s)‖^2) =
      ∑ i ∈ S, ∑ j ∈ S, c i*c j * ‖probe L (v i-v j)‖^2 := by
  apply Complex.ofReal_injective
  rw [c_integral]
  simp_rw [c_integral L,series_norm]
  have he := double_phase (S ×ˢ S) (fun p => c p.1*c p.2) (fun p => v p.1-v p.2) L
  rw [he, sum_product]
  simp only [Complex.ofReal_sum]

end ZFour
end
end

section
noncomputable section
namespace ZFour
open Finset TriSD3Proof StripGrid MeasureTheory Filter

def wave (S : Finset ℝ) (U t : ℝ) := ∑ y ∈ S, alpha U y * phase y t

lemma wave_cont (S : Finset ℝ) (U : ℝ) : Continuous (wave S U) := by
  unfold wave phase
  fun_prop

lemma wave_mass (S : Finset ℝ) {U : ℝ} (hu : 2 ≤ U) (t : ℝ) :
    ‖wave S U t‖ ≤ 3*CM*U*Real.log (2*U) := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,phase_norm,mul_one]
  exact total_alpha hu S

lemma finite_enlarge (G : Finset ℝ) {U : ℝ} (hu : 2 ≤ U) :
    ∃ S : Finset ℝ, G ⊆ S ∧ ∀ t : ℝ, ‖wave S U t‖ ≤ ‖comb (alpha U) t‖ + 1 := by
  have ha := alpha_summable (U:=U) (by linarith)
  have ht : Tendsto (fun S : Finset ℝ => ∑ y ∈ S, ‖alpha U y‖)
      atTop (nhds (∑' y, ‖alpha U y‖)) := ha.hasSum
  obtain ⟨S,hG,hS⟩ := ((eventually_ge_atTop G).and
    (Metric.tendsto_nhds.mp ht 1 zero_lt_one)).exists
  refine ⟨S,hG,?_⟩
  intro t
  let f := fun y => alpha U y * phase y t
  have hf (y : ℝ) : ‖f y‖ = ‖alpha U y‖ := by simp only [f,norm_mul,phase_norm,mul_one]
  have hs : Summable (fun y => ‖f y‖) := ha.congr (fun y => (hf y).symm)
  have hss := hs.of_norm.sum_add_tsum_compl (s:=S)
  have hb : ‖∑' y : ((↑S : Set ℝ)ᶜ : Set ℝ), f ↑y‖ ≤ 1 := by
    apply (norm_tsum_le_tsum_norm (hs.subtype (fun y => y ∈ (↑S : Set ℝ)ᶜ))).trans
    have htt := hs.sum_add_tsum_compl (s:=S)
    simp only [hf] at htt ⊢
    rw [Real.dist_eq] at hS
    linarith [(abs_lt.mp hS).1]
  change ‖∑ y ∈ S, f y‖ ≤ ‖∑' y, f y‖ + 1
  have he := eq_sub_of_add_eq hss
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hb)

lemma fourth_upper {L U B : ℝ} (S : Finset ℝ) (hl : 0 < L) (hu : 2 ≤ U) (hb : L ≤ B)
    (hs : ∀ t : ℝ, ‖wave S U t‖ ≤ ‖comb (alpha U) t‖+1) :
    (∫ s in Set.Ioc (0:ℝ) L, ∫ t in Set.Ioc (0:ℝ) L, ‖wave S U (t-s)‖^4) ≤
      L * ((3*CM*U*Real.log (2*U))^2 *
        (2*(∫ t in -B..B, ‖comb (alpha U) t‖^2) + 4*B)) := by
  let A := (3*CM*U*Real.log (2*U))^2
  let F := fun t => 2*‖comb (alpha U) t‖^2 + 2
  have hfc : Continuous F := by
    have hc := comb_cont (alpha_summable (U:=U) (by linarith))
    unfold F
    fun_prop
  have hpos (t : ℝ) : 0 ≤ F t := by unfold F; positivity
  have hfour (t : ℝ) : ‖wave S U t‖^4 ≤ A * F t := by
    have ht : ‖wave S U t‖^2 ≤ F t := by
      unfold F
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hs t) 2,
        sq_nonneg (‖comb (alpha U) t‖-1)]
    have ht' : ‖wave S U t‖^2 ≤ A := pow_le_pow_left₀ (norm_nonneg _) (wave_mass S hu t) 2
    rw [show (4:ℕ)=2+2 by decide,pow_add]
    exact mul_le_mul ht' ht (sq_nonneg _) (sq_nonneg _)
  have hfint : (∫ t in -B..B, F t) = 2*(∫ t in -B..B, ‖comb (alpha U) t‖^2)+4*B := by
    have hc := comb_cont (alpha_summable (U:=U) (by linarith))
    unfold F
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [← hfint]
  have hconst : (∫ _s in Set.Ioc (0:ℝ) L, A*(∫ t in -B..B, F t)) =
      L * (A*(∫ t in -B..B, F t)) := by
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hl.le,smul_eq_mul]
  rw [← hconst]
  refine integral_mono_of_nonneg (Eventually.of_forall (fun s => integral_nonneg
    (fun _ => by positivity))) continuous_const.integrableOn_Ioc ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
  rw [← intervalIntegral.integral_of_le hl.le]
  have hc := wave_cont S U
  calc
    _ ≤ ∫ t in (0:ℝ)..L, A * F (t-s) := by
      apply intervalIntegral.integral_mono_on hl.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      exact fun t _ => hfour (t-s)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact intervalIntegral.integral_mono_interval (by linarith [hs'.2])
        (by linarith) (by linarith [hs'.1])
        (Eventually.of_forall hpos) (hfc.intervalIntegrable _ _)

end ZFour
end
end

section
noncomputable section
namespace ZFour
open Finset MeasureTheory TriSD3Proof TriSD3Local StripGrid

def prodW (U : ℝ) (p : ℝ × ℝ) := ‖alpha U p.1‖ * ‖alpha U p.2‖
def freq (p : ℝ × ℝ) := p.1+p.2

lemma series_pair (S : Finset ℝ) (U t : ℝ) :
    series (S ×ˢ S) (prodW U) freq t = wave S U t ^ 2 := by
  have hc (y : ℝ) : ((‖alpha U y‖:ℝ):ℂ) = alpha U y := by
    rw [alpha_norm,Complex.ofReal_mul]
    rfl
  have hp (y z : ℝ) : phase (y+z) t = phase y t * phase z t := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [series, sum_product,wave,sq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [prodW,freq,Complex.ofReal_mul,hc,hp]
  ring

def toneW (U L y z r s : ℝ) :=
  prodW U (y,z)*prodW U (r,s)*‖probe L (y+z-(r+s))‖^2

lemma tone_nonneg (U L y z r s : ℝ) : 0 ≤ toneW U L y z r s := by
  unfold toneW prodW
  positivity

lemma four_exact (S : Finset ℝ) (U L : ℝ) :
    (∫ s in Set.Ioc (0:ℝ) L, ∫ t in Set.Ioc (0:ℝ) L, ‖wave S U (t-s)‖^4) =
      ∑ y ∈ S, ∑ z ∈ S, ∑ r ∈ S, ∑ s ∈ S, toneW U L y z r s := by
  have he := fejer (S ×ˢ S) (prodW U) freq L
  simp only [series_pair,norm_pow,← pow_mul,show (2:ℕ)*2=4 by decide,sum_product] at he
  exact he

def raw (R D y z r s : ℝ) :=
  if R ≤ y+z ∧ y+z ≤ 2*R ∧ |y+z-(r+s)| ≤ D then
    ((mult y*mult z*mult r*mult s:ℕ):ℝ) else 0

def count (G : Finset ℝ) (R D : ℝ) :=
  ∑ y ∈ G, ∑ z ∈ G, ∑ r ∈ G, ∑ s ∈ G, raw R D y z r s

def K := 4*(Real.exp 3)^4

lemma K_pos : 0 < K := by unfold K; positivity

lemma coeff_bound {U y : ℝ} (hU : 0 < U) (hy : |y| ≤ 3*U) :
    (mult y:ℝ) ≤ Real.exp 3 * ‖alpha U y‖ := by
  change wt y ≤ _
  rw [alpha_norm, mul_left_comm,← Real.exp_add]
  apply le_mul_of_one_le_right (wt_nonneg _)
  rw [Real.one_le_exp_iff]
  have hh : -(3:ℝ) ≤ -|y| / U := (le_div_iff₀ hU).mpr (by linarith)
  linarith

lemma atom_bound {R U D L y z r s : ℝ} (hu : 0 < U)
    (hl : 0 < L) (hd : D*L ≤ 1) (hy : |y| ≤ 3*U) (hz : |z| ≤ 3*U)
    (hr : |r| ≤ 3*U) (hs : |s| ≤ 3*U) :
    raw R D y z r s * L^2 ≤ K * toneW U L y z r s := by
  unfold raw
  split
  · next h =>
      have hδ : |y+z-(r+s)| * L ≤ 1 :=
        (mul_le_mul_of_nonneg_right h.2.2 hl.le).trans hd
      have he := probe_large hl hδ
      push_cast
      have hp := mul_le_mul
        (mul_le_mul (mul_le_mul (coeff_bound hu hy) (coeff_bound hu hz)
            (by positivity) (by positivity))
          (coeff_bound hu hr) (by positivity) (by positivity))
        (coeff_bound hu hs) (by positivity) (by positivity)
      apply (mul_le_mul hp (show L^2 ≤ 4*‖probe L (y+z-(r+s))‖^2 by linarith)
        (sq_nonneg _) (by positivity)).trans_eq
      unfold K toneW prodW
      ring
  · rw [zero_mul]
    exact mul_nonneg K_pos.le (tone_nonneg _ _ _ _ _ _)

lemma four_lower {G S : Finset ℝ} (hg : G ⊆ S) {U L R D : ℝ} (hu : 0 < U)
    (hl : 0 < L) (hd : D*L ≤ 1) (hG : ∀ y ∈ G, |y| ≤ 3*U) :
    count G R D * L^2 ≤ K *
      (∫ s in Set.Ioc (0:ℝ) L, ∫ t in Set.Ioc (0:ℝ) L, ‖wave S U (t-s)‖^4) := by
  rw [four_exact]
  unfold count
  simp only [sum_mul,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hg ?_)
  · apply sum_le_sum
    intro y hy
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hg ?_)
    · apply sum_le_sum
      intro z hz
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hg ?_)
      · apply sum_le_sum
        intro r hr
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg hg ?_)
        · apply sum_le_sum
          intro s hs
          exact atom_bound hu hl hd (hG y hy) (hG z hz) (hG r hr) (hG s hs)
        · exact fun _ _ _ => mul_nonneg K_pos.le (tone_nonneg _ _ _ _ _ _)
      · exact fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg K_pos.le (tone_nonneg _ _ _ _ _ _)
    · exact fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg K_pos.le (tone_nonneg _ _ _ _ _ _)
  · exact fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => mul_nonneg K_pos.le (tone_nonneg _ _ _ _ _ _)

end ZFour
end
end

section
noncomputable section
namespace ZFour
open Finset MeasureTheory StripGrid TriSD3Proof

lemma comb_even (U t : ℝ) : comb (alpha U) (-t) = comb (alpha U) t := by
  unfold comb
  rw [← (Equiv.neg ℝ).tsum_eq (fun y => alpha U y * phase y t)]
  apply tsum_congr
  intro y
  change alpha U y * phase y (-t) = alpha U (-y) * phase (-y) t
  simp only [alpha_neg,phase,mul_neg,neg_mul]

def Hi (C : ℝ) :=
  ∀ X : ℕ, 3 ≤ X → let U := (X:ℝ)^4
  (∫ t in Real.log 2..Real.log X, ‖comb (alpha U) t‖^2) ≤ C * U * Real.log (2*U)^2

lemma scale_pos {X : ℕ} (hx : 3 ≤ X) : 2 ≤ (X:ℝ)^4 := by
  have hx' : (3:ℝ) ≤ X := by exact_mod_cast hx
  exact (by norm_num : (2:ℝ) ≤ 3^4).trans (pow_le_pow_left₀ (by norm_num) hx' 4)

theorem wave_energy (hHigh : ∃ C : ℝ, 0 < C ∧ Hi C) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → let U := (X:ℝ)^4
      2*(∫ t in -Real.log X..Real.log X, ‖comb (alpha U) t‖^2) + 4*Real.log X ≤
        C*U*Real.log (2*U)^2 := by
  obtain ⟨A,hA,hlo⟩ := wave_low
  obtain ⟨B,hB,hhi⟩ := hHigh
  refine ⟨4*(A+B)+4,by positivity,?_⟩
  intro X hx U
  have hu : 2 ≤ U := scale_pos hx
  have hcw := comb_cont (alpha_summable (U:=U) (by linarith))
  let f (t : ℝ) := ‖comb (alpha U) t‖^2
  have hf : Continuous f := hcw.norm.pow 2
  have he : (∫ t in -Real.log X..0, f t) = ∫ t in (0:ℝ)..Real.log X, f t := by
    have he' := intervalIntegral.integral_comp_neg (a:=0) (b:=Real.log X) f
    simp only [neg_zero] at he'
    rw [← he']
    simp only [f,comb_even]
  have hpos : U > 0 := by linarith
  have hlog : Real.log X ≤ U * Real.log (2*U)^2 := by
    have h1 := log_high hu
    have h2 : (X:ℝ) ≤ U := by
      change (X:ℝ) ≤ (X:ℝ)^4
      exact le_self_pow₀ (by exact_mod_cast (show 1 ≤ X by omega)) (by decide)
    exact (Real.log_le_self (by positivity : 0 ≤ (X:ℝ))).trans
      (h2.trans (le_mul_of_one_le_right hpos.le (by nlinarith)))
  change 2*(∫ t in -Real.log X..Real.log X, f t)+4*Real.log X ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (-Real.log X) 0) (hf.intervalIntegrable 0 (Real.log X)),he,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 (Real.log 2)) (hf.intervalIntegrable (Real.log 2) (Real.log X))]
  have hp : (∫ t in (0:ℝ)..Real.log 2, f t) ≤ A * U * Real.log (2*U)^2 := hlo U hu
  have hq : (∫ t in Real.log 2..Real.log X, f t) ≤ B * U * Real.log (2*U)^2 := hhi X hx
  linarith

theorem window_count (hHigh : ∃ C : ℝ, 0 < C ∧ Hi C) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → let U := (X:ℝ)^4
    ∀ (G : Finset ℝ) (R D L : ℝ), (∀ y ∈ G, |y| ≤ 3*U) →
      0 < L → L ≤ Real.log X → D*L ≤ 1 →
      count G R D ≤ C * U^3 * Real.log (2*U)^4 / L := by
  obtain ⟨A,hA,hE⟩ := wave_energy hHigh
  have hk := K_pos
  have hc := CM_pos
  refine ⟨K*(3*CM)^2*A,by positivity,?_⟩
  intro X hx U G R D L hG hl hL hd
  have hu : 2 ≤ U := scale_pos hx
  obtain ⟨S,hgs,hs⟩ := finite_enlarge G hu
  have hfirst := four_lower (R:=R) hgs (show 0 < U by linarith) hl hd hG
  have hsecond := fourth_upper S hl hu hL hs
  have hthird := hE X hx
  dsimp only at hthird
  rw [le_div_iff₀ hl]
  apply (mul_le_mul_iff_left₀ hl).mp
  rw [mul_assoc, ← sq]
  apply hfirst.trans
  apply (mul_le_mul_of_nonneg_left hsecond hk.le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hthird (sq_nonneg (3*CM*U*Real.log (2*U)))) hl.le) hk.le).trans_eq
  unfold U
  ring

end ZFour
end
end

section
noncomputable section
namespace ZFour

lemma choose_height {R : ℝ} (hr : 2 ≤ R) : ∃ Y : ℕ, 3 ≤ Y ∧
    R ≤ (Y:ℝ)^4 ∧ (Y:ℝ)^4 ≤ 256*R ∧
    Real.log (2*(Y:ℝ)^4) ≤ 9*Real.log (2*R) := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (show 1 ≤ R by linarith) (by norm_num : (1:ℝ)<16)
  let Y : ℕ := 2^(k+2)
  have hy : 3 ≤ Y := (show 3 ≤ 2^2 by decide).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 2 k))
  have he : (Y:ℝ)^4 = (16:ℝ)^(k+2) := by
    unfold Y
    push_cast
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  have hu : R ≤ (Y:ℝ)^4 := he.symm ▸
    (hk'.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (Nat.le_succ (k+1))))
  have hv : (Y:ℝ)^4 ≤ 256*R := by
    rw [he,pow_add]
    linarith
  refine ⟨Y,hy,hu,hv,?_⟩
  have hp : 0 < R := by linarith
  have hz : 2*(Y:ℝ)^4 ≤ (2:ℝ)^8*(2*R) := by linarith
  have hl := Real.log_le_log (show (0:ℝ)<2*(Y:ℝ)^4 by linarith) hz
  rw [Real.log_mul (by norm_num : (2:ℝ)^8 ≠ 0) (by positivity : 2*R ≠ 0),Real.log_pow 2 8] at hl
  norm_num at hl
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ 2*R by linarith)]

lemma width_bound {R X Y : ℝ} (hr : 2 ≤ R) (hx : 3 ≤ X) (hy : 3 ≤ Y)
    (hu : R ≤ Y^4) :
    let L := min (Real.log X) (Real.log Y)
    0 < L ∧ L ≤ Real.log Y ∧ (1/Real.log X)*L ≤ 1 ∧
      1/L ≤ 4*max (1/Real.log X) (1/Real.log R) := by
  intro L
  have hp : 0 < Real.log X := Real.log_pos (by linarith)
  have hq : 0 < Real.log Y := Real.log_pos (by linarith)
  have hs : 0 < Real.log R := Real.log_pos (by linarith)
  have hl : 0 < L := lt_min hp hq
  refine ⟨hl,min_le_right _ _,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hp,one_mul]
    exact min_le_left _ _
  · rcases le_total (Real.log X) (Real.log Y) with h|h
    · unfold L
      rw [min_eq_left h]
      apply le_trans (show 1/Real.log X ≤ 4*(1/Real.log X) by linarith [one_div_pos.mpr hp])
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · unfold L
      rw [min_eq_right h]
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 4))
      have hz := Real.log_le_log (show 0 < R by linarith) hu
      rw [Real.log_pow] at hz
      norm_num at hz
      rw [← mul_div_assoc,div_le_div_iff₀ hq hs]
      linarith

def coeff (C : ℝ) := C*256^3*9^4*4

theorem all_count (hHigh : ∃ C : ℝ, 0 < C ∧ Hi C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (X R : ℝ), 3 ≤ X → 2 ≤ R →
      ∀ G : Finset ℝ, (∀ y ∈ G, 0 < y ∧ y ≤ 3*R) →
      count G R (1/Real.log X) ≤ A*R^3*Real.log (2*R)^4*max (1/Real.log X) (1/Real.log R) := by
  obtain ⟨C,hC,hc⟩ := window_count hHigh
  refine ⟨coeff C, by unfold coeff; positivity, ?_⟩
  intro X R hx hr G hg
  obtain ⟨Y,hy,hu,hv,hw⟩ := choose_height hr
  have hy' : 3 ≤ (Y:ℝ) := by exact_mod_cast hy
  obtain ⟨hl,hly,hdl,hld⟩ := width_bound hr hx hy' hu
  let L := min (Real.log X) (Real.log Y)
  let U := (Y:ℝ)^4
  let D := max (1/Real.log X) (1/Real.log R)
  have hG (y : ℝ) (h : y ∈ G) : |y| ≤ 3*(Y:ℝ)^4 := by
    obtain ⟨hy1,hy2⟩ := hg y h
    rw [abs_of_pos hy1]
    linarith
  apply (hc Y hy G R (1/Real.log X) L hG hl hly hdl).trans
  have hp : 0 < R := by linarith
  have hlog : 0 ≤ Real.log (2*U) := Real.log_nonneg (by unfold U; linarith)
  have hlog' : 0 ≤ Real.log (2*R) := Real.log_nonneg (by linarith)
  calc
    _ = C * U^3 * Real.log (2*U)^4 * (1/L) := by rw [mul_one_div]
    _ ≤ C * (256*R)^3 * (9*Real.log (2*R))^4 * (4*D) := by
      apply mul_le_mul _ hld (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hv 3) hC.le)
        (pow_le_pow_left₀ hlog hw 4) (by positivity) (by positivity)
    _ = _ := by unfold D coeff; ring

end ZFour
end
end

theorem Conjectures.TriangleLogSaving.D04dV2 :
RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
∃ A : ℝ, 0 < A ∧ ∀ X : ℕ, 3 ≤ X → ∀ R : ℝ, 2 ≤ R →
 ∃ Γ : Finset ℝ, full (Set.Ioc 0 (3*R)) Γ ∧
 (∑ y ∈ Γ, ∑ z ∈ Γ, ∑ r ∈ Γ, ∑ s ∈ Γ,
   if R ≤ y+z ∧ y+z ≤ 2*R ∧ |y+z-(r+s)| ≤ 1/Real.log X then
    ((mult y*mult z*mult r*mult s:ℕ):ℝ) else 0)
 ≤ A*R^3*Real.log (2*R)^4*max (1/Real.log X) (1/Real.log R) := by
  intro hRH
  obtain ⟨C,hC,hest⟩ := ZFour.all_count (ZFour.wave_high hRH)
  refine ⟨C,hC,?_⟩
  intro X hx R hr
  obtain ⟨G,hG⟩ := (Conjectures.TriangleLogSaving.D02aV2 hRH).1 (3*R) (by linarith)
  refine ⟨G,hG,?_⟩
  exact hest X R (by exact_mod_cast hx) hr G (fun y hy => ((hG y).mp hy).1)
