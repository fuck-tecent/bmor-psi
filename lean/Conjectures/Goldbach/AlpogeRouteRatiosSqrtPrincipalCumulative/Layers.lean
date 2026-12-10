import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open MeasureTheory Set
namespace SqrtCumulative
noncomputable section

def pref (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range (⌊x⌋₊+1), c i
def w (n : ℕ) : ℝ := Real.sqrt n * ArithmeticFunction.vonMangoldt n
def H := pref w

theorem wpos (n : ℕ) : 0 ≤ w n :=
  mul_nonneg (Real.sqrt_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

theorem Hmono : Monotone H := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hab) 1)) (fun i _ _ => wpos i)

theorem mem_bound {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    n ∈ Finset.range (⌊x⌋₊+1) ↔ (n:ℝ) ≤ x := by
  rw [Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hx]

/- The common cutoff representation follows AbelCumulative.sum_cutoff_eq_psi
in goldbach-proofs, AlpogeRoutePrincipalAbelEffectiveError (5b29ff14,
Apache-2.0), with general coefficients. -/
theorem cutoff (c : ℕ → ℝ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    (∑ i ∈ Finset.range (⌊x⌋₊+1), if (i:ℝ) ≤ y then c i else 0) = pref c y := by
  rw [pref,← Finset.sum_filter]
  congr 1
  ext i
  rw [Finset.mem_filter,mem_bound (hy.trans hyx),mem_bound hy]
  exact ⟨And.right,fun hi => ⟨hi.trans hyx,hi⟩⟩

theorem pref_psi (x : ℝ) : pref ArithmeticFunction.vonMangoldt x = Chebyshev.psi x := by
  rw [Chebyshev.psi_eq_sum_Icc,pref,Finset.range_eq_Ico,Finset.Ico_add_one_right_eq_Icc]

private theorem threshold (g : ℝ → ℝ) {b a : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in 0..b, (Ici a).indicator g x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le (ha.trans hab),setIntegral_indicator measurableSet_Ici,
    intervalIntegral.integral_of_le hab]
  rcases ha.eq_or_lt with ha | ha
  · subst a
    rw [inter_eq_left.mpr (show Ioc (0:ℝ) b ⊆ Ici 0 from fun _ hx => hx.1.le)]
  · have h : Ioc 0 b ∩ Ici a = Icc a b := by
      ext x
      exact ⟨fun hx => ⟨hx.2,hx.1.2⟩,fun hx => ⟨⟨ha.trans_le hx.1,hx.2⟩,hx.1⟩⟩
    rw [h,integral_Icc_eq_integral_Ioc]

theorem layer (A : Finset ℕ) (l c : ℕ → ℝ) (g step : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hg : Continuous g) (hl : ∀ i ∈ A, l i ∈ Icc 0 b)
    (hs : ∀ x ∈ Icc 0 b, (∑ i ∈ A, if l i ≤ x then c i else 0) = step x) :
    (∫ x in 0..b, g x * step x) = ∑ i ∈ A, c i * ∫ x in l i..b, g x := by
  calc
    _ = ∫ x in 0..b, ∑ i ∈ A, (Ici (l i)).indicator (fun y => c i * g y) x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hb] at hx
      dsimp only
      rw [← hs x hx,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : l i ≤ x <;> simp [Set.indicator_apply,h,mul_comm]
    _ = ∑ i ∈ A, ∫ x in 0..b, (Ici (l i)).indicator (fun y => c i * g y) x := by
      apply intervalIntegral.integral_finsetSum
      intro i _
      rw [intervalIntegrable_iff]
      exact ((hg.const_mul (c i)).intervalIntegrable (a:=0) (b:=b)).def'.indicator measurableSet_Ici
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [threshold _ (hl i hi).1 (hl i hi).2,intervalIntegral.integral_const_mul]

theorem layerH (g : ℝ → ℝ) (hg : Continuous g) {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in 0..b, g x*H x) = ∑ i ∈ Finset.range (⌊b⌋₊+1), w i * ∫ x in (i:ℝ)..b, g x :=
  layer _ (fun i => (i:ℝ)) w g H hb hg
    (fun i hi => ⟨Nat.cast_nonneg i,(mem_bound hb i).mp hi⟩)
    (fun _ hx => cutoff _ hx.1 hx.2)

theorem layerPsi {t : ℝ} (ht : 0 ≤ t) :
    (∫ y in 0..Real.sqrt t, Chebyshev.psi (y^2)) = Real.sqrt t * Chebyshev.psi t - H t := by
  have h := layer (Finset.range (⌊t⌋₊+1)) (fun i => Real.sqrt (i:ℝ)) ArithmeticFunction.vonMangoldt
    (fun _ => 1) (fun y => Chebyshev.psi (y^2)) (Real.sqrt_nonneg t) continuous_const
    (fun i hi => ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt ((mem_bound ht _).mp hi)⟩)
    (by
      intro x hx
      simp only [Real.sqrt_le_iff, hx.1, true_and]
      rw [cutoff _ (sq_nonneg _) ((Real.le_sqrt hx.1 ht).mp hx.2),pref_psi])
  simp only [one_mul,intervalIntegral.integral_const,smul_eq_mul,mul_one] at h
  rw [h,← pref_psi,pref,H,pref,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold w; ring

end
end SqrtCumulative

