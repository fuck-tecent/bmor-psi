import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoProfileWindow
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APCrossEntryBound

/-! Apply the restricted geometric Cauchy inequality on a rectangular test
and bound its coefficient norm by the cardinality of the frequency set. -/

noncomputable section
open Finset Dwork.Tau.Mean.Geom
open scoped Classical
namespace TDAP.Geo.Grid

def coeff (R : ℕ) (C : ℝ) (l σ : ℤ) (c : ℤ) (n : ℕ) : ℂ :=
  ((C / |(c:ℝ)|:ℝ):ℂ) * K R l (σ * (n:ℤ)) c

theorem basic_bound {R s H : ℕ} (hR : 2 ≤ R) (hs : 0 < s) (hH : 0 < H)
    (A : ZMod H → Prop) {T Y C : ℝ} (hT : 0 < T) (hY : 0 < Y) (hC : 0 < C)
    (he : Real.sqrt T * Real.sqrt Y = Real.sqrt R * C)
    (hsmall : Y ≤ 100 * ((R*s:ℕ):ℝ)) (l σ : ℤ) (hσ : σ ≠ 0) (S : Finset ℕ)
    {D : ℝ} (hleft : ∀ {β : Beta}, GoodBeta β →
      (left (R*s) H (seed T (fun x => expo (-(l:ℝ)*x)) β)).re ≤ D) :
    BasicBound (crossSet R s H A C) S (coeff R C l σ) (fun c => (c:ℝ)/C)
      T Y l σ width ((H:ℝ)^2 * Real.sqrt D * Real.sqrt (128000*Y*S.card)) := by
  intro β₁ β₂ hg b M hM hnorm
  have hwin : 128*Y*width < ((R*s:ℕ):ℝ) := by unfold width; linarith
  have h₀ := cross_bound hR hs hH A hT hY hC he hwin hg.1 hg.2.1 hg.2.2 l σ hσ S b
    (hleft hg.1)
  have h₁ : ∑ n ∈ S, ‖b n‖^2 ≤ (S.card:ℝ)*M^2 := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := S) (fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hnorm n hn) 2)
  calc
    _ = ‖∑ c ∈ crossSet R s H A C, ((C / |(c:ℝ)|:ℝ):ℂ) *
       ∑ n ∈ S, b n * K R l (σ*n) c * profile β₁ β₂ T Y l (σ*n) ((c:ℝ)/C)‖ := by
      congr 1
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      unfold coeff
      ring
    _ ≤ _ := h₀
    _ ≤ (H:ℝ)^2 * Real.sqrt D * Real.sqrt (128000*Y*((S.card:ℝ)*M^2)) := by
      gcongr
    _ = _ := by
      rw [← mul_assoc (128000*Y),Real.sqrt_mul (by positivity),Real.sqrt_sq hM,← mul_assoc]

end TDAP.Geo.Grid
end
