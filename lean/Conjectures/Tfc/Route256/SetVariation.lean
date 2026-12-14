import Conjectures.Tfc.Route256.ExistenceBounds
namespace GroundTilt
open TfcRoute251 MeasureTheory Set RedRadius
noncomputable def vary (s : Set X3) (u : X3 → ℝ) (t : ℝ) (x : X3) := by
  classical
  exact if x ∈ s then t^2*u x else u x
theorem vary_mem {p : ENNReal} {u : X3 → ℝ} (hu : MemLp u p volume) {s : Set X3} (hs : MeasurableSet s) (t : ℝ) : MemLp (vary s u t) p volume := by
  classical
  exact MemLp.piecewise hs.nullMeasurableSet ((hu.const_mul (t^2)).restrict s) (hu.restrict sᶜ)
theorem vary_nonzero {u : X3 → ℝ} (hn : TfcTf000.NonzeroAE u) (s : Set X3) {t : ℝ} (ht : 0 < t) : TfcTf000.NonzeroAE (vary s u t) := by
  classical
  intro hz
  apply hn
  filter_upwards [hz] with x hx
  change vary s u t x = 0 at hx
  change u x = 0
  by_cases hs : x ∈ s <;> simpa [vary,hs,ht.ne'] using hx
theorem vary_density (u : X3 → ℝ) (s : Set X3) {t : ℝ} (ht : 0 < t) :
    density (vary s u t) = density u + (fun x => (t^3-1)*s.indicator (density u) x) := by
  classical
  funext x
  have he : (t ^ 2) ^ ((3:ℝ)/2) = t ^ 3 := by
    rw [←Real.rpow_natCast t 2,←Real.rpow_mul ht.le]
    norm_num
  by_cases hx : x ∈ s
  · simp only [density,vary,if_pos hx,Pi.add_apply,indicator_of_mem hx,abs_mul,abs_of_nonneg (sq_nonneg t),Real.mul_rpow (sq_nonneg t) (abs_nonneg _),he]
    ring
  · simp [density,vary,hx]
theorem vary_mass (u : X3 → ℝ) {s : Set X3} (hs : MeasurableSet s) {k : ℕ}
    (hk : Integrable (fun x => |u x| ^ k) volume) (t : ℝ) :
    (∫ x : X3, |vary s u t x|^k) = (∫ x : X3, |u x|^k) + (t^(2*k)-1)*(∫ x in s, |u x|^k) := by
  classical
  have hp (x : X3) : |vary s u t x|^k = |u x|^k + (t^(2*k)-1)*s.indicator (fun z => |u z|^k) x := by
    by_cases hx : x ∈ s
    · simp only [vary,if_pos hx,abs_mul,abs_of_nonneg (sq_nonneg t),indicator_of_mem hx,mul_pow,pow_mul]
      ring
    · simp [vary,hx]
  simp_rw [hp]
  rw [integral_add hk ((hk.indicator hs).const_mul _),integral_const_mul,integral_indicator hs]
end GroundTilt
