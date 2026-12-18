import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Moments

/- Adapted from @zhengjieji, Seven, 13 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/
open Seven

-- HighMoment
section
open scoped BigOperators Classical
open Real Finset Filter
namespace Twenty
noncomputable section

/-- Parameters used only for the high moment bounding the measure of the mask. -/
structure HighMoment (L w v k : ℝ) : Prop where
  base : 64 ≤ w
  scale : 1 ≤ L
  threshold : 1 ≤ v
  lower : 0 < k
  moment : k ≤ w*v
  room : w^30*v ≤ L

namespace HighMoment
variable {L w v k : ℝ} (h : HighMoment L w v k)
include h

lemma wone : 1 ≤ w := by linarith only [h.base]
lemma wpos : 0 < w := zero_lt_one.trans_le h.wone
lemma lpos : 0 < L := zero_lt_one.trans_le h.scale
lemma vpos : 0 < v := zero_lt_one.trans_le h.threshold
lemma bound : k ≤ L :=
  h.moment.trans ((mul_le_mul_of_nonneg_right (le_self_pow₀ h.wone (by decide : 30 ≠ 0))
    h.vpos.le).trans h.room)

lemma small : 4*k*(w^2*sqrt (k*L)) ≤ L*v/w := by
  have hk := h.lower
  have hw := h.wpos
  have hl := h.lpos
  have hv := h.vpos
  rw [le_div_iff₀ hw]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = 16 * w^6*k^3*L := by rw [mul_pow,mul_pow,mul_pow (w^2),sq_sqrt (by positivity)]; ring
    _ ≤ w * w^6*(w*v)^3*L := by gcongr; linarith only [h.base]; exact h.moment
    _ = w^10*v * (L*v^2) := by ring
    _ ≤ L * (L*v^2) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h.room) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.wone (by decide)) hv.le
    _ = _ := by ring

lemma big {N : ℝ} (hn : 0 ≤ N) (hN : N ≤ w*L) :
    32*N*k^2*(w^2*sqrt (k*L))^3 ≤ (L*v/w)^3 := by
  have hk := h.lower
  have hw := h.wpos
  have hl := h.lpos
  have hv := h.vpos
  rw [div_pow,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = 32^2 * N^2 * k^7 * L^3 * w^18 := by
      rw [mul_pow,mul_pow,mul_pow (w^2),mul_pow ((w^2)^3),← pow_mul (sqrt _),mul_comm 3 2,pow_mul,
        sq_sqrt (by positivity)]
      ring
    _ ≤ w^2 * (w*L)^2 * (w*v)^7 * L^3 * w^18 := by
      gcongr
      · linarith only [h.base]
      · exact h.moment
    _ = w^29*v * (v^6*L^5) := by ring
    _ ≤ L * (v^6*L^5) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h.room) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.wone (by decide)) hv.le
    _ = _ := by ring

lemma error {N Q V : ℝ} (hN : N ≤ w*L)
    (hq : 0 ≤ Q) (hQ : w^7 * (1+Q) ≤ v) (hV : V ≤ w*L^2) :
    16*(L*v/w)^2 + 32*k*(V + N*(Q*(w^2*sqrt (k*L)))) ≤ 17*(L*v/w)^2 := by
  have hk := h.lower
  have hw := h.wpos
  have hl := h.lpos
  have hv := h.vpos
  have hs : sqrt (k*L) ≤ L := Real.sqrt_le_iff.mpr ⟨hl.le,
    (mul_le_mul_of_nonneg_right h.bound hl.le).trans_eq (sq L).symm⟩
  have h₁ : V + N*(Q*(w^2*sqrt (k*L))) ≤ w^3*L^2*(1+Q) := by
    refine (add_le_add hV (mul_le_mul hN (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (sq_nonneg w)) hq) (by positivity)
      (by positivity))).trans ?_
    rw [mul_add,mul_one]
    refine add_le_add (mul_le_mul_of_nonneg_right (le_self_pow₀ h.wone (by decide : 3 ≠ 0))
      (sq_nonneg _)) (le_of_eq (by ring))
  suffices 32*k*(V + N*(Q*(w^2*sqrt (k*L)))) ≤ (L*v/w)^2 by linarith
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 32*k)).trans ?_
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ ≤ w*(w*v)*(w^3*L^2*(1+Q))*w^2 := by
      gcongr
      · linarith only [h.base]
      · exact h.moment
    _ = w^7*(1+Q)*(L^2*v) := by ring
    _ ≤ v*(L^2*v) := mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = _ := by ring

end HighMoment
def highWidth (t : ℝ) := (log t)^10

def highOrder (t v : ℝ) := ⌊highWidth t * v⌋₊

structure HighScale (t C A : ℝ) : Prop where
  small : MomentScale t C A
  large : 64 ≤ highWidth t
  room : highWidth t ^ 8 ≤ t
  layer : 144 * unitLayerC^2 * C * A^4 ≤ highWidth t ^ 2
  count : 3*C+1 ≤ highWidth t
  gap : 401 * log t < highWidth t

lemma highScale_top : Tendsto highWidth atTop atTop :=
  (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop

set_option maxRecDepth 4096 in
theorem highScale_eventually (C A : ℝ) : ∀ᶠ t : ℝ in atTop, HighScale t C A := by
  filter_upwards [moment_scale_eventually C A,highScale_top.eventually (eventually_ge_atTop 64),
    highScale_top.eventually (eventually_ge_atTop (3*C+1)),
    highScale_top.eventually (eventually_ge_atTop (144 * unitLayerC^2 * C * A^4)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 402),
    (tendsto_exp_div_pow_atTop 80).comp tendsto_log_atTop |>.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with t hs hw hc hl ht hr ht'
  have hpos : 0 < log t := by linarith
  refine ⟨hs,hw,?_,hl.trans (le_self_pow₀ (by linarith) (by decide : 2 ≠ 0)),hc,?_⟩
  · change 1 ≤ exp (log t) / (log t)^80 at hr
    rw [exp_log ht', one_le_div (by positivity)] at hr
    rwa [highWidth,← pow_mul]
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : 401 < log t) hpos)
      (by rw [← sq]; exact pow_le_pow_right₀ (by linarith : 1 ≤ log t) (by decide : 2 ≤ 10))

namespace HighScale
variable {t C A v : ℝ} (h : HighScale t C A)
include h

lemma one : 1 ≤ highWidth t := by linarith [h.large]
lemma pos : 0 < t := zero_lt_one.trans_le h.small.one
lemma width_le : highWidth t ≤ t :=
  (le_self_pow₀ h.one (by decide : 8 ≠ 0)).trans h.room

lemma moments (hv : t^5 ≤ v) (hl : v*(highWidth t)^40 ≤ t^100) :
    HighMoment (t^100) (highWidth t) v (highOrder t v) := by
  have hv' := (one_le_pow₀ h.small.one (n:=5)).trans hv
  have hw := h.one
  have hm := one_le_mul_of_one_le_of_one_le hw hv'
  refine ⟨h.large,one_le_pow₀ h.small.one,hv',Nat.cast_pos.mpr (Nat.floor_pos.mpr hm),
    Nat.floor_le (by linarith),?_⟩
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide : 30 ≤ 40))
    (by linarith)) hl

lemma ratio {Q : ℝ} (hQ : Q ≤ t^3) (hv : t^5 ≤ v) :
    highWidth t ^ 7 * (1+Q) ≤ v := by
  have ht := h.small.one
  calc
    _ ≤ highWidth t ^ 7 * (highWidth t * t^3) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans h.one) _)
      have hp := one_le_pow₀ ht (n:=3)
      nlinarith only [hQ,hp,h.large]
    _ = highWidth t ^ 8 * t^3 := by ring
    _ ≤ t*t^3 := mul_le_mul_of_nonneg_right h.room (by positivity)
    _ = t^4 := by ring
    _ ≤ v := (pow_le_pow_right₀ ht (by decide : 4 ≤ 5)).trans hv

set_option maxRecDepth 4096 in
lemma separate {k : ℝ} (hk : k ≤ t^100) :
    2*k*exp (-highWidth t) < 1 / (t^100)^3 := by
  have ht := h.pos
  rw [exp_neg,← div_eq_mul_inv, div_lt_div_iff₀ (exp_pos _) (by positivity),one_mul]
  calc
    _ ≤ t * t^100 * (t^100)^3 := by
      have hlarge := h.small.large
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)).trans
        (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ t) (by positivity))) (by positivity)
    _ = t^401 := by ring
    _ < exp (highWidth t) := by
      rw [← exp_log (pow_pos ht 401),log_pow,exp_lt_exp]
      exact_mod_cast h.gap

end HighScale

end
end Twenty
end
